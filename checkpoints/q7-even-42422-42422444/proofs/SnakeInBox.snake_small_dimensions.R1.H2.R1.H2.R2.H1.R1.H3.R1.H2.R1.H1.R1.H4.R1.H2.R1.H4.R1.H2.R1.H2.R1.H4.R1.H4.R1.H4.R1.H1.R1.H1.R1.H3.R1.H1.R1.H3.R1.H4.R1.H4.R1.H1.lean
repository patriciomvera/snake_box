import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s43149 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162383) (lf 855785094605422618) (lf 90117)) (node (lf 11476967587) (lf 102263642062906) (lf 11476967587) (lf 11476967587)) (node (lf 9371810785588751548574) (lf 8633995060882726027318) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15034122440) (lf 8191075019440519381000) (lf 15034122440) (lf 15034122440))) (node (node (lf 9740205143287027277830) (lf 3473723) (lf 909828290939273254) (lf 9740205143287027277830)) (node (lf 58827831877675) (lf 1053936877918584856) (lf 58827831877675) (lf 58827831877675)) (node (lf 7822338331541218279556) (lf 8634085138372831739968) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789635) (lf 8191029985643268849676) (lf 15369789635) (lf 15369789635))) (node (node (lf 10805715081) (lf 3375461) (lf 10805715081) (lf 10805715081)) (node (lf 12953460911) (lf 131949449314328) (lf 12953460911) (lf 12953460911)) (node (lf 129207314768067) (lf 1080976068808933452) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857655943338) (lf 6051252713483388846100) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 50031738707987) (lf 105562176487448) (lf 50031738707987) (lf 50031738707987)) (node (lf 7010591510958326464662) (lf 9371810779537410097204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132505178595533) (lf 891800695001890848) (lf 132505178595533) (lf 132505178595533)) (node (lf 135255098540210) (lf 7305604289999667413014) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 1204359) (lf 3522841) (lf 7305658338692754096160) (lf 1204359)) (node (lf 10773132750418740527108) (lf 954873077803057159) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115691323553) (lf 1053942376416755766) (lf 106115691323553) (lf 106115691323553)) (node (lf 120410617757850) (lf 7010555456314998652936) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 81000834017446539126980612) (lf 3227973) (lf 1071957877793341482) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 100063611633688) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503777987) (lf 8855355999663247949896) (lf 15503777987) (lf 15503777987)) (node (lf 15369543845) (lf 7305631306099873546252) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403094675) (lf 3342703) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 837764096744439852) (lf 3959873587) (lf 3959873587)) (node (lf 114912724082829) (lf 1053958869091172436) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192090855) (lf 7231862348601457147924) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 156132798791692) (lf 9060679704) (lf 156132798791692) (lf 156132798791692)) (node (lf 1414162721943142426) (lf 8265096207105371308084) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8855446076609906933904) (lf 6124949611188743929864) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577781943) (lf 7674584207470803320854) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 7674728328156437577760) (lf 2483134469)) (node (lf 56628540137507) (lf 112158239719435) (lf 56628540137507) (lf 56628540137507)) (node (lf 13624729795) (lf 918836586618650682) (lf 13624729795) (lf 13624729795)) (node (lf 17114603743) (lf 8781532959386884407304) (lf 17114603743) (lf 17114603743))) (node (node (lf 647215) (lf 3391821) (lf 882809992917844030) (lf 647215)) (node (lf 1433647) (lf 981894675969933336) (lf 1433647) (lf 1433647)) (node (lf 14027399367) (lf 8486511190180933402696) (lf 14027399367) (lf 14027399367)) (node (lf 16577781959) (lf 891813890684928012) (lf 16577781959) (lf 16577781959))) (node (node (lf 5704687637) (lf 3473785) (lf 5704687637) (lf 5704687637)) (node (lf 1387172460461588500) (lf 8634031084182186917932) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6375989319) (lf 1035951067651424352) (lf 6375989319) (lf 6375989319)) (node (lf 8855513644349823500462) (lf 828759098391920660) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671579287) (lf 837768496066019380) (lf 10671579287) (lf 10671579287)) (node (lf 1581229) (lf 8486529193584326639668) (lf 1581229) (lf 1581229)) (node (lf 14698569875) (lf 7305577260705321746440) (lf 14698569875) (lf 14698569875)) (node (lf 140203773386943) (lf 882806692101259286) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1105927) (lf 3211569) (lf 882806693040783396) (lf 1105927)) (node (lf 1450151) (lf 123154631426144) (lf 1450151) (lf 1450151)) (node (lf 97926090784102505085681668) (lf 7822320312737077985344) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457250336) (lf 7305577262904345001996) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 7600842271574581133446) (lf 3359067) (lf 7305793463174249873470) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 116556286296088) (lf 12819226795) (lf 12819226795)) (node (lf 50033081294923) (lf 9372026963314640552008) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175112393) (lf 7305586274501646270484) (lf 16175112393) (lf 16175112393))) (node (node (lf 10256632915856673923078) (lf 3506559) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 65424633159703) (lf 7379517383576880857140) (lf 65424633159703) (lf 65424633159703)) (node (lf 62127843434569) (lf 1144046255204139120) (lf 62127843434569) (lf 62127843434569)) (node (lf 958563) (lf 7453367392674450538516) (lf 958563) (lf 958563))) (node (node (lf 87046201075363972919787536) (lf 864791193341919286) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 96114251527134608588390430) (lf 837769594302578742) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 2023647) (lf 6493947543058389352456) (lf 2023647) (lf 2023647)) (node (lf 3416479) (lf 8191264178321450680342) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 3293455) (lf 936849887898239002) (lf 155659)) (node (lf 12013854883) (lf 900825487650652224) (lf 12013854883) (lf 12013854883)) (node (lf 1581121) (lf 8634031089679745056822) (lf 1581121) (lf 1581121)) (node (lf 50033349713947) (lf 6493992579054663139336) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 900799099506311300) (lf 3277119) (lf 7231979452087373643814) (lf 900799099506311300)) (node (lf 90068884478223274941366282) (lf 900818886352863256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412670172896167501956) (lf 1026926276210622528) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007331) (lf 6125012663782550487052) (lf 15504007331) (lf 15504007331))) (node (node (lf 14027071633) (lf 3506533) (lf 14027071633) (lf 14027071633)) (node (lf 16174686381) (lf 8633886968994110799916) (lf 16174686381) (lf 16174686381)) (node (lf 8634058123378647646346) (lf 8412724220483030745172) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856929895) (lf 828750302298767380) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 837756402512576650) (lf 116557561364504) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9076653869361651826838) (lf 8412616116499787612212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132505178579145) (lf 855780694075883568) (lf 132505178579145) (lf 132505178579145)) (node (lf 958517) (lf 6125039690877872898070) (lf 958517) (lf 958517)))) (node (node (node (lf 1335435) (lf 3375389) (lf 7231916398394055458848) (lf 1335435)) (node (lf 12148056227) (lf 1008916276754251848) (lf 12148056227) (lf 12148056227)) (node (lf 106115288670369) (lf 7822284280641524072506) (lf 106115288670369) (lf 106115288670369)) (node (lf 69825498701915) (lf 882806691161735176) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 7527046280383705464964) (lf 3227975) (lf 8781505956480817807402) (lf 7527046280383705464964)) (node (lf 1351106279510458380) (lf 954865381221548056) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535120453701) (lf 8486457146985404858440) (lf 44535120453701) (lf 44535120453701)) (node (lf 56631493189671) (lf 7305649320498383061004) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 12013723795) (lf 3482023) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 864785694508711980) (lf 12148170899) (lf 12148170899)) (node (lf 936861435992506508) (lf 1008926171352268890) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203907735783) (lf 6272640663966070390804) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 4228128799) (lf 139647305891864) (lf 4228128799) (lf 4228128799)) (node (lf 12550824107) (lf 8855392017465150701620) (lf 12550824107) (lf 12550824107)) (node (lf 5704933443) (lf 7010393326728413020168) (lf 5704933443) (lf 5704933443)) (node (lf 206716307161204) (lf 7305658333195195957270) (lf 206716307161204) (lf 206716307161204)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 8781541979780278698016) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 116557293224020) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15235375299) (lf 9371900854828492554298) (lf 15235375299) (lf 15235375299)) (node (lf 14967070927) (lf 7674755336560062316552) (lf 14967070927) (lf 14967070927))) (node (node (lf 1302673) (lf 3539277) (lf 1071961177267748926) (lf 1302673)) (node (lf 7449485359) (lf 1080973869248479256) (lf 7449485359) (lf 7449485359)) (node (lf 13490512009) (lf 8634103157169387765832) (lf 13490512009) (lf 13490512009)) (node (lf 127008828350631) (lf 7231979437793722482700) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 98966046916740) (lf 3219847) (lf 98966046916740) (lf 98966046916740)) (node (lf 12148170901) (lf 8855419034664868462636) (lf 12148170901) (lf 12148170901)) (node (lf 14027448519) (lf 1144037459111116896) (lf 14027448519) (lf 14027448519)) (node (lf 1974385) (lf 7674638249566820237332) (lf 1974385) (lf 1974385))) (node (node (lf 14966579351) (lf 954862086109429812) (lf 14966579351) (lf 14966579351)) (node (lf 35738356244535) (lf 8634112153373526245428) (lf 35738356244535) (lf 35738356244535)) (node (lf 1531287650685304852) (lf 8781316786604770230280) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 140203706269886) (lf 999900282413105174) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 581639) (lf 3375413) (lf 7305766427282834440228) (lf 581639)) (node (lf 12416589989) (lf 125353654681700) (lf 12416589989) (lf 12416589989)) (node (lf 117111747289283) (lf 8486403099391829803072) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025113761) (lf 8781316788803793485836) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 3288473613) (lf 3490139) (lf 7674737351848366751806) (lf 3288473613)) (node (lf 16040583343) (lf 1026943867054456856) (lf 16040583343) (lf 16040583343)) (node (lf 58829979639883) (lf 8855392030659290234956) (lf 58829979639883) (lf 58829979639883)) (node (lf 131956832239816) (lf 8781325800401094754324) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 12282224791) (lf 100064618266635) (lf 12282224791) (lf 12282224791)) (node (lf 101717107957927) (lf 819754096281436212) (lf 101717107957927) (lf 101717107957927)) (node (lf 62128917192781) (lf 936823497136144392) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 7453376399873705295892) (lf 974931) (lf 974931))) (node (node (lf 123156108132496) (lf 1035927978913873974) (lf 123156108132496) (lf 123156108132496)) (node (lf 106115691372719) (lf 8486367065097252634678) (lf 106115691372719) (lf 106115691372719)) (node (lf 2023575) (lf 7453178234893030866952) (lf 2023575) (lf 2023575)) (node (lf 3383707) (lf 6493974574551758274586) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548883) (lf 3211543) (lf 7674737332057157451802) (lf 548883)) (node (lf 8338730055520019054755) (lf 1035933476472012864) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926223028256) (lf 8634085132875273601078) (lf 175926223028256) (lf 175926223028256)) (node (lf 1558295504352788506) (lf 6272640657369000624136) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 614411) (lf 3408193) (lf 8191237165519779430438) (lf 614411)) (node (lf 129205167022243) (lf 1026919677798285336) (lf 129205167022243) (lf 129205167022243)) (node (lf 12027628456416746422278) (lf 9371981922920320254016) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1876069) (lf 7231817308207136849932) (lf 1876069) (lf 1876069))) (node (node (lf 1543675923) (lf 3359083) (lf 1543675923) (lf 1543675923)) (node (lf 16174686353) (lf 7379517379178834346028) (lf 16174686353) (lf 16174686353)) (node (lf 44535388921869) (lf 8486529211176512684116) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856897071) (lf 7453205263087864905748) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 8043618172539877081226) (lf 123154631229464) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526453) (lf 9371846808334429126708) (lf 12953526453) (lf 12953526453)) (node (lf 132505178579089) (lf 936853183950094398) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147447) (lf 7231844335302459260950) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597603) (lf 3490077) (lf 882806692772347936) (lf 1597603)) (node (lf 11611185285) (lf 1053952273028038728) (lf 11611185285) (lf 11611185285)) (node (lf 5033730115) (lf 7822320309438543102010) (lf 5033730115) (lf 5033730115)) (node (lf 69825364451407) (lf 999900281473581064) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 385041) (lf 3424585) (lf 855785096081817648) (lf 385041)) (node (lf 97318390292621) (lf 954868679756480536) (lf 97318390292621) (lf 97318390292621)) (node (lf 1477224663142154308) (lf 9371900862525073948744) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 13208400242012121219142) (lf 828755799320117260) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7748434236364146507923) (lf 3424627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 8486403088396713525292) (lf 12550824099) (lf 12550824099)) (node (lf 1695823) (lf 8855473103149164445786) (lf 1695823) (lf 1695823)) (node (lf 140203773485287) (lf 7305658332095684329492) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 6375596059) (lf 954857688062918700) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276699) (lf 8486484157588052852788) (lf 105015911276699) (lf 105015911276699)) (node (lf 1745107) (lf 5682263782215928414216) (lf 1745107) (lf 1745107)) (node (lf 69826438225983) (lf 828755799991205910) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 13221568645) (lf 3244331) (lf 7305658340891777351716) (lf 13221568645)) (node (lf 12282355879) (lf 1053962168901124186) (lf 12282355879) (lf 12282355879)) (node (lf 55531042021443) (lf 1026922977675739194) (lf 55531042021443) (lf 55531042021443)) (node (lf 17114587343) (lf 5903624713299868942348) (lf 17114587343) (lf 17114587343))) (node (node (lf 1433739) (lf 3293521) (lf 1071964475802632260) (lf 1433739)) (node (lf 4228243495) (lf 1008918473160097816) (lf 4228243495) (lf 4228243495)) (node (lf 1646789) (lf 8634112164368642523208) (lf 1646789) (lf 1646789)) (node (lf 135805189808295) (lf 5682272796012252938260) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 954862087049461892) (lf 3441021) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148056213) (lf 8634103141776224976940) (lf 12148056213) (lf 12148056213)) (node (lf 14966972619) (lf 1080989262948466788) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792661942320) (lf 891813891221798932) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 4362346527) (lf 1008905281637974068) (lf 4362346527) (lf 4362346527)) (node (lf 35738356211743) (lf 9371999930721760002100) (lf 35738356211743) (lf 35738356211743)) (node (lf 14295916693) (lf 6124994647185017716744) (lf 14295916693) (lf 14295916693)) (node (lf 3195139) (lf 8191210135125922136086) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1630343) (lf 3506485) (lf 7231889380094826070054) (lf 1630343)) (node (lf 1515685) (lf 126453166309478) (lf 1515685) (lf 1515685)) (node (lf 125907840344261) (lf 918839885153534016) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913040483) (lf 6124994649384040972300) (lf 6913040483) (lf 6913040483))) (node (node (lf 5435957257) (lf 3318163) (lf 8191291225207982391364) (lf 5435957257)) (node (lf 35737416605713) (lf 1144037459110920216) (lf 35737416605713) (lf 35737416605713)) (node (lf 99740291233317385855918090) (lf 8634085144969901506636) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1630363545429098538) (lf 6493947549655459119124) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 18143619768329) (lf 94567060045848) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107859607) (lf 837768494790950964) (lf 101717107859607) (lf 101717107859607)) (node (lf 62127843385361) (lf 101164465954828) (lf 62127843385361) (lf 62127843385361)) (node (lf 679987) (lf 7674755343157132083220) (lf 679987) (lf 679987))) (node (node (lf 123158188531856) (lf 864793392096739386) (lf 123158188531856) (lf 123158188531856)) (node (lf 140200686117023) (lf 7822320307239519846454) (lf 140200686117023) (lf 140200686117023)) (node (lf 14966907031) (lf 6272613635771236352008) (lf 14966907031) (lf 14966907031)) (node (lf 3260681) (lf 7305631313796454940698) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3326231) (lf 7305649331493499338784) (lf 1138821)) (node (lf 29140078338053) (lf 105562445381696) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575601) (lf 1026920778652483638) (lf 12953575601) (lf 12953575601)) (node (lf 120410684874907) (lf 7674593206973476683784) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1663115) (lf 3522881) (lf 7305703380186586021930) (lf 1663115)) (node (lf 8633913990596238000266) (lf 98964099989528) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12027736546106338197510) (lf 1144019866925072448) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603345245796859940) (lf 6272613637970259607564) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 1812127763) (lf 3539307) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 9371765739143089799212) (lf 3691421747) (lf 3691421747)) (node (lf 1495239061920104460) (lf 9371972926716181774420) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826438291503) (lf 6125057704176870785044) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2214764557) (lf 128651921014808) (lf 2214764557) (lf 2214764557)) (node (lf 32439015923739) (lf 8633995059783214399540) (lf 32439015923739) (lf 32439015923739)) (node (lf 8855446076609906966728) (lf 5534653800828964536328) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114783975) (lf 6272631657866327261206) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1409359877) (lf 3277089) (lf 1071957877122252832) (lf 1409359877)) (node (lf 15369281669) (lf 109959216431115) (lf 15369281669) (lf 15369281669)) (node (lf 13356277955) (lf 8486403096093294919738) (lf 13356277955) (lf 13356277955)) (node (lf 12913288357382577569822) (lf 7674701293364533772296) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 647179) (lf 3195211) (lf 7305766433879904206896) (lf 647179)) (node (lf 97318390243469) (lf 105561169854488) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512069) (lf 8634058121173113978952) (lf 13490512069) (lf 13490512069)) (node (lf 15504007335) (lf 7231916387398939181068) (lf 15504007335) (lf 15504007335))) (node (node (lf 3556974613) (lf 3375481) (lf 3556974613) (lf 3556974613)) (node (lf 1387137825643986964) (lf 918828890037256236) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 7449747535) (lf 1144034160576233562) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485231) (lf 8781397857995132813332) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10805829787) (lf 94567060668460) (lf 10805829787) (lf 10805829787)) (node (lf 1581243) (lf 8412724202890844700724) (lf 1581243) (lf 1581243)) (node (lf 1794259) (lf 6493920521460625080328) (lf 1794259) (lf 1794259)) (node (lf 1720444884026638398) (lf 7231916392896497319958) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 11074183301) (lf 3391789) (lf 7674611236765148987428) (lf 11074183301)) (node (lf 11879637157) (lf 1035951068658057312) (lf 11879637157) (lf 11879637157)) (node (lf 55530236715013) (lf 1053944575440011322) (lf 55530236715013) (lf 55530236715013)) (node (lf 53332689952801) (lf 6493920523659648335884) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695879) (lf 3424597) (lf 1071965575314260038) (lf 1695879)) (node (lf 11879702695) (lf 1026937269984591896) (lf 11879702695) (lf 11879702695)) (node (lf 14027399305) (lf 8855491107652069310536) (lf 14027399305) (lf 14027399305)) (node (lf 1892581) (lf 6272568606372032331796) (lf 1892581) (lf 1892581))) (node (node (lf 30238650343447) (lf 3359103) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307680279) (lf 1053936878858616876) (lf 34638307680279) (lf 34638307680279)) (node (lf 16040845519) (lf 1080990362460094566) (lf 16040845519) (lf 16040845519)) (node (lf 132507191877809) (lf 1071957876316946452) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 4362346513) (lf 98964099989515) (lf 4362346513) (lf 4362346513)) (node (lf 69823216705591) (lf 7822257256844736544822) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827027) (lf 7305586267904576503816) (lf 1827027) (lf 1827027)) (node (lf 3293443) (lf 8781532967083465801750) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9739988966106397196292) (lf 3424567) (lf 7305703377987562766374) (lf 9739988966106397196292)) (node (lf 1450121) (lf 131950456012912) (lf 1450121) (lf 1450121)) (node (lf 117111747289221) (lf 954868682172563520) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181492323) (lf 7231799293808627335180) (lf 7181492323) (lf 7181492323))) (node (node (lf 9731940489) (lf 3440993) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 126451891093528) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 120410282221763) (lf 1026932873280389196) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411962027) (lf 7305604288900155785236) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1269787) (lf 100064618266648) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 8043645206227906461748) (lf 105015642742935) (lf 105015642742935)) (node (lf 101553901350691461298487312) (lf 936831193717538838) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023603) (lf 8781587009179482718228) (lf 2023603) (lf 2023603))) (node (node (lf 3422855203) (lf 1008908580441292858) (lf 3422855203) (lf 3422855203)) (node (lf 140200551833775) (lf 8486403093894271664182) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843413) (lf 7231844327605877866504) (lf 1843413) (lf 1843413)) (node (lf 3195149) (lf 7305649328194964455450) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155653) (lf 3211535) (lf 882806692369694746) (lf 155653)) (node (lf 12013838499) (lf 102262634921995) (lf 12013838499) (lf 12013838499)) (node (lf 9371810785588751483038) (lf 918834387595395126) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1794139) (lf 8781370829800298774536) (lf 1794139) (lf 1794139))) (node (node (lf 9731907717) (lf 3506491) (lf 936849888703545382) (lf 9731907717)) (node (lf 58827831894059) (lf 94566053412888) (lf 58827831894059) (lf 58827831894059)) (node (lf 8412634141899923931268) (lf 1008911877701107776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789603) (lf 8781325796003048243212) (lf 15369789603) (lf 15369789603))) (node (node (lf 11879456905) (lf 3391845) (lf 11879456905) (lf 11879456905)) (node (lf 16174686383) (lf 139646433427480) (lf 16174686383) (lf 16174686383)) (node (lf 8043708269824413548682) (lf 1144026463994839116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 129207784521898) (lf 6125039689778361270292) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 85232590957989897410068490) (lf 109960223064088) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651925158) (lf 7527172400960118521908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709085573321) (lf 101166210785318) (lf 123709085573321) (lf 123709085573321)) (node (lf 991349) (lf 7674539171474529533974) (lf 991349) (lf 991349)))) (node (node (node (lf 1335431) (lf 3195163) (lf 7674593220167616217120) (lf 1335431)) (node (lf 10773348923200854310916) (lf 954873081225707592) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953526449) (lf 1080963974181027894) (lf 12953526449) (lf 12953526449)) (node (lf 999919527894007962) (lf 7231916385199915925512) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 112709673787525) (lf 3342661) (lf 7231979454286396899370) (lf 112709673787525)) (node (lf 24741897609229) (lf 1144014369366392856) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503843527) (lf 918844283200045128) (lf 15503843527) (lf 15503843527)) (node (lf 125909249589412) (lf 7453205258689818394636) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 12013707411) (lf 3375473) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 9371783753541599313964) (lf 12282405043) (lf 12282405043)) (node (lf 112713566560397) (lf 9371999948313946046548) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735787) (lf 7305649324896429572116) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1302559) (lf 8053260299) (lf 1302559) (lf 1302559)) (node (lf 12819325107) (lf 8412670159695316156468) (lf 12819325107) (lf 12819325107)) (node (lf 8855446076609772716176) (lf 6272523563778688778248) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023607) (lf 8191093041535610290198) (lf 2023607) (lf 2023607)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 8191237162221244547104) (lf 4630618117)) (node (lf 56628540203047) (lf 112159515148364) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161600707) (lf 8043735281518988918842) (lf 14161600707) (lf 14161600707)) (node (lf 15101321375) (lf 7674737322161552801800) (lf 15101321375) (lf 15101321375))) (node (node (lf 81605370723245044590002182) (lf 3440973) (lf 891817192172601406) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 1008916274136809496) (lf 3288719403) (lf 3288719403)) (node (lf 114912455614601) (lf 8634085142770878251080) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 909828289194442764) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980840614172431630340) (lf 3506553) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622771) (lf 954857687056285740) (lf 12416622771) (lf 12416622771)) (node (lf 7449731143) (lf 1053965466160939104) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762365821102) (lf 7231916391796985692180) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12819095707) (lf 864790093561856052) (lf 12819095707) (lf 12819095707)) (node (lf 1482925) (lf 8634103146174271488052) (lf 1482925) (lf 1482925)) (node (lf 1744981) (lf 7453151213295266594824) (lf 1744981) (lf 1744981)) (node (lf 140204243271902) (lf 891813891356016662) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 73735) (lf 3244337) (lf 891813892295540772) (lf 73735)) (node (lf 12416508041) (lf 1144037459715145824) (lf 12416508041) (lf 12416508041)) (node (lf 97926681079912863791333380) (lf 8043681241621995257920) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556703776) (lf 7453151215494289850380) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1187857) (lf 3391835) (lf 7453367415764194721854) (lf 1187857)) (node (lf 16040452267) (lf 1144030862041055256) (lf 16040452267) (lf 16040452267)) (node (lf 50032947060803) (lf 1144024264971583560) (lf 50032947060803) (lf 50032947060803)) (node (lf 1974501) (lf 7453160227091591118868) (lf 1974501) (lf 1974501))) (node (node (lf 10256632915856606773254) (lf 3539327) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503578662) (lf 7822239241346715402292) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 62128917192783) (lf 666607519493423112) (lf 62128917192783) (lf 62128917192783)) (node (lf 958547) (lf 7674728321559367811092) (lf 958547) (lf 958547))) (node (node (lf 123708011454623) (lf 900819990092513334) (lf 123708011454623) (lf 123708011454623)) (node (lf 96114251522628260181950494) (lf 7379562420672666271798) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1826967) (lf 828747002958528520) (lf 1826967) (lf 1826967)) (node (lf 3449251) (lf 6051252716781923729434) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286731) (lf 3326223) (lf 999900282681540634) (lf 286731)) (node (lf 15235080355) (lf 954868683179196480) (lf 15235080355) (lf 15235080355)) (node (lf 35738356162593) (lf 954863184614424630) (lf 35738356162593) (lf 35738356162593)) (node (lf 1558297154224275530) (lf 828752500516749320) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 106507) (lf 3309887) (lf 7305766428382346068006) (lf 106507)) (node (lf 90068884532267569981440010) (lf 918833285130780696) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1630279) (lf 9371972915721065496640) (lf 1630279) (lf 1630279)) (node (lf 15772442819) (lf 6272586616372495335436) (lf 15772442819) (lf 15772442819))) (node (node (lf 14027202705) (lf 3539301) (lf 14027202705) (lf 14027202705)) (node (lf 106114751766673) (lf 810742498980167724) (lf 106114751766673) (lf 106114751766673)) (node (lf 8634058124478159274122) (lf 8486511196778003169364) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574827) (lf 7010483405318030360596) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 981871590588432522) (lf 119855827861528) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9076653868811560468630) (lf 8486403092794760036404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 114912724066449) (lf 104465953628222) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023543) (lf 6493974572352735019030) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597579) (lf 3391773) (lf 7305703374689027883040) (lf 1597579)) (node (lf 15369281699) (lf 1026930672914726919) (lf 15369281699) (lf 15369281699)) (node (lf 869299194036617376) (lf 8412580091001303466042) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332690034719) (lf 891813890416492552) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 918828891648401546) (lf 3260743) (lf 7305793452179133595690) (lf 918828891648401546)) (node (lf 1351104630041640972) (lf 102262634922008) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 40136939708425) (lf 8634031099575349706824) (lf 40136939708425) (lf 40136939708425)) (node (lf 65428391780423) (lf 828753600296828940) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 14161207443) (lf 3539313) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 9371810775139363586092) (lf 12550856883) (lf 12550856883)) (node (lf 114362968260748) (lf 8486529214475047567450) (lf 114362968260748) (lf 114362968260748)) (node (lf 132507192058031) (lf 6494001592850987663380) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6375612447) (lf 810742500255236140) (lf 6375612447) (lf 6375612447)) (node (lf 12550824091) (lf 954862085102796852) (lf 12550824091) (lf 12550824091)) (node (lf 5704933395) (lf 7305541231908302716936) (lf 5704933395) (lf 5704933395)) (node (lf 25233924212) (lf 7674593214670058078230) (lf 25233924212) (lf 25233924212)))) (node (node (node (lf 9463472261) (lf 3326247) (lf 7674755349754201849888) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 116556286296075) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1613893) (lf 981886981401952314) (lf 1613893) (lf 1613893)) (node (lf 17114587355) (lf 8781587002582412951560) (lf 17114587355) (lf 17114587355))) (node (node (lf 1433745) (lf 3178833) (lf 891820490707484740) (lf 1433745)) (node (lf 3154468903) (lf 109959216431128) (lf 3154468903) (lf 3154468903)) (node (lf 14027399365) (lf 8855464086054305038408) (lf 14027399365) (lf 14027399365)) (node (lf 135805726941383) (lf 7305766414088694906892) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 116558232961156) (lf 3375485) (lf 116558232961156) (lf 116558232961156)) (node (lf 99517816152213) (lf 981879284820557868) (lf 99517816152213) (lf 99517816152213)) (node (lf 14966989007) (lf 1035953266674679908) (lf 14966989007) (lf 14966989007)) (node (lf 62129856716849) (lf 8781442893991406600212) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14966841503) (lf 954862086377865268) (lf 14966841503) (lf 14966841503)) (node (lf 35738356244527) (lf 1035926878395613236) (lf 35738356244527) (lf 35738356244527)) (node (lf 12544308434414017740820) (lf 5682272789415183171592) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1148553160883421374) (lf 1071957876451164182) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1122439) (lf 3391797) (lf 7674701308757696561188) (lf 1122439)) (node (lf 11879620745) (lf 1053968765702455398) (lf 11879620745) (lf 11879620745)) (node (lf 125907840311491) (lf 900825486644019264) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101206689) (lf 5682272791614206427148) (lf 15101206689) (lf 15101206689))) (node (node (lf 5435957261) (lf 3162463) (lf 8781541996272953114686) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 1053965465221333016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 58829979607107) (lf 954875279242330188) (lf 58829979607107) (lf 58829979607107)) (node (lf 1925227) (lf 6051225691885624573972) (lf 1925227) (lf 1925227))) (node (node (lf 819742003734659206) (lf 109960223064075) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957911) (lf 7379535397975390371892) (lf 101717107957911) (lf 101717107957911)) (node (lf 62127843418129) (lf 666609718516678668) (lf 62127843418129) (lf 62127843418129)) (node (lf 974899) (lf 7674737328758622568468) (lf 974899) (lf 974899))) (node (node (lf 123158188531870) (lf 100064618807350) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115691372703) (lf 864791192066850870) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967005383) (lf 7674539163777948139528) (lf 14967005383) (lf 14967005383)) (node (lf 3178761) (lf 828750302701420570) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548899) (lf 3227927) (lf 7674755346455666966554) (lf 548899)) (node (lf 1351717) (lf 1080969472745799744) (lf 1351717) (lf 1351717)) (node (lf 1441187619047604256) (lf 1008906380142968886) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610245066955) (lf 828753600028393480) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1155211) (lf 3440961) (lf 7453376409769309945894) (lf 1155211)) (node (lf 6862972516324592599178) (lf 1035926877187244056) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 98531217785703672605851654) (lf 1053947873974894656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603345245797105732) (lf 7305604284502109274124) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 1812111379) (lf 3391851) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607889) (lf 7822239236948668891180) (lf 132504104607889) (lf 132504104607889)) (node (lf 42336231399437) (lf 8634103163766457532500) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574767) (lf 7674566191972782178324) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2214813717) (lf 125353386082328) (lf 2214813717) (lf 2214813717)) (node (lf 105565532897460) (lf 7822338320538517733428) (lf 105565532897460) (lf 105565532897460)) (node (lf 132506252353737) (lf 1071961172771455038) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523800679) (lf 7305631311597431685142) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 7158066364012550996100) (lf 3522845) (lf 891813892027105312) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 1080973871060746312) (lf 15369347237) (lf 15369347237)) (node (lf 5033746499) (lf 8043681238323460374586) (lf 5033746499) (lf 5033746499)) (node (lf 12913153249393756454942) (lf 1071957875511640072) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 647185) (lf 3457353) (lf 882806693846089776) (lf 647185)) (node (lf 11611234469) (lf 981890277923356696) (lf 11611234469) (lf 11611234469)) (node (lf 1477224663142154248) (lf 8265123239698251857992) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 13208400242012121219110) (lf 7305676342096147333132) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1220629) (lf 3473779) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 8633977040986658373676) (lf 12550824083) (lf 12550824083)) (node (lf 5436465227) (lf 1035947769116541018) (lf 5436465227) (lf 5436465227)) (node (lf 131407411994831) (lf 7453232284685629177876) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 4228112407) (lf 1026915282100977708) (lf 4228112407) (lf 4228112407)) (node (lf 105015911211163) (lf 8634058110177997701172) (lf 105015911211163) (lf 105015911211163)) (node (lf 14698586323) (lf 5903624711100845686792) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640414) (lf 7231889371298733047830) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 10000375941) (lf 3260715) (lf 828755800930730020) (lf 10000375941)) (node (lf 15503581351) (lf 119855828107354) (lf 15503581351) (lf 15503581351)) (node (lf 46734412161093) (lf 9371972912422530613306) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 6051198665889813790732) (lf 17114587295) (lf 17114587295))) (node (node (lf 1695883) (lf 3342673) (lf 909835988728627270) (lf 1695883)) (node (lf 7449468967) (lf 1080976068271767576) (lf 7449468967) (lf 7449468967)) (node (lf 13490495625) (lf 8855473093253559795784) (lf 13490495625) (lf 13490495625)) (node (lf 9076870067985174806694) (lf 5903633724897170210836) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 116560313360516) (lf 3473789) (lf 116560313360516) (lf 116560313360516)) (node (lf 828761849185206420) (lf 1026915281094344748) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16040714443) (lf 1144039658134372452) (lf 16040714443) (lf 16040714443)) (node (lf 202317723467824) (lf 909828289731313684) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 53330676293663) (lf 1035926879402246196) (lf 53330676293663) (lf 53330676293663)) (node (lf 69823350956087) (lf 1080962874669400116) (lf 69823350956087) (lf 69823350956087)) (node (lf 117112149942421) (lf 6493929528659879837704) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227907) (lf 7305793441184017317910) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3522869) (lf 7453250308979743342630) (lf 1122313)) (node (lf 1351817) (lf 128651921129578) (lf 1351817) (lf 1351817)) (node (lf 112713432342661) (lf 8043735284817523802176) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181475939) (lf 6272568601973985820684) (lf 7181475939) (lf 7181475939))) (node (node (lf 3288604689) (lf 3342687) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446957) (lf 1053967664244621336) (lf 62126769446957) (lf 62126769446957)) (node (lf 99740291233317385788735498) (lf 1008918474770874444) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545428901930) (lf 828747003763834900) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 18143619751945) (lf 94567328481304) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841255) (lf 9371783757939645825076) (lf 105015642841255) (lf 105015642841255)) (node (lf 62128917192721) (lf 936825696159399948) (lf 62128917192721) (lf 62128917192721)) (node (lf 13651122103079349665842) (lf 8191264177221939052564) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1335331) (lf 900822189115768890) (lf 1335331) (lf 1335331)) (node (lf 140200551866551) (lf 8043681236124437119030) (lf 140200551866551) (lf 140200551866551)) (node (lf 16577716375) (lf 6493974564656153624584) (lf 16577716375) (lf 16577716375)) (node (lf 3293449) (lf 7674566195271317061658) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3408153) (lf 7674584212968361459744) (lf 1204357)) (node (lf 55528894341157) (lf 1144019867529101376) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575585) (lf 9371972910223507357750) (lf 12953575585) (lf 12953575585)) (node (lf 122060489244874) (lf 6494019600652427411464) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 1155085) (lf 3547567) (lf 882806693443436586) (lf 1155085)) (node (lf 8633913991695749628042) (lf 1144013269854748696) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13490512067) (lf 8043699260418551283784) (lf 13490512067) (lf 13490512067)) (node (lf 15369789637) (lf 828750301761896460) (lf 15369789637) (lf 15369789637))) (node (node (lf 3422740499) (lf 3162479) (lf 3422740499) (lf 3422740499)) (node (lf 3959857203) (lf 7084387488397454164012) (lf 3959857203) (lf 3959857203)) (node (lf 1495237412451287052) (lf 8634112170965712289876) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 110620845065368920025317422) (lf 6272631656766815633428) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 156132798840852) (lf 128652189450264) (lf 156132798840852) (lf 156132798840852)) (node (lf 1414164371814629418) (lf 918833288083767348) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8265082710607389065360) (lf 5682227753418909384712) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2089207) (lf 6493992586751244533782) (lf 2089207) (lf 2089207)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 7305766425083811184672) (lf 2483101701)) (node (lf 125905692565637) (lf 109960491892808) (lf 125905692565637) (lf 125905692565637)) (node (lf 13624713411) (lf 8633977048683239768122) (lf 13624713411) (lf 13624713411)) (node (lf 15101321435) (lf 8781505937789120135176) (lf 15101321435) (lf 15101321435))) (node (node (lf 385031) (lf 3244363) (lf 7674728336952530599984) (lf 385031)) (node (lf 11879686285) (lf 1144019866924613656) (lf 11879686285) (lf 11879686285)) (node (lf 13490512069) (lf 981894677983346760) (lf 13490512069) (lf 13490512069)) (node (lf 16577847527) (lf 7305703363693911605260) (lf 16577847527) (lf 16577847527))) (node (node (lf 5704458261) (lf 3408249) (lf 5704458261) (lf 5704458261)) (node (lf 1387172460461703204) (lf 8265096202707324796972) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 5302214727) (lf 8634103170363527299168) (lf 5302214727) (lf 5302214727)) (node (lf 140203773452495) (lf 6494019607249497178132) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10805829783) (lf 94566053412875) (lf 10805829783) (lf 10805829783)) (node (lf 1532085) (lf 8634085131775761973300) (lf 1532085) (lf 1532085)) (node (lf 1728707) (lf 828743704423596040) (lf 1728707) (lf 1728707)) (node (lf 140204310388959) (lf 7305703369191469744150) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 13221666949) (lf 3457325) (lf 828759099465662500) (lf 13221666949)) (node (lf 12416508069) (lf 1053965465221333003) (lf 12416508069) (lf 12416508069)) (node (lf 55531042086981) (lf 1080966173204283450) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556818512) (lf 828743704692031500) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1433759) (lf 3473749) (lf 936859785516154954) (lf 1433759)) (node (lf 12819243183) (lf 1035944469373550616) (lf 12819243183) (lf 12819243183)) (node (lf 14027399305) (lf 1053952272021405768) (lf 14027399305) (lf 14027399305)) (node (lf 16175128777) (lf 6493929535256949604372) (lf 16175128777) (lf 16175128777))) (node (node (lf 84022336846697872777953286) (lf 3383707) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 30239992635415) (lf 9371999926323713490988) (lf 30239992635415) (lf 30239992635415)) (node (lf 1712209) (lf 1144040757646000230) (lf 1712209) (lf 1712209)) (node (lf 16174948529) (lf 7305766418486741418004) (lf 16174948529) (lf 16174948529))) (node (node (lf 6510092321) (lf 98965375615028) (lf 6510092321) (lf 6510092321)) (node (lf 69823216672815) (lf 8264979114614571089974) (lf 69823216672815) (lf 69823216672815)) (node (lf 1728711) (lf 7674521149379438624776) (lf 1728711) (lf 1728711)) (node (lf 3318163) (lf 7453376400973216923670) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760533807327459983364) (lf 3359035) (lf 855785095410728998) (lf 79791760533807327459983364)) (node (lf 1515657) (lf 131950724448368) (lf 1515657) (lf 1515657)) (node (lf 125907840311429) (lf 9371900858127027437632) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913024067) (lf 7305586270103599759372) (lf 6913024067) (lf 6913024067))) (node (node (lf 10805715085) (lf 3490145) (lf 10805715085) (lf 10805715085)) (node (lf 11216124835161333678124) (lf 1144040757645852696) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 129206375243971) (lf 1035940072535146572) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411765419) (lf 7674539170375017906196) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 6107160603) (lf 100064886702104) (lf 6107160603) (lf 6107160603)) (node (lf 135802505322663) (lf 8412580087702768582708) (lf 135802505322663) (lf 135802505322663)) (node (lf 101553901350691461298454544) (lf 720660610626617370) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859795) (lf 5903651740395191353366) (lf 1859795) (lf 1859795))) (node (node (lf 2886000675) (lf 1035930177937129530) (lf 2886000675) (lf 2886000675)) (node (lf 140200551833759) (lf 8855337975369133785142) (lf 140200551833759) (lf 140200551833759)) (node (lf 1745097) (lf 7305631303900850290696) (lf 1745097) (lf 1745097)) (node (lf 3244301) (lf 828753601236353050) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 286725) (lf 3244303) (lf 891813891624452122) (lf 286725)) (node (lf 15235063971) (lf 102263910498362) (lf 15235063971) (lf 15235063971)) (node (lf 9371810785588483047582) (lf 8412670160794827784246) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 52232909905947) (lf 6125057697579801018376) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 13490004101) (lf 3522875) (lf 999900283486847014) (lf 13490004101)) (node (lf 58827831861283) (lf 837768490630152216) (lf 58827831861283) (lf 58827831861283)) (node (lf 8412670170696942895236) (lf 9371954901322555981888) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772475619) (lf 5903651734897633214476) (lf 15772475619) (lf 15772475619))) (node (node (lf 14026940553) (lf 3424613) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607919) (lf 7379508371979579588652) (lf 132504104607919) (lf 132504104607919)) (node (lf 8634004080183119200394) (lf 981901275053113428) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1071985919098699946) (lf 6272613642368306118676) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 120409073901723) (lf 112159246352408) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361651925142) (lf 7822320306140008218676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132506252353743) (lf 855777395541000234) (lf 132506252353743) (lf 132506252353743)) (node (lf 958565) (lf 8191048005539336503318) (lf 958565) (lf 958565)))) (node (node (node (lf 1597575) (lf 3244315) (lf 828755800662294560) (lf 1597575)) (node (lf 10773348927598900822020) (lf 954873077803057163) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953526433) (lf 1144014369366933558) (lf 12953526433) (lf 12953526433)) (node (lf 1826911) (lf 7305703361494888349704) (lf 1826911) (lf 1826911))) (node (node (lf 774698310208405636) (lf 3162439) (lf 7453340383171314171946) (lf 774698310208405636)) (node (lf 26941055082509) (lf 864793387331960856) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486430125394151096454) (lf 8043735289215570313288) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 7674566187574735667212) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 3408241) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 7822284272944942678060) (lf 12550840499) (lf 12550840499)) (node (lf 114912724033677) (lf 1080980466855444564) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090831) (lf 7674584206371291693076) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2214846491) (lf 9329115160) (lf 2214846491) (lf 2214846491)) (node (lf 12819325099) (lf 8486457135990288580660) (lf 12819325099) (lf 12819325099)) (node (lf 1728595) (lf 6493884492663606050824) (lf 1728595) (lf 1728595)) (node (lf 206716307161204) (lf 828753600967917590) (lf 206716307161204) (lf 206716307161204)))) (node (node (node (lf 2483200005) (lf 3227943) (lf 8781532972581023940640) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 1008922873824018516) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15235342531) (lf 8412670162993851039802) (lf 15235342531) (lf 15235342531)) (node (lf 140202833862863) (lf 8191246156226359771144) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1187979) (lf 3457357) (lf 909831590682116158) (lf 1187979)) (node (lf 3288719399) (lf 1026930672914726936) (lf 3288719399) (lf 3288719399)) (node (lf 1646791) (lf 1008916275747618888) (lf 1646791) (lf 1646791)) (node (lf 131407143526599) (lf 936849886958714892) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 117110136283283) (lf 3539321) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740181) (lf 9371900847131911159852) (lf 101716973740181) (lf 101716973740181)) (node (lf 7449862223) (lf 9371999954911015813216) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762097385646) (lf 7305703368091958116372) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14966579355) (lf 900818890580885556) (lf 14966579355) (lf 14966579355)) (node (lf 105565599989932) (lf 1026919679140855860) (lf 105565599989932) (lf 105565599989932)) (node (lf 46734814781461) (lf 7674512142180183867400) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204243271870) (lf 909828289865531414) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 188423) (lf 3260721) (lf 936849888569327652) (lf 188423)) (node (lf 1515687) (lf 125353386246244) (lf 1515687) (lf 1515687)) (node (lf 97926681115943859833552900) (lf 8265042170506912530496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101321425) (lf 7674512144379207122956) (lf 15101321425) (lf 15101321425))) (node (node (lf 1140957193) (lf 3440987) (lf 7674728344649111994430) (lf 1140957193)) (node (lf 12819226791) (lf 1008926169741606936) (lf 12819226791) (lf 12819226791)) (node (lf 58829979623499) (lf 8412670172889455689804) (lf 58829979623499) (lf 58829979623499)) (node (lf 1876169) (lf 7674521155976508391444) (lf 1876169) (lf 1876169))) (node (node (lf 100615985488019) (lf 9059893259) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512784544503578646) (lf 8412535051706494795828) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53331750395977) (lf 720650715021967368) (lf 53331750395977) (lf 53331750395977)) (node (lf 958515) (lf 8191237155624174780436) (lf 958515) (lf 958515))) (node (node (lf 123708011454609) (lf 954863185621057590) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691405495) (lf 7822284278442500816950) (lf 106115691405495) (lf 106115691405495)) (node (lf 2023623) (lf 7231817306008113594376) (lf 2023623) (lf 2023623)) (node (lf 3482023) (lf 6125039693076896153626) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548875) (lf 3195157) (lf 7305793443383040573466) (lf 548875)) (node (lf 12013887651) (lf 981890280943468608) (lf 12013887651) (lf 12013887651)) (node (lf 1441187619047604256) (lf 9371900852629469298742) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1558297154224275482) (lf 7231862342004387381256) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 221195) (lf 3350935) (lf 7305793449980110340134) (lf 221195)) (node (lf 129205167038635) (lf 954862082686615576) (lf 129205167038635) (lf 129205167038635)) (node (lf 56629748359235) (lf 8634112159970596012096) (lf 56629748359235) (lf 56629748359235)) (node (lf 15772442787) (lf 828747003226963980) (lf 15772442787) (lf 15772442787))) (node (node (lf 7674638256168252833928) (lf 3408231) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953460881) (lf 6863008545114027376684) (lf 12953460881) (lf 12953460881)) (node (lf 1679437) (lf 1008922872817385556) (lf 1679437) (lf 1679437)) (node (lf 62129856929871) (lf 7231844334202947633172) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 981886983952621706) (lf 119856096296984) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12416639157) (lf 8633977045384704884788) (lf 12416639157) (lf 12416639157)) (node (lf 132506252353741) (lf 114361558278224) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523817079) (lf 828750302432985110) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1335443) (lf 3440925) (lf 7674638256163890004000) (lf 1335443)) (node (lf 125905692565667) (lf 1026930672914726923) (lf 125905692565667) (lf 125905692565667)) (node (lf 1597507) (lf 8486367067296275890234) (lf 1597507) (lf 1597507)) (node (lf 69825498701903) (lf 909828288926007304) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 918828891447050372) (lf 3293511) (lf 8781532978078582079530) (lf 918828891447050372)) (node (lf 1351106279510409228) (lf 1144016568389681176) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535120453641) (lf 8855392028460266979400) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808136231) (lf 7305658327697637818380) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 12013756563) (lf 3359091) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 7822320301741961707564) (lf 12282388643) (lf 12282388643)) (node (lf 112713499443340) (lf 8855464095949909688410) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203907735759) (lf 828753600833699860) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080595991) (lf 819749699509993516) (lf 2080595991) (lf 2080595991)) (node (lf 12550758555) (lf 9371900851529957670964) (lf 12550758555) (lf 12550758555)) (node (lf 6107586627) (lf 7453115184498247565320) (lf 6107586627) (lf 6107586627)) (node (lf 3113076) (lf 8191102048734865047574) (lf 3113076) (lf 3113076)))) (node (node (node (lf 10000343173) (lf 3162411) (lf 8191291205416773091360) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 116557561659476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55530236715075) (lf 1008908579166224442) (lf 55530236715075) (lf 55530236715075)) (node (lf 14967070879) (lf 5534689831825006821388) (lf 14967070879) (lf 14967070879))) (node (node (lf 1695889) (lf 3211601) (lf 909834889216999492) (lf 1695889)) (node (lf 4228243499) (lf 1144024264971190296) (lf 4228243499) (lf 4228243499)) (node (lf 14027399365) (lf 1026930674257133640) (lf 14027399365) (lf 14027399365)) (node (lf 135805726941351) (lf 7674737324360576057356) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 116560313360530) (lf 3391869) (lf 116560313360530) (lf 116560313360530)) (node (lf 12416622757) (lf 8634085127377715462188) (lf 12416622757) (lf 12416622757)) (node (lf 16040730831) (lf 1053967665184194660) (lf 16040730831) (lf 16040730831)) (node (lf 202317723713616) (lf 855785094202769428) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 8191210140627843104918) (lf 981883683873701940) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356244511) (lf 9371981916323250487348) (lf 35738356244511) (lf 35738356244511)) (node (lf 1531287650685190164) (lf 5903633718300100444168) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3162371) (lf 7231979443291280621590) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1237127) (lf 3424565) (lf 7674737337554715590692) (lf 1237127)) (node (lf 1450149) (lf 1080990363466727526) (lf 1450149) (lf 1450149)) (node (lf 125908377182403) (lf 9371846814931498893376) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709957996704) (lf 5903633720499123699724) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 2214731785) (lf 3244383) (lf 8781587032269226901566) (lf 2214731785)) (node (lf 1450033) (lf 1080987063388209176) (lf 1450033) (lf 1450033)) (node (lf 99739700883462732043010058) (lf 9371900864724097204300) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 6125012668180596998164) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 18143619768341) (lf 123154362793995) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091751) (lf 7822257255745224917044) (lf 105015777091751) (lf 105015777091751)) (node (lf 62128917192777) (lf 720652914045222924) (lf 62128917192777) (lf 62128917192777)) (node (lf 811091) (lf 8191246162823429537812) (lf 811091) (lf 811091))) (node (node (lf 1008911880453079184) (lf 100064887242806) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200686117047) (lf 9371810780636921724982) (lf 140200686117047) (lf 140200686117047)) (node (lf 14967005335) (lf 6051252706886319079432) (lf 14967005335) (lf 14967005335)) (node (lf 3211529) (lf 7010483408616565243930) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 828752502127362080) (lf 77978150488493595035746308)) (node (lf 29140078338083) (lf 105562176946240) (lf 29140078338083) (lf 29140078338083)) (node (lf 175926222913568) (lf 9371954895824997842998) (lf 175926222913568) (lf 175926222913568)) (node (lf 122610245066907) (lf 7231871349203642138632) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1269899) (lf 3473729) (lf 7674737338654227218470) (lf 1269899)) (node (lf 8633859947400709554314) (lf 1053941275965161496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736542807803314182) (lf 9371999937318829768768) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1603345245797105700) (lf 7674539165976971395084) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 3422724115) (lf 3441003) (lf 3422724115) (lf 3422724115)) (node (lf 8855301943827497320592) (lf 8633895976193365557292) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 44535388872717) (lf 8855464092651374805076) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324327) (lf 8191075026037589147668) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214813709) (lf 125353654517784) (lf 2214813709) (lf 2214813709)) (node (lf 1531963) (lf 8412634130898297126964) (lf 1531963) (lf 1531963)) (node (lf 123709085524113) (lf 936856482484977732) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523800631) (lf 7674566193072293806102) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1089541) (lf 3178785) (lf 936849888300892192) (lf 1089541)) (node (lf 12148056197) (lf 109959216431111) (lf 12148056197) (lf 12148056197)) (node (lf 5570617411) (lf 8265042167208377647162) (lf 5570617411) (lf 5570617411)) (node (lf 105785658228184424664121374) (lf 7231979435594699227144) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 253963) (lf 3490121) (lf 891813893100847152) (lf 253963)) (node (lf 95119232770189) (lf 1026926274868150296) (lf 95119232770189) (lf 95119232770189)) (node (lf 1477224663142137864) (lf 8412697192288196706376) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16040911075) (lf 7453250294686092181516) (lf 16040911075) (lf 16040911075))) (node (node (lf 3556941843) (lf 3506547) (lf 3556941843) (lf 3556941843)) (node (lf 6863008549520194945170) (lf 900814491527741484) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5436465223) (lf 1053962167626055770) (lf 5436465223) (lf 5436465223)) (node (lf 131407411994799) (lf 7674593213570546450452) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 6375596055) (lf 1035922481355735084) (lf 6375596055) (lf 6375596055)) (node (lf 102816351084699) (lf 8855419039062914973748) (lf 102816351084699) (lf 102816351084699)) (node (lf 14295916739) (lf 6051198663690790535176) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563640382) (lf 7453250300183650320406) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 11074117765) (lf 3309867) (lf 7231889378995314442276) (lf 11074117765)) (node (lf 15503646887) (lf 119856096542810) (lf 15503646887) (lf 15503646887)) (node (lf 55530505183301) (lf 1035930176930496570) (lf 55530505183301) (lf 55530505183301)) (node (lf 9371954918371161129118) (lf 6124985642184786214924) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1302663) (lf 3375445) (lf 936857586492899398) (lf 1302663)) (node (lf 7449600047) (lf 112158239719448) (lf 7449600047) (lf 7449600047)) (node (lf 13490495625) (lf 1035937873511891016) (lf 13490495625) (lf 13490495625)) (node (lf 16175128805) (lf 6051207677487115059220) (lf 16175128805) (lf 16175128805))) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 8634112148975479734316) (lf 1499191) (lf 1499191)) (node (lf 14966972615) (lf 1053968764695822438) (lf 14966972615) (lf 14966972615)) (node (lf 16175194321) (lf 936849887495585812) (lf 16175194321) (lf 16175194321))) (node (node (lf 4362346521) (lf 98964099989511) (lf 4362346521) (lf 4362346521)) (node (lf 69823350956079) (lf 1144013269855305780) (lf 69823350956079) (lf 69823350956079)) (node (lf 14295802005) (lf 828744803935240200) (lf 14295802005) (lf 14295802005)) (node (lf 3252619) (lf 7674728322658879438870) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40133852209157) (lf 3359031) (lf 828759099599880230) (lf 40133852209157)) (node (lf 12416589961) (lf 128650914381835) (lf 12416589961) (lf 12416589961)) (node (lf 125908377215173) (lf 8412670166292385923136) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778806339) (lf 6493929530858903093260) (lf 6778806339) (lf 6778806339))) (node (node (lf 5436088337) (lf 3375457) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672337) (lf 125352379449368) (lf 62125695672337) (lf 62125695672337)) (node (lf 120410416455883) (lf 8486529206778466173004) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630361895557480490) (lf 7010456383720266088468) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1261025489527685140) (lf 98965106622488) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 105015642841239) (lf 7379562419573154644020) (lf 105015642841239) (lf 105015642841239)) (node (lf 101553310987325458780586000) (lf 891794097932124180) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023651) (lf 8781559987581718446100) (lf 2023651) (lf 2023651))) (node (node (lf 2617548835) (lf 954865381221548043) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866543) (lf 8265042165009354391606) (lf 140200551866543) (lf 140200551866543)) (node (lf 16577519767) (lf 828750301493461000) (lf 16577519767) (lf 16577519767)) (node (lf 3326217) (lf 6272631660065350516762) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3424537) (lf 828753601639006240) (lf 1335429)) (node (lf 55528357404677) (lf 1144019866924613643) (lf 55528357404677) (lf 55528357404677)) (node (lf 106115691389105) (lf 1035927977907241014) (lf 106115691389105) (lf 106115691389105)) (node (lf 122060489244826) (lf 828755799051681800) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 5167489029) (lf 3178821) (lf 891813892698193962) (lf 5167489029)) (node (lf 1417261) (lf 837769590141796376) (lf 1417261) (lf 1417261)) (node (lf 15503794375) (lf 8412634141893413404744) (lf 15503794375) (lf 15503794375)) (node (lf 15369789605) (lf 7010483400919983849484) (lf 15369789605) (lf 15369789605))) (node (node (lf 5570224147) (lf 3285391) (lf 5570224147) (lf 5570224147)) (node (lf 3557187619) (lf 7379535393577343860780) (lf 3557187619) (lf 3557187619)) (node (lf 1495239061920055308) (lf 1035944470581657684) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 110621361578709332567638062) (lf 6493992585651732906004) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 156132798840844) (lf 131950455947288) (lf 156132798840844) (lf 156132798840844)) (node (lf 1414164371814629402) (lf 9371864822732938641460) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8855378520966094717072) (lf 5903588682303826657288) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114783927) (lf 7231862349700968775702) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 7674701306558673305632) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 1144024265575612488) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161584323) (lf 900822188109135930) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862875) (lf 7674728314962298044424) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 385055) (lf 3293515) (lf 8191237171017337569328) (lf 385055)) (node (lf 11611185293) (lf 918844280247222296) (lf 11611185293) (lf 11611185293)) (node (lf 110514274869385) (lf 9371927884122838220872) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 855785093665898508) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801155093) (lf 3424633) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387172460461703188) (lf 8412670155297269645356) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6375989323) (lf 1026943868396666976) (lf 6375989323) (lf 6375989323)) (node (lf 9372026984762366017742) (lf 828755799856988180) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12819112095) (lf 94567329103916) (lf 12819112095) (lf 12819112095)) (node (lf 1532077) (lf 1008905280631341108) (lf 1532077) (lf 1532077)) (node (lf 1728659) (lf 7010429355525432049672) (lf 1728659) (lf 1728659)) (node (lf 140204310388927) (lf 7674638250666331865110) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13221798021) (lf 3522861) (lf 7305703376888051138596) (lf 13221798021)) (node (lf 1368229) (lf 1080987064931844192) (lf 1368229) (lf 1368229)) (node (lf 55530505150469) (lf 1144016568390189114) (lf 55530505150469) (lf 55530505150469)) (node (lf 193520556818464) (lf 7010429357724455305228) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1695903) (lf 3490133) (lf 999913478834339920) (lf 1695903)) (node (lf 16040468655) (lf 1053958868151468056) (lf 16040468655) (lf 16040468655)) (node (lf 1646729) (lf 9371999941716876279880) (lf 1646729) (lf 1646729)) (node (lf 1974503) (lf 828744804740546580) (lf 1974503) (lf 1974503))) (node (node (lf 10256524826167014998022) (lf 3408255) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638307581975) (lf 1080958476622889004) (lf 34638307581975) (lf 34638307581975)) (node (lf 44535523156041) (lf 1080992561483350122) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507124760752) (lf 7674701299961603538964) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 53330676293657) (lf 1144013270459334708) (lf 53330676293657) (lf 53330676293657)) (node (lf 96111964126363120197550110) (lf 8412553067204515938358) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1728663) (lf 8191029983444245594120) (lf 1728663) (lf 1728663)) (node (lf 3326211) (lf 7674737329858134196246) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740205138888510980100) (lf 3391803) (lf 882806693175001126) (lf 9740205138888510980100)) (node (lf 828759099600830600) (lf 139647037456504) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 125908377182341) (lf 981890279936835648) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504023779) (lf 7453160222693544607756) (lf 15504023779) (lf 15504023779))) (node (node (lf 11879456909) (lf 3514795) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795126800) (lf 128650914381848) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 129207314784459) (lf 1053954471044661324) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857656139978) (lf 8191048004439824875540) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 6107389979) (lf 102263641554968) (lf 6107389979) (lf 6107389979)) (node (lf 135802505322647) (lf 8633941016587685855284) (lf 135802505322647) (lf 135802505322647)) (node (lf 114912858317001) (lf 765696606900404250) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859763) (lf 828747003898052630) (lf 1859763) (lf 1859763))) (node (node (lf 3422871587) (lf 1053944576715079738) (lf 3422871587) (lf 3422871587)) (node (lf 7084410014100092207262) (lf 900819989085880374) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1843401) (lf 7453205256490795139080) (lf 1843401) (lf 1843401)) (node (lf 3293453) (lf 7305658335394219212826) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 548869) (lf 3260687) (lf 909828290133966874) (lf 548869)) (node (lf 11476983971) (lf 1144016569262653498) (lf 11476983971) (lf 11476983971)) (node (lf 9371806279240076607646) (lf 8486457137089800208438) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 52232909840411) (lf 6272631650169745866760) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 13490069641) (lf 3244351) (lf 1071957877524906022) (lf 13490069641)) (node (lf 90067113590792198824411146) (lf 864790088797028376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8412670172895966150788) (lf 8634103152771341254720) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007363) (lf 6051225687487578062860) (lf 15504007363) (lf 15504007363))) (node (node (lf 11879587985) (lf 3457381) (lf 11879587985) (lf 11879587985)) (node (lf 12953460909) (lf 8412526040109193527340) (lf 12953460909) (lf 12953460909)) (node (lf 8634058124478226456714) (lf 9371927890719907987540) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1957999) (lf 6493974571253223391252) (lf 1957999) (lf 1957999))) (node (node (lf 120409073868947) (lf 116557292929048) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076626847213796245654) (lf 8043681235024925491252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709085556937) (lf 1071950177655177258) (lf 123709085556937) (lf 123709085556937)) (node (lf 958549) (lf 6051252714582900473878) (lf 958549) (lf 958549)))) (node (node (node (lf 1204363) (lf 3277083) (lf 7305676353091263610912) (lf 1204363)) (node (lf 11611185315) (lf 954873081494143048) (lf 11611185315) (lf 11611185315)) (node (lf 12953460897) (lf 7379562422871689527354) (lf 12953460897) (lf 12953460897)) (node (lf 53332690034767) (lf 855785093397463048) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 918813498284261508) (lf 3211591) (lf 7674701312056231444522) (lf 918813498284261508)) (node (lf 1351106279510458404) (lf 900822184887795736) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1646665) (lf 8412670170690432434248) (lf 1646665) (lf 1646665)) (node (lf 61029808365639) (lf 828752500785184780) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10403111059) (lf 3457393) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 8633941012189639344172) (lf 12148170915) (lf 12148170915)) (node (lf 114362968260804) (lf 1144030862041350228) (lf 114362968260804) (lf 114362968260804)) (node (lf 132507192090799) (lf 8191093040436098662420) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2214846487) (lf 139647037456408) (lf 2214846487) (lf 2214846487)) (node (lf 12819325083) (lf 8634031088580233429044) (lf 12819325083) (lf 12819325083)) (node (lf 6107603027) (lf 828739306377019400) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161204) (lf 7231871356900223533078) (lf 206716307161204) (lf 206716307161204)))) (node (node (node (lf 4630683653) (lf 3260711) (lf 7674737335355692335136) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 1035944471588290644) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161633475) (lf 954865383637680186) (lf 14161633475) (lf 14161633475)) (node (lf 140202833862815) (lf 8781541966586139164680) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1187975) (lf 3490125) (lf 936853188446388286) (lf 1187975)) (node (lf 4228259887) (lf 1035937872303685656) (lf 4228259887) (lf 4228259887)) (node (lf 13490512009) (lf 8486529204579442917448) (lf 13490512009) (lf 13490512009)) (node (lf 131407143526567) (lf 1071957875780075532) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 117110136283269) (lf 3187075) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170917) (lf 8486484153190006341676) (lf 12148170917) (lf 12148170917)) (node (lf 14027448523) (lf 1080987063925211232) (lf 14027448523) (lf 14027448523)) (node (lf 9372022478413690945710) (lf 7453277320681902964756) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12819095703) (lf 918833289358835764) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 9371972909123995729972) (lf 1564735) (lf 1564735)) (node (lf 1531287650685304900) (lf 8191020976244990836744) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 140204243140798) (lf 936849887629803542) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 319495) (lf 3309873) (lf 7231979450987862016036) (lf 319495)) (node (lf 1368201) (lf 125352379449355) (lf 1368201) (lf 1368201)) (node (lf 97926681115943860034904068) (lf 8412616123096857378880) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15101321377) (lf 8191020978444014092300) (lf 15101321377) (lf 15101321377))) (node (node (lf 2214731789) (lf 3473755) (lf 8781532989073698357310) (lf 2214731789)) (node (lf 16040452263) (lf 119854821228568) (lf 16040452263) (lf 16040452263)) (node (lf 50033081278531) (lf 8486457149184428113996) (lf 50033081278531) (lf 50033081278531)) (node (lf 1974473) (lf 8191029990041315360788) (lf 1974473) (lf 1974473))) (node (node (lf 12282159251) (lf 98965106622475) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091763) (lf 8633895980591412068404) (lf 105015777091763) (lf 105015777091763)) (node (lf 62127843418185) (lf 891787500862357512) (lf 62127843418185) (lf 62127843418185)) (node (lf 974947) (lf 8781532965983954173972) (lf 974947) (lf 974947))) (node (node (lf 105563922088080) (lf 1008906381149601846) (lf 105563922088080) (lf 105563922088080)) (node (lf 140200686117051) (lf 8412580088802280210486) (lf 140200686117051) (lf 140200686117051)) (node (lf 1630359) (lf 7305604282303086018568) (lf 1630359) (lf 1630359)) (node (lf 3514795) (lf 6272613645666841002010) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3162391) (lf 7453376403172240179226) (lf 286739)) (node (lf 15235113123) (lf 1008911878707740736) (lf 15235113123) (lf 15235113123)) (node (lf 175926223028272) (lf 981884782378696758) (lf 175926223028272) (lf 175926223028272)) (node (lf 1558297154224209946) (lf 7674584199774221926408) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 352267) (lf 3375425) (lf 7674728331454972461094) (lf 352267)) (node (lf 129204361715875) (lf 981883680853491736) (lf 129204361715875) (lf 129204361715875)) (node (lf 56630151028807) (lf 1035933475465379904) (lf 56630151028807) (lf 56630151028807)) (node (lf 8634112179769926238370) (lf 7010456379322219577356) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1204243) (lf 3457383) (lf 1204243) (lf 1204243)) (node (lf 16174817457) (lf 7084369473998944649260) (lf 16174817457) (lf 16174817457)) (node (lf 44535388921925) (lf 9371954912317672259668) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574823) (lf 7305631310497920057364) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 981886983751221386) (lf 123154362794008) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12953526455) (lf 900818889574252596) (lf 12953526455) (lf 12953526455)) (node (lf 123709085556881) (lf 130854232694894) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147495) (lf 7010483406417541988374) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1597587) (lf 3473693) (lf 855785095008075808) (lf 1597587)) (node (lf 12148121765) (lf 1035937874518523976) (lf 12148121765) (lf 12148121765)) (node (lf 4765294659) (lf 864793391090106426) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701855) (lf 936849886690279432) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 253969) (lf 3342663) (lf 8781587021274110623786) (lf 253969)) (node (lf 97318390292645) (lf 900825483422728216) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 954873080219074632) (lf 44535120437257) (lf 44535120437257)) (node (lf 65427854647335) (lf 7453232280287582666764) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 14161240211) (lf 3391859) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 8043681230626878980140) (lf 12282388627) (lf 12282388627)) (node (lf 114362968211596) (lf 1026940569861783642) (lf 114362968211596) (lf 114362968211596)) (node (lf 140203907735727) (lf 7231871355800711905300) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 4228112411) (lf 900814488306286599) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276715) (lf 8412697181293080428596) (lf 105015911276715) (lf 105015911276715)) (node (lf 6107586579) (lf 5534689829625983565832) (lf 6107586579) (lf 6107586579)) (node (lf 2089087) (lf 6494019608349008805910) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074084997) (lf 3195179) (lf 828753601907441700) (lf 11074084997)) (node (lf 12282290339) (lf 1026940571136852058) (lf 12282290339) (lf 12282290339)) (node (lf 55530505150531) (lf 9371954898024021098554) (lf 55530505150531) (lf 55530505150531)) (node (lf 140202699612367) (lf 5682263784414951669772) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1302667) (lf 3244369) (lf 936856486981271620) (lf 1302667)) (node (lf 7449468971) (lf 954875276826345496) (lf 7449468971) (lf 7449468971)) (node (lf 114912455598217) (lf 9371972920119112007752) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407143297191) (lf 7674755338759085572108) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 954862087049461892) (lf 3416479) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416622741) (lf 1008900882584829996) (lf 12416622741) (lf 12416622741)) (node (lf 13893198023) (lf 9371999957110039068772) (lf 13893198023) (lf 13893198023)) (node (lf 202317723713584) (lf 882806691967041556) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1318945) (lf 981883684142137396) (lf 1318945) (lf 1318945)) (node (lf 69823350956091) (lf 1053941276905127988) (lf 69823350956091) (lf 69823350956091)) (node (lf 14295916741) (lf 6051207670890045292552) (lf 14295916741) (lf 14295916741)) (node (lf 3187075) (lf 7305766419586253045782) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1368199) (lf 3473717) (lf 828755801064947750) (lf 1368199)) (node (lf 12416491657) (lf 126452897874022) (lf 12416491657) (lf 12416491657)) (node (lf 117111747322053) (lf 8633995066380284166208) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859683) (lf 6051207673089068548108) (lf 1859683) (lf 1859683))) (node (node (lf 3288473609) (lf 3277151) (lf 8191246189211708604484) (lf 3288473609)) (node (lf 62126769446959) (lf 123153356161048) (lf 62126769446959) (lf 62126769446959)) (node (lf 99740291179273090748661770) (lf 981896877006602316) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098570) (lf 6272586620770541846548) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 13745439023113) (lf 126452897726475) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091735) (lf 8043618184630142189620) (lf 105015777091735) (lf 105015777091735)) (node (lf 53331750363153) (lf 792710508083281932) (lf 53331750363153) (lf 53331750363153)) (node (lf 811059) (lf 8781541973183208931348) (lf 811059) (lf 811059))) (node (node (lf 1008911880453079184) (lf 1144014370239397942) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200686117039) (lf 7527172402059630149686) (lf 140200686117039) (lf 140200686117039)) (node (lf 14161600663) (lf 6125039683181291503624) (lf 14161600663) (lf 14161600663)) (node (lf 3227913) (lf 7231844337501482516506) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3293463) (lf 7010501426313609642016) (lf 1106053)) (node (lf 55528357404707) (lf 105561169854475) (lf 55528357404707) (lf 55528357404707)) (node (lf 12953575609) (lf 8634103147273783115830) (lf 12953575609) (lf 12953575609)) (node (lf 122610245001371) (lf 7305658325498614562824) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1400971) (lf 3506497) (lf 828759099868315690) (lf 1400971)) (node (lf 8633913991695816810634) (lf 1080962874132037656) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12027736546106405347334) (lf 1080969471739166784) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13134604253569890156580) (lf 6051252709085342334988) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 5570207763) (lf 3457387) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 819749698234925100) (lf 1466419) (lf 1466419)) (node (lf 1495239061920104516) (lf 1026937271326900308) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 61030076833839) (lf 8781370836397368541204) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1812111373) (lf 126452897726488) (lf 1812111373) (lf 1812111373)) (node (lf 34638576050203) (lf 8486421107193269551156) (lf 34638576050203) (lf 34638576050203)) (node (lf 132506252353681) (lf 5460866824533992112136) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986798647) (lf 8191075027137100775446) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 872488965) (lf 3244321) (lf 999900283084193824) (lf 872488965)) (node (lf 15369412773) (lf 109960223457352) (lf 15369412773) (lf 15369412773)) (node (lf 6644359235) (lf 8412616119798322495546) (lf 6644359235) (lf 6644359235)) (node (lf 12913288357932668928030) (lf 7305766411889671651336) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 385035) (lf 3162443) (lf 936849889374634032) (lf 385035)) (node (lf 11611234445) (lf 1053947873035026456) (lf 11611234445) (lf 11611234445)) (node (lf 114912455614661) (lf 8486484168583169130568) (lf 114912455614661) (lf 114912455614661)) (node (lf 15504007367) (lf 828759097855049740) (lf 15504007367) (lf 15504007367))) (node (node (lf 5704425491) (lf 3252619) (lf 5704425491) (lf 5704425491)) (node (lf 1482805) (lf 8633995055385167888428) (lf 1482805) (lf 1482805)) (node (lf 6376005711) (lf 1080983765390327898) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485263) (lf 8191102047635353419796) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 6375858207) (lf 1053936879865249836) (lf 6375858207) (lf 6375858207)) (node (lf 855786745484361882) (lf 981883682867068980) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14295916691) (lf 6124985639985762959368) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563509310) (lf 828759098526138390) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 13221601413) (lf 3375405) (lf 7305676355290286866468) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1026943869403299936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55531042054213) (lf 9371981919621785370682) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843297) (lf 6272559594774731063308) (lf 1843297) (lf 1843297))) (node (node (lf 1433735) (lf 3391829) (lf 999907981276201030) (lf 1433735)) (node (lf 11879702699) (lf 981901273039798296) (lf 11879702699) (lf 11879702699)) (node (lf 1712329) (lf 9371981927318366765128) (lf 1712329) (lf 1712329)) (node (lf 15504023753) (lf 6124994653782087483412) (lf 15504023753) (lf 15504023753))) (node (node (lf 30238247673875) (lf 3539325) (lf 30238247673875) (lf 30238247673875)) (node (lf 34638307680295) (lf 1035922480349102124) (lf 34638307680295) (lf 34638307680295)) (node (lf 16040714439) (lf 9371999958209550696550) (lf 16040714439) (lf 16040714439)) (node (lf 16175194289) (lf 999900282278887444) (lf 16175194289) (lf 16175194289))) (node (node (lf 6509830169) (lf 98965107179572) (lf 6509830169) (lf 6509830169)) (node (lf 69823350956063) (lf 7379535399074901999670) (lf 69823350956063) (lf 69823350956063)) (node (lf 117112082825364) (lf 7231799291609604079624) (lf 117112082825364) (lf 117112082825364)) (node (lf 3260675) (lf 8191237156723686408214) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40133852274697) (lf 3408183) (lf 7010555472807673069606) (lf 40133852274697)) (node (lf 1515697) (lf 128652189565034) (lf 1515697) (lf 1515697)) (node (lf 125908377247941) (lf 8486457142587358347328) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778806307) (lf 828744804203675660) (lf 6778806307) (lf 6778806307))) (node (node (lf 5436219409) (lf 3408225) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446929) (lf 1144039658134208536) (lf 62126769446929) (lf 62126769446929)) (node (lf 129206509478091) (lf 8634103159368411021388) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411962059) (lf 7231817312605183361044) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1261025489527668744) (lf 98965375057944) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 100617327796375) (lf 7822284277342989189172) (lf 100617327796375) (lf 100617327796375)) (node (lf 101553901283135817486237712) (lf 936830094205911060) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023635) (lf 8191291198819703324692) (lf 2023635) (lf 2023635))) (node (node (lf 2885984291) (lf 981886982677020730) (lf 2885984291) (lf 2885984291)) (node (lf 140200551866527) (lf 8412616117599299239990) (lf 140200551866527) (lf 140200551866527)) (node (lf 1108007568218308758) (lf 7010483398720960593928) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3178765) (lf 6493992588950267789338) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3490073) (lf 7231871362397781671968) (lf 1597573)) (node (lf 55528894275589) (lf 1144019867797536832) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115691389089) (lf 9371981917422762115126) (lf 106115691389089) (lf 106115691389089)) (node (lf 122060489179290) (lf 828759097586614280) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 5167751181) (lf 3195205) (lf 936849888971980842) (lf 5167751181)) (node (lf 26941055131685) (lf 864791188308672536) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893165251) (lf 8486421118188385828936) (lf 13893165251) (lf 13893165251)) (node (lf 125909316706469) (lf 7231844329804901122060) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10134659219) (lf 3309935) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 8043618180232095678508) (lf 3557187603) (lf 3557187603)) (node (lf 114912724082885) (lf 9371981933915436531796) (lf 114912724082885) (lf 114912724082885)) (node (lf 110621361578709332299202606) (lf 828752501322055700) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 156132396138508) (lf 8053260295) (lf 156132396138508) (lf 156132396138508)) (node (lf 1414164371814563866) (lf 8043735278220454035508) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8855446076609906966672) (lf 6051162634893771505672) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023655) (lf 7305649325995941199894) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 7305793446681575456800) (lf 1409392645)) (node (lf 1368103) (lf 112159246712908) (lf 1368103) (lf 1368103)) (node (lf 15235326147) (lf 9371846811632964010042) (lf 15235326147) (lf 15235326147)) (node (lf 15101321423) (lf 8191237149027105013768) (lf 15101321423) (lf 15101321423))) (node (node (lf 647199) (lf 3342667) (lf 7674737344151785357360) (lf 647199)) (node (lf 792728653582860428) (lf 954873077803057176) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027399367) (lf 8412724213885960978504) (lf 14027399367) (lf 14027399367)) (node (lf 16040911015) (lf 882806691430170636) (lf 16040911015) (lf 16040911015))) (node (node (lf 3556941829) (lf 3449251) (lf 3556941829) (lf 3556941829)) (node (lf 11363716796102272647188) (lf 8486457131592242069548) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 7449731147) (lf 8634112177562782056544) (lf 7449731147) (lf 7449731147)) (node (lf 9372026984762366017710) (lf 7231889370199221420052) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14966595743) (lf 819754097288069172) (lf 14966595743) (lf 14966595743)) (node (lf 1581237) (lf 9371954894725486215220) (lf 1581237) (lf 1581237)) (node (lf 14698569923) (lf 7231790284410349322248) (lf 14698569923) (lf 14698569923)) (node (lf 140204310257855) (lf 855785094336987158) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 7231862348606289805445) (lf 3178801) (lf 855785095276511268) (lf 7231862348606289805445)) (node (lf 12416589991) (lf 123154362990688) (lf 12416589991) (lf 12416589991)) (node (lf 55531042021381) (lf 7527172407557188288576) (lf 55531042021381) (lf 55531042021381)) (node (lf 1585320401457250336) (lf 7231790286609372577804) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1695919) (lf 3539285) (lf 1071971072872398928) (lf 1695919)) (node (lf 11745452199) (lf 1080980466318344216) (lf 11745452199) (lf 11745452199)) (node (lf 1663051) (lf 1080973869785677896) (lf 1663051) (lf 1663051)) (node (lf 1892553) (lf 7231799298206673846292) (lf 1892553) (lf 1892553))) (node (node (lf 10256632912558071889926) (lf 3473791) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 65425170161703) (lf 1144008871808794668) (lf 65425170161703) (lf 65425170161703)) (node (lf 53331750412361) (lf 1144042956669255786) (lf 53331750412361) (lf 53331750412361)) (node (lf 974965) (lf 7305793440084505690132) (lf 974965) (lf 974965))) (node (node (lf 53330676293649) (lf 837769595577647158) (lf 53330676293649) (lf 53330676293649)) (node (lf 96114251527134608856825886) (lf 8486340043499488362550) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1827015) (lf 5903651732698609958920) (lf 1827015) (lf 1827015)) (node (lf 3350935) (lf 8191246163922941165590) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143286557491204) (lf 3440955) (lf 891813892429758502) (lf 9740205143286557491204)) (node (lf 1400875) (lf 139647305891960) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167502018) (lf 8412724209487914467392) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772459235) (lf 7674521151578461880332) (lf 15772459235) (lf 15772459235))) (node (node (lf 14026940557) (lf 3539297) (lf 14026940557) (lf 14026940557)) (node (lf 11216124835161333678096) (lf 1144042956669141016) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 129206509461699) (lf 9371999943915899535436) (lf 129206509461699) (lf 129206509461699)) (node (lf 130857656139946) (lf 8781343814799604269076) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 50031738740763) (lf 102263909990424) (lf 50031738740763) (lf 50031738740763)) (node (lf 135801968320663) (lf 864790092555223092) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709085573325) (lf 855771897982861344) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 7231817313704694988822) (lf 1728691) (lf 1728691))) (node (node (lf 6644097059) (lf 102262634921991) (lf 6644097059) (lf 6644097059)) (node (lf 9371810785588751548590) (lf 9371846809433940754486) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15101239497) (lf 7674566185375712411656) (lf 15101239497) (lf 15101239497)) (node (lf 3326221) (lf 7305676349792728727578) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p43149 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x222648e8888a3eb030c8fa81e0a4f3484c41251f9802a030c8fc87d090ab23c442a5277838e0e0a450c937114149d608f9248a4e7134424048af911a22ba905d20b018549c640180c2a25b030c2bd912d100149be3f787fa850f0e5c143526d85b6100a935c08f050d49a61e7840ea4cf257443ec94f10f94996909883690a72474429526391a622343ff526190aa497e47887fca45f024c07e82b9245d497649e88928fb71f6c4694a9595ba2a5409d8ba695bb04e40a08adc8fb323c43ec47a78f4e25363d6893b129e25323d4c7830b4e1ea23f3c7e711b946962d1865c91c7253c471487ba34a21ea49ec93f1279202640480c291af253c46b525b86360cf28d5c40f235621ea92cc58d0eb9495e18d833b8f120cea92ac1c3080d494e3c1878d0f4d43f687e87aca4a30c841ec839ca49f03ec904524d8a9a0382925c5590ca91f7e07c87dea39f032406791cea49301b40e3836f02d5491e08081e6a48b030c8fc884e909b251c42652438186483c8ec4845926e21123f7c9370fdd48de03392368fab01943ea524190be0bfa91fd199073948f64ad887a9027042433581ee8fab030c40287d51026058a91dc84f24320bf291cc04d22c148de01c80788ff325243fc51d5a3aa0bf288bc7730f5a445c4965235a3661eda8ddc783237548ce8848900a3cf1a543b991e7120148c68a98694a45f01540525223811e019c0fd92230512210c916c949109d483e9078844a457019c911520b9002251c3fb484181d20a9417e47df8126012c05247db81861f7c40547cf908221243e787db0fd622b49055229900a030a905d20b00f9489e49b88a8a44b212447888aca44707ec12352218d5a487e2198498a43b01e4001815aa4371fe490cc94910c1485e04c92158a8e0382908d2110185483690680c2a42724dc40952119026483e49b8804a41b201c8ae815a90cf1f6c433520b800e124a904c093239d203e4a3880ea3e701948f9520780ca00ec0768171240b01e48e8c0c323a21faa901c91d104d47a68f48840a40306b40ad51ff928e2102411c949104522964a388a4a3fb030c40287d5115212428fdc0c3104647e64a48802a3ef108420151f5a3a220d20c6c095031947ce08c91f1818620143ea881302b947be08f816a902b205448e8846a3db056c03c91eb901e47a64a387ea901b252440651e792b624b28edc09723b5453604c914ca3cb1f6c42451e38ce6478637791b1a36224428efc95d1227253c48951dd9092030c3ed8808a3b70b8414b4191812a06428ecc1fb048906460938190a3af0be48eac0c323a7217c8e8c9471001473e02980a4a39b03248e5c0cb080d249e3a787e58fca249a3f4c78d0fd21ed28e4c793238f46cc3da51c58ab6149a200c09503210ffe20080db07fd470e39487c4a333466443d51c18412082c3c051bfa35e196a4acc56d0cb50ce6099821306711ea62e488dd0f521f9e3f389428fd325643f489390f49468e0eb865c91c3468c3f4887b11c246f61ce87710c1946ee8d9911ea3731e3c3d251b782fa066a88fc78d0f6d1f863f0894d223d460e8c1887aa36b24ec435c94f10d51f8e49e87e31126103a8cec7ad0cbe46744a651b392b246c63f4894b92961eb28d7d18f11ed46b68a78032a3571fa444751a98f2a1eda8d3c1dd082146963f491a3911e104243ac95b10e9236646c87e312a325443d651a18cb6467e46b919d929e23da8cdc1db082121b643684110fc6224a8ccc95b10d1465e19e91518f5a4544436519583b6464e20891919122463e3f0894d0f5924c64988772a31b16443ae518b905a462649f88d8903f1f9c40f518791aa46164ad88e0a307256c49c5181905a45fe49f886ca2fb0c4c18280e0a2f700b4017868ea2f3083c1718294a2ef0b84149517585be0a5244ec4770a4d16be2d385af08c2005444e89470f99248e3d9874d12b2256c49151738cb6168e49e893f11f116662cc80cd0b450d8e3ca83d306c545c600d802f09010ace10082b3052545be2f885eb026145b61a58123029144a62209128a2d702642a784410a1545a608f8148a2cf21044a3885ea2cb033406e81e8a2c701c43cf84a4a2c301ac0808088a2bf22ac8aec91d1029456e038854f22b3129435b86c10f01455e06980d9006545563c2869922a71eb44829151927e25428a7c203040a1e028a6c5510a15452e03581092293136404451478ab203828a2c5330af1450e08081bb03d14506080913f80d6134c04448eb928e23aa0f8c0c701aa07b20f5c1f1019207aa89ecb29077a30ba89dc6692273152c2d0513781b607b289ac4272267041c18a51318aea44be452912d928e232a895c2dd0e8944a604c854f0a05448e04c843b2245449e2a48071096e10e42525125837e19a42a58654899f01ac08284cf0111448e28f85470a0544863d6840f129a253c44850fd92a21f8c436894d0fc224ec87e511f8f061eb288ec4e52237182c88cc7ad11c2445e4ad894aa22b0b8c14b5113840e0a4a888c4e50de5443e3c187a70d2a24ec481c94f12050a9e153910d8f5a216c4948952a217139430845838b061654070510992b62562883c12f031544163c191038f221ea2880c5b50b6e00ca87fc78321fb1ea43b5833aa1f70bcc3a950f986420f241cd50f7840e0b7c12b50f585e60a9a3d2c7830f4943ce2b3856d19e5) (q (ReplayFast.packedGroup 6 0x1d1299ac02d04794cce20383b908094cc614e80a4a65f23c438e5319a6320ff2996d15106754cae381867f0d1a08f2994c24505160d54993c39507f94c968a7823ca6471fbc03e53218aae10e4252531f837a4c7620f81e6a6370ffc1fe879b26330ba43e15317885e124a98ac79b0f854c4e0e391eea62306b408c815ca4770b0c91d8288a61f10e425d8484a61b232c2ba52e580aa4b92985c7c105d21012984d1530d2d4c1e3508484a60b46143055303872a10241fe53018fde020297fc7ef00f14bf603c92fb8fd6203c49b52f9a4260572967d1eb00f14b1644c8410887b10fc21e8780a56f06c447e52ad8f364a9e32087c2a54721d4434529f844220fc42852998212166a948c8c712694a3e9098162a513211c8ae8162a50305c4900527d81fe0292911c7a307050e26422824487030e043bc8388a41f04640b14631836e18c2905c08b2415477603391dc8b5f019c90745ad8b5a16ba8acc07122b1487e07b92c48f9f01a43e75207834e481a8adc44122b50a1e0478286a43b03c4956495b8a6e48724abc2c724f92556048928e92a7024495b494f8a8a4a624a4c2d1254d251e29e921e927f01c49674937834e4a42498c1a7250124a629a929e9243022c951491f8596488a03ec06300f901e6031807880ff018c03f407b80c601ea34bc7850d2d091603382448143022c0504289811e0a220c1c08d030512560348494892701a424944ef812213ba248c069092112660348498892f01a424b424980ce0922126c0670499092e033824a82c701940b1415d80ca05720afc06502bd0586032816082b701940ad44ed812213b2278c09109e124762b48516867f1e2419f433d8f120cf21a0c789068117363c385cc8b971e1c2e545c98f0e1722145c08f051513ce04884f28f571e0c3d545c78f0e171a34cc7850d311a4e3c286928d2b1e1434a491b927e24c2458c93f116121e649f8878903b24fc40e4905927e2412460c94f118121664a788589057253c41547d3926e1f4a41fc937107d23f64a392888f9b251c3e648b7928e246a44dc947116d226644d8898910b226c4424873913621ca42ec89b10b920ce44d88329043226c41048fb91fa23ea474c8fd11d1237647e88dc918f23f446348b591fa22d2418c8fd1061245e4948916921f24a448748c592522312459c9291165241e49489068fbb256c3ee491192b62442446c88d124123ce44688f291a7223446948a3911a228a478c8f1123d23be48e88ee9073247441c47d192921f4244fc949113d20f64a4883c8f5b255c3d6493592aa1eb2499c9530f591dce49a8772925b24cc3b947dd925a1dca00ac7dd00291f5e3eb80148fa71f4c00a47d18fa200523e6c7cd00294bde1cb81af059a0f728ecc06723b1480608c80652401496e3c4925aa2f3025c8bc5175812e45d28bbc09722ed45b602c916c8567025c159513b821244ea281c0990a0502b604980ac8153024c054450581321412284c0990a11095e03782568537025c14d4293812e0a4a14ac09705290a5e04b8296a227025c8894299812e0a62252c071094905ae036816a811301ac04440a78126029a052c093014902ae04980aaa20f0254883418b812a062a0c4c0950311063e04a818ea28301448a050f780de43da97ac2e924994bce3cb9116a5e306ec8f7c06d23dd4bbe3458032a5db21bc42dc92910b54bae1a78148a46f03bc91b52e981260294973c3c103cd4b9607d8093057a0292971c06d037605aa90cc2c701e6102c17c484fa432213a413c08d104d18c63ea81630c62205c44583e2a5c31d5496fc66b0b414b760df866703d14b6e9098886904f060c413828a90a716e4310482790a6209a445c8f1111522fe840835d1f89212644688be8fb300543ec8848a5b300bc24352d7812a071496652d583760382922d2450515445604b9114899f014426751d385c61d1a061c0c30e96474a969c609222d091e0338246a29301ac8a452d180d64b42403c80701854b462fe8088a59f042c2a480e0a59b042c965c54b01c1482e90580a0a5930c0407052c786060382962c4ad25871d2c2bb52c1886647f295fc08f0fa94af645287ea925724ac44d889908294aee41188a6a57304640d687d49007030c45c8802a4cb49940f052b788664a3a907d20f0185476616591d8a567042c95952b5914e22e64a488b8a567025c16b80e08a0f0264283480180c6030c40089470fd601f400291dc9153041c0f44805818620044028947126e1fac454807b000e1242955c0c3100220144a389370fd622a49558490a5630de4203450b8132142a957c06f05b20382956c4af0ae94a9e0d7808d254d4aae003807ca5530d748f652a782324a961ae87d4a443030c402893711524882951c03701414a86130875ca53f018c2568492a53b232c2bb529b8eb61682405c80b01854a663d88638a52f1ec41f15295818620044a387eb00f94a4e2ea8600a523018c0b8815ca51f1bb4279512d8cb244b2946c7ef119d4a2e1cc9116a513200406151d3a3a60bfa8eed1dd048d24be4a7892f0ee5497e92f8848a507018c94152878fde218a942c0ed0103018c0405283807601e2940c17101da0b148f6527f80c6481293ec40b05fd487632c857aa3db018c90e88f110920914007800523d9487603187f3102e4872907d20f049549ee031817102c1) (ReplayFast.packedGroup 6 0x6647774a1f922e1bc24f7c2811fcd278650f89ef079e278250fc3c907b2287aa7fc67d0f0153f633c828129f746c43784a5182fa2942a7cc099012a16e43258622a9bf026404b93629fdb19cc34a4e9d81260254747ce8f29be3c2c0cb8e9c9d1f3a3c7f654f78b4e446688c860c9deb21cc77a533d86364cf2a7ac5a10a5553ce18d9196a9e318a430654ef8132025442952a38f220c8419e92a306c953b61e49192a9d7009c067816a9d2b06640c98e94a9d30264049852aa9cf169ca09d41312a1539646c85c68ea31d44a71d18f12495386391875c9deb25143d24e8f9dea066474754df8326065472e54dd8c1219bc88b49f78c5227daa6dc55522b153663c4918ea3931c548e454d78502252c91e839aa9ab08341078780a9a7023c1618808a9a314ec2198499256a13caa67c06703ea1f329bbc43926ed533629f843329971ab424c54c98d5a125aa63d4010a155316048853d11f9530e16881b72451530607480f31b3952fe0fa8220a97b03f415880a8a977070ca5cc3b3031152de3758294a96b1e4c3da54b3820e52c60de80e0a95f11e4a008502a95b041ca55c1bf01c152a67aa84af1e9d529e16b82af294b08041495481837a5202a51d033216a430c0de82db08420ff2a50c4111122224c435893d21fd527e0278088a93b1c3c66f549b8ce61a5aa4cc783292f2534882549585e64482a49d3fb22093a8e7518490a923155c3e1548f821203ec732548d8a6a12b49dd8496a9170b141648f38a913177c22287c30d8a1292a43c41f06aa1de41d192a6a90b181c27654838d9e095a953c1bd07fa4a9c06581eea9030b6c1fe52ffa5fe1feaa3fc09705c20382a3ec0ef00f151ee08881191c9d51e60968400a8ef1f443f65475912210428f8c06523e151ce15081fb24d551c602e8032a8df07dc151926aa54f0ff41ff82e9254d51b632083fea8d71a1c3d08780909f0b0c17c884f24d551a616181f7053e0a22a33d21b05f951963a582fea8a3153ca2854639dce177c7705211834e48440b0546183860ecc17083fca8bf0ecc8bb545d8bf217f4240545ba2fe224aa2cc2810e1642a2a2bc6710d29479e33891e692c323ec4b054558f1a1ea20a9c121031105360a9801b0299514e41588f6a8a31104252544f9066067aa26c7871265512e3498915920a2452a24c787288f23642e644898f1224ca23fc47f003e1222a22c9330fca1d4aa21c319288321cc19d543f8efa1a8aa1ec6290cb950ee27e939ca873116ca1bd2910a3550d63b78692a867235c48186930eda171aa18c5b30bad50be38387b2a85b11dc2eb48c1918223da379c94b12221bcaa15c7a30bed50a63d18384a84f24cc48b86f4a84b0c8c1a9542388ee1a8aa10c87f22fe496aa0fc78d283b1e0c3d3541ba31221faa0cc67f0df9505e27e861aa82b18a430748e591ca504e8c485c8a8230b84201540f92761e92a06c8f711f2235ca05c93d0b921da43d254098ece1a4aa02d4050679501e3418681006550163b587a4a80716cc30d54018b7218729ffc6410cd94ff639780e0a7f7497420853f9839e19b29fbc2e90e814fd60a0819ea7e7217415553f18f361f1a9f7c44b0a4d4fb691e8828a7d7220c474860ea7d320cc3d653e78f12252c18d923d07414f963cd83e727c7192c3e353e186360e829efc20105294f46048808f27a14f7649e8914a7b715a428c53d983b606729ebc8e527ab24f43d253d38a96165c07053d18ce61bd29e7c5530e814f362d38610a4ab0b841d99254a7971e6c3e553c980ce22b491391e52452002c12353c7812214fc47e53c5812603ec07053c38d66243c49653c180ae029a1f1c39707c54efe283850b087614ba9adc10926b54ef624993bba57a01f29dcc1bf02124b2a9dbc065128e457c0b153b58d0a1bf21eec2c70816202444583dca76703a4289804301413a8e95e807a9b5b36b46fe80e51d4536b607680e71b594ec602580a6a75f0b743ac854d0e814eb609392e28c9319249d5c5b90c354ea60e0812703114e9e9ce9142a74b1e6c3e253a38eae0c529d0c1c102d54e7e0d9835d02b54e762dc863b0c354e6e07580430a2a02829ccc189031a04bc30d523b853e07dc91d47d98fb2091a9cbc1bb272b10840f7539389ae1682977c68d25dd4e4636286cb0f014e3e3478780a71b06ec213938b820e079a9c4c2db0629110e22284430f014e1e04782cd248a202c0099385915e1242922c08f059a0e5c9225383a45a0a2a9c0c35d0222476440a815aa18b0aec92748bf917e43129bfc43d09014df62a484a4a6f71cb43e151e983ea4a0c8f48244a6f3131c0445377897612929bac53711f94dce07e9208a6e301b40e380e0a6df1e6c32087c6a6db07240b5536b8e6e1f0a9b4c41d07f94d9e3a4871aa6cb0aec05253638e461c02994c2cb03f6023c03392291012211442a9328a6c30c1c3ef52d580da4b529afc6710d2d4d76072803700f14d6e33481eca6b3072c1fe535785b6072c96651478396451a9aac6850e054d4e2178490a6a31c9407052f5838e01b497a534f887a121299bc559266d4d361be83750f01451e1749146a69719fc381534989ba022299bc7c1266d4d1e18d839aa68b0cec4358891081d4d0e0ae915d0fad4d062a4859aa67f220c474860aa67b0e7499dd23d12954ce60188482a53b23f494e533785d2))) (q (ReplayFast.packedGroup 6 0x1fc445584ad0922001c03d4161a3d60582abfc2c5279155f616291dcaaf71f3c12355798ef61dfc1085577853655d61de8294aae707d4ab8c2d3048d4c8e2ba9323119d55be02580f9011155b68ab84a4aad7155c25252b185ca4ac2ab4c0cd0196559e3e08746aacb148cab1c43b0a05558633381ecaabf1e743e2555d859203a491446158c2a100245ec4ef0e3623c445e555b8c0e060a94bc1b705aa4a5a907c1ad241d556603281b51011555e2dd84490f01555630b9128aaa70b2c12655518f5e1f0471c840b07bd553e0d981628c9313d432442f58d5a024437681fb23ba091c48f884b05ea223438d554d88fa0164351554ba7f61eaaaa4c1e50b1e19b2aa3c7832a8b463c0ea9474aa87154c37b84490a093ed6342876b0ed23ed299fc9170ddd3ed69da86ff09be09fc99f839a91cf245c4734ad9922221a2548c179073926664cc813902822b624ccca9102762e8a4bec06f00da262c4be8979133226147da897094e7261c0a0897494a704ec09c89c8947f24ec48186929403035c011829500de26e44f58a73147e294c7da8a00aa831ca4a9fc7990f8554f62d8953b8f461e02a9cc76f067d54de22b95358ce61a4aa83c7690ed6541aa99c79d07da1f1aa98c5b90c3651442fb552d88aa1a4aa95c1bd28fd546633886930a2e545e4638908a897027ca20c933118a1472a1ad17f120a50d419e53558ce64b66a2586eea52318a430551c38ce6240448886ee923b4a4448e50ab8e1219e43774ff580364b627f4c3d308213bae02b80ac9d13026404b93549afb434471984ab21b1277e3c495188eb3384c83e84ab20fd167e83790810dda421a2c3c6730d2a121ea20890a84d309a4502949913bd09a62cf951f1da209a406980d1019e025c4de84872a2a29ec2c38a5513963f9c744840714fe1d0c7f48a768b0f26f4190817d0b0e545c53b4587aa2a02640498097269614ac38185870d0a1ba2243c0990126025c04a8a43013e1d641408a772696121c6be8a54890f29a452180d1019e024c015801913963f9c5268487080e29fc22d83d91d911d6604980971d61167e76882692a3e0c842cf8759139629544de8a430126025404f8d7d82fa3a323acc9cb14aa26f406980c50132024c00c8097005235f453b934b0e0229a4296852b08de16841df875913b608f40be821b1fe935f64de8281139629540be8d7c8b3f3b444de951f064209a452687870b3e42ac7758933122e470c53b828120e2535c53f83c7222e29c43cc87c50e0e1bc43398a6914f6298406980c52a561b5c2d0552b8132024c04b85292a5611c42b68a3aa22f1e5c33c9116a387026404b87030cde1a1488b879714e13bae768859f0132024c29585891dd5440e3cc91c2a15b0f1c3e250ab813202542d285a70c422952838c78706420f64a6b4eeb937a034404c809700521d543808a7705023bac51d8a4d01a600ac00c80970dba1b8c53884a514d2121422b90ad21561ab4838459f9da209a406980c5220654b4373859eaa5f0a94758552d84d23b444de910314c254b43738a7aaa5b290c52680990056006404b85692a5629dc9a58a69090e116c867552b8502427a881ca43149a298406980c5005600648818a3aaa53159c3a655278ce21e1488b5525886647e2a91c56d2a1154863aa85a0aa3f3b444f6551d8f12546e8d7865ca207166c240856508a6433a744c099012e4d2c049802b00323a227f4c3d928b13f8e22d86929dd71b7412b47738ee623742e34ed18f0626b68c7893b0f5526ae3d2899ba9b224ea4bbcf091de6065472d4973927621ac92d42699da209a44cd83c1135a0e444d5897306421e0c4bb4e99878e4dba744c52d0a56161c2424e879dea0cf2742ce991d3a0e5c7444e6b8d2a2946483886e9337266c7684a4f84660afa4e7c31902720cf24e0c319067909a676882691337277c3c1839112fe270418c8977827225dc19e49958e3e23c44044269884a09a24bbc873128a440a134c02700320e440a4829d29d6026404980970052025474c8281139e3bac1348e6b1d0a05b44cd8977269608f44ca821b1d0d273e1c8817d29de273c0be80270032052474c8281053a02640498097005229444c6934b027208f4527821b1e02065472944e38436443a270c4e109c647e2134c2a1054606647f482691fc53bae04980951c9e0a841518ef104d23baaa27d44f0f593a2604980951d123a72a8cd15124ad545e1408d7caa2b0264049858d0a55544e1408e989fcf026404a863d0c3d3a6604b8fe71d3206540cb8f049d333f9c04980971cae064c74c55118f06502e49a895111ba502a852c4e50ddd41ce2d385c89397026404a8eee9313272c4bb81411311272e09d813913953b465028ed102fa53bc52a4fb5850213948528fb506ba41caa87c6730502139437a55078b920cf47fbc87311bd3fd60498097012a3a1c7fa82a11fed3bbe2d986209da3541c7688093004e006404b8095072226940a489db0272393c77582a31ddd3b4604980270032025c04a8269072226940a489db0272393c77882a11ddd3a26744835d1da23dec0cc8e6aaa1b1ad43c04e89812602547f28eed03323a22a85c55b2a1324cc3f2874c9afb025c04a83a11afa4ceaa83c3c11379541614083a10de2540e48b8880aa0324cc4838692924f249c4994fe78126025c04a8e8b1fce) (q (ReplayFast.packedGroup 6 0x3cbc7b38f430a8636b445e8f610a420ee472f808b03e23ba415282711e4122f60378f2f0d5a0b4c2a180d9018e166c28685a10e92035c0118433117a1bac37695751e7d36b60378f2f1ece1ab416985430a1a1d2406b80231b5a3d8421988bd0dd61bb414d8f3e9b5b01bc797875b1e8603bc7b382d30a1a1d2406b80230a42397c0458eed05263cfc150922b24be24824dbc50d0eb61d2428f85251db226dc7788e631eea022c2a18dac9de33b64048853b1b5b3bb4aca8dac9ddb03540638021053a0f040c481ed1dd23c1c72c81951de13ba6036806101de0b148ea82fd10c21fe44908ee39ca2069c72649b781aa031c037806d00c200847958ed71e663954077948b0a7600dc4db829d0782482c0c481ed035a069c7f249b780de3ce479980d700460a4c3808f2905421bb44db4ed981aa031c037806d00c20ef41dc81ed1b5a3c0c7958ed71e66395407681a7291614ec01b920b032a0a8477683ad1e5136b603680611b5a3ba47a58f171eea39a407782c502e2069c048853b006e48126d6c06d00d601842a18ed91b5a3c447718f471cc605c40d3808b006e575276cc6ad05a6150c06b806d00c2008c0488433117a1bac37682951db2395c79d8f05006e03940b881a72bab01e43f7955cab9f157c25380d901ae031c038806f0046573c7aa8f511e5a16842cd84ab0e9214347a7851f2a423d4c7ac853b08660b4c35688bd0dd61bb4abb8f3cab9f5654253806d2b9e560c25586012ba717547e095d182e240c2abfd57f0931573e2af95cb934245ce8b987aaab8301c403784ab007a41fc81990b505a603b403c87f310ce076c17f5463a1aa50b625590cea60f009400b9306a42355fc0068498933b0354010801702a60eec0a8455f894e01c403582bb0abe38acad7899d25263d424cec2bb00d601c42af8e2b00da3f0c0b7813313393a4e7498ff1032e3a82749c19903263a4a7e9c6e30905157e3f084af0576129c038806d0abe4844aca92931fa605c481f52118abe1f8415d806d2422565488f521182e605c4a31511f80e201b47c9816f1e1d157e3f0855f133943be08892fc933b12bc2b2856d094e26844c287ab127624e44819109133a264c3008e478b6250b24cec99d2b72265c72387070e52269c846c78d0f65391e038806f0f3e1b4c6b3c66f0d2527c627e86fc8abf1f8425782bb0abe15bc2b689a1133a1eac49d89391286235c88488fb0cba2594099855b00e201bc03680610b9a261c2ea90ef1fa642346b390e1223e27c44d34d6786ba0b4490847e180e20aec03580d5018e1f840f48dfa8fc301ac15d807100da37640d3806f1c2e157c2b787e12a4a3704088816d2b7e0b4c1628e470eae38923f0c071057601ac6b3856d135a29e215dc56d05761f82711c41f03dd1f8653c87ab0fc224ea706c6e904ee09c43528e231c1a46960fa957c8fc31f8453c4e41a34a1eaa6efc78d0f4d0aee25484ad0abe15bc2b680d901aa01ac01082bb1c5238fc6f895c10caa377c3d7806b00da375c0378e1500c202340d689491c6a1f0472082d30d5a2652ae0c021002e16cc97585d6aa4b008400b92ea9be3129c3004de5886613b26efc18b1bc936a60d691f29b430354010818a8577009400b84a705761b8c24249c381ae03544e149f18f8209dc3ae49c3882e10124cdc06106ba0b444b4921085775704256855f0ade15b415d49739372275c10d8a6485771754ae680d5018e07b42ea806f00da01ac030802113360a741e183bd031225ccae382bb056e270c6f78dcd1be2377c6f9808f059606b48ea49c383b6075c4c0497380d636cc0ed8a15138627c44b987aa93370354063806b0042005c052899b0776572a4cdc0c7002e029406a806f00da01ac0308021078a266cae383a7075a062ca928da11b32368c6ce8da90222023c16681a702da0d74906552580de01b40358061011600fc0cc8e011bde37346f88df70c2e044416681fb036654946fe499b80d636cc0ed8a151386266c3d555cd81aa031c0358021002e0ee421283c1014a572e0c495c9ab8e36cc6cb81951b61571eae38d9d032e377aae3c1990326366aae2c21b0d31570625484ad01aa031c0358021002e38a42ea8dbb2b820ee41e080a50312369c0cb8de2ab83157c2b7856d2b862674ae1806f00d6384cade95c0ab87035406381ef2b415706035806d1baa36ec08880d5018e56fc0f781a71be956fe4b291f0ab7b0b4c1628e330eae387aaddd5af1c55467e8cf85cca77b004c00293bcab7319c434955b7895e3f4aadad5952b4156ce0358e28ab6301c4ad884ad095e3d7aad8c07100d637042548dbeab4301b403595a082af05640ab91f8ab5f12b425790caab5b1fac4528490ab57263c2b6899cab534a0c3f5824311f94d1618c9344890f121ca2b55a7a50e0bf2ad2c317078e0e2aad0d59d2b4236ec036806b2b4705b46ea55a180da56740358df4ab3f008400b814aab3b56740b881731db95676784816f1f194a26944824cab37376c0b68dc4ab3305bc7e3559782e240daacac0d5018e07a2ac9c16f02e23c526eec06d00d63774700816d1b8d56467188fc902de3d5aac7c40f2b1b22644b1558b9452260c0ee8a08ab1304448f84a7382e205cc7724a5394a629caac3cff724b55616195838aab0701c4036806b1f8638ac0b89032aa4303640639520ab03) (ReplayFast.packedGroup 6 0x19ac819899d032a401279ccf4b00d63ce47a98f4b2b3d3d4e79b84a7004a005c7a584810a4a147c28680a901b2031c037806d00c23b747968f531cb606d401b80e5260e3c7c6de8f410eb6168433595a1273a36844c586071de53d2e79b84a7015201c403685d51ea23b742a081b51e963c247aec66b2b293d2e0378f2d00da3b740358dbb01b2031c030817112ca3c9c2fc929b1e813cde038806b1e6e175479fcdbb1ea212b47aa4f379e6e29147aa4f379e6e01ac2568f39ab3e36ea79bc071148a3d42799c7e70b8d3ca60ed86629e4f03bc16287e991fa47c43f5800300f10d6e1ad87e89e43008400b83c302913c5635695729e2307ec8ee4f0584360d0477eca510d313bd6165922a9de303bc038806f20a23ab401d82a525fe2482773c27f21f1392e6f38e3d877a062270ac83d10c1383e06384a701b2167401280171fa538360638017014d36f616281f5054a36f26e3c0c7002e02926ded20b0142123c3fd8845048d085606b806b00460a7414982151b3e0a7c6d1421585420a9470340a9842a22d40544dad9dea496a52ed03f095a410252bd0f10cd6410a522c5d52b3d22d62fc959e817309dc85e40a9842a02a4253806d1b7a02e425595250c02263caca95d281730854010801725d602a452f80b914b21e3c3d2893b11ae36f410a84a700de01ac70986ad1c66548471784a91c5217542e68a44817308542539293042a36f46e384a701b2031c03580b91c5212a46d68e2e817302a410a8dbd1b8e297c4b684a700da01ac4c780b9116a375c22c8e3d0a6a1b7452e85710f56250c40f8177034e1b64706445981b2031c6d640b9894e0854038806d0f3e18042e885f70152263c6de8dc714be1b743d58943103e05dc36c8a5f14ba1eac4a087e501b2031c25385a1085e12a44b6806b14ae116413887530172383a6e3c4a7004a005c6e385d50721371e25684a701b2031c03886dd0b425494a314dbd842a02a44c795252b2a560a6b1c7a32b0910d637185a0842b10d410a807100d637040368ee10152263c0b88a0fab2a3c3a21ac21500e201ac6e084351ed612bc03580711b8201b47708f6d0cce3c3c0b889a10bf2261c32089a724a624ec46b85cc886b01c410a8f6d0cca10d24e8c0710d5f3be478781951cc110d605482150ab6129c06c80c70b421b8c36e8a5714b2297c3c787a5128222cc258844b08ae291410cc5b10bad085610a84ab0152129c10c843501b2031c03785a12a4222f47ac8f2d0d5a1b7452c4435895a0354063806f00da3b947aa8f35131e05c478981ef083e0e3c7ae835d13cd08662538215095612b410c43918db2121210cc06f00da018401280170bf208647bb8f371dce3d94335945d260e3c54ac9851f1e4e03b49418965273a3dcc01d81f50fda36842198efd02321f4210cc5f900da18ec3328ee51ec64c1c3338f251b423c4c77d80ed14e6046497d9282842b02a40358dc700d601bc6db806d1b5e36ec2ec85e1042a190431d86670cca36cc6e281a701ea14d421b8da11b62023408c89490faa36f41aa89c2842b01ac0378db700da36bc6b18dbb01aa01844b6898f14be38546e28535086e392c778835b1012372443391e5086a1abc24687a51286207c0bb82771b7209c46da821503ea283c122840b06aa4c2c6de421592da0184204838f07220be44f389d1042a08640ab443592da10d452c4ef181aa031c03580f501ee36cc6dc842903dd392e036806b1b5e035406381b3034e36f47118db2886b01ac6dd843700de36dc0368daf1ac601841ad84351b920c5ca86443780d601bc6db82c503ff09dc6dc41fd83fe07f43ee4435a452489c24c8011086e10d43ea83611c950d6e35682d32452489c24c8011086e10d43ea836106b6392e3d287dd12711986225866f0d361a4c52b40a980d6195c2af80a90cc238546e24e499156489c8ae92290012057270ac4a701b2031c2cd85a100d601bc6db806d1b5e01c46e080610c0216c4aca85d71b66147c29281a71b86365c048853b01ce1d6ca908db91b92522c91046618cae02a4038806b0cc254947154deb8042005c1df81488cc354942af80a90cc2129c06c80c700de01b40358e2f1c2637542d081a70c021754a90875b1c5238cc70f842f0a861ab4079957e8cc3198447c881d02ee24f46b4c7ab134122d6037806b2526385208ec7ab096a22d44a140b980da01ac6ed81a700de38640fa8d6901e602e408dc2c500c249c4404957d0fa2479435786a90236047412287dd02ae24e43d289a0817301bc0358e19058a01b46ed81a701b2035403080210172150c247853b1c96091c7248843108e1f4444481191bd6185c32a8401072a5542776c0d5018e07a482040a981525494ae74ee985a24aa276cd151138136b636e85a09aeb21ac1a040a98abe02a40388d75237d25ce2908e608153573c2af84a7095622f47b18df1015225cc4dbc2711e4925ce4dc8f77136e0f048b9839112e526de0378f35058a03bc0fa806d1dca03540f88f1314e6069c498928325520d543f58f5d23fe4c2c12386ad1ef102a60378f3501aa031c34884770d423c9401d81f501520a74111883f107a218c3f682771e9203bc16282f900f210240ee81ef1e2502a60638017015239944db82a5137309dc7a449b7a2e626e245ec0d9018e166c28685a10eb61d24a90806f136e)))) (q (q (ReplayFast.packedGroup 6 0x1840e780ed035625ccac195210eb601e486c95c10fd61514169896d11f925ce0d580ed01b2031c2cd807100da01844da8ee102e227eca908f6f0a8a01e43f594c511fa3da40458972936b189445e499b86b612bc1a2807121aa54947b547db86ba24c22d5c7eb00f1116615280a086b70d1403a8071219654947af434586b612b4255807513360d6c1a284ab00ea01b433584591dbe05c47864459916a0d6e1a284ad095601d40548625094e1f6c0368fc12b2a57421a2c35b095a12ac054854100ea129c06c80c700e201bc035806108b206d41a2946320fa16ac2d095210eb635f485986ad01de484479345ab8a8216aa1a2c0a9094e01d425584ad06b618941a287db0b1a266e45a8f628fb722f43ed497d84ee42ea45ec07100da18042e885f71bd61e8c1a783928fb722f47b143458152129c03a84ab095a0d6c22c854101b2031c2d585a11ec601d425580a90c4a27441a287da8b5706d432b85f91342261c3d5893b11ae172c2d585a712df05743f3c63311e620621a2c07100da1e7c2fb85d1068a1f9c4d0445981b2031c0368fd51dbe116445a85a0868b008400b814f130e0d144e8879f0b9616943c0445980da01bc7d3858d0eaa3f643568459132d0f76335903086b712b425580750152129c1ad854101b2031c037806d00c23d3c7b18edf1e5e22f42ce81b50cd61d6c7068f0d1e86397c0b8808b1e4d0d6e0548625095a12ac2a08075094e01c4037806d07ba3f546ca908f036a22d430085d10bee1e8c3cd8eed00c203b40b889651342266c1ad89a68fb7129c374843584e21a8a1eec0d9018e22d42cd4075802e129c012807509061a8421a806b090217542e783dd0152189406c80d7018e01c403685f90bee166c3cf87a30f3625f41c984230dc61d144b78dc51b7237243ed874b14d925be2a0806f00da12b47728f351e4a3d247bc81b503ea03bc16286ad12de47724bec0a90c4a01c403684a7004a005c03a84810b9e17dc3cd87a30f3e1e2c06c80c70baa17e42cd84830d3610d41ee80d701aa0084011959513860efc1e183bb0526062437194010e8a140c37f897d14021e9449d887d136a1f6c2568a731e251f6e037806b1b6e1ab46e44075948a01d20ffc06d00d606ac0da8dcc80eb02a41ee843503fe1f6c32b85410896129c03580751b8a29ac25a85250b1a19ac4598d971b66250407387ab14f2283c2fc93071b6901d621a80a907ba07fc3ed89b9036a15040378277136e27a429285231e6a35dc7a48f71012210cc03a49e980de01847328e551cb2147c3358e631ca202440b88f26936f150428689b9036a09dc0378061011603944db851f0cd609c476a8f2b1e0e3c744f48171250656a40b04ed581ca00dc045806f00c23b540b88f2700f23c643f682a50ff2028276ac06f00c23c0c6de8f0093d301847838f471e3a05c44a392bd250526de4db8f48937314340368ee50a4a19ac7268ed3035626e413b8eda937301b40358daf01ca00dc0378ed700c236f41388ed48fb707fc05483dd0a8210d4253844b00de01b43ed88bd1dca3cd46bb81b5137239942918f71086609dc7a4809100eb0b1407780611e4e48a403a92270236126400782410fa926e6253844b117a14344dc89b781ca00dc0378f3500c236f44db47db80d615040368dc51b5e29ac28f8525036a370c6cb80d9018e1684035806f1b6e0184a90875b1b9236e4a6692272ab907fe05483dd0a8210d425384ad13d211dc0ff86570c0107fe0358a6b0d4236d421b806d1b5e06d428680611e461f6c07b81fe8fb71f6c2bc4f238ae2283a535c08b0122365c2918dc2941f01ac0378db703ea10dc0368daf036a018440588f30c6e47743d7874901b2035c03586a50e1e1d146e449e987ba12b421a806b086e02a40368daf036a01bc6db850d0a82129c0128017090a27a450787490ae21ba43528271279236d424c81f5001a4772507c06b086e01b46d781b501b201845078db301ea15e446588eb298a23f43198dc30116180cab28d96941f17e4aca49e9886a0f7403584ad0152035406386570cb236ccae681ee87bb10d4054807107ba29147b589e90cae196450749e980e201ac6e089fb00da3b840da853701e201bc79884a700c2009400b8a6b13d248a4405883f108a234c7a584830a1a15e43a486e90d4a09c412381f51e453d2e34886a11e4600ec0fa8225240e091419b8f0f06aa0d741c9841f1eb529ae301807100d637044fd806d1dc206d429b80f100c229ac79cc80b11e618ca535c0c700e2005c04580911cc23da429180a693f701bc0388f31058a09dc7a249e981b201c404580911cc255947b449b5936a28444fd8a6b13d23cde14090f88fcf1f9c3d549d180e201b43bd87750bed267638783d329690f76054899d148a01c4035866b01aa031c0368021002e37047708f0f02e20f740538e6113a226140c4809f077a25c21eec07100da3b840da862501aa147c292858d1ed23984048853d032a3be49cc806b00e23704076806d1dc201bc79880d7018e01841ca83b9077a0e9c18a8f5b1e8a0d741ee499d894e02a431280d9018e166c28f8a450c02173c30d807100da3b840358dc10c4a565478785f702e21e6c4c5898f0c52269a21ac4a701b2031c0388025002e3cdc7a58481090a149479c8f511d82267421a4f5391be21cc1a0499d80e2) (q (ReplayFast.packedGroup 6 0x157c4c7455d80da01c47e180d901aa031c030866b0962166c2d095211d82147c3a4875b21b2022c07290d300f242d4164853f0fd61fcc47e8867036a0bfc86b840926b512c606380170a4a029a112c07503fe0af413b807100da3d74138822502de01dc7ee8fbb1f3e29e47e784b107a239ea258c06d00e201bc0b78fa90072031c030808b054a04e496e94bf1fbe20fc29b94c287a30354063801725d108960ff8075057a09dc0388a0f007201b425880f100f21fac40783d1044a3eec088939f14f242e21e8c07104e209dc01c806f20f201b4038806f1f5203c44b2806100f21fac53c908b058e06cc47e855d0a66261477885232125089607889a112ca073c01c807100da0b1491b87eb0fda1fcc40791ff107a219c1388a6d0f221e944a08945121e226453c8d6303ea091c1128fcf0222533c33d86b108225192112d1ff058a07d4123896500c20f44358867b0ce2533c09a822487a3519429c83d111f9358e038806d1f3e41a4088939e94f30354063931c94db01c4036897923d209141c7838d1f3e003c4c08975273e5282258c1ff057a01c45078f5d1342112c13b806f212a42fc25882c501de22cc4a082710f4a41b43c891e8941f07fc03a82bd1eba283c0b78ed1134129ae1798414941f01c403695b71fb90af603882bd2066283c13b902a948b06cc7744a0f80ea01c403682bd1f2604440379021026607fc88f80d5004248dc16287eb109a203c9cf903b141e3a8474994bb0312409c1ca9472941f01d40ff82bd00e201b47c981110266447c0379021246e1fac407939f0fe6219c16280ef018e005c052829d05f2104444c80711b021eb24dcc1111371266e32b899a940304440b989fb81da00e497e49e982224bea4dcd2fb246d22f691b82c523a10af645e81ff00ea01c4063806f00da005c4dc866d136a064c4fd84af13d23a4c7fe900d014e029429182b7057a403c7ff8ff9012214cc7c082cb240d27ee0388ecd136640424f4c63b1b4126e645e89e900ea01c44dc8193202126e60ff807502e626e24f4c1ff00ea05cc03889b3136a3b344dcc99b131d26d60cc8074936703540638021002e38f405248bd81aa01c40368021117a069c0d281a91f020bd47e748bd83fe01d40b980d500e201bc0368021033222f47568e931cf606241d383ad1d964e0475948bd818e005c05385250a42031c00b80a5032605cc076803901aa01c4037806d00c2008415b82bd077a06248078ff91ffe40347fe8f8108624a0c088896d0fd907fe038806b00ea38ac45e81ff1bf5266e32c855e92e3031c00b82b5014925b604781fb0fa122f6038806b00da3764088806f00e201ac70b806d1bb20354063802125ba079c0f48e450852107c33581b51c4a38dc72182c501ee0d7429b89490faa379c4b48d63031110de06a802105eb0e9c0c441ff80e201ac0cc8dab01aa031c038806b0042005c0c98e4b014902a63bd85d680eb02a403a81ff05ea129c31288bd068b086430042f581b207fc06384a7086e16842cd834500ea02a4038806f00da01ac0308e2b1c2637547148541036a10bca90875b2b7a35f470f86ad093222bc4db8da70a4238b46e382f5056e387221bc34500ea01c403584371c5638a42548e2e886f01d41a2899a884701c4035835b9bf237fc2548dfa842b022c03082c501d208548eb41ff868a01d4054807100d60d6c21b89b503fe54946e041ff80d625c4035899b0cd607fc13b8df283ff01ac036899b0cd637346d981ff0a82189416282711366108ca60896c933754944cd49b781160b14074880a936b10dc1a2807500e201ac7158e291bea12a43358e2e886f0d6c32b834500ea02a4038806b035610dc6dd8e2b1c521504254842f1c5e22d44da89b31b4d26d603580610042022c073880b05a20b2c7138e1d032a25cea5d8de2916b01ac0388e2b0a82036406b88af11e6126431b86a50d5a1ebc4b98e32886f0d14038806b086e22d46e049b39e42371a21bc0a900ea0d1421b835a936301b40358dd70952376a4cdc06b2b6237124b9c7550e8910de036806b086e22d46d7443784e218940e7866d0a8206ac32b80c7002e25cc13b80a70a42266c45a81ab00d601846da84371b72370c0798091141e47524cdc0c7002e4cc24b9c97304ee01ac45a8db892e701ac07982c5084625b44b8d5251b7d25b606a806b00c20084217896d077a0f0c4da81891b6a365c6d881f50092022c95c815723e525b64e885f90d4626c422b89b2884701ac10a83bb136a36d41528d9686b70d14037806b116a36da1a2c0a90c4a129c038806f00da0d141ad84af084641fc7988fa9212a22f4335902102e201bc0388f2104e2371c13b897120a23ab4152907888470d1405480d500e2266c4b6866b12e606ac2118f51136a0eec1e181531b8e40140ca8ec0936b008400b8148884703b406b80d500e201b4a928ee113f605c44da842304ee3d1449892a91eb60d541fe83bb136d108e21184171e8a1f6c7ad49b780e2031c00b80a51cc201b4770817113f603b41e292a9032a3d6c1d38ef8936b01c40368ee102e227ec07680d701aa0f041de82771e8a24c4954835507fa3d6a4b9c0710042005c78792eb206525b61a280a90c4a129c4b6897300e2565445e8f0e92e70d140389595206525b606c899b018e129c2d0874906b600f41a280a900e2) (ReplayFast.packedGroup 6 0x279c336863b1b420af24f3c0d5018e10940f34985894e009400b84810a1a14d408880d901ae01ac0308dfd012210cc98382771bda37cc02281f501ee0b1400a91f1115e21240da81b3299a12642778e011bee380c35286eb2acd1f660fa87d892e746bc33149718c2e062a4b6c2711bd925a61d282b2804701bc035806111721f4427786eb004625a40fd81f71c0925a6037806b1c2207d4703402381ae008c15b82948577069c15d490f811a022c04780d500d600844878d9b1b460eb40c4490f811a0244063806b002e26cc05385211bd122fe1aa9460916f17643c048b5833209dc75c40b981da12c4967855d0171198604580911d5d0f7625584ad00720444038806f14ba408c3308ea504e20f7480d46618cc209c480d466180de408c01c806103ea38342918277209640b4048843328ee48da1eec1f50116039494187eb101e47fca67815d091a02f412343d180ea04444fd43618f56169c79942bd80d6571a15dc0f323e1089620a866311f6225a10ac07502660894ad0806b03fe01b410a8dd5095a3d74acc421580ea08940b7821500d601d409982252b4207fcad984a91eba38ba10ac22500ea04ccad080d5018e079c15e840900d6089403a816f026656847ae8e2f057607fc29a806f1c26199c71883d1036a369c21383b9042a387a15ec22500ea04ccada42bb844a01d409984a7260e0aec2fc95c285771a8400b802307820efc11e422580d6089403a806d1baa044415e8e2f03fe14d415d81b506c2387c1ee80d5018e109c0f3436180d601b46ea806f1c260b1407b95be85770f74112806b03fe0af471784a91c5201bc709807100da38c433382bb14be0d844f38381078e46ec53187c10f7e38cc1c386ad0efa1b4c52c436194be01ac718806d1baa01bc709807106ba0d8471391bb0f4a298c49d87c10f7e240c71986ad14b2198436943dd844a01ac15e8e2f03fe14d403a806d1baa04446fa8965034e03d497c806b00da37540d3806f1c260184010922905a20b2c0c98e2712e6387215ec06b00da08946ea806f1c2607fc15e8e29085e0f7440c915d115e22dc6fa8965034e22fc32b8665116a38c245fc06b00da37540d381ff00de384c25380d9018e01c403085a12a4256f43ad8d7d1c3e150c0798806916f07fc0358e29085e01bc70984a700e219aca908d7d0a86532a1eec06b044a0f7433580c700de384c0368dd500ea04449cf8e2701aa106c0f643dd80d6089403a806d1baa04446fa81a702b90af603a806b00da08946ea811100de384c0ff84b11b4e00fc707850d0a3e38b429d843307ba20449cf82bd1c4e06b421b8de287bb022c037806b1c26035c030802311721fe43e8896d09de07d470e86eb1c160a5414e82af014203a470f42bd844a01ac03a806d0b563752112c22501de03940ff84ad09560af485b90b309623ada15ec22501da03940ff84ab094e036406382bd0eb616742d088b70a4a0f7245bc66b1d350af611280e503fe12b4063801726ca3b12112c075007201e43f5880f03fe12b403a806d044a0af445b8fc7022222fc4878667128b157486e490f80ea07fc25680d500422514706890e928b03540108523121f3b140cb81f10abe402245fc07503fe12b40368fc7022201bc84187ed0fd600e42538061004a005c86d80910866533c4b69065213e1a8424189710a5522de11282bd0fda1fe43f588b700ea00e40ff84a701b2035c063806f00da008c25888bf1f4a39dc335859b0b425484286851f0e921d6c7e580a11f8a3edc2a186ad05921c6c376829d0dd60a547d848bf894e1fac4078075007207fc06c80c700de01b4088866b0b36147c0ae815f016a02fc0d6890f200e10dc45f490f8a1a1fac44d88a50fda01bc030843309da12643e88603048236847fd46b1847a09f215ec2bd00ea01b43f5880f03fe12b481a8fc70cf7069c2d5c11102b90af603a806d094e07fc25680d9018e16ac2cd898f0a4a19ec15e86252b9519ee7c681991ced16ae03a806d0cca0af47c68199032639dc4d98f7c857b01d43f5880f02220af481b855d836a057215ec9e900e908963f5880f03fe12b4255807500da433c7e08111044a19ac49b9030844b07fc255806f20fa12b486787f310ce1fac45b91ff094e036406b80c700e201ac01185a12a421d243ad8d7d2166150c35682c905fa48ac38d829d296e426a0ffc075094e036406a80c700e201bc03681ff057a089483f8fc302de1574ad790d50cd61684a9087490eb6436485a82c901de48dc3f9886705fe10240f6455f877206222aec07500da01c41128fc303fe05bc15e8039094e157486a80f10b5608940ff807500da01c47e1816f0222129c01c82bd0aba4354078855f0cce435c0da85370cf60f1c0e780c7002e203c0ad83550d62528c21b83bd200a02940cb8ec08d6301c4037907f00d6018401182ed058a243a2afc1ff044a01c4253807500720af40368fc302de157486a80f1022201bc83f806b00c2008c2af90d7036a14dc33d86b1216a0b1491b87eb121f23f4047808b011a4274760900504fa0ad4a2f46b1844a07fc03a806d00e23f0c0b78111094e00e415e855d21aa03c42af90d7036a14dc33d80d5018e4e5233dc06d00e23f0c037907f00c20e0486182d106ba25a4906455f83fe01d40368071044a3f0c0b784a700720af42ae90d50c4a))) (q (ReplayFast.packedGroup 6 0x13ec37e4223807251f210ac09900da0dfc1bb91c10f02112401941ff8e7a037c39f41fda4f2060a08ec2b10237015c0524117885e14d49cd87fb022b489c24840b980a244fa03ac78f0ce228fc3d240618d5a55c2011c061004607fc03a806d00d6565405c84ab1b9a046c035806d022e373205cc21500c25654036806b004607fc03a80b9022a373208bc1991b310456035802300da01d44da811b1b3102e6aca806d026600e425680b904e23e847ca8a7301da4a0c3f5811723fe01b40378fab03ea0b14123848d033239fc4d98f83011a044ca6740b9807201b425380d9018e01bc2d0859b1eba1d2428680b9096204547c48e6d04ee09c40728f8b1f0e0a94162946708b1045625384b104e2548408a817301da00e4037806d00f21fac8ff81991ce23c54741411580da066473740b981b2031c2d0874900da3d7406b806f1f223e9c076817304ee54847dc8fd9058a48dc35687eb0fe647fc433922b2ae6255c7d98f9d12d23f32030c023042a07fc03a80b9022a199433580d701aa01bc0368061017a02bc08e8173034a06a40d58f851fa23eb413883a7082e0ff47d1835523d1047603680d500423e5c0d881b71ef60bd47c74061895600e4332866b00da01bc030811d1f223e247cb84b104ee15047368f8b01160394162927111fa20f43f5807904e23e1c0fa82a50272088208ec4ab0cca01bc036806101da05cc0cc811d03fa3f5c7d38e790a8209dc4d98fb91efe0b1491b808d23a107f6036806f00c212c428f8e711d0239f413b8541012222f473a411d818e01b40128017014e517473c4115817219ac036806b004601d46e6811d022a366208ec06d00d6046e4d981931b950456036806b004602e433589b51b9902e603a80b9078617e452940b98046045425381ff017201b40358ddb042a01d413b8dd300de37441388dcf03ea011407b8025002e371c6cc82a528ba17e4286848508b21a443fd883f044504560ff802300da085403a8133095a279c7ca8a7301da008c0ff806d095a08544d08115022f09dc7de411592ca008c03681ff095a01bc7d58d7900ea00e410a8061058a48dc3f5827123fe3e840fa91e9048e1e4424686a90f4a1f3449d8117022a24ba05cc06d136212ac2568fd4804707fc0388023023612ac25680b9023a0d3452e866714ae06d40fe434d842a07fc08d84ab095a008c05c806f211e01d40b789b912f904760ff811b095a01d40b78d69128623ec1e887e081733d7403a80230266129c1a28075023605bc4b281ff095600e40118111042a01bc332811d034e07f484889b9017222d20fec65700ea046c0b781ff095604442a0855d0bf220644c388f313420d84319411d80de0184821901f036a150413b8f272051046e0118075022208540ff8133094e031c037806b002e046c0b6811d069a19ac3328df904ee37bc4e8842f008e37cc162890f03fa029c2c684350fb107f6035866b03f90d360118075042a046c0b689e7084507f66ce94c10699047609984a70689046e0118075094e046c30081330431046e4d0802300ea04440ff85f9130e1eac49d88d7023612a429a883b0cae01ac4c5863b1c7e06d44b7411b80461eac4a088b3127201d42fc89870f06259408881ff00de01ac03084b5085e011c2e28457132604744d3878d03fa3864332811a83fb44240fe87d722ba15749cf87b6823b17e44c384571326008c320811b93a2046c351402380ea112c011838902da268408e838901da01d401c816d21dd0e262538025002e0f741c885f900ea07fc10a802312da0e243f085a31ad125b625383dd004a005caca85f907210f7610a89e7042a008c22581ff00ea009400b83891342265c3c787a5127625044a188d7116623ec25a87e10bf251741ee89870a3e4e744c5883b8b4e171a3f0c663131d0e26253811102660364063806f00d601840b78def1bfe12c413b8d9d1be600fca60834d0b3614341c4434d80d601bc6f782c50116018432b86651bba06d42a089b70faa23cc1aa835d0c6e37dc3d789c2857b04ec523411b842a01d41a68a52804701d40128017004605b44cd898f28ba01d40118199042a143403a802302da25944cd80f5034e07fc29a84ad022201ac0ae91f11032484c46988370af207840c982ef04ee37844d98da4804707fc25684a700ea0854099806b057a008caca8d9d04ee18046f98e0d0a1a148c7238dfd012210cc4b681ff095a01ac0378def058a03dc10a8d650a6a01d408884a7008a07d4a6787d90236232c3a481b50fc215e2011c2bd03fe085403a89e7004a005ca2e84ad00d6008c022896c804701ac2568d9d0a4637f421980910a1a01bc6f784a704ee37cc16280f70a6a156c0888061004622743508ded03ea26143e8815710860912011c09100d601bc6f782771be60b1407b86570fb21d242bc88cd04e2008a3ecc06b00de37bc03086e90d4a09c43ec8dec857b01d40ff821501d600fc256806f00d60af441d850d2b2a37bc13b82711be637b416289e9054a11643a4946693d312b4035806f1bde03ac03095ab07130e244b6483b894e0af4012807503fe085401f8111002e120c348808b095a01bc03595951bde1a8413b8ded1be607d416282a5044620ec8ff94cf091a091a15ec07503fe08542fc82bc871307d416284591b7a1fec0ac8388857b026c256855b1be2) (q (ReplayFast.packedGroup 6 0x1e3c3d34b8d84362cde18c833a8de71b8c1de86f3166e2e3267bc78728712cde0a08787166e3eec67b8b518436381259bc1410f0e2cdc5a8845b288d2e363c384df17322c2404f8fcf126a231c28d84530dc22e32379c6e30de53f4e5af8b9d16ad374e499891717391bce37983bd1f3e3f4c3c3893511ba05047ea809f1ba605e430e85a50b913f563c387ad10e639b467c4fd396722d4c5cac78717293eee04f8fad1ba539b610d83409bab1e1c6ef46f38dc61bca5dcc79f29fd2e7633c87150ddd2e5622d8b838ce654025bdc9050d252c1e04f851a813b1e1c04e8dd48de70ef41dc84df0de60e545838b7b013b116c3c3893512a2478c4638905059e146c41e809f013a07dc94f946e96f72c1c26f8787173a3eec4a889050db654dc5c14b078f0e137c5bd8b95160e027c3d689351066231c28c855b1f5a4f640ce93f917711bce3c38dd50de61eb449a8b95160e1c1c42e88c7013e0aa428c82ed1cd93f46a2187ac93631e844d84d65813e35927e7c78716122f0c5cc845b013e50da7e6c3d323253f16383931490db0f4c4364fc3926a454419e88dd0ee2172a7dec8dd0b993eee5ca8b970e2a478a7dcc4490d1d3cae20887071e553ece109833a9f6339e42824fad82f2500273cc5471cf13eae2e081870c393ea62b28dbc9f4f151c2824c8d80ea32327d1c3f31f431e743e34f9f82823e76a8389aa9f2f11042a785049f272f146ee8bce9f234b144b14f8f8e0e478a7c5ce83176d3e2633992309f0f0ba43ae4f8581364f627c1c7550f853e06046808b1ba5287620587b114393dfe3cd87809ef3151c2d04ae983b607545744d759aea1e927bbd1b50f553dd628585470a5d3dce0eb89729ee3075ca8d4f6f9bbe2f42536c099006605245364f6d871e0e027b5c12102913da63c1878517893d762378f5d0242175a7b3c023146d28260118a089ecb076c7b1c3d3292528c60118a309ebb11bc7ae4f619056175c0998dfa9ebf1e0c3c489d69ebb05242eb4f5b8a163d4e06e816a9e97070c2014f49805e007c0a74bcda3722f327a3c58b01c13cce0128f329e8b073c2084f438b7600ca79ac79507a61ed2799c0d90a153cc6224850a9e5f1e7c3694f2b878e4f2a792c1411e471e24a794f198aa60b8c78c4a5794ae1d843b186f511ce184252bc94b284e461452b4f218f321b4a78cc29b0062142a78ac1c1024e062a783c2130d45392e1e38e4b0f493be608485a090db21b44e04ef1a31e254449d917f28093bb62a98ee5aaae142a770d3e903413b7e33895009db724943a64ed78f261c3c3d94ed58b4e19c418c92f29d9b52a46dd4cd38e161c546694d759aea24ea765c03306663ae62de87809d5f169c9e691870b8d3ab62de816728553a864e0945b08293a0e3148e8183b6546a73fc0f7253939f620a925d0f4923d68c288f49cf7160473cc5530eb939de8c884128b47198c2d187aa9ce30f3c6284cd984021a8a3ecc7d919b139b62ad875c9c9749748cd4e45a58a237a239c58b08e614ba721c141282538fe7a68f590f623d5a71ec7891bbd38b63b7833c9c4b05046924e198f061e1c5d54e178e1e52d2708c1b901c1383e3c381411c0938369f48dfa9c071e0c70149c580462712702d1510681380e8d890aa956b075c55a4e019ea61732511c023144537f62b689729bf7076c0cd4df983b6198ca29819a9be3076c64b4def8daa1d1a6f5c6e7121d37a60dc81ec9bcf0f649288de1a4ce1ed26eec7851ba937366e6887e9bb745fc8c485c91bb31dc419e4dd7927a20b26eac673284d374e3c38141289d37466ef8c929b9f0b8c3a149d183b627426e6c93d24a5372e0ed89729b9303c49914dc78bca52226e2c78327d1370e0d792448723154c1c84dc181e256026dfc08b2ab936f622a95189b7303c4a464db7836a4eda1f1c2cd07c536d60d993809b6314e490f49938efa264a6d7c107272d116602084589b5706c4aad4da18a8653226cdc2db29650a1e166828692b703d44ad495781e6255a4aac53f12a9254e29d8952929f06dc4a7494780d2251a1eec53307b90d860e2836092e307144b8411d81fa04726ccc1c72561365617394829b030f4c8d44d7983964c2a6bbc1272741248607289208c2b071430a496985c225a26b4c2df2225359688682aa9ac71b7437384a494f3141c28285b314db10ec2eb4a638d5a22f252bc76d0c21283e50780ac947f023404793e0941f007c02994310a1127ee06580cd052a00c428249e98ab20b8c07049e78cf2509a4e8d3e90339270e46284889373086c15549b7a21a0aa248cd3d104364fcc48c49b590ba26ce3c487ac93630cac1c1499b87da557a402c805000200347514993876e0ef48bc498f81f602924c5c8fd130b0034248497d82e23ba24b7c0ef117925b63bf838692cb47ac03d494181fe02aa497c29f2431243e2a982e30df61d0245ed3bd2af522d62ac81cb0f821952459c1fb2aa520fe325940082a301640a8483d88b6526a3f0c7d919ae1c2466e47d98e1e1c2c66847cd97120504653473f9a3a116c67d4615825e185239ec4d92add1aa60fa82d10489171607c93b089db013408f814a896b16cc30e44b1838a054a21ac781087a108e344803287bb10c428784ec87a31af4ab543918df6531a1c4c10522910dfe103917486c3154430b8654869b049c92442f58d16) (ReplayFast.packedGroup 6 0x146a237c46f1eba16242eb8c7580a614ba012cbc10a0a00c4012801f14d92f06066854703ce19b228dc51b033e2e9e2258b9d8266175a5b2ce6b06812d8e3c4918f112224d447d883103b637ec09c865d16062bd48f187b108212d060ed8fe8964b16cc589c05d0db701642eb409d8dc61b6c04e83bd174e348471e8d232a823e8c5a0491587a644823f1c715173a477ca5a44e399b20a5204ec3b90db62d8c5b2809d18f21b8c36d8fa317ca550463b86790f2231d41de84e3164902763718b6316ca1b6c04e83bd1f463fe47d19541162640dc3c887e30e0e24523f1c7c9172a0f1c3f14ba3839e524a3f1ce7905da1f8c3d24b658dc62d9436d8b631746349c3c484df23c61c545e04ba38db62e8c5b14b658db62d945b14d1f86560eda5e0c6dd1a392e8e36e87891f7638f468f4b659a3238f468b4b638db62eac5d18b650db63e8c5b19541172e2e925d1c6db17562eb426f902296cb1b8c5d14b45973a477c7e246db8dc6027436d95411f462d145b2878717823ccc6aa8c211daa34d2799c6db168a55047d18f9f16c92f067cf8d4c96cb2f0c5e78bc9172e2d9a5a2c6e316ca027436d903f205a3e8caa0878709be2e5438391e302823e7c5a24b958a1610ec79980990f920fd41fb80e10b221d7407e852e96cb1b6c3c384df180a3e8caa084df178a2f045b286790f361f0c3838b95220940fe36d809d206f141c816c79b26f540ae3c3918ea04f086c8aa4cd98d063362810c45b16a133de2a38cf6a01f3f545944fd78a164efc00f898e9f9f01742424fc58e2a1e4c3d94fc38b4e2d424d8c25513612dee22d85c796f6236c2e34fbd843643f2716c76b0675344609e8f9c99ef163428346db8db6027467b81410f0e3e7ca738d34975f027c0d046db8dc62ebc1de86db02821e1c04e84df1a2225444a5890512223f3c8074d118f0e539c6974c099c5a1bba5d7cf9f0db52e4609d8a9a8db702745c8878709be25444a58905231224446048baf17aa2e74a9b8bcb0db62e3a604c4df0daa2f545ce8bca97231e1c5c88787013a25448c486e3175f2ebc2d389990b912d065a08c09174d301e18c8789265930167e291e292133ef44844b3f8f0e3f0a48ac4df167e1e2448a8fd71a212456339821b0dde24547f64b3f967a2d0c59f867323722e569ee86ee9627302c5898c05180e19cc10d8b94813b02743cd901b907e0e9e1d387c69faf19e48f04def843619c45cac78f221d1f7618c87970fb92d166a58c190cf22e544e048c38f921f0c3bb83a70c39027604e84f51fae0ee46f783b911862d1463c941f18f52d167eb88c3077a137c8108789168a38f46908933122e2e7436a8d1c9a1f2174439841520360ab25a2c7891a462d146878d2703b61eb44998951283a22644398917127a1d9c20a86f5053e43fa810c8c320422eb2811d2531276244c5ce86dd1749406e0cc83409faf0ef4461901b1fae40827eeca5106813f5e7ee90230f1238f47eb50239c7a2d0a810cbab1c32377a80dcbad1a462d147f28d189bdf16346f7866c9187027480d858d0cda230c1dc84f51bdf37bca00818503cd37be06581071bde1d7280fc7a1070d406e46186e10c0140463d194fe9f5b036c0f34bc7920a54da5a8c78729c9230e04e83bd178e230c7cf8b509c03086c7074dd58f0e45425a8c1410f0e37547008b5107722c9a700c3b9190d37566ea858d0cda073c6a68b59043638026eac1410f0e37546a14e0182820d047008871089620c4297809b0341346e187875c91870ef45e381410f0e137c68d88c312a224cc8bf8905122e39b480748c39f5a05043c3895122fe230a806c58d0cd93eb60a0878709be40344a8917f07723eb47368b289f5b1e1c499891712a224141958fad201f3f4c36d95371669403680683b91911403619584df16a63eb63c387ad106625448bf814106820cf43b7942704fe0a8c14f93f5224205e41e383b69bab1eb44198fad1bf5346e7cf8bc7978e33de5e88dd5179d2f3618892c6978f137c5e38bcd0f0e478c4a8890519ee1b6ca9b8b8e99ef2f5438a8bca979b1e1c5c8c951120a2f3436d8ddf2a6e2e425e6c78712a224f46ea8bcc9803076c9ec82a108252f1e3c38bc71bbe2f12379c21b0cf23ffa04ec3bd0de61b8c04e8fa32a82300467b8b411813346c6048d13200f086c3388fff9cd62cda7fec21b0632161a67bcfa309be33dc7fccd170f1225448bf8c0b171a2d0a67bc7892a8233dc4a891e3127a1c1c3e1878b0f4933de6888c050f2e5072600c6f30dc602747d1954117462e945b18bab172f1e5c584c7850f4d02763798fa3077a02745848b969733146ca8b8696972f05043c384df172e2e648a889c1162a027c67b4b999db230025cbced9182d2c261de86f3013a3e8c7cf8b08972b4cfc4374b7b920e54d2584c1410f0e1eb44398b09172a27046014b098282230e4e08c18813b550426f809d17322c245e18bc908b6027c338851b16f6230a04ed541072a137c04e8b9b172a2f1204ec787231e24ec5cb809d23722f025cbd1b9172d3f963c48fd49f9f19cc10d86948de71bcc7e78d23174e3f7671e8d209f9f1b8c37983bd1f9d3f6602a80ac9f9f137c7e78bab0f122d0c7ebcfd51a2d3f3e3c18fcf283e2d1468c8fd584363e227e7c78317262eb45d1867323c6254438a8905174a54b436d8b849f77))))) (q (q (q (ReplayFast.packedGroup 6 0x43ea778c7070f853a0e09e90729c970c647354df98c4a1f1a604c79b181137be46288da9bbf04f45654dd98b4e442a6e8c01d0062120252bc4e514ad37163b48b509aaf169ca784d4f8f2a1ed26a2cd271a42472468e4d3f8126026406280d329e9260e01189829a771e343c8878f183d33fe341822b0d4533c633c87090de133662d88f7e992b073c8c94c8d8ace5102198c331066600ca643d16b0a0e3d4c2fb4c6f8ada43ea60bcf750a59304616b829498130f9c3e34bd1929646148854bc9887614125e1c78d1d0d2f0619886830f012eee385874c974f37643064b9da3661eca5bec26d0d4510d62d2877108692d9e0ff90de96b7563c3da4b4d853e1d3a4d5c79113552c9e57f81a0941f0bcc5074b158ad2027c28c4af38e1e1d3a540c5692889296e3878a3185e61d3a507c1db0f12230e8c88414905f0a941a0451b88761422237c78f28390e8e7bb8340804b00945e083a2886b2e7419e43a78c5248d21d1c82f0dc60e8c5e78f69231e24ec8dc8ddf179255045e843a3804a0e9c3cd937b07450e9e1de87890dc620bc01283a71abe353c7de8b5a874f0ee43c48e3d1a6a350c7418c92813b076c32e40258772027428d83bd0b6618740c28fab105e02645d380250b1a11bc3368a310756079c06580fb020e14bc3ae844b08ee11e421a87471f460e9c3c588c317922f3c03a8bc29187283c3d2893b120621ac46195c5162a273c54048c3982e273c57944358d7610d243ac1d70335146e1dc809d0b6618740bc882f0a362f3c5be8bbb0dc62f0c43a9541179246e403a893b08963d8243ac7831edd146e04e882f10ea146c7d186e3077a55042d9861d02f2230c6a68cfd1926350c5ac8d551842086c5b1867106322e6441648c3aa82296caa085b30c3a05e4593813314f2175c2a9937b08961f243c58e4b1185296e69d8b4d1bde34fa28dc3bd013a20bc2d9861d02f221d43c484df0a36296c67e8c9313a22d62593caff1bf6067c637809f164d2bfe3c493e894b7137c04e882f0b6618740bc88750f12146c3c485b30c3a05e452d8ddf1929296e71e8a5b1b8a2d8c5ad451b99e2146c5a64a5b9c7a33fa43ac09d0b66187443a879b074d283e6a68b591aaa401c61048c3991a321a43ac82f013a0ee42d9861d1f561b8c43a88c3077a283c5e88bcf1ed2377a507c44b0b6618740bc8a0f1c7a35348138b58941f32546af87ab127620ac6fd813915fd230e04e8fab0b66230c2eb852f00a6052243ac3b90b6611bc5188c811a8a350c5dd8d3b10ea175c0998a0e90eb1e343d2893910ea442452d84f90b6602642258479006607cc19880751a7e3a5c60883191ec63cd46c0836303a207642a282d323b9283e1de8cd8918720bc04e85b30c3a11bc51884f5030a02642c880e1141e1cbc4614a0f813a16cc30e882f07720ef428f85d70266156c0bc8a0f0daa2d9c6048d571bf22df26abc7891bf23742604cc951abe076c6e2819a96cf33646a24a0f813a16cc28f85d7026620bc1dc861d02f23eac3718a0f0b66147c2eb81330772156c0a4801d1f720ef466c8c091aae2f3c5b38f6516f9355e3c48ef099b3350c5dd8d3b19b22d32507cc951abe35145078d569de3372c6e84e6b8f12465a5cac785170521b609c81d510d920be4178b9517830ee45e04b95905e2e54283902d105e3b4426f8e6b176e2ef45ea8629168a1b745e54c05a2fe54e25caced109be2e5477886e31ed230145e24ef19da22e545de882f07722dfc5ea86e31ed23e2a5cac82f1da20ee473583bd0dc6137caa08fa31de21e241ca91e3231e1c1c4488b950f9239e41e382ed1faa44f45a781db08253bc63c48b531a7a32246a58c1903b619e48c78951284e22448bf8415053e2cda76ac21b180d3a5e3d086890f0139ae7688e6b077a1e2426f8933122e3f5436e8fd29cd70ee43c48ed1105e1b8c6978d531a7a3a0c6444dd788f214ba6bac7831de133663c6821b1ae92f061de8bc08747142c3e383a32aad31de3b3941c98130caca9e4bc199ee19b47eb8ba781ba2f02417c3b9105d2e668bf8905067e2e9c34b4b63813e4f62507cdfb1bae46e2417c6e3013a0ef42d98fab0c3a06147688e6b105e283c3c4900f09be16cc30e818518ee14340bc839516c62d3c10d87890b6625448bf890519b12d8e3c48951126a478c6ee890510620b3c9ec8dfb026604fc2eb844b1b96526c075821b28de49840504a0f813a16cc7d5861d030a00944178673077a3b4473584df16c631c46418b29013e086c5cc844b141e175c0f58ab90292075c6044b63813a16cc7d5861d030a00944178673077a3b4473584df16c62d3c679821b013e2e642258a0f0bae07ac577814903aa30265928e9696c71e242d9861d02f22d8c0ed918f23c62244795482f813a0ef42d98fab0c3a06147688e6b0f1205e426f8b531daa3ccc2c6866d039e2bd40f38139020e066c3ae882d105e1c1c8bf891718113cce64487890b6618740bc8d3d126a20c46fd813915e93b566448179004a33e44e88d3c9cd705e426f8f6916162f147358ed518ef19cc2c68c770cd93b565e28b7f1ed22ef44a889351f26076c48288310336067409982a30bae112ca4d4e6b96fe05e40128b9b177a274604f89d09a471e7c3c04cd9a9362e9c1a04c7783ce041c07d875d0a5e1c1c22592d88a3724d404f8831118e) (q (ReplayFast.packedGroup 6 0x56068c0819aaaff0f2452c4a918c3a0c845484e319f92565c718557b89be1bf2abac6fb0a0929f643e8a5894df086ca2b4a5f8282270252cc31b073926fe43e839c82af055c4df85fb1ecd26fe0ab87a30c5a17ec01189ab13c518b62fd89c48483050473541578f361e7c3d18157048229ba2d4c1410b9909064eb89eb145229f452480d5018e01c4037806d0042005c4d0814f027a07a44e081d710d23b4c7878f0322121ab41ae94b482af1e6c3cf87a30f1629644df89dd13a61e9449d894311ae207c47d8021002e053c4ba8a291392259c06a80c700de07a452985c90b9a468c0eb85a90c5a198c0ba81771e0600f407882430482055a52cc7a314b22794688897894b31e2c3d2893b10d6294c4e04a2994be28a42378a58aae71e6c038806d0b72192c2fb4a2980461b7c514557180de01b43be8775070d4efe70986ad1c5533de67b93be9b8314d46e043e3835e0f8a33dc16d0cf53c6637d8f1888b303a422c4f698f123da2ab3c0672b51055e032815689c302442705387835e4e1a318c0650c614836032920ca95f10eca5753a385ba4e8a724c0651c91489635694cd244a092aab2c4af007a01eaaaec8470fe201e400282469d4705c46e084ad22ba24dc00880031d45556e0468da8aaa7013c8d6482fa31e2544448917f105e1052aa8c13b282554ee02d9171029554e60ea918aaa5f0134044517da2fa1d72a92c05b09015486323866caa3346dca7fd18124b54ff617984129d0f04e4743472d8e5a4ff28c5c5a7027617248c591b687e30b74a5643ef87e20fbc07054f58c7a19b2816d02d274153ce31491a8a9e3036c06e8742a9cb1bfc6b486d296b70f3c5ad54cf8126026429654cb812a026431054c9a8a24df429354c382ce0e1aa60c38504b60e2aa5fd2fd264552de3bf9428a9671ddc3bc8130a9531a0c115824f065a0842a51c77d0eea0e12366c6cd0f0152862d385caa91b0f3c8904a9d879e2a72a45c1cb080544de0659136a913016c0a753b1a76232627c5c7a31f15520e97f875ca8fb18eca005477ab3a37d4ad18dba95b32b64378547389ca1f8aa37c4770a5d51ae14f840ea8cf11b42da85d6a12f1c8437f4eb98f3e3ae2829d0972a5e414a9f9c09927e52c361e983cf161951961e7839ca8c74bf4a29545f85ae0a5aa29c5b92a75513e16b82dd0dfd511e16b8292a8870a041cd4fd581923f5282fd0b11d7a0a9482f54399a4e3f0c69c543784020a629f9c43b00654fbe21d8e790a054f86170829aa7bb4cfc58553d5888e140a70cc7891c314f461748746a76f15542525331a6622d7a9d8cc5d079230929d0c3cf08214e5e191953aa72b16f409852eb9e6618826dcc03b1b714b1696292eaa7030f3c5eb5365870e04ac3c0535b81960324201533f96e20a045e753319abe0a0462e532d8bb217848a753238f463ae298ec7030e4e0a4a985c327065200ca3d3c7831a761e9a97ec32d25f94c1e1b58780a60b17a42ee8780a5ff032c0668746a5fb0cbc01952f98a96166a3dcc7b30f721e4c62a83cf191d3c9e0338f26a5d730bc1ec8beaa5d3159433152d98f4616f419787809ecb320c9588f64955b0f24556480580d22012963c05b0902053c191843c97cb30a41ec8be4a58b0f4c1e78be0a57305a4a1552b198fa18a464152a9824604943c0529f819a03740f74f6598e231f463c8f6518d5370e0fd8dc2a53b0f3c70b529b8ace5112949c5bf0a09248e385892296cb086c5b24efd9dfa0cea93cc1331c09499e06580c90809498e5ab821b179549861278386a4bf143c6e452458ce61bba91bc3f32205444e8898950a4570fcc9b752218e0e4ab28e4c45b2391487e3209540a4330f9c9b74f8f8f0a3e3c9565211a4c615e28f9cb5d04362f4a76dc9031db54786ac687b4a3bf0f4c8d9d1b31c2d47461e99494a393115c6514c9b88b6326a8e2c3f50e5e1f1264dc457193546d63848f88a217163c2bf80e091cf239c88551b18cf21bc27c9c84909dd321e7c98c86a35f1e14a8d50278f0a409a8d0c6ef11ce183a8cdc79f0f02108e3438422a32f11a42eb4fbd8f0a3ef28c3c5b122f31e148bac21b212a2542778c6251de14256482917f06820cec099876f212a175a8b9c229046a00ca8a4c4a30da544fe2dd946a9fa31e147e850938c52424a88fc7851359444e48293d50ece1a52887c6510f853e263c2918f12963e2449289110e9e0a7c84750ff8f222c2287ec1dd232543c67fb85ca9943116c22b8ca09bdf37bc28e50efa60a240286bc2f32b1d434e3c29494a197241447c50bf8ed2183285ec56912e542ee09e8ddb9bb6254284ec3c72929426e8c7889114d542562258696a1271e1491a50918f0a463a847c6730de1422e3c492350ed639aa83cc21b0b0d41b63c4821b20d325448bf890520a30cec3b78694925724ac3a9504385e643ec7eb840ea07f1e1c8df4a1f926619cc50f5037a34e40b6a2d833c9e8f454ca4d457d8afa3d1a813c21b2659408e2728516978f2f1c4a8500f827a392a803c7851f1120f63c3915310793fe62b385169faf1f9444a4fd581ba166a7e9c5bb1efd3eae26f91c49f2715442834f8b8b761e027bbc4df27dd37166e2941c9eeb0bcc493475185e61d427b7c1dd2a353d962298565234220ea7b0c70914613d7609e8e6a9ea71c2c3ca87b29e6715442824f2b8ad2) (ReplayFast.packedGroup 6 0xdc472d56a38a86125a223c551088d5a861b68e5a9e23023c788569f9cae5184727569d8bc63932b4ad6992d295a6e0098060ad3303dc16984ad14c52f2628f8bc8a59714ec29a8e631cca026496556978a3e397ab4acd9704df09bc72d56939c9a4e0e2f88e66a66f143499b8e5d035e06cc727959d1c994cde2a880af017a068c3e0933727a2106c20187490dd61bec1ca85771cae4e0c46656919ce2396ab42c25b1cb5543672c82c901ee12b453194219caa4ec61328e5aa4cf0ba47cdc7c1266539c67388e5125c6049c72781b1035e399c72e841f263e499c32081ea9ce306946bb8e4e992301847304c5784f6396a629c6ad085e150c24c4c2ba842296260dc6670bed2fa635d950c897712ec1e8449b89365a1436782e70aae51442528031088a095c38183fb0e8d2f9e052852e8937155c24d8d6292ef32444bb4b2b9ce2322203acb2b17ba2f7c03a93b097bf2fa462b83c9183d2f7660d8c8b0792314a595d2c5163601d4591cb2317ce0f646154b2387a60f3c5ee4b1b97d20f4c1e78bde963317942ed8780961f2c345878b1b07b22caa586cb0d16320f245914aad953a2ab455d4a9d953a2a8a73ad2c5276139be73782a3053e39d2737ce6f05423e6ab42d6850882155c6b1568f98f205045bf568d97222b8ab45c5f50f015a2697e9428ad0f5a1c6488f08ad0f102c6488f40ad0b1b3c17385572c2e1d1c38184451ac51cfe39f8d4aad07151447e5681838604c2b3fc43b09092a7e8f88e490022124254eca9d153d2e460a08b9091cb169c472860a97b70f3c1e98bdaacfb04b40c4567b820a54ba9c0c3d3270159e66068c49079231eab3bc3bf02993a8609c8ea0aceb075ca8e50a58cf24292b39c1db236d59c62d88d22acdf2264934566d86420f24a6b51ab813e05040d04eb585e646aa745c5a7027617224fec2810132024c04b8095013e3ad474584e502fa27f2b35c1391ae959a623b94ceaccf4fa48db4fe99fd23602b32c6252a65598e1408a1e9e3b0a8c1508f1ca57b0fb49b751e38f0a478a816c037257a5842749c09f0a39382681781711f7d36960b78f4c9b470c6c81648c383b6230a357ce930d5d367e6d18e091b3e0a7c6d24e0985420a8c704566181a2033c13483fcacbf026404b8702a57717542424e1b87725922703d23d14b1251e4a392bb1b55368e6d18e07054a386ab2ec5b90c45596ea28937d0a550cd6018802f066902a623b80a92845596601785bf2bdb1884af6861aacaf025c04c934a845b1a0c1169422acab192c98a51e1879e47849d05653863e04d419e5651879e29f49d0564f95de15a456a5647ac8e2eaab26c625282d592e12a86e8ac930f04134564788b62e6a0afc11102bd591695e95a8ac87148407f85470b3959068a99456ac7f004c123563d8a4a4f02b1dc25704f958e60d985aaaacb03c4ab256378a2237229bdc65126f558d60a08d0cac672a6410d8af4ac6305ac0168256818703dc06151a189ca4682b17c31b05020e82b16c79507b2471ab15c6850dfd58a634287310dfd589e1e49120888f111c309850aac4b4aa401956238f0a454a258c6210962186aa19d4d5052942b638390aca81f50cca0756218e0e542299cc01d2671587e0779282ac3b014c056561b8e62266ab0cc10103d152fea5f803287e315641f856178f36194c3e34e158b724f52110c0ef058607dc01d829f05f23854110560980c603bc1618806a50f4a1c94150ef8b4e19cc22d869309ca43ba84bc3d906420e6a7f5c5592c113a363429096992332447f58e8cac2b1d5c48756138242049430e55c18b1a149a390c721276932460cc8e8c985b57045814be9992230b41ec8be894c7150c531561181ca01f2b07c1ff0e8215643e3560d85c60a6a8d5d0f9079246aa85fc6292212461485f87b2ab1b0fbc3e34fe9ab1a3fa27f7c38f08553a46748819703263a7a748ce9103323fba74dcef7032a3c32746ce9b03263a327f5c1971fd5582e53489bd0436276ab04c2e90e85581e41c8864ac0b00b40a456038056120ab00d2a9029157fea6a8292abfb10fc24155fba9aa45da943d28705f157e63e08f20a3eb0b1c8fa55f7806e01eaafac0c901ba16725e4c547179157ce04f8a82abe30624af2c01b2bc957be190839cabdb07140c455eb80ba00cc23695d2abd3023c0468e8aabcf1a7cae940c38592030a427c1f7053e213aaf2c02f090549960d39264abc7069caf09265a4ca056aaf0c16d1cb545a60269168abbf00348eec01323b926ce43989b2abbb577464281d7157557760ed81d515e1576e21d8f32abb3484c2d555d789fa1882aeac63d0c3946068c091b6ab4f03bcad3807caba7017411e51138f0a444aae8c77b0c3a18842248f32ab9f1e6c3e1864b2b9b154428155cb8b4213dc29655c78e4a1bfaae1c3eb08550f6e0db83db23ad570670b923328ad475e07b853723ad56fe02e93f2ab7b192c9d54a1f8f0a287a4b7c2c512dd48560dc809502124852adbc1b9031156d60dc818900424f12ad9c0f7258547de0de91f6a52b018c94a55b18d864ddaad5c1b50b554b2e082806b03964b2aad4c53b08661242ad1c2970526083c37e559d824e25c2accc1b502c5565e07f85470a42029c00f8502ab2b19fc37f4a7d94fa2242ac9c7230dfd37e61e38df8ab1f03bc03e55858c4a1972ac1c31b1785))) (q (ReplayFast.packedGroup 6 0x5bca1c8c2d31cd2090c2a692b2869b1f0c3ba86fc84bf0b0429b862504860d341b792491c9e043c09485bd0bce17a47308781095a097c73186072b52229c455882311de36ac31c83950f5e101a12fd249005e0d341c88e59110e39a4169825f1ca9221e2a986f7298d0e4616482c31cd20e4472b43e1835644b21b6c7af1ca2069c1aa80e3018a3964121807302e2043472d836d1cba5b7c20583e1110e1fbc12d96e8a50314e416a9228a49b15d428691290c67180c3194e4985ba49324bece49092120d68f288b284875bcc12184a7106a39948f593931cc24ec472a80dd095e397c9bb85df0d4a1af42f38e671cd23934793963f05a60934aad8e5d0386393a121c8351cca090c29b8e67272625962ef8e60848725946cb93931cc2131c41a8e6523d6090c4be93b11caa068c064949f1ca64694b55497d906a39948f593b11caa023405b8e4f0382070c726824d1cb925969408e51106a39948f593b11caa25f404680010012393c0e081c31c9a39740b88965273d25f69408e51106a39948f58243276239540d18d6b12fa200473382d1058a196472e96ff01021fc441c912103c14a0641a8e6523d6090c9d88e550346315c0dc81bd1b2e393c72e808d05a220028f5c0f12de5090eb7986a5272639840d180dd04865c0c25294510872398c72f80912e01090e9d88e5505a2090c72e96ff23d64a02b82d3771cbd5c0e9c984c51cc15c0601e9294a7274ec472a93931c9a071c72e82d1106a39940dd8e5101ea5c046cb84ad0a6a22f43568e69106a39949c98e4d0376394407a85350382393c04681a32762395403381c71cba0b4447e88cb0392399c32c97011b2e12b42ba850d225a1d2440388ef01ba036c35287450f5e18d430186071cc64a54ab1803d1cbd5c069d88e5500ce20d473293931c9a06ec72880f50a6a0704727808d0346071c72e82d12452489c06484dd0112014472f96fb89524d4ab41c27b2bc14e4e41a8e652726394429a80f51d465bca9c9c8351cca14d49d88e5518ae06e40de8d971c9e39740788948a5c34b442d04f278a824e4c7304835ade620d472e81bd038e070c7288e4d28f63c9c900d15d126d3c9e41a8e5d0396399cb7f81c71c9a070ca3d81bd1ca203b49008f271cc24e4c727808d2762395403381a30fe24a0c72992e1100d4e4e2a2853d1cd247a473152e1a762395416297009e4f20d472e81c31c9e02340de8e5101da072c73381c71c9a51ecb7f93b11caa068c2a0855d1e4e457472c87f125065c1a900c4a7099a397c01e89650ab920d641a96d8a3d311041e84835a40247a472681bb1ca203b40e08e4f011a072473381a301ba0324205883503c2195c9c993b11caa0b4403381a30e921d544ab8e692d06217a41ad20123d239340dd8e5101da0704727808d0392399c9d88e5505a2019c0d18835107223f4aae85410d4a5bec7305201a3d239340dd8e5101da0704727808d0392399c9d88e5505a2156c03381a31ad658fc72d85e71cc2150447e885f04ee3964a848956a3d3037406491e92c7e05c473484d725c239428f4d3b11caa0d7416897052402394407687db23d25c0ab83c26d1ca55c1640b91e5276239541ae81a31dd21aa407797039ca65c061368e58a3d747ac04056ff837a071c72881711c995bf6a6a829a92fb4ec472a81a30392072c0df8e4d1cba25f472856fb8a7a398cb7cc4bf28a15bde07796f2a40306ec0dc8e4d2402393a940c1bd038e070c72892811c995bd6b508e5cade7315c6cb56eb91de22aab1fd6cd2c7e39440dd81b9037a39347278e5d2762396c72a82772dd62522b1fce5b2c7e5bc61328e54ac7f5b340b88e4d0bce398407681a300c6071c72e82d50382393c0469229108a489cb78963f09315bc635696ef8bce3982b76c4d725bd5bae0778e58a5034a0472756e9a506394ab73c08f1cad5b9612f8e5aadc703c494a56e180765b02b6fc2c705aa3964734810b0a9a4abab6ec533086213bab6dc2611cb15b6672c96d784ee396ab6ac39703051c7e734874b0a7203dc35282c10bce393403281b3049a395416f8e5729a623c438f87b12d9509360d9806506ba4a2491487d5108a003c12652898012002c94451678e9603dc16082e505c2395472b96951ca63bd48b396a6ada7023c0fd957cada30b0416c82db1caa39740fd835d049a20549074e7f8e9639fab67ce692d9b150c2a28e612d97177c73356c9ad8a07829c1c10b1cca14d429b93831cc15b1e20e8d78ad8b05c4981c16b1c9949ae161829f250e4c0c935532385ca00b409696c50f024c8c3cf8256ad8b00b417286c72d42095a896c53722595b0e25f8e6485fb1d2c17e5369a6d2396ab60ce5b04b6394ab5fc6eb053509be1378e52ad7b003c12356bb80d6040c07056b9895a199473256b783520b1c47e56b5811e0b3491452b3858a0b2c72c92b31cad51c621e947086e3396c1b88e4ca75b07d4162853500d203dc06685590aa6399c7318091275a39440d59229244e56a425480b91cbd4eb6048853500d25aa4ad488ad244e47949148245036a06c41aa8e4d275a393ab59d6a91cb203dc01d807d0fd62294a868e690aa656a473156b1853e395ab57c101291e365cb54803b2d594b2e2a092cb1ccd458600d9160ad5b03c403e56ab9cb209d472d56a9895a12a46cb91411cbd5a9e14f82fcad4b) (q (ReplayFast.packedGroup 6 0x7ec16e8e592dee0e9406f808d016e043c0178843108a48b441192290516060c29d86eb092509be1ab826f1cb20b5c16c8e571caa17cc42186230d4a3bd2311c5f310860d5c1378e5905b2395416b8e5703f632441ab826f1cb20b6472a8067074a049c727808d016e17cc366927123d6399406f802f098212922f9c1271c9e0d5c1378e5905b6397416b8e57072e0b6472a81fb074a037c05b810f005e48b4411828b03061bac37684938c06142c731426f84de39540938e4f06ae0b9472e82df1cae0e5c06582430926102420581e71ca1124eb7b884f2d8109beb7b83a506ae037c0938e4f011a00bc2f18e670a8a124c6cb85f31cc209bc35284c9094909beb7b826e8be75bdc356826fa34a09ba249c3a500ce049c727808d016e48a4913880923ca124c73086ad00c317cc0304493874a049c727808d016e0d5c06f812b025200bc24985f5894e4562249c801252a1a9401e9704874b049c1afce4f036213ca1abd6ef06ae39a4013802104860d7c07080e3074a39540938e4f011a02dc3568543092639440d293c90da117ce00984988927038c62b948f07c75aa45318d9686af090c1ab8e5d07c6059c99943e3804e0084121835f01c2038c1ab8e5d074a395403381271c9e02340958129016e00bc3d787bd0f821e0473381b107c6398c29e8607100e23bc31c43e38dee4d921afc3a51caa17cc1af8e5703f614c41ab8e5d00ce049c727808d0256055405b810f0486124c73085550a9e155c73386231cc639a40d886070dda20241f18827265247948ec83bf17664a8c69a44938bea39941d28e550be60d7c72b853100ce049c727808d016e124c73485590aa6399c73181b106fe4b0235cd2272b51124e0fd8531024e393c05b801b00c21ab44258f11115e06c42498e670866154473145f58be60d7c72b8531019a0d5c72e83a51caa049c72780b7004e152497a854b1cc239a473386ad03623c422f9cc571b2e03bcb6c435f86ae39741af8e5b06de39c21afc531074a395403381271c9e023405b801b100e2024914880b24064794913884906be39a42f9854f0a8e398473286ad2d36124e29880cd092624a425380891b2d17ce0938e4f011a02dc29883a51caa019c4039203101621241af810f005a398c1f1829b072a36ac279c5e31ccd0f8e7318e690a62023405b8067101621249149227101223c4375941907c6181c73385550a96398473286ad08661c6c249856709dd0f8e298802f003613cc2788433086214347308e5f0972120a1afc531021e00b42ab85590aa639847338e630c0e36ac21986b886af0e9472a8067024e393c04680b7021e00b40d7894f225a219490183570a62155c2ac8553101639847338e631092181c6d58433072e45bc279435790ca480c4a7912d024e393c1d28e55025604a401683570d4a4e4473083e306be395a1f1c1af016e043c01781fb072e3c4477a81830a76210c3018e63245a142c375828a86bf55dc37c8d2286af009c010824301c22194901894f225a049c72781af074a39540958129021e00bc01691dd0bea0d5c73192b32aee453472b86032da90d5e017894f0bea44b40938e4f035e0e9472a81290256009c010824301c2477443288892406043c0168d6b0be655dc3a38e570f5e1eec1cb83e30f02060c1af835729b917ce03386eb0be61e0437c8dc28beb253c89681271c9e023405b81af074a3954033802f025204ac0138021048603848ee880b10922194901810f005a399c9c98e630c0e36ac1cb8e572aee1be4375878109e610cc2fa8e60a727393c95993658c3a142a959c0670dd61bec6e1cdc31cad47768ee8e670a8214f47308e63110f221cb4551dd8be2398429a8e6523ba14ec73151dda6ca1644aa185f30f0121964a7912d024e393c0d783a51caa019c046812b025202dc01788072566399c43285350be23982432c02f025204ac4a781271c9e06bc04680b7074a3954033912d100e009c01082430a6203849598e6710ca211c0168e65291e4b347288e5908160bfc3a491dd1cc214ec73193650d4a3bd472b86fb2aed4d963a087450dee1eec3c052b38a6e150473091dda7225b0cab5512d8042009c12180e323d603842a68e64929f049c72783a51caa008401382431cd244b407191eb01c239942a4854b0a8e39847338e630c0e253a8b7c6eb2aee395a4a7d4cd2dd6253a896ce69024e393c0d783a51caa019c04680b70d9a48a491385e71cc21ab4368d1dd09311b3609481270a8a150c733916f1cc10e96b5283a48d930984a8646c78d921b443c046b989e60e54b5f43a5825604a401682570f3e1ae43c040b785820e94734802d016e1b1c35f82568d8f02dcb728e59058e5bd21d2c0b705925b6a1c8cdab1cc50dfe25696f286171b1c36642af877a0dfc1db40b79caa0b441658e5d1cae0e9472a82c51cb2090c01382c1016e0b4472e802101c20b2c72b82d31cd200b414d91770df20c2c96c83fc816f008472a83911cca0b2c72b82c51cb20b4472e82d31cd202c4160810f005a090c2ac8e67016e0abc20391f708060a6c1aa832f1ca2102420e86f90cb24d941be95e31c990abe1658e5705a20e9472e40b785a639a42a98e630aae398421985591cce0b2c72b82c51cb20b4472e80bb016e0b04087802d0e6e0a5414d82af072a0ecc7298e4f03ea36ac41287d30076) (ReplayFast.packedGroup 6 0x44b40958e4d036a02dc08791f102e25784400c2751b2d0e461c896f28da31becb0646cd8d5a0d5a1c8d6f7025639340da815b1cc2018472780b7005e00b41ab86ad1cd20e4404780911cae398c17185f58aa61bec14d81870a150e460958e4d016e06d472d810f048647c43ea817106aa0d747288e5d083e0e4c17483bb07f90d5e9e495df093101860ad8e610256393403280b7011a06b49d88e55100239641c896f70d4a01847338541101622bc36840618d9a397401388011cb20d5c01082432dee17d407080611cd24ec472a812b02b6398472687c1101214d4965948f1b2e39444988355266520260308e690d9a39743e08027100239641ab8021048604ac0bc802f003620241aa840706624e52404c08d276239540958e4d035a200472c96f707221a9405b85ae8d9b20043668e5890030184734812b1c9a02340ad8e61016e0084013824305ba44b42fa80e12d76041c0858d971ca239940b885351b5117d60308e69025639340d6808d02b6398403280b70a62154c2a6880b1cc6399445785f487230184734812b1c9a06b4046815b1cc2019405b8e592dee200440588af0722154c2a68e631cca17d6219837f09210e4672c96f7025639340d680b7011a0194400880b11e649c491693b11caa17d472d835d1cba0d541ab80611cd2090c9338e670722395c99993b11caa07ec0958e4d035a02dc01782430f5e18e430186071cc6142c375828b072a105c1fe43918256393412180611cd239641ab85f506aa4ec472a835d1cba499c733802700420384b7b81ad016e02340328801101623cc9388823021e00bc1c887af0c72180c3038e630df6142a1c8c24325fe101c37d8395072120060958e4d276239542fa835d1cba0d5472c835700c239a40ad8e61048615047cd8e668beb39641ab93b11caa056c730812b1c9a008401382430d9a39742fa85310a6a4b2c070948f1b2e24c472845f59cb25bdc2fa46cd86ae5bdc9d88e55025639344a4815b1cc204ac7268021004e090c298853501c23994082948f1b2e1f6c7284357adee018473493b11caa04ac72681ad02b6398405b810f005e090c06f82e905c6397472b835d072e0d5c2fa81830a8214ec29a86031cce398c732850b0e7219949254061a76239540958e4d035a056c73080b70d5a150c03086cd1cb25bdc400835d102a3972366c06102b639849d88e550d5a04ac72682d72da2395a030c15b1cc24ec472a86ad025639340878021004e090c366806101c647acb7b86cb01c2399472c835d0a96151c72e8e5b1cce398c20e9327128d01860ad8e610a864ec472a86ad025639340d6808d00ca02dc404880b23ca22bc030480182b639842a1812b1c9a06b405b808d2762395435685ae8d9b056c730854327623954356812b1c9a06b404680b706aa16bc365c15b1cc204ac726810f0042009c12180e323d60384732854b0a8e399c6db8e628beb04ac726808d035a043c05b87d482b71b344008c571b2e1b34352815b06aa04ac726802f06ba1b2c72e8e5b015e06d40d381ad02b2399c7288e4f0aaa107c096812f28c2395c77a91ff0fd617d404046cb805e009c010801b025639340ad835d1cba02dc36686a50d9620541aa82431cb6209c72c841d07fa0cc449f8e6523d63c4472b94612729209e05b96f70d961b343528f111cae04ac726815b06ba397440a86cd0d821adc0ad8355005e006c0108027005a090c2de8ecb07fa0f04afd481585b60b8472c8e572dee3c42365d6f30d9a056c1aa812b1c9a00bc00d8021004e00b4121881502e25b3472d8e511cd2365436586c51caa0d7472e82e9083e3b2c1fe4815816602fc36686a50256393405b810f102a0572412ce5d28fe395a367c12b1c9a008401382430d9d01fe8ae87f100fd1b3e9ab810b1cba4abc1ae8e548d9b00bc36684c509491b360ad83550256393405b810f003600b406f80cd0a6215542a7854904ae399c7318e651caa06d404891eb06ba397472d91f1098a022498f8d9702e239420adc12b1c9a02dc087815b0a6215542a785491cce398c73281b5012247ac3ea415bade6056c72c86cd1cca00bc26285bd094a04ac726810f0486177c73381b502c6457436781711cb6394421288128d9f5bdc352812b1c9a02dcaae8e550d8e1b3c0968e691c9e1514aad4815a2ba5574400c6c31ca9056e3668e650042009c121815b02163924b6746cdad9647ac01784c5094a1a942de812b1c9a02dc08781b50a6e1f5404692891c9e395409686c6800b001403e4623ab1e0016002824482b704ac7268065016e043c017815b05b20b6c16b8e551cba395c0d9808f251e48a48f58e6509821294352954f0be72054459415b8256393405b810f005e0084013824301c25aec07181071b2e39440b881a702b648348ae808d00021fc4727807b025a04bc2fa4493adca39521d2c5550a9e399c3038e6286af209442281fb04df0d74122412b816e043c0178127025204ac727808d06ae0e941378e6905ba0ba417182e71cb2397472b8e552dee0e5c03384931cc217c473388871cc636ac29e91fa89270d5c1378e6905ce395424982e31cae032c16e8e5905d239748ec8e5b06aa049c72783972dee04a41db824304e2394c15f829f109e2c34204840b26de07bc728449386ae09bc73482e71caa019c0938e4f05d239741718e57072e)))) (q (q (ReplayFast.packedGroup 6 0x1d2438485990a1a13ba25dc2c32d4d0f8e26683918a3e16721bfc4ad2d590ddeb628e5083fb14d42549316800b398472a80051ca60ddc73496992de50016162806923d614c4b4a8e690aa615647318e67012210cc1bf91fd00c2090c0da8e4d18ae365cad488ad115e47943fa81fd00090dde16282ed0aa6398c2ac8e6706fe02448f58531275a365c01d96b3252a0dc60d58e5086db05c41b8430b81c601f2104c20906ee095a0fec35502d502ce33f86a280cf5b5c72c8e5b00ce099472a8271020a365c72980cb04c639443aa854d09ae02cc18581fd1cc10da60488e6286171af49bb83d10dd20b7e22286a283fb0b14b7b8061048607f435287410dd219fc16c8e4d02e2481c941800925f50b660b585dd0bd24c1a0fec1f5058a5bdc0308243048e47fc3f5928302e25b14726836f1cba06a41ab40b38166399c040969c80cf396cb7896d71cb2396c13d82711b2e394c16282631ca25bdc3aa854d00c2135c2d086651cce02cc0338e4d0fb6481c72e808f011a395c0add4bb1c9d019e3aa854d09ae019c030824300da05ac0fe836b0bba395c5f482e302b5098e08487550a9a5bb20fec08f00c2090c2f1816b1cce0d5405981ab2485058e21c84ba82b71d0407096570dd104ae2008e4e818306aca6240b38a8239842608f26810339446cb8171016602fc060812b00de020472a8e591cb6056c72e96c706aa47b20adc0b3017e01bc7748e54825704ac121815b05ba4b32095c0610052006401580991cc614ec73086bd098255b2040c0b702e202cc05f8061048601bc0388e551cc224c43ed853b00460d5472e8e63010235e43e087f1081225c4203883928f6393c1ca96c90cae04aa0adce511b2e396405b8531048603840ad8e5502c63974131836d03fa4f4c16bc6bf0e8907f61aa8e510816365c05b80bf0a62090c32a81fd0f46180c2dc947b1c9e49ec8e08811102e208c445818325ee0e5472b829b0df2514c1b48e5a84c739742058d9702e202cc06096851ca61afc94390f72d61058e7288d9702b639543e0866502c607f61b08e630a7625920b1c2430f8202dca3d8e4f02560e54b50840682b702dc12189310fb60d547cd8e5c825702fc45a860303fa24da05bc2e705d239543ed8e5c80c3090c0138021005e04ac726815b1cc20184727812d025e02dc29885430a8214ec29a8e691cce398c73286170a16140c37b87810f7644941b08e5122160b9c16e82e91caa396472e8c570fb6365a05bc0611c9e04ac72680b7021e008401382430722399c0b182d71cd217d42ac80e104c63994a4792d7020a394472c8d9702e20aea131c1630722399c16b8e690bea17cc0ad8e610256393405b810f04c639440d38ea323e25a0c6cb426382c60b5c73485f50722399c2f982631caa056c730812b1c9a019405b8021004e315c1f896a91b2e396495582d9115a22bc8f287f50c46056404042d982b639841318e552d52009c01082d71cd20e4473383f11cb2315c6cb896f0d4a04ac72680b700ca058c2f985f5255615640308e4f005e56a42488e630026185c99b850285af058c1c88e670042018472782d71cb24b5c732815b1cc2098c72a86ad0be604ac72680b706ae069c7288c5707c50b5e0ad8e6104c6395435683911cce058c2f9812b1c9a02dc010802706ae069c7288c572772365cb4c8e6482c7098c72a815b1cc204ac72680b705b2058c16f8e690d5a093472e82db05c2396472b91671dea399442588af299a314c73191231cbd058e06f82631caa0e44733815b1cc204ac726810f015e47acb7b8e651cb21b3c16e82d702c639a472b88170d5a20d216fc2631caa04ac72680b7021e0ba41718e5d1cae06cc1ae92be85b3098c72a83911cce0184727812b1c9a02dc08786171cc6024416c82df1cd20ba472e81b325490b7e16c80611c9e0e4473386171cc6180c1318e5502b639840958e4d016e1ab412694d11cba1bb41708e5685b3037c1c88e670256393408780af23d65bdc7328e590d9e0b7416b81631cd2395c40888b90d95098e18582df1cae023c05b82d91cb25bdc0958e4d00ca0b9472e81b32452484c08786c91ca247c449b95e104c6365a365c0611c9e056c73086030c2e254c73146c98616032c1c892dd1ccd0c2e1c88e6700c2393c097812d0256393405b810f005a17cc3648e69061617d412b83550faa06cc9918e5c8d931b2c1338d9702b61b2473048018cae15d2365c3911cce17cc0958e4d0042009c1218e652772152c72880e1034e04146cb81710722399c0308e4f02b639840958e4d016e043c8f88805012212ac7318e5f0c2e448a2f9c021004e090c07191eb01c2152c7324391a84217cc72883911cb2056c73088091cd21ab40958e4d016e396c36580ed10011b2e0da83568be70e4472c815b1cc2202473486ad0be604ac7268243104e2054365835506ba4da472e45f38256393408782d705b6395c72e835d0be65662413c8091cd20e4472c812b1c9a043c1ca882705b639741ae929725b65662413c3911cb2041c0ad8e61101239a4356812b1c9a090c40a86cb06ba397472d841d03cd20560ad8e61101239a4356812b1c9a06d405b835690130e4472c812b1c9a06d405b810f04860b7489685f50faa20241ae8e511cba10849c545f580c2393c017802d011e024472b85f51cc520261c88e5905ba) (q (ReplayFast.packedGroup 6 0x4e0038e4d1cba06cc00280e318ae365c7748c571b2e00140038e4d02e2394411f8e5d0366038c06580c7018a018412187a3129209341c58e4f0d4a1dfc19584010026177c30d95310882129c25c92fd006a017c11892952bfe5b9a009cc571b2e0014a47800701c63984a1584ad0d92185c1b44007800a038c62b8d9700c6018412180070216041c7328e51002622940c180672d8a0db472d8e5506de179c72e8e6103520b44256898a830700149c18006816f196431b4067800e124cb778013114a001400381071ca2042c73280e318ae365c25685351b4256a424b8e691cc61a94b0a8e57059620140d584f28027001c24987eb000a001c0838e510216399462b8d970bce178c7308e670a6a06ac05b82d11cb6097c72e4007adde39640c18e55058a001c3f588a523fe019c0fd86cb048e004c24a41fb800e1fac45280671cb2060c72a82c518ae00148ff80611cca043429a8491002609141aa92e280cf001c3f58e59030639541628c571b2e12b473286cb0bc6019c733400780c2090c0b58e59030639541aa84f3058a315c6cb80050a8202dc0d58e51291e5aa41bf8623000e4e1442540b7800a038c62b8d9700c60d5c3658e65095a02da0c1c06104865a940b540b7a55600041bf40678a82229400280e318ae365c0318497093212b4006948f06e223f2002c067000a398412580052ddd019e0338e65016e001473080712db24ec472a82c518ae365cb7b8061048607ec72b81831cbe00f4257812b252a1fac048800b23fe398c122854f06aa51fc24e8e5c830707ec72b809700ce399405b80051cc201c4b6c93b11caa0b1462b8d972dee018c1218439030648a40488e630a9e51fc0708e5d05c61c7c0028e610122398c2a79376830707ec72b809700ce39940028e6100e25b64121836b03061294a3f80e11cba0b8c38f4183908a315c6cb80632db25bdc05b93b11caa0b140028e610a9e398c04892711046155473394c510be019c73285571cd21d2c17f840901be07ec72b8243051639741f187af080a50441aa839507660914727800f074a060a1f1d6d92762395416296f718ae365c03180b7000a39842a78e630122202c44680671cca155c734874b23aa0a7406f81fb1cae1c7437585db0bca50ca145d6d92762395416296f718ae365c03180b7000a39842a78e630122202c47985551cce531442f80671cca155c734874b05fe10243d889570c6e394432b929e83f7019c73280b7000a3984b6c93b11caa0b1462b8d972dee018c121808f03f63c44a6992290d4a215447887ef0256397c21c836b28a255ac2528e631cd2037c376874b01860a2c38e8409079e4ca472e436b98ae365c0338e650fde04ac72f800509723982095c03d095e5ab2033c067000a39842a4807118ae365cb6c93b11caa5bdc12184cd086e51fc72b812b0d4a449c72f803d06d622ec3f7884500f205648ec436b87c60014730854902561a94252842d06d6398c734824300e2133421b947f1cae1bb405b806112aa13bc301850d268213c473381b10316393a278c5f10cd23b8a095c36b1cc639a40028e610a92090c03883e3099a10dca3f8e570dda4ec472a81fb016e5b6416280611dea210c425922d11722234145871b072a1d242ce850d09e2180c0bf812a899b0dac7318091000a39842a480b700e25b649d88e55058a5bdc12184cd1e2214c441244cdadb24ec472a82c52dee0dac731809118ae365c03180b71016212473493c710be0014730854907c6090c3529127094a397c216803d0bce48147268171099a3942298c0b72db24ec472a82c52dee018412185af06aa12761ae9302886f39740d981b72d250f8e00284c11cc10dae0028e612df2001473086a5093a0f8c72e80051cc202dcb6c96f727623954162824d1c9a17bc220854922b20184121816b06d6396a1f1c0051cc2152405b80712db24ec472a96f7048651fc72b84c128a21a94b69835f8bce092e2ef8e4d036a399a05bc24b1c9a14c40028e6100e25b6462b8d9704865b34734835f1cce14dc29e8e651cc612fc90b9451016e1cac96f8e5086bf00144b2424b800a39842f88e670a6e151421b8e64800b17d4030824304960d54981835f049617cc72e8c571b2e5b649d88e55058a001473286cb2dee22f412181b5034e399c7288e5b2d72388a0acc35500c2090c0ac9302849700147328c571b2e5b64b7b93b11caa0b1436580671cd222f42558e5f0496212c44692251cc6151c5e483e30dd64d9a365c6ad086d17d629d85411cc6399c0028e650a96315c6cb85f5094e12acb5c96970b3517d60028e652db24ec472a82c518ae365cb7b8a63086f019c734435fadb24ec472a82c52dee0d7c73485430d990d7e00280671cc9001624596d9276239541628c571b2e5bdc1219699000a12b429a8e69117a1a941af8e57012e0b8c070806d1c9a10dc364809112d637ac7314437836610dc72e435fa762395462b8d972db25a64734848b000a17d472e82e90d9610dc7269371012a0d7a21bc2e9048606b47278095086e0382365d3b11caa023c29a8c571b2e12b4b6c82c52dee1b2603192aa8beb4ec472a81fb011e14d462b8d97095a5b6416296f700c64aac29a8c571b2e12b4b6c93b11caa0b142f98245109647fc3f5958f000e4e122f9c1b31c9a0d54b4844cd859219ac409840905fe) (ReplayFast.packedGroup 6 0x156c3364e55878e552a729c54d00cd39469b780672559393e2a992ac9c9b1e14aa24e498f0a19c48a9952c9c47015c4c74e0982f251f26f5c47f090a015c2954dc38436121a6dbc31b083936ae6d58d590e2a35726d5c70b0e1e35526d4cd5b1ac21c246af4da19c12389a0b8d0391f9605c47194d97865604b4adb4d95813e44341564d798f0a1e1c6534d6d857e0ef4b064d6b8e163b6ca9a4d238e061bf4171874491df17544774ce98cd64a62650c05b257522fe45f8e6f1ce53246913935285230a441084c6d86360cfa62bcfdd28ad314e80e8fa502e2384a5d9c27d05cb0b9412b48e782fa07541e491b727da57ba377c4e511ce1bba5d4c6711fc502063c380808f970f1c3e54ba587b22c825cfd3a50dfe12561e38494961b192c56dc5b9282d2ab63c49068954b086c481886b20a12a760b0877b2bad2a4e44c93a093171e2485d496b8b6642524b2d2ef0e05255e6508cad08aa33a24aad41b14b1254e26b8598929f14d4751494787c61a3c8bd801d029124fe18d8efc926316cc27e84b10bad24be1f796170e5924ae3cc864512531cec3e1492792ba21f447191bc880b154420248f58312063c0e2861a91df016c7a48484917f026c7378f99054a3eba45ec09b0542414a459c01d005a052a456c2e526b122360658fac9113016c9a74887854a0a8482a486590ca04ec0a08a9290cb2b6c09c8ba4909f03ec055484b80ae4d3a424cf53246654d2423c7231335210e080952a906b1e643e34827a6321f1a412d2752c2e05aa411c3c907b231b240ac5470a05202628791be900b14f4a4247e986fe14d4ad641ed818a033c0f647db850233c2395c1251e851c7e378950307351c76090818a8d9f412c2898ea48d9b412c80981951d9d1b2e09081b903151aa607d80a780a6029a31bd30b0f01188e39193a48c2b4b1461245f58cba23d430545f38ace24aa17ac03105260a6417182f48be31a340b045ef876618522aac5690e9914c639187c489e70f24278c1d5292513363939350898311e42eb449d8f064cea24ac27f0735124e3b49412886f1eac0ba881f1285107e15f83bd1e3214aa20ec1391cd5101621d850a88030bcc9fe8fd70e9d0f8e017801f02910e9609d813917510dde09d8139173d0dc65ae8b4f0ad22ce21b7c4c50d8651421b6c0990aa252aa1b5c13917a50da67e38f5502de38ba1afd4b728550d5e0dc961886731a1433f86e8851735b4770425f81160b0c15091d484b75064afe86fc849b0c6c10d962f050226e40cb833e849719242dc82dd22561d043259416848f0504ac385cc848b4bb419d42438e121d320fdc76f0cde11dca1183390bad07d6383959483070a0484b416189fa1c0a0adc52724fa14b20acc78729ed02d63be877507050206387892680fb14dc0db88fc80cf0ba4a584061829a51da009ca9d155a0f4c1ec8aa4801f01349bc400b81ea4dd2004c5dd0bd24702003c05727e500160ff87450aa61c0a001d4211cb6000c16282771cb1000e0028009002639840018061291d000e0048c5700ce0014086800f1cc639440098e61000e39346cb800b1caa000c3f5880f23fe1304a2886a52d7a24da007c0071c9a315c29f853d001d000e728800b1caa001c7268c571b2e05c40338005021a01f400480131cc2038c03c81830006397c89386a524025572005d6c1000e393462b8d9702e2019c72c807d000a038c065824325061fac3f9884d10ce020472b892f00163972040c07d0012004c73086c321ed019e00480050216019c732407d80120d5403e8e5500ce001c726800518ae365c732948f021639444988e5880fb0d5405f80071c9a00140718c571b2e5a147298067291e39440b881612505019e0098e6100c314dcb654013800e39340028c570a6a150c2a08e65291e003e73480811ccd00260049420801707dc93540098012001c726800501c6032c62b8d9700c2090c0338e5303ea01f43f5884d23fe09141aa8e5b0016003c72c926b1cae004c20f8e51240e02340ad401398ae365c12180671ca607d400280e30196002403e87eb23fe09141aa800b109a003c72c926b1cae091c0038e4d00265184ab381ad1c9d002e0038e4d00ce394c0fa807d0fd647fc1228e5b001200140718c571b2e018c0b881591ca223f420f800a80fb019c72981f518ae365c01d8009000e393400280e3019a01e403e8171094e396c728948f020e04ac1bf8e591cbe39841af843926ee176c35291592afa521c944406784e2396a005c08f011a002c72b8e4f117e0912009c0071c9a00140718c571b2e023c04680b51cae393c45f91ec801f00240038e4d000a038c62b8d97020e39440d391ed1cb60d5420e800f011e0234b4f400f800e393400281071ca2069c0718c571b2e018c3f44009800a038c62b8d9700c6001c7268e5d0366002491488452426004c72a835d04de003caa7401398ae365cb708013000e393472e81b318ae365c031800501c6002447e87eb0306397c0308243240a5b147288e5b04b6019c729418398ae365c01e81828013004c72e80071c9a00140638061011e0244000800b1cae398c0048e53040256fc72f81830fd647fc13796851ca9060e00280e318ae365c0308243025601e4a478376801300240038e4d1cba4ec472a835d0d52211c8ae954e8027004ca104067800a0334b5795b11cc1))) (q (q (ReplayFast.packedGroup 6 0x21a4438886b1a5e48f44188891268e0684206827f01360bb45274ab383aa050472290728f6f2c0c62e95391a71127624e83c726de1edc5718c491a0e496c0ea9180893b2a3456b8ae1155205f424e8a58951b075409c8893188e5464682489388222244449886b127a5012542ca85175a2eac546879b0c821f1c0ea8e54950b2acc5b98a8516de1e6c32087c703aa3a2c1e38e4495673b445db953915312ac60ea93fa950f561c83943678bf209d41e183bd07820a741b385f9150e2acc7cf8c73156231ec61481390f3619043e3831b02fa496c1e3923e950f17e45bc8b77150e2bc62d38e58956717e463e8c790b3a326489e90730f3619043e3817d11aa0f1c703436787820f0c1de836716f22ddc5bf8a870c2b04eca2a43679c320d9c63e8c790b3a539a1b3ce190f1a0d9c5598ab106df169c7214367827236b47ce8c2884eb0f0c1de83c1053a0d9c13a85f923da0dbc70c895122fe507c30a436f98f62aec4c58b8084eb0d9c1de85f928fa05e41e091ed078609d41b78af115365a346e6920695e304ec09c941f17590dbe13a836707860ef42fc8e19078247b41b74a9ba83e2a6a1b7c5f91aea507ca058bac84eb0ef41b385f9078617f47b3947d275218ec9ce83c123da16e41b78af10f4650aca988c1504ea456a2cecbbf027604e45d5427586ce0f0c2dc83bd28fa4ea431d85fd0f4654c474b939d285611042a785f9029a532cb3e812d25fa036c06491dd04621b74b21859d0722017ca1d827523fd30569d492052cfa070c12a838095e305341ff8393258a3d345788bbf95c2050454c4af19e9a4ea47df920102de56dc8b08e2686cf0d9c3d183c1077a0f0c3c5829d283a47b45788d4917aa326462e8c2503b61e24a764af195e22ef46418c1310da2bba578d2c523da0ffc5788bbf232a44f418d8e6b02722ae25dfd19516fd2bc61c98d8a8f6f04e4b4643678f6e16e41b3861d0c4a0f041de91ed078630543c195dd177e5774720966b15e1305631291ed18291ede2dc83670c3a0f041e1941f189e16e430e862507820ef41e1829d190a16e430e8625079e365c3af87890f6e3a8c5de4d97a46a1dac7408bbd083a2bba627c62519062dfc3c4918f11ee468c55c46158c2a44f2549c8f701390d9e76883bd06ce18941e091ed07862a4c60acd4917aa305464c4a93877a0d9c312817907820f0c14e8c8515262dfc18d8c4e9527365c5de809d03b62a4a6cbc3cf0f124cf2642cc4d227a2dc460ac1db2a391856b47925b16fd0dbe5ea8c5d1e4a349a1b3c5b9077a4ea42fb84c50c2a16e430d83bd275217dc220854f06de3b441e083bd0b7245648f683671b2e0c5c1e88179078630545de8b7f17aa2dc40ed83cf1afe464a60ac789182a313e3c4894b247a39ac09c8ab923aa2aaa60acd491932338c0ed88c312e60bb42ad856d0eba35821b5c36b16010dbe220854f27520dbc8ac91eb070118561de85b9275217dc26283c1077a47b49d48179078654c436c86151ed23b445b48bd516e22d0699d92508c2b0f041de829d0f1247b430a8b41283e313c6428c152afe460c8824b419906352462696510f5707545774615a3da252c3d68951247a226449e87ab16822f8430a8a5896832d04928957f19312d0662e8b412279480e1e495eea3db192c41f879b0f8e11249014ddb8f12376a7aec31b1eb92efea8d8bbea163431c858874b219135066a08d431f8a35226e6cdcd23a91b1e363838a88931e8c2dc864b2caa20fc3e391ed07f20fec30d85532752112437b8189285600b46e386c50d1e1b843a0522598923e7c62e5207828204e455452058d8e0e1a901c1c3104d48067a6902f02da3efa8ffc29b057d3206af285d695d75794af642cd85a20b348374ab7956e32040ea8aea9be337c46a351fda1ee095c173959486cf0d9c1ff51fbaa86186a8fbc193274147b62dc864b107e1e6c3e38f7f23d7070cb3e51e597ba54c28eed47d0c7656dc3364bdd8bc64ea4a004b2396462f728ecc7232ca947561e78a58a37b1de43bf96fca35b1944a48516f825a063a729c1091ca5459e0ee8ee2904b047c412426f85a209ba8a6c4f92cb144b60479608a25714e4ad94de58a7637927cdc4bf1f35449628796dc908701ac421510d8a6a5bea7f5c7c11fd542ee10295e6a12b0394afb5069806e584282ac2db23ed414626c967aa0731e6c9bd5013811657a20c8c1c103213f7607f963c9f9745c49634faf80d6554a3dcd08d0f711dce3c38772822f12a408b4fad80d24e1a74bc32d1d2d11ce05184729f37152467447e78fce16aa7ccc0fb27813d4e3c18789176d12de25b93409e9301648d64f4380ae10ec29184828723151c1c84f27838651fa78cc61722993c4617186fb27bd3bf625f912928fa4d024b6c77712d926560db87b113293bd6add90d4956f075c0ed8ab69de3116ca0748098f062022774c78312a2507448287672a5920262d389351f8623a4404860a9dc74e8492e92529db71dc41ce4bcf9da22f3a112c1db04493b3e4998b51120e1db43494a93952623fa751c961013939ce8c7856d11ee5424778865a9ce31c3ca8445558e0e155205ac0b50d4539be26283d09cd305e43104e678ec6463a732c1db1fd1398e0ee865c9cc31e1ca7342af87060e1478a82ae9cbf05f488c4e5d8cfa508a72dc2551ed939663c395509caf) (ReplayFast.packedGroup 6 0x5f4377448f8ce254b220ec79d0c7a1f1a18fc4fd27690c763468210861322c44a842758e461f0a10fc21313bd05ee7d5950880ef01dc7688275061218341de817b189a087c09c8aee843f34a492d887110621eac8db417b9da209d410f860d077a312c18d824102f5087e306878911b205ec470860c82f70c2476882750c1a0ef40bd8d05188e2a347688ae082f70c2476882750c1a05ec10f831d063604e454690370792303a18ec31d02fa2b9a18ec1db10f62a8210fc17b0b620c240ed80771da209d43068789043e0ef41e0829d0f4607ac2fd86c7063a2b9c4cf8af913462b2c0be8b73026604fc09a85d714fa59441e383cd07962c0c3e38b6d0c4a178c7f893e90cbe3dec247819d082a03a48f8431d83b604e4546925b1b4621ac44b8d3882f709d41de8ed118960c243068aab083a1dc418c831d063e2f843d18789232204e40ed8b77068227fc50191a7082a0f1c1638b7911ee23e4415881d033606840ba817b01d2010490787d50c6220442fa84e70fa12de60ed809d287a18943e38c5c96ef21c443588fb112e50f462e4a8d82722dca471c6c710510c2676880770782320c13a83c11da231f476883c1151a325c3718ed1078232241e08ed1151a325c471829d227a05f463c821f07823b4464786710b62183414e913d06361e2449a893312a24f9c4188907173209fc34982130896175c1848133057e2a4e04d819e951b0f0476888e318f218343c485fb18d615b47b98ab8937f15b412148e38c1a1e241b748e1828241ca416cff720e51d960eb918a8ddb05f443d462b8f0a115c76f460d84ea0f0c76883bd176e2dc40be862b0c1a3b441e183c100ee18ac5bf8a93177918364718e670c1918ae1e183c100ee18947688275176e2ef43148bd50f361f1c1e38b7f03b651d41e183bd16e205f443e839d0eca463a10fced100ee09d41e183bd07821e7c10f8bbd16fe2edc5b881db02fa1bb431286270c5618a45ea87c72a821f0c1e387070e622f3c4168e7708261d944df8890905b0f0c5e983bd16e205f41e08b7f03b627644ea829d05ee0bbc36c92711ed22f143fc89352cce478c41884e527b200fc05046ed87863b441de821f16e209d45db817d07822dfc03b8bbd03b61bb4470481f838a0632376cb71176e05f45bf8bbd03b60f1c1e78bd52c2e06340f58d7b2a35087e03b8ed104ea1e7c1e183c1053a1e2410f913d18fa0c6c0be86ed2d1e31e440f839d078e53dc31292b10f8e326240fc87f231241ca376c3c11da20a7410f913d04ea31f40be80771906207c64c83c1053a44f43c493e7126a252c13f88e9217e505438386ed2c56324a40fc3c11da20a7410f913d04ea31f40be831b00ee320c3c4879f129648f41ce83c722061f1464b87070bf6548c635421f9da20ef45468b77043e10367258be0843f09d41de8ed116ee01dc626881f151a1e241e1829d16f2454462581db18ba18a41eb817b13fe16c43c48341067a1dc418b901118a220b410f83d5126a2bfc8ce88e9034203ac206929096f33b441de8b77103e16c474b8077189a076c54687890f3e26cc1a0833d04260c5cb388685231e465457f8891078e068420a87c501360bb46b64b77951a3c8a5b9d4ff2ce5207e54680771da209d43cf83bd1e46313462581db29b2224447b8411078e2dcc3e3881f0c4a06bc1eb4b73989650f4912481f83b60ef44ff878907860a7420a8411058e0f1c88187c70f8a316c31287070e620bdc62c86d912662bfc40f919d18a2245c0d08043081a4912546c13904ea3b4457383bd155605f403b8aef0f122a3243dc3c910f6480a5b6c79b087246b42524b418ad21d4a571c2c71083116490d884095af4e0461f4ab389be2aa639893b48d8f063c097802f0f4645bc0c68f1501ba071495c81c30d8e129254dd2fd00661a34a9e4a8f8032580a44bc8f71122077444b91a6892b1cc4aaf84952c55225e6fc865c8cbf076c44888971056238c47d93d90c1e197c075840c94fb29f42084a8d9186277c3d693e705da084c419827f1f0a0afa2d1c56d0b452a1622580b2949f05f45a049f5837a209a4aac40305b63e1a472c3cf2325237e5c8968d02722eb246ac1331e4521b60138148905b2dc48458c5c90531df43bd882182ce04c240fce1912a2462462385a916e11ede39a93b48c2b0174350930e846351b498d4227844e08c4019449d81e60be4b0381e086ef0ddc56b8141151d1036288853324150f5e0cd882d105245fc8c28ba686cf05f409c94ff0335091e35b937680ef091c1b383c30bf217f413a83bd00ee0f5c54c87af15350f5e0ea83d7081a2dc430a8b6e881b07548c58ee3176d0f5e5d58ee316d901de20681d50272368c24e886d07aa0f5c03b8c4713ea310c3c687a5178639f449d893912861dc418f882b11c6442440f81a102ea03a431887d5211a14fc305407787ae0f54436813903aa368c7ce9507140630f4625907311aa237c884882110e605dc0ba965300ee18c43ea87b30a7e239224ec13903aa2a3444984111896224446b9072881b10342ce8141240e37340be8ad6881b10345709583155110367ce8ae7155641cc18d817d11aa48f4a32424786ce17e42fe827507860ef4542849d02823e743db879b0c821f1c1e3824715ce2aac839817d12a9091e0a08f9d04ea0ef40ea8ab31976312c123925b08ae)) (q (ReplayFast.packedGroup 6 0x1b629a849080d7180c281402392f2008c06b80d5018e01c40358021002e079c2fd85fd029628a40ed806d1342292409d8db31e1e1b9426b84d114ca3c4c786845108be1fa2036c9790bf61e34036846f057a265a036c9790bfa28a406b81db0042005c2fd814b01aa031c0f3802300e201bc036806b1da636cc7818f0f02ae503404e86630a8203c40f7896f0f9e4ef473e8791049107be0ed878f0f4a552c49d8949105637ea0abc0d5018e079c4bc85fd1452035c0ed8021002e17ec0a5806f1e0601b4769815703de261c1c6954706ba27920abc9790bfa28a406b81db0bf61e340f7806f00da294c1c98157058a291c4c389c90f1e3a1cad28892858b035406381e700e225e42fe8a2901ae076c01080170bf6052c5298f0f00de3c0c0358db300da3b4c3c680231f3e50344e98967013a198c3c781b50a8203c41628e7c92f307bc01180d7130625e41c689e3146e0754a4983c9077627ca4c0c77f0bad25e63c681ef004628bc1c989790f4617e40118a370f1e1e944a188fb00e201b4514958b0b6256142fb4979804628dc4e289831a22288a4b6c63b2a611e360118ed10f1924e63128f6e8f1b1b7c51b46c9879251ac87c41f19baa2702057c0af00f507be0f886c903de261a364c1f100e201bc03689a10d9250743c687910f1e269c4bc8997070255c4afc46c98f0e1b24a4b89788d9301c4037806d12da50aa162c2c50d9107c60f781f12b3e56820f7c5fb01ae01bc036806b00463d9c0f7898303aa314c7c6898113c60d74a4941ef9ece035c06a80c703de073c01189811272278a4c0c06f00da39541c049398046524c7b183c726de28f20f8c0d5018e079a06bca151412035c6da40d98d0a1cc479040d78f1e1e9449d88d701ae286c50495730bf628345058e8b1301035e50480d901ae01c40368021002e1ebc50987491bf228a40f885fb1302282c49c86250c5228342dc85f70f3e28443a2870f0296075c09d8f169273284c5048a150f1a1e9449c91091b9937e62fe8a089b9b3b5c6dac6df1421284e50986e7141136b63c28ede9b572404485923d10ba21cc1264da98b66441a6d2c781076a57fa6d1c6fd0e060b8caff4d9785c246f26c5d49917ad2f065e08eca9af70fecb0b492f925e0fbc9d24d6d87e614c2683c511124133d667a8197032a3c4a67ac00303263a92673c5270b8932160be93e698f7025470840c38a72030a639cc731d8a03dc75b4c7381d203ac85b4c4f853e3a9a54fc7c3080d25f654f800d12f9184e309855127a9291632c8a449893033c1dd840298871e143c38d16987f44042eb4c299f1652fa60acc151fb614f47ef4c158a8214ec7f04bc38f022efe2e085bf00652eb66118c970792316a5d3c5390e9615ea5ccc11924c91086083842106292e463db8d2282a30544a4486a2970303742814b798b2e1d725bbc24f04f92dce6d28e2696db35a48ed8382952f154caba49e9812e27a253ec08d256d291629980f501824c32500c1c3076259f24a2cc9f19ce115c67a480d80d60134b12422f8436277a111c3a502822a5a110c5391cfd050e78e8002825f3d541dd812f275240241e18143284a28040cb8ec482870f0c1dd812f1eaa050c094835314023b149d4822282870eec09793a920123d540c989fe825f050c85b812f04423f1c1dd83c3077e4b944c787df20ca0d4ca12801b1c5e0da43bc95b7201208bc95390c6845f587c3f5884d01de29148418d69213e07dc14f8286828704bc1108fc707763d549178353284a0f0c1df83270fbe511c1b4909f2902431c6da8261210504be11083bb1eaa3b140978353065256dc111412f845e3d541108fc7077604bc85b94a704b2427c8418143101a36d4863480d837a108416d905507fa0c8c3ce8386828709ac1b4412f9eaa3b140458fc7077603a409782011ad252948bb82e32106036c16090c721be06cc1ae81430447065c804414384423d547e38111077606341df8a7d241a14fc2a28b76825f3b147aa8221032e40240dc83bf14fa088c13987fb04423d5419b8197201206e41dd95b7077e29f40c680e9007e3f1c0888e2f025e129c03d87eb0fda203c40681430b862db430b894496db427c1508f55007e03a4050850d21b64ecc86782371fe904be84f82a11eaa00fc07487fb01421434110819720120eecadb812d03720634097802f00363f1c0328b6d21aa2de45b988e1036a437430b90db2766433c34f848296e70efc0178fc707761e0496c8b7296f3150429d8b77a1ba185c86d4b73a13e01945b990c703662c3cb5a85430a82437c3dd90dc96e70ffc1fe82e90f7e037c37f85050c352db6096812f005e2db4a6d939896db51447cb86851631088e3f78b6d044638ba5b6c1b9248d29f6923836884433d5481a822103323b12110c3bf078640d41dd83370fbe38bc500906506a650941938a7d0196032407e829307fa42dc84f90c70816088253ec3c314020d4c1948779284a40d41df8f551f8e05b41dd80ab0c1a064c804967d038625c486387c70025280602a80a501f640d47aa83bb14023f1c9d481932011280607d80f9206a3d545008e2e80f300e4076817300f127fe0b581bb2069238604782c3245122c608585a0912f36ac6d447ab9bca4ad4ad446ef88b624247f1465f9f22385a318c7850f591836295811b0a4d17d61f18a7889cf) (ReplayFast.packedGroup 6 0x5c0c0817f089e15cc1b78c31144e329c5969039125e1644189875d0e0e1c8cb318caa86df113c0bf8d7906de32ec4a8893d237232dc394899b220a2fca1b7cd79089e15cc1b783bf09d635e40bf844f06de0efc2d3861129320e6a3e6c7790efa0c9c29891772b250e6e848839b1cbe24ec39186252372265a275cccd166a2e3c3d4821b09d518465c487cd150d0dbe619836f077e2daa1cdc39b2cca397a1cdc9511cbe24f431291b92a822fe46688673073515ce1e0844f82fe35e42278ca5186232bc1cc894b247a05f4aa091030c4a0f1c76d9118889f05fc0c08573111235e42278cbb18c61844659444f9af2113a390c4df0e41265eaa087c30f3a2fe214dc29b2c1a0b843e2461183b62544a8d893d0c4a46e4aa08cb6889f169c4cb8c6b198a05f46e58fc312961eb42ad844b230a20cc308844f27b1265e4cb817d02b2269e4a88625127a55048dc8c68932f169c7e18951089624f48dc89970ab6397c6e586252a8233024cbc7ad1066252c8c2817d1cbe184431284df2a8214a47c28cc0911315cc0bf81811af22224305492d8d0a5392444c17d0b4e252c5a891850896184426f95c08eef18949fc4573987a447c61b424992a2546c49e862523720922275c82d18d913a60be8e8b283657ba20fc27f0dfd05fe20f817f194e32bc1df8b8507823ef4596417f883e35e40bf84950f9632ec2d383bf171e0c6c1e08b3504361ddc27484eb17fa086c1e385728eef1e2c3cc91e719a913a627487c48ae71ea40be8c6d233257ba275c31b133613a610d9079090e336c3988cd4892b447c61e417f883e35e465a8c37199a332c2d38a2d145624cc49a87e511ba1254664941d0ece1e445fb9533133619043128707197e056488d95090e9e53ec839857309d613a416182851f86011c0bf4495a9322fdc4cd8731283a1e3c663441f8302107c6528cad18c230c46538d7912661f9424a8cab1706112c03b8b2d050243ec7d58ddc892b329c657949917e21e746bc8935106224cc3f28495165a3dd487d87070ab61ddc109888904362e12444c323071a5094099888902fa2a4c297477790b6241c87a869504fe19bc37f4495995e52645f887ad110a463c49d83c3170a0c6c8dc84951951107e6bc841f135a32ea227c09b09be14a220fcd790302113c2b5870d0f96337c66d9007042631ac4968bfd083e1dda496c3210792535c480c077166920267bb924482f72e0c225817a8e1b3b44666456b9af215aa0bdc933122e05ec922444f889e182e7688cba889f35e40c0844f0ad6182c38687cb19aa1cc43bb47cb9af226b2386c56b0c1624cc48385a728ae084c7dd8cdf18d6107c3ce870c8eef1e742d3870d8f86189472f441f926a20c449987e50e0e3dd4a84874f166a156c176841f01360f0c0be93f5171d182e2d3860b231e1eb449d88850e1a1ddc8828c6a8eef43e413f94992c523352386cbf915521cc426f911b0c4a54fa305c5a70ce2182c19092f28c1711bc5fe456b935a30f2227ccb5089e331c55484df0b4e272488d444f88de3332162c2e12b461ddcafd4283a6c60b14ac9418183020a0c36e8ca308de327a1cdc3210f22246a1cccfbb19510a0e1418cb5194a32ec64d8dc485070a0c0c08d79089e0e6c1cc8cab195e139449a88e91f7632a4aa086250c161da4a0e43998732550431290ef2a82189466d8809243e330a1cccd790b4e116c2b584e50ce643bca9a845d0c4a240448387070f864614488878b1bb21bd41cc892c8ad73b7c668445d89ca4d521cdc283030235e422e8caf0f5a22147dd8ca92a821c848818e8d0c4a137c1e3827f22361dc41cd445d83021b742278d7908b625444828fe32b721d9c7788cd4889f0a0c0c08d79194e33342d3844f199213945e8911d0c4a5504663878f0cf24a2c4f3444f999a169c391846f198e550439091030c4a137c1e3860b1f6a4f5a141cc371866269c61841818302328c88f8c9c8303265c6bc89c5194a30c45128cab195a28846538caf09ca27346548799030231846ee828107822cb20c0c4e512962e0c6ee91e3230a48f4227845d050a0a0c383870d0ad605fc5e8860f0ee218943e5839c82ff05fc0c091f88ad715ac17b9444939b380c65649c59af2265c4e689d308b62e0c66d8933120e27124e9ccc9196a169c0be8bd0939b30ec61b8c330b4e2dea4e4c6250551271663b8fe28eef1ddc9ea861326d5265e4cb91290dd258a434287311e4201dc6b449a788b63f0a4d0c6850e621c124cbcaa90dd1261e22d8dac9307116c76f4979814614aa4bac47d2a9a175a4b7c0ad1dd6014c2eb4967815a3bac02a80b2929332bc8e48ccc912718f43bd87750c361bdc3c6482b86660c940a447cf802e4bba3d4c141195d1e3631e87c28c5b005c11491730d162f0a22fca31212224921aeca6b1fae28c2162c68b2b9907d613f81f4857b1e6ca008d772a610aa6398953e8493550461c40d58f36192cb2a8bdd0e6254c2063c27f0551008e3cc88350f860f1c383839b0ede1bc2010c3b30319005e01183bf002e00840a48023049226844eb8f670bf62924063838f201e27aa063c0d5018e56842fe81e884930af44c185fb057a09244ba42bd9ebe59ac3168a531392124ca0f87a913ba55cc4e6424994a635d20f7c42f08c1055e33581e881af588ca2b40718956411a037c1792405)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xefc0be894b1266397c8c2923d120e1db43b8860f074202440249505179e29bc66840498eda26bc5998b31050a4684adc85ad00921a52479c36f0ac61e0c1e5880b118605f4479894b247a57bc1e39103172e2e2c76a8b3091e72d841178b1091870f041cf42838e461e6c2d886230f8657ec141436f8ac60e7c1e58d8b108e30ec1df8b6b1fca0dba2b1c56310170efc1cf44f393be30f21cfc39f159624bc1e58783073e2abc561918f12761e0c8ca91b9078e440c563439f873e13cc6668c6b0f0a07541dd8b8f02720ef459a882f164d0e7e2798c3d073e36dc5c7439f925e13cc6628c6b03aa33343c281eb07960f0c59a9091112247b481c87ad1066252c91e8c3d147632ec0be966724064f640998bfd013635ec1c6818d14565a1c1cf44f38f0624bc1e584f318ca075c4d3951a89e70f2c3c1892f03aa1e6c49a918f232623ec49d83c72372440c3e384f319811f2e3cd93e28b5f0a0484742c5858a0a0a279c62523450f2e2d7878507961eb443984f3223e2b2c5c7813906820f040bf4639ac1e1f122d7cccd09e6158e5c4966b158913ce1df83ca879b16c451443cb97461c341e5892f079a12567688cde879b1e144d6918f125633121e5cba3125e18e45bd870d092a13cc1aa87851da228e466f8acb198a07548ca88c31b960f341e582f70ac61ba435282550b5e407231cc92f09e61c343c284950f961c343c287af1da228e451a8cdf159633140ea91952a36230c6e583cd07960bdc2b1880b071a23cc5c78a8d0c712e8e633911f18d513ce49784f30f0a2e8a5e0c131098200ca279cc37199a319c56284f317ed2e8e7688c6b198a2e8c8ca47678c961d9a5dfc66d2bea209a5d1cc3d18d60f245fe4b838f023bb42e7852696f724bc0f54b75819a03740f346518ca20382596c6070f552aa65548b1d963a14442878ebe963b433428a8ec295533b1486d8513219d2a6e1f6966107dd2a4e3a087c8950f191c3e349298f361944494493f843624fa536c4fd155128564f3838693931cc488a417f82fe2e3a497c5f9013905fe10d8b34813b05fc1dc809c8ae740e44974399861a285204ec09d0ae635e465786dd0731027604e8c6b13923e7c5ba4017802e30fa4f4c01713d1299600b8c7a94a7005c5df4a49802e30a2523c017178128f600b8a9a946f005c7a44227802e089a519c0171ca128be00b8e52945b005c7934a2b802e2f324b2c01712c90db600b836c8e57005c3954423802e108a514c017233518de00b8636899b005c266492f802e24ba513c017242d001e00b8006944b005ca384a23802e56fa033c01700cd288600b96889437005ca034a15802e4b22509c0172bd50fbe00b83ee9423005c90a4a0d802e45f2396c0170e590fc600b83f09417005c9f94a09802e518a4f9c017261527ae00b910a93cf005c97e457d802e15f24f2c01722e50cc600b833093c7005c53649dd802e52b24ebc0171b35273600b93c49317005c9dc493d802e451a070c01701c1160e00b85828067005c01947a9802e440204ec9c9131605fc6bc809d198a2e3c49e87a903b625446e58e0d22fe156c0bc89c1139924f64a487a9289102762b9898b02fe35e44a8918f127a23dc88291b913ae189404e8bf5246e33024ebd5411f462fe24c5c57302fe262c63389d7002e0eec2c6879b207219049b792ad238a40341fb8723278a009429549d7955e317c22d813b0b9a236c483921f2b7231a24e9c26d0eb9262e4e4898b15963e7c544498b82fe27244e9898b171d274e68881d50c824dbc7d183c729262d822b9c57318c205fc6bc8abf195a07548c7889114d60ef459649cd926a20c40d0809b11ba546ca24941320e6189422585a51f4614a45f984fd09ea13e49b249c9877605fa4e2c14102762a224cbc68b1fa5255e22d8abc8ae735e42b987cb935a31aa2b9c57302fe1f2c66f8cc5205624ae44881db14d61e2e1de8b348ae705fc3208fa30ae631aca4c8be28ae7005c2b9817f26de0fdc1fa83c70c824ab46bc878b1476442c64a866c8f17005c383817f1f4635e44958a330f162fea495cf7529320ef4588478ba2162e8c336457382fe19047d18d790f16319c2b98c6a8f174dbc1e38d790f965514565461f83b642f21cec63d2baa4a4c30f417f82fe1e2c1ce488985c214c23c5c64b2a821d9e3cd91e4873f30041cf472985e6230a308c3210ce615ae140871e889f4e6430f439d8ad605fc6bc870d089e1ca41ce864b07821e2a1ceccdf18d60e743258cc5129648f48c788910ece18445fe478b966a16e4586861b19b6137c1408ddc8c231e743e187c70e0e0f1c3088b8f07862cd40ed93fc8c234d1c52c827f02f22a7430f861119b51d9e4a5923d240605e441f439d98d632bc31e909112961d9c448923d0f161dac3e383c7073a124c0a08b8f0786064c9fe8b348ecf005c31e8c6b1476463c4a8894b112248f43b38bfd0f3a1e343e383c705d20fec8858f4529e91d9e190920321f205e413f95d5153a169466d867312351ca688f870c8c23137c8f1457392a2507448287670f223f8c5f7444f9af2113c4d68cae889f1c34227857319be255c6e2457382fe35e43e58ca31292331448e84eb89be56f2227c70d1af226b40bf863d1af225246d6895119aa2414154953519b50e6e00b8799125656321b7c3c116390606325953282ff) (q (ReplayFast.packedGroup 6 0x384a6e3caa919f937163c28a4e8fc3344421547d98fc21f62569c5650ada2b4a6dbd6e3252a03947624db5a0fe12b48414005800a1bfa6d9c2e3052536ae37f870101321f3a6cdc05b1711365e02d848485a7418c256906485a342d485984ab1c3d0b2e16582d305a242a26c5cd2108a633f26bac02f003e052a688c0cb01b607a266ecb4319ba2d4a672d1c31fd9333e01c803700051f863f08cce99c303b40f04cc19dea3304a168e2e988b11dc2cc4b3d988a0a0459e4cdd88ae2424a9b4cd3960633460eb8d48999f334c6704a93906a2a4a664c2811685330e2b28d00998356bc2548e28997f024c04c8528997317443c04cb58ada3dca659c45719571e1c76747d98fb23372653c13b0ddf19c43774ca59436327e4f3953c845b02a4b34847728ce305c02a8017045a029406680ff0a16227264ec02f0311326e3ce878c9013240c48988092a6931262d98c490876188264ad1d523ee496a63fc66f1e0d31ee36c87a698ef084c1554c6985ce1f1211dc0a908ee08b411d801698cb0ca419386a308d611ec0194c6394561d7262fc477286131262d992eb0969310e2258218987f09fc84b4c3b99ca15a46844c3788da27ca56fc02f0b592a3616391d68ca745ec7bf43a5951a052a111c223074a2b7a328c6530ca12c460248cb0876f55dc1db4ae9a84659a458880a8956b2ba455a8c7e974f30dc6e34a9b87ce2a6a07bc0f7174d02de29b80b6929f03b44a74bcd8ef22f32010c1c3004130e62c6852e88430b6c2104c378f3646b261ac049199d30ce3c18c42905f0ebc6cb45b58b6a465a3afc789105d097e074825e89271d7c2494221859208823f4c4ad0fd122f617688bc986316e42584a6381e65ada005c1ab001502de0d580b68fbb0b4c53146758f121f72226c44d0cea1a4a614c56721f5309e0298c16879b051c1e644a18f3e1df425089f2979b1dfc5e695d4981b115c22a8ace946b037451a4c018f0210f42e995248b6f1dfc2db85b513ca0d4a5edd67917ca0f4c5ed916717b12fee0688c48894312843694a29a9de16e451447a186461e841c68255070e059c89f89e497f345ac20285f697eb1dfc8cb832711d213044f947918f06463c49d9253283a1da43c88aa31cb230324fac9f50f8d24ae3c1892a8cc7075c3314bf3a6de4fdc9564befa18e430c86081171d7907263bd877d0eea04c40e481c70f8d2f7e800902f03263d3258dcb1b17bd2f8e190950497af18949d549958a8a26525e8c059006515ae190856a97171dd45c54bcd8c7a28043e34bc3829a000a5d1d36f0c8255241f74b8b8ef618f48fd878c97134aa40a54b7b8066286c7c54b6b87f21cbcaaf4b6185c65292599ca530c352cc611c822b00652cbe2bf866c96231a0434188e8960b2dd43364ad7884e19b2563c67f25b12abe0ed92e8954f154430645918b2216040704a8da2f64aa2543c79d07f62a1a537d17b25b1126e24d92b894bf16c42fb4a39ab461c0251ad4312be212d24d8c5b3096126be0b481cc935b03240668654935716cc3c049a7809a175a497c3f901c123a60a388e89097149c425852a9257507409d8492924f04840c7491b89ca374a479c9e729860522474c1450065230e0f28857871e0c342154823a4ae516c93443e587ca0e3c4d8480b878e1c7a3b8c3eb01c11cce4f38a488e430bcca4645f593ce1e022d6c5bb1451158e2b4944a88871a14b3843a78092110c2b18ce3199a2ff461e878500de0e9c66285ad0bea1a561ec94f30c5205f449345ad8ac62ff461e806f077e2e3c2d68cae874f30f40248ce3199a17e465783a719760efc5c78a5f10d248f47049250874f0c843c2879502fa169c928887f1106246c47486710ce64f3466a872119b507662d390f124b501be2b181d9198a0124666878519c631ac61e8bfd07b21e541d3894b246a32ec91e862500de50020ecc563199a01246718c6b187a2ff451a8a390cae1e141ec8795149e3f34890962d246a07440ec82c90a8a3ce2307c1bd239607a2221c4430ac633345fe804919c61e1461e860f0beb32ec4a583d9221248f48d486250bea57ba307cc3d0f0a0f643ca85f9074e33122fac1790969110e0248d790ac6110a2d6c3210481158ea0f804929322ffa221cce319be2ff461e87ad110a425c13f962d0e0e1c3c3858cd52c56336a1e5c2f32cdd0e86399873501c10e7e1cf8be3073e208c613439f95ae0f249c08bfe86df17d479942c5a9aa0a62145c1db050b027c145417f8f0a540206ac44322b1027639182c50a6101261cf83b9009233341cf83cb013a30f44618b35077e2e3c0bf80d5050a336c3398dab0d290a1651d82838e4615cc124c3132319035661e8b351946092466d828301aa32ea141c6030505092618d809f0ce60a04155824910ae0e84488817902fa1bd465d84df1ddd0926339887f1102241442d89170d2e26e428986f480930e7c1dc85630f060e7c1e5892f00920a14423953307820efc4a5893312a248f442d917f04920dbc3258b87049a32e21b7d5330c962cba142c0490ac61e0c1cf809d0782202c1b7894b247a16b419082851daa2e1c2d980d5179e19cc14094270742137c73445ad97e62d8458885b322f10dbe5eb89ab16d509263c18c35154e075c124428593562c12024c5630f060e7c1e5836f11e6211c1f695331336440c31287070782) (ReplayFast.packedGroup 6 0x3b441e186d900de30cc68acc611cea32cc4c64a358df20d4c193877d025e34fc1e183bb077e0c9451a8d151b17390473386ff289e39fa68ac3c3025e34fc37c8353064a28d45fa83bb0ef21dfc3be8da309fa45bc19383291dda0efc68a4a358fbe01440418a349a2b01bc53c8d3f07fe0b5c02b8e8f226e0a4c89a8ad395a61bfa16bc4fd09ee017c051959705ae2bb4070944f0d8530ee7bc852c95931f7cb3d852e94f32c8c6598bd88df3180437c8e09025d28d6ae5852e8df30efc2118600862b4dcc18a810b0a5d108e1a4844308451a263c28c3b1a29127e3e786f9012e36aa097c599077e0eec1ff83c3093e0d4c3bf8779064e0ca45648ed1058a39d434486d900de04bc47a451b8a36576c51a8a7891eb362c714412f9da239d41ff85d7025e3bac0f588f51d1d3bb636c80b323fa33b473380511d97513c13e4ac987760f0c24f83530efa1de43bf8da306520c9c1df86010b32175c5648a0b08fa0e9c097c3ff0bae282c0f580510d0e3684568812e9593175c50581eb00260144a3b86879aee4db40b580dd295d127e1df83bb07fe127c7688e750d0e1a26768859903fe225c6c990ed12962b248799109192e358479a8c228d0f0efc1dd8ed11cea16641ff83c30db201bc211847f1c5238c487990e488473b441a483c3077659c40a381450d12108c343915701a21d0a24fc3bb07863b2c77686e90cfe02cc02d84811ba210ec61a4445a8a23a9c222849f1a453bb676586e90baa02ca103c0df019a001418a820704f93b2e1a484430c0135e66bc8c4092f737d44bd90309d0f428c83382a31d9139065fb8e409ccb2be43878b029c830b7474382e704f91d0e3a1809707fe29dc4de8a0514fe29ec73a94589af331c46018b391e6e33f2665d0e72152115c6564cc9a1d643b42568e3a998f2e546aa4cad9a4233246234ca988ae3482633c237016531866288d5318322d4c7328d1689f71a2c17ac2f509f530d669180df1ccd2fde06580cd0e891be60ff87cf0df203447204bf18d163a9216ec2dd06292cf63c28b3c928b331c6658c3517ee477c63346998d32515c22d8944962335e46548cad162231848ef8bf09d3b3434692856919d518ae5918bd9073e18ac58d49439a4a1c2c69348db964639d45ec84570b9a236c46e8907128650243d24e319d3a3b2c68b4d919da239d47184be598a235446448d53253a352a5ecd67917ca0f3c1e98bd89a2705f46824b3d8f0e361459e8d1298771e1c61d8d909dd31dd47524ee39da2225c6ad8c8f1e6a3072718cc51183235341908e309db7515ca4d8d549da709cc5764d8b88fe166487990e5214e362c74e8ecb16793b3e3818db30df93b2e229845719f13a7622a845719d539a64de8281140939968388d4c9c633144a6b8b52931b26345a14d19a1e62b22676c0b31416368a3c1c783231e24ec67687a5283e124c68c4ced9dd232cca0f8cec83db07b474e4c2d8f4e2c0457c8c2d15e935fe57e8aab16022a0ca2c8b02972f07ac5cb49f793ee2a8455c8b031cca2bba5edc1d703aa320a495ce7512562f6a5f7c013140d2e5e3c28ab51afd281e1ff81eb140d2bee1ff8da11cea54445ed4abb81b6032474347a98ef6597c3d44a07956a40ba4fccb9715f527de8dd8abb2bba524c55149e187fe07ac7688cd31cea36824d4caef03b62ae234ac3ff13961a524c8d05f17dd263669094d7188d03562ed85e501a925fe0ff8ed11cea225c86448e79552239a4bdc4ab20651a56a7580d3019e07ac32a86951b4238c44f089f913ee281a34ac97b132226a44bf86951319334e7688aab15420c84768801315062aac57a8afd0f0a535a587c5d50a5e04cc1ff85e700de2c3c57648e79882300c67788e718e110060098ed115fa2a0c5808b0315de2ae438581db08012c3e0f58b0f258a334a192c32513e60bd47344ebd8f0a48c2753c4a52ad6514406f8a389d4b4c7437e425b94164c7412d4e55805e3952751c0db01920a4c74686ff04ae3a5e9d1827c9d0f0c54b1d464d81b6037432683151d0e17da35fc6bf0dfd3a1e36184a485af036c06e8293062a1bfc16b827c9cff35a413e4be382fa2f8a73ecfed28ae355273bc79b0e6e443a734c77d09f627ca733c2930009391669c8c251c8a349a72ac5012bd9394e5548c4119d6462c6774e51836a402a722c4e918b9390eb2f8a489c831a2c6d591570e8913ee27d87029a2b1e143c38d149c73334c5af4e37986646cc578caf91a3a2bc46994e359a0235446ac86ef1a49334e66982851a0537166e28d528ecb349469b8c5b16021d946a34e2996ba357462d8c231a4a41c46b04d3d898a17da424cc131a8e350c6a488491a792dce5b98fbe9c233a246e64dc59a5e31445278c188d871b0c13e4c219b8a3082706cc871c132ba43744e07818a033c0f44e03a3de17da643c2370dd11fa601e87e895832b04566862915851426643802f0a1137ee2ea953a9bf31adc58c4aed9bf22bb425584af21d137e68728e35095a43826ecd2ad0a9a2fca6e6c6851bb11abe35795c909563a440018dcd032a3bda6ecceb90b5a00ca6ead4512ad650626e9d5631a45373678684ab1e1d337666e8b589593337c651856919892af65648abd0ad22b0a576ce37095238e2569c6bf04f92b465698aed0ace2b426e5d5c70a0537166af8d4d18b2371469a4db59b6a))) (q (ReplayFast.packedGroup 6 0x82e2fc8147010a004c3738329041659ec13c94830111082e1df83bb00260ca476883510dc60f0c1ff8e750dce01bc0f581470692021410582530eba49f41a3852d0b02137c200839f1b41100657e8af90fc62c0a1cfcbdd0bd23b921a3cfd523de2782129ced10eb64dcc58789e084171d5c129827d05ce082c12b432980261b9c1df83bb06a2051c0a2834907fe0f0c1a38e7506521f7cb3d8279011203143e78b1913210ca61df801307760d1c73a86e706a21b8c0378147028a0d2404283ff07861a543e78328868f02143d3432984a636ac37e8d6928a209f43ad8aec84a71d54068cb1915d9021636e801280bf2a0c57a8ad508aa3a1a009c05f09a2004c2fe805e80270efc1dd83ff01a225fc02f86e501a2021409284dd077e0eec00983ff04a6084c6168b7317ba0ca43b28e371c890ca68898a0684a70f0c1dd83bf0651049620085d7045208d43d4408586a203441df805f07760f0c2fd8133116604940a580851b162aec3bd91ef04a504964598133023e049426e8252802724ac009425383d6362c262877515f617dc009862513ed04be346849e81a31b7c02fc253077e0eec068839f00be0f0c0378237025e3b4466d87d919aa2cd45fe8c3d0cf215aa194c3530efa0c9c6c54253877e0eec068839f00be0ffc1e1806f046e02cc76881ff0fb231ac59a8cdf1b263dd2068c0d1046e094a068c05f077e0eec1ff80d1025e25fa16ec47d186d04be1e183bb04a619fc09783530efe1de419383291dd904be129867f00be04bc1e183bb077e0d1ca0c934b1a462fdc16e8d690a9a156413e92390cd90d1e02d82530cfe18ac02f812f07860eec21d84810a3e0d1c91c866d0bc2366a1a3c8b30cfe47f47658e6684a7017c37440d180be0efc1dd83ff078603441298ed103fe225c73a8d9321ce1ba43518cff0efa1a0414c8353215232b49988453068e43aca648cfb18e234048ef8c02868f12ac2548e3b20a243b2068c05f077e0eec1e18401028e051412980d10dd2286c351425380be319c374405f87760efc02f86d900dd017e1df82531da20f0c1dd805f042608dc11a862b186610141a3844b090a45343448c20868f0efc1dd83c304a6017c10982370c56101411a834702b510166198ed11c6245546c8434780be04bc1dd8253077e3b4473a83ff080a0d1c082949e868f0efc1dd83ff025e094c7688e7500be10141e19437068e08d4114835101a2122c529879f0c7651f49d48b730bee4e446bf448b8a8e2b7c28544059da63e5c8b5852f0c764b9433640d388762f242028b050a15034676880d101a61d0a02fc12f0776094c76886d90c5630cc02f844b091612cc1a9877f065257b4326cc21172a3712259c34900b6365c0158ade891710ec6cb848506a6006c3bf877905af10ec5e491dd1eb62fe202fc6d90c5630cc1df83bb04a63b4473a83c300be0b5c1a9877f062e0ca4af6864c85af017c36c812f0c5630cc1df83bb04a63b4473a83c307fe0b5c3ef852d1c62438c76487ad110a35e4288905121c90b5e1a483c30776122c09986d911660a6425980530a5a38c416b44b391660a640a5811f024a0c245f48d7e891704cc36c852715da38c4361937328be0b5e7438cdc80bf0efc1dd83c304a61b64315805f06a60c5c6198ed11a29017e1e1805f0fbe18ac0978253247259ec297866d1aea3cca02fc099025e0efc1dd82531da239d41ff848b06a60ca4259964300be27cc22082d68c9b30846e28bc713190b5e3bc877f0cca17dc6bb82d689672bb48ee916a891718ac1df812f0776094c7688e7507fe0f0c24585471aea3e9c285858f0f3e51f42dc8bdd0c9a054a245caed1f2e1b0c9b9852e880326041a943258b6e175a184c66b1b41094e7448253045208d41a38dcc85af19ac35742538db218ac1df83bb025e1a1474483c304a60d4c3bf8779064e368c200832509fa45bc342848b0d7e01bc53c868507fe0b5c7a1805104fa513c8998e8e85af01bc53c8c330d0a3a2437586a507fe0b5c84480730fbe1e44297829305c6156c184448b80de29e43428e8907fe112c16b87df0a5e19ac74743098d0a1b4c2458309096510061dd86d90c560efc20046bf9ad21afa200c47f00de0ffc37c8a792181094e36c862b077e0eec34283c30f060bd46cb8685159210041298d69062a2b4a200cac91d9610023c1c3bf07761b64037862b0266236c1ff847f0f0643023c8ce87123e428a3c1c3bb077e1b6403781330f0638c237cc7911c6118ae2fc812e8be71a143db94a50e0516b667c8d5116a6322457a81d505e617ca200c315159209f2097c3c3025e08dc31583bb04520a641df8ed104260ffc0378e7508022cf4630893322aa241c7f68ca888030f0c09782370c560eec11483bf0b5a34fc11a83510426005c22582990df23b4473a83ff17ba07ac90084008df33b4473a83ff18421a243c28d850d3331441408b528d133d1c6c8462b825e1be464345ad825e08dc3158351045208d41a386e907860eec14c83bf1da20ffc0378e7511ea07b400b84832bca16b2315c3c3025e08dc2cc823504520d4410983bf07760ffc37c8a35186a18ac3448951120a111476989450d322c4261ac7a90bad28d624195e514161a2c61a46f9868e08d41148e10825f04bc69f86f906a61df463286f906a60c5c0978d3f17ea28d437483bb077e) (q (ReplayFast.packedGroup 6 0x16062fd8766813b1c8c3cd91d9013915ae391809d813a1f0a278c7232559101639892ac857b17f415e406f80de1b8c1df83bb09e239d4591806f0dba1012278c3c309e216042b58d531c9a2c0a2b5c56b0b0213c42d68e4d183116b62b58581077613c42d681d5082221ec7f4889102f205f43129091280234ba2d6ce4d18a115ae27883bb0b0201bc5558aa115ea2a0c36e856b15f113c603785810dba507c2788aa3183e2ac48dc44f189e227e457b45818b020efc64483bb185e32645f5806f0dba323c3c28a4f18fa0c843ca87850f5a48d4a9388850c4a16945484581877e507c64590ff17d915ae3388785231e1eb444888850d923af228dd33b21f1108e5f58aa121fa304a207c5b92c99101669d8b0887ff353467c8d4b1aa651cc69743cba5fe2de21add0730b9a116c677432597b62ae2038c1eb156a33341ad8a5d095e01c2037c3bf00de0f2c76883251602325c6118d610f2a0eec62d86d9112e07548f04325877e0f2c1dd83ff07863b4473a84050846146c70b89631132103c179832488473b446498beb08461c2c3ca8de08a373b4460e8ee316ae0f4c86b43ff8db201ba1e5c06f077e1b641dd83ff079635645808c971846358462d879303aa4e848f088910e0e21f4773959487ff0efc1dd83ff00de1b9436c8c670cfe0b5c009827b04ca09dc1e58e750a3632642b583c316bd146e1df801307760f2c03786e50db2319c11b82770a3515ae1799043081e41dc71090b9112a03c425687e50fba28c228dc44b0a3639d41ff83c3064a0bcc6c49494864b2d5c38783248a3739d433f8c6b191e1c3c70b895d12be235c3f2952918e22ba463c883b18fa12ce32484fd1a450f2e63d806e86bb538c7b0432586ba2a841928b1686bb0f4c4ce865f12be07543f28a3115050c960ea835c810b324c8da8b2880df01bc1df83bb09660f0c1928d511ac21e1404243259cea0f2c6a9832516bd0f2e042878517ca31445a98c890796258a245cb5314623222042ce75010a122c8c789510f5a22444ae8905110a385c5ae8c971846316c3649456896701bc3d3448b991e356460e91d116ad11e6647898318e1108e7688c9317d62ca40c18c2e880b3b445af8c5d1ac2326461293311d69100604f89b6873f2aacaa28c2e864b434c64c406f8dbe01bc37442d7a8a24c8437e42c58bf211fa037c01304f601ba042cb53010a322460c83d31aa5073645f816f1b3d02166a89495191101be03785f9010901be1df801304ca0214768834300dd063e62d8c23160234942748d3681a72bd468b8d2f18a254e4644406f87760ffc0378a791bf20f0c069855b0cca063c16b82c5039a112c5e4939d073d0b16619870717d216e46e284011c8907363cf8c331e5e1dec2fb82c517ba0c920c7c6650f3e29e41ff8685125a3a243c093051d721c1c39a85b9080a063c0e640d387fe01bc53c879f18662bb49a7843d003637ac8ee80d31b8a24b465987071a4a31e47ba8b42839b19ac0e689ea880b38c461985ad287210068e38cb30f2a302a1cfcc330c990c961928dc486532bf4580870b16050c966108bc71286332a16bcafd16022bd45818d6b15ea115c5704085810a1ba2105c1db15dd0216009827b0109034655a91931911021600983bf04e2021430083bb00de0ffc35285b10846175c22583431bf22fa42218ed11cea2e5c068855b0a3e193430d8625237e2122068c1eb19920344aee8ab70e1637c2042c60100260efc1a183bb07860d3c2d884430bae021428d8aea81a337dc81e90171b7240ea042ced107fe01bc73a8c210b5a2e5c5ca894b08aa48f46bc40758e8e1d7202fd4511d4e00c45f8401380261b9c03a80130dc60ca406883c3064a163402f87df00a259fc295405f8026017c3718329064a1634a8a83bf07760f0c042807501a2082c4468b751c4614ac21d8485003a006c11a825706a609f43bf87790efa28ac75182d684171634a8a806f04160ffc806863f0c8618ec515818d0eba3a3c02b80a5090a4bfc21f82f4864b180403ac5f901a2017c19484790b6a01d405c8273018a27cc1a94075877e0eec042801300be1b8c068844b00ea07ac19484790b6a0ffc34a89f306a6084c192915517dd0ca600986e701a2004c371847f0bf20ca21a3ca2506a50ca602f80d100261b8c1df83bb010a112c03a83ff03d60c94009805f01a21b8c23f8a8f0b6e0efc1dd83c3010a112c03a95e52672334c4fb862506520d4c11a87cf04b50ca63bc877d1b46096ca28868714bd0c969008d7717bd034600986e700261b8c0684309957e255c56240d1877e0eec1e1808501a201bc10580130c020ffc19287df18720c22192c06f04160ffc192858d2b825144576432580de082c1ff8309a1821be4037420b97b22c8c22b807481a3017c1df83bb07fe0c947688095012603140678e7503ce3a3a02fc0130dce004c371805f01a235d46cb40d18baa017e00986e70652082c6ba80130dc604cc04283bf07760ffc037805f247259ec33693b7068e431c86084a92185017e1df83bb00261b8c0378329041622cc6ba8133010a0ffc1a383bf07760d44371806f06920f0c1cf8ed10d1e0a6498280d10b1a165c18480ab00bd0e7e7538aed0eaa1d6c332827d21ee095c37f80db0ef61dd4701434796362f64591867108ae242434943298416004c129c6e70c01) (ReplayFast.packedGroup 6 0x3b441df9425045208d415991ed1cee070c28189fd0e0620a401948e38bf6238a377c35b0dde3a7487d47bb81a225143dd8423077e3b444fbd1ed1866122c4fb48e381a2251437487bb8f360efc11b86e50cfe319c47187ba928b1a5433f8c672cae2422211c3bf0c82108c5f98dd91609108e2fe8ed101a2251410385f918660c8c4cb8e77255a1c1c32083bf094a3ab44fe89e523da0d4c0998e3501a6108c37749458bfa0efc320879b13ea2efa3b6c723128a14c234bc9351266237448386970eda19c42e58d1c8d3330cc4a589331222241c34c8edb0e7f515c39f46999a9a35446a5869919e1294e67c8d4d18a234bc34c817d14ad290e6448d4d18a23064b368b528d331a646a649fd949a29c4521898714d10a2e0f5828a932329dc50289bd148627f452a45b78f0a2642098c353046a08a41e185b702621b22503cd2f1cc2345a4fcc5b10bf632024fbcc8917d6323c6388c79185e31f422d86710f2e0c842d387728ca716f432942e1a3260b845d6448b89161d924f6c9570091209ea75882693c32d0c04f8cea904f59845028e8513d907260e481310bc6209a4cece911d36000a4c8d1531db52636539959a9307095c1728c6885170a2c55c49818cce27d24bfc3c916410a2e5418ad505162bba142c1eb05091bb66448ab50dd903461a780d092c736b466349578f0a1eb44998885120e35e4a96848f0ce63552042cc9719120214647495596b22e545a9447996022a0c55c8ad515960bcc2b3809f1ade5112068c47901a21b9c300838d00de0eec3cd83bf0c8227d44aa40d1871a01bc23c80d10dc61b9c1a185b10f363dfc2eb9339087a1a3a4aacf830cd91e4688a91db0f891bb66978c510dda306223cc3c308f11bf65778957232917b6a8d8cf28b5b06f43e34479877603441c6806f1da20efc1a185ad23da1bf43b28af10f2211e42f647918dca180237ec79b0bf616c437487810d36175a2d6cbf326de190406e931a81a30f0c068420b834207541054285850a2ca2245c48b0b591bbe59c8b5716861bbc5a945ed95062ce45a18ca716a516b6a4a895523250dc6a848f7506e111e661985ad191211e463c45ada92a122e17081d512ad0b863d69193113229ac59083c9162d0a16638832505090346132838d1da20efc1dd834f01a2031406794eb2cc228144f681e71d0903461dd838d00de3b441df80d123da0b821a6c0c903110b8600f801d0f220d3417087c30f8a57348bb870085c31c1c170867f067217ec2fe8c330eca463ca84892506e23a742458f7508f1108e7ba8ab9191e31c46538c78869b007c3ba86fd05c20d3437f89630f910b8600f801d0e721cdc14985030e0503461dd838d00de0274068838d0b5903464bf83bb071a01bc1df80d10f861f140e583fd01be0b841cfc6ff0e021a2c28140d1871a01bc1dd897f03863b44056834f068609ec13b83bf0e0e1ce439b80d1132e140c1cf8da30cfe0ce44c085fb0bfa038461981eb0eca542c086439f8b7a17b492487c681a30e340378737077625fc0e1834f0686265c28180d10e061dec09887ce81a30e34037873907763b444bf8343077e57fc2d285b113060f1c4c686e9186617f40688af1073e108c3cb83212a4d263663386e526fd260e2ec87c6930307243e741c3831a070c0e287c692ff0e343cd806e92c745dc17083fd00622e024abcaab07922a824aac1d5150525169ac87c292572b4455e491f982e014c93e80a50a4e0334798437f8ef61e7408f8601174e376460d93fe840f0c8c11b838d284a319c372867f18021e7402d86e32cae0efca9d828f08da23a46e980cd0112081a01dc03b06fd242616e8cd891eb050c78d48e380b619fcb2b8dd122e21cac67647bb8f360d4c3bf91ed1b4639dcab146fd8f76573437e48d78066279412788d6917f1e8c19183bf0066093c1c188bf070d11a63d1832316d640e46bd858114de3b940708a2b0b2214ac29387df014611a401989e516ed236ea128a6f13c9212e3d18323077e2dac81c8d7b23da3b94373884b0b2200642c445d3828e05142e948d78eb609f2396ca870e590f2e18883ca917f05a44aa42eb85d64b5244ad4531f7230c23eccbfb14a61f62446c25d10f708d41148323077e1e8c721838707061a2c0b38bfb13c9212624195e514162fc23dbc7a3064650943ab87b70eaa22cc3d1884901321bdc5248d9b18e91ede3db92a0909314ac29380530dce4d3a24dc9552916126a41dc701102a4a823abc323070e49dc3ab47e984a21f763ec8bdd28510a3ea128145028e1f3c19183bb077e16cc72a88e9049e084414787d9244516260158099018a533c306858909090bd63e782f500651b4e6b49177288e1b4c1c047d99e96522c30e46498c92597a280c0330a0225923dbc6e70b1a18023d3c75d2cf609f23c8c7230f2215ac3ae8775288e564a3c8c56b102a3ba23c1c68f2a7904be0a28147064604bca9e475786460e0c1df9425077649b437c47438f3a0fe412883828df30e1c369c4ed04f91b263e780332aae1bf4381873905251b0e3c085d7087e1a3a343c68725b11afe22595b88ba71a2434780330f02174ca6746af8b6e005c3c0917b068d1a562fd86e88d1311a4aab815a8d0f17ec471465f8f9e54f2326c41d150e18f464d83f9279e113a324c77b299518ae21787e88b5b0efc1dd91ed00dd)))) (q (q (ReplayFast.packedGroup 6 0x32b428d42dd9306209a043c3c3010d082e1098ebc8393292401982f51f7210fc0ad4087810a004c0e4835b0796021c586914d29de0a1446d408787960d6c76883bf010e084c16e40879da20f2c1ad8c33010a072419187430f3a0efc0099425124e35d41a18af101a624d476f88310896533c18a8601010e309c1d2408783d604cc3a18e7707f6162c2398087021a082c04d832503410fee070865107f626ba105c8b302661e74395814b023e0e1469e83fb0ca215f4086809b04150f2e34a835b83921e740428013077e08dc3728ae904a650948f68d7506b60dfe48f86a286b71e7423d8d9b06fe052a16ecc3301a6590457841c986b61e6c16e83430c0207242dc864b17ba34f20e4c35b1da20efc16e834303910d6e34a82dd877e004c76882370dca2ba416e4253846e2ba4633867f2cae11ac23d8b8906a61df44f9847b0d4502161e1827101090726619813a810b0efc009838d039202141708252869f1e44444876c85c34ab49b786410e5e0ff40de900c810b0d6c0e48c33071a004c76883bf069e04ec58682e1010904ee2458c2f064a31f409d9666869f0d6c1a1c5fd0dd107261ad83bf071a004c76885fb0f3617e42c085b100921bb43c2837103860d0c1a78781043213040e4844b12c60f26a6f868d0d910dc61708ab9190632d464b42e18dfa0754170435b80262ba4372838d1da20efc37182dd8f3618049b786410ece26041e3866d02a6063c2ad904315722fac6178c7909d231f209dcab9027631e20a9cb1716422d0c5948a8316960f2427440d1818a0222009c3bb002501c67328b008027034416e801300e208fc19185b90f460efc618955702a60a2c3f4820682a712c42828f3301ba054c30e428f8b721f72145c0130b66272c72a814513ca0a3a142c3231166225211fc0130646514c2dc9425045208dc0928a6f1f7257b2092c01329de509411a82290f460c8c1df887b0c5a09440b387d9285101c6038823f05163b441e1961d026604941df85fd050a1b9c377428b8dca049211fced101a20b7400983bf07860c8ca128213045208dc11a823f13220ffc524866f1d7908fe06882dd00262234a12420780260d443ab41259da20b7409280710b6e08fc37483bf07fe034400983c313221e8c1918c33040e04cc4598d750d1e141c109875704a24e5c30083cb05161614070893502d22374a14835b078e3512145d2a10e8e1764582423f81a20b74009888d05ba0efc068801307861e8c0388125040e04cc76883711aea22cc19187570da620ec3aa88b31aea1b4c2e3866f0ef61c943838251047e30ccb0e81330f46126c1c2811f02d213b40a58019099a28ac08681cf05161cb46a943719da2034400983c3186616dc1df8697231e24cc109895d120e1d5c5f28d670845081e06882dd002650940388125077e3b4444686c2824b034416e80130f4601c411b8757047e0f0c19183532c3a04cc768820716da0efc7e586e30d4607fc44b866f04c211e4284873f2a12156c09286b306e23d9239fcd61192e075414546b3a31e257444b81ff024a0a2c3bb87b88a131e1c6568d868517463c3dd890d0f261aca092cd032662338c6b08567215d01c62fd807101a20b7400987a3077e0f0c7688991024a04ccb0e850907fe1e142fc81eb050a0a2c71c81d50f7619c4471873e8f773154b338d328e7f336c651891b19751abe00988bf2cf6235a284c5b10a124e5a092c323284a08a411b82350d5d01c606882dd00260efc1e183231da2081c09285f92a7a04ccb0e8145028e19bc345868d0f9e120cab69157018a166c04480711476238c142472d9a06338c7248d5a8d87084c28385b79c622522283c5b707ff141c1ff46979866463c499895d120e2f9439f86968b8f372c75245079656354a211c24f04a2399a092c0d100260f0c1039425045208d4092884914690b761e183bf23da0b7437384230c020b747688423013a264437190390a0e03441df92ad0dce012423f8e310d8658743dd872d0b2e22cc6ba93ff0d1e073c9cb80d31ca616946e385c715c11eee9b792ad0f360efc11883a51166032411a804d13063a5a361c2dd1da202744c886e308460efc06886c30646509446d82131fa619bc75e80d28d870b7476886e308461b9c0248e3108fe19049b7879b03860efc11889f5019202ac4ce442385ba1b8c21185fb0091108e3dd83232a7a19bc1df85f908463b4416e809d02661b8c52988e3191e1b0c63848e38f0a24d44998831120e54b46798c412ce633ba3ddc3bf1da20b7404e86e314a6255c3b2c6e700911b0e63e8c9319061a662728fa8884716c416e809d0dc61e6c068842306461a0ea12844984521b0a211c2dd1da2027437185fb00920efc4ab8a5285bb112421183bf01a23b4416e86830d3202141098765284a04cc8f686ee8ecb0efc768842305ba27dc341c6e505ba108c30042dd8bf63b4422485811322108c06882dd064654f4337850914a601243c29153231e54b44928d0119e633ec4df8cfc8a1308dc340868311d2509216ec4230b3216047688449077e034416e89ed14a50b7676889910b620efc11b82dd028a051c50d89092c3a04cc3cd850911ce0a2a16ec35305ba175a224c7bb040e108c76888e3128a587409983bf050a1124377cc330eca281c8c78935124a237437749458646265c06887430f36) (q (ReplayFast.packedGroup 6 0x1946a1794188c9f13ec0198b3108f602ca316c2a32131184633f89f08beb196c4b08ed68ba708f4ae986da8b9b374473345c78b2214ba2dec47d0b9e11b42fa4589828234722c0c141168515f661d85988a63164473d85288287000c0a182a51e75146e1f58169070114262ee934c8a0f04e45414445861e1114461842b099a19ac3ae450382fa2eda27ac17d14b113b66ef8b8e89d30cbca61435f82d206fc1af44e787c616d2258cb4f03ae2a0a24fc7451472140c018868b1ccd127607084cd1cf228e21d0c3a12291043604180a302190c7606684f70afe1832127c32d049e453ca6a831c893715b4738405580aa49f2245cd191a8e330c66f4479972a455476f8bcf04362d520a5c14b284911ce10d83fe88d3016411e43ff8f0a0ffa147c32b051d11262de8820840f2a1c3ce8206888b078cae141cb8e46538429887c30396164221fc23d04024caa201d26f20d10ffe4a88c051d790ff61fe8e511ef90ff60d681b11f910fee327873b2a7d001e99c95e5000d0fe60be8d5687cf09fcb1443e18e0e20221e6ce77174508de0f182368797016499a814887934ce4ae943a580ee0f120c7ca870f3a063c3e1955f0c8a24ba1c6c79d1ad90e16338821b1d790dfe3378290861330341844371ac9609f21b7c08901720134a18435b93562e0a1a9c5b517810d462a8836e869f004c992434d85aa26521a3c0f507c10cd664e8fa6864f244c378432594a2571218ace0b0956418a170c3352aad0b765058b32853710742dc934d12d90a46a948ff90e0e55ea129d657016619fc23e8252851f093c148428b8f462f744b6428588fa11b46524151a552054212cc5d90cd901d66889165253201d2129c46d193d08fe1f38622846f07942664235858e102c24e4231a186431c2568e26845b137c3839418845306d43f3420bacae063a103c66513d60fe43e341ed815a02ac00d834c83932b9c2728ad4838733e469784e51a9906468a7938e831f1ce439b80e082cb535c85694fa82a7535414d414784fe137c9a5413b826604ba098c67909cd04be62f822c824b027c67740138776004a069cd0d08b633ca037c4f51161004e009879f077e01bc1c6832304aa0e0c069812f024a53e45fd412f80de0e34191801304aa407c0c880d302d21e7c1c183c31da20efc0928097013203145fd89bd140a28644d28a551342079c0ea817d13de29da092c01306460efc3cf838d04aa407c0b383c30f420f343ab879f04aa1be480f81690e8624a436f86dd01c244cc08593ff0c01034e1df801300de0c8c1c68255203e05a41e18ed1284a08a411a87a11c2203144de8a0514ee079ca89406f80de034c1df91ec81a70f0c1df80d31da2004c36e81250276004c36c8c32824b0f0c0698ed1077e04942fd83a70dda1e141b840d380de0efc9b78231037a0f1c00992ad0e621c1c2fc921f1da20f0c36c93ff1866156c06981530ea2063a092c6d90025034e5948c8917d630bc3088c9280270eec009408793d614aa042c5b91efd00ae38494fa8027004c015806f07860c8c042808701a61b8c0928229046a29bc2c481c8824b01bc3d18323071a004ca128757049e22541d28d7502c9034e015806f0f46021c042838d0026094c44687b6810f021401580d3024a051c0a2801300de1e8c04383c30bf60c8c1c685d30d1200a4357412581a6051c0a28013005601bc0438085077e0c8c1c68ed10cbe0a2ca8a8a7f14e2281450c8a6914aa29843c983cf2125034e2d8802b00de1e8c2fd8323071a3b441df9425047e17e410c80d3045221ec34386c703d60d1c12c809317f62864b4381ec810b0efc015806f07860c8c1c68ed1010a07fc44b87a316da0494284812f042608dc4a8894b120a442473e8be4825f04bc092802b00de1e8c04280131aea04c41d2828502cb016c6134131805604bc037838d024a1e8c3ab82511da20f0c042832316da225c0ff8509077e004c14788d91aea04c402d837e826335d409987a302962e2408f891f2852112c1e385cd1a8904be0158ed1010a225c0378323071a0f0c0099425045208dc11a8a6f039226f45348a7b1f1229da092c0130bf63832069c013010e0c8c1c68682810f08dc5744085805601bc1e18013071a02143d1812f040e108c3bd825104a60c8c1df808700b6014c29784d70dd1021e3d1814b023e0e149ad84030396029495c8445097212fc297408580de1e8c191838d284a049411482351c861dec24f8829031a0594b4094c080570f0c0098087010a034c1918743005635ec81c81310386212c37180868387004c19187431af640e4098879d2a7a051c1a8868915d21a3c014846882631c8ca6f859118c500ae04280d306461d0c0098087284a1b8c11482351af604c453781c900561e0c2c441318e46537c2c889d281a7021404383bf23da034c10581311da21b8c0e1420b877e1e6c39186230eda1b9c3e188ad06060d443d341c38dce30cc521831504160122069c0870dce0efc76880870dc604c4069804903860c54105c45712c5070e1df80870f360d3c04287cd2b260d4c337820a8263021c3cd80130b0216c40988145028e0d243448f7f0792175448f4131810e1e6c2c081c3077e004c17081eb010a1b8c2d88ed102620b74224835285bb0c9c16e8bf482631e6c39194df0f9a04c42f187c2862b30cc6238c0b18f2) (ReplayFast.packedGroup 6 0x567484042f981420a84a5d906e83a3038c085810501fe3aac084901d069641f40e880cd018a150c29f907f21021104aaa858b033251448b18f2d0bd61adc9548a3683a31fcc43387ed0ff21fbc83a82c91c26018c827819908b20a947968513032a0be48408ffb03a204846df89710a8a42121a5c109203a0d2c327c1ab0be7069c84285cf8bc63e921a5c58920fe150c085907505920414709806301fe3aac01b808b0212407407180c9018a36fc47e87ef10be49fc03c8c5309f61d5c79685dd0bd2059c82785d5229e28941a594888b7706647964589821641d416481051c2603fc75580370116042480e80e30bbe179c8428c530a8a06ac93f45019c26420c6da84af26ee41f227dd01d1c26314c0b991ef1e5911261d2864b203511164e28abf02722e12015c6790055108e4f39222840f11140098bcb16ae112464782070b1213ec2248c8f03aa2be21f5cb3f0d0e383a103c449191e2d5c10382f31ab20fac0098bcb0f12498c3d6887308460d02103c01317961e245ab8449191e081c6a5909124c6224468787ac840f081c67d801317961e24538847719fe1404109823924f2005a280c20719f6004c5e58b570892323c0548af9026613fe0ea84fb8ebe2c9a103c01317961e245ab8449191e14346ca92631a961b943718206888b11141de8c5489671e543148922893f061c2804497889605fa242c13903ae2c9a20fc707083e425a0c1c795030511261dc8c55088b004c5e5831b1cd6108e09c8af887d71b8c6a543a38f1253ec3b78e6a87433b442ce43838db207fa1b8c7970f2630921a1c6a108fd0ace30b95cc84b71754a4442598b9e1212129c1cd0287050c47a4211803a58120aac71709dd04961e086e50cfe595c00283b90f462b1c0aa8211166216ec0928da282ab0e3cb2b8ac70f460074018824f0bba05a2092c3b92cae193c37280050db251441088b31144613fc12e9657071e1b8c36c81250a360e641c0838f000a004c37186d90422084c2cc867f02aa4d3430085e304e654cc660842b039e175c0998253086e0e8c54442538dc616642458cc51b1a12ca108c2530c0105a601989e724c104961f483ed0cfe0ee401883c11ccd04369a9849721a21ab483e4005824a10643f4812507d20fb41c783b90bf205a4086867f0dca1b641e080050422529427d410d87821fa43d1812507d60fa408680e104b21a1412a83a084b305a41a1410d82d2004c1c787e90bf205343d1812507d60fa41f683b903ca096c33682590bfa18ec127818d065e0acc08682f48567053423f838284b703343d1801313d6160c08283710566096c9958e15069d096e00d801f031251f424f88150be505a61e086e300260e3c3f485f9029a0ee409283eb0dce1b74145818d065e1e8c1f48657081212742cb81e50cda09642f1824f0026053412d810d01063b4423f85b728ee05a212dc14d0f9e0bd412d83839da216dc2ce8f4e82d30d54867900320623f0407a8b98824b230c1c787a30fd20e0c0b481e3024a3db4a5b8c1b04a2153c070412587720e3c46183c1257a1fa41c1844502d2108c3d185fd0bce11241c7801307821fa422286e91da20492211c7a325aa17f42a78553125a177412783391ccd05a61c783c10fd211141c192bd118610ac180842302d2289c070855115ad108e1c783b91eda528c72d84228fd3004c014838f0782595c00c823d004e17e44c481491e3e3b44b0543838f460f041dc83830efe1df46d14383871e0f0422287a307720e0c12a8d6926960d0a1ebc1d70c520f5a3f3d49d19a91f7609c81d72a311f661ec871e8f9b0a0456c925a8f770754750418383060f646f047b987e61f12068c01901a11ede44c8873110a32523d0c7a524a61e823d3cce318d60f3c61e47a18f1e335a3c8cccf00f51e0e5d28b168eef28240b5476d80d2024429d92288eaf03cc15281d505f1052e0a594888e8b0804009823c8e8711d4059473f8b6211b423e8a468e67086c39943e18b1a0f843ae473b84364d7a39cd18f126a249446382908e6f1e24702473380262da2396ca8305022aaa0fec515226207f2395c0e911c11c96299850f24390ec61d894788dfb4a7c77c46f99e2637fc0b78f948ddf3b046d384ab1d7d1bb66f19009095a401236dcec11b4e12b476246d380c601a471546c99ea236ec2558f4e8d8f0f8c47946c3a2d201341f18a148d6706cc94a4315862a4182357c54d0e891a5eb198a828a8341fc2a090848d2b022405c89a688f31e1423c468b9cd229da344d64f1601173667a8ff319ea3a5477d447b88d611ec34d8732857f1a6c96c4227844e0afa274c7a309d116f63ce869b0b79112639a892c865f0cbc22444fb8cfe1734059432d84e61a8a103ccd516ae356467d82f3253507b610394f4824b1b8c95e86d90bf238642ce814d09f60ee414581250006259c0f6889703fe0cb2092c9e10d12169c0928b4a8d131a2404f8e5915a91a2672c8a8289f71b642fc814d0b3a386495e83b90516084444b81ff0d8e0cb677f832d112e34d46998b4b29fa312a196c17d29ce311a108c3b9257a1e8c33f8ac7063a108c27d864f1a46146c598832d19fe093c108839904fa488c28f884304b11a1e2258213016512ce33f8ce319aa1e4c66f870f173a39c4314848b096632ea341cd5f2662196c6ad465f8cfe001232dc67929f5))) (q (ReplayFast.packedGroup 6 0x3f483a82c90586421c83786fb00420adc4fd402181f2384c06080bd210500060609083210a14dc0008021210211040198eab01f203f4709907505920b0c1a5908720de233c54b87ef017b148c1854033a10a000401090810182420c29b80bd0ff61ffc3f788d3069641d408381030066384a05ed085000200848408441018a02f47098103020241d480e82c90586421c8378a970df614348b584590332413c796961304022f4205ec02121020304841853706b641d408380bc86b706941a588cf069b1fbc83440bd8042420405e80c1210614dc0d280e300661fac3fa88eb11a64932123c1951ff500ce03981a50065008606090830a6e069412388cf119a1fbc45c87f9004241d407e810702063aac70980338b164252010c1a50182420c16382c9058641ec843906f069a3aac2888459209e0804010907d00ba41a47098101006616ec80e402187ba180c30380211ff500ce06680c5087212f401984a522c61b14954434d81f2384c84380c12106058c185c12b20f9091e0d280c12106038c2ba85110a1e3aac83e80fd20ea0b2418540018182420c8428537034a091c75580f901fa03ec7099075000203dc1a590872102058c392907c8003384c80e80c121060694071858b00010d2e0d280c12106038c2ba850d0695000603188cf11961fbc005800100f50d2e89481a50182420c071857b01ee1d2484386bd2a8602145fb42478182420c8428537034a038c04585e71f4a01940da82468617058c843425f9c2600dc06090830a6e0694b1b424791fa3ce446586030aea14342889129210106960d284a70182420c066824702c61af483e85e70bbe1404a288fa5210a040c07c810121022c74330806520ea3aac80e820f0fee226c475800b224a02dc16186eb0f5e474c8374247834a0334062908706160d2c83e93770872091c3528df90d82179c7d2825f20ea03f40838eab203a066479685d500b64aa4250948884bf019484290870182420c07180c901960314176874b04be3aac02b80fb0662279c80e8a9f085641ec9e58a1d0699097e0609083210e1d2c1649085036a019429c80e3011655641a688f120f61c6c375882f04be41ba1a5c30b210a0304841853901c612bc709810301f2040483a8eab203a1d2c28a820f0cb24842185c5df034b129c060908301c636d483f810301f204040348535095241d4755901d20fa022c18587f70ff2010484382c924e2002c2f94041820641d403480c1210614d4080901d01f23aac045830b0fee298c83d87ff11a6226c426805101c60d2c0209085034a42042198de509de180c37588b51fd6195c3a49144834b040c83a8101203a03e4755808b14c641ec21d850920de0d6c0d24041820641d407c8eab00a203048418101203a0c2c3fb884d06961ffc469853501c619640d585790e920102284c6fb105e111c5f4956886b7213404580c1210603341619469032a002c3758ffb210a185c285434b8182420c066850d0a2242041a1c43b152e1414241906f0dd61a84a34904e86170144107850d0a22420421d819909021754796420f88b20696139904e80830304841853500d20694840805101f23aac0458101203a040c83a80e304e6413c02082a5041e1fdc05081990a1a37ec796420f887603040718a6311fa41ec161906f152e1bec487882f0d761ad436c835b269d069602880f91d56022c080901d020641d406090830a6a01a407180cd019614442198273209e010422c82a50fee482c44d8a63058613bc83d906f0dd6373c3a0882f0f7a1b645f4843d04b1030607f81051d56384c107935d034a421c0828109203a03fc755810b20ea038c06680cb0fd61fb43f7889b0ff20304253864f03323cb418590850686058c83e87550d7a0f44a288741085a420437585130a7a13ba1a1c4a71c26018c01b808b0eb215042ea805b14c61cac83d906f0686413c22c850d032a45c4a5d8ffa86870d0c350850d0e8a0a74050430b9c2600dc33285df0eb2016c3aa89530a1a1164050904f053a0a84350874520dd043e0b1907e8183042480e864f021e0c2c84080c10d0d0c2e084901d034a421c327810f097e47a2060c109203a038c085907501fe3aac0828e1303323cb43f580630192030416382c320f641bc0ca8ffb024252e2087d07f0fd6203c10781a5210e0414709806301fe3aac0859075061614ec2a090810bc63e94988815d1ff6043c4b8430b8fd622943f7872b20de12449a995a9085a41f4840851f152d083e0828e1300c603fc75580370116042480e810b20ea03240628c5302e613ec796811f0bce178c83f8541210a06ac1a5830b0fd61fbc4528a630e564d4c248907b20de41f42168509041e016c019434b820a384c084901d18a605cc79685e7023e1d642ea8013291106960828e1301fe3aac01b810901c60d2c2f590850b121d640d2807b03a3178c62941a58b1241fc2a185eb210a042c83a82c9020a384c03180ff1d56022c084901d01c61fac0e888fd034a3fea343c5df210917ae1a5810b20ea0b2438381051c26018c07f8eab006e022c084901d01c615140d58dbf244e1fbc086875924fe0414084858b8bce314a086ce13212a314c2f3810d20fd07463f687f90fd60d2c83e810b20ea0b240828e1300c603fc75580370116042480e80e303a2298c47e907b034e3e9409382f90a26) (q (ReplayFast.packedGroup 6 0x41fa020c04120fa03e40868eaa817b010483e80c12106384c2ef862b20fd01060609083008214e429a810f210d02de6d2906e808300040609083016e177c2f1907f1f4a02f40208e131b8245749888a011ff5010605e907f034a038c081810109a641d480e81a712fa0b2402040bd800202f40808123203902f60008e1302de035205bd07b018a033406580b7203a277483a82c7017a3aac0808e13006e022c0d280e30bc61acc7d240b7a0f600040d280e3035202dc709810320ea0b1c2ef85e320fe3e944be812382da035679680130246096a05bc0c1016e420a05ec0c1210603e407d8e13203a02de2ef80b720fd00ee299908080671c747fd4001800200ec83f80bd1d5600cc06a907d021b03048418515020641d40d2810d210e44ac46687f9041d043603480c1210614d428a814b20f60694071810d116a195c2ba912f2219052e080901d020641d40458a630fee083a086c0c1210614540d28603021a3fec30b87ab210104360808195203903560198101203a02f475580c12106000402884d301aa1434288908108760acc2408ffb0baa064c79640d58066134c0819075017a3aac0609083007641fc0d280d5209e11643ff88d322560106020908681ab00cc00081a5019a032406284d300a217842f185d9265a10f41c38faf0f021a7c024934f090632842fc83530caa061c1d34033817a3aac0609083007641fc00081a5019a032406580c51c26035480e866713ba0434019815520fa13440a586a12102012432a86030f55055606090830a6a18940d280e3085e41a401b87ed0fea227c4698463235e15d2019d075209e00cc9378458829710ec268866700ba1a847e78ca10092096424183610bc64cb41a9410d817a384c75581a5069a143400080bd1d56030484185112102145483e843b05663fecaed8613018a0334065803b20fe035480e89dd20ea14d403485e10bc61e047d286f7035a36fc84340d59c26030405b9082817b03048418001007641fc07c8e1301f6407405bc5e3129e3e9201dc5df00030334000800b20fe003626280d48017032406580cd0182420c8428659203a273475581011c2600dc0839075034a002c840800d0ad202dc84382c92b4e420c28a907d20ea0a7415282a1209e41bc02e803a801b002c84080c90196033406090830cb240744e68eab011604047098063020e41d429b81a5001a0a7415282a1209e41bc78893df210e1bac164874b044236c4317932f11a1003606480cb019a03048418659203a273475581011c2606942018920801703048418659203a041c83a80c9019603344e68eab0202384c29b81a50866002c68386b90ff5002e06090830a220694065829d054a0a84827906f27be1bac277834d11750006842800120fe0034755800b203a0404010825f210100860808e13006e008406090830a6e06946e480b7820e41d40808e13011601a406090830a6e069407180cd019203142868515022a550c83e906f0876558c16185050dd602dc428922d10aa1fbc9389559006606c47d2805d1ff6049c3bb40b785420b0c034828928d207cc8278a23069a1cac0d881b51ff6049c7d2400b8042022c03480c1210614dc0d280e3019a06ac05e800b245249c446580b7245a15d4709850d0a221454081908120fa41d402884d5068502f601080c1210614dc0d2810d1c26040c83a82c7058641ec83780bd119e233491387f9029656a4840414b8182420c08a8459209e080436883b3048d04562868515152e10ec83e40bd834a030484180e30aea15ec28685110e9202f4840410d835603048418537034a038c06680b7119e23b42ba850d0a221454840907d0c66558a05bc073039e069406090830192031491387ef212a314c0b984fb1e5a047c3d185dd221a01b483e842d00b6175451b814a804301a406090830a6e06940719087004241d4083901d016e420421985110aea291446788cd022a22e40aa40b7a10e008483a8103020e407403481a50182420c08681fd12b6233c465811511d61c6405b41fd804241d4083901d035603048418537034a038c06687110e2607f483e8115119e23b42ba86350a1a0ad63019562822b069491396a2821b384c80e81ab011603048418537034a038c00592290fd6232c91390950aea05cc2868f2d021a016c2ea843b24e5008604580690182420c29b81a501c6033406482c90e9603dc1a388cf119a232c80e87ef0ff223f403e8a7d020200cc0da907b1ff6384c12f8fa5006e420409382f90a1a14540b5907d06fa38548a78a22801b000483f9085001a420407c8e130182420c84281a5022a008483e41158a6e00f492f4021a10210cc07d901d035603f483a80690182420c29b81a501c60084837811511c1008602b908101f20304841802100660ad401dc6a10e8900ce709803b209d008621980c1210614dc0d295ac801b03ec80e81ab01fa41d403480c1210614dc0d280e3001a1fac3fa87ef114a234c47080330aea03dc837842d0a1a2a5c843400d81f640740d580fd20ea01a406090830a6e069407180210aea15ec07b850d0e92421c05e906f058623840069227006502f654b890f0d76555a006c0fd20ea01a407180cd001a10bc938907d245a015c26883428067069406090830a6e1242010c0fb203a01a406090830a6e069446788cb244e00844c2800a8043) (ReplayFast.packedGroup 6 0x1d543ad908720ea0b242ef800d00ee42142a280430bce3fecaad8fa480870d2450083ab08560f12020c0ed007a002c03d87eb0fda203c44f81ef08c241fc00885e7126e3e92019c03d0016129c25f807b20fe1fb444f81ee8017010c755805d1c26002c8418041203a000496e80cf094e12fc265907f0a8200cc83e40cf80ba384c020901d0002002c841866b03d207ac68880431d563f5428683c1084e0ee483a80cf12421164150904f294a41ba067c041203a000400590830cd607a40de907b03d60174709842720ea0b1c96e90850346010c75580e500c6022c3fb88fd0a8a098c843405d8016420c020901d099e1364828804f8cd60d12021c00b2106010480e800102ae010c70980630016420c7ee907d008240740d181b9037e06f40dd8ffb210a41ec7d2808d02de3cb486286a920ea143429080ef058e4204218853d10062012021c00b0e7a420a005c00100824074027800b0086079a005c00b00ba55bc05ec5fb00260e840a68f2c80bb010480e81bb1f4a002c709816f1e5a493c1e1805b8bf20532021c04f0cae010c83f85350016156c020901d0002078c02d8e131b6a03c402e884f131e143402b857520fa3244467405d8002010480e804f03c64b9a02dd2e70fbd013e021907f00d2002c020901d000207a40f581a3037206fc0de84091ff6421483d808d009e1f7c9b0829d151a41d2027c041203a00040f481bb1f4a07ac0058e1302de3cb41e0924e8087002c02184c92add010e0058041203a010c7968077249d010e0218e128017002c83e805d1f4a02f406780dd021e384c0b78f2d00b6175402784390972365c8b184a50bb619f431b92a904b5013e005907d00ba043c7098fa502de3cb42ea8041203a02f40dc8ffb023206f483d81bf210a013c06781030346037475580eb0116156c83f8db5021a420421d84d11b2e1a6ca0094c70dd63eb483786fb210e4f2c79782d50f62335c3ea8cbd19621aac35383590c0a1dca087c00b20fa000405c410d8a222cb205ec041203a00040f38001001641f402e8fa50172384c0b78f2d0baa59da02ec05d009d00de0dd8daf269a17e434d80370a1a11fa02ec041271a4072027c00b20fa000405c800b20fa09f4350805d1c26013c0098eab0082407400084d111de3cb40b78fa50376179c83f8535006e143428880bd090500de01b8dc90cae07a2027c55b000202e47098db504fa18542ea8f2d008705bc06a400b9d5603ac00085150016129c25484af20fe384c139808904f2413c00f9075054a11641e887fd210e219c16482fc80173aac28a80430896156c027810d0016043c04c90810a5210c423080130b86009c00c89c7029e04f4796410f85da384c0318515008603ac0458041203a360c081812b1b921fb43fa87ef0cae1fe446989210aee0a743a488a9126610840d187e520f64a043a7400b809e384c75588a3001504360278e1320ea3aac1a685150ff622ec467892108b244ac14e82a1209e421c83782011e220b8c14a90810dd65b72027ceab021a007c027904f0a2a137413c907508b21fec3ff922711a644ac84383d1221a41fa086c0012691040e29c8537210e0fc484240418002010470981031f4a05b4796804d2691040e0208e130206420c083c001017241f42f384dd04e609e483f956f209e41d475582a5022d040e0208e1309b659ecab78f2d01f3066475540c59e5a03060c98ffa8083073c0398c530bce010205bc0130299010603981cf03a2150483f81731e5a314c08f80ed0026096c83e8759007a4eec9a94033885e40b4248400b8fea41a2000c0c5019200043bc800b203a00cc75580f91c2601040b984fb1e5a0c8c02986c6808300cc75580f91c26018c07e907500824214005901d035603048418659020614dc00081a501c60324083906f016e0a7494282350fd61fc43fa907b1072234c1d881e112b63fec1778a7c820f018c0d5853711c21fbc94240b780663aac07c8e1300c603f483a8041210a002c80e81ab0182420c32c853700021df43bc877f01c6032c10682931b4a0ebc7fd907b011a102c8fa4033816e3cb4005901d020603240ca8032816f002c050c1992039002e06680c9019627340838eab20ea0434796800b016e00860cb8ffa8017002c3fd80c9019603344e68eab0202384c01b81030182420c071939b1a0e028483e90810a1a558a005c10d1e5a032406580cd139a3aac0808e13008242140d292270fde42540b78fa50bce41fc00595a9004104360818041210a1b2c7fd81b10002043410180c9019603344e68eab011604047098037020e41d406090830082421429b81a520d236dc3f682c705920b0c3fc907b210e41bc41783af05261bec14e8d072101043606480cb019a2734755808b0202384c01b810720ea03048418041210a14dc0d280e3209e41a46db82a50fda0b2416187f9210e41bc68380a1022a4202081c04100021dfc30e80c1210601048428537000203240968a01031241ec1da832b036e41bc0818eab01f203f407d8e1320ea40748968659081620e427d8ce08207000409680c903120ed4837808f140241ec1668041210a06dc0818e13020240740cc8f2d009a20aa081c0c1210601048428537034a00dcb7140d58bce3e92010c021210102f621d9080816f00043be87790efe032c14e82a1016d010605e80410bbe))))) (q (q (q (ReplayFast.packedGroup 6 0x304755801121061964003908100160174709844b19cd00ce008803f210619640039081001600f483f803320fa01742638e12807b129c01e803320f900f600390810866004401f90830cb203d429e850f0aea233c913806c8067129c01f80c11d560044841865901ea0004269803d119e00ca01fc0110356001c840800d1e5a002c027907d008e00fc03284a709b212fc709907f01da01ec3f7876c80cb003479680f9009e019483f80670e7a1d62032c03f000e4204027907d086200347968047002214f40d58091001600042a485e7001e3e94408915d00ca044445c88070fae0aec07690751c260284025830325c1019e01f80110356001c84080670d721db201fc0b1001a3cb4027907d008e001c840800b00e63e9401f8e130bce41fc3ac8036807f01cc7d2803f00020b1c16182c920f641bc843809725e901ce05d82c1000e4204027907d086200347968047002214f40d580910016044433d9343102222e40398e1301823aac050807920e9028602581f3000e4204135904f03ee41bc15894bd052a143437584ee80f30b1c16182c920f641bc05b908680e745743f8807880831d6c3aa8040809f003479681991fba3aaa01dcfdd210500ce01d93c0802342142ef80330022013c0608db52ade3aaa027c011210a00cc00390810bbe41fc219853b00d202440068f2d0002152c332859b0b4214340398759009e1d6c3aa9075210e03cc1649271117213bc0cc859f1d56012c15b80a480e742142a580330cca00042cd800d1e5a149407c401180224212027c1a70b9d00462ef907f000e420400680111e5900ce2ef907f000e42040068f2d094e00462f195a900e63e92003c011203a001c0608eaa800f00cc2909083000e41f400580a10fd655940278e1280e7457c33d40338066420c003907d00161714709956501421faa019c011203a001c83e800d1e5a002c01984bf22525144b2194310daa0c2400989988023004475580730a8e148426b8ce880e701cc84140a78c06142a039c00720fa002c05087eb2aca01cc70940a1800e41f4452880f221a41fc2ef800f210901ce0088eab009f1374ab74011800e41f40068f2d0022013c83f8073210603ac28a910d0a6a12a40cb92271ff6233c400835680e719ac26c8344809f013c07580732105013e00884c70bce3e942ef90850a9e001c0068f2d032e013c7fd80a12105004604d808b001a3cb400580011c2603940cb8ffb0022153c22085df0bce29948428fa5058204440da91f10a8a39bc84340119c26001c83e800d1e5a002c83f87590f221fac452880f26a602fc2a085ab0b9d001e00380111d55028629b80c480cf03b4079806680e7153c00084bf00e6028480e80ed01ce040c7098eab0b36012c96840a1897e153c0dc8a111f3619ac2908ef91d5603a483a8305102501ce0008efd0a423aac07280e900cf384c01fc27920e900deb22807a801f0034796800b0bce029a003c52300ae10ec005945d09a2001c3719643001d0046268800d1e5a002c00880730bbe179c8428fa5036a16ac8ae87f1212a028470940118022420c2a3851f006633a480e40118002004405c8e128023003479680c1203a008421d907f021a03ac005800d1e5a00fc03d87f511a614d43f588a5092200440878fa50382178c84285dd00d2022c04c80011aee00dc2a980e100ce0b0403e907a806f41fc29a800b001a3cb401f80eb00f61fac034808b210e00dc83d82d500f900de005800d1e5a00fc075807b0fea234c3f78001006e4d3483a869b01ee36fc024862f1599043e0058dc122ba14d404c800d1e5a00044a793112c72157480e8ffb20f642141b682b3127a0b6c2869087258641d2050d141014104362ad800d1e5a129c6da956f2282028475540cfa42619ea039c5df210a01cc253854f28a2000406791290c06043484183910b361b54162410d801a3cb400580010a6e179c7d282290ade03149e08eaa819f153c28f852321063aac075853701aa0316045800d1e5a002c0008111036a47c41608a65014101ce2ef84a7001a3cb47fd80730a46065c7554073a8a20004894947d096a12dc23f90831da21b5424540338a8e00040198e1309b2166c06785c51d5500ce062907f001a3cb403980790fd622940cc8eab2b2e3f7430b907d0eb200ca03cc00d00f23cb2062c00d0189040e0068f2d0a4203e2067c0c10cd64072060c00d0b7502de0008097001a3cb4517854d203a28b406040a7ab563e9202ed565251a1c92021c0130291003600685f9016d00ee2868523007615d2020d087059241d201ece1300164c02006c00d016d00ce2a09352801f24ac841400d8bf60034841800f0a1a00ca007c00d2106175483e800f0b86002c0008ac32a5e384c01e95650fd61fb4407889f03de1184233907f00221a4402485df159a179c842862f02ba3e92007c001095212bc83f800f1c2500ce2ea907d000214540538eaa801b002c000800d0baa00cc2fd93410b32166c97c9085280641443ac9039158100ce00680010a8e17ec2cd400d8a1a170c005800120a21754709907d007a0034019907f0eb207bc45187f5212a01ec75580ef218a41d2019c5d10baa12fc2a48ef903d234440f592dd03720efc1dc83c1096a139c927916326fa305caff8e8c801b41f48288e130016000480e80ed008200cc3ac85490b42) (q (ReplayFast.packedGroup 6 0x25c0f28a32812f53d405f83b90c7a025c064954901820aa4051839c818353d404b859507721d9a04bc0bf0782025a05fc0dd0c7a0ee4727844e817b16bc69a40bb976e273c607405d80ba2c5a05bc5b30c3a50c45928f6a816318a48df40af9da22a62052c5650a3a545c24740a3866a4e62050c1c915f9025e54d936e80ff004c5c7407ba04a3ac40cc8f3c80f32f3c38a8bd480e74df489382de80db1a0435140698db61bb40cb8f3e80cf3cf47a0923b1e3d0196af98ad4809f032c06480a30b8d012e02a852c808f1b8c025804709fa192454e85f10e02127c0c28727099a16444bc40479da21b7402383bd009e14ac293805700ca029407e948280cb011cade405d8e663062027c0470eaa59542c6855b07763da436e8bd7129644248df8d40808f1b741dd80250c2e137c1dc8ed10c4a3da4103863b107e252c8848d41009e2d14023951a809f3a04649404b809613f427c804f088e0ea436e805d0f025354347405d809613f42f0804f87760092025c3ad10a5011e64c81db1a9101062ce8bc2807f19141f7403d8372157a01dc331010900e60b581290ca500de0298f6a806700c400f823c80434efc719400f801e01dc59d401183ea0a9a007cd0d00262e847de8d09283a1e3c36c8d0a801b18f43c682e90f8d002e14083210fb1001e3c78370800302f401b8e130066004480e8007210202440068f2d00160004010907d0076421429e800f095e420c2f385490cd63e942d08111036a01043ad91f101de41d2007c03b210a003479680371c2600e4019800b00fe003a01dc5df006500860068f2d006e384c01c80330016008484180f10bbe4214967800e804300cc06a80331fba3aac2a480072102058c843853f006e384c008901d00424214334803c804300dc70980e5001a3cb40628020806f00dc0198011203a001c0068f2d0016000426391412ade3aac554852900262a2c0cb81411ff62b3c0dc8da90d2900de0198011203a0034261866b22820d12019c03320fe004480e800721020034796800b007e420c01d91431c2636d401c80f1006d00ee01f90830066195c083803f2106001c840907f0a76384c6da803a807f004480e866b0022407401981bb000207a201dc011203a001c840800d1e5a002c01c80f100ba01ec83e87f511a615d428685111f323aaa019c03b00663e94003908120fe011cad4803f102222e46f28603009642143038ffb002240740dc84a722c2062a025d07f000e4204219853b1f4a00cc0238499007e204445c84ef0cf21bac6f28603102e222c3528011203a00040df804b13d241bc027806520f6019c7fd83b9103d019e2048707000e42046c1860925ee1e5c1ac93c280cb15643e093d0809741fc0039081086614ec7d28033008e126401f8811117213bc33c8de5102e222c01d800d1e5a044403480911b06421c2cf87170d561c54139904f008a1f440fc804b25a63fea027c011203a06fc0009560809701a40039081012200347968111086601143e881f3002240740df853b117213bc3758de50c060004025907b0366558420483df072a0632025c3b327c100fe003908120fe3e9401984330a7600ec0068f2d022201a4008901d0122002c0af855d262258e41aa90851ff641ec139904f008a00fc27788bb0fa607dc837841b28c100fe0008095127a001c375803e808f00347968111000e4204219853b0016000445388ab11724574277815f0aba4c44b1c86eb06aa42147fd907b012a24f401fc59f0bde49541d987bf02a500ee7d2907f000e42040068f2d0016384c01c803b007e56a201dc03b001a3cb4709803900663e940888007210241fc219853b00d2004480e80910016129c6da866b04c6421c01e9085036a15749a18811103207cc45c88af09de1264375859f0e2e47c407780e520ea3aac1588c10807b003479681110022407400390810122002c000804f227614940208eab01ca47c4aad81b31ff641ec20d8de8807700347968e131f4a001c840907f0a76002c023907c806700347968fa5000e420483f853b001600f4841803320fa144c755803b1c26011e3ac804726a600fe45588af22ba1fd405785aa8077004480e804b229500ce7d2803d2106143483f8011203a00ec755803f0065013e33492f8807f03940068f2d0222001c840853b00224074048800b0002132c335859925f242140da804123e100ee01d803d8a1a001c8408011203a14442878eab1f3241f2019d1411c2500460608eab007a41f400080110a1a4f02008c00d1e5a00cc0c98ffb007e420c07a80072102004429e81ab01220034796800b009e56247d2404f80020304755803d20fa015c05283bd275100ce0608eab007a41f40278fa500ca00cc0b1908705920b3c83a811d20dd00ce019803f01823aac83f80672ade36d2033c007210210cc913803f00da420a032c03f01823aac01e907d00ae024c00890830cb203d40d58625000e42040068f2d0016000441b88cf03c245140c982ef014a3fec83a82b10572049c78a82dd2af2186a027c03f01823aac01e907d0022420c32c80f50356002c6c1804f20ea0194909883703c20474166912080cb003433d8f2c809f00347968011007e420c32c80f5000e420429e804f0af2033c467404f801a3cb40888011007e420c32c80f50356002c17781e1106e484c2ae403d807e) (ReplayFast.packedGroup 6 0xc543aa8155059235f201ec1112b8500ce01c804f135a3ab40a4403182ce13a4133947680370c3c00486e70dc6180400d86dd078200c40658033042211a4b1d40338062002437386e3074e1804187801b0dba0f0402f85b10e92175c01e8033022a027201ec0c90196106c08480fb04621b6c01e827d01da095cb18933901be1434571403d821203ecae9802d007a01a2018c0090dce1b8c300830f00361b741e0805f0b621b4cb2484090e9215cc01885d7023600cc8b28d1125ba183c53292d5280256441fe8b7301be17dca5982c70eea01d400e807b294a10fc809912318e60da403e924080f709f487b86ff2026094c3aa91d706d101d6509963a806710aca3b81c71b3205ac13e802d2ba500c6371830f0106084421584691765006e00d85b10d29006e082810129c247342154009801201ec00d80310066381c2d880750bae1b8c37386dd00ea29bcadb8d110b621e8c8b29377022207a44e68109017213042da852b0836108c10a816881733124768806380d206a2019c5f900631b9c36e807b003601d400486e3061e00c47a080b91b7603bc031860106aa073c204866b0cce0f047aa8f5714de0a2cadb818d1de600cc76e81750bce206c79f885910d621f43868c3d19b609345c740b99b7603bc031860106aa073c204866b0cce0f047aa8f5714de56dc77984370067023429b81b5241e030c9098f5911c2445479e40318dba1b9c371830f0b3a21942228a9513321e3c3d2893b120654d409183e10c01002637186e7074e01ec00d80750dba0c3c004866b0bf20e847668f3f08fe4ddc2ab92588013006c688916500f601d436e86e70dc60c3c20487490c0216c41e0841b0bae0a5c71193770da600cc13e8257005a00c40f9800926724704adb8b7304a614342f083fd26ca564406f82c705f6218442f922d0ff202e470e82871bc502e60778921298a3b0a019d1650b62175c9bb8d11052e097401985d32176000401681f304064cb4adb8cd9260a0ff49b290130e8e2dcc16580b901bf3d047db816f1c3d02e636980b901d203bc6d340b985fe218c42f884511fa09bc60a407580ea020e36e86e70dc60c3c1e0821108d209f412b80df05ce3444950925919d101d636e86e70dc60c3c1e09677249e08441f1894708d209f412880390f464b642fc953d04b645941048d6314be04444c585c71982012403a4039803221b200dc07b0dba1b8c18783c10856006c1089677128e11a413e82e506f60dcc65c401ba8ee006c1bc837506fa09f401985dd0321006e0e3816b007200b400d8d990d6101ee36e86e70dc60c3c139956f0782020c05c842b078e476c76881bb00f625dc0b193dd02f22c842838c2a8377251ca97967b009a58048e687bd0eb902e6373956f020248e405c81bb18720d120ddc2730dce55bc1e081010112007414c80b924721b8c04183a7061e3b440b18b0b16722d4c28384551e9d058e829814302724cfa041c6e72ade034413386dd061e06f400d8051009a020c0dd80df01ba14c40e487550aa606fcab780511552106c0b141c981ba0c3c0e4842b03d216143ae41c981ba55bc20d81bf8abe25da0ddc6e707820c3c36e81bd003a0a6404180d104ce06ec0df81c187d21dc20dfc42b05d60e020ddc30f0dce1b740de8051003e55bc13387550a5e3ec455481bb0856058e1c081cf274e3b440b141bd81a20e2404480c9019a04042158a0d03770fb49e841b98f123dca0d9c0af24b604b20aec15d01e103960728b8e836331c40ed8cf2835b263437c41ab8a062dc20d4ccbb02562e3c61e87dd1989069e4ef80ae834b167478441a386c214aa0cccbdb1351065e00985d5029906365908b0b0b0254645a541898b3a39aa0c3cbab13be311a0c2c507161505b61928b8c82c72b545cd8cef06ce31020afc0130205057692d80be82af191c2d6952082ab0b4442086ee82a704f459f414f8e1a2cd42398b8e829715b42fa413b80260e4a096ced1155504ae7688aca824f0f646a741239332129c22a8457061204e45c940f5a31e2574448895110f20f4c48a841105ee03d208cc82d1381045e5578453233d0456a6f8282822306f41af410f8d1a0a3a086c79d0f71041eb34823a82073b445e940fd827221d207bd59504fe43d2072c70d01ca03da07ccc6b05e62cd2072c0e50db20ee43c486e3077a12547688ce318d62cd43f38f7481cb039476885f9187a32bc18d833709da39aa072c6e3092a03f40818ce3187a336c18d870b048203e47358caf02760392081c7890db225343d040fd824a1e247688cc518d61e9c8ca40f98f121eb4a0f87b718d503de5ff8e3d17f903d618c8f351b02301c1b1854503564692079c7e5118a241ca96845506fd03c67688bbc81db0b4c70540eb8f1224d2073c9b504360bcc156878922a20d040cc909a81cb0e3c36c859909162d9a06ac5af215a510a067cae11f862b9a05fced11899025e1ed874e801b003400980970f321122051cb1712fe2ca2006c0a3017e53d45438fe70f3a00342c181ed17160a6a062cb391b7a2d4a060cb590e122d7205fc63d01463e8c145863d01463e8c5438fe70f3a02fc2278bcd083a00344e689d701821864373864d11261e02060c0132baa16fc2e0863d1f462a1c2278c9b012e3f9c373890f044e0f1205fc0a31936154c9ce40a38c7a0af204bcfe7017e))) (q (ReplayFast.packedGroup 6 0x5f49f540838c4a004c05780830c822bba041c7890ad24674791863103262214af7407180fa2a841038013015e0c640088071157101f60278b0300222ae400980af2c360ee4103812d063601c66e1806387822a0a027c01900662c0400980af0f12267c02780630c6242444a88873124a2574482834100fa167409f8135173a1ed42fd81b702561134a848ebd0e9e15c42b08677058e47e2031c0130d22018a027c04f15aa00cc3d78691002602bc3838071063e1a1457386ff04fe020c34b828d190a04b2041c63110e6004c057834102661674621915480fb004c71680ae80a30ee4096404f8a1a00cc58087af00222ae400980af0f1224cc02780511542001434486df00e25422027c01900662c043d78011002602bc3c4899f212224944ae804f0d0a081c0388ed71c2e39c41c28096809f42444ae8631110a013c096841f024d013e0098691009e004c7e880ae806700cc0088ab907822a0c00980af00f71b741c2820680eb00441e08ab880d302bc03392570259019e00883b9157100ee36e82068063004c2fc859c802301dc0188b0100222bf43718a83002602bc7f28af48063004c057803115ea01dc0738a828063004c057878900ce00c44a8917f007606cc1de8066807704cc083859c8063004457e8031002602bc3c480a10075019e541801115fa004c05787890db20d74103403b92962444855803c8023019c1038013015e1e2401d812d00222bd4b20804f877a1a5a008c011002602bc3c48ad5009e2c048c78925007604b41de86e5150630a4095406780d200440278b01002602bc3c48ad512661b7c028c0f30255013e36e8207007604b41de80110dc62a0c00980af0f122b544a8890515ea392439d8acb08b617ec570403b802602bc01d806313bd00ee0088ad50cfe013c5708051042602cc22586e31602513446287e5052200ea027c67f00222b5400980af0f12014410980b30e86112c0958739009d004603b801080a3004c0d34011802204b400980af00a200440968031002602bc03389df042602cc22580ce80cf19fc00980af043e508a031c0770d2d004600980af00ce2c0403d80671602018c5708013015e1e2433f83bd28462a0c10982f300223dd2034c6d915e9019e0318ae1002602bc1de8a830dc6461c57a4063802602bc0318af51c02019a031c013015e05041f5404f8dc62c02018c04f160601d40968031008e2c04006807700d22a0a018c04f160601d4096806315ea004c0578789134a00c43d6883300fa020c04283170ef239ac099873f2861020e56a800d15de57440bc807716c62a0a03ecad50026013c581800d15de018c57a8ae10b3a045c01dc6e5159500c60278b03001a01d4096806315ea004c204867f007601f4195813b006101f60278085160500ee0278b0300ea04b40318af50cfe004c4d285b312ea00ec1f1946680eb018c57a804f1606004c057807511aa01f203ac013015e01d4791407d801a2bbc00980af2862112c23a847702562b54ade856509be270c28b407580261672031c013015e018c2d9917900ee2a0a031c013015e1e243d6887315c2167470080670365013e00980af009e04b40318b0100ea01ee57a80e700cd01d6027812d077a01d4492806316022a0c00980af0f5e01a42fc8ae10b3a383c59f8213089628c4059832880eb004ca6c80ae80d3004c05784090f12066484d40638dc6013c096806300cf0ef4541406395ea004c057821b00be0d0400980af04361e242ce896b12a1017e00989b3015d013e00980af00ee013c58086e300a31a5c4ef404f9506004c05782f324d2208c447869722124a7401ec6d9040d00ce3718af4806305340f58199034900a63428160804f2e6c04f8b0a8037109409d40199da200643c4802680334fa400c8a17011a022c0ce81d51345006600c8a4b1f02009a00cc3c1137600c453a801b14ce0234048808b011e0efc1dc89d9140658bc440885b118a245c00c82ab18fe1bd200dc03114ea006c01480268063009c1e089bb011a022c04783b9140628fc440888310b6231441889b927ea299c525801918ee02ca014c08b011e2462013c01313b1006e1e089ba8033112c048808b011e26e45338b0708ee2902004c3b9061e002400c8005004e0f0400d4027ac9253843ae8237085619b48e6893c8037002400c86e70dc6001436e830f0ab61d542c2858d0b2e006c1398ed1040e33a4044801d1da254bc05583a7085645dc380839f09be0dbc1d081430189006e18780090dba006437186e70eaa16142c6801b04fa0f246748665085625a437f839f0ef602dc30e93a900c1006e00290f70dfe1a341728ce908550066768800900361b9c1e086010dba017c187803d006600c404a80290032009c049809901a21ea4031403d87d21f82018c30f0036002436e86e70782017c01e87a3024a211c30085b1049e00cc24e80cd009e13042c882f5065e3ab401895b50345013e4fc83c10b6225bc2e985d70dd61d2406580c901c60a4c2af804f00a2019c03193ef17ba07340c24063947257b43aa8062809f278c4b24033824a211c37383c10c021b7402f830f0266084401c84690f4616c42ea803312de053c02780cb052601a413386c280d3330437782d1021222f4258897a809f54bc13e8cc104a23f5424e40338e9214344988033035254bc9048cc105a2) (q (ReplayFast.packedGroup 6 0x247a042c01301c901ee00980e500260ddc7688ddb1a09012602486e31da234bc07a80491da2004c03d8bb6809303b402480bb1da231f2024c0f7002603e40ed80850092168c5db408581ee004c07c81db010a2dbc7a988e481f303dc042878903b603e46fe804881f3076c3c488e50f121ca403b8b1e81ef0214572801301e21e2409c915102b903d603b8b4a81e70cac15740ef877a2d2a076ced11a6d02167688d371da234a476880ed0026021444883bd03b629ac5a540ed817631f2074d657158e19fc2d88975147902ee76883c1077202ec69b8c4b01d21b8c69740e99696004c1178bb681772d2c0098bb71ea602ec4a580e9122234bc0928d350db2081c3ed83b9189503a64a8917f0436590492b820707ca312a05dc0131da2004405d917f1ea62542073ce4901bd03967688bb681c7054400140df8dce01fa068c9431a41033e62e8c5b0e163162062c59921bd02f61798b5a80ff3b4405e807e80331e248ef8018817b030c61e878b018a31ac05e849501ce1e243948cc5019e2ff419b922b01c9033e05e80c5092a0ef407c80c518d61eec00840c5877e2e3c1dc8c3d01870c6c0618e6a807b24cc48b87db007902f60098b8f0dc61c3405e8b3504361cdc061c139002102f61de890100262e3c371870d043613ca05cc79b1ce502de00983a4814303c49a380be810f1634a8a800d09e24ffc4e68cf7010d027609c80f08133314410d8b7080bf414c02f8c4f1d6d025e5d1864126de106c59740958f8a09241f740939da231e2041c46d00d900ee0098bab1c3200ec63c8083001e076c2ce814d03d61ca404a8d251e021b8c10d8d1681072b840068d0526de0f1c01d8c7900262eac70c859d03aa5254a8c8d25188e1b8c278922b1a2e34847fe8c0a8077004c5d5829d149a00ec95e8c0b0632024c20283cd040e370c68b89e10105024e0098bab00764af46058319255a1c1c9b783c7001a341490c8c47053a29346908cad28861c7c4408679122e081c8888929174633aa01dc79b053a2934049857301960c4c01d823f0396027201dc093053a34841dc8c47195a025c43f8881120a245c01d8d2101320f1c0098bab063629342b986790e3e1bd438386e72caa09243718caf19d6123c0e14099a74a440c38391b1040d025e0098bab0636510cb1783c70f96344a049c0131c3234944a5923d1222024c1dc8d210f36004c5d58c47063603543ed803d1a2d024e0098d2517560ee462381870436345c0098bab063638644a5923d0cfe1b945cf8caf0e0e024a04ac213175631e404a8d170dc63494179809918162cdc9a286e510de0f1c65787e526de025a04cc0951a2e08e4115879b042629340c3832b07e62dec0b394c0812b084c70c80952c82081a04ac6df15c231e470c8caf012a349404c8207243e550449c800e8133084c5d586e31a2e515c48588730b3a0d0204acc79175602545528707124a4ab404bcc6f001d025622f8c788127548c0074019803203d200ac0190029024667e8b3905023102047d4770021023680290030956378a045cbf703fe1abc2a68391172101a62b48751126601c4383885b042603da033d62b040d019610d8ffe8093019403380491a6e019403380490eca1b8465d404981160124373801300ee01a2045c08b092a1b5c2378d3081171b8436a846f196d01a65da8b491f7a34b2033c07700ca01a47688cbb0dca019a042cf53231d01d612290f480cf2d2c63e807500ce34bc0428ed5181d02160868b4b0e0e117a03ac067010a3b443728b4b1a5e312c10d831b00e9021665d804908de1b6465b406980ce182c372806500d234bc36f846f1a5501a60348ed1181e0c645a5821b00eb121c36f820680d3266c38383b900d22d2c625821b0636495c243886f040e245cb0d80bc80d33ef436f846f168d019e0098b87176e019c3c786df1761019e009941d176d01967688d3880c70a84152905680bf414c45e82a320b5013e37d8fa123a500ce3ca8de6802300c40198b0100be1a240278afd002602bc3c4918f124a00445dd8b028023018c27580111572017c0278afd00662c0400980af0f1224cc48b80632156081c3cc83fb27ca56f40c082e10a09018e0188aef00662c0402f8ad5009e004c0578789014224cc46293db00ee019202fc04f15fa004455c8013015e1e2402f8b0300ce0ee40318af50daa081c33c871507821cb4a7d4063809e2bf400980af00222ae41dc812d0f1212243d6885b10e62214126806280cf017c0278afd002602bc3c48b010652019c0bd8af480cf2c040278afd00622bbc0338013015e1e24097918f0f5a04cc2fd892510e604ac1a089bf04263974103405f80ce013c57e80111572004c057878907822a0c02f812f07721744096872d12a21e6c18d917f03f6059202fc01300222ae41e08af5015e2a0c0278fe515f9014622594a08063004455c80510062004c79180ae809f017c009804f042601a2027c075009e2bd4059844b002602bc0198b010f12019c3a1847702562b540328c8c80cf004c0578067025a0c6c0c4408392ce010203ec31b0f1225448bf8fb300e315a4059844b123a08b4a84404f80222ae4028807d1542013c5818033160201c439882a90f321f141e3808501062b52042c04f160601c43cc87310f8a0f1c1548625002602bcb148a6d276a09fc57384df268e) (ReplayFast.packedGroup 6 0x211c1e24095840e030c07b819304021bcca8f408b812a022c0618101016d02561e080b6811701dc009808b020e07340e583210dd608e400680f1014609a436e82070cf21b8c07b90390f361b9c10f807f0c9600c404a869903d9025600981cd0dba081c33c80950e0e06aca82408b80ee022c0518169001a06a40098011016a002401884170f95022e37180f701161e6c10d925710de21a448b923d06360352051c077037e1b8c07b82250636028c813811c814706fc11280130dc63da403b86dd040e00343a481650146069c0d487970636021c4ef918f0f5a589ca768877110a077c0ee81d306ca43e425d95d910c5059618d80131ed219e4140879b02c9089600986e31ed201dc11241bf80ee004c0e6816904ae06fa12cc31b0632058212bced502c1022e0458160844b072c0e681072cda074210fc7c30f8e1c1c40541c7a0ae3aa4150905c810f041c725811c801b021c2fc86e301ee004c00681ed00ee07bc10d801303ea383c0f6400d89e2003401880c309ca030c37180f70dce4ab40e3870719c9071e061807f0d22004c00692ad0bf200c43838077010e087c22e815783da086c0f74087a55a1cbc3cd90390b1a055c04341058a1a137c2728031136204120e1c56500fd06fe37180f6836306c48c981e8837b2e5406141a58dba081a061c0770386030c2fc81bc8187070c2fd807f034a030c0e38257037e0bcc2b6822484af06940098253179d070e0e18013179e2b746ed42538dc6094683680f6849f1b64103424d9da258d201eced1007903ee76880fa81eb3b4407a40f79da203da046ced10119092e768840c84933b4466840559da20152033ced100cd033e76880ce81333b4404c403b9da200ea048ced10121009e7688026830b3b440c240c19da20302123ced10bd9023e768808e80233b4400841b19da206c20d5ced103550176768805c81473b4405141999da2066203cced100f101067688040848b3b443c142079da2081a11fced113c108f6768868a84773b4434142399da24f7211bced1096108d676891f284633b44283422f9da21602116ced11c4908ae768964681a73b4406942299da22552113ced10915088676885b6843f3b4471842159da20daa107ced1112d082e768968e84133b4499842019da2276a0feced113a907ee7688c2e83f33b4464141f79da2325a0faced119d507ce7688c0283df3b4459c41ed9da22e6a0f4ced118e1079e7688d0083c33b4467941d19da22dfa0e6ced116e1072e7688b6883933b445d541c79da2324a0e1ced11a4106fe7688d5c837b3b446a141bb9da22faa0dbced1181506d67688b4283673b445ae41a99da22d3a0d3ced1165106967688b5883473b445af41939da226f20c8ced11a8d06367688c1283133b446b041879da2340a0c0ced118b905ee7688d4882eb3b44612416f9da2349a0b5ced1188105a67688b2082c73b4462d41619da22f820aaced1188d053e7688a0482873b445ea411d9da22c5a08aced11845041e7688b0a81cb3b4469240d1939e04e4ac040c582720f5a061ced10772316400980c3179d02d676887dd0021029622a80a481173b4418c902701ed01ce7688013061e01bc183808b00e603dc10d8e0f01a1022e7688b5d16b21c2c5af40739da20c3c36c889680df3b445ea80e50205012e76890a1020e3d62007c6e50db23b44092838f061e0c043d18639112e07fc025838f04c209b400780b480973b4424580c4801f098413c82770db211c403f804b060e3b4418686d90dc611dc0098e190896003c692806f1f8600c2037ced10dc61b641258419274a18441dc8e28801f3b44103847100fe11dc225806f1686003c01d849b1a4d01be76882ed1f8640ac018892504961d3c08a93a50c22225a025c6e300de129c0258ed100e6004c0a68001094e081c2ce86011ea21b242c786ad0d421a6c7ac827d01164ebc543820a80e73b44009814d0b3a3cfa025d451009653a4293852b0d4211ec13e811d2951012ea288073224e08cc025411588324e22074c46b00d901be23b84e92cd21b8c03b85f91c8e1e8c253801309ce1b1c07494c91662014c60b811504fa01bc296413f8c9600c209ac32b0f0104be56d8030825b5974018412ba86200c2093cf972855048e26f811b8c3600c208bc4b50061045629787df19810446659807e821b114c03f4107995a05049ee4105989250c201ecbcf16162dc401e810281f7311c7918baa81ef00440098bc50272041464481d501f600440098bc5027203da082c01300222f1409c8013178a0ee407b41018f36476408a823f0ad503ee57f81a10ebe0ef45a940f9907e00c207bcf2318a103d60098bc481df0034018408d97aa0c6c62e4055979e2f149ee8ddc802f139c23b966900fe09c411c823304561b64598815b002e532409084f71982023402a85f90dde3be40ca897a81db2c4c1a740e58e162f3a05dc45501bd019e383870f00cd01ee2b3807e80934a6c03f403180f6012476880308153115c03f40858436315a03dc0771da201ec69780bb18fa075404281391696086c1a0886f10d6241c448945714d6081c36e8d3680f702ec7688c7d03aa021409c86e31a6e01ec109834110d622445358233169501ee05d8ed118fa0754042813900f6004c0548cef1e462bfc62581a1013e03ba054c4e708ee02a4a1180b300ee)))) (q (q (ReplayFast.packedGroup 6 0x41c1188086837f11d4622419b83da41b40f741358f4604d2089c005039504064a887ad231220cc2fc81c907421724839819b0b4a06fa070c03103a201dc100811301c204040e295490afe074c4a59109033a072c0e085f9074205343358f0a83a715fc1008ba2815f02bc0f641c580ee03844a0819f804e17e402041018ab6041c371858d0b2603dc0f6802701e63a4c4648833008a0682070c03103a201dc089819f0cda00440f1954904020714081841b26de050c080894b063a442456b80e1084a385c8588735040d0406008814300de471c3b48e59020102ee03780ba838b19b42128008809f072c02781cc833f17e401381ed0392067c2fe810c833f01041d0814d1dd6213c7864113839e19b408986e301ee01dc0cf802703da156c2c980f32881044e03b819f03da00c40e881130286073c08381031296442470b82071cae512c2fc81ed039208ac08681af8dae03da0cfc0770062074408981cf04025524806866d0ab615fc499894b0fca44240ce81cb0382067c1768fee833f1d4c081419d82861e543da81db149e04b61dc81cc8227073c10080af03da19b42bf8ba2815f54cc0e58107013e013c60481cc809f03bc0be95ef110620c40cf80458bf20e82018c0af0062074c081403180ee00c401381ed020e07f400686e3028603dc84886311266224441988c5015e06740d0919302f2044c1e381af079e0f4c1ea81cd0396347c20a827f05e235943738045042e03cc58384df09c204b2018c031038a05e40ef8103001a40343718143039e03dc848895111222574482804f03960f4c79a84130e0e0bb492c404f801a40340e786e301ee050c2c68411082a4e841e382ed039a347c92c86dd040e013c35f852683bf00c403b8107043a463c44881df043f1c1c84e87c8843b01dc08382f30e92071401881430f5a22640ef806f00ce09fc4db819514d5077e3a8855b27f229aa0edc14302061c1c037870f040e052c9da41c5838a040c0e980af83aa02ba0e9c077231e22445358106838b00c42048077201a16340e787ad1066067404d8c390a56112c26f83c5004a3abc080c5f9039100c607881db038a073401881d3231e23dc0ef815f001a050ca1e80250202046a012c14b0049077e07880770e52041a0e9c0f100ee041c4e881ec838f052c096403182f2071c0808030838f01dc08380f103b6463c44881c714d6040a0e3c1db231e23dc006943d0285071607881db00ee041c8c787ad112220cc0e293a1028507161ca80f103b6003400a810303da4ff41798401072e2d8a0dfc179006101fe246807e836312a403f41ab895601fa0c5c4ad00fd060e257807e82df15b403f40318c3a00c20b2c6210061052e27e8030826f18ec01841018b7200c2027c553009d03d60068dd881ab19fc5be40bd8cfe0cb2004c013001100b6078802d01731894314812e805b17ec03f810301e200b40a5824e805b040c07885fb00fe15b407a4015805a02f407880b9002a2c3401840b981aa386200ac10301e2005405c807e802b081c05285fb0392254448280bd01e2515cadc821d042e11442fd81c90b4e073449a88dd1296461430186eb0a1a07f483981ab1cbe04dc9e686271f260052016c6df00fe1e6408180f101ce38647394029839a252c8c2910900520fe40184029853a00a4103840f1dad00a627e868500523b3c00e802d041a28a207acf69237d039e07880bd01ab17ec03f810301aa11dc33f80b3065a005a06acf69196a004205ec103039a030c06a87070e1201bc103879901ce266c3e281cb078e0c84a21923d017a252a073c0d50206030c384820701e207440738e190e51039e08181d105e617ec03f856d017a511206ac29d0472030c08181cd017603c450f80f701aa38644a589350cb648f448888fb040e008c36b862512b201fa06ac5fb00fe15b4a84874d0ec20c9c49240bb8286030c0e68183039608e406181cd0176030c11c86d901a9037e2b481ec817b1b647b440bb8dd601bc0a18103040e07fc3c9865b1b1e02f41c781d0816f1e240138d72814b1b9407b40a38896512204ad17901ed018e0e380631d660a7c75d406380c618b2045c16f036e0f640aa406583da0e140f740479c3224ca006c0a3011602540238065014a02dc00680de816f1b8c07a40a5802607b2006c013001a019407880a30116025402381a500ee009c05240658dc601dc051808b012a011c07b81a50ce2039c0f7806503e502d60b6818c812b1b8c36e86e700fe081c07b809500263da405b80bb0f820034051808b07ea0fdc1e38077016a39240d885910eba28ac1888aa6812b028c03b86dd0026537c04a40bb8dc602ec22580f7037a1e6c13a40bba62a004c051808b0e46009438387230eaa030c00680b7078e00c400980b50dc6149c7b480f7036202ec22e40f388aa01fa05bd3f10c461e6c05b807701461f143aa87070062004c36e80f3062e04043718207018603dc7b4900708f225448f1805d089645fc26f84e5222e149c21a81ec82031b8c061807700261b7407b847923c6112c26f86e70a4e0882079c0a301161f144c988b681ab287c07b40b78c461b8c051808b038a062c19986dd0ca502d605183b90115028e0518013071e002400840a380ee1e7400983c507e60cac7d180a304ca178c1c540a38f3a028c1f987cb01e5028e03b8013071a) (q (ReplayFast.packedGroup 6 0x72c1ec819c812f041c1ca8015012e00040e84097820e0e5400a86410f0a040c10f8f748057041c1ca80150056189407a8e190f361f1c1e380e08057093c0838395002a040c07a8e19012e030c11c802a812f03bc02d8e19020e080407d84df28321c1c7ba809703a103ee88d80ee81eb041c1ca85f90029029606f81c92042029206fc1c9021a2d42038c93300e223141098b15028e359206acdad01ed02a605480f081a3004400680131d0607440548f28819f04347e140b18f0e02c2045c6d9011502be0fc8a6b032102ae8bc81028153037c081402d877e00b40a1408d83da055c19d408b94b6081a044d00f002101a603480f680df06a41c280f080b7169c02d4061844e511202dc03b0369013e36c820e8097079c0f081f30966061a022c599044e071486d403f83662d94081403389ca030a000c3b9000201dc0208033007e0f1c02580450411012e022838f077210ac0e78072807f0ee400dc03f0066006c0088045009600241c7820880971e24009804513660cf492d876b011a033c8e3403f8066006c0208077007e004402280ef077254cc030886f10d221c448b923d11ba012c1e384f502d217e4745803a8097030c3e488350e0e081c33c90a501221bc2019c041003601dc01f8013009600340578033078e032c0668a928097004c03b8107003600fc008804f0026050c37180091ed20e3c070808b0395010600d80c300ee004400980410096041c0a1805b0dc600240d280f703be04b202dc107009f0ee405d404b8082006c06180770096013c037404b8082006c0098077002201141c780090096083c0ff805b1eb101be022817500de081c39b86d900b901be08e80450cf21c540374041807e552400d80c3002601dc022800d2a6600cc020811d022a547c1cd82070cf21c24037c7cd07720582020c013007e01dc00d9549006654cc077800d0186004402289c110de21a4438891710620ee4134839b040e19e433a8041039e03448db86092156058a020c03f00ee006caa49533077209a41cd80f50cd900cea9980ef001a030c10081070396040c1cd82070cf21c245f1812c8037004c01f80050082386c00d808903960f341dc81cd028601bc0ed81c702f200ca044c005011101060028077008a01042ad894101521e24055811d03e61cdca258213150a0172055c0771282013c054c0770026067a020c5f900ee00fc336884f039e001400980451c320104080823f03e2047404f81f2803700fc008800900364032045c3d9025902160a181cb07b2073201fc03f071e021400981cb0113011473583b904b102163208013026e0ee4027806f8286073452785f91c31013e0228e4a807f00040088009007e013c1e0842b03ca19a41dc860d0aa219040378085026e01141048005014d0216306801f08762f9a037c013020e050c0e680bb0bf200140a58e19149e072a030c2590679013e3208013078e1894022804f028617e470c81c9092648d2027c625008a0ee41e38088807f1894000803f019603240f283c108560ee41e380110012004c022806107da0824013804e80c30f1c00980450112101c0838005017500fe0008011001218940098061078e0214100893d007e004c0a180770156009c6b88ec7246a01bc3ca8112810b000403083c70c4a01141e0808507720226791908b030102163228a9a80c3004c02283c1085602ac0e783b900e60182040c18902d101ce57f8f2302d22ebc0b54061804e35c4770404b808a392c0228f230f12254439b917f0db203dc02e8e6d07ca05a2000c0110002035402585f900c20c1c1878013008a0f9400286d90102030c03980bb01ee19cc3e6821b02aa20f40b54061802617e4183804b061a0184055808480c3000400985f900960c1c008804500c207cc0db81530e6e043436b805c80c301141dc900f01f5012e06a8001008a05340f185f90bfa190c3368277029e1e7c180830d060e0c3c009801107721064b3b8f4d0116012c342822500c21c0c1c886d91e9e02a407b40619b6657fc00e85dd01120182112c6850f3e1bfc49685db2bfd012e183830f002653c4a2f80730095053e12a851a829b00041808013008a053c1cc822513d619b421480130bf217f4251814d1eaa3d440c582791b750896009814f0449082612c8e6a829f011410083b91e46053a0c4c09f02d5000600080d588324dba042c027008102060da81071eba05a2000c5f90001011e86881ab21b10006040820706020c3c0098045008e001433f80d50cbe053413b90f700021b9413c82d71b763d440c586ad1eaa1abc7ac4047861e083c0ff83070186081c0238189010a25741048fc50345082610380c30cf20c3c10780450f9a0ee40b18ed7030102160618679060e0c3c176804510d6244c92d86f1010a1e4c3d9895f0fca1d3c1dc816283131894104895d124a0c3c1768013008a1d3c0c494b5029a0f1c13b8e3e84135364023408587720822023c30f05da004c12287e50bf2011a040c307061e0bb400985f9040e3da4022808129c60912040c0f7010202140d1408181ee0e140da8081036509160a18af3020506960098079034901160098044844b18fc1cc421d820601ec0f642178012004209cc13903d907f607b8f69033601eca2541df8ce6002c1c781ca83a73b1485b82a520c9071686e86072011070612281a2810f) (ReplayFast.packedGroup 6 0x17e472386e3044e166400e85b10bae1a8434d8011004204ec03b80172ade450413c81d3206a06a40ee81a68043008421285fb0016007401085b10bae17e472386e30b32089c34d827b002206b46bb930502520b6406493c10b99008600580110b62175c34d86a10bf617e472386e3044e166400e80172ade450413c90350782074c11b40179eaa0da4717930502e604a44ff400b8dc6002c8b6802508ee17ec2d8869d04e63364017814504e2005c58c8bb9040e07fc107825d004100be0058059008500860238020804b002c350800b004a3f648b681330bf600742fc8599044e00e41df83e3005e110c6ea80bd04e202ba017c3b9005d0096119800b8dc600942fd803515d211dc2fc8e5d284603a40598011040e19bc3ba94c90186297c312800b28de227401b84df0171002e00e85fb08ee17e4a64803d0186081c09991390a9603fc29683c1014e3c6407c83b9041e021c00587cd049500f609d81eb033240c481981b1035600e48288df4806b17e401a85fb003a16641138039827607ac0cc9034806b00041dc85d5016617ec00e82270b320efc099802f00ee5872017c3c1016e082401e4025803a009408f8d77262647bc1dd80db0422052423e80b3287e0eda012c11f003a16c403b8083004a11dc0598d7723de4db48e780dd26ca14b2012c083004a047c2fd801d1aee47bc9b680dd0bf2045c03586e30089009636c8013023e020c03b801d25e217ec41292751aee47bc9b6961d0422036c06e85f91faa045c37182930cbe029c06185fb003a089c3a093a50d9a0414025401f88e603da005c0c30396041c0a181cd00f2002a00ec025003a11dc23a80350022007c3d1807700020e3c03783b9005e06fc113909f047a0afc142401d803a007c00987a30b620e3c02685d700720974363404d804a007401a8011003e01bc36c806d071e004c2d885d7029200e40b384e91442099c1f6841b0706083c0b84035803e0494012402f96da083414c401d804a1b94012801f005e049400e402f8772007a00ec077005e030c2fc802508fa007400f8299006a0164029804d1bae3974296857d071e081c26f830d0212215c02f83c707da1f8c0d1404d8bf201dc0128053009a007414c847d003e1664113838f015e427c7cb8aa9012100d60568024805f1b8c012401f804a004c03b802f0bf20314026805900a602ac00f855b28de03ea00fc19903d61b8c23e80b3006a007c34885c3012e14346eb8e5d2cb614b42be82070a8e032c08584e30e82018c03f80c108ca06ac4508df31b3a37b43fd8458818340a48228e9f110e0302031d04900c6030204bc599016e1eb444c8096818b009401780ad88fa0862017c02500ee004c055802f0bf2391c0f58199015a1b8c0088599044e3c4c05b8139013a42f410a402f804a1b6403b8043018a02b40cb85f9033207ac0128ac70242059c01780ab002616c406a816501c2177c9be80f501f71b8c11340f5a09a412c3038ff281c306640f58ead0c4a1b8c2cc8227016e4104367824681ab16c41a88126818b010c0cb802502420044055807702b61b6426f8025158e030c2fc802f0026081ca648ead0c4a02e62a88b45014e03e40a1967502f502be8678e2f03564352055c6e5004b004c012409583523c14078405581aa081a012c055004a025409980770bf217ec0088f6901ee16c401f80ab22f2075c07840ab92a224d48bf881d11f605740bb81830cc5015603b8095004a01542fc85fb01ee16c401f91790206039c0fe406f871e002202ac0950bf217ec008802500ee03dc09985b1007e42448bc8055103623dc078866303ae060c0bb403f8266041c7918168804b17e403b85b1026a19bc7b480f7012a04cc01285fb0156081c1dc803f033201bc0b7897281570cac22183e50186004403b8f6901ee06648c78b95103622440bb8183012f25cc05781a8804b17ec7b485b1012e009400840978b6204d43378f6901ee025404b819702fe01dc0d4801101ee03cc0f784850372026c2ad852e812f03dc2d89174812b01dc2d885f90bf6175c04b80f71ed2004422580ab00aa04d4337802504364c22012c00d01e2050c0eb8f7112e6189431481c3023600940f6405581ee00347b480e1012a050c84881d71ee2031447b943d0c4a02e408d84df00a9038607b80f1127e02fa062c00d1ed202540a181ed038624cc8df88c50c4a18a40918516815701dc04b800d034617e408381a9032616c42eb844b0bf608dc05581c303de08a42da85b10982004451e832f02f2031407e812f1066189447f865c815701dc2fc81a901ee1e1411b8972812f025c2fc807701ee16c42fd85d70026112c05581a902de033608380110462198ca1a88f8815716c42eb844b0bf617e400880f7012e004c03b80ab01e205bc06681350cde1a4c8658662819b03dc3c281cd000a07b4a208a81054a4552055c5b10129025e03b80f70b6206cc00980aa805b03bc0c7867f0166032c06682b514721c0c6d985bd1ba100a600281ed0f0a040c083909112a224944828029040e3cac5d48dad01e207242ff80f2805300140f68103020e42444928785129624441798029168203c2014c0ef080a543c0614005812e1e1408181070286001439081d0800b041c1ca80bb02861e14081800501e200b401481c8800b0e543c2918f12ba041c05d8143000a))) (q (q (ReplayFast.packedGroup 6 0x340818789126a23ec4a89189000e03440724019801e0034009801903ce040c0c880ef000e03942fe8021021a076200cc01b01860094077802901ee006400981ed005a003a014c00f002600a40f6802d9e46001c00b40298186093c07784e5001e1c24855891712661d8c0984025802603c400d80c3001a00945ca800701a500963c480f70db2081c38486e50049009e006801300520742012c2272a11006e03b800f072a004c012802d0636006c0d4802701ee370c10d820724ae1e6439886852c3621a43e2923d078e028413f870505c2573a013c025005a006c00381a903c2027c126802680373a640078395003500b6009800101e10096012800f002600340e8802901ee041c17986e5043a51140038e18804b003c18d8025035207e401680f70436370c03a83e7040d00b60d482f30f1200343728060804b00bc012803103d10096017803305e6595c3c4800f072a277cb1382130dca009401681f2806707bc018d22109121f943a686e500f500be007831b002603dc20282071b8601946d6898701e617fc0da400f80ee000c00740278f36004c33f896701c5003e03b800d0026058c0b581cd02d21e240078027017e03ac463825100e200cc58a4027801e05ac03b81690026073400681630102009c4e185ff00f63a4c28c844b01e6137c27280f701864d2c0598b612831009e03b8081001e05ac00981cd001a058c0aa920700b6009c03d810d1bde172a013c077002605540e681691c1e1b9404c402585e60122007c013039a1e2403b816b001a03bc0b18169017e158c2258a0f03f60094125873700e60e3c1f68099039e003c2154025826604ac9034021827a004200fc1af040d00662728f8e802b116c4c3891d1566081a005c077000500263c4895122fe0cfc10980a30165000e0018009066e001c005822f04a6088a005c00700120ee40058003001200540fb84ff00210056371801e8007002419b8007002a000c01d83a11bb5000e0048337004200940048737002a006419587a300120cdc00382130436043c07b96570cfe02cc0a88a49089611ec02b8b3f047e000a012c0150e92002419b8789018625448bf80211cda03dc02787890e6e463c4928b4d0745008600383a0803300241dc8021004a04740d18019034d00960108009066e001c01288df1c9605d2012c009077200940138007036e380407b40278f1224cc3f2808b037500963c4833712a245fc003801904162702010c00907721e240108025023a063439481ba804b00243c48007004a002418c8007048200ea012c22f1db100869b783c70f12008408e949503750086077936f078e1e240038021292a06d411781188043001c0448092803b04bc0a586250ca1005e0a081f4802b001c004822f0017376c0da400980260ee400381071c3207440188009001a1904081872901e100260038e1903a200c431281c9020e050c4a887ad2056462444c883310ba23dc4ae8d8103960024081872905e6525453580f1078e04dc0ac8179032a031c68f4009800e38640188625039200441d081d51cc60684078809b004e30e40288136800f01dc2fc800904e2001a004c00b000e004c00a8011001216c413980ed079607ac2f4808e802b004c003800b0b62174c1028203001617ecb3886e8800f01dc2fd8015000e004c00b8001003a06cc0b781a8803b002c00985fb002a001c00b800104a203c40b78102802f01dc00e800b002e03dc00380150bf617e409d802f03d606640b782352029005e00380150ab617ec22581830bf2089c65f801d0276002c10c85f90bf6139c0f58199007a08443748df50bca1adc4064007804200040068013001600841e080150ab603dc00e8025002e0ee468d84250e0e09ec36e8207000e00d406b803700221e148e38248806b0ee41e0800d001617ec00e841709ce0f4401a80371bda062c80c40359bee062c81d4025842e00860098015003a04ec2fc81eb0332405403b800b01ee007436e82070ce217ec2d8805d0042055c2738025092e175a012c8ef299200f2010c0f3038603c40b681a8802b004c0108025002a007409d800b01ee17ec2fc80770dfa06640229014804300940108015001603dc00e858d03d604ec0cc901500ee0112012c025043204cc2fc800b002203dc1e083b9007e424423988f70085009601080410896002c00e83c101ee01148aa4021802a17ec2fc8599002f002c03b80f70bf60084079819a802b0094009800b003a00d400b8041002a00e403b800b01ee0074022c0110f0a24d404388fb0436010e33180f0807303dc1dc841720d62ab40424015804a004c27385fb003a005c01a800b01ee003403b8043274a0ee400a82650dd20f4406c89c90071010e01a8417002d00e60619059047209642c3403780ba03dc0e0821b01320f640a14017802e0094009803520ca010401b8077001603dc008803f0012086c0734015801603dc00e85f900ee00540434017801603dc2d885d7089606f47aa8035002617ec00b956f04f20f040e98184802f00442fd801d002e085c19c4037877200d600e85f900710056006821b002900960098024805f03c405a81a8804b002c03b80f70bf617e401a802f01e60092017c011012a0334782802f03d900d60088139013a0614079802f9d262304331402582ae0ffc0f640218dba0152005c5fb0016) (ReplayFast.packedGroup 4 0x3608880f6801300541e08013000e386400c800d0012040c0f689330fca003c2aa9314801f004c00381c9001e189409f817d02b100260078013000e386400b84891296245c91e80090186006c3ed8281040e321409f80228037003c0038f250369002600780070636002412081b48013003c00380131c3225448bf831b00760504636821b001203da00bc00d000e08b4791800e802b001c00a8025001e0c6c0098e1912a245fc00b86e501ee01dc0464015802a00ec03b81b4802b003c0098e1900320094010801b0ad2005c4998917118a007c00a80c2803f408c272845b2156007a00ac07d002a03da010c00f004a004c70c894b247a0082012c013004a08ac07b86e5002d009600780190cae004c70c81d1001a02a40f68933118a006c48e84df004a408c0618077020e009c0344025802607b409f80a50b4a046a00bc0130032386400d801703da072406f80cf021a169409f81231239005e0098e190032195c00d800d044e005c0618025005a024c70c861e805b25448c4810d0b51009670c81f5005224cc3f28243049d005e007831b004a005c735402981ee088465540258032006c007807d003200340098e190036088448e8ab30dd1006e009800f001a040c3c4894b247a006c010c79b01f204fc0bc8a59078e1f1a00dc0190026)) (q (ReplayFast.packedGroup 3 0x1b7c014400b80ee004c00081cd020e00343a480bb02863864007812503961e541ec894b238e48f461f80668003003c000801700160f040b44001853a000c00080171c1e0552000c017000202fc0aa80eb106200540b591ab03ae004200ac01702aa000405f92070f12003400c8181231e257419b8099053a1b940b786d90162124c00e801480330cdc00b8099000202fc00681550f121e6c372816f207e1894b1087c2800300040074017866e0e847914015801a1d24103820f1ce208ea006c0150dc6003400783c1002603dc0e4906d0369003600a86e70dc6003200ac00f0772057c0b18f2501c9003e009800b0749) (ReplayFast.packedGroup 1 0x1c03b8001001a1d24009800b0012001400181cc800b00ac00280f68017004c03b800300160004006874901ee01dc00181cd039200141158dad040e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43149 : (runProg 6 (evenMask 217) (s43149,get4 s43149 0) p43149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h14 h28 h30 h46 h54 h61 h64 h76 h84 h94 h107 h108 h116 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s43149 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,(R Z7353 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R Z4414 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1602,Z5460,Z1602,Z1602⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z6790,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩⟩,⟨⟨(R Z166 u20 20),Z3594,(R Z7591 u28 28),(R Z166 u20 20)⟩,⟨Z1032,(R Z4780 u76 76),Z1032,Z1032⟩,⟨Z1760,Z5634,Z1760,Z1760⟩,⟨(R u121 Z2541 121),Z6914,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3775,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1213 84),(R (R Z4901 u76 76) u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1914,(R Z5750 u124 124),Z1914,Z1914⟩,⟨(R (R Z2769 u118 118) u125 125),Z7068,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z618,(R Z3998 u76 76),Z618,Z618⟩,⟨Z1388,Z5351,Z1388,Z1388⟩,⟨Z2059,Z6321,Z2059,Z2059⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7181,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3439,Z7416,(R u65 Z25 65)⟩,⟨(R Z885 u20 20),Z4473,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1640,(R Z5504 u124 124),Z1640,Z1640⟩,⟨(R (R Z2346 u110 110) u125 125),Z6830,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨Z270,Z3635,(R Z7651 u28 28),Z270⟩,⟨Z1079,(R (R Z4811 u76 76) u124 124),Z1079,Z1079⟩,⟨(R u107 Z1805 107),Z5660,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2602 116),Z6939,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u65 Z418 65),Z3825,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R Z5233 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1954,(R Z5784 u124 124),Z1954,Z1954⟩,⟨Z2852,Z7087,Z2852,Z2852⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R (R Z4042 u76 76) u124 124),(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5375,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2081,Z6718,Z2081,Z2081⟩,⟨(R u121 Z3059 121),Z7210,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,Z7463,(R u1 Z41 1)⟩,⟨Z932,(R Z4547 u124 124),Z932,Z932⟩,⟨(R u65 Z1698 65),(R Z5540 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2433 107),Z6862,(R u107 Z2433 107),(R u107 Z2433 107)⟩⟩,⟨⟨(R u7 Z316 7),Z3672,(R Z7733 u28 28),(R u7 Z316 7)⟩,⟨Z1129,(R Z4841 u76 76),Z1129,Z1129⟩,⟨(R u116 Z1850 116),Z5688,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2647 116),(R Z6994 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u14 Z459 14),Z3862,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5273,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u7 Z1995 7),(R Z5845 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2874,(R Z7118 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z742 71),Z4260,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5403,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R u121 Z2128 121),Z6741,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3257,(R Z7249 u28 28),Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z88,Z3546,(R Z7523 u28 28),Z88⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4668 u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1734,Z5588,Z1734,Z1734⟩,⟨(R (R Z2479 u44 44) u64 64),Z6894,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z3733,Z7769,(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R (R Z4866 u76 76) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1873,Z5706,Z1873,Z1873⟩,⟨(R u116 Z2704 116),Z7046,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R Z518 u43 43),Z3885,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1361,Z5315,Z1361,Z1361⟩,⟨Z2036,(R Z5872 u124 124),Z2036,Z2036⟩,⟨(R u57 Z2935 57),Z7146,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z783,Z4320,Z783,Z783⟩,⟨Z1578,(R Z5429 u124 124),Z1578,Z1578⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6768,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3331,Z7280,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3388,(R Z7357 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),Z4422,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1606,Z5469,Z1606,Z1606⟩,⟨Z2313,Z6795,Z2313,Z2313⟩⟩,⟨⟨(R Z189 u76 76),Z3610,Z7597,(R Z189 u76 76)⟩,⟨Z1046,(R Z4787 u76 76),Z1046,Z1046⟩,⟨Z1764,(R Z5641 u124 124),Z1764,Z1764⟩,⟨(R u121 Z2548 121),Z6919,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z369 71),Z3782,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1221 84),Z5204,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1922,Z5768,Z1922,Z1922⟩,⟨Z2826,(R Z7072 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R Z646 u78 78),(R Z4012 u76 76),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1392,Z5357,Z1392,Z1392⟩,⟨Z2068,Z6497,Z2068,Z2068⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7189,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3451,Z7436,(R u65 Z29 65)⟩,⟨(R u84 Z892 84),Z4486,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1649,Z5511,Z1649,Z1649⟩,⟨Z2404,(R Z6840 u28 28),Z2404,Z2404⟩⟩,⟨⟨Z296,Z3645,Z7659,Z296⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4816 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1819,Z5667,Z1819,Z1819⟩,⟨Z2629,Z6952,Z2629,Z2629⟩⟩,⟨⟨(R u65 Z427 65),Z3830,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R Z5245 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z1973 u118 118),(R Z5821 u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2856,Z7095,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z713 7),(R Z4048 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u94 Z1478 94),Z5379,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u57 Z2091 57),Z6722,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7220,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,Z7473,(R u1 Z45 1)⟩,⟨(R Z941 u20 20),(R Z4582 u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1704 65),Z5550,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2438 107),Z6869,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u71 Z320 71),Z3679,(R Z7740 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R Z4846 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u116 Z1854 116),Z5694,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2655,Z7001,Z2655,Z2655⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z3868,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R u94 Z1320 94),Z5289,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u71 Z2010 71),(R Z5852 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2878,Z7123,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z749 71),Z4274,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1554,Z5408,Z1554,Z1554⟩,⟨(R (R Z2159 u44 44) u46 46),Z6747,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7254 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3563,Z7532,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1007 84),(R Z4688 u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1743,Z5593,Z1743,Z1743⟩,⟨Z2489,Z6900,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z337 7),Z3739,Z7777,(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z4883 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1885,Z5714,Z1885,Z1885⟩,⟨(R (R u116 Z2713 116) u124 124),Z7052,(R (R u116 Z2713 116) u124 124),(R (R u116 Z2713 116) u124 124)⟩⟩,⟨⟨(R u107 Z538 107),Z3915,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1369,(R Z5325 u124 124),Z1369,Z1369⟩,⟨Z2044,Z6009,Z2044,Z2044⟩,⟨(R u57 Z2940 57),Z7152,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z4350,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1584,Z5438,Z1584,Z1584⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6773,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3341,Z7296,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3424,Z7378,(R u1 Z16 1)⟩,⟨Z859,Z4450,Z859,Z859⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5490,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6806,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3615,Z7609,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1067,(R Z4793 u76 76),Z1067,Z1067⟩,⟨(R Z1787 u43 43),Z5646,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2560,Z6924,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z389 1),Z3801,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1227 84),Z5210,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1928,Z5774,Z1928,Z1928⟩,⟨Z2832,Z7076,Z2832,Z2832⟩⟩,⟨⟨Z651,(R Z4024 u76 76),Z651,Z651⟩,⟨(R u84 Z1431 84),Z5362,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2072,Z6581,Z2072,Z2072⟩,⟨(R u57 Z3022 57),Z7194,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3456,(R Z7445 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z902 84),Z4498,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1666 1),Z5522,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2415,(R Z6845 u28 28),Z2415,Z2415⟩⟩,⟨⟨(R u7 Z305 7),Z3654,(R Z7688 u28 28),(R u7 Z305 7)⟩,⟨Z1105,(R Z4828 u76 76),Z1105,Z1105⟩,⟨(R (R Z1839 u44 44) u52 52),Z5671,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2634 u52 52),(R Z6972 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z436,Z3837,Z436,Z436⟩,⟨(R u121 Z1279 121),Z5253,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1977,Z5829,Z1977,Z1977⟩,⟨Z2862,Z7100,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z720 7),Z4214,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1485,Z5392,Z1485,Z1485⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6732,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3231,(R Z7228 u28 28),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3521,Z7494,(R u65 Z65 65)⟩,⟨(R u84 Z948 84),Z4636,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1720,(R Z5575 u124 124),Z1720,Z1720⟩,⟨(R u107 Z2444 107),Z6886,(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨(R u71 Z325 71),Z3694,(R Z7747 u28 28),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z4852 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5698,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2659,Z7037,Z2659,Z2659⟩⟩,⟨⟨(R Z491 u78 78),Z3876,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u94 Z1331 94),Z5299,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u71 Z2018 71),(R Z5860 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7130 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u14 Z761 14),Z4286,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1559,Z5414,Z1559,Z1559⟩,⟨(R u108 Z2166 108),Z6751,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3319,Z7262,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3569,Z7570,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4704 u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1750,(R Z5606 u124 124),Z1750,Z1750⟩,⟨(R u57 Z2509 57),Z6904,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z341 7),Z3756,Z7809,(R u7 Z341 7)⟩,⟨Z1196,(R Z4888 u76 76),Z1196,Z1196⟩,⟨Z1895,Z5734,Z1895,Z1895⟩,⟨(R (R Z2741 u54 54) u61 61),Z7057,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z551,(R Z3982 u76 76),Z551,Z551⟩,⟨Z1375,(R Z5338 u124 124),Z1375,Z1375⟩,⟨Z2049,(R Z6061 u28 28),Z2049,Z2049⟩,⟨(R u57 Z2947 57),Z7158,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4370,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1589,Z5444,Z1589,Z1589⟩,⟨(R u107 Z2233 107),Z6781,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3355,Z7300,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3430,Z7404,(R u65 Z20 65)⟩,⟨Z881,(R Z4464 u124 124),Z881,Z881⟩,⟨(R u94 Z1634 94),(R Z5497 u124 124),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2339,Z6813,Z2339,Z2339⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3619,Z7636,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1074,(R (R Z4797 u76 76) u124 124),Z1074,Z1074⟩,⟨(R Z1791 u43 43),(R Z5652 u124 124),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6934,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u1 Z398 1),Z3809,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z5221,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5778,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2843,Z7082,Z2843,Z2843⟩⟩,⟨⟨(R u14 Z663 14),(R Z4034 u76 76),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1464,Z5369,Z1464,Z1464⟩,⟨Z2077,Z6714,Z2077,Z2077⟩,⟨(R u121 Z3055 121),Z7203,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3472,(R Z7452 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z906 84),(R Z4507 u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1689 65),Z5527,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2427 u43 43),Z6851,(R Z2427 u43 43),(R Z2427 u43 43)⟩⟩,⟨⟨(R u7 Z310 7),Z3663,Z7698,(R u7 Z310 7)⟩,⟨Z1114,(R (R Z4836 u76 76) u124 124),Z1114,Z1114⟩,⟨(R u108 Z1846 108),Z5683,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2643 116),Z6984,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u14 Z452 14),Z3858,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5266 u124 124),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u7 Z1987 7),(R Z5837 u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2866,Z7106,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z733 71),(R Z4246 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5397,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6737,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7240,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3528,Z7507,(R u65 Z69 65)⟩,⟨(R u84 Z997 84),Z4654,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1728,(R Z5582 u124 124),Z1728,Z1728⟩,⟨Z2463,Z6890,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z329 71),Z3710,(R Z7753 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R Z4862 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z1862 108),Z5702,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7041,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z499,Z3880,Z499,Z499⟩,⟨Z1353,(R Z5308 u124 124),Z1353,Z1353⟩,⟨(R u71 Z2023 71),(R Z5866 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2914,(R Z7136 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u14 Z772 14),(R Z4307 u124 124),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1566,Z5421,Z1566,Z1566⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6757,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3325,Z7271,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3575,Z7581,(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4722 u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1756,(R Z5615 u124 124),Z1756,Z1756⟩,⟨(R u57 Z2518 57),Z6909,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z361 71),Z3760,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1203 u20 20),(R (R Z4896 u76 76) u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1902,(R Z5741 u124 124),Z1902,Z1902⟩,⟨Z2758,Z7061,Z2758,Z2758⟩⟩,⟨⟨Z599,(R Z3990 u76 76),Z599,Z599⟩,⟨Z1384,Z5344,Z1384,Z1384⟩,⟨Z2054,Z6213,Z2054,Z2054⟩,⟨(R u121 Z2957 121),Z7166,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4396,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1597,Z5449,Z1597,Z1597⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6785,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3373,Z7313,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3384,(R Z7354 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R Z4415 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1603,(R Z5462 u124 124),Z1603,Z1603⟩,⟨Z2295,Z6792,Z2295,Z2295⟩⟩,⟨⟨(R u84 Z179 84),Z3595,(R Z7592 u28 28),(R u84 Z179 84)⟩,⟨Z1038,(R (R Z4782 u76 76) u124 124),Z1038,Z1038⟩,⟨Z1761,(R Z5636 u124 124),Z1761,Z1761⟩,⟨(R u121 Z2542 121),Z6916,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3776,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1215 84),(R (R Z4903 u76 76) u124 124),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1919,(R Z5752 u124 124),Z1919,Z1919⟩,⟨(R (R Z2770 u118 118) u125 125),Z7069,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z625,(R Z4002 u76 76),Z625,Z625⟩,⟨Z1389,Z5352,Z1389,Z1389⟩,⟨Z2061,(R Z6409 u28 28),Z2061,Z2061⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7183,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3443,Z7418,(R u65 Z26 65)⟩,⟨(R Z887 u20 20),Z4474,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u94 Z1643 94),(R Z5506 u124 124),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R Z2347 u125 125),Z6831,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z286,Z3641,Z7652,Z286⟩,⟨Z1082,(R Z4812 u76 76),Z1082,Z1082⟩,⟨(R u107 Z1808 107),(R Z5661 u124 124),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6940,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z421 65),Z3826,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),Z5234,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1957,Z5785,Z1957,Z1957⟩,⟨Z2853,Z7088,Z2853,Z2853⟩⟩,⟨⟨Z705,(R (R Z4043 u76 76) u124 124),Z705,Z705⟩,⟨(R u94 Z1474 94),Z5376,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2082,Z6719,Z2082,Z2082⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7212,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,Z7465,(R u1 Z42 1)⟩,⟨Z935,(R Z4548 u124 124),Z935,Z935⟩,⟨(R u65 Z1700 65),Z5543,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2434 107),Z6864,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R u7 Z317 7),Z3674,(R Z7734 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z4842 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1851,Z5689,Z1851,Z1851⟩,⟨(R u116 Z2649 116),(R Z6995 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z464,Z3863,Z464,Z464⟩,⟨(R u94 Z1315 94),(R Z5275 u124 124),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u7 Z1996 7),(R Z5848 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2875,Z7120,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z745 71),Z4262,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5404,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2136,Z6742,Z2136,Z2136⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7250 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3547,(R Z7524 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1004 84),Z4670,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1735,Z5590,Z1735,Z1735⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6895,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z334,Z3735,Z7770,Z334⟩,⟨(R u71 Z1171 71),(R Z4867 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1876,(R Z5707 u124 124),Z1876,Z1876⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7047,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R Z519 u43 43),Z3886,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1363 u28 28),Z5317,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2038,Z5957,Z2038,Z2038⟩,⟨(R u57 Z2936 57),Z7147,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z794,Z4322,Z794,Z794⟩,⟨Z1579,Z5431,Z1579,Z1579⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6769 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3333,Z7293,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3390,(R Z7359 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),Z4430,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1614,(R Z5471 u124 124),Z1614,Z1614⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6796 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3611,Z7598,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R Z4788 u76 76),Z1049,Z1049⟩,⟨Z1765,Z5642,Z1765,Z1765⟩,⟨(R u121 Z2550 121),Z6920,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z370 71),Z3783,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1222,(R Z5206 u124 124),Z1222,Z1222⟩,⟨Z1923,Z5769,Z1923,Z1923⟩,⟨Z2827,Z7073,Z2827,Z2827⟩⟩,⟨⟨(R Z647 u78 78),(R Z4018 u76 76),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1393,Z5358,Z1393,Z1393⟩,⟨Z2069,(R Z6533 u28 28),Z2069,Z2069⟩,⟨Z3018,Z7191,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3452,Z7437,(R u65 Z30 65)⟩,⟨(R u84 Z894 84),Z4489,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1657 u128 128),Z5515,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2405,(R Z6841 u28 28),Z2405,Z2405⟩⟩,⟨⟨(R Z297 u78 78),Z3647,Z7660,(R Z297 u78 78)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4824 u76 76) u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1822,Z5668,Z1822,Z1822⟩,⟨Z2630,(R Z6961 u28 28),Z2630,Z2630⟩⟩,⟨⟨(R u65 Z428 65),Z3832,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),Z5246,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5823,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2858,Z7096,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z714 7),Z4192,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u94 Z1479 94),(R Z5380 u124 124),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u57 Z2093 57),Z6724,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7222,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,Z7474,(R u65 Z62 65)⟩,⟨(R Z942 u20 20),(R Z4583 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1712,(R Z5564 u124 124),Z1712,Z1712⟩,⟨(R u107 Z2439 107),Z6877,(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨(R u71 Z321 71),Z3689,(R Z7741 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R (R Z4847 u76 76) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z1855 108),Z5695,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2656,Z7002,Z2656,Z2656⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z3873,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1322,(R Z5290 u124 124),Z1322,Z1322⟩,⟨(R u71 Z2012 71),(R Z5855 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2888,Z7127,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z751 71),Z4276,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1555,(R Z5410 u124 124),Z1555,Z1555⟩,⟨(R Z2161 u46 46),Z6748,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3263 u125 125),(R Z7256 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3564,Z7534,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1008 84),Z4694,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1744,(R Z5596 u124 124),Z1744,Z1744⟩,⟨(R u108 Z2498 108),Z6901,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u7 Z338 7),Z3750,Z7781,(R u7 Z338 7)⟩,⟨Z1177,(R Z4885 u76 76),Z1177,Z1177⟩,⟨Z1888,(R Z5715 u124 124),Z1888,Z1888⟩,⟨Z2719,Z7054,Z2719,Z2719⟩⟩,⟨⟨(R Z540 u76 76),Z3927,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1370,Z5328,Z1370,Z1370⟩,⟨Z2046,Z6029,Z2046,Z2046⟩,⟨(R u57 Z2941 57),Z7153,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z4362 u124 124),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1585,(R Z5441 u124 124),Z1585,Z1585⟩,⟨(R u107 Z2226 107),Z6774,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3351,(R Z7297 u28 28),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3425,Z7383,(R u1 Z17 1)⟩,⟨Z864,Z4458,Z864,Z864⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5492 u124 124),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2332,(R Z6808 u28 28),Z2332,Z2332⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3616,Z7612,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R Z4794 u76 76),Z1070,Z1070⟩,⟨Z1788,(R Z5648 u124 124),Z1788,Z1788⟩,⟨(R (R Z2581 u52 52) u54 54),Z6925,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨(R u1 Z392 1),Z3803,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1228,Z5212,Z1228,Z1228⟩,⟨Z1931,Z5775,Z1931,Z1931⟩,⟨Z2834,Z7077,Z2834,Z2834⟩⟩,⟨⟨(R u14 Z653 14),(R Z4026 u76 76),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R Z1443 u76 76) u124 124),Z5363,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨Z2073,Z6597,Z2073,Z2073⟩,⟨(R u57 Z3029 57),Z7195,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3458,(R Z7446 u28 28),(R u65 Z34 65)⟩,⟨(R u84 Z903 84),Z4504,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1672 1),Z5524,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2423 u43 43),(R Z6847 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R u7 Z306 7),Z3656,(R Z7689 u28 28),(R u7 Z306 7)⟩,⟨(R u94 Z1107 94),(R Z4830 u76 76),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5680,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2635 u52 52),Z6975,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z440,Z3839,Z440,Z440⟩,⟨(R u121 Z1280 121),Z5254,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1981 7),(R Z5830 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2863,Z7101,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z722 7),Z4230,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1487,Z5393,Z1487,Z1487⟩,⟨(R u121 Z2115 121),Z6733,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7230,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3522,(R Z7502 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z950 84),(R Z4642 u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1723,Z5576,Z1723,Z1723⟩,⟨(R u107 Z2446 107),Z6887,(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨(R u71 Z326 71),Z3696,(R Z7748 u28 28),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R Z4856 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z1859 108),Z5699,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2665,Z7038,Z2665,Z2665⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),Z3877,(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R Z1338 u122 122),(R Z5301 u124 124),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u71 Z2019 71),(R Z5862 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7131 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z768,Z4294,Z768,Z768⟩,⟨Z1560,(R Z5415 u124 124),Z1560,Z1560⟩,⟨Z2171,Z6753,Z2171,Z2171⟩,⟨Z3321,Z7265,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3570,Z7572,Z141⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4714 u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1751,Z5609,Z1751,Z1751⟩,⟨(R u57 Z2512 57),Z6905,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z342 7),Z3757,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1197,(R Z4890 u76 76),Z1197,Z1197⟩,⟨Z1897,(R Z5736 u124 124),Z1897,Z1897⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7058 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z557,(R Z3984 u76 76),Z557,Z557⟩,⟨Z1378,Z5339,Z1378,Z1378⟩,⟨Z2050,Z6081,Z2050,Z2050⟩,⟨(R (R u57 Z2948 57) u61 61),Z7160,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z811,Z4374,Z811,Z811⟩,⟨Z1592,Z5446,Z1592,Z1592⟩,⟨(R u107 Z2234 107),Z6782,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3357,Z7302,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3433,Z7406,(R u65 Z21 65)⟩,⟨Z882,Z4466,Z882,Z882⟩,⟨(R u94 Z1635 94),Z5498,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6818,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨Z247,Z3620,(R Z7644 u28 28),Z247⟩,⟨Z1075,(R Z4798 u76 76),Z1075,Z1075⟩,⟨(R u107 Z1793 107),Z5655,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 Z2589 116),(R Z6936 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u1 Z401 1),Z3818,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1242 57),Z5222,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5779,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2848,Z7083,Z2848,Z2848⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R Z4036 u76 76),(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5371 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2078,Z6715,Z2078,Z2078⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7204,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,Z7454,(R u1 Z38 1)⟩,⟨Z909,(R Z4508 u124 124),Z909,Z909⟩,⟨(R u65 Z1692 65),Z5528,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2428 107),Z6855,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u7 Z312 7),Z3665,Z7707,(R u7 Z312 7)⟩,⟨(R u94 Z1116 94),(R Z4837 u76 76),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u116 Z1847 116),(R Z5685 u124 124),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2644 116),Z6985,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u14 Z453 14),Z3859,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5270,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u7 Z1990 7),Z5839,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2868,Z7107,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z736 71),(R Z4247 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5399,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6738 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3254,Z7241,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3531,(R Z7512 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z998 84),Z4659,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1729,(R Z5584 u124 124),Z1729,Z1729⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6891 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z3712,(R Z7754 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R Z4863 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u116 Z1863 116),(R Z5703 u124 124),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2698 116),Z7042,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z514,Z3881,Z514,Z514⟩,⟨Z1355,Z5309,Z1355,Z1355⟩,⟨Z2030,(R Z5868 u124 124),Z2030,Z2030⟩,⟨(R u116 Z2923 116),Z7138,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u14 Z774 14),(R Z4308 u124 124),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1571,Z5424,Z1571,Z1571⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6759,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3326,Z7272,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z163,Z3589,(R Z7588 u28 28),Z163⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4724 u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1757,Z5616,Z1757,Z1757⟩,⟨(R u57 Z2521 57),Z6910,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z362 71),Z3762,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1204 u20 20),(R Z4897 u76 76),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z1903,(R Z5745 u124 124),Z1903,Z1903⟩,⟨Z2761,Z7063,Z2761,Z2761⟩⟩,⟨⟨(R u14 Z603 14),(R Z3992 u76 76),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1385,Z5346,Z1385,Z1385⟩,⟨Z2055,Z6233,Z2055,Z2055⟩,⟨(R u121 Z2961 121),Z7173,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4402,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1598,Z5451,Z1598,Z1598⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6786,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3375,(R Z7322 u28 28),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3385,(R Z7355 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R Z4416 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1604,Z5467,Z1604,Z1604⟩,⟨Z2308,Z6793,Z2308,Z2308⟩⟩,⟨⟨(R u84 Z183 84),Z3596,(R Z7594 u28 28),(R u84 Z183 84)⟩,⟨Z1041,(R Z4785 u76 76),Z1041,Z1041⟩,⟨Z1762,Z5637,Z1762,Z1762⟩,⟨(R u121 Z2544 121),Z6917,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z367 71),Z3778,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1217,Z5196,Z1217,Z1217⟩,⟨Z1920,(R Z5766 u124 124),Z1920,Z1920⟩,⟨(R Z2771 u125 125),Z7070,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z641,(R Z4006 u76 76),Z641,Z641⟩,⟨Z1390,Z5353,Z1390,Z1390⟩,⟨Z2064,Z6457,Z2064,Z2064⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7185,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3445,(R Z7424 u28 28),(R u65 Z27 65)⟩,⟨(R Z888 u20 20),Z4475,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u94 Z1644 94),(R Z5508 u124 124),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2401,Z6832,Z2401,Z2401⟩⟩,⟨⟨(R Z294 u78 78),Z3642,Z7654,(R Z294 u78 78)⟩,⟨Z1088,(R Z4813 u76 76),Z1088,Z1088⟩,⟨Z1814,Z5664,Z1814,Z1814⟩,⟨Z2613,Z6941,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z422 65),Z3827,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),Z5237,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1963,(R Z5786 u124 124),Z1963,Z1963⟩,⟨Z2854,Z7090,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4044 u76 76) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u94 Z1475 94),Z5377,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2083,Z6720,Z2083,Z2083⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7217 u28 28),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,Z7467,(R u1 Z43 1)⟩,⟨(R Z938 u20 20),Z4562,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1701 65),Z5545,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2435,Z6866,Z2435,Z2435⟩⟩,⟨⟨(R u71 Z318 71),Z3675,(R Z7735 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z4843 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5691 u124 124),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2651,(R Z6996 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z476,Z3864,Z476,Z476⟩,⟨Z1317,Z5276,Z1317,Z1317⟩,⟨(R u7 Z1997 7),Z5849,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2876,Z7121,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z746 71),Z4266,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u94 (R Z1547 u78 78) 94),(R Z5406 u124 124),(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,⟨Z2145,Z6743,Z2145,Z2145⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7251 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3548,(R Z7526 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4686 u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1737,Z5591,Z1737,Z1737⟩,⟨(R u108 Z2485 108),Z6896,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u7 Z335 7),Z3737,Z7771,(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z4876 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1879,Z5711,Z1879,Z1879⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7048,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z531,(R Z3895 u76 76),Z531,Z531⟩,⟨(R Z1364 u28 28),Z5321,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2041,Z5969,Z2041,Z2041⟩,⟨(R u57 Z2937 57),Z7149,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z804,Z4330,Z804,Z804⟩,⟨Z1580,Z5433,Z1580,Z1580⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6771,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3335,Z7294,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3413,Z7370,(R u1 Z14 1)⟩,⟨(R u65 Z854 65),Z4438,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5472,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6798,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3613,Z7605,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1058,(R Z4789 u76 76),Z1058,Z1058⟩,⟨Z1768,Z5643,Z1768,Z1768⟩,⟨(R u121 Z2551 121),(R Z6922 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z386,Z3786,Z386,Z386⟩,⟨(R u84 Z1225 84),Z5208,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1924,(R Z5772 u124 124),Z1924,Z1924⟩,⟨Z2828,Z7074,Z2828,Z2828⟩⟩,⟨⟨(R Z649 u78 78),(R Z4020 u76 76),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u84 Z1422 84),Z5359,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2070,(R Z6549 u28 28),Z2070,Z2070⟩,⟨(R u57 Z3019 57),(R Z7192 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,Z7439,(R u65 Z31 65)⟩,⟨Z897,Z4491,Z897,Z897⟩,⟨Z1659,Z5516,Z1659,Z1659⟩,⟨Z2409,(R Z6842 u28 28),Z2409,Z2409⟩⟩,⟨⟨(R Z298 u78 78),Z3649,Z7666,(R Z298 u78 78)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4825 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1825,Z5669,Z1825,Z1825⟩,⟨Z2632,Z6964,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z430 65),Z3833,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),Z5248,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5825,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2859,(R Z7097 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z716 7),Z4196,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u94 Z1481 94),Z5381,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u57 Z2100 57),Z6725,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7224,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,Z7480,(R u65 Z63 65)⟩,⟨Z943,(R Z4584 u124 124),Z943,Z943⟩,⟨Z1715,(R Z5570 u124 124),Z1715,Z1715⟩,⟨(R u107 Z2440 107),Z6884,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u71 Z322 71),Z3690,(R Z7742 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z4848 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u116 Z1856 116),(R Z5696 u124 124),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2657,Z7017,Z2657,Z2657⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),Z3874,(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨(R u94 Z1325 94),Z5294,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u71 Z2013 71),(R Z5858 u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7128 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z754,Z4282,Z754,Z754⟩,⟨Z1556,Z5411,Z1556,Z1556⟩,⟨(R (R Z2162 u44 44) u46 46),Z6749,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3317,Z7257,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3566,Z7547,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4698,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1746,Z5597,Z1746,Z1746⟩,⟨(R (R Z2504 u110 110) u128 128),Z6902,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z3753,Z7790,(R u7 Z339 7)⟩,⟨Z1182,(R Z4886 u76 76),Z1182,Z1182⟩,⟨Z1893,Z5716,Z1893,Z1893⟩,⟨Z2735,Z7055,Z2735,Z2735⟩⟩,⟨⟨Z547,Z3947,Z547,Z547⟩,⟨Z1372,Z5330,Z1372,Z1372⟩,⟨Z2047,Z6041,Z2047,Z2047⟩,⟨(R u57 Z2945 57),Z7155,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z808 u78 78),(R Z4364 u124 124),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1586,Z5442,Z1586,Z1586⟩,⟨(R u107 Z2228 107),Z6779,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3352,Z7298,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3427,(R Z7401 u28 28),(R u1 Z18 1)⟩,⟨Z869,(R Z4462 u124 124),Z869,Z869⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5493,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2334,Z6810,Z2334,Z2334⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3617,Z7613,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,(R Z4795 u76 76),Z1072,Z1072⟩,⟨(R Z1789 u43 43),Z5649,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6927,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨(R u1 Z395 1),Z3805,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1232,Z5218,Z1232,Z1232⟩,⟨Z1937,Z5776,Z1937,Z1937⟩,⟨Z2836,Z7079,Z2836,Z2836⟩⟩,⟨⟨(R u14 Z654 14),(R Z4028 u76 76),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1447,Z5367,Z1447,Z1447⟩,⟨Z2074,Z6609,Z2074,Z2074⟩,⟨(R u57 Z3031 57),Z7197,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨Z35,Z3469,(R Z7448 u28 28),Z35⟩,⟨(R u84 Z904 84),(R Z4505 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u1 Z1674 1),Z5525,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2425,Z6848,Z2425,Z2425⟩⟩,⟨⟨(R u7 Z308 7),Z3658,(R Z7690 u28 28),(R u7 Z308 7)⟩,⟨Z1108,(R Z4832 u76 76),Z1108,Z1108⟩,⟨(R (R Z1844 u44 44) u52 52),Z5681,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2640 116),Z6976,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u14 Z446 14),Z3840,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1282,(R Z5256 u124 124),Z1282,Z1282⟩,⟨(R u7 Z1984 7),(R Z5833 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2864,Z7102,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z723 7),Z4234,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1490,Z5394,Z1490,Z1490⟩,⟨(R u121 Z2117 121),Z6734,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7232,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,Z7504,(R u65 Z67 65)⟩,⟨(R u84 Z952 84),(R Z4644 u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1724,(R Z5579 u124 124),Z1724,Z1724⟩,⟨Z2451,Z6888,Z2451,Z2451⟩⟩,⟨⟨(R u71 Z327 71),Z3707,(R Z7749 u28 28),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R (R Z4857 u76 76) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u116 Z1860 116),(R Z5700 u124 124),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2693 116),Z7039,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z493,Z3878,Z493,Z493⟩,⟨Z1341,Z5303,Z1341,Z1341⟩,⟨(R u71 Z2021 71),(R Z5864 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z2910 116),(R Z7132 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u14 Z770 14),(R Z4305 u124 124),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1562,(R Z5417 u124 124),Z1562,Z1562⟩,⟨(R u108 Z2177 108),(R Z6754 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3322,Z7267,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z156,Z3572,(R Z7578 u28 28),Z156⟩,⟨(R u84 Z1013 84),(R Z4715 u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1752,Z5611,Z1752,Z1752⟩,⟨(R u57 Z2515 57),Z6906,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z343 7),Z3758,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1198,(R (R Z4892 u76 76) u124 124),Z1198,Z1198⟩,⟨Z1899,Z5738,Z1899,Z1899⟩,⟨(R (R Z2744 u54 54) u61 61),Z7059,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z3986 u76 76),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1379,Z5340,Z1379,Z1379⟩,⟨Z2052,Z6141,Z2052,Z2052⟩,⟨(R u121 Z2955 121),Z7162,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4383,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1594,Z5447,Z1594,Z1594⟩,⟨(R u107 Z2235 107),(R Z6783 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3359,Z7308,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3434,(R Z7413 u28 28),(R u65 Z22 65)⟩,⟨Z883,Z4467,Z883,Z883⟩,⟨Z1637,(R Z5501 u124 124),Z1637,Z1637⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6819 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u14 Z265 14),Z3632,(R Z7645 u28 28),(R u14 Z265 14)⟩,⟨Z1076,(R Z4799 u76 76),Z1076,Z1076⟩,⟨(R u107 Z1799 107),Z5657,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u116 Z2590 116),Z6937,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u1 Z402 1),Z3823,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1244 57),Z5223,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5781 u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2849,Z7084,Z2849,Z2849⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R Z4038 u76 76),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5372,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2079,Z6716,Z2079,Z2079⟩,⟨(R u121 Z3057 121),Z7207,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,Z7456,(R u1 Z39 1)⟩,⟨Z915,Z4510,Z915,Z915⟩,⟨(R u65 Z1694 65),(R Z5530 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2430,Z6858,Z2430,Z2430⟩⟩,⟨⟨(R u7 Z314 7),Z3668,Z7709,(R u7 Z314 7)⟩,⟨(R u94 Z1119 94),(R Z4838 u76 76),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1848,Z5686,Z1848,Z1848⟩,⟨(R u116 Z2645 116),(R Z6992 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z456,Z3860,Z456,Z456⟩,⟨(R (R Z1311 u28 28) u30 30),Z5271,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u7 Z1992 7),(R Z5841 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2872,(R Z7108 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u71 Z739 71),(R Z4248 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5401 u124 124),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6739,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3255,Z7243,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3534,Z7515,(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4662,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1731,(R Z5586 u124 124),Z1731,Z1731⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6892,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z3713,(R Z7760 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z4864 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5704,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7043 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R Z515 u43 43),Z3882,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1358,(R Z5310 u124 124),Z1358,Z1358⟩,⟨Z2031,(R Z5869 u124 124),Z2031,Z2031⟩,⟨(R (R Z2928 u118 118) u128 128),Z7140,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z777,Z4310,Z777,Z777⟩,⟨Z1574,Z5425,Z1574,Z1574⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6761,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3327,Z7273,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3591,(R Z7589 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z1017 84),(R Z4730 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1758,(R Z5630 u124 124),Z1758,Z1758⟩,⟨(R u121 Z2535 121),Z6911,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3763,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1205 u20 20),(R (R Z4899 u76 76) u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1905,(R Z5748 u124 124),Z1905,Z1905⟩,⟨(R (R Z2766 u118 118) u125 125),Z7065,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u14 Z609 14),(R Z3994 u76 76),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1386,Z5348,Z1386,Z1386⟩,⟨Z2057,Z6245,Z2057,Z2057⟩,⟨(R u121 Z2962 121),(R Z7178 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z825 1),Z4408,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1600,(R Z5452 u124 124),Z1600,Z1600⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6787,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3378,Z7325,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3386,(R Z7356 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z4420,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1605,Z5468,Z1605,Z1605⟩,⟨Z2310,Z6794,Z2310,Z2310⟩⟩,⟨⟨(R u84 Z186 84),Z3609,(R Z7596 u28 28),(R u84 Z186 84)⟩,⟨Z1044,(R Z4786 u76 76),Z1044,Z1044⟩,⟨Z1763,Z5639,Z1763,Z1763⟩,⟨(R u121 Z2547 121),Z6918,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3780,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1219 84),Z5202,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1921,Z5767,Z1921,Z1921⟩,⟨Z2825,Z7071,Z2825,Z2825⟩⟩,⟨⟨Z644,(R Z4010 u76 76),Z644,Z644⟩,⟨Z1391,Z5355,Z1391,Z1391⟩,⟨Z2067,Z6489,Z2067,Z2067⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7188,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3446,Z7427,(R u65 Z28 65)⟩,⟨(R u84 Z891 84),Z4476,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u94 Z1646 94),Z5509,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2403,(R Z6839 u28 28),Z2403,Z2403⟩⟩,⟨⟨(R Z295 u78 78),Z3644,Z7655,(R Z295 u78 78)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4814 u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1818,Z5666,Z1818,Z1818⟩,⟨Z2625,(R Z6949 u28 28),Z2625,Z2625⟩⟩,⟨⟨(R u65 Z424 65),Z3829,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z5243,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5788 u124 124),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2855,Z7092,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z710 7),(R Z4046 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u94 Z1476 94),Z5378,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u57 Z2089 57),(R Z6721 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7219,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3503,Z7469,(R u1 Z44 1)⟩,⟨(R Z940 u20 20),Z4570,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1703 65),(R Z5549 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2437,Z6868,Z2437,Z2437⟩⟩,⟨⟨(R u71 Z319 71),Z3677,(R Z7736 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z4844 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z1853 108),Z5693,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2652,(R Z7000 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z486,Z3866,Z486,Z486⟩,⟨(R u94 Z1319 94),Z5287,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u71 Z2007 71),(R Z5850 u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2877,Z7122,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z748 71),Z4272,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,Z5407,Z1553,Z1553⟩,⟨(R (R Z2157 u44 44) u46 46),Z6745,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7252 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3550,Z7531,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4687 u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1738,Z5592,Z1738,Z1738⟩,⟨(R u108 Z2487 108),Z6898,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u7 Z336 7),Z3738,Z7775,(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R (R Z4881 u76 76) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1882,Z5712,Z1882,Z1882⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7050,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u107 Z535 107),Z3911,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1368,Z5323,Z1368,Z1368⟩,⟨Z2042,Z6001,Z2042,Z2042⟩,⟨(R u57 Z2939 57),Z7151,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z4342,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1583,Z5437,Z1583,Z1583⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6772,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3337,Z7295,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3422,Z7377,(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z4442,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5486 u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6801,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3614,Z7607,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1062,(R Z4791 u76 76),Z1062,Z1062⟩,⟨Z1771,(R Z5645 u124 124),Z1771,Z1771⟩,⟨Z2556,Z6923,Z2556,Z2556⟩⟩,⟨⟨Z387,Z3789,Z387,Z387⟩,⟨(R u84 Z1226 84),Z5209,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1925,Z5773,Z1925,Z1925⟩,⟨Z2830,Z7075,Z2830,Z2830⟩⟩,⟨⟨(R Z650 u78 78),(R Z4022 u76 76),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u84 Z1425 84),(R Z5361 u124 124),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2071,(R Z6565 u28 28),Z2071,Z2071⟩,⟨(R u57 Z3020 57),Z7193,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3455,(R Z7444 u28 28),(R u65 Z32 65)⟩,⟨(R u84 Z901 84),Z4494,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1663 1),(R Z5519 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2411,(R Z6843 u28 28),Z2411,Z2411⟩⟩,⟨⟨(R u7 Z304 7),Z3651,Z7681,(R u7 Z304 7)⟩,⟨Z1103,(R Z4826 u76 76),Z1103,Z1103⟩,⟨Z1831,(R Z5670 u124 124),Z1831,Z1831⟩,⟨Z2633,Z6965,Z2633,Z2633⟩⟩,⟨⟨(R u65 Z431 65),Z3835,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z5250,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5826 u124 124),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2860,Z7099,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z719 7),Z4205,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1484,Z5391,Z1484,Z1484⟩,⟨(R u57 Z2102 57),Z6731,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3211,Z7227,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3519,(R Z7491 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z945 84),Z4628,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1718,Z5571,Z1718,Z1718⟩,⟨Z2441,Z6885,Z2441,Z2441⟩⟩,⟨⟨(R u71 Z324 71),Z3691,(R Z7743 u28 28),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R Z4849 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1857,Z5697,Z1857,Z1857⟩,⟨Z2658,Z7022,Z2658,Z2658⟩⟩,⟨⟨(R Z490 u76 76),Z3875,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u94 Z1326 94),(R Z5296 u124 124),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u71 Z2016 71),Z5859,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7129 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z758,Z4284,Z758,Z758⟩,⟨Z1557,(R Z5413 u124 124),Z1557,Z1557⟩,⟨(R u108 Z2164 108),Z6750,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3318,Z7258,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3568,(R Z7568 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),(R Z4702 u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1749,Z5604,Z1749,Z1749⟩,⟨Z2507,Z6903,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z340 7),Z3754,Z7800,(R u7 Z340 7)⟩,⟨Z1191,(R (R Z4887 u76 76) u124 124),Z1191,Z1191⟩,⟨Z1894,(R Z5730 u124 124),Z1894,Z1894⟩,⟨(R (R Z2740 u54 54) u61 61),Z7056,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z548,Z3955,Z548,Z548⟩,⟨Z1373,Z5332,Z1373,Z1373⟩,⟨Z2048,Z6057,Z2048,Z2048⟩,⟨(R u57 Z2946 57),Z7157,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z809 u76 76),Z4368,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1588,Z5443,Z1588,Z1588⟩,⟨(R u107 Z2230 107),Z6780,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3353,Z7299,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3428,Z7402,(R u65 Z19 65)⟩,⟨Z871,(R Z4463 u124 124),Z871,Z871⟩,⟨(R u94 Z1633 94),Z5495,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2336,Z6811,Z2336,Z2336⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3618,(R Z7633 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1073,(R Z4796 u76 76),Z1073,Z1073⟩,⟨(R Z1790 u43 43),(R Z5650 u124 124),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2585 u54 54),Z6932,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u1 Z396 1),Z3806,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1235,(R Z5220 u124 124),Z1235,Z1235⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5777 u124 124),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2838,Z7081,Z2838,Z2838⟩⟩,⟨⟨(R u14 Z657 14),(R Z4030 u76 76),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1461,Z5368,Z1461,Z1461⟩,⟨Z2076,Z6713,Z2076,Z2076⟩,⟨(R u57 Z3033 57),Z7199,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3471,(R Z7450 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z905 84),(R Z4506 u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u1 Z1675 1),Z5526,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2426 u43 43),Z6849,(R Z2426 u43 43),(R Z2426 u43 43)⟩⟩,⟨⟨(R u7 Z309 7),Z3661,(R Z7692 u28 28),(R u7 Z309 7)⟩,⟨(R u94 Z1110 94),(R Z4834 u76 76),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1845,Z5682,Z1845,Z1845⟩,⟨(R u116 Z2642 116),(R Z6982 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u14 Z447 14),Z3854,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1288,Z5264,Z1288,Z1288⟩,⟨(R u7 Z1986 7),(R Z5835 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2865,Z7104,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z725 7),Z4238,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1499 u125 125),(R Z5395 u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2119 121),Z6735,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7238 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3527,Z7505,(R u65 Z68 65)⟩,⟨Z969,Z4650,Z969,Z969⟩,⟨Z1726,Z5580,Z1726,Z1726⟩,⟨Z2454,Z6889,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z328 71),Z3708,(R Z7751 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z4860 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5701,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 Z2695 116),Z7040,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z496,Z3879,Z496,Z496⟩,⟨Z1352,(R Z5305 u124 124),Z1352,Z1352⟩,⟨(R u71 Z2022 71),Z5865,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z2911 116),(R Z7134 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u14 Z771 14),(R Z4306 u124 124),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1563,Z5419,Z1563,Z1563⟩,⟨(R (R Z2187 u110 110) u122 122),Z6756,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3323,Z7269,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z159,Z3574,Z7579,Z159⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4716 u124 124),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1755,Z5612,Z1755,Z1755⟩,⟨(R u57 Z2516 57),(R Z6907 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z344 7),Z3759,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1202,(R Z4893 u76 76),Z1202,Z1202⟩,⟨Z1900,Z5739,Z1900,Z1900⟩,⟨Z2757,Z7060,Z2757,Z2757⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z3988 u76 76),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1381,Z5342,Z1381,Z1381⟩,⟨Z2053,Z6149,Z2053,Z2053⟩,⟨(R u121 Z2956 121),Z7164,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4392,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1595,Z5448,Z1595,Z1595⟩,⟨(R u107 Z2241 107),Z6784,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3372,Z7309,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3437,Z7415,(R u65 Z23 65)⟩,⟨Z884,Z4468,Z884,Z884⟩,⟨Z1638,Z5502,Z1638,Z1638⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6829 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u14 Z267 14),Z3633,(R Z7647 u28 28),(R u14 Z267 14)⟩,⟨Z1077,(R Z4800 u76 76),Z1077,Z1077⟩,⟨(R u107 Z1802 107),Z5658,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2596,Z6938,Z2596,Z2596⟩⟩,⟨⟨(R u65 Z415 65),Z3824,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),Z5227,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1951,Z5782,Z1951,Z1951⟩,⟨Z2850,(R Z7085 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R Z4041 u76 76) u124 124),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5374,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2080,Z6717,Z2080,Z2080⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7208,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,Z7461,(R u1 Z40 1)⟩,⟨Z917,(R Z4546 u124 124),Z917,Z917⟩,⟨(R u65 Z1695 65),Z5531,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2432 107),Z6860,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨(R u7 Z315 7),Z3670,Z7713,(R u7 Z315 7)⟩,⟨(R Z1125 u118 118),(R Z4839 u76 76),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u108 Z1849 108),Z5687,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2646 116),(R Z6993 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u14 Z457 14),Z3861,(R u14 Z457 14),(R u14 Z457 14)⟩,⟨(R Z1312 u28 28),Z5272,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u7 Z1993 7),Z5843,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2873,Z7110,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z740 71),Z4254,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5402,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R u121 Z2126 121),Z6740,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3256,(R Z7248 u28 28),Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z87,Z3545,(R Z7522 u28 28),Z87⟩,⟨(R u84 Z1001 84),(R Z4666 u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1732,Z5587,Z1732,Z1732⟩,⟨(R (R Z2478 u46 46) u64 64),Z6893,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z3715,(R Z7762 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z4865 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1871,(R Z5705 u124 124),Z1871,Z1871⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7045,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R Z517 u43 43),Z3884,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1359,(R Z5312 u124 124),Z1359,Z1359⟩,⟨Z2035,(R Z5871 u124 124),Z2035,Z2035⟩,⟨(R u57 Z2933 57),Z7145,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z778,Z4316,Z778,Z778⟩,⟨Z1577,Z5426,Z1577,Z1577⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6764,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3328,Z7275,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3593,(R Z7590 u28 28),(R Z165 u20 20)⟩,⟨Z1023,(R Z4732 u124 124),Z1023,Z1023⟩,⟨Z1759,Z5632,Z1759,Z1759⟩,⟨(R u121 Z2538 121),Z6912,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3764,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1207 u20 20),(R Z4900 u76 76),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1909,Z5749,Z1909,Z1909⟩,⟨(R (R Z2767 u118 118) u125 125),Z7067,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z615,(R Z3996 u76 76),Z615,Z615⟩,⟨Z1387,(R Z5350 u124 124),Z1387,Z1387⟩,⟨Z2058,Z6313,Z2058,Z2058⟩,⟨(R u121 Z2963 121),Z7180,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z827 1),(R Z4413 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1601,Z5453,Z1601,Z1601⟩,⟨(R u108 Z2279 108),Z6788,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3380,Z7336,Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43149 ok43149)
