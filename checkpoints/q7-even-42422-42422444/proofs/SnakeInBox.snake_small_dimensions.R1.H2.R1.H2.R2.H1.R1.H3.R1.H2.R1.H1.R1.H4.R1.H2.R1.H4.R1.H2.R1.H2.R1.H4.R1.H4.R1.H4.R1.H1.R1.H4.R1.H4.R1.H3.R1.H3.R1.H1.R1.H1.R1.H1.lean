import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s35958 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359091) (lf 828744798566744086) (lf 90117)) (node (lf 125906229436549) (lf 5100863512) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023109831) (lf 1117018059967332424) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023324234301610) (lf 6051198663690790535176) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79174032212100) (lf 963856087935844363) (lf 6789149506826970382372) (lf 79174032212100)) (node (lf 1062952877763674276) (lf 10469605404) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750363153) (lf 128658296356966) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130743) (lf 7453313342881852227592) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 1008906381418037302) (lf 855777391849898026) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 9150638997438796218412) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558297154224275482) (lf 134700107169812) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 738667307924226060) (lf 3162395) (lf 3162395))) (node (node (lf 981886983818403978) (lf 14362001419) (lf 7453376422963449479230) (lf 981886983818403978)) (node (lf 12684992669) (lf 1053942375476953142) (lf 12684992669) (lf 12684992669)) (node (lf 128108474179749) (lf 1103492970789290026) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211591) (lf 6272631656766815633428) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204359) (lf 3383707) (lf 7305793441184017317910) (lf 1204359)) (node (lf 12416508069) (lf 1026937269984591896) (lf 12416508069) (lf 12416508069)) (node (lf 12101532530700077023300) (lf 1117012562409111628) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040943823) (lf 675614714117668872) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000834017453136196747268) (lf 837764098019508268) (lf 7453313358275015016484) (lf 81000834017453136196747268)) (node (lf 11745452199) (lf 6715425585324827770924) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 1130504670667014152) (lf 14698569923) (lf 14698569923)) (node (lf 2056381) (lf 891787498379329544) (lf 2056381) (lf 2056381))) (node (node (lf 117110136283283) (lf 981886979388424203) (lf 882798990822244394) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 98961147363380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 1130514567211335702) (lf 14832853149) (lf 14832853149)) (node (lf 3227943) (lf 8781397853597086302220) (lf 3227943) (lf 3227943))) (node (node (lf 10537312397) (lf 1117018059967332363) (lf 8560289158177139441734) (lf 10537312397)) (node (lf 1597507) (lf 117659958689846) (lf 1597507) (lf 1597507)) (node (lf 131407277777123) (lf 134705744511024) (lf 131407277777123) (lf 131407277777123)) (node (lf 3178833) (lf 909808493555744788) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 9060319256) (lf 6272631660065350516762) (lf 2483134469)) (node (lf 58827026571307) (lf 15301640216) (lf 58827026571307) (lf 58827026571307)) (node (lf 8634058124478159274122) (lf 9150593983432754987092) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 811091) (lf 693629114774667272) (lf 811091) (lf 811091))) (node (node (lf 647199) (lf 11543085067) (lf 8781415882289246978086) (lf 647199)) (node (lf 3557187619) (lf 8633895976193365557292) (lf 3557187619) (lf 3557187619)) (node (lf 65427317907479) (lf 1130488178260787212) (lf 65427317907479) (lf 65427317907479)) (node (lf 3350935) (lf 6789068428839538032652) (lf 3350935) (lf 3350935))) (node (node (lf 84022336846697872777953286) (lf 126453166161992) (lf 909831583300042800) (lf 84022336846697872777953286)) (node (lf 136901614297269) (lf 9150539922645040398388) (lf 136901614297269) (lf 136901614297269)) (node (lf 123160269340878) (lf 1130525562596212762) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244337) (lf 7231952416195958210572) (lf 3244337) (lf 3244337))) (node (node (lf 15033663632) (lf 16644104312) (lf 15033663632) (lf 15033663632)) (node (lf 8338874188302428700867) (lf 12482838586) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 1130512371275055172) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440987) (lf 7453376399873705295892) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73735) (lf 196619) (lf 765696604417376282) (lf 73735)) (node (lf 8633913991695749628042) (lf 98966515908636) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989323) (lf 123159932829786) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 765686706665242632) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 1008905281906409524) (lf 7453340380972290916390) (lf 5435957261)) (node (lf 1387137825643986964) (lf 8634031084182186917932) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804116066455) (lf 1130485979774369812) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260687) (lf 7305586270103599759372) (lf 3260687) (lf 3260687))) (node (node (lf 1261038683667218440) (lf 128649974611979) (lf 882806687403638840) (lf 1261038683667218440)) (node (lf 105015911276699) (lf 8634112153373526245428) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007363) (lf 137999849750566) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 8560199054298754662412) (lf 3359035) (lf 3359035))) (node (node (lf 8338730055520019054755) (lf 98961147199512) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125358554259588) (lf 123151745384520) (lf 125358554259588) (lf 125358554259588)) (node (lf 16712016101) (lf 138003608223824) (lf 16712016101) (lf 16712016101)) (node (lf 3359079) (lf 7305649325995941199894) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 155659) (lf 3539315) (lf 82468741185558) (lf 155659)) (node (lf 10846928735012479320070) (lf 125351037042712) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035945575865442438) (lf 1117021358502264904) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15906726117) (lf 6789068426640514777096) (lf 15906726117) (lf 15906726117))) (node (node (lf 352267) (lf 1026906486276390940) (lf 765702099828031524) (lf 352267)) (node (lf 1062952877763625100) (lf 9150539909450900865052) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12396644407632502259728) (lf 1103463281693196296) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1117028512710705334) (lf 8781478916191355863048) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12013756563) (lf 1116992772206690358) (lf 1071950177184907306) (lf 12013756563)) (node (lf 101717107957927) (lf 819754093060210740) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 1130531059751780372) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293467) (lf 7305649320498383061004) (lf 3293467) (lf 3293467))) (node (node (lf 15944730714125) (lf 14630469639) (lf 7453376426261984362564) (lf 15944730714125)) (node (lf 1432179320012783646) (lf 963870381587398710) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 9003074085041038983332) (lf 1130531061228175402) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342663) (lf 738671708118220820) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335435) (lf 9060319243) (lf 8560172038198548529174) (lf 1335435)) (node (lf 15637880999) (lf 14227767320) (lf 15637880999) (lf 15637880999)) (node (lf 58829979639883) (lf 1035953265466703948) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411994831) (lf 7305586267904576503816) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 702640716170477700) (lf 954857684640038923) (lf 7305793448880598712356) (lf 702640716170477700)) (node (lf 16040452263) (lf 8412526040109193527340) (lf 16040452263) (lf 16040452263)) (node (lf 186922681647124) (lf 1103490769484300296) (lf 186922681647124) (lf 186922681647124)) (node (lf 1941725) (lf 909801896888844296) (lf 1941725) (lf 1941725))) (node (node (lf 117110136283269) (lf 1053944576715079738) (lf 909820588586516522) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 1116991671688036404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 1130534358420930582) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 7231889365801174908940) (lf 3162411) (lf 3162411))) (node (node (lf 14832345229) (lf 15301959780) (lf 14832345229) (lf 14832345229)) (node (lf 5033746499) (lf 9150593966940080570422) (lf 5033746499) (lf 5033746499)) (node (lf 135805324288199) (lf 1103490772705525816) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342673) (lf 7305739396888977145876) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630814725) (lf 116553869885451) (lf 6272640667264605274138) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 15704342552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 125358553464916) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 7305649318299359805448) (lf 2023669) (lf 2023669))) (node (node (lf 1187975) (lf 837768496066019380) (lf 909818389160394790) (lf 1187975)) (node (lf 12550840499) (lf 837764093791649836) (lf 12550840499) (lf 12550840499)) (node (lf 14967038163) (lf 1103475376589717516) (lf 14967038163) (lf 14967038163)) (node (lf 3227913) (lf 7453151215494289850380) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546408279781031942) (lf 136348770959432) (lf 909835981346619440) (lf 84023517546408279781031942)) (node (lf 16711622837) (lf 117659824472116) (lf 16711622837) (lf 16711622837)) (node (lf 193520556818512) (lf 1103475378200330276) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375413) (lf 8191183108030599725068) (lf 3375413) (lf 3375413))) (node (node (lf 2886000675) (lf 85766739034136) (lf 2886000675) (lf 2886000675)) (node (lf 46734412161093) (lf 12482871354) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755045) (lf 1130525565414785092) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277151) (lf 909808493958610964) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122439) (lf 810733698323546123) (lf 7453313352777456877594) (lf 1122439)) (node (lf 24741897609229) (lf 8412535038512355262492) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 9150639022727563657306) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 7453250292487068925960) (lf 2007269) (lf 2007269))) (node (node (lf 9731940489) (lf 1116991671687872523) (lf 8191237165519779430438) (lf 9731940489)) (node (lf 101716973625493) (lf 9150548925446248644652) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950551) (lf 1130494775867523092) (lf 16711950551) (lf 16711950551)) (node (lf 3227925) (lf 6051225687487578062860) (lf 3227925) (lf 3227925))) (node (node (lf 50031738724379) (lf 1105996) (lf 891813886658396216) (lf 50031738724379)) (node (lf 9224227824150620029082) (lf 136351522422836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8634112179769926238370) (lf 1103489671985922086) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506491) (lf 6124994653782087483412) (lf 3506491) (lf 3506491))) (node (node (lf 55528894341157) (lf 1026919677798285336) (lf 55528894341157) (lf 55528894341157)) (node (lf 47834058006599) (lf 1008922871206674504) (lf 47834058006599) (lf 47834058006599)) (node (lf 1630363545429098570) (lf 5534653800828964536328) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359083) (lf 7231871356900223533078) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548883) (lf 3424633) (lf 7305739397988488773654) (lf 548883)) (node (lf 88859811120685952352403462) (lf 117653516156952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 1026937269984591948) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 7453151213295266594824) (lf 15906676909) (lf 15906676909))) (node (node (lf 1400971) (lf 1116978478823964700) (lf 7453250307880231714852) (lf 1400971)) (node (lf 4228259887) (lf 123155772080156) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 1130488177992351752) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264484920) (lf 8191210127429340741640) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 29139004497941) (lf 12214255627) (lf 828755795293700138) (lf 29139004497941)) (node (lf 101717107859607) (lf 8412535051706494795828) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 1130494776001740822) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473693) (lf 6272640659568023879692) (lf 3473693) (lf 3473693))) (node (node (lf 1279038238836817932) (lf 1035951068658057312) (lf 8781541999571487998020) (lf 1279038238836817932)) (node (lf 12819325103) (lf 1116992771199696950) (lf 12819325103) (lf 12819325103)) (node (lf 65427989127207) (lf 138001460478000) (lf 65427989127207) (lf 65427989127207)) (node (lf 3195211) (lf 7453232284685629177876) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597603) (lf 85763786211339) (lf 8560181045397803286550) (lf 1597603)) (node (lf 15637717129) (lf 1008926169741606936) (lf 15637717129) (lf 15637717129)) (node (lf 99740291233317385788735498) (lf 15435874380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15973843176) (lf 8559964864919107715080) (lf 15973843176) (lf 15973843176))) (node (node (lf 139275) (lf 1008900883859898412) (lf 891802891542118436) (lf 139275)) (node (lf 167129056133164) (lf 98967589650476) (lf 167129056133164) (lf 167129056133164)) (node (lf 14295916693) (lf 134699301863432) (lf 14295916693) (lf 14295916693)) (node (lf 991329) (lf 1071931485487497224) (lf 991329) (lf 991329))) (node (node (lf 954862087049461892) (lf 12483387450) (lf 1071950177185169450) (lf 954862087049461892)) (node (lf 66524279136309) (lf 1026919677798481972) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232909938767) (lf 137999044444186) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309867) (lf 8560054939110678544396) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 15436144742) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 8634112154473037873206) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 1130525564609478712) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473749) (lf 8560117993903508357140) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221568645) (lf 119852807421963) (lf 747682205907861530) (lf 13221568645)) (node (lf 129204361732267) (lf 6715425576528734748700) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495237412451287052) (lf 119861129461846) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056439) (lf 6789149491433807593480) (lf 2056439) (lf 2056439))) (node (node (lf 1695883) (lf 954862086109429812) (lf 7231952430489609371686) (lf 1695883)) (node (lf 12282388643) (lf 954857684640268332) (lf 12282388643) (lf 12282388643)) (node (lf 16577716439) (lf 1103483073171226636) (lf 16577716439) (lf 16577716439)) (node (lf 3178765) (lf 8781316788803793485836) (lf 3178765) (lf 3178765))) (node (node (lf 963870385950048390) (lf 117653516156939) (lf 999910174259494960) (lf 963870385950048390)) (node (lf 34638576050203) (lf 119858847760436) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 1103483074781839396) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 7305793435686459179020) (lf 3506485) (lf 3506485))) (node (node (lf 11476967587) (lf 1053928081825431576) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 119859250413626) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1621353597059760200) (lf 1130525565549002822) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3490145) (lf 6789095455934860443670) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122313) (lf 837755301926486044) (lf 7305793443383040573466) (lf 1122313)) (node (lf 1351106279510409228) (lf 9150422815860589019164) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972615) (lf 126458870415456) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 882780298319101960) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 837769595577647158) (lf 8560181054193896308774) (lf 1543675923)) (node (lf 1499191) (lf 119858310889516) (lf 1499191) (lf 1499191)) (node (lf 16644751572) (lf 137998641790996) (lf 16644751572) (lf 16644751572)) (node (lf 3227927) (lf 6789095450437302304780) (lf 3227927) (lf 3227927))) (node (node (lf 85231410240267290920763402) (lf 1008922874092453972) (lf 909828285167910968) (lf 85231410240267290920763402)) (node (lf 12685107381) (lf 8264979114614571089974) (lf 12685107381) (lf 12685107381)) (node (lf 1603338648727339076) (lf 134701315129382) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244351) (lf 7231799298206673846292) (lf 3244351) (lf 3244351))) (node (node (lf 11611185315) (lf 12080021528) (lf 11611185315) (lf 11611185315)) (node (lf 98530627489893313900199942) (lf 14227767368) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407546245291) (lf 630578717843881992) (lf 131407546245291) (lf 131407546245291)) (node (lf 3506539) (lf 8191102048734865047574) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 8560117995003019984918) (lf 1138821)) (node (lf 15503581351) (lf 136347495530520) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874309) (lf 14227767372) (lf 57729796874309) (lf 57729796874309)) (node (lf 1648378493627121710) (lf 8781316786604770230280) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 42334217805837) (lf 810742494416699403) (lf 855774093315014692) (lf 42334217805837)) (node (lf 7449468971) (lf 126454307012636) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 1130496974085505032) (lf 14295916691) (lf 14295916691)) (node (lf 2056411) (lf 8191237149027105013768) (lf 2056411) (lf 2056411))) (node (node (lf 83417800140907063963435012) (lf 954865381221548043) (lf 7453340383171314171946) (lf 83417800140907063963435012)) (node (lf 105015642742935) (lf 100067638165556) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224362949183415074970) (lf 1130507970141470742) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195173) (lf 7305658327697637818380) (lf 3195173) (lf 3195173))) (node (node (lf 12684861595) (lf 15033171979) (lf 8781560015069509140550) (lf 12684861595)) (node (lf 1564861) (lf 116560447045686) (lf 1564861) (lf 1564861)) (node (lf 65427854647335) (lf 138002265882672) (lf 65427854647335) (lf 65427854647335)) (node (lf 3440973) (lf 7010528441314304147476) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1409359877) (lf 98965375057944) (lf 1044917583902015510) (lf 1409359877)) (node (lf 127554490237064) (lf 1117015860944044056) (lf 127554490237064) (lf 127554490237064)) (node (lf 981897982089117834) (lf 117661971955796) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1933544) (lf 6789095448238279049224) (lf 1933544) (lf 1933544))) (node (node (lf 253963) (lf 1116987274648551468) (lf 7231889380094826070054) (lf 253963)) (node (lf 167129056116752) (lf 7896026213243641315372) (lf 167129056116752) (lf 167129056116752)) (node (lf 9003002017000365523092) (lf 1103509461182251016) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227907) (lf 6051198665889813790732) (lf 3227907) (lf 3227907))) (node (node (lf 30238247673875) (lf 119852807815179) (lf 101160438923312) (lf 30238247673875)) (node (lf 1405189058262908952) (lf 7896161325630509187124) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 122610245099727) (lf 1130512368456482842) (lf 122610245099727) (lf 122610245099727)) (node (lf 3506477) (lf 909804095509233676) (lf 3506477) (lf 3506477))) (node (node (lf 1286289) (lf 1117021359777448042) (lf 1286289) (lf 1286289)) (node (lf 14161600707) (lf 136351656640566) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 138001460625470) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408215) (lf 7305793440084505690132) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074183301) (lf 126452897726488) (lf 7010528444612839030810) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 8412526031313100505116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 126458199326806) (lf 5436465223) (lf 5436465223)) (node (lf 2056419) (lf 7453232278088559411208) (lf 2056419) (lf 2056419))) (node (node (lf 927837190414745734) (lf 963869282075574283) (lf 8191183122324250886182) (lf 927837190414745734)) (node (lf 1482805) (lf 1116987273641558060) (lf 1482805) (lf 1482805)) (node (lf 16577650839) (lf 137998105182220) (lf 16577650839) (lf 16577650839)) (node (lf 3326221) (lf 6272568601973985820684) (lf 3326221) (lf 3326221))) (node (node (lf 31337759301641) (lf 123154362794060) (lf 7453340390867895566392) (lf 31337759301641)) (node (lf 1414162721943142426) (lf 9150593965840568942644) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772459235) (lf 1130525563267301412) (lf 15772459235) (lf 15772459235)) (node (lf 3506487) (lf 7453376395475658784780) (lf 3506487) (lf 3506487))) (node (node (lf 12013854883) (lf 1053936877918584856) (lf 12013854883) (lf 12013854883)) (node (lf 125358554259650) (lf 128655343566906) (lf 125358554259650) (lf 125358554259650)) (node (lf 1908967) (lf 1103503968053215306) (lf 1908967) (lf 1908967)) (node (lf 3424613) (lf 693636811356061718) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79791760533807327459983364) (lf 954848891969896476) (lf 8781559990880253329434) (lf 79791760533807327459983364)) (node (lf 130303739125901) (lf 1116978477548503068) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523156041) (lf 9150639028225121796196) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986798647) (lf 1071931485487235080) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570224147) (lf 954863182198259723) (lf 999890383050244134) (lf 5570224147)) (node (lf 34638307680279) (lf 125355869110316) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909905947) (lf 1103489670777962516) (lf 52232909905947) (lf 52232909905947)) (node (lf 3408153) (lf 7453178237092054122508) (lf 3408153) (lf 3408153))) (node (node (lf 120409073885339) (lf 14227767307) (lf 1071957873766563896) (lf 120409073885339)) (node (lf 1548461) (lf 100060658991158) (lf 1548461) (lf 1548461)) (node (lf 128108474425509) (lf 134701583302698) (lf 128108474425509) (lf 128108474425509)) (node (lf 3547567) (lf 8559964871516177481748) (lf 3547567) (lf 3547567))) (node (node (lf 11611185285) (lf 1026920777309929496) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821735768159698950) (lf 1117012562409111624) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411765419) (lf 7453115184498247565320) (lf 131407411765419) (lf 131407411765419)) (node (lf 3285391) (lf 7305676347593705472022) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 882787994900496406) (lf 155653)) (node (lf 8412526040113556504708) (lf 116553870278680) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 963883583311200390) (lf 15301640264) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9224435015574619766954) (lf 6124985639985762959368) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1138699) (lf 963856091493089308) (lf 7231871364596804927524) (lf 1138699)) (node (lf 1062944631225090188) (lf 8412670146501176623132) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553310987325458780586000) (lf 136354877866086) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781975) (lf 828737103596027912) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403111059) (lf 1026920779927552054) (lf 891806189405732906) (lf 10403111059)) (node (lf 93696104730989123407855638) (lf 128654404042796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1558295504352788506) (lf 137998642053140) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195163) (lf 6789140486433576091660) (lf 3195163) (lf 3195163))) (node (node (lf 8043618171440365453450) (lf 14362435670) (lf 891817185193279550) (lf 8043618171440365453450)) (node (lf 1564735) (lf 1116992771199664182) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229124) (lf 1130514568553513002) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227975) (lf 738671705970737172) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335431) (lf 9059893259) (lf 7453367393773962166294) (lf 1335431)) (node (lf 11208532105) (lf 1035944469373550616) (lf 11208532105) (lf 11208532105)) (node (lf 12101532526851584983048) (lf 14630469708) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040943791) (lf 6789077433839769534472) (lf 16040943791) (lf 16040943791))) (node (node (lf 95117487743109) (lf 94562832187403) (lf 828752496758816804) (lf 95117487743109)) (node (lf 12819226795) (lf 810742495758942252) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 1130507969201946632) (lf 14698569875) (lf 14698569875)) (node (lf 2007277) (lf 8191246156226359771144) (lf 2007277) (lf 2007277))) (node (node (lf 99516339626117) (lf 981886982677020730) (lf 7453376411968333201450) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 954862082686779444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305045) (lf 134700241387542) (lf 15101305045) (lf 15101305045)) (node (lf 3260711) (lf 765688905688498188) (lf 3260711) (lf 3260711))) (node (node (lf 12684861589) (lf 1117018061242564708) (lf 999910174259544138) (lf 12684861589)) (node (lf 4765294659) (lf 8265123229802647207990) (lf 4765294659) (lf 4765294659)) (node (lf 128108608643271) (lf 138004279394352) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211601) (lf 81369229557780) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630618117) (lf 5100470283) (lf 738675004505620506) (lf 4630618117)) (node (lf 58827831877675) (lf 1117019159478976536) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 123159530176596) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 6272631650169745866760) (lf 811059) (lf 811059))) (node (node (lf 647215) (lf 11543863340) (lf 828753594659766310) (lf 647215)) (node (lf 3959873587) (lf 9150404810258172526636) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248672326) (lf 1103472078054785036) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3514795) (lf 7010429357724455305228) (lf 3514795) (lf 3514795))) (node (node (lf 84023517438318590189256710) (lf 128649974579211) (lf 891820483057057840) (lf 84023517438318590189256710)) (node (lf 1515703) (lf 116560312827956) (lf 1515703) (lf 1515703)) (node (lf 122610177982670) (lf 1130531060154433562) (lf 122610177982670) (lf 122610177982670)) (node (lf 3260721) (lf 7305739392490930634764) (lf 3260721) (lf 3260721))) (node (node (lf 1335331) (lf 16643981323) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 954865381221695546) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 134703328395332) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473755) (lf 891794095449096212) (lf 3473755) (lf 3473755)))) (node (node (node (lf 188423) (lf 1138712) (lf 909811792090628122) (lf 188423)) (node (lf 1417261) (lf 819740898920677404) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 125358956118106) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 6789167505832317108232) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 1026919677798285323) (lf 8191210143922015158310) (lf 3288473609)) (node (lf 1387139475112755220) (lf 9150539918246993887276) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9076798001593970114710) (lf 1130488178797658132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293455) (lf 7453160222693544607756) (lf 3293455) (lf 3293455))) (node (node (lf 1261038683667202056) (lf 128652189450316) (lf 8560172056890246201400) (lf 1261038683667202056)) (node (lf 105015911211163) (lf 126455917625396) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007331) (lf 1103483074916057126) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 8781559983183671934988) (lf 3391803) (lf 3391803))) (node (node (lf 1351717) (lf 954862082686615576) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 126450682921032) (lf 1630279) (lf 1630279)) (node (lf 2040041) (lf 138004279394384) (lf 2040041) (lf 2040041)) (node (lf 3408231) (lf 8191093041535610290198) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 286731) (lf 3252619) (lf 1071939182068629526) (lf 286731)) (node (lf 10847144907794593103878) (lf 136347495497752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466157489704943750) (lf 15704342600) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726061) (lf 7010429355525432049672) (lf 15906726061) (lf 15906726061))) (node (node (lf 614411) (lf 1053928084040663068) (lf 6789167521225479897124) (lf 614411)) (node (lf 1433647) (lf 116558702215196) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1130484879457419272) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 7231979435594699227144) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 1116992771199516683) (lf 7231952432688632627242) (lf 14161240211)) (node (lf 101717107957911) (lf 7822239241346715402292) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066955) (lf 1130534358286712852) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375389) (lf 7453223273088327909388) (lf 3375389) (lf 3375389))) (node (node (lf 1279038238836817932) (lf 14630871130) (lf 891820483728162884) (lf 1279038238836817932)) (node (lf 1432179319744348190) (lf 1008906378532192310) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1892455) (lf 1130534359763107882) (lf 1892455) (lf 1892455)) (node (lf 3457353) (lf 8560027921910960783380) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597579) (lf 117656804573195) (lf 7453376400973216923670) (lf 1597579)) (node (lf 15637733513) (lf 981902372551442456) (lf 15637733513) (lf 15637733513)) (node (lf 58829979607107) (lf 1053967664244621388) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411994799) (lf 7453160220494521352200) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 774698310208405636) (lf 954857688331354156) (lf 882795692287361060) (lf 774698310208405636)) (node (lf 16040583343) (lf 8486313016404165951532) (lf 16040583343) (lf 16040583343)) (node (lf 1531270608053633044) (lf 1130512367248523272) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1941693) (lf 8191264170624869285896) (lf 1941693) (lf 1941693))) (node (node (lf 810733704834072708) (lf 1116994970222805003) (lf 8191264189316566958122) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 12080185396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034775) (lf 1130493676758532122) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 7305676342096147333132) (lf 3195179) (lf 3195179))) (node (node (lf 8117414155484147122316) (lf 1053968765970890854) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5570617411) (lf 123157516910646) (lf 5570617411) (lf 5570617411)) (node (lf 128108608413863) (lf 1130512370469748792) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375445) (lf 7453313349478921994260) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9463472261) (lf 116557561364504) (lf 6789149501329412243482) (lf 9463472261)) (node (lf 90068884532267570048622602) (lf 16643981336) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1495239061920104516) (lf 9150639019429028773972) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056437) (lf 7453223270889304653832) (lf 2056437) (lf 2056437))) (node (node (lf 1433745) (lf 98965106786356) (lf 91264834207782) (lf 1433745)) (node (lf 12148170915) (lf 8043618180232095678508) (lf 12148170915) (lf 12148170915)) (node (lf 14430134471) (lf 1130496974353940492) (lf 14430134471) (lf 14430134471)) (node (lf 3260681) (lf 666609716033650700) (lf 3260681) (lf 3260681))) (node (node (lf 118209782145171) (lf 1105992) (lf 108857020432432) (lf 118209782145171)) (node (lf 16711622837) (lf 8265123228703135580212) (lf 16711622837) (lf 16711622837)) (node (lf 1843423) (lf 1130496975964553252) (lf 1843423) (lf 1843423)) (node (lf 3391797) (lf 8560117989505461846028) (lf 3391797) (lf 3391797))) (node (node (lf 3422871587) (lf 85767007469592) (lf 3422871587) (lf 3422871587)) (node (lf 55530505183301) (lf 9150539925943575281722) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498697) (lf 1130514570432561222) (lf 57731273498697) (lf 57731273498697)) (node (lf 3318163) (lf 999880487445594132) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 810733704162213916) (lf 828746999200677914) (lf 1237127)) (node (lf 26941055082509) (lf 8486322014807327686684) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 128657491050586) (lf 13893198023) (lf 13893198023)) (node (lf 2007253) (lf 765686708812726280) (lf 2007253) (lf 2007253))) (node (node (lf 1187981) (lf 1116991672963498036) (lf 7453376409769309945894) (lf 1187981)) (node (lf 9002857885867424759972) (lf 117659287601196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950549) (lf 1103475377126588436) (lf 16711950549) (lf 16711950549)) (node (lf 3277077) (lf 6125012663782550487052) (lf 3277077) (lf 3277077))) (node (node (lf 50029859659795) (lf 1138764) (lf 8191246182614638837816) (lf 50029859659795)) (node (lf 9224227824150619963546) (lf 837769591081353270) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 1130511269750145062) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 6272568606372032331796) (lf 3522875) (lf 3522875))) (node (node (lf 10773132750418740527108) (lf 1035926877187244056) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630151028807) (lf 1026937269984591944) (lf 56630151028807) (lf 56630151028807)) (node (lf 1630363545429098538) (lf 6051162634893771505672) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3391851) (lf 7305658333195195957270) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548899) (lf 3449251) (lf 7453313350578433622038) (lf 548899)) (node (lf 12282290339) (lf 119852807847960) (lf 12282290339) (lf 12282290339)) (node (lf 57729796874311) (lf 1035944469373550668) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 666607517010395144) (lf 1957999) (lf 1957999))) (node (node (lf 1663115) (lf 10470088732) (lf 8560054952304818077732) (lf 1663115)) (node (lf 7449485359) (lf 9150611967044938924060) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 1130493675550572552) (lf 14430150867) (lf 14430150867)) (node (lf 16712016057) (lf 7305793433487435923464) (lf 16712016057) (lf 16712016057))) (node (node (lf 46731190542357) (lf 12214951990) (lf 8191183124523274141738) (lf 46731190542357)) (node (lf 135802102669479) (lf 8486322028001467220020) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 1130496975025029142) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490077) (lf 747674507178983436) (lf 3490077) (lf 3490077))) (node (node (lf 156132597465100) (lf 1053965467436007520) (lf 999906875724660804) (lf 156132597465100)) (node (lf 12819292335) (lf 12214435894) (lf 12819292335) (lf 12819292335)) (node (lf 57731273252903) (lf 134703328297008) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244363) (lf 747678907372978196) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7158066364012550996100) (lf 85771235328024) (lf 909809593470238742) (lf 7158066364012550996100)) (node (lf 15637880969) (lf 1053962166686400536) (lf 15637880969) (lf 15637880969)) (node (lf 120410416439491) (lf 1117021358502264908) (lf 120410416439491) (lf 120410416439491)) (node (lf 15973843176) (lf 8781325793804024987656) (lf 15973843176) (lf 15973843176))) (node (node (lf 253969) (lf 1035922481624170540) (lf 8560181053094384680996) (lf 253969)) (node (lf 1369121227842879504) (lf 819749695013699628) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14832804037) (lf 137997836746760) (lf 14832804037) (lf 14832804037)) (node (lf 3162371) (lf 8560289124092278980616) (lf 3162371) (lf 3162371))) (node (node (lf 7822230220957683957892) (lf 9328754760) (lf 882806686598234160) (lf 7822230220957683957892)) (node (lf 66524279136281) (lf 1053941275965358132) (lf 66524279136281) (lf 66524279136281)) (node (lf 105784551419033653416149022) (lf 1130504671874973722) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375405) (lf 8781415867995595816972) (lf 3375405) (lf 3375405))) (node (node (lf 4228112407) (lf 15435874315) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 126456051843126) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941383) (lf 1130512370872401982) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490133) (lf 8781478922788425629716) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000375941) (lf 119856096296984) (lf 8191102050933888303130) (lf 10000375941)) (node (lf 102815948431523) (lf 810733699665920028) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920055308) (lf 123159664394326) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023651) (lf 7010510420318724866056) (lf 2023651) (lf 2023651))) (node (node (lf 1433735) (lf 954862082686615563) (lf 7305739406784581795878) (lf 1433735)) (node (lf 12282388627) (lf 1116987273641525292) (lf 12282388627) (lf 12282388627)) (node (lf 14967038103) (lf 1130507969470382092) (lf 14967038103) (lf 14967038103)) (node (lf 3195149) (lf 5682272791614206427148) (lf 3195149) (lf 3195149))) (node (node (lf 117659959222406) (lf 117657073008716) (lf 1071967769371164720) (lf 117659959222406)) (node (lf 1414164371814629418) (lf 8412724202890844700724) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181475939) (lf 1130507971080994852) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 7453367388276404027404) (lf 3522869) (lf 3522869))) (node (node (lf 12013838499) (lf 1116978477548142616) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 9150611983537613340730) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1621361843598311496) (lf 1130534361642156102) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3514795) (lf 7231817313704694988822) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133852209157) (lf 85766739034123) (lf 882790194729222170) (lf 40133852209157)) (node (lf 103915460059301) (lf 85767007830044) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714439) (lf 128657893703776) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 891787497708060680) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 100064618414134) (lf 909818389563260966) (lf 1812111379)) (node (lf 34638441930791) (lf 8634085127377715462188) (lf 34638441930791) (lf 34638441930791)) (node (lf 16644833494) (lf 1103483073708097556) (lf 16644833494) (lf 16644833494)) (node (lf 3277079) (lf 7010456379322219577356) (lf 3277079) (lf 3277079))) (node (node (lf 85232590831888008332066826) (lf 1026937269984591883) (lf 8781560007372927746104) (lf 85232590831888008332066826)) (node (lf 12685107373) (lf 8486340043499488362550) (lf 12685107373) (lf 12685107373)) (node (lf 1603338648727339044) (lf 137999850012710) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3277119) (lf 7305586274501646270484) (lf 3277119) (lf 3277119))) (node (node (lf 12148056227) (lf 100060390408216) (lf 12148056227) (lf 12148056227)) (node (lf 98531217785703672605851654) (lf 14362001480) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307900137643) (lf 6789032397843495747592) (lf 130307900137643) (lf 130307900137643)) (node (lf 3539307) (lf 765694403246637078) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 7305766419586253045782) (lf 1204357)) (node (lf 15503646887) (lf 622616) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 1117010363385823308) (lf 44535120437257) (lf 44535120437257)) (node (lf 1648378493358686254) (lf 5682272789415183171592) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 80999653353768227677749252) (lf 810742500255236140) (lf 909817289648767012) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 9150638988642703196188) (lf 4228243495) (lf 4228243495)) (node (lf 14698602707) (lf 134699301601288) (lf 14698602707) (lf 14698602707)) (node (lf 2056379) (lf 8560172030501967134728) (lf 2056379) (lf 2056379))) (node (node (lf 83418980732527781374738436) (lf 954865384912748602) (lf 8781505956480817807402) (lf 83418980732527781374738436)) (node (lf 135802505322663) (lf 8486340042399976734772) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956382669815962) (lf 1103489670912180246) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227941) (lf 7453232280287582666764) (lf 3227941) (lf 3227941))) (node (node (lf 14832345243) (lf 15033524320) (lf 999907975236288582) (lf 14832345243)) (node (lf 1564857) (lf 8265105215404137693238) (lf 1564857) (lf 1564857)) (node (lf 108203214782563847118798918) (lf 16442327088) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457357) (lf 7453250299084138692628) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483101701) (lf 100064886702104) (lf 1071939182068891670) (lf 2483101701)) (node (lf 127555698213000) (lf 15033171992) (lf 127555698213000) (lf 127555698213000)) (node (lf 1053955576127045770) (lf 8265123246295321624660) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 974947) (lf 7231817306008113594376) (lf 974947) (lf 974947))) (node (node (lf 385035) (lf 1116987273641295883) (lf 7453250308979743342630) (lf 385035)) (node (lf 1466419) (lf 8043600165833586163756) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1103463281961631756) (lf 1761367) (lf 1761367)) (node (lf 3252619) (lf 6124985642184786214924) (lf 3252619) (lf 3252619))) (node (node (lf 30238650343447) (lf 119856096297032) (lf 1044936275599491120) (lf 30238650343447)) (node (lf 1405189058262892568) (lf 8412670159695316156468) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1008928926708973774) (lf 1103492969715548186) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3522861) (lf 76971183046668) (lf 3522861) (lf 3522861))) (node (node (lf 15100780689) (lf 15704580202) (lf 15100780689) (lf 15100780689)) (node (lf 15235342531) (lf 102259682246714) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266394310) (lf 1130525565012131902) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424599) (lf 7453367392674450538516) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221666949) (lf 136348502523928) (lf 7231889373497756303386) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 8486313007608072929308) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6376005711) (lf 128657222615126) (lf 6376005711) (lf 6376005711)) (node (lf 2056403) (lf 747672310303211528) (lf 2056403) (lf 2056403))) (node (node (lf 1187857) (lf 981883680853491723) (lf 8560118003799113007142) (lf 1187857)) (node (lf 31339638464533) (lf 11543347244) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976631495) (lf 1130525561656688652) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162383) (lf 675616913140924428) (lf 3162383) (lf 3162383))) (node (node (lf 31337759285257) (lf 123154631229516) (lf 8191210153817619808312) (lf 31337759285257)) (node (lf 105016045559979) (lf 123157382692916) (lf 105016045559979) (lf 105016045559979)) (node (lf 15369789635) (lf 1103509463061299236) (lf 15369789635) (lf 15369789635)) (node (lf 3178809) (lf 891789697402585100) (lf 3178809) (lf 3178809))) (node (node (lf 15235080355) (lf 1116987273641295896) (lf 15235080355) (lf 15235080355)) (node (lf 116561454579844) (lf 136351925076026) (lf 116561454579844) (lf 116561454579844)) (node (lf 16712016103) (lf 1130525565817438282) (lf 16712016103) (lf 16712016103)) (node (lf 3457381) (lf 8191048005539336503318) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9740205138888510980100) (lf 954848888546885643) (lf 999883785980477466) (lf 9740205138888510980100)) (node (lf 103915460010125) (lf 10469572636) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412361) (lf 128658162139236) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986667575) (lf 7010591485112017682440) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 981884780365135883) (lf 1071947978161913894) (lf 10134659219)) (node (lf 30239992635415) (lf 8634112148975479734316) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909840411) (lf 1103490770289606676) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424537) (lf 8559982881516640485388) (lf 3424537) (lf 3424537))) (node (node (lf 120409073868947) (lf 14228217940) (lf 8560289150480558047288) (lf 120409073868947)) (node (lf 1548445) (lf 954863182198407222) (lf 1548445) (lf 1548445)) (node (lf 125909316706469) (lf 138000118186026) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195205) (lf 693635709696950292) (lf 3195205) (lf 3195205))) (node (node (lf 15369347237) (lf 12214255640) (lf 15369347237) (lf 15369347237)) (node (lf 118211393151171) (lf 14630469704) (lf 118211393151171) (lf 118211393151171)) (node (lf 129207851638955) (lf 630578719991365640) (lf 129207851638955) (lf 129207851638955)) (node (lf 3309935) (lf 7453250300183650320406) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 286725) (lf 3424627) (lf 891795194289455126) (lf 286725)) (node (lf 1368103) (lf 117653516124184) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 1053968763756265544) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9224444022773874507946) (lf 6272559592575707807752) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 106507) (lf 981870486713761803) (lf 7453232293481722200100) (lf 106507)) (node (lf 1062952877763674252) (lf 8486457122796149047324) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12396576851988690042896) (lf 136355146301546) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577781943) (lf 8191183105831576469512) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 1035927979182309430) (lf 909820588183650346) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 136350985551916) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610379350219) (lf 1130525562193559572) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244315) (lf 7010501415318493364236) (lf 3244315) (lf 3244315))) (node (node (lf 981886983751221386) (lf 1008926172627337306) (lf 8560181067388035842110) (lf 981886983751221386)) (node (lf 34638576148527) (lf 12214403126) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074085041039229092) (lf 138000118448170) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260743) (lf 6789140490831622602772) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597575) (lf 100064618266635) (lf 882787995705966614) (lf 1597575)) (node (lf 15637733541) (lf 1053958868151468056) (lf 15637733541) (lf 15637733541)) (node (lf 1663051) (lf 1053965465221333068) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 7010438362724686807048) (lf 16040911055) (lf 16040911055))) (node (node (lf 95118293049477) (lf 94567328710700) (lf 8560118002699601379364) (lf 95118293049477)) (node (lf 16040452267) (lf 810742496027377708) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 1103489669972656136) (lf 1744981) (lf 1744981)) (node (lf 2007261) (lf 8560181037701221892104) (lf 2007261) (lf 2007261))) (node (node (lf 117108525670533) (lf 1008908580441292858) (lf 891806190077001770) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 1008905279020531764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 137998776270870) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 6789167508031340363788) (lf 3309863) (lf 3309863))) (node (node (lf 14832345237) (lf 15301927012) (lf 1071967769371213898) (lf 14832345237)) (node (lf 5033730115) (lf 119858981978166) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777095) (lf 1130507972423172152) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244369) (lf 7010591491709087449108) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483200005) (lf 9328754712) (lf 7305649328194964455450) (lf 2483200005)) (node (lf 58827831861283) (lf 15435874328) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388921869) (lf 8634103163766457532500) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 738665108900970504) (lf 679987) (lf 679987))) (node (node (lf 81605370723245044590002182) (lf 819754091852234763) (lf 882796790993518630) (lf 81605370723245044590002182)) (node (lf 3959840787) (lf 100067101294636) (lf 3959840787) (lf 3959840787)) (node (lf 12618104422856248672278) (lf 1130493675819008012) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178761) (lf 7231790286609372577804) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546404981246148614) (lf 128652189450312) (lf 909834881834975280) (lf 84023517546404981246148614)) (node (lf 16711622839) (lf 8265105214304626065460) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 1130534358689366042) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 7453313345080875483148) (lf 3309873) (lf 3309873))) (node (node (lf 2617548835) (lf 16644137080) (lf 2617548835) (lf 2617548835)) (node (lf 46734412128323) (lf 981886979388571706) (lf 46734412128323) (lf 46734412128323)) (node (lf 9076870067985174806694) (lf 138001863278660) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490139) (lf 8191246162823429537812) (lf 3490139) (lf 3490139)))) (node (node (node (lf 319495) (lf 774704907143184412) (lf 7231952423892539605018) (lf 319495)) (node (lf 26941055131685) (lf 7822239228152575868956) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 9150621008329054142554) (lf 6375989319) (lf 6375989319)) (node (lf 9224480056518695862450) (lf 7231889363602151653384) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5435957257) (lf 1053941275965161483) (lf 7305793449980110340134) (lf 5435957257)) (node (lf 99517816152213) (lf 116559775957036) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101255893) (lf 1103472078591655956) (lf 15101255893) (lf 15101255893)) (node (lf 3326223) (lf 675616915288408076) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 136348502523980) (lf 8781532985775163473976) (lf 1269787)) (node (lf 102816351084699) (lf 9150639001836842729524) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772442819) (lf 1130504672680280102) (lf 15772442819) (lf 15772442819)) (node (lf 3440955) (lf 1044912086343876620) (lf 3440955) (lf 3440955))) (node (node (lf 29140078338083) (lf 963869282075574296) (lf 29140078338083) (lf 29140078338083)) (node (lf 43435608825923) (lf 136347495530568) (lf 43435608825923) (lf 43435608825923)) (node (lf 1925227) (lf 138004682096720) (lf 1925227) (lf 1925227)) (node (lf 3309929) (lf 6272640665065582018582) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548875) (lf 3375481) (lf 7010591492808599076886) (lf 548875)) (node (lf 10847144912192639614982) (lf 589848) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453701) (lf 16643981384) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941733) (lf 7231790284410349322248) (lf 1941733) (lf 1941733))) (node (node (lf 1155211) (lf 1116978478555529244) (lf 7010528450110397169700) (lf 1155211)) (node (lf 3288719403) (lf 9150548916650155622428) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 1103464381204840456) (lf 5839167571) (lf 5839167571)) (node (lf 8121147449) (lf 7305766411889671651336) (lf 8121147449) (lf 8121147449))) (node (node (lf 7748434236364146507923) (lf 1116992772475125814) (lf 7305739408983605051434) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 7896026217641687826484) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066907) (lf 1130488178931875862) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391773) (lf 8191093036038052151308) (lf 3391773) (lf 3391773))) (node (node (lf 156132597514260) (lf 1026943869403299936) (lf 8191246189211708604484) (lf 156132597514260)) (node (lf 11732412989545260630046) (lf 1026920777310109750) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 61029942616135) (lf 134702522892336) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490121) (lf 6272640663966070390804) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1335443) (lf 123154362793995) (lf 891795194960723990) (lf 1335443)) (node (lf 12416491657) (lf 1053959967663112216) (lf 12416491657) (lf 12416491657)) (node (lf 99739700883462732043010058) (lf 1117018059967332428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1076488969238724782) (lf 675614716265152520) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 774704907479523466) (lf 963864887586111532) (lf 8191237164420267802660) (lf 774704907479523466)) (node (lf 1071961176664260774) (lf 8633886968994110799916) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 186922681532436) (lf 1103492968507588616) (lf 186922681532436) (lf 186922681532436)) (node (lf 1810621) (lf 999873890375827464) (lf 1810621) (lf 1810621))) (node (node (lf 954848892909928580) (lf 1116994971498381370) (lf 8560199070791429079082) (lf 954848892909928580)) (node (lf 1515577) (lf 954862082686812212) (lf 1515577) (lf 1515577)) (node (lf 53332690034719) (lf 1130494776270176282) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244331) (lf 7453250294686092181516) (lf 3244331) (lf 3244331))) (node (node (lf 2080595991) (lf 1117019160485757030) (lf 2080595991) (lf 2080595991)) (node (lf 6644359235) (lf 9150611981338590085174) (lf 6644359235) (lf 6644359235)) (node (lf 131407143526599) (lf 1130514569493037112) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391829) (lf 828743700665794580) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000343173) (lf 117656804573208) (lf 7231871359099246788634) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 9150359765465805717532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12248998395249496195084) (lf 128657088397396) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2007251) (lf 6272640657369000624136) (lf 2007251) (lf 2007251))) (node (node (lf 1695889) (lf 98960878764043) (lf 1071947978161651750) (lf 1695889)) (node (lf 12148170899) (lf 8486340038001930223660) (lf 12148170899) (lf 12148170899)) (node (lf 14430134423) (lf 134699570036748) (lf 14430134423) (lf 14430134423)) (node (lf 3293449) (lf 8191020978444014092300) (lf 3293449) (lf 3293449))) (node (node (lf 100065692762246) (lf 116553870311435) (lf 1044943972181000240) (lf 100065692762246)) (node (lf 2039993) (lf 8634058110177997701172) (lf 2039993) (lf 2039993)) (node (lf 1843421) (lf 134701180649508) (lf 1843421) (lf 1843421)) (node (lf 3424565) (lf 8781478918390379118604) (lf 3424565) (lf 3424565))) (node (node (lf 6644097059) (lf 1026906483658555416) (lf 6644097059) (lf 6644097059)) (node (lf 55531042054213) (lf 8486466146488078221370) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755017) (lf 134703462613062) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342687) (lf 1044916484390387732) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1368199) (lf 819740897712504843) (lf 8191183115727181119514) (lf 1368199)) (node (lf 1351106279510458404) (lf 9150404801462079504412) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966972619) (lf 136354072559706) (lf 14966972619) (lf 14966972619)) (node (lf 2007221) (lf 8781415865796572561416) (lf 2007221) (lf 2007221))) (node (node (lf 1187977) (lf 12080701492) (lf 891803991053746214) (lf 1187977)) (node (lf 9002857885867424759956) (lf 8265123224305089069100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15034138836) (lf 1130496974890811412) (lf 15034138836) (lf 15034138836)) (node (lf 3162391) (lf 6272586616372495335436) (lf 3162391) (lf 3162391))) (node (node (lf 50031738740763) (lf 963886874261880843) (lf 8560181064089500958776) (lf 50031738740763)) (node (lf 9224218816401005428890) (lf 7896044233139708969014) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731139264581) (lf 1130512369261789222) (lf 57731139264581) (lf 57731139264581)) (node (lf 3162431) (lf 6789077440436839301140) (lf 3162431) (lf 3162431))) (node (node (lf 10773348923200854310916) (lf 1053941275965161496) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687899719) (lf 1053958868151468104) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545428901930) (lf 6124949611188743929864) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3441003) (lf 7453232285785140805654) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 828744800177422358) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 123151745384472) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453641) (lf 1053958868151468108) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076833839) (lf 8191020976244990836744) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1155085) (lf 10469212171) (lf 8781415881189735350308) (lf 1155085)) (node (lf 3154468903) (lf 125354795368476) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 1103473177297993736) (lf 14698586323) (lf 14698586323)) (node (lf 1121531563521933496) (lf 7453367386077380771848) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 46732801155093) (lf 102259413696523) (lf 8560118005998136262698) (lf 46732801155093)) (node (lf 105015642841255) (lf 8633895980591412068404) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956933029675162) (lf 137998776008726) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522845) (lf 6789149493632830849036) (lf 3522845) (lf 3522845))) (node (node (lf 10537361557) (lf 1117015861950873696) (lf 1044942872669454404) (lf 10537361557)) (node (lf 105015844192430) (lf 8265096208204882935862) (lf 105015844192430) (lf 105015844192430)) (node (lf 56631493189671) (lf 138001997414448) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342667) (lf 765693303735009300) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1089541) (lf 94567328481304) (lf 8191264178321450680342) (lf 1089541)) (node (lf 101166211170440) (lf 14630469656) (lf 101166211170440) (lf 101166211170440)) (node (lf 129207314800843) (lf 15704342604) (lf 129207314800843) (lf 129207314800843)) (node (lf 1949932) (lf 6125012661583527231496) (lf 1949932) (lf 1949932))) (node (node (lf 385041) (lf 1053936877918584843) (lf 765703199339659302) (lf 385041)) (node (lf 1369121227842879504) (lf 819749695282135084) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14832803989) (lf 1103503963624030216) (lf 14832803989) (lf 14832803989)) (node (lf 3187075) (lf 5534689831825006821388) (lf 3187075) (lf 3187075))) (node (node (lf 954862087519248516) (lf 116553870278667) (lf 891813885987192880) (lf 954862087519248516)) (node (lf 66524279119897) (lf 1116991671688069172) (lf 66524279119897) (lf 66524279119897)) (node (lf 123710025195735) (lf 1130507970409906202) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391789) (lf 828739301008605196) (lf 3391789) (lf 3391789))) (node (node (lf 6375596055) (lf 15436177510) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 9150639002936354357302) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 1130514569895690302) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539285) (lf 7453340371076686266388) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074117765) (lf 123154362794008) (lf 8781397861293667696666) (lf 11074117765)) (node (lf 129205167038635) (lf 810733699934355484) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 125358687682646) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 7231871349203642138632) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 954862086377865268) (lf 7453313359374526644262) (lf 1695879)) (node (lf 12550824099) (lf 11543314476) (lf 12550824099) (lf 12550824099)) (node (lf 16577650887) (lf 1103492968776024076) (lf 16577650887) (lf 16577650887)) (node (lf 3244301) (lf 6051207673089068548108) (lf 3244301) (lf 3244301))) (node (node (lf 13745439023113) (lf 119852807847947) (lf 122052099571760) (lf 13745439023113)) (node (lf 1414164371814629402) (lf 8486511179185817124916) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181492323) (lf 1130514568150859812) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 882782498147827724) (lf 3359031) (lf 3359031))) (node (node (lf 15235063971) (lf 10469212184) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 125356808634426) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638257893) (lf 134703731048522) (lf 15638257893) (lf 15638257893)) (node (lf 3375461) (lf 7305604289999667413014) (lf 3375461) (lf 3375461)))) (node (node (node (lf 40133852274697) (lf 85771235688476) (lf 7453376403172240179226) (lf 40133852274697)) (node (lf 95119232770189) (lf 954848888547246108) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 136354475212896) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 909801896485978120) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812127763) (lf 100060390408203) (lf 8191264187117543702566) (lf 1812127763)) (node (lf 34638441930775) (lf 123156845821996) (lf 34638441930775) (lf 34638441930775)) (node (lf 16644833492) (lf 1130504671472320532) (lf 16644833492) (lf 16644833492)) (node (lf 3293463) (lf 7231817308207136849932) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897410068490) (lf 1117009263874179083) (lf 999900278654894136) (lf 85232590957989897410068490)) (node (lf 12685107357) (lf 9150422830154240180278) (lf 12685107357) (lf 12685107357)) (node (lf 1603336999258325028) (lf 1130525563401519142) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309887) (lf 7453160227091591118868) (lf 3309887) (lf 3309887))) (node (node (lf 125906229436579) (lf 100060658843672) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821732469624815622) (lf 1008926169741606984) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407411962059) (lf 7231754255613330292744) (lf 131407411962059) (lf 131407411962059)) (node (lf 3162479) (lf 6789167513528898502678) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 7453340372176197894166) (lf 1335429)) (node (lf 127005875298467) (lf 963886874261880856) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259970569) (lf 14362001484) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503516619794991923246) (lf 6124994647185017716744) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81000833945388945089052676) (lf 819749699509993516) (lf 1044925280483147812) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 128653330300956) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 137997836484616) (lf 14430134467) (lf 14430134467)) (node (lf 2056429) (lf 8781532959386884407304) (lf 2056429) (lf 2056429))) (node (node (lf 83418980840614172431630340) (lf 963872580610506763) (lf 7305793452179133595690) (lf 83418980840614172431630340)) (node (lf 135802505322647) (lf 9150422829054728552500) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305051) (lf 1103490770423824406) (lf 15101305051) (lf 15101305051)) (node (lf 3162407) (lf 747674509326467084) (lf 3162407) (lf 3162407))) (node (node (lf 86322065875085) (lf 1053967664244621323) (lf 1044943972181082182) (lf 86322065875085)) (node (lf 1548473) (lf 8634040096878999814198) (lf 1548473) (lf 1548473)) (node (lf 108203214782563847118798886) (lf 16844980272) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490125) (lf 828743699055116308) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630585349) (lf 102263909990424) (lf 8560289131788860375062) (lf 4630585349)) (node (lf 127555698196616) (lf 1053967664244621336) (lf 127555698196616) (lf 127555698196616)) (node (lf 1053962173398212746) (lf 119860995244116) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 974931) (lf 7305604282303086018568) (lf 974931) (lf 974931))) (node (node (lf 647179) (lf 1116987274916986924) (lf 765703201487142950) (lf 647179)) (node (lf 3691421747) (lf 8412535047308448284716) (lf 3691421747) (lf 3691421747)) (node (lf 52232641470487) (lf 1130484879725854732) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293443) (lf 6272559594774731063308) (lf 3293443) (lf 3293443))) (node (node (lf 47830836387863) (lf 125351037042699) (lf 1071957873766367280) (lf 47830836387863)) (node (lf 12416639157) (lf 8486457135990288580660) (lf 12416639157) (lf 12416639157)) (node (lf 123160269373654) (lf 1130514567479771162) (lf 123160269373654) (lf 123160269373654)) (node (lf 3178801) (lf 1044912086343614476) (lf 3178801) (lf 3178801))) (node (node (lf 1843357) (lf 15704342539) (lf 1843357) (lf 1843357)) (node (lf 14161633475) (lf 981886979388538938) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394278) (lf 1130534361105285182) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490135) (lf 882786896194338836) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221798021) (lf 136348770959384) (lf 7305676349792728727578) (lf 13221798021)) (node (lf 8633913991695816810634) (lf 8633886960198017777692) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449747535) (lf 136353804124246) (lf 7449747535) (lf 7449747535)) (node (lf 2056371) (lf 8191102041038283653128) (lf 2056371) (lf 2056371))) (node (node (lf 1140957193) (lf 981883684142137396) (lf 8781478932684030279718) (lf 1140957193)) (node (lf 1387139475112869924) (lf 8265096202707324796972) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122609976533143) (lf 1103509461450686476) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211535) (lf 6789077436038792790028) (lf 3211535) (lf 3211535))) (node (node (lf 1261021641035644936) (lf 125351037075467) (lf 7305793459875714990136) (lf 1261021641035644936)) (node (lf 105016045559963) (lf 8634103146174271488052) (lf 105016045559963) (lf 105016045559963)) (node (lf 15369789603) (lf 1130534359360454692) (lf 15369789603) (lf 15369789603)) (node (lf 3227961) (lf 909804095912099852) (lf 3227961) (lf 3227961))) (node (node (lf 12013887651) (lf 11543085080) (lf 12013887651) (lf 12013887651)) (node (lf 125357547602052) (lf 116553870311496) (lf 125357547602052) (lf 125357547602052)) (node (lf 16712016101) (lf 1130534361910591562) (lf 16712016101) (lf 16712016101)) (node (lf 3506533) (lf 6272631657866327261206) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9740205143287027277830) (lf 954848892238331932) (lf 1071941381092147226) (lf 9740205143287027277830)) (node (lf 130303739076749) (lf 954848888547278876) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 136354743648356) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 7231952413996934955016) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 1008906381149601846) (lf 8781650069469870669862) (lf 10403094675)) (node (lf 34638307581975) (lf 9150620983040286703660) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 1130512368053829652) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490073) (lf 8781343810401557757964) (lf 3490073) (lf 3490073))) (node (node (lf 837755303000948874) (lf 981902375571374166) (lf 7305793463174249873470) (lf 837755303000948874)) (node (lf 12685058221) (lf 963870381587365942) (lf 12685058221) (lf 12685058221)) (node (lf 130307766132933) (lf 1130507971483648042) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227973) (lf 6789095454835348815892) (lf 3227973) (lf 3227973))) (node (node (lf 12148056197) (lf 102259682131992) (lf 12148056197) (lf 12148056197)) (node (lf 127007486173379) (lf 15033172040) (lf 127007486173379) (lf 127007486173379)) (node (lf 9224444023324234498250) (lf 5534689829625983565832) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3342703) (lf 765694405394120726) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 548869) (lf 3506547) (lf 909809593067372566) (lf 548869)) (node (lf 56628540137507) (lf 119852807815192) (lf 56628540137507) (lf 56628540137507)) (node (lf 1035945575395639430) (lf 15435874376) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941739) (lf 666607514862911496) (lf 1941739) (lf 1941739))) (node (node (lf 221195) (lf 1008892084880637963) (lf 8191102056431446442020) (lf 221195)) (node (lf 8707709974640019669132) (lf 8634031075386093895708) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396644407632502292496) (lf 1130480481410842632) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577650871) (lf 8560117987306438590472) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 1053942377691824182) (lf 1044928579018031146) (lf 14161207443)) (node (lf 105015777091763) (lf 6863008549512073887796) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610379350171) (lf 1103509461987557396) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277083) (lf 7231862344203410636812) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 1117012562409111563) (lf 8191264200311683235902) (lf 1286173)) (node (lf 11732412989545260630046) (lf 954863182198439990) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9003074083391570215076) (lf 1130525563669954602) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293511) (lf 7453223277486374420500) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204363) (lf 9060286475) (lf 8191237156723686408214) (lf 1204363)) (node (lf 12416508041) (lf 1117009263874179096) (lf 12416508041) (lf 12416508041)) (node (lf 58829979623499) (lf 15033172044) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911023) (lf 7231799291609604079624) (lf 16040911023) (lf 16040911023))) (node (node (lf 6346382602072256233604) (lf 94563100622859) (lf 7453340379872779288612) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 7896017206044386557996) (lf 12819226791) (lf 12819226791)) (node (lf 186922681647172) (lf 1130511267736879112) (lf 186922681647172) (lf 186922681647172)) (node (lf 2007229) (lf 8781541966586139164680) (lf 2007229) (lf 2007229))) (node (node (lf 117110136348821) (lf 1026922976333217803) (lf 8560181056392919564330) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 1026919677798449204) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832803997) (lf 1130525562327777302) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 7010528436916257636364) (lf 3326247) (lf 3326247))) (node (node (lf 12684861581) (lf 15301640203) (lf 12684861581) (lf 12684861581)) (node (lf 6644342851) (lf 8634085132875273601078) (lf 6644342851) (lf 6644342851)) (node (lf 131407277777063) (lf 1103489673193881656) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293521) (lf 7231952420594004721684) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630683653) (lf 116557292929048) (lf 7453223280784909303834) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 1117021358502264856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 9150611997831264501844) (lf 42336231399437) (lf 42336231399437)) (node (lf 1666396739890462770) (lf 6789140484234552836104) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187979) (lf 819754097556504628) (lf 891803990382477350) (lf 1187979)) (node (lf 12282405043) (lf 837764093523214380) (lf 12282405043) (lf 12282405043)) (node (lf 12618104419007622332438) (lf 1130494775330652172) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211529) (lf 7305577262904345001996) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546408279848181766) (lf 136348502523976) (lf 107757508788272) (lf 84023517546408279848181766)) (node (lf 1515701) (lf 9150548929844295155764) (lf 1515701) (lf 1515701)) (node (lf 6510338129) (lf 1130494776941264932) (lf 6510338129) (lf 6510338129)) (node (lf 3326257) (lf 828739302619283468) (lf 3326257) (lf 3326257))) (node (node (lf 2885984291) (lf 819740897712504856) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021443) (lf 1116994970222952506) (lf 55531042021443) (lf 55531042021443)) (node (lf 1908841) (lf 1103503967650562116) (lf 1908841) (lf 1908841)) (node (lf 3539291) (lf 8560181044298291658772) (lf 3539291) (lf 3539291)))) (node (node (node (lf 581639) (lf 810733703893778460) (lf 7305739400187512029210) (lf 581639)) (node (lf 26941055131661) (lf 7896026204447548293148) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 126458467762266) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 7305676339897124077576) (lf 2040053) (lf 2040053))) (node (node (lf 5436219409) (lf 1116991672695062580) (lf 882796791798988838) (lf 5436219409)) (node (lf 103916265447573) (lf 8486466138791496826924) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711868629) (lf 1103473178103300116) (lf 16711868629) (lf 16711868629)) (node (lf 3195157) (lf 8191029985643268849676) (lf 3195157) (lf 3195157))) (node (node (lf 32437673631771) (lf 136347495530507) (lf 7453376419664914595896) (lf 32437673631771)) (node (lf 9224227824150620029098) (lf 128654940913716) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15772442787) (lf 1130507971215212582) (lf 15772442787) (lf 15772442787)) (node (lf 3473723) (lf 5682272796012252938260) (lf 3473723) (lf 3473723))) (node (node (lf 29140078338053) (lf 1008905279020367896) (lf 29140078338053) (lf 29140078338053)) (node (lf 56629748359235) (lf 622664) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076604459) (lf 5460866824533992112136) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342697) (lf 6789149499130388987926) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 286739) (lf 3408249) (lf 7231952421693516349462) (lf 286739)) (node (lf 10847144912193109417990) (lf 116553870311448) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259987013) (lf 1008922871206674508) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941677) (lf 7305577260705321746440) (lf 1941677) (lf 1941677))) (node (node (lf 1269899) (lf 1116978477548142603) (lf 7305676355290286866468) (lf 1269899)) (node (lf 3288719399) (lf 117658213859356) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 1130485978969063432) (lf 6107603027) (lf 6107603027)) (node (lf 8121032761) (lf 7453340364479616499720) (lf 8121032761) (lf 8121032761))) (node (node (lf 1220629) (lf 12214919222) (lf 7453313361573549899818) (lf 1220629)) (node (lf 105015777091735) (lf 8264961099116549947444) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 1130493676490096662) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440925) (lf 8560027917512914272268) (lf 3440925) (lf 3440925))) (node (node (lf 156132597514252) (lf 1026943869671735392) (lf 8560181070686570725444) (lf 156132597514252)) (node (lf 12819325111) (lf 1035927976699068470) (lf 12819325111) (lf 12819325111)) (node (lf 61029942616103) (lf 138001057775664) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162443) (lf 6789149498030877360148) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597587) (lf 85770966892568) (lf 8191246163922941165590) (lf 1597587)) (node (lf 15637880997) (lf 14362001432) (lf 15637880997) (lf 15637880997)) (node (lf 99740291179273090748661770) (lf 15301640268) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040960233) (lf 8191029983444245594120) (lf 16040960233) (lf 16040960233))) (node (node (lf 774704907278172292) (lf 981879286095626284) (lf 8781532974780047196196) (lf 774704907278172292)) (node (lf 1369121227842879504) (lf 9150395803058917769260) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916741) (lf 1130514566271811592) (lf 14295916741) (lf 14295916741)) (node (lf 1126034063100707004) (lf 1044909887320621064) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 954862087519248530) (lf 12482723851) (lf 8781559999676346351658) (lf 954862087519248530)) (node (lf 31339772813337) (lf 963869282075770932) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332690001951) (lf 1130496975293464602) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260715) (lf 765688907835981836) (lf 3260715) (lf 3260715))) (node (node (lf 4228112411) (lf 1117019160754192486) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 125356540198966) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 134702523088952) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424597) (lf 8191183112428646236180) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074084997) (lf 117653515730955) (lf 7453232287984164061210) (lf 11074084997)) (node (lf 102816082665643) (lf 94568469331996) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920104460) (lf 136353669906516) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007219) (lf 747672308155727880) (lf 2007219) (lf 2007219))) (node (node (lf 1433739) (lf 98961147199499) (lf 7010591501604692099110) (lf 1433739)) (node (lf 12550856883) (lf 9150422824656682041388) (lf 12550856883) (lf 12550856883)) (node (lf 14967038151) (lf 137998104920076) (lf 14967038151) (lf 14967038151)) (node (lf 3326217) (lf 8559955859918876213260) (lf 3326217) (lf 3326217))) (node (node (lf 117657878806662) (lf 117656804573260) (lf 111056043720752) (lf 117657878806662)) (node (lf 1531963) (lf 9150566944242804670516) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 137999715532836) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 7453340366678639755276) (lf 3473717) (lf 3473717))) (node (node (lf 11208532131) (lf 1035913683047514136) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 9150566947541339553850) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500738633) (lf 138001997496390) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440993) (lf 6272586621870053474326) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1630343) (lf 837755296490422283) (lf 7453340374375221149722) (lf 1630343)) (node (lf 1351104630041640972) (lf 100066027552796) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714443) (lf 125359358771296) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 828737101985349640) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 12080021515) (lf 8191246172719034187814) (lf 1204243)) (node (lf 9002857885867424645268) (lf 9150566939844758159404) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136354475983060) (lf 134700106907668) (lf 136354475983060) (lf 136354475983060)) (node (lf 3211543) (lf 693631311650439180) (lf 3211543) (lf 3211543))) (node (node (lf 50031738707987) (lf 981901273039798283) (lf 8781541992974418231352) (lf 50031738707987)) (node (lf 1548475) (lf 8043618185729653817398) (lf 1548475) (lf 1548475)) (node (lf 57731139018789) (lf 1130514568285077542) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211583) (lf 7010438369321756573716) (lf 3211583) (lf 3211583))) (node (node (lf 10773348927598900822020) (lf 1116991671687872536) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 56630151012419) (lf 1117009263874179144) (lf 56630151012419) (lf 56630151012419)) (node (lf 1630361895557480490) (lf 6272523563778688778248) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3457387) (lf 747680006884605974) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 8191183113528157863958) (lf 1106053)) (node (lf 12282355879) (lf 128649974611992) (lf 12282355879) (lf 12282355879)) (node (lf 57729259986953) (lf 1117009263874179148) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503516619794991923246) (lf 8559955857719852957704) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 42334217707533) (lf 10470121500) (lf 828752495148138532) (lf 42334217707533)) (node (lf 4228243499) (lf 9150620974244193681436) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 1130494775062216712) (lf 14295916739) (lf 14295916739)) (node (lf 2056427) (lf 882780299124572168) (lf 2056427) (lf 2056427))) (node (node (lf 46732801187861) (lf 102263910105146) (lf 8781478934883053535274) (lf 46732801187861)) (node (lf 105015642841239) (lf 9150404814656219037748) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956933029609626) (lf 1130504671606538262) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178789) (lf 7231871351402665394188) (lf 3178789) (lf 3178789))) (node (node (lf 10537361549) (lf 15033491552) (lf 909835981749305414) (lf 10537361549)) (node (lf 12819341497) (lf 8412670160794827784246) (lf 12819341497) (lf 12819341497)) (node (lf 61029808136231) (lf 134703730999344) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375437) (lf 6789167512429386874900) (lf 3375437) (lf 3375437)))) (node (node (node (lf 872488965) (lf 98965106622488) (lf 999881586957221910) (lf 872488965)) (node (lf 127555698213028) (lf 1053965465221333016) (lf 127555698213028) (lf 127555698213028)) (node (lf 129207314768067) (lf 16643981388) (lf 129207314768067) (lf 129207314768067)) (node (lf 1949928) (lf 6272586614173472079880) (lf 1949928) (lf 1949928))) (node (node (lf 647185) (lf 1053936880133685292) (lf 6789167522324991524902) (lf 647185)) (node (lf 167129056133136) (lf 7822239236948668891180) (lf 167129056133136) (lf 167129056133136)) (node (lf 14295802005) (lf 1130525561388253192) (lf 14295802005) (lf 14295802005)) (node (lf 3195139) (lf 5682263784414951669772) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 117656804573256) (lf 909828284765110320) (lf 1237015)) (node (lf 1405154423445291032) (lf 12080218164) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 123710025195727) (lf 1130511268944838682) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457325) (lf 855760899175481356) (lf 3457325) (lf 3457325))) (node (node (lf 6375858207) (lf 1117021358502264843) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 128655075131446) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 134702925742142) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359063) (lf 855765298430066708) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221601413) (lf 123154631229464) (lf 765696602269892634) (lf 13221601413)) (node (lf 102816082649251) (lf 7896017197248293535772) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465227) (lf 8634112172065223917654) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 7305658325498614562824) (lf 2023603) (lf 2023603))) (node (node (lf 1695919) (lf 963869285364187188) (lf 828753596270444582) (lf 1695919)) (node (lf 12550824083) (lf 954857684640301100) (lf 12550824083) (lf 12550824083)) (node (lf 14430036119) (lf 1130514566540247052) (lf 14430036119) (lf 14430036119)) (node (lf 3293453) (lf 6124994649384040972300) (lf 3293453) (lf 3293453))) (node (node (lf 31337759301653) (lf 119856096297036) (lf 7305766438277950718008) (lf 31337759301653)) (node (lf 1414164371814563866) (lf 8634085131775761973300) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504023779) (lf 134701180911652) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 8560172032700990390284) (lf 3408183) (lf 3408183))) (node (node (lf 11476983971) (lf 94563100622872) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 126456320278586) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712016103) (lf 138002265931850) (lf 16712016103) (lf 16712016103)) (node (lf 3391845) (lf 7453178242589612261398) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9739988966106397196292) (lf 85767007469579) (lf 8191264180520473935898) (lf 9739988966106397196292)) (node (lf 130303739125925) (lf 1026906483658915868) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978770998051014) (lf 126459138850916) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986798679) (lf 74772159791112) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422740499) (lf 100064886882358) (lf 8781559997477323096102) (lf 3422740499)) (node (lf 31339772698647) (lf 9150611975841031946284) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 1130507970007253012) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 7305604284502109274124) (lf 3326231) (lf 3326231))) (node (node (lf 102814874558611) (lf 1117009265149542484) (lf 1044936275599687736) (lf 102814874558611)) (node (lf 1548469) (lf 102266795671606) (lf 1548469) (lf 1548469)) (node (lf 1603338648727093284) (lf 1130534359494672422) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3350935) (lf 675621313334919188) (lf 3350935) (lf 3350935))) (node (node (lf 12148121765) (lf 1008906378532012056) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768226848774) (lf 1026940568519524424) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411962027) (lf 7305541231908302716936) (lf 131407411962027) (lf 131407411962027)) (node (lf 3244399) (lf 7231889371298733047830) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 8191210135125922136086) (lf 1597573)) (node (lf 8486322024707295297670) (lf 1008922871206674456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 1008926169741606988) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943847) (lf 6272568599774962565128) (lf 16040943847) (lf 16040943847))) (node (node (lf 81000834017446539126980612) (lf 837764092583575563) (lf 7305739405685070168100) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 136349911810076) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 1103483072902791176) (lf 14430134419) (lf 14430134419)) (node (lf 2056413) (lf 7453376393276635529224) (lf 2056413) (lf 2056413))) (node (node (lf 99516339626131) (lf 963872584167505978) (lf 7453367404769078444074) (lf 99516339626131)) (node (lf 135801968320663) (lf 102266661453876) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853205) (lf 1130512368188047382) (lf 14832853205) (lf 14832853205)) (node (lf 3211559) (lf 8191102043237306908684) (lf 3211559) (lf 3211559))) (node (node (lf 103914386186389) (lf 1117018060974129252) (lf 1071965570347958342) (lf 103914386186389)) (node (lf 12752224440) (lf 9150548930943806783542) (lf 12752224440) (lf 12752224440)) (node (lf 108203214755541699262988326) (lf 138003608223792) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3539277) (lf 855765297221992468) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1409392645) (lf 9060286488) (lf 8781650060673777647638) (lf 1409392645)) (node (lf 1400875) (lf 1117018059967332376) (lf 1400875) (lf 1400875)) (node (lf 1053962173196812426) (lf 8634085149367948017748) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 974899) (lf 7453178234893030866952) (lf 974899) (lf 974899))) (node (node (lf 385055) (lf 11543830572) (lf 8191120071929467584550) (lf 385055)) (node (lf 3959857203) (lf 8486322023603420708908) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1130485979237498892) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 666609713886167052) (lf 3318163) (lf 3318163))) (node (node (lf 47832447000599) (lf 126452897726536) (lf 891817184522125360) (lf 47832447000599)) (node (lf 12416639157) (lf 8634031088580233429044) (lf 12416639157) (lf 12416639157)) (node (lf 123160269373646) (lf 137999044706330) (lf 123160269373646) (lf 123160269373646)) (node (lf 3211569) (lf 1071933684510490636) (lf 3211569) (lf 3211569))) (node (node (lf 1843345) (lf 15704612970) (lf 1843345) (lf 1843345)) (node (lf 15235375299) (lf 1116994970222919738) (lf 15235375299) (lf 15235375299)) (node (lf 8781695141208057757862) (lf 1103490773510832196) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359067) (lf 8560172037099036901396) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1105927) (lf 1105944) (lf 7453250302382673575962) (lf 1105927)) (node (lf 8633913990596238000266) (lf 9150395794262824747036) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302214727) (lf 8634085152666482901082) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 8781397851398063046664) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 1008905281637974068) (lf 7305766428382346068006) (lf 3288473613)) (node (lf 1387139475112869908) (lf 8412670155297269645356) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 135804653068439) (lf 1130534357749841932) (lf 135804653068439) (lf 135804653068439)) (node (lf 3244303) (lf 7231799293808627335180) (lf 3244303) (lf 3244303))) (node (node (lf 1261038683667218452) (lf 126453166161996) (lf 7453367412465659838520) (lf 1261038683667218452)) (node (lf 105015911276715) (lf 125356405981236) (lf 105015911276715) (lf 105015911276715)) (node (lf 15772475619) (lf 1130496976098770982) (lf 15772475619) (lf 15772475619)) (node (lf 3277113) (lf 8191264172823892541452) (lf 3277113) (lf 3277113))) (node (node (lf 15235113123) (lf 98960878764056) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276495052932) (lf 119852807848008) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908965) (lf 134705073340496) (lf 1908965) (lf 1908965)) (node (lf 3539301) (lf 738672805482364950) (lf 3539301) (lf 3539301)))) (node (node (node (lf 9731907717) (lf 963856091224653852) (lf 6272640672762163413028) (lf 9731907717)) (node (lf 846771849111306380) (lf 1116978477548535836) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388905489) (lf 9150639029324633423974) (lf 44535388905489) (lf 44535388905489)) (node (lf 16712130775) (lf 7305739390291907379208) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 1008906378532012043) (lf 828755793683021866) (lf 12013707411)) (node (lf 65424633159703) (lf 126455380754476) (lf 65424633159703) (lf 65424633159703)) (node (lf 1558297154224275530) (lf 1130514567077117972) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522841) (lf 6272631652368769122316) (lf 3522841) (lf 3522841))) (node (node (lf 981870491076804746) (lf 981902372551442443) (lf 7453367415764194721854) (lf 981870491076804746)) (node (lf 12685058205) (lf 1035927976699035702) (lf 12685058205) (lf 12685058205)) (node (lf 130307766132901) (lf 1130512369530224682) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162439) (lf 7453178241490100633620) (lf 3162439) (lf 3162439))) (node (node (lf 15369412773) (lf 12482723864) (lf 15369412773) (lf 15369412773)) (node (lf 127008023044291) (lf 1053967664244621384) (lf 127008023044291) (lf 127008023044291)) (node (lf 9224444023324234498218) (lf 5682263782215928414216) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3482023) (lf 8191120063133374562326) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p35958 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8436492d925424afc9298209193235fc00292ef00f54afe15787450f961e9c96c8d2d1ada4afc64b5353836235d295fcd730d32116420a924d091206c42a28d75252f11d429f4d0fa4e20aac34b869b072a0bc410d83190c5a48e42398475044a08ac94f8d0f05721d0440586b90de24a5c1469352a52f018c6c38d7f257e06d494b535380c60aac34b862d08ea11cc237808926964a9c0da923d1ba232dc6ac8ddb01de071c01d935187520052687d29f1a260a341588d251a3e1d046878c8f082a019c405803b0d9201ea998c46508c24cc29a7c0e925d14d3607e923ca64f1a6c993534980d64d229a5c6970c5a11549265349861e053299bc0c524e61caa394c81b0e51331699b8cc519954d1e34c86971b0647d46bf534581220a8c34d869704ba098c9475343818a4d069579252a67f202c390533d9a2633b464c933b82aa050299cc0e301be321a99bc26b04ce352a99ac80b0d914c660329318a667179c6b753319ade47d46b6532f80c603149588148a65b1a6425d84bf0a8635d2995c0e701894ca64108760a64f0d0c1ca46bb8e421aec3fb8616a64b072498f532385264c1a990c03f256d4c7e124931d8e564ad41594cc584ca331298dc04d23914c6601c8076a62f1a6c32e865107360c9c1ca53159ade165c6e55313903a1b4a988c2f124a54c3e34c86971a5a34f42cb91f51a714c3636d8729018a05b4126530b9b9e4b2c6f053098ae6497e323925f0fa94c1e06286db0d6b1ad4982c73d056d4c0e02a80a6a5db01ac02592eca603022403281c925a64bfe12492fd8e3e4bee40e872aa55f4abc39052f980ca4b4a965c47125954bde07380df19b14bd6062809d25e71b6c40d86d0a5e3015c05552ef882a3612976c0e901014bae13582b2a5d3023402580a6a5cf012c02681aaa547118c2338dca8d831e2406286c10dc91afe38e87250d6a1afc362878725454b9636f80c4a5c7031436d86df0d6a1aec362878325474a8c03d52e190161e0a96fc27504b94b7638e92d2a5b71c943e58786a5b301940338d6ca5af082c96ac1c304c14b4e0e4820aa5a301ac04052cf81ca3672966c3a9097e0fe2965c69925894b260168260a58f06f429f52c589ba150a961cd9923ea3652927c08f249d4b068fa8dd0a57f03bc07a923d1a5d4af669c91f51a794aee03180e302b2031436d86df0d6a1aec36286f1257301dc0018140a56f026c15786d3256b207439f52ada55a0312959c80b0de14ac637892af90161b7a956c6e123c20502955c2b525531afc3a252a7a54a35040da8d0ca54b06b40d88d26a547001c1f952a1810e0224697529f81ce038c6595249811a0684924475b8eb64a7640d86eca53701dc94cc0c52497492c3625297897e052294ac293056d4a4e3fc8706a5231a6c34b81d704c14a3e147806524994a3613182aea4c7498c38e528b835a0502944c19724dd4a1e01c815b00ed4a161789283855e47bc104528190361c7293fc81d0e0549f6350869d0d361a5c142828901220a8c0e88260a4f7115c6f2527990361dfa93bc0c524eb1c0c939c81d0db949c634e8634a4b7031492d86e2a4df1a6c34c926d811e0602922c65d0ca201ac0368327248949ae07d814ca4d31bcc3fc8722a4cf050403b92658dda498e40d86c4a4c32074373525f9042200292ec69b0d2e49560489254a3ab024c8ea525b8412496635f87248fd7207c3f552578e4a031435f86e2a49f1a6c34c924ea4ab0a8c12e525383920822928c54b0a7d493e0818184a49b0abc062873d2497206c36d524980a6029a923cdd323ea3772922c69b01a60e52921c0cb0729490625b8130a47f07fc8f9523d8d361a6491dc08f030948e634e8638a45b48b43b0523783b2076c332523582d20632919c2df101e1d2e40f874aa46319b491844c38cee0fb42615231858e0bb2917d1d900651d564108754a45b20843a4522b891e12a2914c13f0605201640286468f7f1c3c3d7c8130f5d1c2e3df88210e151bf633385e30d291b0e36186fca44f1a4c31b52258bae18da911c5e30c7148863e287d30ed1487e2f18630a43b1eac90dc8210f7d486632387c11026201290bc7ab0f6f20843db521585be484e3a886c30f6612a2908c2df241f1c3c3a6c8130e99483631786aea41700b40178568a41319ec09f84c4a40f0dec357520585460962901c2a104b5480624684a6a3ff006c01783daa3fb0da48f6809103a20a8c12d427383a209cc12c51fb89ba136c08651f98a4607028fbc2e501fe04aa8dfc3b7237d47d6049846b076e11028f9c66d068e0ddc17551f181f604aa8f7c71d10361cf21b6c69b06e60db28f6c69b06d91db640d876ca3d70de435751e9819a07028f3c06f080a1a0c20151e581da02028f1c78523c31fe437951df8b4616a433251dd86e20b2417551db81a2035401951d983a6075433251d780de11ac20151d588da11028e9c2e90255474634984f4a39f11d406c51cd88ae121a8e5c0ed0381472607691c780d202028e2c0fb0259470e34b869b17b14706241877f10361e828dfc09308d610e28deccaf09f632da8ddc06f075e10120fac20103ea00ca8dcc2a504b946de0eb82588bdb109c2f651b5901e1f5e40f87d6a367109c28151b18b6e46aa8d7c10b02fd46b624b8499006546ae0eb82a1043d46a6295849109fd469e23e83ed0841) (ReplayFast.packedGroup 6 0x82a9d9c6b5041d200e40f88030c8d4ec698b8dbaa74701849d153af86a20e1a9d6c45724994eae2678db2a7530ebc20153a780c201f29d2c4bb0a8a14f29d1c03b00ed4e862c5862ca73f0a3c698539d852235ea6c8c297051a36429cdc5b70c59331e01b8039198e4d84674539980c200f420e8078a6631a6434b9330a72f0a7c6c55395a6f21a7431985b71afe36546d982972727038c15b526780c24ae43e587250412003c0029266a573018436686f525714abe957820ea72303141c586e10ee71fe43b9538f9b220bf468a538da5661c12939c015018a49cc35b538b8f961cc29c4c0fb270f01ac269814ea70706bc04393828efb202c3be53858eee1e229c1c38702e24e063ba937f8f961c22979d2f301894df636e80c4a4eb0d44062927502e14dee6bd83511b214de60488b3ea6eb018406e9374a6ef055467a5375813601e49b7d3350da94dae07a8140a6d31ac45fe4501892214ac28053678112091a59fc6970d362cfa3b1c81f0ec54d963fc872ea6b31ea43bb86d8a6a7092404d93278e621f2c36b4b3f83ae0a841304a5d93a227b459f811314b927464e88111022a2a1a4e8ca25022e2742992d35d1909492e062924b00f120464098810a5ff1b8c06252d59a6a493c68c4d179a1a4d3467049d99a2e493c69947ad903e1eb24ddc2bf05bd22de15f8354858b0b144ec88b713754a4634e86971b1f18b4687c5d90c7106066c886990d2e1a6c0c28181251200b407e818719a633dc04280df007e026c369881d0e7e0abc145828d04c235f245bc8b70d421a6434e86970d36343c1cf8185251200b4142828904c208bc152863293770b144ec8d351a1e34c414886a10d3a0e7c4dd8d2f2542363c1408d2d045a0724648824901c64c724ddc9bb054a49c2922c1c91b4b4bfc92949bb93b20b146d289bb1a59369645b92911b1f1a8434e8d0f0502350e110839e9a1f1a5c58149bb858a22dc4ec86a1073e0d0c1a689ba916f1a8434e86970122023414288b6937734c44ec8d3505220b144dd8d0f0e3a206c39e82af01ce34fa4ddcd3113b234d414882c50d421a7434b869b05fa2c0c4dd8c851a1a053401682611a5e0a04980822f03f6350c2e48c7a9a1f019434b869b24a6082496a8d2e93b30b144ec8d311a1e34b4147806519b249f4046927126b61a5c34d839b248a03ac1ca80d905e211bc69e8d3f0116039c99282af1a5e1d04130880b03861c841044d0f99b249f4046935b2522343a4ecd35b0d421974328869d0d2e1a6c047924f26d24d3491e9327005a0c9c13092891a1e0a144ec8d1519e2055c6c74d2b90161c8492942c5858a470a3b0c1c9049a1cac373c81d0e7e0ada162c2630cba1944162925d0dce1d84927936926ae0c9c9ac8d7b04d248e41128d4e8ec3098c162925d1a5e4dac1628d2b04c649746978d3104ce3304046936e8dcf0e6c162464b857e0b72162c64b1b2236943258d35249e34641318b151afa0b143b088210e9209941338cd326c233dc07886e7057e0b741968ce29b4b192c162876110421d2413186a105e20b0c9b39369162a35f46d28d67073e08849a98d529b4b0bc49b48263162a35f49278d1905ee36949a9c2651b212c5604786970d362c526d2cda5011e098c34b869b1aa60b741168ca31b224d4c66982671afa074412f535381c64d8c9278d1926c233dc078815526324d4c9b253698d364d7a9b3c2f10c961a6c69a935fa6b60e52325c2630d2e1a6c9b3864b05e226fc4dd93691a5e097c01681d71a5a0bf40a68d0c962b097c016923c8c970e0c350839f06861a5c5db42c58d2e0b141c1936706b20b0c15f937526be493c04786a10c961a6432e86510d2e1a6c1928b1505da03f40c2537584c61a7434b869b1a5e024412e82a50c694dce92986b58d6a1c729b8c343073d4d9e9b482630d2e26fc9b38d3104ce33049b7c0eb26db0154055536b84ca34c29b4c3830d420e7c04786990d2e1a6c1a68c85030206f49aec6b118e5338e350839e858b0d541ab82c505860afc373c23f0dce338c9ae8c9125d233041338d30a6cf34c41328d2aa5d3012c07491c699c7098c69a8ca326ce334c074819725d11b9e34c869b19c634d4047924f1a32061494480fd19a633dc06e815526c6018403b86c7103a1b9c9b28cd326cf099c6c85365811e1a6434d936119ee04640c38180a6c3023c34c869b26c14d8e04786990d3600dc01c8cd319ee4d8607e819d0305338e11f935d0d2e4d7c1318d3104ce338c660535f86860d1c58a4ce38d42192c32e86971a664d5467182ed02b627b29aed35b0d42192c32e8697269a493c9ab932705da33c468a8d8f02ae27b29adc2ab24e14d669448ccea6af493c32e86510d3649c41559327072a0c9c9449239044a33129aac0eb24914d4e373881d0d8d46f669785e71a79352e8de8c9099b31a6c93882ab072a49741cd8d0f24e20aac922865d0ca21a5c178832719b211cc31685a5047608dc076804f0101336695f8d4b01b6037c07392ef01a24a7c66c804b01554bbe32c86510d2e18b42ec85c0a57f0a341478d5e9a974b6492792a10cb21944157874110161c6c39092bf1a96494c6b28d2d25de170407682311a8e071c040931b006a33a416d81eaa5df1a5c316934b08ea4d4a6a5d2d91abe35fc10782090b2607146c482311a954afe15787411016)) (q (ReplayFast.packedGroup 6 0x1b7c40587830d321a5c34d859707f212ec2a180d704c2070c92b53dd8d324f3e238939d899e150a93dc29f010e06bc03080c50dbe202c3c186991b06357c93d8d7f259611c49ce8d12a4f7165c6878d849abb05ac96b8ddd24f6362c0488b3f1aee0e0c6de81af010e018434c80c50db61b7c40d880b0d8a1e0c6ae8dd3259611c4694939d8a8603d417e84bb265d35761d48d5d25bf10546f24d5d8122018434c86970d360fc403d84bb006e00ec2a18cdf1aba035c96f52d7835e021c030847525ae4de4154939b1afe4f649e7878310161b7c9ce80c4a5af1a6423a854327424b5c26793d8a7b70bf493353d9a7aa372c22b8dcea7ab117c22c8dd6a7430a4414d8d60a5af11d40d7808700c21a5c06286df10161e0c39093cf27aa35fc96b82a527414f5634c84750a8612ec0d7808725964f4c6af93bb1a254f4e34e8697054a18b42d28638a5af018434b869b1ada35fc04882a525ad4f3e34c84750a8612ec030869727b20ea41fc83f10b1610549ed862ca77703d417e932ea687024c34c86971ab20e8421f52f1a7de1102967c0e3259d4b8e01b809ea54b031437192918f961fec30d416ba4e21a6434b93dd02d5372699a872c9b5b038c22f92e282d736b46ed808700c23784072845702d60a2c1558d9f1b7606bc983416b82d64a42687c45700c20ea46874d5980c2343e20a83f282df18b434e8d0e82d736b46ed8de101ca018434d80d1019a11cc6e883a9082a4bc46dd839505e205ac6c3816f017e4a9418c8d7526e6367a0b7c4151b5a376c072816f010e01846ac84571b9135661468d9e82d71a6c1ca82f11bc2039404380610d2e2cfc1308d75038607446ac803b00f61b1440d86b3002a05ac9a152f19b5a11cc6e88415019a034422b80e502de021c03081af2776361c14b8dc9818a1b6c36e881b103a1e843958485084e110c222824b1b92336c13192f0a777018434b869b167e09846ba81d105364f3c6ac53b181c603746674db181c611942c992e29b5b36b414580d7019e13ec0d880870d321a5c21e8db0a51f206c3d084849b6301846eb8d9901ca116c9834dada52236b46d884fb0362021c34d845508e611bc6e58db527d2375c1ca93d501ca0bc407a84bf265e0a346cc4db189f606c404386990d2e36c49479351812610f2947cdb51bae360c072845b01222cfc6b793451b3136c604386970d36034422a846f1bae4a3c6c14dada7c236b414b93b109f606c40b7808700c21a5c9ea8dd701ea039422d80c50db61b7436f881b103a202c36287a10e061cac3c1872102e236c4316858b2776372c9cd8d6f05fa07241084db19bae039406880cd08e6372c20a93511b62091a9d8c16f1b5a0a5c9f084fb0362021c03086971bae039422d80c50db61b7c40d880b0f421e0c39093b10c5a162c9dd8dcb27364b4c6b753bb88b603940308415091214ac1fb53b1810e13ec6eb80e50362018422d80c50dbe202c3c186dd103a1cac38186db10361b1403580d1019a11cc6e5841526a2091c6d8817101de00441f884bb029d4d4603093ba9b63061c13180ad0d36335c04c8bc89b5b13ec0d880871b5a4f9c9ef93469b5b1a5c34d8dd71b06116c0488b3f04c24f640e193e482df05b40b793d31b5a36c415593511b7536c6693869b26a236ec1ca82f127620e6c9bc8d9f1b62361c0718159051a4fc695c87458f961d1415b53ef804a03626d6c6990d2e4f746d653e188de4a426d6d3e109f64f4c0b680870d364f546da8dd705560e5422d82f1262e0e6c9bc8d991b5a360c9f6c28d25754f4e0b7816d0d364f4c9a88dbb05560e5418c8d7505561a6c1ca82f100c21a6434b8de101ca4d0c9ee8ddaa6873784043845727da4d0c6c353ed9bc2115c04393451b3d4d4604386970d360d446c38091167e0a949f382611aea376c0e181d10536356401d8de100c21a5c072845724ae03142c586dd0c5a207423986b726a237429e9d3e109f605b404386990d2e4f4c9ee93e99bae116c9f653d3a7de4f8427d816d27d24f4c22d93e71bad4fbe0b684fb27c211949f480870d321a5c9ee93ed80c21a6c6da8dd7055603941ca82f1063235bc9a1c29526854fa634c869727ba4fa29f5c0eb01b14fa604386970d36360c6da8dd701220a8c947cb3f04ba03946b78263251e36629f0c4fb02da021c34b869b06a24f849e98091167e0a9413081c327ca4f9e34d80910d2e0a9413080310d3211bc22053e580c21a5c6e58dd71ade11cc072845b053618b49f1c58b24ad4f861a8816d27bf119427d80870d321a5c9ec93dd812611bc21e53db854a36129ecc0610d2e1a6c6c18dd701222cfc15280e504c210546b781d1053635549e7c0c500764f3a9ebc4fb1b3d1b9637280c497b30d4434b869b17b14f5669384fb1a41491e34c8697248d4f4e9a384fb1b0d4f4606293cf8db6206c362807aa79b05540a153cb80c200d403d51bd858a46f46a25397852e4e5a9e4d3350f492f662f38bd8a7371a5c9cd442b852e0d44008801302ea10ac12652e3882e018497153c784ca0aba9e2c4bf265d4a8e9518dd308be37729e1c6db01894f0614693bf8d92202c9dec741056d4eee002807aa7734c1c9dbcd91052235f295ec6990d2e118423292bca76b0adc6cc4da39b4616946ca4dbd9b7a0a7414f8d669b7b35dc14d8dbca5834b046ed5257a4ae) (q (ReplayFast.packedGroup 6 0x337c04380612772200a6b5d3331aed2ef62158bbd19be021c0308dbd018a1b6c40d873d056e200a5dec42b19be2ef268cc291260d337e0d78db8977b2ef46c893dd10052ef6401842b0d2e1a6c6b98d851b720a6c04882a504ba06bc1318d1890073674215c16b0d32197432886970d36200c22a80c308b2117422b8cdf248e35ac2158bbd23ea4b2c6da8d6f1afe4b5a5dec45d08b2115c923845502d61a6434b869b1b66372c049844127ce49041d883511b82106c5de4d7f865634841a882fd16dd354e34c86972585200e34e88030c69346604380612499200e9e5808702ca1a6c40182ab072a0bc45e88d1926f21dfc186831908ea11cc6d592a71a3e4fb46bf4d1997a2346421592bf051e4f4c6b64d198d360aac1ca82f1010e018423a84731ada374414781b1268a03149a08d7e97a3365423993d317b210ac9d98d7a90074f2c0b586990d36200c9bc877f08e6368a401d3cb17a21a649bd8803035e06b49518db3258a3462401d3cb17a24dec04380610d2e4f7c6d98d6727a60a3c6be81c9262a18b406780cb249a098c133826519a64db46a947e390061f8a9efd3cb17a20a449ee537b810e018423a8473254635b46d9829b260d2f460b586990d36365423993d326f62f429eec08700c24c1a9eacd9f097e34529e7c18701514f2e20a816b0d322fea9ddc0d701a21a5c34d826104ba070c1319282a7670a546b052afa696090c95753ab88e6373a960c4751bc14abe34c869b17a1368e6d98da31afd4a8e0d781b11b7549ee00280769ba74abc0624dc5852a494a6d1c35117a11e4640e879099bf1a6434b845b08ae4b023c4c061018a1b6c40d86c500f6001492b416ba59e374c3c4816b24e10fd606292b1028505ae1fa8dd30d3a1a5c0b5828b0c5a18e42e385a51b460a3c6b6416b9ba60fd40b5842b80c21a7434b869b05560e5431682f10c72162c2e385a51b464ecc6b6416b87ea05ac34c8dd30a8610ac9d543f59ba60fd43c4d2710eff1a7434b8cde87eb49c43bf86991ba61a5c9e593bb08be0fd4208927b012611041d88dc487eb374c3bf816b0d32150c25d842b07ea0aac6dc43f5a796018434b862d0b163674951878907e94f2e6b9828f1b394eee3bf816b0d32374c2a184bb0856018434b8db9055618b42c592a31b3a0fe43c4c789056e1ddc3a352a387420ea49cd8dd69a8f031436d86df1036202c36287831a8e0fc23bfc69902d6374c29f85450a8612ec2159271082a116403092a305561dfc1f883a107524e6c6da53b586320e52951c4590d2e18b42c592a2a7371a6434b939581261102951c3f70eff1dfc40d87a10911374e0b5847524e110ae967842a9ad71a7434b845d19be491a21ec0930d321a5c236844107620e840178025052e021c0308d731b8a072401e841100f61b1440d86b30e3a005492980f505e20534692442b8d3205ac21e842a8e2f106c241442b82d61a6421584550a864f5438b84cf1b952f66154939a8e2f05ac21593d508ae1a6422a8543099e373a215c71702d61a642158d6b17b24f3c6e54d6b88561c5c14b8087035e018406286db10361cf41c1816b0d324a8c2a184bb1ba64e546b593b525be372c9658d20a72b1a5c154862d0b4e4e526e9c6992546150c2678dd2a76b1a640b592a30a7e15142a184bb0e2e0a5c04381af00c2031436e881d0e561b6c40d87a106a214a46b581c9049a109c96f91cd274b4c2c692531580c24f8a96fc1af010e4eea951c47108ea374a93dc4151bad10ae215861324e137760308d47800e01ea215c16b0d3a1a5c6a3842b1bba11d466fc2a90c5a169c31c442b8e2e0a5c04381af00c2031436f880b0f061b7440e872b0e0605ac34c842b19be035c154854309764b7c1f84d478e2e0a5c04381af00c2031436d881b0e7a4ed438b8297010e06bc03080c50dbe202c3c186dd103a1cac38186db10361e8439e835102d610ac95182b71b39337e38b8297010e06bc03080c50dbe202c3c186dd103a1cac38186db10361e84362835102d61a6434b869b085649ec20a8d4707e2109c22284bb279624a4125854304c6033423a80ab19bd4a8e0308699082a351c1f88427097609342a181c908ea35da93dc0610d321a5c93d854309760fe42c5862d1bc949ee23a8de49a8f018434c841507e24e94241471782d6351c38b5241884a4d1c6aec4591b09351e34c843d88da024c34b843c8e2f05ac96b871727ba4a8a38bcd5d053e06bc0b5808700c21a6406286db0dbe206c40587a10f061c5c9bc8d831a8e4f3c6bf4d47a6f2018434c83a91b0a105424493a507e11c5e6ae816b24f61c5c0b581af010e351c6b5c699279e35b26a3c29f00c2031434c8d4701a6035c2a184cf01221b7c40587210db6206c39e829f00c21a5c34d8d951ad6098c12f802d0386082417882fd029a347a6b5c29f0565351e04886990d2e1a6c12e8263279e1b6c40d873d053e0abc6ca471781220a7c04381af00c2031436f880b0e421e0c34b869b07c61c5c6b793150416083c0e1801305e20bf413083f91a42034c25d81528e2f021c03080c50dbe202c3c1869907524f7c38b80d70a8612ec1f884151ae51c5e04886dd103a1adc36d881b0e2e1b1404380610d2e1a6c12e826104c6007401681c303a2351c01d801503d601ec07982d9082233a49208d6aa7bf0ea40488061018a) (ReplayFast.packedGroup 6 0x34b23c1c42b0f0633b69ad8cc7a49e4c5c215478382d634c469e8d2d0f06115c69f478382d634f4045842b00c21a6c06293450dbe373c697880b05561c849888394885705ac34c86970d3610ac69a808f030a00bc3c1843f1b691e0e0b5842b25aa34d434c869b011e061407e8cf702aa34a49b1808b0f06359c9bc8d5d24e2331c66981b51b7633a623a877e99a7018494d4cc788aa117c5ec8db28f07022c0b5842b25aa34d434c869b011e061407e8cf702aa49bc0c38d2926c64c64363881d0da636e49448cd3088a0272215c42b0f06200e401927099831054242480388de1dfa3c1c42b02d61e0c5b7846d1ad51e0e9d086970d3210ac8fa8093084a05ac34d87831aa634e46b680e3249e061407e8cfc8f0710ac9d086f30d2e1a648fa80930cba194434d865b0f06493c0c2832b005e1104685846d1a4a35cc6f084e305fa12fc5d04783a7421bcc212816b00c235146988d2d261e119c071878327360ec469b84110f121afc005820a8f0705ac2368dc11a7d1bce34b869923ea05ac030846f27ce4e6c01783b1247a34dc6988d39254200f420880e300f61b1440d86db018a116469f442ba4e210ac3bf842b1ad610ac3c18803011e493c69486990d36061407e8d03054a03bc9d08061198e150c25d8ced1abe34446748d6f011205540a186ed0de6206c3fc86c50dc233040624ced88561a643c18803011e493c694869b030a008407e802f274233b42028cfc99db10ac34c8cc70a8612ec3c18803011e493c694869b030a03f468182a501de4e84030858b19da4b4c04481c90e4a4c543e586cd0dea330469082fd0291330622b8cc0998f10ac3c18803011e493c69486990d36061407e8d03054a4e840308cff1abe331c6888ce91aea02240aa9331253533fe21587831006023c9278d290d321a6c0c2802101fa340c152802f274233b467e840519fe072404480610b164c5496984610e4a349c68287cb05fa055495c4d03a7421a7434b862d0c7216946b68d6b19fb347c6c88cfc99db33b46c88d1290074e840b586991a7a34e49ce816b011634c4071806116de350495e93068f0710ac3bf842b1a06493c6b58d290d321a6c047818501fa4e843c182a5100635bc67fcd2119fe364617e815524cd35ae0b5869924a22dba694d2892761200e1d4845f01164e8434c869b011e061407e80ef249e018406286db0dba1b7c40d881d10161b1435b86f10e42200c6948d1119d24cb49e64d298d321a6c047818501fa03bc92780610392005401c8ce105fa494a401c6990d36023c0c280fd249e33b468988031abd340e215816b1a7a05ac698869924a205ac22f808b0522038c0308b6f260d1e0e1f192ee885705ac03086990d2e1a6c06880d708aa11d423992cf16de10ac9278185005a03f41308d5d0f06372c68f8cfd011600e40aa929a8f071a6c06b869701a21a642158185005a09846ae80fd249e05ac23a8b6f01aa1e0c681858b0b4e34a26aecd91276e35ea694cd291bc636146eb8d9d011236b2681c65d0ca21a7410f863904520c923c1c69b01ae1a5c068869908560614016826101fa03bc927816b08ea2dbc967845500c24e846b58089018a1b6c40d86c519821e0c6b78d21100633fa660d2cf1ae63494681880382aa4c623c1c3a908aa4e840b5847516de4b3c030869b01ae1a5c0688699085606140168261249e03bc07e8d6b0112031436f880b0f060b1420a8d291aba0fc42c592af27a910ae0b5847516de4b3c2398455019a035c06880611a6234f469f8d390522022c401842b088611142c58d371982015c05582632695373e0b591bc9b1702249974d6b88aa035c068806100e236546af8d1301160bf406292b1267934a620a80e508aa035c0688061085636546908cff011200e40aa924a9a171a6c06b869701a21a640c2802d04c203f4077924f02d60b1432e8651065637442368d0b036634a469085e71a25342e9cb80e508aa05ac16280611b9e362c04480c50dbe202c3788d6b00c2165c6948d0b05fa4cea6e7c3e30ca219642e280e508aa10ac6b78dcf1a4137461f1869b0d2e034434c8185005e10fc23b4dcf85fa2eca6c5cd8b0b2e357a6e0c16b1a8a34b42cb83e30ca219642e2829f01ca11540308b6f08ee26cc06286df10161e0c9a14dbd8536357a6d5c15500ed35760b5847516de11bc22a80d10d321a6c6ae8d3d1bb635bc92781851a4203bc17e93c49b4749e43624d9582d61a6434b869b1a7a360c96481849abb05ac162842710052dbe0d981b71a4e493c6a0480381161054030843d818a4a3c36d442b80c2022c3608d0e82df49fc3c0416ba59e49c4401816b0d2e1154155816e82d736546ae880308aa10ac0b586990cba194434b869b1b721dfc1a88d73087a373c8fa8dd708c24e9498582fd06562dba21ec80308aa1dfc215845f08ca375c21e8de09abb35746cac80308561a6434b8de508ce118c6e791f51bad35764018bbd1afa35749a3842508c24b5c6c34bbd88aa4f9c9e993d89007200c9384b3f80c24eea401cbbd100610ac34d82ab072a2cfc1468d9505e2021c6b983190efe34949d592c101ea06b49e24d9590062cfc1468bbd1aff1a6c6bbc2ab072a0bc466fc06126e52cfe5de82ab100610ac34d839505e2018434b8d8501222cfc92e82611ae6098c0e1828f25052ef65de93790856)))) (q (q (ReplayFast.packedGroup 6 0xfbc25d858b08aa4524667c06f08151b8e14d8065010e1b8c663c35103921dd61268d2b0e591b8e14d81af1ff639a4071926702aa3e6c298c29b035e021c2988cc7225514c607a829b00ca06bc043838b0ee21dd440587cb0de21b8c0a4853101892f66870914120de44647478f4f051e021c5e8c1c901c6099c98f442997a210a45e2d04f20c63be482f806505360214133924488532f442148087035e2f140d7808705362f64882900706a2072407a8ccb82ea32fe565824c97b30a6c0d78087197e038c1208bd924ce05547cd8cc5198f332c2a58cc71945332e032845508e211d46e991230b2e44ba663c54b053606948f48541225212ec26792df08b2448a662cf9b174a146c28b84a3093612542a681a5025e0d242774cbf835e021c7348e2b06a24ebc07a938102e9328e29f8541093614625ecc29b00ca021c7fd8ee306a2494c13392fd04952f465e8904f05fa3f5a5e8c087035e1b4c5e2d0c921763fb478d829106a203d4133817504962b2e9b287068da7021c14d82fd200e38ac7fd8ee301c60d440e48267263a0932214c429157606bc3698acb219242ec72c8fed21aa0a440718159275e4ae45dec7cb0ee92b2e0d7829b15962dbc73a90071e72056406e926696df0a6c0d782411ff639a4071815924cd090614d8065035e09049d74acb853601940d78087221e404c1a880f524a605d4392d37f0e492b26356839e957743848a08e8f203a45643cac28f01c61e0e0ac86f3835a1b7e17b92668da71b4c7f682f521a91b4e17e82f3202510a6827906f1c7e418c8348fd705360bf407181590366499a162c7770f29091e368818590361c02050c6a1073e091c927816b014232bc6da8d991a42089c11693a100c635bc6aa82fd038a082439287cb0dae4a249378cd7030e060604280df04d6010404d40a182ca0b14927808f0d421974328869d01161b4c113822d06561bcc944926f0512061c0ca8b15030a1b7c0508cc5037a0604045869903664bdc926845508c210a429f8d7505fa2aea050c1850d3a1a8414486f30cba1944195808b0d3235846788ccf1a9e35ec9c7804504d207141048abb0e4a109c3e586d701411b7e68a8cbf19c2331406f93208da705ac651808b24de06540c39289249e05ac64e8c8f2672321c645829100c606cc01f878301361b4c40e86dd0dbe32ca3c1c16b04c6099c58a8c988de7018c0328d10848f05ac35082470f061bcc6484783848e05ac35087830de6328a3c1c2470d421bcc5648351048e4de435092711596350c0b58c9d0d421a6434e869b19260a043c14b3f80da0c440a64acb82d633a46a54ac9848e4de40b586a119321bce113839e8dc34cdc12642478d3a091c31a86990de5091e1238d3d011634d469693a11a7e34d45b78d3100ca350437086db10361cf4563c0e7056d276604891b8848f091c350839f02d6328c34e82330c71200e132924c848f091c938478384ca2b2a215c0650415091e34e86a10d2e091c04882a50d36097413081d1051203ac01193a1035e021c5de80d908e64b6491c878308561a6c152869701220974131929f24991e0e0b58c9d085708cc6714247a74206bc043816b085632bc6b78d8300ca07241a892e9048d1b86073845b0189091e6c18d990d421a7434d828519ae099c06f82470e56207436e80c51bae2b2423c8ac688831b84062442b88561a6422086f388ea494236fc4572655110697486a10d321a7434d828508820d4437986df1b3a378413384fb15951bce350869d050a1a6434d8ccf19b613ec5658cc5045a338a36fc6990d3611145648bc504ce4f5a220c6991996361c6c284fb088a308a215d3a1035e021c0b58c971966326464e806501ce115c1a881c9018a1b7440e87030e56091c131826704ca321c649808d00aa4d540758c8b014e03cc0c38170848334ac3b84185830a0a5c14a8d66830b36f46be416b830a200c0b54185885605ac9bc8185251249f45e8816b085649c40c2808f054e01b4937869b072a06e406c84750632090468a81b51b3d0616215816b0d360a9c1ca831926f209049538ce91b9d05ae21586990d2e1a6c36f809302d6493c0c2802f0882035c98b416b8dbe024c12080b3017e10ac0b586990d2e1a6c6968d310de634bc151839504c20bc40188b3f08811bce0b58d311a5a49c412080b3017e35fc21546df8dbe33b421546eb8ff21baa36fc241016602fc215816b00c21a5c34d8d2d1a621b7c048925d05460984131839503864a1236fc16b048202cc05f842b0d36373c6bb8d2e84830904401824101261a6434b869b0dbe0614017844101ae331a36fc24102d634b4698828f0de649c2120d2cf08561e0c34d82a7072a0c649bc86df13b249bc9a6818724e24a2493e8bd904822f469ab8cd8848302ec215816b058a33c46bd8ccf17a2367401c8155048210549ba4bd99a2a0a3468949d982d634bc1468d308dbf10ac3c1869b054e01b4030869917b2023c9378185269a03bc0dc80d908aa1b7c06280890116365236fc42b0d360a9c1ca830d05e2018436d86df1036202c36286f113b205040ac937693b310ac34d82a7072a0c64186816b00c2345c94389d897b310ac3c1869b054e0e5418c830d05e24de40b58d3d1b9e4a846998d0d1a624aec22a845f17b234e23c1d2cf08561e0c1458cf7249e4c5a67bc16b273e) (ReplayFast.packedGroup 6 0x336e1a881af052e0e1a66bc0651b89332e07a80632515331e1748059025532fe0489202996f02449024cb380b247da139c09104e510e60498438815f023405740ab811a02aa2c2c6690b0932be03691b08877024c21d443f812610fa2ffc6970bfd087e036821e84c3024413042598122096212dc09104b50976048825c995702448db425f8122097a1b4c69b06d1145634c85148c071a5c30145178d32145a28cc6990a31144e34c8512880b01bc202415380d6054a053c08d014d02b604680ac82a301ac0a8414f80d6053a2c1c6690b05162633485888b0f19a42c344b98cd612e2300c6970c01181634b86048bfb1a5c2fe42ed8cda0bb2177c66d05dd0bae33682ea8d2b199c34a436b8d360daa1b3c69b06cd329e04791ae82ff023c0bf417d811e05f20c1c08f0305146e34c851a880f01bc203440980de1022201c06f0805328633691dc993b0edc8eb4c9980a2472264bc06d2355324e0b58cb6992305ac6594c8f82d632ba645c16b1955321e0b58ca697a305ac6504acb82d632723bac16b19311cc60b58c968e5705ac649472182d6323a36ec16b19151b6e0b58c868d9305ac64845318096102e0d086ec87df09ec357414d851a0316044931e80fb01f40a690e122320724837808722820a3c3818fb5018a3d3c06f8267007e06249a940c58e063ed483792ed1d1e450488c806b02a60fbc01c80e301e60724043828f00ca135c2699181018a461a1f7c1b109a6461a0a6c07d08161b240a690632192441479c8087035e0a6c1a881c9049a1cc43e587090eea1e820a6c14d197d031623280c524ae1b6c36e881b103a1b1435b807b07ce00520a6c291011205348278e3f17a23be20a6c703052201ac0d7835115960534148808906a20724126872b103a1b74396880b0e421ae403281af005e03bc2988cc701c6031496984550b16332c0c48039002a0fbc2028f589997162c22a8ec9006e00541f784051f81331e70881891bf12b2e0448f1b1f22099c079818904962b2c0b8470380d649aa364c07d0d92418c864910505360724035814d003603bc38146c9881601f43648cbfa0be32fc7344cc58aca00ca65fd0bb00d6053407d8f9b0072054c03281af010e0a4407184d709a6448c8958465018a1b6c40d86c500f6105489447378ffe1cda5ecc4d722451b9e9df93188d93102c03e86c90dcd1dbe07193188d930724075808905220234035814d02a6006c01780ef01f61c0c71f8f7f01c600e43b786c90492098c0554bc58c0e18e2364c1c900ca0224396872b1016207435c86c90e421b7400a807b25a603141f3858b08aa101483a4abb86f20a02381c0eb011a4f3c29846e7881601f472c904f00d60534077801b06a206bc071808905221bb40c381710dce1c0a054c08d01511e86035814c8eeb021c07780fb02e206247d0440b881601f23b7c1b709a641da298c089035e0d4465f8170841702241054429a56a1caa205c06b029a006c03591e480fb01f420590e1228241bc88c92e91e9e0a3c04381c904ce0924395881d0e7e14c2040c0690101102e2059063219244148038087035e0d4414d81c905fa335c126440b85224ba420584291ff63cb417e870721221c7602791c88e0f037c378c065038a09ac9414429852202240e484291fae3b8c1a8824d0e56207439f82670a63037c159442985fa07240448065052210a477c82671b4910a617e81c90112019414883510ee9102e14890bb209e3c6c044835101be099c105d31d04950206025808080fb10a429890e1228241bc88c8e8f203a0a3c0438abb0392038c03e81551f6a03ac378407d80fa082c7da840b00a61bb604680eb0151102e10581a11f69082e07a81ad01c60724043828f00ca00e498c86c510361acc376871d261a00540a1820b08aa0e841f784bb230201bc032870708161b142c5881b25b91c1e03b803d275245fa380c7a1090d01f607181c9010e0a3c075807d02aa3ed4378d24904c64c7a03ec0f5035a038c0e48087051e019438093010492162c396872b0e62202c40e87cb0d921bc436e870926324e8c03b807d028603140b98fb5214e00d41f48455030e474c8c08021005e1012380c0eb01c6021c046826304ca4d548538fb500aa4c6405386c5030e206c38081728dc7021c6654531885214c486490bb1cb2413c7f6808906a206bc07a870702e2061c14880eb16de1cac40e876f0dc52dbe044808d049a092c0e3826326064212383c0e306a2022414887050e0e202c3fc86c90e5e0934125800504c601849aa8dab1f211d860d780e300c20d44148936b0dda206c362806101124ae43e5873124f60932298c429053614c417e8fd7200e38ac7fd808701c60d443b04531853601942988e3f20c6417c7eb80e3011207240d9925324ce1c840aa880b1efe1cb49aa8263049114c614d8065010e331c0d7829b220a3fec73480e316de499c075910f02aa3e6c0d086d30a623312369c54b038110a65ec84290da6432485d8e59209e3c6c148808906a2038c133824b0e56207439f829105691b8e14883888da70bf43698fd688532f645e28bd90852021c0d786e3219242ec78d829106a2099c1258cd78e5620743b793ae8dc706bc043806505361b8c73a9105200e3ce41a881c901ea037401b824d0e5a1cac405881d0d721bc439086dd002a052410880c50742)) (q (ReplayFast.packedGroup 6 0x353c64747018fa61c026a7c0e71d52036c0404d4b8c160a026a1c7230ebe0cda69bc0ed00d2072469b4d4184ce053269fcf451a423b8a69bc20925f20bc42c785930f423d8c7ac80271a6b0aac699c47301b134c60e4828381120f9467482671e1509fe14186ab04fd34ae9aa826319d103160e4828d04ca0312647c16725d2323a13dc05501d609ec681c1a7014d323e0758d1f04c609947258055014e069c0d48cad191e340a694c1b11a4f119497f4d25805a041417682029a430bdc66b92691995347e0e4814c8f7b1ef44004d17a77e01da68ac28d01120abc6748741000a4cd403b4d138b020ebc1ef4d11838e00ec1248dc900ed3436133828d0112338c0028ce89a17182c1424cc78082071c04d93270491059e6638f1b01be099c14681671f22062401f8ce282cf3c6c98d81671cb1092e95586cc82cf00dc03080df04ce0a3404482af19c61d0439f873d266a4c4c97d807b013e092c0b387d308f243ca682d26500ed0fbe0d381a90d5d0ece1da83b30cc909f613e83ee99ff06a467f4d0381d633fe3578cf780aa09f40554ced80ee49946654cc7a5d2396427f8cc719fa3e42663d0d50072056c07193c100ed2dbe14682b689ff0e6c00a43eb8eaa1d221f2c28d04ca071c0624329841609f4357420b81d602aa03ec28d04ca01140e382db049207ac38d872c802b028403e82f1041600545b741a3851e037c020826b19c50056050807d04160ca482f83e51e5a037c14782f1198e1ad405091191e5a005473484ff221e00dc06f8d81051e0bc4104820f038607148488ced19c6098c1f58f9b01f601640a7868706460b9465982030346069411d857f0d5d0fae06f81af010e0a3c032815b07d64a643b74ced830e06247cd80fb196633dc0a744ff806e037c0d78087051e0194676871f24b24c4c36692ff00f633fc84884ff013a11e48944cff81be4a0439e828f25d533b614782f1041e037c0d78087051e019498383eb806e037c14793bf07d601ea27fc187031213fc7cd4cc781da1c1e1f490910de3013c8e343e981be0a3c3784015a2320c847fd82f1010e06bc07a87071cd200dc06f828f24ce05547cd8015041e337c39192591a064784366814900f612ec27684f3096e1a4c88f841d2259005617880df051e06bc04380f50e0e39a401b8015038a42442c5822f225a163c2c9912f224611cc9de92b3029212ec204401580ca0824391925923c21b3497f814908aa12ec03d801507d20e8420191228e0f0a3c1168707212113fe07d8cc68653082c0e4828f07ca028403e82f106523be413382490e5a4cfc66b432983920a3c194824d04920d441338f4e87cb082c050807d05e22dbc974820b014201f4676905f1cd20a3c0718cff223206bc04382f119fa3e6c07983e5038a424402a86ed030e13fc0ad8343221d340e2a58d0322550fae22a858b07d6448c26b840889ff00e407980e3223206bc043828f012a01943b786c50d8e1b340c287d324c24aa40b9811b091e13fc399826f055d13fe90d84ff1a07116c89443e599fa3e6c01c80e3051e0194104871f24b21b3497f845500f61adc1d083e519e2448a205c0e30ede01dc7cd8035081533fe88c81af05e23fec93381551f3633f6029840a99db082c97480a119da01f267bc687064533b60e4828f05e203ac6768cd70e3e4bec124826304ca429c02a80aa99e3135c2014ced85e207241478cd70e3e4a0497d873d049a0d449c98e3e96df45048319105052e0d440e4824d06531cb499f820886430c8432b83288e5f083c96d83f28417413c87090bb21920d4414b872f1e36099c06f820a8e5f438485d80a100fa0bc482781af06a21cbc5b781a11f212dbe8278351035e33b4397c0eb052e2dbc3978773070d33b682780f3052e0d440c3938299d30a3498f4ce3810a4ada670c06524ad337e0328dd2998301348e3482181ce330240fc08b1b5920761478db090370a3c66f46bf80ce1afa38bc0e50e2d204e14d92de901711849664809810a4dd2403c52723f1201634d91fc8fff11646ac47fd810a4b8a3fdc29526011fe60b58d4a80f7018403d407780c201da03cc06100f105c6043817084130194104409f810a027a124c089049105ce043817282eb021c0ba43f380ce0fca04dc085013510be045842e87e3019c1f843f980ce0fe21fbc06707ed0836032820c84230194108420f80ca083a0a4c0630291050e0318142828b018c0a2414780c6051a0a0c063028110b6045842c813b021404e424d81120932218c08b0861092e044824a8feb204c40247bb90261eea37dc8130df51f6640987d88e6b207c39a470d903e1c3235cc80b0d711d76405875c8e37202c38d46e990161ba23e9c81b27851ace40d86b28f1f206c3fa477990361e3a3b5c7790ed51d4e3bc87528e771de439d47158ef21c5237fc7790dfd1f463e987d08f8b1f4c3e247bd8fa61ef23d9c7d30f651e763e9879c8f1b1f4c3c647138fa61c4a3f7c7ff0fdd1e6e3ff879a8f171ffc3c547db8ffe1f6a35ec8210d791fa641087e88fc320843f047778eee1ff23f3c7770fcd1f363bb87cc8f531ddc3d447cb8f961fea3f2c7cb0fc91f263fc87c88ebf1fe43af46b7903a1ada3bdc81d0ef51c6640e87188c8f20243234801900e191a35ec8010c8d005635e80148d731ae400a46b78d6e0052359c6b30029) (q (ReplayFast.packedGroup 6 0xee43324d3ba70a0fc2694c089052e49d2693c37f05d51b86044829706a21b82690d263085534562cb86169a2307149d18cffa4c6082266ac2c705d5332e83c859720e9331e2388cce97b3117422c917322ce1694202481d806e106c22480790ff74dbc04e47078d9e1ea424446f38c0e1aba373c06b01b11ace2a8857489ff037401b8076878b0d440d7817083df04b409a80ff05d503162af860281030e8c1f8407d8c42036200ac4ff00fa43248319105226e019414a8087002a020473a815902b6401c7d08cfd0e0603ec79c82f1270e053c06e8cd722a2135c92c81b11a4e4522040c08125d207ba040d10525d23ce48648295018a472200ac07d20c6432427f9137002a020473a91051a42401c1e280e5229d15e635d92f8878b0724043829500ca15e479c803700ee1b1436392810e524c4c9308cd704920bc4134870321363e8407981890d66046c04e83a1094a0f148a2805d07b515e603581c9052a019404680eb0af2162c37991510ede1b9c8a9859722911bce075808d010e06c4379845508d234a2379d37d0fa64bec362824900ee098c01c93551f4115e614a87fb25f2098c92c93550d9a3e8401c80768a63135c0b3c14f005e100a040c07d02ce02040f7cf3901c2453a0b3c07d220a432483180ed052a020479c91c7018b01340278fa121360624663408180fa441427f91372192418c69092ed200d01f627f801502ce0194147807d1b02360c82f910f010e02040628e6901c605640ad8ffb1f3633f438180fb1e5a0bc418e8317029e4e1c01b84cd09ae44ac33291230362119440e92ff0fa644b492c86c5041201ec0e284112122447c02c8579096e0ecc1ef40c5a5d23cb4076910f018a3fec38380ed05e205363d0811d8036471a062c15726363e6a040c16709fe01f4887905f051e005408e80db01be038c7968e69011a012c062808100d2332c29886f524b208240e29091046244b42c78593225e34d4891411d82ce13fc03e905f029a04747968bd9036244ac8878e69051e1bcc7fd81ef00364e1a0f7d10f1cd200dc03b86c724c24c4c3629281051e1bcc7fd81ef0412070c00781c5212233549c48f9a99ab39a401b81890232026c16c82630406177c11d4bd9a21e39a401b80770d8a0a3c3798ffb010e01943e98cd500362f640a74cd580ca0a3c043910f1cd200dc03b86c50fa6115494086f31ff607bc107858b17b2053c0178ccf19a92f6667f912b08ca2f6267fc4dd19ab448c22c912883df39a401b80770d9a4aa43639261221e0bc43d0870301de3e6c0c4811905b607bc848411d80fa059c82f84ff029a0472205c31d062e1992194c28f0b1e185a08ed10f1cd204746c18d81081633f437686c71f36061c0d381a924c203cc01c811905b60ca4848476f8556473a373c4711add0f1e2ac860283df0b641788331251a345208ec08700ca00d4029805500ae01dc7cd9091223e1b1c07981c505b6498438c86b7023a0f1c0f7414d89fe01f4887905f029a3cb48e48035009a013c7cd909101e6062413582db0b23026c08c86e90da914c617b8ccb24d2083a1a9c6070c050536076801502ce13fc03e905f051e012c062814d035a02020a6c5311f3603cc025808d01da021c0328383029a08241078005039a072c0e290910dce4df4930927f0dda08c40c3912d02e605c408d859106a6123c66a46e780d2115406c82ab046244bc2c7912c829b03b439191e102820202062c04b01da443c17b8081a5a23fea03ec1670392053427f80c51df241a403e80eb19fa3dfc0ad80811c7d09ee14786e680fb031477c8cfd018a3be40b384ff00fa38fc688904700aa03ac0e4828f1efe1dbc36287291a9e092203ec0eb20d234ec69e804b0a623dfc03e904704f633fa6b7c4dd081133fe67f86ec9adb0ebc26784710805350e6a18cd6998f09a46634d6b857e0d4a6b3c4490139059e82781672175358620f8d529abf0ebc1ed4d5d80620f726aac6670d5d350635586389a7f12fc0a44d2981b20aac8a94cd58ed6191a647c7cb0c3115fe269815285070ebc66740c5818a323c0b380150506038c0e48065051a0224674857f07363d140ac8ee30e0603ec178814f270e335c26b8f5f24b234a47ac457f839233a466a80e302d634447858059073634fc38180fb063a0c5c178814f19ae49643668077007a3d4c1d984cd096e19942bd83de850700540628c8f02ce07246748ec905060bc466b92590d9a1dbc2bf8155061e3b8a141c1670392323c00a8ce9018a0a0c1cd857e99d3038c6a0457f9d92056c7a24283802a059c1cd80e300e207241468089073233a4141826304ce3b2469f8f450ede1e84362801b020a349494082ed0412345411d83310afe15e430189ec9aa74efc03d4d2b869e05c268ac7a1005a080c11d85e10afe15e43018a46818b323c07181670392022400a8d15073634ac07181c91aaa056c06290a100aa03ac6a94d59a3b2080a6aac0e307ca3e1c02a80eb01c607246a9c0891a9e33a2698d33500f53456698805501d634546a7c263015534de2c0823a9a2b038c68a4d31873601c411a4d1181c60a341328d109a3f1af43a44c8f82ce00546478d1e829b099c06f814c9a3f347c07380df1eb9347e0e48d1f1a8237e268fcd4f1a6208c41468d1f04ce3d847a286b50392082469b82f71dc5353e1168d30991f) (ReplayFast.packedGroup 6 0x22c2464c093011e122c2478519115d231e24788ad0d624a0a450c1bd24e921c62b988538fb61d3a425c385114220f61bc928490770af408882de8f6f0af416f44c5804e00641a3812a870b0d344e29267070a23c433a832d0126009c00c8091068e20f446482bd107604ac438811105be1d243a887b70f661ac4492884b123621ac49184e5123e04fc24884c51ed63dd427d8f7a9097024c2549123091e247c6bf8922907706f492d4385869a2714933808d0122023c1a3883b073606f4425926520b20d1c1cd81bd1096033c049808d010602440148853118e0e1446a826b1db20bf478848d59fe60bf485a43858452087c1138384918f0234048910104d63c9a1c2c58b035e0e1446a8f2d1db23c8c7988def00c6207c0718f2b0b6e231c79948d58b1609ac0208ff31cc2441c882806301ba361488185b72212231e23192a490a70d1c1cd81bd1096033c049808d012200a4429908d11aa3f7477f9091211206bc1c28229043e089c03180df2126162c721881f211e16dc84a8dc12609214e35880930122098c00c802904060f1c110837b037a0e6c0468027011e214c0d5895b026221ac7fd48538a423fec4ad484b84c6024c0468019012200a4121885306a23cdc425909890a7090c1318093003202440148eef2086212e93d820290770d1c1319267012602340138019012200a4047812b0736225c42582431076214c77790430442080c77983c70132258a429c027003204ac046816906a2214c76182671f3d20ee12182630126023400c80910052231c41d890702220f1c7bd820312060d440f4909890970e6c013801902560234048884b118e20ec0888ebd013223da425c027003204ac0468091011e41640b492af10a63af4135884a90a720e4435885302222372425c84b1f323e0417e82211f1941667768fcf20ae416417e826b209208848204f7b811a023c75b82671ef53bce7698eeb05fa3bca958c51d03814abe04680911e4606247ca4f3784d2099479b52898e96192a93dc3c724f53bbe046808f04d2099477750999e0a099c84c52298aa615ca83fc0cf01260e540504ffb8126024448089851ff6264a46ad08d1fba0bf483f430385860c0a435c093011e147c944484ba4520e6c7b7483990d6235441c811710952356089811111a921ae419886b022a21f2181c67b027e0c0c914cf6b06a23d9a88cc67b245142ee33d813f0226131490b84a89ff7090c21391191ff60bf485d52a78aa6090c950c4270bdd4a66247928f822a4852946c2df25171d4c3da5043811a02440478ee92082099c8215285811a02449425289892a1462943c08d012209fa2d0c5a10cc94a1630782849b0b117c6c25283812622bc6bf88b0a4f71ac44c952758d6222c27d0c66d1f4149be049808f09361462935c03700f24dbc3fe5267804e1e82932c6b11201498e33a82c306620b7c1f58302a4b71ac4492525780ae02aa929c1dd03be1992928c66503be47b2927c089051a4bfa925c54b0a81492623183a90b2e0fe2923c08b08c21f4a922c29b036e4b920f5c1c503d549061b1817ca40b3eb420d8fa6a40711cc20451fd83a2096289fc39b227d47e624d8f4ea3ef154c2ba51e5888a110c76251dd81d63b2a8ebc037088a0272860c2932181474e146828f1e21473e02c8130a37b16dc10f51b9a792121230cc5e70c3146de04882a301b146c60718076a35f1adc36351ab9c66179c71543f580c60fd28c3c0f1031206b40b8938d0285460613381c926cd45fe02e8032a2e71584342866488530a34157842926cd459e14681c704ca09228acc4670b1a0fca8a9c4d722a3040c0a85145899e45062388408a10b11ac8425137858e0dfc176512f86c632da896c1a50d5d44ae1c782cf06cd44a62a88572a2471234254511f8fc21f52870c5512611429e29186aea143126c28a413581fa05f2097c135003604ba842c3b708093d7e306863887c33d7c22843d987b2007c1f0507987620f6a83bc6530b0941d63a982dca0df1e6c22750638f36114280ec2c923d919063d687d70ae219042535013892a12e27f6c68709c53f5e34383249f830ddc0ff82ee9f6b1ebc2564fa186ee1aba7cdc37705d91cce3f487329f2348b44dd436d84aa0db27c3c5590bf93dfe2908f4e9ebf1fa43cb4f4f82f2145279dc77b0f45156e2ae855b00653a4624a85129cd30dcc3574e4b87321aba71fc7131c5f045c0c84e118e7609ba6f2c2550bfd378e3cd87c29bc30afc1ac4ddb8fe61c540c74dd783a2096a6e9c08b011237462a985ee9b9f0d3434a4dcb891e140a6e4c2a306c60e52388c44f0f361c426e2c0650f0e4b8492c92e5001610aa6e0c08b08c61f4a6dec08d27d536ee1d784028fc71f8c2ce4db980ae02a26dad3130f0136ce07280dd01c63cea6c2c3a9082e14361f984db9b4601ea0ddc47109b6361428681bb0a7536c66d88e25036e38ba6d8c1b3036a3a426d6c063097e202c8f181489b5700f4071841d00f536962af85fc9b3f3d8c2cb8f589b3b012c0544d9982061e826cac5390936144a6c8c10302f9361e8e58d7f029d36162868ca69b070bd40a04d8183660bf40a04d7f8936147429a85129afb03f40ca817c9af703840218449013d0f1e30483c69aef021c032829b035e496a662c567198916b62d685b30cc935d62b486649ae7149c3574d6f8776))))) (q (q (q (ReplayFast.packedGroup 6 0x40f620d9020a03f105420d915c90af106c0aa88569fff01bc7ff841508363ee27ffc06f00d2383c2068e0c9197178c4654ff1827604e49394eb38d8a49e41f848cb919624fe34088f3868a1a52465c8cb069a23ca49bc06f00d224dc8d0841f1d4523ce43380690d2a37fc4798937882a104c75948f380de01ac034916b1d46056481748cb80de01b403588f3126e232c1a486950cfa37fc49f8ff1205e164c81e48cb91e624dc465832f1ffd403e30886ae9fff01ac6e7834d1bfe405a49bc13f126e19fc6e74ffb822a12b21a0c68106823bea68fcd1f05b93f6e42985709f3f218c8944dff81aa19fc2a048679f3e219a120c06b00d237f40368e0301a60084011837906de0dec1cb825902fa382c7028dff05fa09027ecc21124d205227cfc0d50a82134479b4f9982b6055480a4867869a219a7c6c4b50d5d3dee1738f7586f604aa433c86710bd3dc63578f6b81920dec0e04867a2ea01ac03488669ecf13b47a4c67f1e6f0d3437e4f279d0a405c0aa8fae90cf40dc0ac8eac905f219c4174f238a421aba78fc1151da64a2c4dd4859859e0caa426c859107e0fb44264efb80da01ac16383269de701bc0368eef8aae17023dec6770f7a130a773c48d1da6485c9044ed3822a448a6e0c6cb0f0a10541f8800700f136162fc85fb0b7535fe1478ce08dbf056436f46bf8d7e10aa698c26104b60b3c541c37306d125ae26b814e848f03840d8818909f6359c123896a94b307144e6c29d0855264e241898f9a621e924c5d1db080926162398404930718a42af85ba92f70a9c9da4971876210e24b5c0f3031205ca4b1c29301be4b924adc4fb02e90e360db829f0719255e0d680f50291254e03181b525fd24c624e8925877e1992491c1b3029115e62cb85e70af11aee35d842a923f11bc2fa83bf0875246e3f787c291a31fa43a4487986de44aa2b6c7490ea61af440c856d0d2120de41b8879139a045454148798222045c510483793d229640898b3a905f20bc4238117106d219e4688867022a21e2468c11302222342489c06b029e009c06c49078d360dbc357490389262406343866491ef0f34478c5530ae118f631e863f2429144e24d8513210a138a463c3cb0b9e15c2461c5cb0aa215c422588af8f3a1f72456c5850b06017483c48ab8aa61f543f485e8913b015c05740c581260244062488ba2ca3a24208916e91133944868841121a5220e85b90d50bce437243ec55310cb15cc431d0750fbd212e0fb827e908b20f418148359a4201ea419d1151e96099c89d43858bce4332181c93124ce244c42581bd070a13a418188ad10ca024c0138019011e13ac09688ab106a1234089813f21763d9c7ba852909f6153428b88ae86070c0c27481bd24ce211444188631116090c063802700320244275812d1066471c09f8f6b1fea056c70f486389d2220c06380930056009c00c8091078e2224275887d025a20cc43a91c707be04fc1e68f711c4e215e0ad900e908b0c0c42b84e924ce231c27b8169011e023444e8099012213ac2a588c310c6258c4a98845048604fc7e74863818e00648e380930056024404785e5078e00541ef8953108a04fc43148e1812602443298352918f13ac4c5851d09d2024c04785170a32260c463897a91bb044c8914385870a2712425c3851096271246ac37705d5232633f86fc90970c0c42586fd0cfe260a431c08d011e22c44ab893309f6386c7ec841b1fa5212e42588630a522324049808f0a42145a458c8b11dca110c76f48b1888a111c8124863922612ec181885724ce034406783950a82218a42bc0cf0052087c42b88978cfa1a52431c091011e230c46a835110c604fc7ff484b8976244c181926701a2033c014808f109614ec458867d043e2324461898b02d2225a46ad15b203e0bdc87148c9931614ac4cd48c3a0da3f6c17b905291630c0c37e489b9e923b9c17b8f1e90af033c01485db043d212e18184bb0dfa0344049808f0caa150428d43859226499c83f830311861ac41c28857112e21ac067808d0052023c4b58099113622c47784385a0fe0c0c46186b110ae212c44b897b13360c0c9338093011e0e146bf85170a32260c463c529091642ec4314385931625ac0b480cf011a00a4047838491632274347821f0bb23bea44ecef11da60bdc775489b82d2262a1c2c099070a3b4c34782f71df63bac2ec821e90971ab44254857837a240444e81bd12e2240416186750126024442b833311361aa4290895b130a123c45889930486109c88748b1812602441e38603131e153c1e7880190021ecc253489b837a2404161867506f61a2c04680270032023c0d5810f026219b4450898f113625c42a984ef24de261424784a90f662002450c60d0d5d22760de837b01260234048808f0cd621ac29389850356049c42b8333113a0f1c4c98243221e109c4ad489d91c200640488029131e080c0f4908b0486226e35786071325212e18180cf072a0e7a262c61f0c650e16049808d005600640478ef120d2111c1ed90648607499c196834d138a0e14425883d113a0d1c45083030a4e1312181c89b106a0b0c01380190122023c4558131022a0b7c3a487510eaa1ecc18188c7095122861a3889b106a0b0c19688a11156232494748a19142131643588af068e226c41a808f10ca131408881691ece04fc45686b109ca) (ReplayFast.packedGroup 6 0xa5497c48df83664f6a42cc021002e3dea23dc60f0d5d0e5e1bc828883cf034c034802304c609640f38deb04ca37ba0f3c26704d6390a0f2c025002e19ac33483de839b0e5c0e68069004a005c23d81e51d5a10340f38e9883cb152c0f2483f9d361164034883f1cca0a5431782e71d3a15e474a483f81a6008c307860704b5205e75484471bf511ee1cb806900de07942a58ea2872f07940378397083610442a5919a872f07940e6854b072d0eb6012801707b50e5e0128017072e10540f39192872f01bc0128017231a079e25b83da83cb073423d883f03ce07944c883ad082a104484a89950b9a0e5c40b8855845e440c8554817872e46521d6c47b107e26540f289910b9a19c434888170d86058c42a41e5839a11ec0f385d9075a20fc4ca8069072e13cc0f2882d9d36103475743ad882a176485d41e783ce20fc27a41e7839a0eb40f385c7083e42ea0f3c3ad039a12d433581e708f641e4416898d0c1a3dc2416c06f105a463c20d919c905b20fc4ca85d9132219c42a88691101e1f5c46389588b431a1c42c43ad83ce11ec41f806f00d23a4c1d6898d079625621d6c06f00d2265427981e50bbe3a920f2c5cd03c9079e41f84f5096e07360378069004a005c0e68e0f1f863ffc20f81e71f8d0eae03780691c1e107c7e38fff05ff009400b81e78bbe0f720e6c1cd08f6079c20a806d00d63ddc7d68f9307360d0c7db82fd11f9079e0e684150a963f2a0e6c3ab039a13a441f41cd875601a470a847b039907962e789911de626320e6c4bb099213442a5806900d637f4704805f105a21544ca8e13126e116420981cd075a168497f92a905fe0f9c703822f1c0220b402f8343068e0abc47e88df03ca079c7f842ff905a0bfc4c845a180d2039c70343ad80d601a46fe81b30736382a17fc069039a01b4701806b1bfa322436e805f1f120bfc70c82bb0b410eae0348e150a9633ea0e6c06900da380c1478e06839707340e586bc85ff4b9497083f900220eb41d5932f05fe3dd27c4c597053a4b9497083f900220eb41d5932f05fe0bec7bac6910d7a20323e7c78525c247849728009028511ee2a2847a8df7008400b86af1f423dd22ccc6130b8e18ca2cac40f1d2d11ee7c4847b107e15243e786fb02c6423207cc06d00d20e5c72a40f7851e017c9be92ff1afe1adc92c85990b2a03dc07c82090d7a3fc4406869110b53e2623d8f891f464264208883f072e440e064806d21ce07040d09147030e068c7aa5099907e13d425a866b20f20354064806f233607047b8819505ce328a7d1d0991f4611ec8818411045e01bc85851039f1220fc1cb847b215642641178fa2a1c70a6c9ed50bba1c620fc1cb90bb220310448ca50e3883a105c8714fa39f1211ec7d190bb083a438e41f806f072e462a85dc06f23393e8e23d8411082e46547c4883f072d3e2623d8f891f463f3620b8fcc9f4711ec2e1c06f1f8516fe2e186530b7d3e2623d806f1f8611ec012801708223ef41ee806d1f2620fc2b585811f1200ec0e290bb04c607b438d87411f46038c14782aea177032400b80ab1d9642ec1358fa2a1771ac445c509988f63eb423d9095907e01bc27a84b7211f45a4838c41122c1347600683f888f720fc0378069033e11ec73f901f1a3a0e5c7d44d1d88f601bc0cf80691cfe01ac808806d21a611f4240815501e2347436286c70d9a4a7498992a91b02455c8388f4300de01b486980c9002e44d41478d4f9a9e0aca838c06900de39fc01c8023013a1ff40c4826320ce44bc745d10d04ce44d268ec06900de39fc01c806b2022055403b447b88f633ee41f84f288f73a2c20d819f08f6120425d8cfb20f20324037806d00d6009400b81c11ed606540d2839b1a3a0f7481090e51f8b45f440990709a3b19a44504cfba11e3a2c20d841f033e41e441f80c900de01ac0e08f6b19f6055468e9031204213d4257909499f7067c74580c91ed6070420f9079107e01bc7ff8fc51f8e33ec26484f5212b4254293857d0d5d42560648025002e070429383dd0971423e41f908c9de717543418ef2a11b1ac442d5065851e39ca745c06f033e01a40368e5700d638a423d8481107e032427984bb03820e6c74681b305fa0a6c4098e3d032e06546fb8e0f010a03c49974cb9838a35fa0cfc83f033e13d40348413082a103474d84b3105232e483c8f709053009400b860d07b90e5e25b84f4833f103420a847b08fa120406a8069105239f474c91d10a7e01a46528e9900d6389c0368e5520f220fc24a851f097213cc25d819f1c7614644098e8b05ce0e5c35742e781aa0094832419f89ee01a4652806d1caa008400b850f1d2a0ea4216879325c2492474e862f0d5e0b9c0cf812aa1130ea42164829804a005c41485df07bd20a6414907981aa01a434c853f192520a683c84b3105219ac83fc39d0d5d414e0f485769053103420a866b08f611f424080c900da01ac034805f0042005c5e88e511c4639f425b84b31c1220a48299079120e1abc1bc837b014e05f46f98e39007e062404e81ad25e541e6012801720eb15f41ee50658c0e10ea82cc82307e9414e1478e6ea087407c73f4dff80de01a473f84131d0d24de03780691c2e104c707450d80260014286486780de01ac0348e31082638a241fc34d119620fc2f188670d2a37fc49b477b807a01e41e9877b0d8d)) (q (ReplayFast.packedGroup 6 0x17c77083c502e2065c0798fd480bf01ac037806d02aa3fac01c80c900be021413581a3030e044436981eb205e1c6c22d924482e301ac037806d1fd60a3c81680c9002e0f140b887092552353a1e2c0c9002e02a20b8c06b00de01b47f5828f01aa034c02f8023030e065c7ea8087035e0f140b981711ff213dc1a7897104b240ac13193ac875704f407b806f007201ac1d580e500ee1b1494e8479084240140788d81227d11e6037803900da431c035806f00da3fac072882300be01dc362839b21be0a440d987d308f22102210c0e504f50eae07b813d00de0e341d3869310b6171c1e1806d21da452c210828f01c61e2c40a822f0d2242c433a8d10874f0e9c0aa839b074e01bc03683ab21e246748a69185051e039446f43ab80de01b420f90ed2296460c14780e311bd0e9e037806b205a107c81840f989e6149c07c438d827a03dc1c6839d82aa217a1c6c06f00d640f4816435d868e20ba17dc2fb083610748ce42fba316107c8c742e9894a046a09ec06f00d203dc73f813d00de01a40358e2901e20bec750806900de01ac714839b1d1a06cc0368e571ce60a3c17e82e901ce0d749978813010a38f40cb8df686bb3dac034806f1952322c06a845b08ae3a8c74f853f0a0a0b9c35742fb80d201bc0358e2901e206f4174c06d00de01a472b806b1c52032401086d31d460e6c0da8e731d1a3a8414780e705fa116c409932f1c7a209441585a102f9073601f818902350666010819906ba05f20e5c025002e148c1ed413d80d201bc75081cd01ee01ac71480f11cfe32a464581cb027e04f42a6854b1d460e74357860f08b601b403780691cae0ba483282fb00da01bc0348e5701a6017c011844125ca4a4c3b9933f19ae399c12c825b069e17cc2f88e9f1d4e256c1c68e3d06c63a3217dc0d300de01a401180890116399c74f85f304b50ba6064806f00d2005c07080ab1bed072e034806f1d4207340358e290a9a152c75181b5098212f422d81cb09d60ba20e5c06f00d239fc6548c8b10b641fc411806f00d2072c4148e92839701a40378ea101ee01ac71480f100da395c02f804708321a444068e7303960a3c07392e5255a1ae417d83a70d79091e023824685d3211c0378069004a005c42083db07923a4a103c673102a1a420e6c06900de39fc25d834d09e503e624984b881ef03dc103806f00d2263410380f701f201bc034816b1d263a8420c8ea482d7165441640f9839a14a403580f700d2081c37d82e901920e6c6d881c1034206540c38f6b00de01b434991d109e612c4271865706d208bc1d584650b861b740f3816b01f11b766fd840d1be9170e738840d1ced079e042805f051e037c0f3924c875701bc03680691cae39cc6fb81a31c910ba607b8207039a01bc035806900be15141748e1907563a4c7148e0f036a3a8467e845b1bee021407084491ce60a3c38043ab90b2170c03486dd1d3a38341d58595107e3a5a74ec40f0746103436e846510b2170c034805f0df6215475781b5097e0eac67e8dfb1cee3a749c283f90b2e18bc7584e9d810a0a3c06f86e49c3303dc1038ce980de01a44c6ce7f1cfa103474142ff851e0bfa42cc021002e148c292812d0df5215603580691c4e21362068e2c8b2b104c2ca46fb80d23ffc70946dd8a520354037806b00d20094010865b0ca21a64390939b247a138c25f87f912f9170e0348021002e19b4335813119110bfe14a8e6085d303dc103806f00da01a413bce571caa05ae2068e5a81ef01bc03680f705fe106c876827705fe107420d80f702d6081c03791691f8626348ce869305d21bea1d5c8590d5d0ba60108017096a04b429284f484ef0bfc20e841b01ee01bc1d585c30dba07240e28277045e42c213bc0d300de005c0119127216609dc174825b0c12080a1d5c2ff08360eaa36ec2ff083a106c07b806f233a0bfc20d80f700de452c17f841b01ee1b723e6c26b013d1b7606980c900de005c01186070c1e18bc173825b0156465c8cf91250dba3d6a17fc0f702d6081c0e6806f22ba3ee46df918b083e463c17f88590a9a1abc037806d21ca034c06480170046181c307862f05ce450c12d80ab2322462488e8f5103921b762f38ce885ff01bc8c5841f231e1a4c22d80e509e612ec037806d21ca01ac81080c903820e6c0ca8fc4848314cc3e686f681ef090417f80f70bb2213207bc2070822105403580f720490f9e1788cde81ef01d417f824107ce1a4c20a8411039a1194103806d036a12fc415822f21ce42ac8a381c501ed0f9e20a83ab840e01bc84742ff882a10441038fbd04821054208820722c2215420a8411040e01b487391610976008400b84e5025a04c417490ab038a073420a8411040e01ac81281b522c21a4c03690e708ca06540d090731b66451c04380f781ee0f9c6bf4241882e10542089195040f009400b8e1907560f6c25b82ff040e10547e6420780d2009400b83db096e1b7425981e51052090435740f7851e038c20b805f19f64b9403992e101ee0fe40078207265d0eae0378e9d07563f0a7bac1c504113bce0cb80a89d3b12dc1d64e658f6a1d4c1714e1980de01a41d684b71c2b38247d484151f593806331865709c533ee071828f0fa60fd4362800300ed265606a8025273626461cd80a0931b373420d8dbe92b30724670493783d20b8c429857691fb) (q (ReplayFast.packedGroup 6 0xef47a7825e905720ac384819d010a022479788d7003e10ec237846b1e5621046f7804f009a3bfc75e82db11be3c9246bc19d010a022479787090c1e021c77688d708de11ac79588411bde238c77f88df1e4a0b6c75e88e581fa04aa471c2310c6d237e1198636908302c40008415108201ea46bc08501123cbc3068709087600c41d883b704063ca47958eff11971034451c93d03d2228a420c0b1017a1b3c3d484890a8a47a241fc01d003e20b612d80d7087520ae384860f108220b4152882a905b096c018843b08de20ae3068637011620b2399c5970a190676384819d01d6210430787330d561aa430680ad010e022c044882b032e417a415c0ab003a096c12f82a3054a02b4055805500a620fc92b8637105612e4331819706d120fe043808b032e411a415c08b010a02242ec89b30aaa20fc1f085ee833b1c2442a86a9119603349a8843b0062007c1d883bd0a2a183c42c80af033a12e438480af0c1a080c41548cb8d52183c92b80ad0156007400f805510ce10fc21d80d704b620aa45ac6ab0d5222a60bc88a78a2a198c8f6482b8e66021c044860d105620fc0cb9040907f20fc49e83c912e520fe0f4883e9057021c04580850112114482d87970f3e05e4994873b113e20aa420c733011602140448840913f021c0448de090cf007c0299013087d216606580cd04b600c421d48558e121ccc045808501122154420c8410c1a26740f4826f0e721e7422883cb1285215642a88590112022c0428f2d0c1e03ac042808901163cb4043905f032e02b242cc8550c1e0eb442c80cb04b6007401880e983a20334045808501d204f407682390bb218bc4d984051b3d03a60668087011603a40578197209e08e42ec862f1366101466548598e12183c1d688550c1a002c05d808b010a216409e8f39113e0744433820304b63d84027805d054a37e47a98f631b56163c690489f8106219c11c80690c6e226623a887f854a0362433c08b0c1a20b604485d9136615542f787f30e7620b242cc6ab0d5202b4055801d04be096c06b82a3032e0da43318519258d215630786ab0162000405d8087010a0224236843b26a200c400f83b1077e0edc28788551dda416c82e80ab01d2418482b8e37081a354a42ac087010a0eb412f825b01960a8c15280ab06d23bf477b8eeb0cae211e2cb85c51365210630788b4907f0f3c454482d810a02244608829134d20ae0428089124e227c414c1e904dd20960bc84c08e671834399895c9047374c0f4878b9c221fca399c60f010a0224453860703d2258413787331ba51dce16783228e13181c472860d11c6374c3f8879d0116021446784510c1e226404487f30e761c242b7826e8e131834471860711ca374c3f687d90aa6233c2b883cb11991bee0758d028d7f198c193450d8a1a1afa36ec3cf23ed1a4e08b83cf19f1192633b8673190517ce3438685080d17c620a82fa8b87301c1e58c308b43071414d82088afb03a46ce44c1892a145225ec563006511ee4fd89f10662292a23cc3a5088610b2210c39506de47b21e2c5a513090eb60eb8cbe8757056c03b43a7809210642b783d2873b11b4287853e871b040c9a4435d83364ac40bf42e98a4a0e0423d41eb807246c20f2c1cf043d072e12a828082d7015c05340f780a2471a03ac5971399017e035806901ee1c8403a805f004a005c0e582e903ca32340b58e2d10ce07ac8e841e580d601a43908025002e104420a841703ca05ac81c81eb07b50ba60e58f6a83cb01ac0f28d1a84f71b5438d81ec8397017c07b816b00ea072c0f2882900d601a4390907e82d701ac42a8411082a409207bc0f7073a05aa139c64d0c92138a0cfc40d1d5905ae07b805f00ea067c139810f02d613940de835c82d705ac03484f10a4612e424a854b04f6103474c84bf12fa103406a80c900d2009400b894f08723a5422284fb0dba3bcc71d427b8a960354034802500423ab474b84bf12fa253c21c8ea909f6111c72086dd032e05fa139c16b09e609cc0b584f484e7043c06484930972149c0e0416b80d21a4c0b541eb896641d435741e7891e129a0cfc075105207941d684b3033d07360f18576833f265483f417186b609ca09ec08501163c6a03ac0f700ea01a402f806b027a388c20a8f98827b03dc03a805f00d20554674813d097612fc742854b119613ca09ec06900ea03dc0aa8e831bfe009400b817107b60f74259857d027905c6034807501ee055464f8e8302e2017c22c806d1ca2072c2a581bd1d0a0f140da8df3033e241c0f38e6e833f043c35583ad05de139443f811111ad05c600b802500ea03dc0aa81eb1bfd04f6034807501ee055464f8bd11ee101d602f80f700d601a403a8e2301e23a0c22c813d036a12fc737806900d6388c0368e51051e039c82c413d80ea01a402f8e831d0a152c0cf899680eb01d4071805f082a44e203ac0f7007201dc02f8417082a45dc363817101ee017c20a806b202a03c40f2926100720094010801707b60f7403a84a5096615f47a3811b039a061c09e906a83d716041ee41a3836a12fc0a1417180be104420a9160827b241c0be405f80be04f40379134827b04f407b806b00de017c808815522d20394036827b21a501d60648025002e02a41ed818705d1017e1c680f7027a01bc03583a7045e0eac0aa8075205a40147f0839b2036) (ReplayFast.packedGroup 6 0x45c43c836f175e229c4c981651c7e1d422cccc2f10f2154c0f48eeb0e9e1f6c3f785990ae53bde08b8af915b621e41e78ac513263b9e70887509d3f1bf463e4aa5954a390671d8e410875392628e89069c8311bc6c0c5df0c612a96127842516be2cdc2a983cf1562026422887990f2e1f643f485710b3316642f4482d81321142326c6b116b502f6416883f017a0dd40bc813103550f861f08aa50c9a2a2a619c1e9013209ba552c425049e08fc4168d8107c21e2e5a18c4d18322b943c58c4887c3093c4168d81047e10941f0864d153a193454a85531ba21fb43ec8a81079e39042b8464d8a4205e4483864d0a291c463588a9087c3093c4168d81107e02f411f8425030e04cc1f08aa5022e392461985090e223a7461a8e67879e2c0c74f809920c61d3a619c36f0d3635544838b011cce30ca74fcb031dce2eda724c117047e109474f85091d3a1c446e887ed0e9a1f6477583cf1c913bae56d8b931dcf07a415e82e08e2310943888c2e955311bc06c471195522be404c8ecd0a8e1c440c94e9f847e241c74f864d1ba214543f981650e2a063274fc36f0d3635544838af7185a399e04c8cba954b2d9c2128b5f1ba21fc43ce8b37079e114404c8ab087c302f411f842507c2045c73386b1160630d45528c729d3b0dbc167838f06d139a634287729ccf045c11f86b1155237443f687f30fb21c54733851d15ea309c0f486dc9ccf241c32685151ccb05940c64aa995f231bc6178aa58a3a026465d890687c32d9c5528b3716be02641e783e11ba12a965548aa5079e37443f687d91c9323c4720c5c70c711e2e0f480990f16374271ec46f243d20b6016802f1059360641f8d811c770efc1d885df0b05360621d91db03be07441ed8586932b171c31b43eb80aa02a2127c995049e3602180c30107d61eda6c0c3731b0138de3ee87df0ea61ecc70cce1905c136064e68281050a015405480cb1b01386632284aa9c231ecc2564d118dba094e4578450849f094c911824f1a22383e6218dff8d62313a129d22304a536c61df856884a7094c349c5df0c71094e4ca8253139a10ec017801f076204cc64286b118e631ec5b38c35153a1a4c6d84253849e094c688c093139a06fc9f7843a84a726544e6843b005e007c1d8813304a62da46888117153d344611f842518fa30dc6e883cf1f6a1fb2129c253049e08fc21286b116b6309c5488c6f079e045c6e88cf90fda359c3a68509132634445d54de1939a10ea6e0c5570baa16126d8c51d1acd36b6251817b0a29230e23e88c29a07175c6814ce98bae33a26cfc47d0895367634185ba9b1f1a6c16791729b070edc235843a932b14840bc89949b03363c31a470b8e16372a6b3c69b1cd12106049803302562102472c01f076223926a7c343064135163f687d911e1239647284b89a7b48841ac4d39805e007c09840d5804a0352697c49d0065035606a93949a5b1ecc3ee4d29901e1d2c3d682df0c8a12a2692d1a9243a448a690c17f150534461c78d309a1b31ac6268bb718b629242958ee69a0719f46e74ce98cfa16ea671d2051c11332e08b811513a932fe24f86649957123c6e5921d094d322e24f814b1fd910f6073843c8e171c2c71749cd88de18d24cecde1245a192a4cac5150c9a1a64734499386621eda4c6ce65095916262ef858892fb075c150826092e707e4144481190221c3a4b1c6751631258607289928af30a342bc495d835e34a2370c1af0dc1256e07d8d24929f037c671494381ca370249ec08512c5230e1e588c2924f01949224903836a36b2471c0df1a19208622e88209037038c40d43ab80720eaa0e5c60b03951f3602087cc8b2b105c2ca48df8362256a46bc66b1205232e0708d66918306cc6c1481d81c22072405c0671015202601b8808904b147c412447988ae11e2451c10312d5219e15491bc90b314848fc4847868e3f023fec0dd0ff9194604386970d32022c69e91f51a72022469793791a5a4f9c6a286590ca2211a415c6091f0d05c615181708e130a84655419d8152015c433413da24a44842088e6a81d3183c30380bd01d2033405680ab116a007c21f40e98c1e181c05e9351087622d400f80ae817b216441f80aa8163181c05840bb80aa080a058c19d010a022c41580891e5a1c24307860d0162035c12d81d1017502c60ce882b017a02c4042808901163cb430783ad0196096c00e80e8817b1834307808501161c24018801f040602ee78589a703d22302058c08501163d740588f5900de232c31b80b98bb21012058c0850112022c796860f075a04f430687090162003405e80b901760f8c4518f0b03a2096c10182a5009e367c6fc8dc50ffd228e1f1813d0c1a183c0458085114637e403488cb1b3e26cc2ec85be9197021404580891e5a020c43f4855a6a210ec24a8841876212e2415c60d0e122154307819d0d5202c4006800b00020214044882b1082232c237846b1e5e3ccc79588d71dfe238c6f7841500f61b1493c928122b201d479882251e21235e04280891e5e021c77688a31bde237c79282db032a3af2451c4151145232e0ce8089010a1aa438488550c1e20ac420860d087600c400f83b1076e080c7948f2b1dfe021404488cb1e5d21060438085075a210406b846f08d6096c12e803103be10fc0bc85151dd63bf477b8655108d21069a8843b0062)))) (q (q (ReplayFast.packedGroup 6 0x4fc5cb8ed49bb7154c56d8be7143607a42e78c8182221e7e3cf857298cf30bc57c8a41175e0264088899317ff483c0c848119022154c6338bff15fe2b544ee86710b92231c19a91b50d212ffe2a9809903d216641e585c3141a19c42e483350d222ffc4074c6798622b6c50d85c903d204443cf9128902330bc63b8af91806290433880990b9a044419a88110d21311628f866b120e1834307842515c2154c3588c2715ea02640f4859918570f2c5fe45838c1a155c2ea8582982b1a0c3324bff8a3e12545ff4c119ea647da5ffc7d70e9647dc1718bed8786043c25c4811902206425cbc51f092a2dee02e84f980b212e2127c60d1c7502f605e824f189902f627c80bd23ea4d4421f80d708de00c400f83bd077e33a43f4821f0c621e2c10185e3069a08da318c60d0c611fa6333869b059e1a0433244f9817a13e43cbc60d0f2d13e612780bd26a210fc06b846f006200bc00f878b04b6313c2378879168603343c580ab0406383c61e8c4918322b945cc81bd0aa607a415e83310cea05fc54582dd01321d247748f0d09f21af23c5c60f0c69093e3f481bd017a47d41279351087e0efc2378b7b19d21aac307860d003e00c410191c9005e035c12d878b172d2fae10f8234972f087c913823496f7093c05e93510fd2183c06b843f0062096c1de802f0d5647d40de887902fe1e848f6865709c613c2599c39b1d811fa612780bd26a210fc30683bf08de47d42128b3319d22ab405e824f166610fc1df935108de47d4674860f01ae00c400f860d04060ec421289ed0fd222d410f8a2103d22dec1e790a9215a42ac85790830a8e165c6384b7b9e56045450d47e98d1622d43f4811514812cce992824f0c1e02f43068b3296bb17642dd4b33a6a2035c21f803104b6007c10183b113a22b8443c8b3318ea30dc58283cf03d242b42a390aa9667154c3588af518c2309c5d581e9091e0f3c15e867524be47da570cc7d15bf1ac46374aad98f631cc61a8c811186302a543cc6118462fec4618c6694432bd456a8aff11862b6a4f6cb5b16be2cdc5b188c3165527463268b6891e71e642254641879e1902453c21b1cd11fa62128c6f18c62ebc692848f057a315433f8e9f24291e5e71d89cd27291e2e167817f23d917a608989f0849f02f40c7c9cd26a102f60c7824f0c1a03a430780bd0f2e17a45708c15150e311404c83d917da04bc4e883cb1d8917a6127860f017a063c5458797049e183c05e818f1b0603a421285e90f16154c3f481e9183202642cc83cb17de22d45bd812f14060444197834d1d811fa63078ae48f1718343078c1115be311c04c88b5172e0f645f5812f144220dc15e832f1d8a3b1c16f840d20de1d3a2f4c797031e093c306860f0d561aa42128c1918922b9404c855303d21e2c453887902ca2e6415e83311bb60b742f4874f0c261f6c4ca85728f1708fc3c54797831e2d0a1f0c23f1ba1063e12780e90c1e109405e818f153a1aa43cb87e911e60f8461a48f38c1a1aa461580991c7e0f245ff47e98c1e2c0a3cbc60d0c1e2ccc5ae8aad01320f3c1ec812f13da044c762418f849e183c05e818f0f2e1fa447981e9079e1b743ee87df0f661d4c6658e1891e7093c30780bd0c1a23cc54a4d8f8fca1e1a479c24f0d52063c3cb87e9084a026471f83c90c1a300a3f4c24f0c1e02f4540818f0f2e093c3068c2f03d23c6c08b8e3723ed1e7e3ea87df0fd21d4c6e888f31dd51e5e127860f017a063c30787970f3e293c1e78425022e20fc1e785530ae2171c7da87ed0bd2184c31b48b5859e21e41c78681068a0eb4191483f9c221f723cfc60f15b51e5e306860f15f1063e127860f017a2984212824f0d521aac30688b516be2cdc1e7809908a21e5c3cf87e90e2a374411f88a702ca063a288c6850d36024c74e88790a2220fc9298d8f006522d6127860f156102f635480bd11693d6615e82dc9ea7214c1714f4f8d0a0c9a77ec711153d272608a89c88ee70eb43b94ef7a51a3b4a724c68f0ae523ce11f887891531a042f188f28b331144457857487c30f3c04c8e3e849f0f844548599151616646268599049e19a471d843b08de18c47248e0e9c831d343ec82dd0ae60cb42e3869480ab0154057424f8b3210941278b4318322b94624809903d22fc41e5825323ed16661f088a90b322a74720824f07c222a42cc8a61084a293c5408a950aa607a436e87d50fd217a4733c6130c69344615e833105b922a62908375115116662cc8d111c7610ec2378631190a19a43588e4918e5344612783e10b322d9c2128d10924b0ef44924d11822e30d463d88791ccd166672085988c6317743184aa583c637022cccefd084a093c1f08aa50b32045c77b86ad0a1247b415d8657059e3cac04c8d111d3e0b7c79cc7511e671c4c0c94e9f865a3a7a795cc2f1dd607a43a787db23ee3c6e1e68be69def3bf4212824f07c22a942cc8f1b0132344477b8c7c9e373bdc61b4efd884a093c1f08aa50b32045c56d8efd0d5a14248f682bb0cae2c1457c83cf1dce0cb437e4efd849e0f8455284250b322b6c08b869b1dfa0f3c43c836f1aaa2b0c15e8f111dcf3b9c16f4f11865e276a77ec69b15ee0dbc6aa4ef78cce241a71fc11708a21e643cf87af0e2a12ac717848b02ca14522ccc1170d623bdc2cc80991a2231bc28e8e3e9a2307a41e78d109c7f) (ReplayFast.packedGroup 6 0xf3c36e81e70fb9378e42991f683cf1ecc0f34c43988631ca651c47d079646a46f1844a97d319ec2488f2a85af0dd4164812706920bb2105c66706ea1a6c0bc85211ed619fc42c849b0a72328c77582d704151f268fb83cb17d114ce22087c90a65310e6308c2707c2310a0bbc375005a05da60fc4910cf607a468f4bf5983e0f2c5fa4f7b81264bc27b8c2bd065e045416f4f6b86ea05e4773866306d212542908dfe8a232bac5d081e9057a390432a85108feb0af433d87f49ec71e343ee420b8876007c273820a9ec30dd4164834918ce3d760ca82ec9ea745440a8802d05ae0da2795d219235127e65a48b370922109c06a89f89e370f3460c4f0d878615d277bc5530bd53bae34d925106d13b9e29081791efe2a1e54385189d3f07a4829826f1cd31cec3ef487d83d221f271fc74b0df138f615e832f253138ee2e591289c6f07a47ac498d879a0454197898c87c3109c1e781e719561ec40b287ef07c247b24c6c1e91319094e248852b04a61402708d21b0fa934b66b78cce8abb0f3c0f38d2d0aed129e2ae84a7059248fa6e0cdc1183d37fe00e802d0415319e164834918cd37065d18b4b14620cbc6e04ddb857a123c90a4dc197462d2c5188bf5057a04541e48ee68abb19a41ba855c9b5b2d745c24d9f94362d745064d67966e2d9c5ae8b2a8abb1834483819b0ab927e65a489f1163227e49044d25822a3b9a674c4271a49035606a91a8990311b49a84c67900a0baa105c1310415311602b81aa988312442959208986304546924bff8cae1a52408c1151ded157630685dd0aba195c6e744a7894e14844084aa588da10ea548c3c924012a3e19989e68fd3045491547ab8c1a3702253c9d115221eac3588c6d104a123c3589325181a0f243f48aad094d20963588c368f572a444128c7518c2123c9928bab151e0af433a833103ce18343d587b50d7a1d4c2aa82dd154a31c25f6c80f0d212d7624783c908fa109c253844b155b1e6c3d8482593a22ab44128b5d264a31b461b8e9d091e109c0b291b30f8232ac3d783c909520454505420b841606aa5cdcdcb186e109c6424b5d9bfe3102556ce9d02ca2a4499286b118c22a3c613842719552a464128e0e8abb15744028584951f309c1e48bfc8abb19842ae8368950f11b42a0425785aa0d9a011c02303c2095c06c4a81811e00a41b44a2d8cea19c45d94a21829e0c824fccb510a562d224fbc08f01220daa0bbc17706d127b6066853a85ab0b5416b80329327023c04681aa928f28b42138a1091cb28dc1978ba6918719cc33a8b9a90b7251c484885b065e017a450c331066a27da412c52710230dd4334869b11411fa661b8c0d084e367a3dec33508f51e7e2e085bd0f2f11cc2014773871e21e434383430ee5176e2ed88968c63482416e874b0f71094e3e087bb2411093e1d8843e81ab1eec3e040bd817a094c06a879704a610fc1df935108de47d40748425049e4c946748aac84a702f412984eb017a19ac28f819d092a14540b2882501d22d9c54e8b030cd6147c483860d18f607a46428c3514920264088833517fe0b8a129c0bd0a3e125428a8165104a03a43358631033a22d45b38a9d186a2c0c5db8253149118c60749324833b183c6b340e9817a03a427580e9033a4d4423786310d52487a318c19d017a03a421f802f26a247d41de84e7077e1fa40a8846f19d218c41d8801f0062109471e860f04061ef44f684b9021e2a1c51081e91022230c3cf8c310b8611f485548c3970a2fcc506852b027e3f8a3cfc5531186172c3cf4811984e31c46298bfd14762eac1f683cb027e40823decb5f18c6315463b8c03175e31bc29584910aaa0af43de419d817a147c41280e9092a1454472843b08de489405e84950a3e145407484e71b5a2094472843b08de18c40a780cd1c7a183c0ce8165084a22d440889ed0aa628844c989f915022a644618a7a93f307a42a98e1117ce286c61885cb1901264e6138e11152120466178b5f152a2be45208baf04a7026417340e9817a03a406a82530f2f10fc018802f003e0ef43cb425381d210fc1df935108de094c8fa8425049e31f461b881118ea320c4618c0c90cb1a142b1866484a703a421f83bd003e00bc018825301aa02f43cb89d090232d7434184f286d347b41b482a304b5094e07480d5017a10fc018802f003e0ef412987978a4606f44204253887e00c49a880d708de1e2c12d887907620ef43cb82530a4e12e408786b115c2309c57a8bab03d20cc46158c108e230cc419a89f884a71e5c9a8846f0f1610fc01880d704b60efc017836f23ea05fc74e91ed0576195c5ae86b115c231c457a8bab0aa617240f4833110c903a60748b6901d202f41298825153d094e07480bd0a3e19ac483860d0c1e094a288c74d0fb20b845f6857485cf0af4088832f24220642129c425160a30dc63e81e90132154c2cc820787963032074c0bd104a03a453080e9017a147c33589070c1a10945af85530c1e2cdc558809916560f2c12988c681d302f4074851f0cd6241c3068825152a2a042a9871114f613942e788c713aa2a3c3ed8335040d03a605e84950a3e145433589070c1a03a4173860f02ca36b44128425188a13940a788110a22319c2a98ddb1c222b544ee8ac5118e044442989929c23147c24a809903d216641e183cb097228345f98b850256)) (q (ReplayFast.packedGroup 6 0x483c4dd47bf891e044c25487bf246930ee0a583269873118427d90889863189c31b479f8d0a086c3cf4c2b848635aa349c5210d2521663308653064916d62da86648d27365406c46498c1a1a4a1e0c49d07810806324885883eb08040fa426d848609b25fac5352141234646885ea8db72b2c5fa86da901b1a6c1ba880c984b1d4c40c86909847187c2ff4c1f8d0632fa2dfc7090b7d3076785909b04ce424260cd0ff211609ac7924ba781262e9a3fac69913f224022dfc5bf0fea3272480c49b1201303e30685d509892fd692e8cd904ce1dd2465c04311952fa60e8825e976b0b241764ba7876200ca5d2c3b1139a10e25d1c0f102852e6e151826097334e6c05043bd877a10e25cac4b909ca19543318499235a073c5c5c14f064d07d61bf81f496e30aac3164b659cee451c208914a96bb261431b4b4b954a14620fac1f5143e2d2a5abc68513f219925a5c11f05d92c6601c807896070ebc50f4af3864e2bc6083866495db2c741218b6495bb104c20f8e7e8993132426891d895031a1c65f4a378c06188c12c4a31823e00ca50fc2cb059a00ca4fcc2d113f1136650a8634899b13642668664942b032c066862c93f30b4c01949e98c5a18da4c6c06519f5246e09382ee91e71a1c24f82d30cc923963318322918f1a0443c48c381fe040433248b58c161a5c357487985a60c8a431c2bf057a2dc2370c1c90dc121663388c58901b14943574801872203622b6c3750ada0baa3fac6830b791fb658c833313e11f268128e27082a40823ccc553118d1dce1d784068e2311bc7bd46bd84761bc411b44bd8d0a16f2253c63105d5081e1e78206891739a413842bb837a008a103c3cd17c905de48d91b28047008c253817718dd079e3888b11066627a20bbc6b10046079c2538c7c8047079c9928177040e008c16782bb09162bd45d581e90662309c61584ab9bc60b72245c0230592079c4e842078d6205de01182cf0592079c10340238046079c992402380461af429384ab02ee154c24584bd092628ec6308af5066a07a43cc8c270fda109c2f7823f10f22eac15e82dd0e9e1f6c4638bfc897b079c279448b82ee079c63a43e18d061994105c5610979008e0f3932502ee0dd4621855307c212ac0bb81e702f2008c74e8ee71186122c707820b17551b762b182150b811af601186dc895712ac0bb86bd16b512ae0bb837516b612ac621444b83c647ca0bbc6b10896079c0bb8773040f2ee45258b69190a2c1415e832f0aa607a416e874f0fb615d41038c368f331f643a682e305ba043c3218f0d097105de1ba817704a70e3c9b841778f32079c225817706ea1f240b2880102ca317428087c10fea2ed41298a468feb12442a987f51771200658b8b4704a627ba3e4c4f7100a47b429e8c5d16d232145828bb9075a14ac248855303d20af433d8151210e191c7f1875305ee0b723ccc1e70f3231b4011c375150205e4402836923da0eb4011479983ce0f8463686dd892a3b9a225c44b0d7b0dd4093834705d918c60f981fd006515b67ae880488971ac41f0c1e7094e31f40f383e11609008e1ba817923da077c42c85390372008a1f0c44b07c2079c2b682bb059e274499281e9186e0f3c36e87dd0fbe1ecc3a98e1905ba045423d456d88960f840f389d1264a07a43188c6d0d7a2ee474e8165186e15b45cd46bd83ce18c463683e113a2112c71e8a4a8c630dd41f081790a4237fc1b443e18592079c992844b06ea12ac63683e1186d15b670886dc8a230f3c41f86dc89570b241ba8179100a47ca225c1e71c1d0b5e6a28ef684170af419886bd100215b440682dd0ade1a420f3c2d709ce129c7b081e716be22d45d78c49148238f41058c6285af079c45a84a706ea112c16b898d1ea614f46378c55175e31ec5208c63027e14ac05e9035084e30ba225c1e7094e31bc0f384a718aa31ec6248c2f08963dac6318b5d1805112e63d837505920d2463382ed02f2043c6748c6283cf079c273844b18e6079c4c688b505ae112c2888b5b0956124462944ab9756154c51d87c9095514465768ba3169628c40f482bd065e0b743a787db17ea47da255c2bd065e347c33d8c5283cf112c45a8f610416079c5798c3f184a2d5c5d38a3711ca317c0f4848f079e0af408a82dd251612aa0f3cf610416112c45a851116b618c424781e70f322e2a0f3c1e70f9307a457a4799857a2854197928e8c63303c56e8b95143e07a419782bd10c61f22288cdc11875112e47984e711e60b5c29388b5131a27e4578844b16062edc5248c5b03d20af4197852b092218c2225c44b17262e845c284271945112e2a982bd1732112c50d832f1749112e15e8553084e11f41e58be9089614443cc4ba5857a2b6c60f8c1c97332f9c7758bf295e3308c5d28c6b15e228d415e832f03d20b743a787db23ee0f2c5fd49f996ce27e45a8498d85ae082a479c8b5186219fc7b08c3918a226344798b991c7a2e4c6d68bb69733367c52448f397322b946268c1917e20af40f48553084e11f41e58e4111e526365d28af1187a28d44c68bfa98a32d0c6b38b5098733d841054c31916a3d847b58c511a1a27e461c8b9317422e644fd8427186134366868b66987331442a989f9057a30e471e8a1b1dd628ba61ccc3918323bae2138be898a32d446288ba5187a28d415e832f10211f2636e87c883cf) (q (ReplayFast.packedGroup 6 0x2504405839b129d250641e89410605253e8e3823c9283006404189bf005220f410180c70b8e471c1a1823c8107252419e8f25018e171c35e821b1352020c2e785c912811a0604680911a15020e4e280830056009c00c80291a06262a19fc26904ce3e0a062c44f0832114204bc60b0189020e041833f0d023c9404b8ea7135d0cfe4a48082812f171c04b807101060cfc4a4c371011a02444258302867f0cfc09cc21b0475020e04b80710b8e020c41e8139012e20f4041834300e2034406780190052171c11e8203078e37ba09cc01900521a1410d8eef1bfd020e04b8dcf11d624340308093011a020c013801910ba1e841978949112204ac0888e43073604e47b68fa91d823eac07a8c6e9293061c04b8dcf11d6243442e832f011a0244721839b1292443489a8f43051a099c4a74949812e373c20b894882730184049808d0106023c7e890691de2419c09c8c6f827e0ea406e8037082e31bc6984dcf8b8e373a17dc5c7082e0bea6e7c0cf0122023c49f8dcf1c86195c2104def8c5a36026f5ce8b1e85025e04b89bf8b8e3d7a4d5c08d0122268e6f789a31bd609946f849a384ce09a47224097818e00648e3809692bf006406391c692bb099475f49059d7215bc76248b38a82147428c46818b8e24fa04bc0971d1a1a0445489ae8d03025c34085cb11522522340c8a91345025e74686810b8e241404b85931b9e26ba04bc0cf01a2024404780970c5a26d433084211c85025e0678029043e024c72c845f011a37b40478e35012239340338e2b1cbe16344d586010c0a182c33088b312be10844df8099012e25747294e8fa356387a4dfc08f1c6a009c07a87a11c3924163298657019e02440478421120a26fc4dac09301220d4a482d267019e00a410f80d10122179431689051c56164c4da4e2b9c9a179c72f4905819e00a410f80931d1e38ac72c907305fa241280ec4bb029d390e422880b8122023c1b5c36f06d50dc6048808f06e240720b7c80b02de237a6f7cdef1c8609ac73046818d023a3668189c48d033a34753834d0d013a9e4d185cb1291238624d851a8d03171c34a80d1019e00a447086810c5a087c753858f1cad3a364d780cf0052171c454821f120a395c1a680cf0122023c34a8e7f0cae10841798e8c9aab183c6aa43c78122024c1e3515d840a08d28adc1bd09e9455e18c86bca29b11cc373513f8cce19ac278512d81e206d40a1512b8a1e14ea893c0e501c6366a457c0f10289114e22988af0aed448632182dca21305e474e4da39b463842882c45923823842881c1b3174543fe0728c6aa1ef1a8c31c50f193de07a451f50eb9512045452f50df8f4200b410f50bb842e08ea859c0e7264542c64c284e2a15f0afc1218358a15b0d1c1cf50ab86de0e7a854c66b070235ca84dc4cf1939230e4618032a13319ac1938af311ae053a6aec01d1ab942560fd86110b092d8624d83bc9637018484a4aab95562c6c1218b60a12b018c0338e28a123038c5b7508f84964e8a846c66b0d32147c357508b8d521ab41424c238abe308a843c5270971420e30f8da491cb195447246dd8d061b747bd80328e67119c399507f81ba01ea83cc2a504c141de1a1821b046d41d61e58570a0e741cc875858d21ed41ce2c9858f2331238e0c488e284f7268c45e81e911d50106020826b04f61f324a7c037129d41be016812aa0cb00dc04d506381ea050a830c0f502e5417e9298258a0bb11b44b8505b851a4932157c267051a0aba82cc3b507b9415e2c08bfea08f494c65b5041806e01e27b9c4151ee540f60be8ff180363fc21aac2c306a940862ec8636a03702240438eec9eb711742338f5a8af715ec5ff4429838e09942144ff1805e0f727f1c089051a200a7f0c103029d3f5602691f09f9b11ac1db8cce8fcf163c52c87270fce17427e5cdc507e63f160068fc3802633827e0c3b1154936063068d808c3b11a430e4fb786f20e7a7dad2e904692aee3078aba9f4703ec0a84f9986de20041cf4f93822e1eda7c4c34304753e1e071824b00f5204615e833110213cae22b848497ff0174101434b869607fc5ff82eb0d563caa7bfc11309593dee2b083ff0b813dae09391369ec3197c28a8519077e2a927aec46d08713d4e8f48b710c6d16f62af85bc9e5741dc34a4f2586ee07fc66a4f0d867a48c266ac33d19a93c2e073845b2499347e2a987db0fde347c2b94efb80ba2e9a77bc46108b611a48d24eeb81ce1212773c06127a139a62d591ba9c831ea43a343a788860e9a71ec2f719ad386604882a101b1384622f83a907e1077e12e825903be17f269fc1b51a7d130628f84c09bff080c11c4de581c601ea1e9c77d07a5378e907818c9b8317e421d4dad8a4e481a6cfc6ab073d265e4e086b1132d359e342833f1df5351616391f29a6346bc03d4d1f9dee078c11f82809a1b02a41444cfb8c163792674c2a524a634c24a1c45912852b1e1498ac69847181c6114c318bb230c20e5c37303951f3606f87cc97eb14745fa4bb586e22ed266cc0fb029d32fe03192ac99470dec8964bd988ae2f623e7c0630f9d31ce17985a098df0014009845f082e136c1f84c6b883600f403c4c678e461b2c03b80050855318602d91ff0259317e3eb857698b70df40fb82ea98b3045c4dd4c5386fa1aba628c6ab0c69310e02d83da987f0b341764c3da46a) (ReplayFast.packedGroup 6 0x8140a682090e3e4bec8b385e5231e3b442f38d831d9114b6489846b08e2115403480ed231e3b4475f829d04623ae40e2820500ca3b240458ecd1d96039c64c8ec523ca08cc0a682090e3e1c9c99f87910f524b9423c852d2399463e15583c508e600ac06c4d358106164c2c78ec71a6a3b420a6c2f101da3aec76082f7029a3ad28c6c35102e933c6768845d01ce162c14580d7097633c475a80630366084475d82a11d7a4a4492742118366018c17e8fd925ca4cbc99f800f04213f66004800b1fb1462e073828b054e0a8c75d8ebd106a3ae447e91ef278d33c61ff8cf0a31308449348956a30b133c76651839d6a0c64761517f851a4f1a578c10515e1423e1468265211d45f66a98de69e7712ec25f8f3a9b3306d40d88d989a670e746f34145854e32f465d802d021205143328a810d06087a0a2c0ef005e00b409b808f09760a9c0368cbd1976194c2d7821f05e20c348be8ec11d7a34cc0a286f525522614645876f01b62dbc75f4d339d6a05646f3853b01da34cc271517d862a0a9c0eb836304c217dc4808a8124750fde93c929d07ee0bc418c830d1d6a3b040ac814687ef32bc64b8ec70b16169c1fb9173882e3b3a8b5c5f922cb22cc2a151599d82088475c51518bca098286fc089052e4b92858c0b70182116422b845b08ba3b1c7648ecd1da23f3435d8ebea0e70a3c75f4def876645fa360c06d197a32ec9d180771d7200d40e7803d00660ecc762453b99323b142a590731d8e03b4765840d08b20e8c033806923921bc400c801b1d724e1c2e88eb51d9e14bc119822b1da23afc7608ebb0ede14ec0738def05ee3b0c6a783f111ea06cc3605073a28a133c68184f29bdf0a3c4894d77838a0a3c073847508de3b34764808b08b2019c35a8d770f0e4b8492c92e5041206d40d882f11b333ad46cc8eb69aef0ea46bb83f30b263b3a1cec6b500ce3afc073803b00f61b1493c9281073a3aec14781c50eee082476882f108ea11bc7668ec9248e38440da81b109763ad48a88eb6873b1ad475f80e7007601ec36787a90d8a49e422a839d0b16354c768847508de3b34764808b1c2212ec25f8eb521be3f8418c8eb71d8606bc6f7439d88aa039c6878ec908de3b441ce8488a0d303b48ee8de70d6a00ec7ef4f3b82a23ad252ccebf14b23b2a297cecb0a5e3afa6bbc3a908be38441f9853b1da2165c489c22b1d7514ee25d8f3b0a76244c75a453b897603b425f8ecd1932152c369853b09da149c809491381da3f840a989131d6e0bc415582a505523afc7618ebd1d763b2c07381c91aed3cee25d84751d9a12fc75a814f1e57006c8e445d187461ad422c80831e5615bc75f80e70ba2164c75d82a920d211bc76486191e760e9a834c0ed00d203627efc0e500f517462e883f29e573b446ee8ebe9b1f039c2444a599bba14bc76746b5882a10347d08de68a5f1ad452c439d882a119c3ff8d0f07ee3cac764852f073a3b322e8cd8f0ba13f2664e8ec69f7b01943728ce1058a004c2184959811225627d0cc991d893e0e2cb846725c24cfc1f98cb9802601d241acddd1d9e1ddc3fbc2311bcd1dde073829d082a1cca1c6c4591d950ca62c788fd0e4e1ddc19485e7071a3b22194c3290a0b11747654171851e019467092ff197249340e181c90f963ae41318ebd0c2e05c48978cb70bca0d7c1b4438d8b1e03041478ecb1bba3b1c037846b076e46fc2828ec3071a46dc75e88fd0e4e1ddc30b85e5087514160db81af1d9a143c75b438d9d96377476383b700de020c65e8cbb071a3adc0d681b11d6a3b3426e850b0a0a3f340a7815300362d5c2af8f60871b08142878ecd036a3ad407685c7071a08ea3c4c001001620d235dc58b08e201bc2db85a51d763b3c14780830c4e036476580ed1bce107c35d909b1d911aee04584570f110e7622c839d0fee4b841f983a100260e8c35d8ec4873b0a4c07384590c2e17947c183f325c21e942448545154a0e740178eb7035e06b47618eb506321e827c1c3a115491aee23680930526116482e8aa50a1e179475b81af035a3b0c75a8f831d76165c35d4f8380d6377476782a701b203b452cca591bcd3cae1d18ec5000e003422c80e7052632647738de69bbb2b1c2c6829308b21cf43c7861a9aa73afc14980e7082a296476787450f0e1b346ee915894b30a4c07384150e663aec1128eb90076354a35ac29301ce08ac1188ebb1d72165c35a8a589de310547654eef8f42040c0a98eb703623bb62698ecc86b70d6c1c08cb69db7152c2714ed585d648c402c812c89ab124c85844cb89aa132c3324ea783ca08f274dcb051d1b1ac457a4e8b9d1609a41328eda9d173b541338fde9cbf332c5144e5389c21992722c9f91fad390e8f28fbc9bff37fc7e484471d9537fe22484431d9137be1488ee6931f03944c786189b9f03749354a8580a604ca3d1c4430c32179c3d18791085d18662218f2a890b4d642424299853218622dec61f0b79296e1fa87cf002300441f849cf939e2a1408a8a5a9997332c2f48a609a6319842fb842098df04240be49c58c0e188c31949af9f420dec09749a9882a103474d4993892630524a7c127129d262e90982e0929f0dfc4a0c5271325123e2478113095124a61218093011a024404780991e5a3bb421381691251202e358899a810726fc04180c7003200a42e3883d0406)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b2438d85a723aa3af427b918c8dc300bc1f384e10b723b1c1c381031d6e021c05a81af05623aec0328105020e187437282c5075218b40328cbd1976179421884f70a8619942fb86e08a87137c2a144e187ce0e1c0818eb7010e02d40d782b11d7601940178105020e187437282c50b6a4a4c1c180ef005a32f465d8ecd0e863b2427d88df06a23af42d385f70bca199421883a91d8e138429d47439d6e10ec38dc0650bca17e4370c6e11d79187665e8cbb0c3a3b3423284611d8e3b240edc53b03b6394a30ec5b9071a3b1a2dcc4dd0a7516d605a83870e861f9a1f3c38707cd16be2f285a71d790f9e76881031d6e06bc1588ebb00ca021c05a85b50b724b9497083e70976135c76385971f860fe21f3c1031d6e021c05a81af05623aec03285b925fe1f2c01783e71d9a16bc2cb84071d8d16be05a861d0bca16ba1f3c5b9005e331c763815305623aec2cb81031d6e021c05a81af07cd16e6082810308d2119c2318ecd1d8e3b248fd8fcc8b6b16d4341868502a516be0818eb7035e0e0c1588ebb020a02d401685ae8b6b162c76881031d6e06bc1c182b11d76041c08280b5005a32f465d86650abe16be2d38ebd0a0a25622d3c2611506096a158c2b1070f41cc76542b18b4e3b1c03381031d6e0ac418c8ec3035e04140838cbd19760c7c33282f1010e02d40f68ed11d96116497f8bbd035e02d40168cdb070e3af41a785f720f107b676581ed22f9169e0818eb705620c6476181af020a041c65e8cbb063e19940a582f1010e02d401785b11f9a333c764845508e23b2c766851b20e613ec4c493908563041c082802d197a32ec10f82b11d8e0fce2d885b90cc90ac665d8cbd020e0414016821f09462964768416f9aa63b2a0a0c431069e454205ac28b02de1c6c768802d1afe02d430f821e816b0b4c178871b1da20ac4763816f1afe02fc05a80ef197a32ec75f828d05223af476185f706320c6c18686651d6a3b040858eb7132a05640a08ced23c200ec3658eb9274e08948b942b19afe0fcc16985a71d860c641588eb5005e16dc29d849f028a04322d3c2d302de35fc0178cbd19760a7c14b8ed11d7a16dc2fb8a810a750fce6bf802d10ce0ac20b7c16f05631c6c76841498b4e05220b7cd7f051603bc016816f08e611d42378ecb1d8e3b3476482b1043e0bc435a83f31d6a12fc69f85a7a3c638421f9c02d1afe0a2c158821f197a32ec0818107063e0c647618ce923410ac60b784731d8e11bc76483a908ea3b347658d7f018603bc017801b0042009c65e8cbb0b16169c767841307e61e0493f82b1069e0b5446f84a302163ada158c16f0b1611bc76484751d9a11cc7638d7f051603bc01682611d7a0a5c761839512f60bc44818eb482df0a2c016816f04c20ac20b7c027051600846bf802f003632f465d82d502de18b4251c5af0b6905be017834f1afe0a2c07781070946042c24f8eb5272a3adc764862d0b1616dc763816f0a863b328b5d16b0946150a0edc46f0bea10ea0ecd1a5197a32ec0ec81db099546960188406a3430a5c75e51978b1616dc3ff8ec6a32b132c203519388ba0a7c97248038112200a3e7c7cf07e1464600f91c6a29b1ea4241507381ca26527d0c40d010135fe8398eba9a6b494c1304c73a10a3b224cac1471bcd257634584f29227148c25c49059d8e162c20447e7856e3afa38dc2931d7d0ca6037808301b246dc1538ebd1d763afc04481c91a6a038c1948d7e8e3303947734619897e3b342e8c475249516162db853b88e6333a158cebd051a3afa106c457074a10ba0f6c22b1d7e3774767414d8c1a16120a3c14d1d9e07b40a38ec70446174475c414781da0534767808303da051c31b82a92299051e75a81ed0e363b0c1138ec11d7e0bd40a341ed829a3b3c0768ebb056232641068ec7232647243788ebd003e00d475c8905039226142c588fd0e3e1c644ae81ec841b14ec7668c991d8a0ac475d814d1d9e020c0768593081e0e8c23283f30f0e4b8492c87a511fa3af4152820d1d6a1b9c2378ecb1d923afc0738618841b3aec0a68ecf0b263264762840f074614ec766846507e61e1c92c88fd1d7a1e148f082b1041a0bdc760822d1d72464475f420d841a003c69f43a7a3de335a158cc991da23b140a68ecf1d761c7415884191d950ac675c89050fcd05361d38ec7029a0ac476143a792260e9c7688771878a007c8e443a784623ae41d38ec304663b04639933f0e823afc297cac71d950ac611582b11d7505362978ed10e363aec1188eb91d7e05346bb8eca8e37088c1158eb91d9e1c6c76385d19d9617447d0471b80d203b404182a701b214b62398994874f14b40a6414783660a440a38de701c605649f84147836603b464c86f11d8a3ae40a387712329051e959933f0efa051c2d084bb1d7632741158ec91d963b3c1d283a6828f01bc0d98063028e248c0ac80090006003c6f38c9901da1bc475c91970ee22ef438d933f0b423aec1158ecf1d7e241414881ed04ca3af470c845525fe466e0738ecaa32f06cc75f919585220e2a8c9c47301da01a4048887e856308c475c82331d8231cc99f87411d7e0a6c2978ed105623af48c8c2a5012203b40348ecb1aee0362158c2311d720994158414d81da01a40a68ec70a5e3b4415580d90032471a0a6c06901da46dc75e82311d723afc14a81c50466) (ReplayFast.packedGroup 6 0x2de0a08eb500c602d465e8cbb063a02dc0a18ebb0b6e3b441628eb7010e06b41c392ff25524a5475f42c58212042c1f9414382823ad417982c4816f265416282f102823ad401680b702b214147608ed110ce108205bc0b70182115418e858b02823ad405a80ef005e100c25d814323c2319c75d85b70a0a3b4218ec02f063a1012210cebb07cf0bf41cd8ec2874b02d464b8ebd01123b9a18ec2c505e2050475a802d01ae087c75d82f385fa0bdc5998ec2858b050475a80b501de00bc162845508e211ac7668ec91d9606d40459073265e12ec20382c508e23b340a08eb508aa06d47659073016a11ac764808b00c64bfc3e584731da2162c30d42c59d9600bc201918520e600bc202858b0806127c25d81411d6a02d40778cbd197606d422d932f010e3f6475b8ebb02120fca0edce691d9d05c60b8807a82eb37940b8c005041105b617e8208828302d4077802f197a32ec0818105020e3adc043814102da05c476882ab054a0aa475f8ec31d7a3aec8cd835100ca0c740ba8ec70b723b340ed8ec911be118493b4175828205c476882a91d7605d41528ebd039202d475f842b0b263b3c1558ec319ae0bcc76081031d6e0d448cd822f08523ae20bac14102e23b441548ebb00ca040c75b82ab1d860a9475e835103923afc8cd816d01ae021c05a80ef005e1c7c99f92fb24fe4b94126817508be1794162431d828205c476882a91d760a9475e81c91d7e466c1558ec301ae040c75b8107020a02d465e8cbb0b1616b476386e10e4a10aa0b8c1711d7d0b1627b93951d9105c61628ec702e23aec0a080d7005e086426b8cce858b0b146f3806102063adc8cd816d010e02d423392ff255214ba162c1031d6e05040b88ebb054e3b0c1508ebd06a2466c21482231d7105c68cd81711d9a11a40b6806502063adc04380b525ca4b8497f9259058a3b1c2cb807519be004c17883f90976054a162c14101ae14c20b8c505233605b40818eb7010e02d40a080d7005e05c4763859719be0bc42bf416d8282035c06581031d6e041c082802f0042009c06081b1035e3b34761876f028e0a9c7688de71d7e3aec0b68ec705631ddc765416d997a32ec19484dd1d9e477c667414182063adc0178141063a3b1c0b681b11d9a05c626e840282db009c010814101b247740b68ed11d7e117406d83e71d860ac475d81031d6e021c0b8831d1d8e0b14764858b09ae3f3218ec16d1da2009c010814101b20ac475d80b501b6051c8ee86b50e66379a162c16d1da2118c01380210282036406d83e71d860ac475d806502063adc0438105016a03bc1628ec7063a052c8fd83951d9a0d3c0d8927711bd0c761628ec702da3b442318425004e00840a080d901b60f9c76182b11d76040c75b8107016a03bc0178ccf0b1610848b28ecc858b05b476882b11d76165c218416d804e00840a080d901b60f9c76182b11d7601940818eb7010e041c08280b5005e32f465d84410bca1384764853b058a187433285f71a623af4178814b0392335c38f933f25f61e44972824d02da0e92162c141197632f40818105020e0f9c761844109c23b24013802101b2036c75b80b501de0c741628395069e3afc15b873f24fe237c76684df22d514ee65d8cbd0206041408383e71d8611042708ec90b1616b42188ec689c317d42fc82c50cc911060a083e71d86041c082802f197a32ec5b8858b0b5a3b1c218843b1d9110c601380210282036406d82b11d7602d422f814723ba1ad42868de68843019404381b119be11041789293072a0d3c46f43a58bca157c218853b07523b1a162c31d084105061588ebb070e050475e81c908aa0f9c03281031d6e021c0838137016a03bc2a18ec708e211ac2398ecd0a363b2476881b109f6179c97f86e519c213843719259058a163c66b83a51d9e211c2f08b4d24c631a22a1cecb05623aec1c381411d7a11541f38ec300ca040c75b8087016a03bc2a18ed108ea11bc7668ec90362110497f929324b2237c66b834f05e20e522a1c1c908aa040c75b80b5003601d42cb872712b24e140d885a71d9a0ea42368ec8828311541588ebb02063adc05a814103623b3423a8471028e3b447638ecb1bce165c35a850c828311541588ebb00ca040c75b8087016a006c22092ff25ca1b94949925925c20b140a08ed10a8611ac7638ecb0b2e32e42d3c0cd0ffe4b446f3454382063adc04380b508aa0ac475d806508824a4c37282c502823b4497292e1019a03bc00d802d1d921384130834f11be3b342388ec71d96165c68791c71bcd13867648ed108aa021c05a80650dca0b1497f87cb0bca20ac1d284fb1d9a11c468a8ec6874b1154017801b08620e941ee8ec482831154077802d08e611d42378ec71d9a3b2427d88df075205021f3c2b11d7601940818eb7010e041405a80ef005a0e0c0d783e7070e16d494984e108aa11cc23a846f0dca3b1c7668ec9058a13ec46f83a906a216bc21844e18b6a4a4c1f3838702063adc0d7838305623aec0438107020a02d40168cbd197613842c585ad1d8e1b8475e85a70a8617942fc8ecd1d92119427d8fbc8dc306bc05a80ef005e07241a8895911fa05d422f871f09ee3b2497d93950bca09322a1c5a70bee17e433286831166150a270c5b525260f9c1c381031d6e06bc1c182b11d76041c08280ef005e00b430e84e10dc2)) (q (ReplayFast.packedGroup 6 0x2dc75d828f028e379c8cd81c91d8a00f420d8ee70f12022c2c58c72839301d476383af03923af40488ecb00ea3b1c0378ebf03b210148db80d908063b0c1528cf083b3051c6f380611d7e466c05b8ebb051e01d4763846b1d9211c4766924726090726765813b00ea3b1c75f80b71d760a3c0a38de723360184044895925ca162c99a81991d8a0ebc4c290b31da1066601e841b1fbd04ee09d8ecd08b63b2a09dc5051da2030403a8ec71d7e466c26786bb240501d676583e31d7e02dc75d828f028e379c8cd877700ea105422c8ed10a1a164c767813b1d7a024415280d900d63ad40cc8827033701843e992e51dce351c362933f000a4e9c09f8208833306cc0cc8ec2827702dc75d81471bce3afc14784592336105428685931d9e1ddc76883e300ea02d409d8ec3055607240cc8eb50dce023c75b81b1270e3b320ccc2ab016a32f465d81ad036a3adc766808f01b218bc0cc86af0336141c0bf41c9816e3aec0e4808908b2051c6f384151d7e0a3c8cd8061016a1f4c9728d470d8a4cfc25d93a7041204fc0ec413b816e3aec0e4808908b2051c6f384151d7e0a3c8cd8061016a04ec9728d47267e12ec10482fd03b3053c75a413b88b2051c6f384151d7e02dc75d828f016a06cc75a813b04121c9c94086c51bca001c0a784bb1a7504ee0d98eb505e23bba05bc1471bce04ec1548ed11d961084765813b05423af414580d71d7e051c6f380b71cd23b1401e841b03b102de09d8ebf1d960a8475e919b028e379c767841f044e086475c9085016d089e01d807b0d9a4aa48bf40b7839e3afc0a38de702760a8475e82a91da2035c067806d016a3b242f380b71b563b1402e8033075e0ed47638605082e163410c8c0483b3466c0a38de7044a01ec75c86cd04ca4aaa09dcecb00da3afc8cd81471bce018409d8ecf0106107c06c845503b214b47638ddd1da20ac423a846f043e3b3476482f104c2022c0a48eb5063234647614149897e05247088003270a1b3c21241d9828e379c7678ebf233602d40ec8ec70b6e11c423584011da23b34764821b042a0544218822683b3162c0a38de71d7e466c6ee8ed108de18a47648d0f0f0e4aa484882b91d7a098c1d6413b82763b1c75f82251d72051c6f3803b084a1b34954919b22fe3af403681471bce0e7470c413b9d7e051c6f380b50b5607b4766845b02763b440ec8293043e08a417882611d824214764808b25760e1a09dc5ab08e604ea218c1b51d6910a601e83a4884b10547ef43a58836263a1c3c96b1d6905c63838fde827701bc06c802b080901d67638ebb02763ae40e283871da201d499f8741158d04ee147806720e6115405a88351da211bc23a8ec91d9a022c1d486b502763f2c97f87d325ca164c92c86c525c23b3c1f88f3b05e205c43fb413b816a06d475a81470276379c7088787270a4964367816f02e10e1e06b8d771a650ac676884751d9a019c8398455039e075c75c8ebd051a200c1308d98844f107c1134261836a06dc8c1422780c2022c1498455087a3b9c8f28035075e476a0f6cd6d03da133c7628fcd007a263c76441ed883e3b3c2d5914482df0bc43d041458ab2161a0a1c08b1d9105061d783c4827702d480e410b8c160a2205bc06d0d9a4aa404180d905523afc2978ed0816b02dc763838d0042009c1138ecd028a05bc768847501b247740a2816f1da209841c383a502163aec05b8ec702823ad403180b5028e1ad46f38ebf1a8e050c3c3938524b21b3c0ba813b274d050e05b8ec70d6a05bc76882271d9a0e9423a81431d6e00bc7088ec90a1e10e20b7cebf016e3b1c0858ebb028e0ac46f34145874a042c75d80b71d8e050475a80b5070e0514768859704223b0c75f918b1d9505161d2810b1d76050475a80b501de0aac1528ec31d7a06cc17e8d8a8217051c6f3810b05523b4405b816f1d8d042e1138ecd02863adc085810902823ad405a80ef0042009c0168cbd19760e1c1d281ed1da2128c1308475043e0364178932f03663b0c0a281bf0a8110866a98ec6874b265476582271d9a12ec05b8ec7063b17446a98ed085eb11b489542c58a8a120a113c1431d6e089c17a82f1005a0c7475d82a7043e32ec65e810b0212128c16242f5863a3aec11382a702823ad40da80b71d8e12fc0a18eb70216042405a80ef005a32f465d8d3f0dee4e141c3932f0112022c0068ebd1d920fe41b1858b12fa087c2fd831b0cc9089e1c38ec305ea02dc76380ef02823ad41138d3f0dee4e14959831d1d7606d425f81431d6e042403180b5005a4cbc86f800d1d7a0fe4150858b043e3f5c4c042f5844e02dc76380ef02823ad469f86f7270a0c7475d81b5097e02d42108ebf07e2466c006932e844f0c7475d81411d6a06d405b8ec7097e02d417882f51d7e3b048cd8227044210846f38eb9007601ec36783a51dce4e142c58d1c884308a41138ecf082e379a18ec31d1d7d09860a18eb7005e00b4044808b1d7a0984764431d863a26521f3c5f920f10c768cd81411d6a06d405b8ec7097e050c75b80b5005e00b418e85971da20f9c044808b1d7a3b24152826188de17e4130817b27290f9e0a08eb5016a06d436f8ec1016e3b1c25f80ef07ce4cba18ecdc51f8a0fe2179c4bb0c310b1676881ed816e07b476341439d963afc1c381411d6a06b404380b71d8e018c05a8459260d) (q (ReplayFast.packedGroup 6 0xae624984970f3d0ac63039083184646fc6c242a18d2e1bca03ec62300f90a0e1e7857084c30ddc6a280591e19089e2b083ff0b7508460278202841f0df40fb8cd484130cf41cf420587624e520f6c60f0c71076e017801f0255075e049806d05522aa20e6c09308da0362003c0071e7a3c3c1328f30839307247bb901502b638b20e4c1c91c2605647d641c982ae055474141bb8caa198c192419b8cd2403a0b7c2431831051e1bd836f02f9050e042828d04ce493209dc607105641642fe410b852a256205bc2bf03d242bc121882903120b8205ac66d18a501de1e181cc80eb173c2bb40738c160954301403586ea1a6c3358d72801f198432983228017116c0db87d280130aac06c4007800e441c134909c800f09ac1339092800b0ddc786400380ae2e9a000c0011d7e0a44761828d1d7a0a4c768828f1d76030c05f80071d6a051c6f380031d8e001436282f307ed001603a91dd028e379c75f80031d8e1054000828f1d76001c75a80db274e41a40ac9158800700041488ec3051a3af41498ed1051e3aec06180bf000e3ad403a80db019a031c0a38de7016a32f465d85b7195e0c3418a831b1d8234b40ac84bb0d820fdc362400180ea00041c68ec723ba42c422d9184800300240038eb5028e379c002800300161b3495486c524f2001c75a81b51d9a06b475b800900023aec75f80b5001e0c5418d80351d8e01cc75c80771d7a075c1b19241225e25f41ad810a80ef01d406d917e80e701d48ee80c9018e051c6f380b5197a32ec09d8ec508360e8c1f884bb063900d603a91dd000e3ad40da8ecd035a3adc0a38de7197a32ec0f681bb07e5003e03a91dd0006002c36687e5000e3ad40d68eb70012000475d8ebf01b6032c0a38de7016a003c75e908f1d7208840f282251d82162c767841f0d1e174a007c1b92481000e00480011d76003c75f80071d6a01d406d81471bce018494d8035000600f401d8cbf1d8a3ae41788142801f02d465e8cbb0112022c0438ebd1d923adc0eb8363225e25f491d860b0a12392a000c009028e379c0038eb5000200160ac8b32800301d406d8ebf277e01d406d81471bce01dc00580010009002e03a80071d6a47740da8ecd01b6051c6f38c6b274e3b1435a8d6d1d8d001675f80071d6a01d406d80cd028e379c03087d325ca4a6c4c686c5267e001425d93a708560fb448240099d7e01d406d81471bce01840038eb51d8606cc00492e5267e4acc3e986c5019a0724762800b1d760bf48718cdf02ea05b40cd858b00e6003c21289231d8e12ec141400b816e001c75a8ec30366051c6f3806100ea036c00487d30d8a0724762800b006a00ec75c8143839e01d406580c9018e051c6f380b5043e162c0198ba7075e3b241128ec7103e3b3a005c0071d6a3b0c0d981471bce018403a80db00121f4c36281c91d8a4a6c0ac8ec123ba08840a18eb880133b0c0038eb500ea03240a38de7016a0224045800900163af4764816f1d72074477d8ec503921b1494e928102da3aec1108ec102b223020e4c075028e379c0cc91dc82df022c7648009000e3ad4761807502de3aec17e85a10e464a048f086c5124641a425d8fc882df01d405b91dd028e379c0448ebd0002001c75a80db192e05bc0ac8ec104523584767416f828e379c006807501b64e8c36286cd24f24aa48cb8ac71da102de7618075016e3aec0b781c91d8a477405a80891d7a075c0458ec900ea032477d8eb9010e3adc004800105e2001c75a80cd02861b1494e8923097636ec7638d3f1d9a07662a582f48287051c6f3807501b6033403d90690285072675f807523ba01d406d93bf028e06646f3416f800e3ad40d9807501b6051c6f380610fa61b140cd816f03323b120cdd1dd00e905be0038eb50366051c6f3806100ea036c3e986c505e2033406480c7016a32f465d8ebf25763b04184831302763ae401d90691dce050e763841f03b504ee0e78dee816f0bc40038eb51d8606cc03a80db019a051c6f391dd1d7e02dc09d8ec51b763b1c20a819b0002002c67f8de4827700f40cc841b1dce1b140059281041102de03a80071d6a081476181b301b602d425d8687102608441958eb70b16198c167817d2476148405b84cf0a2502de0a38de700ea47740038eb501b63b1c7f684150336143c0a14007816e07640e480070d8a4a0493c8ebf02763aec14780b7097602d42698ecd08ca0fc4009816f041107260a38ef11bcd001e05a87a11d7e04ec75d80b709760bc4776828f028e379c03a846523ba1ad42128175000e34ec393413b9d7e02dc25d807501b6051c6f38061016a1e8418c8ec3052204ec76381c90d8a4e1c766846504c2477435a8d47000210920e4cebf0eda02d43d083191d860a4417893871d9a09841c5413b89ae02de05a814e80eb02d403a8ec7039202dc2388ecd036a3ad4113814e816f01d476381471bce3afc05b8ebb0392083c75a81b31d8604ec0d68eb7011e01bc0da8ecd0ede3b441948ecf236e3af4147919b05421b143669281255238f49e38ec1045e3ae2107c2271d9601d47638ebf016e3aec14781471bce02d40a882f105421b149408209041e00142c58fcd05063b241d28ec48543089c76580751d8e051c6f381991b763b12113c1c900ea3b1c1138eb5036a4612113c07503b3135c76341c99d9604ec03a8ec71d7e) (ReplayFast.packedGroup 6 0x239e00b8ba68d77005c35d47f5802e1fd20fac01703e9200600b88009187005c50f48bf802e27e2318c0170c610b5600b82d49083005c42048b9802e46da44ec0171b791dbe00b876e81b3005c06c4033802e00ca292c01723590ba6292837505d20a8415d4893822e044c4ef488d879e280242fcc9d0b891ec6336837f054119063208bec8c8707a408b922b0f621ed43ed875305c20b8c3218e4890b70cd419889f28df7015c37d482f8d622f823ecc0af113a014c25c44bd97de081c60044a78cca10f600b8cc487a3005c25343418d5626ba141c4bf1201087600b81231461083e10e84bc81a72bc40a740c9887a37d2036c41121cd01ae14e88c280d30e8c1e8405f9c1238e46f98e7d1d02091c74240258542008a010c1130505005e02f832d00da01a400b85e30475005e4cb805f002e0084012833310bd009600b82f11296017c19680d3019201b442d8377073e06f447386bd072a259444688b90bb2177c5da8099135a267c08785670fb2064a010c32d15e5005e107805f065a005c5798908802f217c1a086491296017c0de832d00d601b42d78069004a008400b812b0a9a07241ee8fff097220ba1a0c3411381083e4a5805f10be243c19a88ed037a359c6a2820f1e4a001444989b103c622fc4d2810f1c7625a43ee80991e65239e03680691505216e42d88e695e7032403685e30d79017e02f894a8fb31f643874aa98a3a0a82545c51f202514d627b84388a2714d42894a8383ee08d2540c12706fe421c52dc66305d902d630780b494b315441414a3780b63112513c7d50fbe4ca439d8753016d27be24a8ca693d719941b2905e8be317c4757910123391c8e151876c8be317c43918ea4939f11143fe49a9811e0362105c20b16760f24598499588ba42ca4c9c9931e8e039c79a499381be038489c47cf813200023c4c45d08d2118c8d1453b8a76045c3c4400d94b600343e7450b810a022c77c43bd8a1611b41de472f8ce61cba4c7c089010a022c7964989931240ac230902e9313119422f903491633fcc80585e7200d10c645884311dc61124819497388b2117422b919892b701cc2378cfa92b3256473d81571c1525660aa81591f49248e7b7900d02b63892482c37304aa342a481c46f1b8124063798db51af52266048889886c30d8463748df97c6304c1e68c289187037439948c1817a1b02459c069009a230a19fc33f00011bae558833513b916465618f11155d04661bb811883d700fc06f826701e606242c8411985da0b3491887a102320ddc17781f70dd5046608c837705dd04660fb9139176a04640e88cb706ee0e7a08ccf471f5a07ac5da82d9222204640c4906b02fa04247cd46e98abe132a08cc26701be3eb401f901501e2026c36a86e902321c740e446eb80aa07ae45981871f5a0b647418039118240540e480f102321bac36581eb227123061bf82ed059a44dc3d048b386fe1c74177437d86fa07dc177487f81120a349724283879e20fc141467783b621522b3c5cb0aa241d22a0c3ed0cee1aac3ea87e11cce15020f0c56703c113162ec84c490cb30944dd484788de10e241acccb1cbe2a2c0888b429057009c095482789ca04ba40fc02f003e04ca086c6610cbe052c086453198b2483c298481380ba344a401d2a912a51ffe04384fb08c214ca3fbc1f103f200ca3f3c7e721d6044c0888b408fcf289c4e9811713dd09fe4be827e8fcb3fc425c429785360a5c85b458983f616223cfc4ad251614123c4d28b05c11e1e2698d9121411db632b864f0cba198c69a474382fa1462397c67517411c9e3c5825a8cf719ec5dc4725851e46020b6c29b02d90a6623182988e47104c4d4471f8cd6264a157c0df055d1c6e22e8eea8e0f117c84446f388b23e82113c683044d1b6e93e86da8af707542bd46e581ba4102371c03720fd1b863418f7a84031a2c10046df8c1e0e5a360c51f1d210d6e0ca835a8d7f181c84145e1810a406a1a5c5e106951aee2918b948d6b11b429f462385a62bca30ec607146d15e622a8bd88adb0b242b6446788ce15e230dc01b12b5186634c89008c130b4443240e98bca03a21dcc3af077212e2120c241174517ee2fe860308e621fa2eec0eb1b71174e0758ef28ba3016491745bb835a418a2dcc26720c916d615285f91bad143614e850c8b5f195435f45ad836e4a922d3d04322d116867b191a68b0f183c8544381870235522bfc21b1a9d15c630791ea8a8719ac85345418aa2172c2cd436789be325c1b3453b822e12b2298c117031914be2b988530a0914b688b8f4d04ce44f2286c4670b2e1cba284c5df2129108625b842087ef0fdc7458ed88a0f04fc1954505857e0b82270c23509bf0a9c10f41458c12051226ec1e90fae1d2c26dd1210ae50d4e66283528917076c2b4920b003a04aa220c5c91f3d0816236820480df01bc581443d9d2e111474a44319162408a210c05b1a720f7a1fbc0951d163f741358ff2877f35bc201420b964e2c841e78b22823f048c08f820a876b273c1da8113022e27aa1daca2302222cf21d2c0eb01590e36208838c873b109422c8eb2871b136c708438b820234ba1c3c3790c1e42321adc0fd02fd0cf602980a886570444197815f1c7e1eda194c5dd127d0c966b78406863b1ac461343139cde44e420d91328613122c2b942fd877e10fa179c60f12e5)))) (q (q (ReplayFast.packedGroup 6 0x19842b0856316072c0c17648f787da090c886483f879a20fc47b4bc184862b8a500d01f081a39f21bec0d7072909fe17582ed00b247120f7c37706fa28040fb827f03dd22fe2ad88bf11ad2e1e24a8b330762146211cc60f0436176411c828884df078c1374287812202341434b4b86f242325a0c6991e452cce24a8b4b098101de03b837e929f19c4348463f85ba18fc34841239502253c1ea8122933f0e8c1ce48939126267c529483b80e2457233dc6730cf516e606e85b886831a841a0420f8ac6083a308c32f1075162630885888a17021c285472386be1c8a598c1a5096a04ba593c345073d052620a81488f47115c3d1414381be050a56ec2c71da927de1b888ec873b10541ce438d807a0e320bac28f02e91cce92e904684af0a7439941f593ee095a091c1f5024529ee33a82bd24661a420a8cfa302a20b347cd4135940204d2425c60f0a8509fe029804d04fe08d209ac37d068e07dc1bf8129026a1bb413f413598b607dc11a92e9238e212c065876c81fb03f421d8135178128c61e683cb141d27ce974828892370e7c2ec8c6a8c630f345c34499879a0f2c5e1407780ee2a021bfc37f1235105e1b882c9176a048420b4205814247d410284e2892f2c0c31882ee8897153c330844b0ae50f461a383770cc6126424b83d083f707ec11e40258d360092347c28f1f0d19de05182f28c0300740f88d0c8b9b0de4307832a8b5b3a9c11d4595822230f229bc23d0476079415482a70c010dce1b0813505d9087609181fd03e60872091c37f1a4e0bbc09188c2843b0dfc10e88c305d90aee23485ac818b26fc06285c9057503160628c070c9203142e785cc8657304c14042bb818a173208fc0eb0509031615d80c5023e2cf4345860f06560dcc34d854326d10aee4df8b3d018a1a2c19582bb167a0314345832b0a6e171c2ca8c291461165606285950d1e300c53d8ad516662f9c71b8099141a1d440888f328b2b2cf45c24537a6d2031660280c4882f19ac4f94239a5d208e217dc2fb0b2a3a4c20c8ea0861f2b74741841722d1031632480c5037a2d02062c0830b8e0314598830e818b1a3c2e7811f167a2d045998a95175e31ec6178af9164e20ec173874f02ca1e6c29b8c63084e031229bc523092a130428c85370ced2d062e78ade96630d1c0df8c6718520362187c377023e2cf404185c715060d1c8f486370012319c0768395047a08ec1648b41061d204609780008adb14743a1411f937e047a288c6b11755047e602811f167a171c541834718ce0e542b68a1e823f144408f8b3d18aa2cc45998b2710222eba288cb3d0d16173c19582bb143e173c59885111655047e6028b3d0106316408f8c31950630c41ca4c6b872a319e06582190d79316659e8b3116662c9c19a81150a222ebc60182bd05be1d443d98ffb18a70f246174511964e04542e78c0b15aa07a42888be6988b2004614c6250c6d309e111822d064d003e00780d2982b2a9405e4c1387d60a12602c5c703d92cf64df8b3c85d31a6c1744c01a41623ca5f7c51d0d5d094e1b78252967b2cf45eccbd90b992fb63588c7097c71a2c2784be18926138a2e6cc030b9a31da5ecc5c90b9e301a5e0c4c108da03f2300cd9f0c65077e0ef8600974f2a2c81e84c0972b35041cf40fd892a147c3a180fd0a312d5e07d832695f32a5457c8099185d2d36066853e9683201401189ee8eff013425c430f8c6e1dfc87b84a281f70b1c187814f01f60bb2581c12916052cee59d8236967b171c1a1907716771c7409c4b339656173c5af4b3197e2173c6244b279482173c5064af3892a2bca581c12100652bce3358699172e3562453c38f0686229a578c2910015188e3118b8a9317123408b898a87c318c46a2411f868e2ed416491f303e607f4500866d0d360e2c57883e1023e157c0908a1e95e30e2c60a449d893a0f82518c371068e06fc4764a1f85920dbc8f9834703fa20145da80fd02592806164834718b51d5e1958c0c8a630cbc505432b86562e141998a0c86ab490c0e0432b970a28045e0853126d20d541c18a7b09ca28345f9813f15060cac595435594f62f0416184e5141a2fcc88c87570ec60d540b2816917f6152c2604531a6d229ec5f88a31070628340898a8316563e4c3a887b30a62448c5f94531943e14c2541c377215928c653d8bf109e2287c1aa8a0d0ed2044c389818c943f05940b48bf517f528060de93688c573ed41cb437d868e0df2314c6290c5603624c1c629130611ac6d2485f90be369233bc67715490dd6121837493f3044443245038cd636b21bac427092205a469e8502804b161c3358527004905de0bb92a6804b0dd401249f389260f824efc15902ae385a4e4d16d1e9645ec8bb90190506458a4e0c431019205644d8c9b1102f205c22284431e81205e8af84491e8903260648817088611246fc49b19e8e45c42239160935f48ec0d549ad897226a624984f2934b22fc19342b98cbe0ae24cfc893139122660df80d8802f005c44c4997802e26a22e8c0170ba11fde00b87f68bf7005c2fd4353802e0d4a0e6c01703990e2e00b838a87c3005c1f0411f802e047a03ec01700f925a600b918e8007005c0014965802e37ba4a5c0171df5002600b8008921f005c7224909802e2d5a2adc0170ab51b7600b86dc84af005c12b48ed802e3e62349c0170d25) (ReplayFast.packedGroup 6 0x560f5801502a206641a485e3018507ae00a815106922a040ccc1bd09d9054600a81bd09e500561a38014825340e420d9028802b24ec1bb801501da04a200ac93b06ee005434b86070a8618e42f184f281870ddc34a8657096e0bb200ac015018608d209ac43301b1030e00a8377194235141cf80a7854e0e5200aca8303fa04d41bb8945037e029c36d893b03320c0c1e88323047617642a1862f0bc6171c0a881f31606030c1d78b1b076200bc60981ff0a8a0b6425b854b176a11dc3ab817d01b20a2c27f81eb0232264c19d8015070a0eac7428e391cfe388c27084bf0ffd0eae2518a48870b285c728433b88ce292c10086911436203c3eb8799148107ae1c2801503d6117c22b8789233d07ae1d582f7067638b46fe8e1b1c4237a470f83e103d50cee19d833314910eae58d89c107c229221c2c38505ee22c41d58e8e870b17c41c283ab9b664efc1d544ff93f607244b983e1176e119e44184a31cde39fc7448e8108ce398a251c4150eee055480843e19636263c6358c5b18b21cf43a380e10f521f4c24384e1088a3aaa191ca8303e60ddc33684df12360b2419140c3928a24ec1bb8a8303fa04d40df80a70db6150c0cc830303e62c0c1e881ff0a4619b452d82e509d6152c191823b0c5e176406187570d1227dc3328d6f1b6211da061c66d033207cc541893b026a0c0c1e881fd06ee25140df80a70db6148c52d82e5064608ec2ec84eb03fe030c6d886890cc9030e336819903e62a0c49d813506060f440fe8377128a06fc05386db0a46296c172832304761764275868901850dce86890d7085239421b8c5e706e60ccc1f082f70862275c4e58a1306e227f21f0cdb300c2200465789c1070a13fc20d93351fd242e40da887e86e70dcc0ac82f713a628644ed8099195d0dce2188a7f178e2b646108371848605a47e740c386ee24ec4a2852314b60b9409a819906060f442a586c106b619b40f98a8303fa06fc05386db064608ec2ec85430c5e2c0c60981510a8a0b646b7806d0b4e0a5417b80c28647089426f84a30c6d0b3617b82958f920b3442641999276001425b81ff128a04d40029355127604840df8323029e066411d86372406075c17d888b17cd06664a2893b06ee2a0c09a800526aa1b6c2a1854b071e0dcc26083930242053c0f98c13064606fc275810f058e0bc40f1854505b2171c3178225064e19bc3c1887507c203641d0845517ce222c64e8b1b052a302c6068a0d03321a4440787d70e1a48a45ea8a77246a2fda14acb1b05060a541b8850d01ce0adc72084888a1b39cc2868e7886e339dc3ca8dfb1cd613840a141999b6628040ac837109121e9499a933f0dc6066466b8f2886e30dc48044a019b66270424487a5266a1b8c0cc8f1693833fbc82890bd21963c740d681429117270450647838bc215140618c9d26a22c6c2d3806d08aa0cdc63b819f052a200c07084e10fa61c0439e8449056e39c2270c1b1036a386a19bc4e10539030e19b845501861e24204888b12e61e0a19bc337186a27045244801900243e219bc5e7066e0c4c5e188830836206c88545e7940203242f882950bce039c15b875f9c82121a2f3c5e71ce90cde6678159066e0a743af8b57195d333e458837108363fa440d8ff686e33fbc40d8ffc8647086c191430386e20c0a609c25b04be032c06b89f6900731dc7588e77182638b423480df100521364268e28928b13cc2ed85e31289332e87790e921f243d487e90bf074603943d14135826a24ea581c8c31605296e52d84b8998f148c8f548019cba106c8744605900232dc0048604998b099c48042838506393a3bbcfa91f3a1ddc7d94cbf82b2056c7b44cbd807a3b7a1cbc60b072d32ee38c8ee701ba3d1a51eca3d0b1e164c8b74a3da1a6163486e4a339a0607ba3cacead20f640dc8ba879522a9285e869841521ad067e74c819f1d4518c63188b8c92770ddc50b893b068e289698d82ee942f1c7449dc93b09e20d2444b8945927e14da49dc5e309e10b2e46a82cb03dd24a69b48c0c922f427c20a90a2914b413c826905520921e8c8284875928a24cc48b88a510ea24a449d48df88363d1a14ecd43066e1d7c36584ff1e52106c7974295852a0a7473645979ce239dc7398e791be211242cb88de850739546f68e5d1cb6395c70e8e4d04ce0a0a14dc0e31a2d09de14a829d0536446a036c06d04ed15765128a3d1466157450b45a98b520efa65cc0cb03812d5e36584fe87fb0ff406c432386ee0b1c3428323058e1a145ab47839d6243ec83e903b1b661e0a455c8ab2451179e73c85e71cc101b6036841b082a4392036c06d21d932be78e841b1e2d31ee01c8037000131de6fa8dfb081a37da1c2d0b5070a4322639ce71081a39ca2f8ce2b1cb10bee17d85f089c305643e482cd8836104481641ef89c20e7a080c1ef06ee19b4053812d059a040490586650db60e7a19dc32d07561b2c3af833b18d6072262dcc5918b6055c70f82af1c4131ae0ad81591ee5158e02d805d05dd0eae1968db30ac60eac0ac8f730391316e70282af1c0d31666f48157000130a6614841b083e3d5a614cf65083a3d52609c13d16ca0abc6fd4a019d623aa42f38e6a8ac736cc27f83ab000104a637891c702520bba187c30f0ac5169e2d38a0120e23a0a5e1d17922e2179c88845639d0e45dc20a916c8ac3)) (q (ReplayFast.packedGroup 6 0x31521bfc3cf07962fc21bbca6101322cda1b9c0ad0c6e2f1450a43718c32126c18b84e285ff1a1c28e878705fd0da6050854d23d50d2e1eb83d5117d0d26293801b024a26ba1a3c86b0f0e243a19dc0fd15150cde08a82ee864f0d24019866307fe138a191ccb923d20eaa181c38f17350bfe28e851285fb0dec5a042ef8c7a34a434842ed837e01f207ec1db01f90bae34587bd0fd90b9626c80ac8043008431d8640859b044c38687ad0322123c0b28bf518c509060da824085971a5c25342a787660a9a163c83313910ab62af885e8557329c1b442a7a3b235d214ecae90132306a14dc6c30eb105e60bc8ff10ad9049e09384bc833f067c63c428389261f9213fcae3182e026454442618aea47dc2a88c7e84af007410f424f9aba0ecc2b442478d1613d201dc03b0849087619f8f8083ff0ab437341fd936a053c42c41f78aa216720f9c6750c8103260f580c902aa10c2061c3f702aa268a03bd085018600c403b41e594062234504419f97a6090c57b4179849e3f045d3417592b2248a0aec1790a42128421b851882af15442cd911f0ae504f66258bc1179501de2b28076826b301c60685c91805049e0938c4707920f34616412787960f3460b41238a3e01bc3a1843310a9048632f89b50a49046634c8bee820313b446484f4818710144c2908501ae077a05ac5d91846157c35f861f0b7d01de303861d0bf901be017851f086e1d0a036c31d186d01ae543851480bf10d46ca4015826a1a4a002c347000a1c7400283771449001600281bd00be00543438f3700be00141a38f6b09e9017e00281bd129201ac002834706ee08740fb803106fe017a035c06b069600141a3806b024613d2035c303000a0d1c1bb839f037201b41be80090c6e0d1c00a800500da3d24035406d976a008c0d287b080d7171c1a38005002a1d5c03584f506ee0bb432b8663093a0c0c540806f1862138c2948ae100ee1f743ed87d1102a01b42a4847d104901b663a8bab147628b4199869080d7001409384f480bf28cc27a400d87960f3456b4005800a0d1c0ae4005800a0d1c00a8377001a351434382c709ca2b7413f802f093e0c9c76d822504362d72006c377068e001424e81bf1292005409083eb03fe07dc0f981fd00be0bb41c58323027a00342728a1f0c0e01f431a400d86ee00141a3849d002a0e7c274839506fa32dc3ab82ab0c6a181c1f08005068e06fc00a82d909ca04b4080802f23ce00340368c770da6165c06f819e80bf00541a38005024207f40f981f703fe0ddc0df866d07d6078c24e8949073e13a42a286630cae198416482e506c2230c1918edb0e660e541be875709ca2fd41d786bd016a0aac2e386050da601ac02f824702320792035c06b13f615741b887891dee40fc17b880080d707240ba828300d6316417b8157018638320bac1e5023232fa09ec683027904864a488d50cae198c1bb82ef02421c0c09ec13d1db500161a3800502bb0ddc32e82ed05d607dc9aa86db150504f6336813d00b20b940f983490b4616c411d413d847a16ac11a412186ee0b2a061c4490c61001600a8f49000902d65b083b7016a479c399406f8ac601ba05acd8318464212006c5a700da0b3409e400586ee0d1c1cf8015097619b465c91e90382227406380db09ea124c00682f11a8a001413082c70d0e0e3c46b91d9021e12dc6be8121096a15842ad843d1ec20bf42b483bb016a18b406192550a7e142c1d085c7044a3fb409b815d00c204f40ba8ccb114a06c412b829b09462654790429ba19a432485a87a32189095e87390f3071a43b20bac29b04ae0a3c15b8741266a4cfc0ba425784ae450c214914884af095c1ce80371e7d0a6e14d828f056e206c3a091311f06449214dd14f228e0e348a5413d80da04f420a841b223a206c8a1413d827a206c5b2415d819230bc22587dd0d86057450d400d86ee0d1c1cf8cb9001a0f845da8394852b105480842839bfa38847478de91c36238c70f400d86ee0d1c65c839f001a0e52123c37321a9046663d82d902320bdc0ac829c823304641899205051e215c14d41e580c210c40f282470852115c7fb8edf1fa6400c81381b10285091e0e4833b13ad0796819841b2045017e02f811880d7200472d8e031c6a39646f682471ca900361bb8347093a005427a81c101b6031c8f48cb9113a19b416c834f05922ed46508059024212d420b80b5054218b40f288051bae0d6c0f9849708ce0034498806b111620bc5f2406b80da0a542d382f7066e03245c9400d874212ec268819f170a0a0c153806b05fe128c44d8f151e32474c7908f5b036a056400644a38dc61b3495482b7055e430217fc28f05ee0adc3a093351bca1b8c01e8f4080d701ac78990c7219600dc1ce406b85ee44f489a806b1e690a9e15382ff1fde3f947f58fe9198a3b5a17fc28f056e1d0499a8de50dc632f2153d0032012401401e839c85070a0c17f82a7056e1d0439f92e125f6128c17b8df30e4a398a251ce271c521bcc71642a79c420bdc737419f80da0a542d382f7066e31dc17f819f010a0a9c40189530e8a31ca24ec703187e1e82233c4cf1b061b021f0c4b718c10f462d184ca825304a471843ab8c5a18d21a4cc1f093a00ca19dcee51ffa099c80442a788ca116c75041eb9bfe390c7dd41998d2e157c38f4151805e0f7a061c2a113d1) (q (ReplayFast.packedGroup 6 0x60c0bb815704e2055c0bb818313e21bac41a8a2903d2094c4ff8a0d079a1e7a138c335025e1bac41a800700aa0ddc0004183837a0f5a0bbc183066a0f5c0ab832d037a13941f18b490dd6298458f827116a205a424883ab16ce05dc59b43ab8c0e0bb431a42718ad603f45a4866b155209c40fb8b2b0a820eaa1f1c5230cd6241c1c78d9e8307094c0ab83d70dd627c40f48b3d0ad60cb44ff82bf0d1a06f42728a2f03060f8c51a849121c22914342802105de080a1f1c56b000e080c016803102560f74545418393aa27fc00e801b003e0f8c0c18a3502d227c40f4856b141a105c5ff80bb143602641e58ef4882f28345178021148a101c1f6904487c72e5c00343d7800a1a2c35889d1066a28ea1d3c05904050d262ec85bc85331a5c14c410d8d0e14943358e4b062a423446b82cb24da2cc4086415782ae07b20f8c0a50691055e196837902ae183c0df81bd04a63edc00483bb0c5607c45cd832a82af1a2c27a832d0c1e055c0038abb0c564de42c34157870e0f5c249866b065a3edc1c9883d0bb2183c129868704c62cf417881e303e207e4112823102ae052c18b82cb06462e6c2c38acb0e621dd494f92bf074e0aca0abc66b262e392c4038b4d0c6a2f8430983e30d1a1ac40ab8c70855b229c5cd82ac87af0f5c0de895c87fb0ff43fb42ad84361a142bf8879029d025e30580970c520ab21ebc25317c60cb47db800703e225741c581bf173617321ddc22512fa2aea177c02d05a2084c5c542cda6de1b8a03ac005026a0bbc03a86b111420b321b6c36d1fa206d4836436d835a06c480b433781ce038c74142dd9f6e091e11781ec800735747f8800280eb091c335800d06f6149c15082ef004a01d41c3860f0b0e063c9af80a0848f0bbc123407585ba003417780230c9a3a3403a935c85df06f400642dd83ee109209ac0c50b9e1a2c2b5813480eb21f43588862801b15ac002800c80e70b241b68073005e05fa004c83d0f163edc31081bf00110036177833700ea003416e438d944e48a216ec33700ea001c0f182dd17250cde59b807580ea0bbe2e780c50d1604d60fb813480eb0bac03a42cd951e2c3a03ac2cd05de01d218ecd5d17fd0bbe00381e3063a0cdc0fb82dd176e0bbc914433797663d643a787db0b8615da18ec44122520af4177c7df0ea60b8c08889fa80eb2cac00381e3079601d43ed881512c61a42166c2cd0b9203140fb8a98859b29841668a61000e078c53782dd857a19d461282dc859b0cc419a89c68533157c484400d86620cd44fa4007800e192456f800d0b9203140038607098a2fb2138c00516c607de30384c4801b07dc006800715761b7c3458efd0d6205e451d832d0686044453d851083ef001c18e8007001a1a2c3588efd15ea07a404c8bfd0796414c74f84530faa1f743ef847f0fc21e7439d875308a209c46888b6f0a221d0439e8021267e1e3c6388cd7053219c40fb400d8d1600144e88007800e003419682cd167a3514324802105de0e941b4832d066e0cd450689dd13aa286c5228a2f07da07a41e580991e0e1dcc784433784022cac59b8b4907562d8c1e583ed0faa1f742a887e10f1a167c41d842285df00340038d450c920bbc010825309ca0cdc1b4cb5f066a290219bcb3d05fe0cdc19a836883cb28c40f2436993ba2754514864314690cde41a8b43166e29645b1420b91660144545400d800e094c6a28021167a192400684e50402082c5af8a95148227e45ea420b800e351400684e500420bbc1008b3d07ad00862ec9076801b001c1a18b3d1a8a1924097800d106e0f647d383370415003600382ef06862cf46a2800d00410bbe1a182cd8c1e20f455d83791f6e06fc300838f173601f43c5400d8c920f6409788351f0a3e9c17781e9001a2b42010c007167a35145a18b3714c200844f841f383b6101c21f8476800f0014175864908660da42ec81ed07760da42ec82cd0c3e1924309800503e613941d2872f0d22203c3a5800707190eee8108369859a192420b8abb0dbe1e2c3098a2d06f21a441dd838306d10eee40787630e961f5c40a823f0c1e00141c683bb1a3e35ac8e18543106a119c12a8bb7153a3e4c62644678f6e2dda1b4c2a506f220f430781bf00fa1c4430080a906d241e400d864f1a410b3632482cd0867171c06286070c66187c5ec42cd859a10cc1bfc5d903d90b3632484170bb2119c30f8625000a07cc272924b092d07ce324812f106a0b341ec8f8b1f7e07cc0f4837f166d125e46080fc88cf408420b401580560052037c49500dd112e28f8b86887b147c59943418d5a0d0221bc0051ab110d658a89ea85770a7c15d4149836a052207dc0fb02a510ce5168691101e1d2c20b8abb192e1b7c2be860f06f2098c0028649070e046409783d9071a20d46448cef19f2339c01e837f1e361a3a20bc649082d001e00389dd158a293c3088ab0800f1fac26e8007166e2d445b3823f0bd9105e0028417084b28b41ebc691101e1f5c1d584dd15fe0f5c56a4417945a1a44407874b07190f5e2b38ada877700141d5cb63000a2cdc2b38b2a871b290454a8b5f0c222eba19dc1bf0da501ce039895b087105e67db91e901d622e207ec49501fa05e419d438b8cd61a5c3058cc6866f312419b8a4083e72b1456d81f315c90b365d78c4914822a5457c86750d22203c3d682cd11ba) (ReplayFast.packedGroup 6 0x8d40868097055a07e4131839301b211540de838f002a0bc4278854d0a9644fc292827d132603f493685e1024a3d3c1b682d307fa210458d810b222644448868e63221e05247fa410b8216416c861412599b2053c7f886ba821b0d0c0df86bd0406415c00d80590249032613088a9068606fc064810d027b4c6c8e38051003604960a785af122613c2086c261001e0e4c0df80d911520d0c06486bd07320e3c11a81bd09e215342a5913f0a860a842b8862f01fa0c7408685af03e612e2086c61b029d03260078261037e22a406492e90e3a4c6c8e380510456007c203838f12f606f41a180150a96049459e86df178a1c2414c819f07ae04f4086833e824b44ec8528f4b04d62722064c00f071e25ec18d831504260e6413081bf037a0e4c4548343002a13c42a6854b227e0c941508571074a03f492a899324da049411e830f0c6e0c741018711058e016459e8be50192282a0ddd0d308ca4362007c8a909e219ac13081bf0686152c0dd820b0d0a086c007857e83774c6c8e38c99003606ea105c2610a4619ac1a18fb7037a06fc4548015073e367c1b783ab1a8218d410789d9240649b41728993024a0c8466c820a824b0d0c00a8217044a036400384550532049414290971e6a09a45824125863e0492142cb1b06da0a1214ccc1916090a167f181431e05098645484f2849b471c07b877e802b001400a421186f2047e08f832a82971a1c0a54015849a1a2c00a8649042106ee0a781bb1225093632488a9002a31f202ad34f00aa08f2108cb5f14820cd463e420784062ffc27c41eb95c6045c526416980020cfc1358f9482af076c1dc40ab811a0064048802904f622f4101821c802b00140ab80151152023c74e892d10ba02ac4dc883d0aa623ac041856b04f622f4297838d021e0454448897706f62502055c0ab02b70de434040ab800a23ac42e8083018e0064014856b04f622f410189b50a9e14bc8e3815b135500560028157065a00544548253037a02ac3f381eb06f23edc0f6860f071606fc0b441eb865a00540de88a902ae02ac1d5813d02ee043608688a903d6081c0888a9e840f290c50585cb040d082e19088e50fca053a103ca47071a274a0bbca4d0222276a055c32d002a06f412980ab06f23edc0f6860f037e00240b4c3bb00de0fac31540ab82ae02ac09ec00511522da2055c15701560436454825317b502ae196801504a622a40ab856b041602ac1c1839302d20a14282874f0e921f6c9948d6b027a05dc086889882ef081c13041698706094c45482110a0a1d3c3a487db265222dc0f581bd000a15ac12680fd02d205dc577421191520842055c8a9037e02ac14285050e9e1f6c14c821b0bb21af214cc56b024e0982142c8a903c607a40108ad307ae2b8c41f8b0081570e7c35088a904a606f42b580ab041e0844282874f0ea21f6c389824d246a319471d8bf8849b2a5c71d8a78842307a4582420f800a03f2105c3ab002907c61c981bf03bd005600a88a909e9052e1698c3a802b22a400a412581a6482c0a7405f871e0dbc593401584a6017c0ab832d002a00142b5814b03d63d4c2e3812506e107ae10d85d91675052e1cf8d9f0d4202ac19141258c1e0c8a055c66b0d0a0dfc2ec802106ee0ae40278436802b06e41bd839f072603642b584f3002a12ec2b5810d08aa0dec1cf81b90156161c0f881ed0c1e49c493e91c7077625a40c79297032e324c648873115961b2494f92d90ff219440d88547051e14ca055c4930d0e19ac002856b24aa27449928c37160a31b40f48427029649c4600923b024a471c0558437046a307418a8925087d052e309929708e622ac7f685c722ad00560dc837b073e0e4c06c8527070e36546c18014821b00141bf85d900420ddc312820f042101be142828903a20c0a02fc25300be10f434b866b000a055c19682f109e612ec343849303c201bc1c983490c0e052c1bc88b5100e47a444e80ed0cee18d48458397021a17dc1f39099081632cc2598c37086207ac06488af0eb60ce20a5c3930c0e055c002807713a23bf461b8b0503be2d347f680db0d0e1a5c2f2815705e20c5c18c814b08160b2c2a7807f1f12171c12641df8c0e036403e89cd03bd01be1968157087a179400282f10692181c7db81c101b60a6202fc32d087a082c28f85e50cd601bc1c984f300be036415080db02ae001417886ab06f20a6631c85c713a23bf461b8b05049a1544641424d813207a42b983090fbe1cec3a98c33051a2dbc3a0873f0eba4bec19c811105c21414160824c80df0cb421e84f321560cb40e080ed0a3e017c65c889d000a17940ab82f100de1e1c1a383211fae2e5c63783970e12274477e8c37160a07a44d183f70132056477f8f011dd21d84782420b892a1a5c33586850436229c2af860900de0a645cb82350cd6082a092c527024a28dc843443d8cd6149c1bd82a0884b231c510406b9fc201aa1b8cb05190a2a7c5b4838d17b50056343800515e60dec884866b00420e7c0dc839301b2005429c843d06e235f42b48d5d1515078634b82d10426476492981e08847197c3318622882f0f3459643e3879616842b3438d83d20e321ebcad30b962bf21bbc5d902710d26342821b0691060e18a823482ef2f3c5a78c2b18d1055e0c1815702ee15ac00c8029000a080c138c1bd000d060e4058177800a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e3c07f803d098204ca04dc2bb021601ec0c3810902fa0d9485b808906c2433c14b803d21b206dc1dd90d7007a436422d8143006e1c6203dd0d7007a4364085814301b603ac78a808501da39448618061006e01ec08190d301a604b47f3819520c2412c10d815d0136433c57886d0832b0e3c382415da18603b4728810b02860d8410d8195101205547c7412d820a25aa069c03d0206434c86c810b036206d40db904b1fce433c18b915280f703ac78a803d00f5016e1d890d4807b00f408586610cae358c6b280ed1ca204b4868805b01a63f9c0aa854b1f1e12dc276405b825a434406380cd0196430c44e8f1501da394408586570cc6050c86b8d631aca1b94362872902ba111486a83b103fa2a9482585e5049220240c48f8f01fe016c01985d103ba42048b390b68493042c06580c704c609ac1339081216e074c02e82d504b105760a186e50d8e4c4c01b810b0cae198c06d80cb018e358c6b28dcf0f9a02741318267043642040c390b72096074c02e843704b2062416a83d50592207c7c7412d818e033406590c3113a3c540768e510216195c331814321ae036c6b18d65089204b4825815d103a373c0c4826304d63e3c84080ff00b2174421b83a10ad61dea0aec0cb019a227478a80ed1ca2031c861803d0216198432b86631ac635940698fe702aa152c7c789ed01fe0924131826b04ce420485b81d30ba232cc12c815d0559092686b8449049104b606580cd113a3c5486b8449218603b4728803d04361ff436887790a9627b417a84f70259086e08586610cae198c0658d6304c6099c10d412d88f2435201ec0ed097604b486890d71ca2133c869803d133d04b686b812d08b235b4869421b886a42da096c4bb0216435c10d84cf09a6434c7f3812d01da39444a191e10b76412c0dc8360825b03b40858e5102aa3e3c07f805b096e06e40964133830e0014099421ba19e430c14880eb1e2a03b47288037010a050c06d84d31fce06cc773410b81da03ac78a828521a6394408590d708b2050c10d410b81d6394478a8143071e042c0758f1521ae111486a844921a20ec40fe904b1f820ef4066828521a6430c22c80672496358c6b284d109a619947f385f5035a24f486e4285821635946b180cd050a133c8a083bf0b6618da142c4cf0b524502085d0d7019a032c86c845b01da22747288f150216050c86b821b81b646e4371410b8216040c86980cb019a435c44e8f151ac63594222844921aa43446c18dbb0dd24212081c0cb019a436444e8f1501da394401b90c30286086c86a82cd020643741498f8721ae112486890c304c609ac1339081216e017414242cd8436435406580cd21ae227478a80ed1ca2430c22d82cd04c609ac1339081216e16d46eb90dd0bca0a4c4108c8f0f4d0b3606580cd113a3c540768e510493050c16687fc8437435c86180cb019a227478a80ed1ca2116c0a183a9088a086c4e786d50da24b843bc8e110a5610b210dd0d7088a050c065826304d6099c84090b71bae1794217838f0f25040e86180ed1ca2021403390d708b6050c06d80cd018e358c22483b9123e434485b83b112e20a3421d85e504361cb497d938b266a4df44a9803b03623f9c02e904b02060b8210dc267051a019c1249167038642044a5838f043606c40da904b02063f9a1dcc44912060ec486842859a6e0a1201dce51007642021c7d3350dc50dde99a814301d63c5437183ba82170aec03dd0d721b2116c0a180db01da3944861803700f6042c3674143a1ae050c86d841f0775050e1c780cd02861694076837682870e3c0668d631aca0ee41eb90d1237636ec2c583d109ae3f9c8618143057703ac78a4143a1ae437414990d9036a018c22e80db010a254c15d87cb219e185c2f28723028642da1ebd0d708360eee0768e508773435c1c780cd1ada133c86884030836007c8e48e50871f03b41c2438d89a63f9a1bbce5121ae0e1420d91bb21a10dc66848d070d5d01be037839e86cf224c5018a7502222c8a1a4c1111e7218420c6c11103190d1e44e86de84f720dc03a87e6843b19e45dc41fd8a1e3d72094c12903fa38742c78e3283fb107c20e902483e312bc1ef41698186056e0b4821c8257007483740ab90ce00c42c2400986860024055825303e207f2055c00500520064013802b037a0f1c095815b040622a44da83dd000e197c4898839015507f613d8343000a1a5c086802703f909ee1d5800500520d0c7db83c70032080c01384e9037a0054272883902563e14003827a867f005442d80150a622e0a19cc24311a226ea192c80f03c64a2218fc01516fa0cbc5024309a39200741b386bc8607178c0f642ef8c0e488a172cc7b00f10b860a787f50f410b1e07583ea85830a3c7ba42b9978a27a2156c02317d10a660e88259138a2fa2142c1d1000a080a11bc1e9046d09860f486b2846f001458b421b81be21fa10bc45708861c5a008d29d24f212fc23280110345054600d8150841f102420380cd2321055e0ab8406841738e4835841520cd07ce7a18df3082a3d1a0edc06100ce39fa0a4cfd5009a076c4d2413d97d208da086c00f065213c400785df021a18346a08542824b1aa431c410d865213ca085c7a91b1d032687889da812f1954211400f8192086c13088a9068606fc09e8343001e032434282ef043609840df88a90b16) (ReplayFast.packedGroup 6 0x116c0814081802212ec04a8085000643440348f8f002600f472880dd00820624825808108d60edc26784d7132e43647f3828b021203c40da91e107ea1b2c234939921ba0f1486d40819ca212ec00190d100d23e3c00990d311120b943629279253a020406081bb17460e32008c0691f1e00448258189008100467f08fe703b243640348f8f01e2000c868801321ae004407ccc9d21a500462068459034612fc37b93850101000e0348f8f0026000c78a8107193a434c86b804101c206248258c991ca20e1417286c51fc23f9c00881d921b103ce6d180788083435c0348f8f007e03cc07c80fb21a6010464c90d08083116402040fb80d23e3c01f8013099e135c86c8fe7021203c4377931324c2232c08d90d1094a01446af40f981e6435c07080691f1e00fc07c90d3193a43542228457013a1b4436c87790f52121c64c8545193a435486b801321a211e427b853d21b214ac50840f9a1ae01a47c7803f08b203e486880418892103402040f9993203ce86b80e100d23e3c01f80131ca2207486880ff0dca03e436286cf088a1ea486a8107193a434c22c84890a8a03ec86c82f520ba412c27b80f281f7004c00880fb1fcd03fe86b80131ca2207486880e1070a107c07f83af1ada436c86a857921b2475c22286d50db24acc3d484870a8a0424085c7730bae13ca084c0691f1e004c25d84d7225a3f9a001c6490005041e25d80691f1e004c08380ff2136135c86c8fe7036a2e8c8f086cb0dca3264728410780d632641c240ffa136436407f846b193a46fc27b90d7097601a47c78013007a116c26b8fe7048212040818f15032e36e2081c08500d23e3c009803d01e206d41fa828b132d03fe84d9085076211ac64e843b0abe46fc26090a107b21aa42ea88ac81e701a47c7818901e61b143638185262605cc0348f8f031200f40d881af21b2433c23688b901fd03ee22290d50126359402740b3888a0f6c02b8f1480f743fc9e4821680d301ec03490d1096e0ebc621406980d2435a03dc03d1982394486990d7070a116405990d1096e02cc86880e501f601ec2a28013007a36e46218f1507621b9486a86cf088a4532059c0fb00f6151400980b321fe4f2438b40ffa16e16e486140fb837a01ea07cc6e501ba1fea069c47501b102fe86e8293218502ce01e8449067a3c5203dc10121ae12dc868806980d201ae0098a0c80d300f420d8cc11ca1016e4a38a2a80a70014413404f800a04340a940138026435a01dc0f909e900de08086fd0caa421a009c013009e00f42a681c08027013c00983a5009e014c05980bf1aca358c009857d006e434c131827d2186092c01d4053809e004c1d28d651ac6004c027857d1ca2039401b90d308b2019c13e91eb00b64202027c03721a6116403380131ac635940c381a1032e06a47c7904b01e6013c728838501ca055401c8fe700a601ac02e90d1074601a486c807b219e034c1f884bb02a6025c21284b909dd034e043878125c249fc972919302e60a2c86e84fb113a11bc86a407b8072069c03d84bb073901ee046815301f60432035c1b121b201a69c384d3020e01ac29e405d9ca203940438d631aca017472590cf21860a4438c405d807a33dc840925700b709e48618fe3216d014e00981a11f1e013c7288545007200dc1c290d301ca11640b8404fa5d2004a01bc01325d200da021c053034200148f84037802600dc67e8f8e806f39440aa8fe709ae00dc8688fe12096358c0a98d65012e106c64e816721aa11c486c851b09f62fea01bc0131ac635941d78cfd1f1e05547f384d7025a35b40a98fe1012e32743b985f321b2412c28d90d523be13ec86d8b3d083e1a545fc40138026434464c803680830384242809c806f004c868823b046a160402e8e510086001478a803d1ac635942108f8f02aa3f9c02090d308b200dc222805b07b900de01b8fdf0d8e4c4c070809d12c2061c2a281c080830ebc09684d703e20102021c03d1ac6359435e80f71ca20e1411a83af102612bc25b8f8f02aa3f9c09684d70081004e78a80e1007a1124009840d083610648698e5121b608c48e39081003e430c13587cd078a1b5c86e92a905260aca009c0131ca2430c78a838f08921b543c987a50ffa1f3438d826304ce420486e90b703a216d4152825b21aa17941064041a3be101a009cf150892010c03d801f009e420403490db0ade430c3e680410daa004c1e9409b829e3f9a034c4490086038486187cd0daa1b64970877d0f521c6c86e83c521a6116403486f30906129425d854509d901ee01e91c680b300f407b90d11fc212ec451823121a64ba484090c31e2a09ac480403d807a436408580cd0196227478a90c300f63e3c1bb870500b2098c133821b216e412c0d881dd04b206240798d2a80b30ddc36a80cb019a227478a80ed1ca2016486b8d7b139e43444b890d480f7016401e90d906b6412c0d8810b00f6074c06580cd113a3c5404280ed1ca200dc86190d7007a436422d81430dc632ec363829105260a3498990cf21ba42dc391835f04b217e413189cf21a901ee06580cd113a3c5404280ed1ca200dc86190d7007a436422d814301b642043718cbb04d61b1c149828d2626437485b89cf013e0ee486a405989ee01ec04d904b01d63c540c48f8f01da034c02c823481a7042c27b807b0136412c0758f150312)) (q (ReplayFast.packedGroup 6 0x1640de804b00d62c741618b1d166a2d1c0fb8b6706ea2d3c32480fc80d7016c0228069065e23ac02c832d06de06fc622839e80d3016c022805d802a2ee202dc005066a00543f64059837a005402c800500b6003419a86491621016e02284f1037a01140258005002a016458b8111173e320c2918b8302ae0fb402d8fc70b963d7c5d6405b802a0cb429b81bf198101660228333065e0014594832f066601140028b47027e320c0de804b07da13c42918157000a005419681ed0a6e16449748153166a0264770404b80960cbc199800514bd012e00a8a6d066a00145284045837a005419684eb112e001409780450096298c5358a6714ca29441f6811500ba3f1c2e5864914d1012e022832d09d6001444b80150096016c02c405d802a0cb43b9820f0812101c90180d70062054c10f81c9025205644ef84191c19016619681ed037a001409780150a6e4ba41078059156a2ae455b8abf07920fb464c8fb880b7044c0888b0a80b3000404c8b89171e0fb47e385cb137e2e32025c1bd000a04bc00a832d06ce07b4559853725d21f3c5bc4045837a0cb42758005025e225c00a832f008a0d9c52981ed0a6e2a8c97487cf1641011619781bd09d600140228a571672044c1968005037a295c275812f112e00540f68537154e4ba43e78b2e808b13ac002832f168604fc0de832d09d600140978897002a01141f683b502a63de42098f76808b123409f81bd065a001434a866f065e131c3dc87ad11ba2a4452a4041800a27c201ec0290122006404982030c16180a00bc031003e080a009cf671c1d0046338821c800700f4728800321a201ac20d90d68007005c1d780110976100c23890d921ae1e5c3b9803d1ca2000c86a80131ac63594020812d1fc2054c04b904b23be146c27d90db083e281a020c01708e2436401e8e5121ae039486e845500d23e3c01c800321aa022c0098fe7036a430c1498cd2802301a47c7803d1ca200e400b801321ae03940088d6d21b2341408440118022005c08580408023151401e8e5121ae039400190d5002e011423890d900b200440254059a1ae000c86a801700820504009804508e20ebc22280b31e2a139436080570276016a025c0131421011600b8041075e100c8dd84e510261eac1ec4041847600f600180691f1e004c01e8c9923924ba400d8f151362001402089e1030e062408b904b141e27bc1ae824c802f005c025818700823c540d381a9032e0e1497391c8802f435c00b80e72185005e00190d5008a434c70893850d9e012c0c380411e2a023486b801700d23e3c009803d1aca2c64728804f00b2110c07b90d080b3005c00190d5008a434c708804b030e010478a87810f22065c8258c390101012e02290d3000643540348f8f0026435c02591cb1ca20e1401c80e501e5012e86b8045002e434c00190d500d23e3c2a2804b0afa3c5402080e1088a44140c484132096016486d404ba1ae000c86a90d308be39441c2800321aa01a47c780130072039403d807921a21b3c3d48483088a177478a40458976005c6b2814f004e013a00bd0d3007a3f9c04a8017097e4364369818725d2010478a4017812a01740348f8f00064354869809b0dde1e44989870709ee005c86c84fb209601140c3809c808b3cac0bf4017a1a6000c86a83a908be3f9c02e80bf07f2026c3778791085e15542f2870709ee1bd45de858b012a00f40228017216e030406e90cf0096412c0bf926d003600bc1b781f48097184c00190d500d23e3c00984fd06a2336c8c3867905f23c543f1804b180a02ba06ec47516e103060de9296813b065c78a90c3007e037c04e4045a1a6000c86a83a908be3f9c02e80bf07f2026c3778791085e179437a8bbd012a01a47c780f100ce022c86e8a3d1106185486d82312102011435b81c30182412c0d680dd05461c9a06ed0cf07120d3c7db825e8183019c00190d5011601a47c780f10752011435b81c308be1e4421785e50e0e13dc01e80c1219e06cc1c4834f023a48ea060c3631735026e00190d521a63f9c02e80bf0752117c1fc809500d23e3c07880670116004c01e88af034616ec88182f121b2412c867808f0ede28f486d82312102011404d842f0f261ae40e38dc9216d026e01e808f0ede000c04d40bf80d23e3c078800321aa0ea422f8013007a1e043c2879123c210bc45781a30b76440c17890d92096433c047876f0137372444140959ca201741c280691f1e00e400190d521a6117c00990d701ca46e403c405d9fce435c00190d5088a110c78a90d100ae17742e981a9209606b40348f8f00064354869845f00ce3264728838500720172008c1090dee1ea48e64003a1ae025407c8013000643440088e5121fe4cd40728061012a026c7f38fe12096021c05f81b121b211b492540bf88b2024c01e92e50516036423780be8137116404a809b0026000c86880111ca243fc362929d266a0394030803d034643642a582f5039a412c1458087035a4b9204dc0691f1e03bc078809a812b000c8688013012a1b1487f80111ca1025625d800321a249e494e86f321a6133c08490d8802300449748f148103134c86c40118006434400884bb0102025486990d70082038422486f308b210340c392e10f4a0b148e54095812a038486b40958022135c7f384cf21b211ac25d80691f1e01040c4904b21ae) (q (ReplayFast.packedGroup 6 0x149c037c343058e01ba054c0150086124c34f8b7b015200cc066802b005e03445e88221002a010c249869f16f602a401980cd005600bc0688bd1045e1b82068c23104461b72066c49301c2033427280d0819b1a6432c8687002a03343788bd101a60c34188820481c31a7c32c8687002a124c27284b901a203346608bd10442034e11785c081a31a6432c8687002a2e649cd853f19162f8418c80d104621702054c043013e1a1c00a83ff08022e6426b8c2707362f42021c04306f208e2021c379013e010c05180330c1e0a0414492e9015200541a18bd081531a1c249866b11ae494c2b4801f0766421c26c80a880af1a1c335824f11ad010e3078042809335bc91b83f30ad1010e021837900ad010e021837913e612dc272803305e212ec3958c870e42012403180d307420a249b086510d92255c07a86ef0d6e07140e3873126f21dd2069c01517a21a6424980d301c247544c840e18d0e135493840d38e4200545e886990d0e0bc425d858b01a6138c8fa80a1061a4d3439886c9038a2b2c147918881a71a6432c8687099e4754050830d252e1712068cbd126920282021c37900860a22051c37901461624259819a81471964284409f89ca197416780330c1e42a465c876d042100ce091803280af19ac7c640338c160de484680570c1604b43308033237e17f4239801f0d0e0f14158840480af00cc0fc860b025a1984019801f0926027c070825109ce0b3c01e8019000a005400380d1014615f402b812901fa17f434380150b4e0c2c06984e281fb00547ae8e010616169a070c5ff108e180a068c03306f20bca04fc60b169500f63058697215100ce3058697215204b416882d30c1600cc01e866111ce180c2728397068605e201ec0330926421c1bc860b0dda0a2201cc0ff14fd00ce0968661000a00cc1e3803c806704b433082d105a604ec04f84e5059e00cc01c80d10266198416882d30066133c35a83c0813f182c1bc84930a4e421c04f81aa807304ec09682d305a20b3c330860b06f2124c26080390a4e421c4d7809f91ce09d43014039825a00e418583171f6d00e609682d105a600cc27286610c161a5c34384930cd6138c07084e7075e0edc1fd85fb0c06036c13a803901960ae411280fc807300541318315060e472c00189291362338c1898039051e0ad439f9313013e3d0446f8df2827704b416982cf0c161a5c854817c82670de433584b3116904b634b812d02661394305837906860e5c6a590a902f104ce1a1814b044a07b2096c69711ae15941bc812d0d021fda096c1230c161a1c1bc84930cd60a1c16583970146015c40384b882532fe45068b29177e165453c412386f219ac25a88b4823b2b3c5268aaf03d630f4577411b812602344d885a71265020e097808310723ec2085ccf319ea1aba084c177155d041e33d8c5c820704fc0b0829b060903fe50c8b35184216545e340fd845e0c8207dcad30b962bda07ccb67018a48a2079c2bd060103c61e48a0c81df4d443fc40e5906e0f2c1e681e514fa044459640d1892a034201fc66b198d00e601c803e81c31a0c19340d58cc60aaa068c02f024501de3038076819f192460140c9922e391a060c01500e9011e0f48553057e090c325899d09561d3c3a480470e6e1fbc994882904da17ac2f78d6b01be0624223829f08c606bc97a40bf853a2a3201fc03f008e37d2059c9db155e0454571407980f22b0a057c3791169027606a8c408137094c03a4097a2463fec1e48bf2812b26c42d38be6812307cc10581891c29020606780d10c5901ee7cb8f9d07ca3e1203cc237175901ae353864f23d901660028b68809700144e84045806e0104022804b065e0ccc0028b588097005451c88a1000a279a022c041008a00dc1978a3a808b0cb40028041006e279c44b80150a6e1a5433f8b45027e2d545928153041e0fb481885cb1ebe2d4a01bc041002a01140258059006e2ea202cc015066a016201bc01500820cb444b85372396326498d803680b30014587404b800a012c02c4069802a01d40f34059802a0bac5dc404b9ebe00545d78015065a1a5433f8ba1112e2ecc5c285cb07c62e4a022c01513f5010600a804513f601140de89d5008a286c0f6804513ba012c02281bd065a015402080591ebe28fc04c8a0b079601a40df91c70de201447834069800a08f418e8c291be90166002804b008a3d7c0644041865a06f402a800501320114275812f000201044f182db00b1010604c84e9008a01040f1832d0d2a194c0de800509d604bc33e84e9008a0054000811706ce0ed44f283c90a6e05341f6820f07b23d4202cc32d0d2a19f427584e9013201140de8015008228745018a2307da14dc1b98153041e3b8478482f704463c62020c041057a262c29d83c9063d012e002868b002a11ec022c005008a13a400a8059009623ac197890c809701a402284e9000a016427281bd25d2016c025801500d602640f6859080d30114274800500b201ec19681bf037a005403c80691f6e08ec11e81cf09be086406c840109ca0f6417d407b867e2ca203cc059008a13a41968005037e06f40fd8069802a164402580ad00d60264034406b802a2cd41978b9080d3139402dc7e71021016600281bd002a00343248368808b001402d8059008a01a4197806b06fe2aba035c04509e201a402d8045065e) (ReplayFast.packedGroup 6 0x17844c981c900164c1201cc235192e17840b48f0b0391006e00186970c0e140c0de8100800700dc02280470bbe176400d8039000600ec0de84f506f60e7c0de803717a2149c2c384f3135a0c740c180568077000c01b8045008e006c024804f09e6124c01c85d9007612e435483228077177c2ec803900762f44600817d197200cc12e91e92376227418e844b000e04a4048804c809f012401b80470bb2006c0018bd10bbe1394291810d02ae00ae00c802b011a024c1ee8094809300dc02280470b8e176400d8039000600ec2ef80491f3a020401b8e0901c6018427a82f117a215342a584f10ae23eb47d784bb18020bfc0be811d1efa013c7b6815f09ae1be470a87350e961d8c6018a79177e302405b8b28810300dc70480e300c213d41788bd10a9a152c27885711f5a3ebc25d8c0102fa3df40278f6d02be135c37f8e151032253c603404f810e116c0da8957132a4acc7d9887f13b23e5a024c0470bb2177c2e38045006e1f9c1da836714ba20dc3388691101e1f5c07288f0807719ac679806f037a20d2001c037008a011c00d80390bbe00ec001866b04f633ca001c03b008a011c2ef8757108a00dc00d803917a2176400181bf009201fc2a6854b066e15c40e48f2708b6013c27281570b4e05ac0f9808500ba0a2c15b92a912a60a54711405d9aba0c745f5404f84f60f64671404997a2013c3d0920b020a1332001c03b197200dc0228047003600e42ec85df09ea13cc24980490d5a0de41cc84b90df6000c11a8d5d043d000e8f48493097246ec65c825d006e2f441128017040e15ec001802d0386074c264817d099a0db421d85e10c5a05d413b805d00ff3e7480081551cdd01760ed805d01be038c6f9405d856e1d0439e933f0fa605b44c4404986aa0e7a01dc037008a011c00d803917a217642ef81bd06f613d401d85871aba0c740f740398bb2177c01c8049073201740de81a500cf019c037c66b09e9019e2ef875700922f442ec8e4b0c1e019c053823480cf2f4400b83a7063a07540e991950b4d017609581ef173601bc1d340498bb2177c1cf8fb706f604ac1d38235043e0aa4628403997a217640248039073e367c651834100b20434272832280b3006441540498cd6012201ccbd10bb2177c01c80591c96183c1d38029005a07540e9810d11ae473a02cc6a9034a04bc31a8a15100d00e667e8235062a0c6c2ec85df007201268ad812e8073084c5e884b7096219946d880490129006e023823125d21b7c07691c7003a097c07b931b008a177c01b801b0eae00e4003804d00b22abc56c8af702ee0f2c7d34059806e30640ad811115d9013654d8a4d02de29c201cd31b00cd006e11582310bb2177c8e4801d0036007c028804d0ad2016406b805d08de11d403f801b12be00e434c810d11c21a4c0be4039a5d201444d8804d0072019e0de803a80bb01746cf863480bb257c938810d25d20bc4001839900ba0c5c2668cd11b1a0fa46a8405d8d0e4ba42d786350d52017484289b11b2a26bc01c405d9db600ec8e5405984624ba436f91c9003a097c03f895f0456016402e839301b101760ff832080b317648e48051003e006c974822b046218bc6f089b116e20e7c190837b1b0e00e60038038808f011c03380590e3a008202cc04700ba18cc633805880bb011c313805c80cf011c11d81390432017631c8059872a367a023c1ed008e08f429b823b0426016400c80811b02080a02cc637008e14dc01b8bd1021a049411d90bb172a0c5418c831b042608f40f68045142a075c31680dd1b2a11cc1398c8b17c20c3c324896509ea02ec4d881bd17ba2eec53987bf17bd011e0f680a3008a00dc97480590e3a4ba40f680a3008a00dc3248047018a03ec60c819f0b962efc1218c08808f00dc89d8f4b222a20cc157873f262642940238af70f9a06045578ad3030e04441e58fb107c2458a02ccc83018a44ec7a5911510660a341578acd15f61d0439f8245267e4c4c21580030446011e8528181030e001a022c0371152176c37e85e3060619bc33f8537014601c410792e902a6011402382bd00b204fc80c900120223fd476e82af0e824cfc02e85930205017615e88fd02050166974820f01462fcc02e8ae7179a016462b405d841e028c57592e9106637ac2c685930a5a000c50a82a904ae471a023d2e9041e028c02e804715722db45ce88331bd6090c2c98c190446000a02ed2e916e62ec455f8b7f00b3090c4198deb08264442023d2e90146011c5c08ac107da37aa023d2e90146011c55983ed22da172c3248abc808f15544198deb00ce0fb42c68b6b019e23d40238338808b00dc5b3804516122c1c5898aa111ee2c32022c037169204fc80090111fea3b74555826707da2a8a01bc037065e0ccc02c832d0bb6178c00a853706061bf433f80450a8a0bbc107815316ce01745a4813f16c62ac45958b1f07da090c7fc80a3875a04f202ec3030046472a022c045006e0cbc19985e300b100de0548037066a017201bc0370bc6028a054c5e3006d028e01b80590bbe01a204fcc03001a2f92037c60f023d010e03a8ae08067010c0198587002a0d0c38e8bd0806702a400a800509ca00cc1a191cb17a100ce02180a3013e00cc34384930cd6235c153848b008600cc1bc849309721aa403740a9819a19ac0548570819b0de401980430d52)))) (q (q (ReplayFast.packedGroup 6 0x9a015c649134d00a60f18d450686002c430402780ea269a00dc00916cd006600c801b000a13ac0438085004e234c4248037037a21ec08880391232017c17388f8804f00142748027005206f4434402989d200140138029037a20c2014c4e9000a009c01b8115007200a43da87531ee206f4437805f10d900a608a84e9012e448c4a84027804e1c3c3a687af0052045c2548645091a0b7c01b884e805327c446e88d8804f021c0428e2f0bd2064200dc035004e006c4db80191ba61fcc3f8876b005222ec1bc8045007624ac4ba869b007d00a60168028803700a4015888f008e22ec042808905b202c4024836f1256227c3b387370f3620a44d0801b04de0512024c0471176012434b802b111e0064043808b010a1abc08c8523130e1c2c4ba4049810a022433686a30cd61a9c33488e912ea268401d87391051011e015888f0032021404483790716182c4ba803b0ed201144958255008e0464336806b199223a40bd8a85022e33aa023c967111e021c0458085130e372c3e387151c5e23a403981cb0a9e15640f189a1079e1662022c379010e022444f835706b223a41c182c30412242a01dc02b111e0064043808b010a1c4c3e28e2f1b9623a44c3866d023100d632489a0805b02140448822805706f400c4029800a23a200cc9990032270c0028087005200ac016884909ce213c50684910a5614043e087bb0986340c4d9402d805600b4058808b006a46a44c084e712f100d6043808b010a1f043e187c70f761e6c38a876b031a227c68189b3007600d42738935129a11f4227403b81161244295809d098623d402f8914806b25b448e8035110100b6043808b13e2234c27388d9119a12442958501013a1f0446287bb068a130c2ed89b2805700ac467808b010e32ac1e488cc8057022c0438dcb0f821ebc65587e9005500a646d8851005225fc273896f127204544aa808b010a00b201ccf91113d00a6428803711b6021c014896f127200e4490889f0eca1d9c3b4874d0f361c4c4dd818d021e2214293808b010a255423e844d01620f0c281865b097100e646d8851006e00a44b7869b00be23ec28388850162140a014ced31e3e1ed4490875300be3dc447d4019938600a400c80050cce00e401382fd112900e61b780b1211a23bc4bc8087010a045c717870f0f5e12b4015c0f1108500a600c800500be199c0438085006e00a405882fd005600e4089818b0e1e1d343d78f7f0952191416f88cd0792233a01cc08b010a21a44398877022a00b623e83c9095a2ab4226402b810e02145ad88ff05ce221a014c019000a017c1b78667005202c48464029810a234c47c80b106920bf443d401985de0064002892f005223bc0458089113e1d9c3f789a71ba226f2014c085065223bc44a891106922182013c0050161006e1e1808b105a259a00cc667000a0dec0588b40802f1ac40028b5b018207a403a8b3d09ba203c008cb3d002a1a4431f863b10e1002e01b800b04a60044324801b03da2f1431b80230382472c02a8a15047608f468182150b6e2ffc00b85a7182a006200dc0370016004432482530bc6176403784f509e6009424981c123d2472c075801b004e00b4018812b0f4202e454581c90b4e10e440b809e804f0dbc01281c101d6472c8f485e300de1764324825303de009c354851f0646241400b80b90872169c00c4027833a081a00dc36f04a612cc6ae819d040e07ba00cc9b1013d0046005801106de06fc12985db0dfa178c29b86570611004601b800b0d36094c1b78019037e06f4324839f0706006c0f6863700aa009c097827b01063ec47d688ed018a18942378473190614dc7d58fa9193200448f28593172203cc59a40278c6e0dbc0df839f0722094c35e84e50156009c4af91c711da0074312821e804f18dc0f681bf0c92094c29b823d0c4a0c7408d88ec803700dc005869b04a60dbc00c81bf037a19242a285d900361aa4307862f015a009c014812b19820e9c0f740298c920dbc01b84e502ae00a42a580bd08ee00ac476402981ee471c1268a8b003a0352013c993025e09ec1ec8f9d1f5a3ecc0008fa7158e1174224875e803719242a18635025e09ec2a68cf3241900660de86490c0e2f142a185e3025e09ec2a6810a8017000c0058009108a0eaa005c003178a00ec01b801b00060bbc0058649007201bc05784f503ee01dc65c8045008e023c0148019004e0234049895f0242080c02440478016000c0fb8037003600e4177806f015e01dc34b810d0d0e192427a849303c201140ef8283006e01bc05784930fb2081c25c82a10c0e179406580db04b2051c023805100f601245d2878701860422024c743025202440648a4d14be07a4549404790820d4a022c2ef007201bc05784f503ee01dc34b8059021a1a1c25b8c0d0b4e08ac0a4403b806e006c00182ef0016192401c806f015e13d4279868709260784103800680730bbc0fb869723960704063810d09ea00cc03b84b30b4e24a2005c00305de13d40058ac92486201a005c00300360bbc5e285df239601bc0fb80af0016032c01c812b074e2faa01cc00b00060bbc00d8bc50bbe13d48e581f700de02bc4d484b901960172005c03700060bbc00d8bc509ea472c0fb806f015e01dc4d481db108a019c25c816b23d232e43698355132e1b9c793836d02ea01fc148803923fa) (ReplayFast.packedGroup 6 0x9c005406b80d2005c732804680d306f419d402f8c92000c00b81f700a6001c2a8802f15b6006c00c8fdb0f6d00be0f48871005d010601982de806b00d4256402789d213ac681834d000a005c32481bd1152178c09780410a6e3ec41ec820f1f4e009c7d44017802e06f40028834802f06f4275805d000a007c088801680cf0d3429b4065805e214c130400780a6001c0014055874a0152013c40f004d00ae28b802a80c7147401540618c92000a019c2bf057a00ca01dcb3703d22b6a005c00b037e183c31a86130c92000402881ed0b8e002c0de800306f220f4195823f05ae0bb4006400b89ea00061c3800506f2183c01d85231096000402e800b0736063c050403b8076001402e839b001500ee01d8cb905ba47a41a34003800631f202fc00304fd01760018a4a80b7000c0834059800601e202bc003017d0156001805a80a7000c64140518006049a027c003172101360018a7e8093000c526404580062b8a021c003186d00f60018c5c8073000c627403380062dd200fc00316d1006e0018ac2802f000c54f40158006297a008cde30f6d003e30881111bc500360018c84800f172c01340038006094c00f4003800600343248ade800706f400f80090022203c3a58343000a001c0f18003001e27fc32589f0801f19240078331001a010a007c015001a19245d7400d8182006c00b856b001a001c0078074801b078c0198017003600f40f18039001a2cf4008880f0fae00642bb4033800a031403a8011101e1f5c3a58044801f00cc943800e8073026c00d8017007200ee0198586807300145e48b37001a001c1928010803701d401380170022203c3a58b3d000a006c0f1809b18be00e4325849880370de4307800705120d0c0de803a802f012403a8011101e2cf400a8005009a005c26e801a809b001403a834300162772024c049002e3a32024c075167a004440787d72452078c1384047898200aa022c4db01f1010e0028b5e806b0f24013403380861a741bd89f300861a741bd828126f20a240528263159600d43988065051e1a6434b839b0ba60284364935119024a7c95180328087010c11892388087091c01acbd1002a1a6401586970d3606f41bd839f0db60df405285d30a7e03ba019c455008900c61bd8000805f07a4171400180020a82016c001101900a603480348043001401b401f8c92009c0028075003e0da40108baf1482312415e8c531a4900860108075000a0da400f8baf148200a433a8607018a1a44407874b0c2206f454a4029800201d45d7867514820084291800506d2007c4838bd5037a2a54088843310c900863458042803f001403a8b5e803b000417440198796009a000c021005a007c00c86a70cce19ac351866d01da08b498d91c712be4ba400e805104660a2400080b300520a9403e825a80031a8c35382890d4a19a4333837119ca33bc67c80010ade09ac57b402d803e006435286a70cd61a8c336822d005e4c6c9748233051233746d08d5b06e209ac016402f8cd60cb400c80710cd219b459e8135189229045af8baf022a058c37c874b1ee100b64ee8ae5022a2ac200fc02d003243dc00f87711b51007e00c80271b5e103464c8da6803300642a5866b0cce13d200cc01f227e006464684d7195232c40178ca5081a009a017c6690cd60f6200fd13f00321a8c31a90f70cd219ac0178031004e106c1ec801e806343dc26b8dcd004e377c232802d1b5e366c89386690cd610446e18151167e4d243d08d711b6e0bc4023933f058208bc6ab401f89ae007a017cd2304e6009c0a0841b1a35007e6df8dc3082a329200cd13f21ee176409b8273210a013400f8019036a377c65a84291bb1007e6cd8c9b0852365a00cc66b0d4643dc2ec813704e6421431a86690cce013409383c5003e00bc01884bb004e018c00c8cb1196a32b4019844300920a2c1478c950452087c00a8c9e8093116c02280490a8a005c61740198cd619b420d8ddf1baa11840278d71003205540988d00809f08a4154821f002a36ba026c6a30c6a43dc09b8273078a007c0178031028212ec2ec8dc3194a364c6e3845b036a013400c8d6904520aa410f80151b4d0136335866d02aa04c467c4033a24e039c64d4029805233346618265199100b633680370cd2199c0348a4a804f0014013802d1419009e60680cf00ea00fc50640218d4618d2009c5111771004600a801100260084019860f06f20d0c0de854d000a014c41a810a80430d0c0028649001627c44ee80571481004e34586b1167a00540098af5002e2b84334899b0022094c02786910ce231c42ea85570b061eac6078299264a090c6c488f3004d004e00886b1167a005401980130d2200145ad80551475004600a8b3d009a1a443398201000a2d2400881e30041015e0f48010809b19240268c5480ab045431e404f809e001458f404f8c922f5459e80150d22004433881e300422f5a026c6730d21006600c898c8093006438040478032249a022c019249900fe0028343001500ee97481a917a20fbc1c0806e80730f2c20b4035806e292a015c005146a00d4636800b068601d40154035800a28d4016c34d001500ae3248c62805300a4134826b1af100a66a482671a99003e0028033001d009e1a584f48033009c00c8087011200ac03a809b002a24bc4ce800511dd009e32480190052)) (q (ReplayFast.packedGroup 4 0x6674d89d1009201b200bc4e700010056273802e801f0064036400b803a0094002802900ba002c00e8023002a000c30381f7001e012c0298017079e01b200bc11500c9005600e801180163a6a007c02d1c1d002600b8005004e017401b806900de06f400a8009001a013401f803500c600e4007805502ca0044027400f8036003c0748165005500e6013805d037a0054026803f006a001401b801700821d4438987b300d600e47fd864900a100d600b802700de06f4002801500ba00dc004800d009a00d401d80410ea21ecc3a98033091e00e4272805b007a1244323855300c100ee00b804f0706005c3db800f0e9e05943f7836b047e192400185532542010a01ac04d004e06f400a800500de017401b8017006a00fc03887490ea21d54389819300360af488c805709ca376c02f4035804e017401f804d004e002400681bd002a0014037805d006e005c3248003009e1edc3a887130f6601ac02c803b03d200d402240598c92000c0288c10809f1924001804f00b201ca038c61105c6192402c4055808e0152017c03f00b90026004800500de009c02e8037005e01360138005003d006e00d8099009d012600c8936802b01bc002802700ba00dc00b8049002a0134038800d0c92000c0f4807380323042038c005002a00dc004802e80df) (q (ReplayFast.packedGroup 3 0x1a5432a84b9112e24fc0dc8cc100cd0016000834d0002000c49f8897037203dc29b40038bc600060018001001213ca001c00909e90006273805d004213943248003002e0054000800f00160014003800d13a23bf400881111821001e2738649002e000400386830b8e06642af80b50c3e308c30386bf1306367411383650a6a133c023400b80ba003c0108007000a3a6c001800b016a0034009801903d2274200cd1f70fbe1d4c71b801e801f003c001401193a207a40084017800a005c27386490006017401080150032149c00584e51d3600c44e8800d006621f200cc4e700ba0084324800309ca3bf400c811113a1) (ReplayFast.packedGroup 1 0x41a6800300120402001c0010bc6000400184eb1972340c1a6893f239616b2001c001069a000429380050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35958 : (runProg 6 (evenMask 217) (s35958,get4 s35958 0) p35958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h63 h64 h76 h79 h80 h84 h96 h100 h102 h104 h108 h120 h127
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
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
  have good : Claims4 f s35958 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,(R Z7238 u88 88),(R u1 Z4 1)⟩,⟨Z910,(R (R (R Z4838 u76 76) u100 100) u102 102),Z910,Z910⟩,⟨Z1808,(R Z5696 u100 100),Z1808,Z1808⟩,⟨Z2769,Z6734,Z2769,Z2769⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4087,Z7491,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1124 u88 88),(R (R (R Z5011 u63 63) u102 102) u127 127),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2048,(R (R Z5865 u63 63) u127 127),Z2048,Z2048⟩,⟨(R u121 Z3048 121),Z6842,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4344,(R Z7634 u88 88),(R u65 Z422 65)⟩,⟨Z1363,Z5308,Z1363,Z1363⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6150 u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,(R Z6948 u88 88),Z3441,Z3441⟩⟩,⟨⟨(R Z649 u79 79),(R (R Z4619 u63 63) u127 127),Z7776,(R Z649 u79 79)⟩,⟨(R u126 Z1546 126),(R Z5450 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2602,Z6470,Z2602,Z2602⟩,⟨Z3644,Z7083,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3881,Z7265,(R u65 Z25 65)⟩,⟨(R u84 Z998 84),(R Z4862 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1839 u44 44),(R Z5730 u102 102),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 Z2854 120),(R Z6753 u88 88),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z272,Z4200,Z7525,Z272⟩,⟨(R u71 Z1167 71),Z5193,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z5992,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3199 126),(R Z6864 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z476,Z4391,(R Z7662 u104 104),Z476⟩,⟨Z1388,(R (R Z5352 u100 100) u102 102),Z1388,Z1388⟩,⟨(R u126 Z2384 126),Z6212,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3501,Z6970,Z3501,Z3501⟩⟩,⟨⟨(R u80 Z689 80),Z4687,Z7830,(R u80 Z689 80)⟩,⟨Z1659,(R (R Z5480 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2640,(R Z6526 u88 88),Z2640,Z2640⟩,⟨Z3689,(R Z7122 u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4006 u76 76) u102 102),Z7308,(R u1 Z41 1)⟩,⟨Z1027,(R (R (R Z4893 u63 63) u76 76) u127 127),Z1027,Z1027⟩,⟨Z1923,Z5772,Z1923,Z1923⟩,⟨(R u57 Z2945 57),(R Z6774 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4251 u63 63) u127 127),Z7577,(R u7 Z315 7)⟩,⟨(R u57 Z1244 57),Z5218,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2208,Z6040,Z2208,Z2208⟩,⟨Z3328,Z6891,Z3328,Z3328⟩⟩,⟨⟨Z514,(R Z4496 u100 100),(R Z7699 u88 88),Z514⟩,⟨Z1424,Z5380,Z1424,Z1424⟩,⟨(R (R Z2452 u79 79) u127 127),Z6284,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3547,Z6993,Z3547,Z3547⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R (R Z4730 u63 63) u127 127),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1706,(R (R (R Z5531 u63 63) u100 100) u127 127),Z1706,Z1706⟩,⟨Z2663,Z6604,Z2663,Z2663⟩,⟨Z3737,Z7152,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4047 u63 63) u76 76) u127 127),(R Z7338 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1075,(R (R Z4951 u63 63) u127 127),Z1075,Z1075⟩,⟨(R u7 Z1992 7),(R (R Z5822 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R Z6818 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4288,Z7599,(R u7 Z338 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5273,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2235,Z6104,Z2235,Z2235⟩,⟨Z3386,Z6910,Z3386,Z3386⟩⟩,⟨⟨(R (R Z571 u16 16) u44 44),(R Z4539 u102 102),(R Z7743 u104 104),(R (R Z571 u16 16) u44 44)⟩,⟨Z1485,Z5408,Z1485,Z1485⟩,⟨(R u121 Z2547 121),(R Z6408 u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,Z7025,Z3589,Z3589⟩⟩,⟨⟨Z859,(R (R Z4788 u76 76) u102 102),Z859,Z859⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R Z5656 u100 100) u102 102),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u84 Z2707 84),(R Z6680 u104 104),(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3784,Z7208,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3841,(R (R Z7243 u88 88) u104 104),(R u1 Z12 1)⟩,⟨(R Z938 u20 20),(R (R Z4843 u76 76) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1816 u100 100),(R Z5703 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u126 Z2803 126),Z6738,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4100,(R Z7501 u88 88),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u88 88),Z5019,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R Z2055 u56 56),Z5958,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3069 u127 127),Z6847,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4362,(R Z7642 u88 88),(R u65 Z430 65)⟩,⟨Z1369,(R Z5315 u100 100),Z1369,Z1369⟩,⟨Z2330,Z6164,Z2330,Z2330⟩,⟨Z3447,Z6952,Z3447,Z3447⟩⟩,⟨⟨Z657,(R (R Z4645 u63 63) u127 127),Z7797,Z657⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5455 u102 102),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2612,Z6488,Z2612,Z2612⟩,⟨Z3651,(R Z7090 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3931 u102 102),Z7270,(R u65 Z29 65)⟩,⟨(R u84 Z1005 84),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1885,(R Z5738 u102 102),Z1885,Z1885⟩,⟨Z2863,Z6757,Z2863,Z2863⟩⟩,⟨⟨(R Z295 u102 102),Z4215,Z7539,(R Z295 u102 102)⟩,⟨(R u71 Z1174 71),Z5202,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6002,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3207 126),(R Z6869 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z486,Z4408,(R Z7673 u104 104),Z486⟩,⟨Z1392,(R Z5361 u100 100),Z1392,Z1392⟩,⟨Z2401,Z6232,Z2401,Z2401⟩,⟨Z3517,Z6974,Z3517,Z3517⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4692 u63 63) u127 127),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u1 Z1672 1),Z5492,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2647,Z6542,Z2647,Z2647⟩,⟨Z3696,Z7130,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4011 u76 76),Z7320,(R u1 Z45 1)⟩,⟨Z1046,(R (R (R Z4900 u63 63) u76 76) u127 127),Z1046,Z1046⟩,⟨Z1937,(R (R Z5778 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u121 Z2949 121),Z6799,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4260,(R Z7582 u88 88),(R u71 Z319 71)⟩,⟨(R u121 Z1268 121),(R Z5224 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 Z2216 108),Z6054,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3353,Z6895,Z3353,Z3353⟩⟩,⟨⟨Z519,(R Z4508 u100 100),(R Z7712 u88 88),Z519⟩,⟨(R u96 Z1433 96),(R (R Z5389 u63 63) u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R (R Z2476 u16 16) u44 44) u46 46),Z6354,(R (R (R Z2476 u16 16) u44 44) u46 46),(R (R (R Z2476 u16 16) u44 44) u46 46)⟩,⟨Z3563,Z6998,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4739 u76 76) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1723,(R (R (R Z5541 u63 63) u102 102) u127 127),Z1723,Z1723⟩,⟨Z2668,Z6620,Z2668,Z2668⟩,⟨Z3754,(R Z7158 u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4059,Z7356,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,Z4960,Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z5833,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6823,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4307,Z7609,(R u71 Z361 71)⟩,⟨Z1328,Z5283,Z1328,Z1328⟩,⟨(R u108 Z2274 108),Z6120,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3415,Z6918,Z3415,Z3415⟩⟩,⟨⟨Z609,(R (R (R Z4550 u63 63) u102 102) u127 127),(R Z7749 u104 104),Z609⟩,⟨Z1496,(R (R Z5417 u63 63) u127 127),Z1496,Z1496⟩,⟨Z2556,Z6418,Z2556,Z2556⟩,⟨Z3595,Z7040,Z3595,Z3595⟩⟩,⟨⟨Z882,(R Z4793 u76 76),Z882,Z882⟩,⟨Z1770,(R Z5665 u100 100),Z1770,Z1770⟩,⟨(R (R Z2740 u54 54) u61 61),Z6714,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3801,Z7219,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,Z7250,(R u1 Z16 1)⟩,⟨Z943,(R (R Z4850 u76 76) u102 102),Z943,Z943⟩,⟨Z1822,(R Z5711 u102 102),Z1822,Z1822⟩,⟨(R u126 Z2816 126),Z6742,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4116,Z7506,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5041 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),Z5968,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6853,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z452,(R (R Z4367 u63 63) u127 127),(R Z7647 u104 104),Z452⟩,⟨Z1375,Z5321,Z1375,Z1375⟩,⟨Z2339,Z6184,Z2339,Z2339⟩,⟨Z3455,Z6959,Z3455,Z3455⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4654,Z7802,(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 Z1581 96),(R Z5462 u102 102),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2622,(R Z6500 u88 88),Z2622,Z2622⟩,⟨Z3663,Z7101,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3975 u76 76),Z7276,(R u65 Z33 65)⟩,⟨(R u84 Z1012 84),(R Z4876 u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1897,(R (R (R Z5746 u63 63) u102 102) u127 127),Z1897,Z1897⟩,⟨(R (R u120 (R Z2925 u104 104) 120) u128 128),Z6762,(R (R u120 (R Z2925 u104 104) 120) u128 128),(R (R u120 (R Z2925 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),Z4228,(R Z7547 u104 104),(R u7 Z302 7)⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R Z5207 u63 63) u127 127),(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,⟨(R u108 Z2166 108),(R Z6010 u104 104),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6877 u104 104),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4420 u63 63) u127 127),(R Z7681 u104 104),(R Z490 u76 76)⟩,⟨Z1398,(R Z5367 u102 102),Z1398,Z1398⟩,⟨Z2412,(R Z6252 u88 88),Z2412,Z2412⟩,⟨Z3524,Z6980,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4706 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z5499,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,Z6560,Z2655,Z2655⟩,⟨Z3712,Z7135,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4019 u76 76),(R Z7327 u104 104),(R u65 Z65 65)⟩,⟨Z1053,Z4937,Z1053,Z1053⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5795 u63 63) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2954 121),Z6808,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4274,Z7589,(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),(R Z5248 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2221 108),Z6062,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3372,Z6900,Z3372,Z3372⟩⟩,⟨⟨(R Z543 u76 76),(R Z4519 u102 102),(R Z7720 u88 88),(R Z543 u76 76)⟩,⟨Z1461,(R (R Z5396 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u57 Z2509 57),Z6362,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,Z7009,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z843 65),(R Z4747 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,(R (R Z5565 u63 63) u127 127),Z1734,Z1734⟩,⟨(R (R Z2689 u20 20) u56 56),Z6644,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3762,Z7178,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z141,Z4068,Z7370,Z141⟩,⟨(R (R Z1102 u30 30) u54 54),Z4977,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R (R Z5846 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),(R Z6831 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4316,Z7616,(R u1 Z389 1)⟩,⟨Z1341,(R (R Z5291 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6128 u88 88),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3425,Z6922,Z3425,Z3425⟩⟩,⟨⟨Z620,Z4564,(R Z7754 u104 104),Z620⟩,⟨(R u126 Z1533 126),Z5424,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6430 u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3609,Z7045,Z3609,Z3609⟩⟩,⟨⟨(R u84 Z891 84),(R (R (R Z4798 u63 63) u76 76) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1787,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1787,Z1787⟩,⟨Z2749,(R Z6720 u88 88),Z2749,Z2749⟩,⟨Z3808,Z7224,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,Z7255,(R u65 Z20 65)⟩,⟨(R u84 Z950 84),(R (R Z4857 u76 76) u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1830,(R (R (R Z5716 u63 63) u102 102) u127 127),Z1830,Z1830⟩,⟨(R (R Z2849 u56 56) u63 63),Z6747,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨Z267,Z4191,(R Z7513 u88 88),Z267⟩,⟨(R u7 Z1145 7),(R (R Z5050 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z5984,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6860,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z461,Z4383,Z7654,Z461⟩,⟨Z1384,(R (R Z5326 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2346,Z6200,Z2346,Z2346⟩,⟨Z3489,Z6964,Z3489,Z3489⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z4671 u63 63) u127 127),Z7822,(R u80 Z681 80)⟩,⟨(R u96 (R u80 Z1635 80) 96),(R (R Z5472 u63 63) u127 127),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨Z2633,(R Z6512 u88 88),Z2633,Z2633⟩,⟨Z3674,Z7109,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3988 u76 76),(R Z7285 u104 104),(R u1 Z37 1)⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z4887 u76 76),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R Z1919 u102 102),(R (R Z5760 u63 63) u127 127),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R u120 (R (R Z2930 u88 88) u104 104) 120) u128 128),Z6769,(R (R u120 (R (R Z2930 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2930 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),Z4246,Z7570,(R u7 Z308 7)⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),Z5213,(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨Z2187,Z6022,Z2187,Z2187⟩,⟨Z3321,Z6887,Z3321,Z3321⟩⟩,⟨⟨Z496,(R Z4483 u100 100),(R (R Z7692 u88 88) u104 104),Z496⟩,⟨(R (R Z1419 u20 20) u32 32),Z5373,(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨Z2438,Z6268,Z2438,Z2438⟩,⟨Z3533,(R Z6986 u88 88),Z3533,Z3533⟩⟩,⟨⟨(R u96 (R u80 Z798 80) 96),Z4716,(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R u65 Z1700 65),(R (R Z5508 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,(R Z6584 u104 104),Z2659,Z2659⟩,⟨Z3718,Z7145,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4030 u76 76),Z7334,(R u65 Z69 65)⟩,⟨Z1070,Z4946,Z1070,Z1070⟩,⟨(R u7 Z1984 7),(R (R Z5810 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2958 121),Z6812,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4279,Z7594,(R (R u71 Z333 71) u79 79)⟩,⟨Z1288,(R Z5266 u102 102),Z1288,Z1288⟩,⟨(R u108 Z2225 108),(R Z6084 u104 104),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3380,Z6905,Z3380,Z3380⟩⟩,⟨⟨Z554,(R Z4526 u102 102),Z7735,Z554⟩,⟨(R (R Z1472 u30 30) u61 61),Z5401,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),Z6392,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3578,Z7016,Z3578,Z3578⟩⟩,⟨⟨(R u65 Z851 65),(R Z4780 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5583 u63 63) u127 127),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u120 (R u84 Z2699 84) 120),Z6662,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩,⟨Z3778,(R Z7183 u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z163,Z4082,Z7387,Z163⟩,⟨Z1112,(R Z5000 u100 100),Z1112,Z1112⟩,⟨Z2031,Z5858,Z2031,Z2031⟩,⟨(R u57 Z3033 57),(R Z6838 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4331,(R Z7624 u104 104),(R u1 Z402 1)⟩,⟨Z1353,(R (R Z5302 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2308,Z6138,Z2308,Z2308⟩,⟨Z3433,Z6926,Z3433,Z3433⟩⟩,⟨⟨Z635,(R (R Z4587 u63 63) u127 127),(R Z7762 u104 104),Z635⟩,⟨(R u126 (R u96 Z1541 96) 126),(R (R Z5443 u100 100) u102 102),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2590,(R Z6450 u88 88),Z2590,Z2590⟩,⟨Z3620,Z7051,Z3620,Z3620⟩⟩,⟨⟨(R u84 Z902 84),(R Z4807 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1791,(R Z5685 u100 100),Z1791,Z1791⟩,⟨Z2761,Z6725,Z2761,Z2761⟩,⟨Z3823,Z7231,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R Z7240 u88 88),(R u1 Z5 1)⟩,⟨Z915,(R (R Z4839 u76 76) u100 100),Z915,Z915⟩,⟨(R Z1813 u100 100),(R (R (R Z5697 u63 63) u100 100) u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2770,Z6735,Z2770,Z2770⟩⟩,⟨⟨Z194,Z4088,Z7493,Z194⟩,⟨(R Z1125 u88 88),Z5015,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2052,(R (R Z5868 u63 63) u127 127),Z2052,Z2052⟩,⟨(R u121 Z3058 121),(R Z6843 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4348,(R Z7636 u88 88),(R u65 Z424 65)⟩,⟨Z1364,(R (R Z5309 u63 63) u127 127),Z1364,Z1364⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6152 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3443,Z6949,Z3443,Z3443⟩⟩,⟨⟨Z650,(R (R Z4620 u63 63) u127 127),(R Z7777 u104 104),Z650⟩,⟨Z1553,(R Z5452 u100 100),Z1553,Z1553⟩,⟨Z2607,Z6472,Z2607,Z2607⟩,⟨Z3645,(R Z7084 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3895 u76 76),Z7266,(R u65 Z26 65)⟩,⟨(R u84 Z999 84),(R Z4863 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1842 u44 44),(R (R (R Z5731 u63 63) u102 102) u127 127),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u120 Z2855 120),Z6754,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z285,(R Z4207 u100 100),(R Z7526 u104 104),Z285⟩,⟨(R u71 Z1169 71),(R Z5196 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z5996,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3204 126),Z6866,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z483,Z4392,Z7667,Z483⟩,⟨Z1389,(R Z5353 u100 100),Z1389,Z1389⟩,⟨(R u126 Z2386 126),(R Z6214 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3503,(R Z6971 u88 88),Z3503,Z3503⟩⟩,⟨⟨(R u80 Z690 80),Z4688,(R Z7834 u104 104),(R u80 Z690 80)⟩,⟨(R u1 Z1663 1),Z5481,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2642,(R Z6528 u88 88),Z2642,Z2642⟩,⟨Z3690,(R (R Z7123 u88 88) u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4007 u76 76) u102 102),(R Z7309 u88 88),(R u1 Z42 1)⟩,⟨Z1032,(R Z4896 u76 76),Z1032,Z1032⟩,⟨Z1925,(R (R Z5773 u63 63) u127 127),Z1925,Z1925⟩,⟨(R u57 Z2946 57),Z6794,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4252 u63 63) u127 127),(R Z7578 u88 88),(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),Z5220,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u44 44),Z6046,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3337,Z6892,Z3337,Z3337⟩⟩,⟨⟨Z515,(R Z4499 u100 100),(R Z7705 u88 88),Z515⟩,⟨(R u96 (R u84 Z1425 84) 96),(R (R Z5381 u63 63) u127 127),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6288,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3548,Z6994,Z3548,Z3548⟩⟩,⟨⟨Z811,(R (R Z4731 u63 63) u127 127),Z811,Z811⟩,⟨Z1712,(R Z5532 u102 102),Z1712,Z1712⟩,⟨Z2664,(R Z6610 u104 104),Z2664,Z2664⟩,⟨Z3738,(R Z7153 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4048 u63 63) u76 76) u127 127),(R Z7347 u88 88),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z4954 u100 100),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R (R Z5827 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z6819,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4291,Z7602,(R u7 Z340 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5275,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2241,Z6108,Z2241,Z2241⟩,⟨Z3388,Z6911,Z3388,Z3388⟩⟩,⟨⟨(R (R Z572 u16 16) u44 44),(R Z4540 u102 102),Z7746,(R (R Z572 u16 16) u44 44)⟩,⟨Z1487,(R (R Z5411 u63 63) u127 127),Z1487,Z1487⟩,⟨(R u121 Z2548 121),Z6410,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,Z7026,Z3591,Z3591⟩⟩,⟨⟨Z864,(R Z4789 u76 76),Z864,Z864⟩,⟨Z1765,(R (R Z5658 u100 100) u102 102),Z1765,Z1765⟩,⟨(R u120 (R u84 Z2710 84) 120),(R Z6684 u104 104),(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩,⟨Z3786,Z7212,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R Z7247 u88 88),(R u1 Z13 1)⟩,⟨(R Z940 u20 20),(R (R Z4847 u76 76) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1817,(R (R (R Z5704 u63 63) u100 100) u127 127),Z1817,Z1817⟩,⟨(R u126 Z2807 126),Z6739,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4108,Z7502,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R (R Z5020 u63 63) u127 127),Z1129,Z1129⟩,⟨Z2083,Z5960,Z2083,Z2083⟩,⟨Z3071,Z6848,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),Z4363,Z7644,(R u65 Z431 65)⟩,⟨Z1370,Z5317,Z1370,Z1370⟩,⟨Z2332,Z6168,Z2332,Z2332⟩,⟨Z3451,Z6953,Z3451,Z3451⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R (R Z4648 u63 63) u127 127),(R Z7798 u104 104),(R (R Z674 u16 16) u46 46)⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5457 u102 102),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2613,Z6492,Z2613,Z2613⟩,⟨Z3656,Z7093,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3939,Z7272,(R u65 Z30 65)⟩,⟨(R u84 Z1006 84),(R Z4868 u76 76),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1888,(R Z5739 u102 102),Z1888,Z1888⟩,⟨Z2864,Z6758,Z2864,Z2864⟩⟩,⟨⟨(R Z296 u102 102),Z4216,(R Z7541 u104 104),(R Z296 u102 102)⟩,⟨(R u71 Z1175 71),Z5203,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6004,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3208 126),Z6871,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z487 u76 76),Z4415,Z7675,(R Z487 u76 76)⟩,⟨Z1393,(R (R (R Z5362 u63 63) u100 100) u127 127),Z1393,Z1393⟩,⟨Z2402,Z6240,Z2402,Z2402⟩,⟨Z3519,Z6975,Z3519,Z3519⟩⟩,⟨⟨Z703,Z4696,Z703,Z703⟩,⟨(R u1 Z1674 1),(R (R Z5493 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2649,Z6544,Z2649,Z2649⟩,⟨Z3707,Z7131,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4012 u76 76),Z7322,(R u65 Z62 65)⟩,⟨Z1047,(R (R (R Z4903 u63 63) u76 76) u127 127),Z1047,Z1047⟩,⟨(R (R Z1945 u46 46) u54 54),Z5784,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2950 121),Z6800,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4266 u100 100),(R (R Z7583 u88 88) u104 104),(R u71 Z321 71)⟩,⟨(R u121 Z1270 121),Z5227,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2217 108),Z6056,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3355,(R Z6896 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z535,(R (R (R Z4510 u63 63) u100 100) u127 127),(R (R Z7713 u88 88) u104 104),Z535⟩,⟨(R u84 Z1435 84),Z5390,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 (R u80 Z2487 80) 108),Z6356,(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,⟨Z3564,Z6999,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4740 u76 76) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1724,Z5549,Z1724,Z1724⟩,⟨Z2669,Z6632,Z2669,Z2669⟩,⟨Z3756,(R Z7164 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4060,(R Z7357 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,Z4961,Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R (R Z5834 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6824 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4308,Z7612,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1336,(R (R Z5284 u63 63) u127 127),Z1336,Z1336⟩,⟨(R u108 Z2280 108),Z6122,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3417,Z6919,Z3417,Z3417⟩⟩,⟨⟨Z612,(R (R (R Z4552 u63 63) u102 102) u127 127),Z7751,Z612⟩,⟨Z1497,(R Z5419 u100 100),Z1497,Z1497⟩,⟨Z2560,Z6420,Z2560,Z2560⟩,⟨Z3596,Z7041,Z3596,Z3596⟩⟩,⟨⟨(R Z885 u20 20),(R Z4794 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1771,(R Z5666 u100 100),Z1771,Z1771⟩,⟨(R (R Z2741 u54 54) u61 61),Z6717,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3803,Z7220,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,Z7251,(R u1 Z17 1)⟩,⟨(R u84 Z945 84),(R (R Z4851 u76 76) u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1824,(R Z5712 u102 102),Z1824,Z1824⟩,⟨Z2825,(R Z6743 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4118 u63 63) u127 127),Z7510,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),Z5045,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),Z5976,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u108 Z3117 108),Z6856,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z453,(R (R Z4368 u63 63) u127 127),Z7649,Z453⟩,⟨Z1376,Z5322,Z1376,Z1376⟩,⟨Z2342,Z6188,Z2342,Z2342⟩,⟨Z3456,(R Z6960 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4660,(R Z7809 u104 104),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u96 Z1584 96),(R (R (R Z5463 u63 63) u102 102) u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2623,(R Z6502 u88 88),Z2623,Z2623⟩,⟨Z3665,(R Z7102 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3976 u76 76),(R Z7278 u104 104),(R u65 Z34 65)⟩,⟨(R u84 Z1016 84),(R Z4879 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1908,(R Z5748 u102 102),Z1908,Z1908⟩,⟨(R (R u120 (R Z2926 u88 88) 120) u128 128),Z6763,(R (R u120 (R Z2926 u88 88) 120) u128 128),(R (R u120 (R Z2926 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z4236,Z7550,(R u7 Z304 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5210 u100 100),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 Z2173 108),(R Z6012 u104 104),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3317,Z6881,Z3317,Z3317⟩⟩,⟨⟨Z491,(R (R Z4472 u100 100) u102 102),(R Z7689 u88 88),Z491⟩,⟨Z1404,(R Z5369 u102 102),Z1404,Z1404⟩,⟨Z2423,Z6256,Z2423,Z2423⟩,⟨Z3527,Z6981,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4707 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R (R Z5502 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2656,Z6576,Z2656,Z2656⟩,⟨Z3713,Z7136,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4020 u76 76),Z7329,(R u65 Z66 65)⟩,⟨Z1054,(R Z4940 u100 100),Z1054,Z1054⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5801 u63 63) u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z6809,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4275,Z7590,(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),(R Z5256 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2222 108),Z6068,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3373,Z6901,Z3373,Z3373⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4520 u102 102),(R Z7722 u88 88),(R (R Z544 u76 76) u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5397,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z6368,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,Z7010,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z845 65),(R Z4749 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,Z5575,Z1735,Z1735⟩,⟨(R (R Z2691 u20 20) u56 56),Z6652,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3763,Z7180,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z156,(R Z4075 u100 100),(R Z7372 u104 104),Z156⟩,⟨Z1107,(R (R Z4991 u100 100) u102 102),Z1107,Z1107⟩,⟨(R u71 Z2022 71),(R (R Z5849 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3021 57),(R Z6832 u88 88),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4322 u100 100),(R Z7618 u104 104),(R u1 Z392 1)⟩,⟨Z1346,Z5294,Z1346,Z1346⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6130,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3427,Z6923,Z3427,Z3427⟩⟩,⟨⟨Z621,Z4567,Z7758,Z621⟩,⟨(R u126 Z1535 126),Z5426,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6432 u104 104),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3610,Z7046,Z3610,Z3610⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z4801 u76 76) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1788,(R (R (R Z5679 u63 63) u100 100) u127 127),Z1788,Z1788⟩,⟨Z2755,Z6721,Z2755,Z2755⟩,⟨Z3809,(R Z7227 u88 88),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,Z7258,(R u65 Z21 65)⟩,⟨(R u84 Z952 84),(R (R (R (R Z4858 u63 63) u76 76) u102 102) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1831,(R Z5723 u102 102),Z1831,Z1831⟩,⟨(R (R Z2850 u56 56) u63 63),Z6748,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z268,Z4192,(R Z7516 u88 88),Z268⟩,⟨(R u7 Z1146 7),Z5052,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2121 121),(R Z5986 u88 88),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6861,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z462,Z4384,Z7659,Z462⟩,⟨Z1385,Z5335,Z1385,Z1385⟩,⟨Z2347,Z6202,Z2347,Z2347⟩,⟨Z3491,Z6965,Z3491,Z3491⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4672 u63 63) u127 127),(R Z7824 u104 104),(R u80 Z682 80)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5474,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2634,(R (R Z6514 u88 88) u104 104),Z2634,Z2634⟩,⟨Z3675,Z7112,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3992 u76 76),(R Z7286 u104 104),(R u1 Z38 1)⟩,⟨(R (R u84 Z1021 84) u88 88),(R (R (R Z4888 u63 63) u76 76) u127 127),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R Z1920 u102 102),Z5761,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z2939 57),Z6771,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4247,Z7572,(R u7 Z309 7)⟩,⟨Z1235,Z5214,Z1235,Z1235⟩,⟨Z2189,Z6030,Z2189,Z2189⟩,⟨Z3322,Z6888,Z3322,Z3322⟩⟩,⟨⟨Z499,(R Z4484 u100 100),(R Z7695 u88 88),Z499⟩,⟨(R (R Z1420 u20 20) u32 32),Z5376,(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R Z2449 u79 79),Z6270,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3534,(R (R Z6987 u88 88) u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4718 u63 63) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u65 Z1701 65),(R (R Z5521 u100 100) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2660,Z6592,Z2660,Z2660⟩,⟨Z3719,Z7146,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4042 u76 76),Z7335,(R u65 Z70 65)⟩,⟨Z1072,Z4947,Z1072,Z1072⟩,⟨(R u7 Z1986 7),(R (R Z5813 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2959 121),(R Z6813 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z334,Z4283,Z7595,Z334⟩,⟨Z1302,(R (R (R Z5267 u63 63) u102 102) u127 127),Z1302,Z1302⟩,⟨Z2226,Z6092,Z2226,Z2226⟩,⟨Z3382,(R Z6906 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z560,(R Z4528 u102 102),Z7738,Z560⟩,⟨Z1475,(R (R Z5402 u63 63) u127 127),Z1475,Z1475⟩,⟨(R u121 Z2541 121),Z6394,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3581,(R Z7017 u104 104),Z3581,Z3581⟩⟩,⟨⟨(R u65 Z853 65),(R Z4782 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5586 u63 63) u127 127),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u84 Z2701 84),Z6664,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3780,Z7185,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4083,(R Z7389 u104 104),(R Z164 u20 20)⟩,⟨Z1119,(R (R (R Z5001 u63 63) u100 100) u127 127),Z1119,Z1119⟩,⟨Z2035,(R (R Z5859 u63 63) u127 127),Z2035,Z2035⟩,⟨(R u57 Z3034 57),Z6839,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4339,(R Z7626 u104 104),(R u65 Z415 65)⟩,⟨Z1355,Z5303,Z1355,Z1355⟩,⟨Z2310,Z6142,Z2310,Z2310⟩,⟨Z3434,Z6930,Z3434,Z3434⟩⟩,⟨⟨Z644,(R (R Z4588 u63 63) u127 127),Z7766,Z644⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5444 u100 100),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2596,(R Z6452 u88 88),Z2596,Z2596⟩,⟨Z3633,(R Z7057 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u84 Z903 84),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1802,(R (R (R Z5686 u63 63) u100 100) u127 127),Z1802,Z1802⟩,⟨Z2764,(R Z6726 u104 104),Z2764,Z2764⟩,⟨Z3824,Z7232,Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3837,(R Z7241 u88 88),(R u1 Z6 1)⟩,⟨Z917,(R (R Z4840 u76 76) u100 100),Z917,Z917⟩,⟨(R Z1814 u100 100),(R Z5698 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2771,Z6736,Z2771,Z2771⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4091,Z7495,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u88 88),Z5016,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2053 u56 56),(R (R Z5871 u63 63) u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3059 121),Z6845,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4352,(R Z7637 u88 88),(R u65 Z427 65)⟩,⟨Z1365,(R (R Z5312 u63 63) u127 127),Z1365,Z1365⟩,⟨Z2323,Z6160,Z2323,Z2323⟩,⟨Z3445,Z6950,Z3445,Z3445⟩⟩,⟨⟨(R Z651 u79 79),Z4624,Z7780,(R Z651 u79 79)⟩,⟨Z1564,(R (R (R Z5453 u63 63) u100 100) u127 127),Z1564,Z1564⟩,⟨Z2608,(R Z6476 u104 104),Z2608,Z2608⟩,⟨Z3647,Z7085,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3915,(R Z7267 u104 104),(R u65 Z27 65)⟩,⟨(R u84 Z1000 84),(R Z4864 u76 76),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1871,(R Z5734 u102 102),Z1871,Z1871⟩,⟨(R u120 Z2857 120),Z6755,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z290,(R Z4208 u100 100),Z7529,Z290⟩,⟨(R u71 Z1171 71),(R Z5197 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,Z5998,Z2136,Z2136⟩,⟨(R u126 Z3205 126),Z6867,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z484,Z4396,(R Z7668 u104 104),Z484⟩,⟨Z1390,(R Z5356 u100 100),Z1390,Z1390⟩,⟨(R u126 Z2390 126),(R Z6216 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3505,Z6972,Z3505,Z3505⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4690 u63 63) u127 127),(R Z7836 u104 104),(R u80 Z691 80)⟩,⟨(R u1 Z1666 1),(R (R Z5487 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2645,Z6536,Z2645,Z2645⟩,⟨Z3691,Z7128,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4008 u76 76) u102 102),Z7313,(R u1 Z43 1)⟩,⟨Z1041,(R (R (R Z4897 u63 63) u76 76) u127 127),Z1041,Z1041⟩,⟨Z1928,Z5775,Z1928,Z1928⟩,⟨(R u57 Z2947 57),(R Z6795 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4255,(R Z7580 u88 88),(R u7 Z317 7)⟩,⟨(R u57 Z1254 57),(R (R Z5221 u63 63) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2212 u44 44),Z6048,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3351,Z6893,Z3351,Z3351⟩⟩,⟨⟨Z517,(R Z4500 u100 100),(R Z7706 u88 88),Z517⟩,⟨(R u96 Z1427 96),Z5383,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2454,Z6292,Z2454,Z2454⟩,⟨Z3550,Z6995,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4732 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1717,(R Z5534 u102 102),Z1717,Z1717⟩,⟨Z2665,(R Z6612 u104 104),Z2665,Z2665⟩,⟨Z3739,Z7155,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4056,Z7354,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,Z4956,Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z5830,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2964 121),Z6821,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4299,Z7605,(R u7 Z341 7)⟩,⟨Z1322,(R (R Z5276 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u108 Z2269 108),Z6114,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3390,(R Z6912 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z599,(R Z4546 u102 102),Z7747,Z599⟩,⟨Z1490,Z5413,Z1490,Z1490⟩,⟨(R u121 Z2550 121),Z6412,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3593,(R Z7029 u104 104),Z3593,Z3593⟩⟩,⟨⟨Z869,(R Z4790 u76 76),Z869,Z869⟩,⟨Z1766,(R (R Z5661 u100 100) u102 102),Z1766,Z1766⟩,⟨Z2719,(R Z6688 u104 104),Z2719,Z2719⟩,⟨Z3799,Z7215,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,Z7248,(R u1 Z14 1)⟩,⟨(R Z941 u20 20),(R (R (R (R Z4848 u63 63) u76 76) u100 100) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1819,(R (R (R Z5707 u63 63) u100 100) u127 127),Z1819,Z1819⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6740,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4114,Z7503,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),Z5027,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),Z5962,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z3078 64),Z6849,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z436,Z4364,Z7645,Z436⟩,⟨Z1372,Z5318,Z1372,Z1372⟩,⟨Z2334,Z6172,Z2334,Z2334⟩,⟨Z3452,Z6956,Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4650,Z7800,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1579 u63 63),(R Z5458 u102 102),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2619,(R Z6494 u88 88),Z2619,Z2619⟩,⟨Z3658,Z7095,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3947,(R Z7273 u104 104),(R u65 Z31 65)⟩,⟨(R u84 Z1010 84),(R Z4872 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1893,(R Z5741 u102 102),Z1893,Z1893⟩,⟨(R Z2877 u127 127),(R Z6759 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z297 u102 102),Z4220,Z7543,(R Z297 u102 102)⟩,⟨(R Z1177 u88 88),Z5204,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6006,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3209 126),(R Z6875 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4416,Z7676,(R Z488 u76 76)⟩,⟨Z1394,(R Z5363 u102 102),Z1394,Z1394⟩,⟨Z2405,Z6244,Z2405,Z2405⟩,⟨Z3521,Z6976,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z716 7),Z4702,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1675 1),Z5497,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2651,Z6548,Z2651,Z2651⟩,⟨Z3708,(R Z7132 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4014 u76 76),Z7324,(R u65 Z63 65)⟩,⟨Z1049,Z4935,Z1049,Z1049⟩,⟨(R Z1946 u46 46),(R (R Z5785 u63 63) u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2952 121),Z6806,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4267 u100 100),(R Z7587 u88 88),(R u71 Z322 71)⟩,⟨(R u121 Z1271 121),Z5230,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2219 108),(R Z6058 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3357,Z6898,Z3357,Z3357⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4515 u102 102),(R Z7716 u88 88),(R (R Z540 u76 76) u79 79)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5393,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u108 (R u80 Z2493 80) 108),(R Z6358 u88 88),(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,⟨Z3566,Z7000,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z827 1),(R Z4745 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1726,Z5554,Z1726,Z1726⟩,⟨Z2674,(R Z6634 u104 104),Z2674,Z2674⟩,⟨Z3757,(R Z7165 u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4063,Z7359,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4964,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R (R Z5837 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6828,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4310 u63 63) u127 127),(R Z7613 u104 104),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1337,Z5285,Z1337,Z1337⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6124,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3422,Z6920,Z3422,Z3422⟩⟩,⟨⟨Z615,Z4555,Z7752,Z615⟩,⟨Z1498,Z5422,Z1498,Z1498⟩,⟨Z2563,Z6424,Z2563,Z2563⟩,⟨Z3606,Z7043,Z3606,Z3606⟩⟩,⟨⟨(R Z887 u20 20),(R Z4795 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1773,(R Z5668 u100 100),Z1773,Z1773⟩,⟨(R (R Z2743 u54 54) u61 61),Z6718,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3805,Z7221,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R Z7252 u104 104),(R u1 Z18 1)⟩,⟨(R u84 Z947 84),(R (R Z4852 u76 76) u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1825,(R Z5713 u102 102),Z1825,Z1825⟩,⟨Z2838,Z6745,Z2838,Z2838⟩⟩,⟨⟨Z247,(R (R Z4119 u63 63) u127 127),Z7511,Z247⟩,⟨(R u7 Z1141 7),(R (R Z5046 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),Z5978,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3119 u128 128),Z6857,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z456,(R Z4375 u100 100),Z7650,Z456⟩,⟨Z1378,Z5323,Z1378,Z1378⟩,⟨Z2344,(R Z6192 u88 88),Z2344,Z2344⟩,⟨Z3458,Z6961,Z3458,Z3458⟩⟩,⟨⟨(R u80 Z679 80),Z4666,(R Z7810 u104 104),(R u80 Z679 80)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5466,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2629,(R Z6508 u88 88),Z2629,Z2629⟩,⟨Z3670,(R Z7107 u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z35,(R Z3984 u76 76),Z7280,Z35⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R (R Z4882 u63 63) u76 76) u127 127),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1911,(R (R (R Z5749 u63 63) u102 102) u127 127),Z1911,Z1911⟩,⟨(R (R u120 (R (R Z2928 u88 88) u104 104) 120) u128 128),Z6766,(R (R u120 (R (R Z2928 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2928 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z4239,(R Z7567 u88 88),(R u7 Z305 7)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5211 u102 102),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u108 Z2175 108),Z6018,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3318,Z6884,Z3318,Z3318⟩⟩,⟨⟨(R Z492 u76 76),(R Z4475 u100 100),(R Z7690 u88 88),(R Z492 u76 76)⟩,⟨Z1410,(R Z5371 u102 102),Z1410,Z1410⟩,⟨Z2428,Z6260,Z2428,Z2428⟩,⟨Z3528,(R Z6982 u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4708 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z5504,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,Z6580,Z2657,Z2657⟩,⟨Z3715,Z7139,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4022 u76 76),Z7331,(R u65 Z67 65)⟩,⟨Z1058,(R Z4941 u102 102),Z1058,Z1058⟩,⟨Z1977,(R (R Z5806 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u121 Z2956 121),Z6810,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4276,Z7591,(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2223 108),Z6078,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3375,Z6903,Z3375,Z3375⟩⟩,⟨⟨Z548,(R Z4523 u102 102),(R (R Z7724 u88 88) u104 104),Z548⟩,⟨(R (R Z1470 u30 30) u61 61),Z5398,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),Z6380,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,(R Z7011 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,(R (R Z5576 u63 63) u127 127),Z1746,Z1746⟩,⟨(R u120 Z2693 120),(R Z6654 u104 104),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3775,Z7181,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z159,(R Z4076 u100 100),Z7377,Z159⟩,⟨Z1108,(R Z4992 u100 100),Z1108,Z1108⟩,⟨(R u71 Z2023 71),(R (R Z5852 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),(R Z6833 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4323 u100 100),Z7620,(R u1 Z398 1)⟩,⟨Z1347,(R (R Z5297 u63 63) u127 127),Z1347,Z1347⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6132,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3428,Z6924,Z3428,Z3428⟩⟩,⟨⟨Z625,Z4583,(R Z7760 u104 104),Z625⟩,⟨(R u126 Z1536 126),Z5429,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6440,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3611,Z7047,Z3611,Z3611⟩⟩,⟨⟨Z899,(R (R Z4802 u76 76) u102 102),Z899,Z899⟩,⟨Z1789,(R Z5680 u100 100),Z1789,Z1789⟩,⟨Z2757,Z6723,Z2757,Z2757⟩,⟨Z3818,Z7228,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,Z7259,(R u65 Z22 65)⟩,⟨Z958,(R Z4859 u76 76),Z958,Z958⟩,⟨Z1834,(R (R (R Z5724 u63 63) u102 102) u127 127),Z1834,Z1834⟩,⟨(R Z2851 u63 63),Z6751,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z269,Z4196,(R Z7520 u88 88),Z269⟩,⟨(R u7 Z1148 7),(R (R Z5053 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),(R Z5988 u88 88),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3197 126),Z6862,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z464,Z4387,Z7660,Z464⟩,⟨Z1386,Z5338,Z1386,Z1386⟩,⟨(R u126 Z2377 126),Z6206,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3498,(R Z6966 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z683,Z4679,(R Z7825 u104 104),Z683⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5477,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨Z2635,(R (R Z6516 u88 88) u104 104),Z2635,Z2635⟩,⟨Z3677,(R Z7118 u88 88),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3996 u76 76),Z7290,(R u1 Z39 1)⟩,⟨(R (R u84 Z1022 84) u88 88),(R Z4890 u76 76),(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨(R Z1921 u102 102),(R (R Z5767 u63 63) u127 127),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z2940 57),Z6772,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4248,(R Z7573 u104 104),(R u7 Z310 7)⟩,⟨(R u57 Z1239 57),Z5216,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2202,Z6032,Z2202,Z2202⟩,⟨Z3325,Z6889,Z3325,Z3325⟩⟩,⟨⟨Z500,(R Z4491 u100 100),(R Z7696 u88 88),Z500⟩,⟨(R u96 Z1421 96),Z5377,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6272,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3545,(R Z6990 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R (R Z4719 u63 63) u127 127),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨(R u65 Z1703 65),(R Z5524 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2661,Z6600,Z2661,Z2661⟩,⟨Z3722,(R Z7147 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4044 u76 76),Z7336,(R u65 Z71 65)⟩,⟨Z1073,Z4948,Z1073,Z1073⟩,⟨(R u7 Z1987 7),(R (R Z5816 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2960 121),Z6815,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4284,Z7596,(R u7 Z335 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5270,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2233,Z6094,Z2233,Z2233⟩,⟨Z3384,Z6907,Z3384,Z3384⟩⟩,⟨⟨(R (R Z568 u16 16) u44 44),(R Z4531 u102 102),Z7741,(R (R Z568 u16 16) u44 44)⟩,⟨Z1476,Z5404,Z1476,Z1476⟩,⟨(R u121 Z2542 121),Z6400,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3583,(R Z7022 u104 104),Z3583,Z3583⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5653 u100 100) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u120 Z2703 120),Z6672,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3782,Z7203,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4084,(R Z7391 u104 104),(R Z166 u20 20)⟩,⟨Z1121,(R Z5002 u102 102),Z1121,Z1121⟩,⟨Z2041,(R (R Z5862 u63 63) u127 127),Z2041,Z2041⟩,⟨(R u121 Z3046 121),Z6840,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4342,Z7631,(R u65 Z418 65)⟩,⟨Z1358,Z5305,Z1358,Z1358⟩,⟨Z2313,Z6144,Z2313,Z2313⟩,⟨Z3437,Z6931,Z3437,Z3437⟩⟩,⟨⟨(R Z646 u79 79),Z4590,Z7769,(R Z646 u79 79)⟩,⟨(R u126 Z1544 126),(R Z5445 u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2598,Z6460,Z2598,Z2598⟩,⟨Z3635,Z7058,Z3635,Z3635⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z4815 u76 76) u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1803,(R (R (R Z5692 u63 63) u100 100) u127 127),Z1803,Z1803⟩,⟨Z2766,Z6731,Z2766,Z2766⟩,⟨Z3825,(R Z7233 u104 104),Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3840,(R Z7242 u88 88),(R u1 Z7 1)⟩,⟨Z932,(R (R Z4841 u76 76) u100 100),Z932,Z932⟩,⟨(R Z1815 u100 100),(R (R (R Z5701 u63 63) u100 100) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6737 u88 88),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4095,Z7498,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1127,Z5017,Z1127,Z1127⟩,⟨(R Z2054 u56 56),Z5956,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3060 121),Z6846,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4356,(R Z7641 u88 88),(R u65 Z428 65)⟩,⟨Z1368,Z5313,Z1368,Z1368⟩,⟨Z2325,Z6162,Z2325,Z2325⟩,⟨Z3446,Z6951,Z3446,Z3446⟩⟩,⟨⟨Z652,Z4643,Z7784,Z652⟩,⟨(R Z1574 u32 32),(R Z5454 u102 102),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2611,Z6484,Z2611,Z2611⟩,⟨Z3649,Z7089,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3927 u100 100),Z7269,(R u65 Z28 65)⟩,⟨(R u84 Z1004 84),(R Z4866 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1879,(R (R (R Z5737 u63 63) u102 102) u127 127),Z1879,Z1879⟩,⟨(R u120 Z2858 120),Z6756,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z294,(R Z4211 u102 102),Z7533,Z294⟩,⟨(R u71 Z1172 71),Z5199,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6000,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3206 126),Z6868,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z485,Z4399,Z7671,Z485⟩,⟨Z1391,(R Z5357 u100 100),Z1391,Z1391⟩,⟨(R u126 Z2393 126),Z6224,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3506,Z6973,Z3506,Z3506⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4691 u63 63) u127 127),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u1 Z1669 1),Z5490,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2646,Z6538,Z2646,Z2646⟩,⟨Z3694,Z7129,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4010 u76 76),Z7314,(R u1 Z44 1)⟩,⟨Z1044,(R Z4899 u76 76),Z1044,Z1044⟩,⟨Z1931,Z5777,Z1931,Z1931⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6796,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z4256,(R Z7581 u88 88),(R u71 Z318 71)⟩,⟨(R u121 Z1265 121),(R Z5223 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2213 u44 44),Z6052,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3352,Z6894,Z3352,Z3352⟩⟩,⟨⟨Z518,(R Z4506 u100 100),(R (R Z7707 u88 88) u104 104),Z518⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5388,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u64 Z2462 64),Z6352,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3551,(R Z6996 u104 104),Z3551,Z3551⟩⟩,⟨⟨(R u1 Z817 1),(R Z4736 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1720,(R Z5540 u102 102),Z1720,Z1720⟩,⟨Z2666,Z6618,Z2666,Z2666⟩,⟨Z3741,Z7156,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4058,Z7355,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,Z4957,Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R (R Z5831 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6822,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4306,(R Z7607 u104 104),(R u7 Z344 7)⟩,⟨Z1326,Z5280,Z1326,Z1326⟩,⟨(R u108 Z2271 108),Z6118,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3413,Z6914,Z3413,Z3413⟩⟩,⟨⟨Z602,(R Z4547 u102 102),Z7748,Z602⟩,⟨Z1495,(R (R Z5414 u63 63) u127 127),Z1495,Z1495⟩,⟨(R u121 Z2551 121),Z6416,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3594,Z7037,Z3594,Z3594⟩⟩,⟨⟨Z881,(R Z4792 u76 76),Z881,Z881⟩,⟨Z1768,(R (R (R (R Z5662 u63 63) u100 100) u102 102) u127 127),Z1768,Z1768⟩,⟨Z2735,Z6713,Z2735,Z2735⟩,⟨Z3800,Z7217,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,Z7249,(R u1 Z15 1)⟩,⟨(R Z942 u20 20),(R (R Z4849 u76 76) u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1821,(R Z5710 u102 102),Z1821,Z1821⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6741,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4115,Z7505,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5028 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z5964,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z3089 64),Z6850,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z440,(R (R Z4366 u63 63) u127 127),Z7646,Z440⟩,⟨Z1373,Z5320,Z1373,Z1373⟩,⟨Z2336,Z6180,Z2336,Z2336⟩,⟨Z3454,Z6957,Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4652,Z7801,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u96 Z1580 96),(R Z5459 u102 102),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2620,(R Z6496 u88 88),Z2620,Z2620⟩,⟨Z3661,Z7097,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3974 u76 76),Z7275,(R u65 Z32 65)⟩,⟨(R u84 Z1011 84),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1894,(R (R (R Z5742 u63 63) u102 102) u127 127),Z1894,Z1894⟩,⟨(R u120 Z2905 120),Z6761,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4224,Z7545,(R Z298 u102 102)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5206,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u108 Z2164 108),Z6008,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6876 u104 104),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4419 u63 63) u127 127),Z7677,(R Z489 u76 76)⟩,⟨Z1397,(R Z5364 u102 102),Z1397,Z1397⟩,⟨Z2408,Z6248,Z2408,Z2408⟩,⟨Z3522,(R Z6977 u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z719 7),Z4704,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),(R (R Z5498 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,(R Z6550 u104 104),Z2652,Z2652⟩,⟨Z3710,Z7134,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4015 u76 76),Z7326,(R u65 Z64 65)⟩,⟨Z1051,(R (R Z4936 u63 63) u127 127),Z1051,Z1051⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5788 u63 63) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),(R Z6807 u88 88),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4271 u102 102),Z7588,(R u71 Z325 71)⟩,⟨(R u121 Z1274 121),Z5233,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2220 108),(R Z6060 u88 88),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3359,Z6899,Z3359,Z3359⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4518 u102 102),(R (R Z7718 u88 88) u104 104),(R (R Z541 u76 76) u79 79)⟩,⟨Z1447,Z5395,Z1447,Z1447⟩,⟨Z2507,(R Z6360 u88 88),Z2507,Z2507⟩,⟨Z3568,Z7003,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z840 65),(R Z4746 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,Z5564,Z1729,Z1729⟩,⟨Z2680,(R Z6636 u104 104),Z2680,Z2680⟩,⟨Z3760,Z7176,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4067,Z7364,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4965 u63 63) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R (R Z5842 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,(R Z6829 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z387,(R (R Z4311 u63 63) u127 127),Z7615,Z387⟩,⟨Z1340,Z5290,Z1340,Z1340⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6126 u88 88),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3424,(R Z6921 u88 88),Z3424,Z3424⟩⟩,⟨⟨Z618,Z4559,Z7753,Z618⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5423,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2576,Z6428,Z2576,Z2576⟩,⟨Z3608,Z7044,Z3608,Z3608⟩⟩,⟨⟨(R Z888 u20 20),(R Z4797 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1777,(R Z5670 u100 100),Z1777,Z1777⟩,⟨(R (R Z2744 u54 54) u61 61),Z6719,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3806,(R Z7222 u104 104),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,Z7254,(R u65 Z19 65)⟩,⟨(R u84 Z948 84),(R (R Z4855 u76 76) u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1828,(R Z5715 u102 102),Z1828,Z1828⟩,⟨(R Z2848 u56 56),Z6746,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z263,(R (R Z4120 u63 63) u127 127),(R Z7512 u88 88),Z263⟩,⟨(R u7 Z1143 7),Z5049,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z5980,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6858 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z459,(R Z4376 u100 100),Z7651,Z459⟩,⟨Z1379,Z5325,Z1379,Z1379⟩,⟨Z2345,Z6196,Z2345,Z2345⟩,⟨Z3488,Z6963,Z3488,Z3488⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4670 u63 63) u127 127),(R Z7818 u104 104),(R u80 Z680 80)⟩,⟨(R u96 Z1633 96),Z5467,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2632,(R Z6510 u88 88),Z2632,Z2632⟩,⟨Z3671,Z7108,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3986 u76 76),(R Z7284 u104 104),(R u1 Z36 1)⟩,⟨(R (R u84 Z1018 84) u88 88),(R Z4885 u76 76),(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z1914,(R (R (R Z5752 u63 63) u102 102) u127 127),Z1914,Z1914⟩,⟨(R (R u120 (R (R Z2929 u88 88) u104 104) 120) u128 128),Z6767,(R (R u120 (R (R Z2929 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2929 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z4240,Z7568,(R u7 Z306 7)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z5212,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R u108 Z2177 108),Z6020,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3319,Z6885,Z3319,Z3319⟩⟩,⟨⟨Z493,(R Z4478 u100 100),(R Z7691 u88 88),Z493⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R (R Z5372 u63 63) u102 102) u127 127),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2429,Z6264,Z2429,Z2429⟩,⟨Z3531,(R Z6983 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z725 7),Z4715,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),(R (R Z5505 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,(R Z6582 u104 104),Z2658,Z2658⟩,⟨Z3716,(R Z7140 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4024 u76 76),(R Z7332 u88 88),(R u65 Z68 65)⟩,⟨Z1060,Z4943,Z1060,Z1060⟩,⟨(R u7 Z1981 7),Z5807,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),Z6811,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4278,(R Z7592 u104 104),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),(R Z5258 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2224 108),Z6080,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3378,Z6904,Z3378,Z3378⟩⟩,⟨⟨Z549,(R Z4524 u102 102),Z7734,Z549⟩,⟨(R (R Z1471 u30 30) u61 61),Z5399,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R Z6382 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,Z7014,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4773 u76 76) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,(R (R Z5580 u63 63) u127 127),Z1758,Z1758⟩,⟨(R u120 Z2697 120),(R Z6656 u104 104),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3776,Z7182,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4079 u102 102),Z7385,(R Z162 u20 20)⟩,⟨Z1109,(R Z4996 u100 100),Z1109,Z1109⟩,⟨(R Z2024 u104 104),(R (R Z5856 u63 63) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3032 57),(R (R Z6834 u88 88) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4328 u102 102),Z7622,(R u1 Z401 1)⟩,⟨Z1349,Z5301,Z1349,Z1349⟩,⟨Z2295,Z6136,Z2295,Z2295⟩,⟨Z3430,Z6925,Z3430,Z3430⟩⟩,⟨⟨Z631,Z4584,(R Z7761 u104 104),Z631⟩,⟨(R u126 (R u96 Z1539 96) 126),(R (R Z5430 u63 63) u127 127),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6448,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3613,(R Z7048 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u84 Z901 84),(R Z4806 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1790,(R Z5681 u100 100),Z1790,Z1790⟩,⟨Z2758,Z6724,Z2758,Z2758⟩,⟨Z3821,Z7230,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,Z7262,(R u65 Z23 65)⟩,⟨Z969,(R Z4861 u76 76),Z969,Z969⟩,⟨Z1837,(R Z5725 u102 102),Z1837,Z1837⟩,⟨(R u120 Z2852 120),Z6752,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z270,Z4199,Z7524,Z270⟩,⟨(R u7 Z1149 7),(R (R Z5056 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),Z5990,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3198 126),Z6863,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z472,Z4388,Z7661,Z472⟩,⟨Z1387,(R (R Z5339 u63 63) u127 127),Z1387,Z1387⟩,⟨(R u126 Z2380 126),Z6208,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3500,Z6968,Z3500,Z3500⟩⟩,⟨⟨Z684,Z4686,(R Z7826 u104 104),Z684⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z5479,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨Z2637,(R Z6524 u88 88),Z2637,Z2637⟩,⟨Z3679,(R Z7119 u88 88),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4002 u76 76) u100 100),Z7291,(R u1 Z40 1)⟩,⟨Z1023,(R Z4892 u76 76),Z1023,Z1023⟩,⟨(R Z1922 u102 102),Z5770,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z2941 57),Z6773,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4250 u63 63) u127 127),Z7575,(R u7 Z314 7)⟩,⟨(R u57 Z1242 57),Z5217,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z6036,Z2207,Z2207⟩,⟨Z3326,(R Z6890 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z503,(R Z4494 u100 100),(R Z7698 u88 88),Z503⟩,⟨(R u84 Z1422 84),Z5378,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6276 u104 104),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3546,(R Z6991 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R (R Z4720 u63 63) u127 127),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R u65 Z1704 65),(R Z5530 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2662,Z6602,Z2662,Z2662⟩,⟨Z3733,Z7150,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4046 u63 63) u76 76) u127 127),Z7337,Z88⟩,⟨Z1074,Z4950,Z1074,Z1074⟩,⟨(R u7 Z1990 7),Z5819,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z6817,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4286,Z7598,(R u7 Z337 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5271,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2234,Z6100,Z2234,Z2234⟩,⟨Z3385,Z6909,Z3385,Z3385⟩⟩,⟨⟨(R (R Z569 u16 16) u44 44),(R Z4536 u102 102),Z7742,(R (R Z569 u16 16) u44 44)⟩,⟨Z1484,(R (R Z5407 u63 63) u127 127),Z1484,Z1484⟩,⟨(R u121 Z2544 121),Z6404,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3585,Z7024,Z3585,Z3585⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4787 u76 76) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1762 u100 100),(R (R Z5655 u100 100) u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 (R u84 Z2705 84) 120),(R Z6678 u104 104),(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩,⟨Z3783,(R Z7204 u88 88),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4086,Z7489,(R u84 Z179 84)⟩,⟨(R Z1123 u88 88),(R Z5010 u102 102),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2043,Z5864,Z2043,Z2043⟩,⟨(R u121 Z3047 121),Z6841,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4343,(R Z7633 u88 88),(R u65 Z421 65)⟩,⟨Z1361,(R (R Z5306 u63 63) u127 127),Z1361,Z1361⟩,⟨(R (R Z2316 u46 46) u61 61),Z6148,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3439,Z6947,Z3439,Z3439⟩⟩,⟨⟨(R Z647 u79 79),Z4591,Z7770,(R Z647 u79 79)⟩,⟨(R u126 Z1545 126),(R Z5449 u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2599,Z6468,Z2599,Z2599⟩,⟨Z3642,Z7062,Z3642,Z3642⟩⟩,⟨⟨(R u84 Z905 84),(R (R (R Z4825 u63 63) u76 76) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1805,(R Z5694 u100 100),Z1805,Z1805⟩,⟨Z2767,Z6732,Z2767,Z2767⟩,⟨Z3830,Z7235,Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35958 ok35958)
