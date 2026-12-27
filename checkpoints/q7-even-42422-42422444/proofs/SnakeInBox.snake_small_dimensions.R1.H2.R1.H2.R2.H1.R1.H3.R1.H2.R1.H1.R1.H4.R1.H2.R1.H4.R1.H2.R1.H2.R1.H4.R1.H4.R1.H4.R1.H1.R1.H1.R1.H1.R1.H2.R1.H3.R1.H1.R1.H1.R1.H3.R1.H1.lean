import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s39725 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 855765298966937620) (lf 57349)) (node (lf 125355869642914) (lf 11543150636) (lf 125355869642914) (lf 125355869642914)) (node (lf 43435608825923) (lf 8265123232001670463546) (lf 43435608825923) (lf 43435608825923)) (node (lf 1892455) (lf 1130525562596212762) (lf 1892455) (lf 1892455))) (node (node (lf 684626317392527492) (lf 3375461) (lf 8191210140623480274976) (lf 684626317392527492)) (node (lf 8707709976289488486540) (lf 123159530176596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551710733) (lf 9371981927318366765128) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911023) (lf 1130514568553513002) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 14227767307) (lf 108863999836230) (lf 10403094675)) (node (lf 16711688377) (lf 1035944469373550632) (lf 16711688377) (lf 16711688377)) (node (lf 1098999269653364884) (lf 1144037459111002208) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007725) (lf 16442523728) (lf 1007725) (lf 1007725))) (node (node (lf 2214846487) (lf 139648178307096) (lf 2214846487) (lf 2214846487)) (node (lf 106115691323553) (lf 981886979388424244) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321435) (lf 134699570298892) (lf 15101321435) (lf 15101321435)) (node (lf 3326221) (lf 891787499989942280) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335429) (lf 3293509) (lf 765696601867108374) (lf 1335429)) (node (lf 22542605918217) (lf 13690830900) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 9371846814931498893376) (lf 57729259987013) (lf 57729259987013)) (node (lf 1071983720075411622) (lf 134700912541728) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112711552835717) (lf 3342701) (lf 792723701350400036) (lf 112711552835717)) (node (lf 12819243183) (lf 139653010145376) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 8486511192379956658252) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 138001461477438) (lf 974947) (lf 974947))) (node (node (lf 954846693886673028) (lf 102258474024967) (lf 891820483728162884) (lf 954846693886673028)) (node (lf 105015911276699) (lf 139646433312808) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769417) (lf 1130491476527284232) (lf 66526963769417) (lf 66526963769417)) (node (lf 1810621) (lf 666607517547266056) (lf 1810621) (lf 1810621))) (node (node (lf 1318945) (lf 1026904284635496472) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 1117002666804314164) (lf 5033730115) (lf 5033730115)) (node (lf 9371954918371161129118) (lf 1103475377126588436) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293463) (lf 828743704692031500) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 5906235414) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 126456320278586) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 57729796874249) (lf 9372062987713613070400) (lf 57729796874249) (lf 57729796874249)) (node (lf 59930565173291) (lf 1130514568150859812) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1302673) (lf 3506553) (lf 882806693175001126) (lf 1302673)) (node (lf 11215908654132547092496) (lf 1026915279751708712) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750412361) (lf 1008922871877861460) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056371) (lf 1130514569895690302) (lf 2056371) (lf 2056371))) (node (node (lf 48929945346057) (lf 954873081225707592) (lf 1071967769371410506) (lf 48929945346057)) (node (lf 69823350956063) (lf 8265006130714777223212) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610379350171) (lf 137997836746760) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249067233) (lf 6493992579054663139336) (lf 17249067233) (lf 17249067233))) (node (node (lf 1008894837821472912) (lf 8486457120597125791768) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 55530505150531) (lf 1117012562409111604) (lf 55530505150531) (lf 55530505150531)) (node (lf 1153045214564941984) (lf 138000520839190) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211559) (lf 828753600296828940) (lf 3211559) (lf 3211559)))) (node (node (node (lf 319495) (lf 3359067) (lf 792718202718519322) (lf 319495)) (node (lf 11068532859376786292772) (lf 119860189937736) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 99740291233317385788735498) (lf 8412697192288196706376) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941733) (lf 1130511269750145062) (lf 1941733) (lf 1941733))) (node (node (lf 3288473609) (lf 3539327) (lf 792726998811541546) (lf 3288473609)) (node (lf 12550824099) (lf 1116994970222805032) (lf 12550824099) (lf 12550824099)) (node (lf 1728707) (lf 9150593986731289870426) (lf 1728707) (lf 1728707)) (node (lf 66528440295513) (lf 1130514570432561222) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 50031738740763) (lf 1144039658134208523) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 8265123224305089069100) (lf 12819325087) (lf 12819325087)) (node (lf 12839366271999406669900) (lf 1103469879031496716) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3326211) (lf 828759097586614280) (lf 3326211) (lf 3326211))) (node (node (lf 15235080355) (lf 1116976278525526040) (lf 15235080355) (lf 15235080355)) (node (lf 125907840344261) (lf 7822320309438543102010) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930430971973) (lf 1103472078994309146) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522861) (lf 828750302298767380) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548869) (lf 3309887) (lf 8191237155624174780436) (lf 548869)) (node (lf 125355869642884) (lf 112161729380396) (lf 125355869642884) (lf 125355869642884)) (node (lf 12027736546106338197510) (lf 9150566947541339553850) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273252903) (lf 1130493677161185312) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 900803498022609030) (lf 3539301) (lf 882793494874718240) (lf 900803498022609030)) (node (lf 3288719403) (lf 136353669906516) (lf 3288719403) (lf 3288719403)) (node (lf 100344827939107644646129676) (lf 8043735291414593568844) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203773452463) (lf 1130525563669954602) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161240211) (lf 15033171975) (lf 12348751952) (lf 14161240211)) (node (lf 1531963) (lf 1008926169741606952) (lf 1531963) (lf 1531963)) (node (lf 14967005383) (lf 1117018059967381604) (lf 14967005383) (lf 14967005383)) (node (lf 2056429) (lf 16442523736) (lf 2056429) (lf 2056429))) (node (node (lf 4228112411) (lf 954846689523728408) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 1116994970222805044) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321423) (lf 1130525561656688652) (lf 15101321423) (lf 15101321423)) (node (lf 3260687) (lf 999873890375893000) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597575) (lf 3227975) (lf 765702099425329174) (lf 1597575)) (node (lf 57727112241161) (lf 15301640244) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453641) (lf 8412670166292385923136) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755017) (lf 1130534359092019232) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 139275) (lf 3309935) (lf 909817291662245924) (lf 139275)) (node (lf 16040452267) (lf 139653278580836) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 1026932872340865100) (lf 7449731147) (lf 7449731147)) (node (lf 1007699) (lf 134703731900490) (lf 1007699) (lf 1007699))) (node (node (lf 116558434312324) (lf 1026915279751708683) (lf 999906875724660804) (lf 116558434312324)) (node (lf 9224227824150620029082) (lf 954857684640104492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691792317210304249880) (lf 1130494775062216712) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 14093884496544902529118) (lf 891787497707847688) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10625612834976808763408) (lf 1143997876691959832) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13356277955) (lf 1026932871938015284) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 1103490770289606676) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244315) (lf 7453151215494289850380) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9463472261) (lf 3293521) (lf 6272613645666841002010) (lf 9463472261)) (node (lf 102815948431523) (lf 109964048269376) (lf 102815948431523) (lf 102815948431523)) (node (lf 110514207752328) (lf 8412634141893413404744) (lf 110514207752328) (lf 110514207752328)) (node (lf 109412288176133265261609002) (lf 1103503965503078436) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1433735) (lf 3375485) (lf 101166210547750) (lf 1433735)) (node (lf 106114751766673) (lf 116553870114856) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396576851988690042896) (lf 1026937270387376212) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1126034062429536434) (lf 1130525565012131902) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 48930482233353) (lf 1026937269984591883) (lf 122052770775120) (lf 48930482233353)) (node (lf 11732696719620923834398) (lf 8412616112101741101100) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 9224371956933029675210) (lf 1130525561388253192) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018049) (lf 738665112659066888) (lf 17249018049) (lf 17249018049))) (node (node (lf 1008911880453030032) (lf 981868288764755992) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 55531042086981) (lf 1117015860944044084) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 134703328296982) (lf 6913040483) (lf 6913040483)) (node (lf 3326247) (lf 101164465651724) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1630343) (lf 3490139) (lf 84668301574170) (lf 1630343)) (node (lf 97318390292621) (lf 13422641224) (lf 97318390292621) (lf 97318390292621)) (node (lf 981897982156300482) (lf 9371927884122838220872) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15906676909) (lf 134701315194918) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436219409) (lf 83569997447179) (lf 93464394596394) (lf 5436219409)) (node (lf 1387172460461703188) (lf 1026930672914726952) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1744981) (lf 9371972930014716657754) (lf 1744981) (lf 1744981)) (node (lf 1693419988130267224) (lf 1130525565549002822) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10404369013426501148682) (lf 10200973336) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 17114325167) (lf 8412724198492798189612) (lf 17114325167) (lf 17114325167)) (node (lf 15101305045) (lf 1103473177566429196) (lf 15101305045) (lf 15101305045)) (node (lf 3383707) (lf 101164197216264) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 12482723880) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 8486403096093294919738) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076773038304280644) (lf 1130496975293464602) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260721) (lf 720657311219318804) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286731) (lf 3440961) (lf 891794097059708948) (lf 286731)) (node (lf 88859811084653856798556166) (lf 125355869110316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503794375) (lf 1035930175990972474) (lf 15503794375) (lf 15503794375)) (node (lf 131407143526599) (lf 134702523744288) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 614411) (lf 3342697) (lf 999887085186564128) (lf 614411)) (node (lf 3154468903) (lf 126458467762266) (lf 3154468903) (lf 3154468903)) (node (lf 990904631520952460) (lf 954875278302806092) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140753462198448) (lf 1130512369932877872) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 46732801155093) (lf 15435874315) (lf 130854232637528) (lf 46732801155093)) (node (lf 11585104751532957909034) (lf 1026943867054456872) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1818822) (lf 137999045009434) (lf 1818822) (lf 1818822)) (node (lf 2105581) (lf 1130534363252768862) (lf 2105581) (lf 2105581))) (node (node (lf 6375858207) (lf 774702702281457688) (lf 6375858207) (lf 6375858207)) (node (lf 7121298999747529801888) (lf 1035933474257109044) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140202833862815) (lf 137998641578004) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195157) (lf 1071931485487693832) (lf 3195157) (lf 3195157)))) (node (node (node (lf 873787397950718084) (lf 3162443) (lf 101166210138134) (lf 873787397950718084)) (node (lf 57727649128457) (lf 17046683700) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933703852101) (lf 9150566950839874437184) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500738601) (lf 1130500274499485732) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 253963) (lf 3391859) (lf 1071946878650351652) (lf 253963)) (node (lf 1450033) (lf 17046683754) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465414) (lf 1117004865827848268) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 679987) (lf 16443179096) (lf 679987) (lf 679987))) (node (node (lf 1252017190694215686) (lf 125351036878859) (lf 107759119564868) (lf 1252017190694215686)) (node (lf 12953559227) (lf 94565113954348) (lf 12953559227) (lf 12953559227)) (node (lf 52233044189211) (lf 134702523547656) (lf 52233044189211) (lf 52233044189211)) (node (lf 141304358887615) (lf 693629114774667272) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 106113677910169) (lf 8265042148516679974936) (lf 106113677910169) (lf 106113677910169)) (node (lf 13624729795) (lf 1008922871206674484) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517712) (lf 137998642249748) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211553) (lf 666609717644263436) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10000375941) (lf 3473749) (lf 7453232287984164061210) (lf 10000375941)) (node (lf 102266259734699) (lf 123158187999296) (lf 102266259734699) (lf 102266259734699)) (node (lf 13490487432) (lf 8043735289215570313288) (lf 13490487432) (lf 13490487432)) (node (lf 1941613) (lf 1103512761596231716) (lf 1941613) (lf 1941613))) (node (node (lf 1695919) (lf 3473789) (lf 855775194571587622) (lf 1695919)) (node (lf 864788446912544912) (lf 126450682724392) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 9150621005030519259220) (lf 1728595) (lf 1728595)) (node (lf 958517) (lf 1130512371275055172) (lf 958517) (lf 958517))) (node (node (lf 101715631349897) (lf 1026940568519524363) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691405471) (lf 8265060173910305767468) (lf 106115691405471) (lf 106115691405471)) (node (lf 9224371956382669815962) (lf 666609718516678668) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162371) (lf 7305658325498614562824) (lf 3162371) (lf 3162371))) (node (node (lf 6644080675) (lf 9150593950447406153752) (lf 6644080675) (lf 6644080675)) (node (lf 97926681115943860034904068) (lf 1144039658134208564) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504023779) (lf 16442327062) (lf 15504023779) (lf 15504023779)) (node (lf 3162411) (lf 882782499758440460) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79790579942186610048679940) (lf 3277151) (lf 738678306798600224) (lf 79790579942186610048679940)) (node (lf 103915728511141) (lf 119860458373196) (lf 103915728511141) (lf 103915728511141)) (node (lf 119860593516738) (lf 9150593976835685220424) (lf 119860593516738) (lf 119860593516738)) (node (lf 61030076833871) (lf 137999850209318) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10805715081) (lf 425995) (lf 101166881767472) (lf 10805715081)) (node (lf 12819308711) (lf 954875276826345512) (lf 12819308711) (lf 12819308711)) (node (lf 102762974726248130400632900) (lf 1144034160576118874) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056315) (lf 134703731048522) (lf 2056315) (lf 2056315))) (node (node (lf 120409073868947) (lf 112160387203096) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356162593) (lf 8486529189186280128556) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 134702523580428) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 855758701897170952) (lf 3260681) (lf 3260681))) (node (node (lf 55528357437477) (lf 14227767336) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377182341) (lf 8043699252721969889338) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304034852) (lf 1130507970409906202) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424565) (lf 828753600833699860) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548899) (lf 3178821) (lf 81370840432660) (lf 548899)) (node (lf 15503515811) (lf 139649520484396) (lf 15503515811) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 7822320312737077985344) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130857387704518) (lf 1130512368859136032) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 9887797121270329483274) (lf 3457387) (lf 8191102056431446442020) (lf 9887797121270329483274)) (node (lf 7449468967) (lf 125359358771296) (lf 7449468967) (lf 7449468967)) (node (lf 1062970472097415308) (lf 8412697194487219961932) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17181802672) (lf 1130525564072607792) (lf 17181802672) (lf 17181802672))) (node (node (lf 83418980840614172431630340) (lf 16643981323) (lf 104459510874174) (lf 83418980840614172431630340)) (node (lf 105016045559979) (lf 1117018059967332392) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332287332377) (lf 134699301388296) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007261) (lf 5903624711100845686792) (lf 2007261) (lf 2007261))) (node (node (lf 12819095707) (lf 900803493190074392) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933327044768) (lf 954873077803057204) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140202699612367) (lf 1130491477332590612) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162391) (lf 6051198665889813790732) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 104459510726678) (lf 2483101701)) (node (lf 58827831877675) (lf 116560715481146) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166948361) (lf 9150593972437638709312) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196222757367775272) (lf 1103489671851704356) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 647199) (lf 3408249) (lf 765703202024013862) (lf 647199)) (node (lf 91880723694654925561987088) (lf 918828887084204072) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14966972615) (lf 9150566961834990714964) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 16443179112) (lf 2007251) (lf 2007251))) (node (node (lf 13745439023113) (lf 1026922976333217803) (lf 108857557385286) (lf 13745439023113)) (node (lf 1564735) (lf 8043618180232095678508) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961290) (lf 1103490769484300296) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153061709118423230) (lf 828750301493461000) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 123705863905425) (lf 9371846792941266337816) (lf 123705863905425) (lf 123705863905425)) (node (lf 15235375299) (lf 1144030862041055284) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490593) (lf 134701180551190) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178789) (lf 7453178237092054122508) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3211609) (lf 7305676349792728727578) (lf 13221666949)) (node (lf 26941055131685) (lf 136352327729216) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979607107) (lf 954873079279550536) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315693645) (lf 134702523793446) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731789) (lf 3383707) (lf 91265371340838) (lf 2214731789)) (node (lf 3557187603) (lf 981886979388424232) (lf 3557187603) (lf 3557187603)) (node (lf 14698586323) (lf 9372062998708729348180) (lf 14698586323) (lf 14698586323)) (node (lf 8523817079) (lf 138001863344196) (lf 8523817079) (lf 8523817079))) (node (node (lf 101165338624136) (lf 123152416636939) (lf 101165338624136) (lf 101165338624136)) (node (lf 17114341567) (lf 9371864818334892130348) (lf 17114341567) (lf 17114341567)) (node (lf 6241869901) (lf 134699569823756) (lf 6241869901) (lf 6241869901)) (node (lf 3227907) (lf 8781397851398063046664) (lf 3227907) (lf 3227907))) (node (node (lf 12013838499) (lf 9371972893730832941080) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 1144050653250650164) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 16442523670) (lf 15504007331) (lf 15504007331)) (node (lf 3309867) (lf 720657306387398676) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79791760605869320014209030) (lf 3408225) (lf 101165807894560) (lf 79791760605869320014209030)) (node (lf 130303739076749) (lf 13691076684) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132458688581) (lf 9150611991234194735176) (lf 51132458688581) (lf 51132458688581)) (node (lf 13503584176538449985582) (lf 138001058709546) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1204243) (lf 12885426187) (lf 909834889216999492) (lf 1204243)) (node (lf 12349489318) (lf 112157300195368) (lf 12349489318) (lf 12349489318)) (node (lf 102762974726248130400518164) (lf 1035951066711900256) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1007675) (lf 138002266128458) (lf 1007675) (lf 1007675))) (node (node (lf 119859250946194) (lf 125354526933016) (lf 119859250946194) (lf 119859250946194)) (node (lf 106115691421881) (lf 9371981911925203976236) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825498701855) (lf 1103490769752735756) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195149) (lf 882780300735184904) (lf 3195149) (lf 3195149))) (node (node (lf 88255274378863047984037892) (lf 15435874344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 8265096210403906191418) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099008066820260004) (lf 1130514567479771162) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3359035) (lf 882806691967041556) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90117) (lf 3162431) (lf 7453367392674450538516) (lf 90117)) (node (lf 1026915284114751620) (lf 102266124582956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027628456416746422278) (lf 8412697184591615311930) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 65428391796839) (lf 137999044902938) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 7379382255801213173892) (lf 3391845) (lf 882793493264105504) (lf 7379382255801213173892)) (node (lf 8707709974640019669132) (lf 125358553464916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 1117002666804592712) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718415) (lf 138000118448170) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013707411) (lf 14630469639) (lf 108864000032838) (lf 12013707411)) (node (lf 16711622809) (lf 116555346772008) (lf 16711622809) (lf 16711622809)) (node (lf 1098995421161226388) (lf 9372063005305799114848) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 893021) (lf 16845176912) (lf 893021) (lf 893021))) (node (node (lf 4228128799) (lf 774702701744554008) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171377) (lf 1026922976333217844) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025195727) (lf 137998105182220) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162383) (lf 8781541966586139164680) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597573) (lf 3342661) (lf 909811792090447894) (lf 1597573)) (node (lf 57727112241189) (lf 14227767348) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 918839884214009920) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755045) (lf 1130525562998865952) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 94567664820356) (lf 3211631) (lf 101166076461092) (lf 94567664820356)) (node (lf 16040468655) (lf 126459138850916) (lf 16040468655) (lf 16040468655)) (node (lf 7449747535) (lf 1008918473831350348) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 134703329247300) (lf 974931) (lf 974931))) (node (node (lf 116558434312338) (lf 126452897726504) (lf 891820484265033796) (lf 116558434312338)) (node (lf 105015911211163) (lf 1144050653250650152) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287234073) (lf 1103472077786349576) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445858999802391134396) (lf 666607518621007880) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 53330676293663) (lf 1035911484024455192) (lf 53330676293663) (lf 53330676293663)) (node (lf 5033746499) (lf 1144024264971190324) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 134702523645972) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 7010429357724455305228) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483200005) (lf 3211601) (lf 6980042774) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 12483117114) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57730333745161) (lf 7822338331533634011208) (lf 57730333745161) (lf 57730333745161)) (node (lf 59930564976683) (lf 134701180911652) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1433745) (lf 3539321) (lf 891813892429758502) (lf 1433745)) (node (lf 106114751783085) (lf 1035922479140667432) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395977) (lf 9150593983432754987092) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859795) (lf 138001460625470) (lf 1859795) (lf 1859795))) (node (node (lf 18143619751945) (lf 1144024264971190283) (lf 122052099637328) (lf 18143619751945)) (node (lf 69823216705583) (lf 9150449846254446313516) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245066955) (lf 134699301928968) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249067201) (lf 828752500516749320) (lf 17249067201) (lf 17249067201))) (node (node (lf 1008911880453079192) (lf 954846691000483864) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 46734412161093) (lf 1144034160575987764) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589668512) (lf 16443179030) (lf 140752589668512) (lf 140752589668512)) (node (lf 3227943) (lf 828759097855049740) (lf 3227943) (lf 3227943)))) (node (node (node (lf 581639) (lf 3391835) (lf 101165405241370) (lf 581639)) (node (lf 11068532859376786243596) (lf 123158724870216) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 113813212455107) (lf 8486484168583169130568) (lf 113813212455107) (lf 113813212455107)) (node (lf 1941709) (lf 1130512369261789222) (lf 1941709) (lf 1941709))) (node (node (lf 5435957257) (lf 10201653272) (lf 101166478983210) (lf 5435957257)) (node (lf 12550824083) (lf 918844280247222312) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 9371954915616207143002) (lf 1728659) (lf 1728659)) (node (lf 13872496543863466164312) (lf 134703462613062) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50031738707987) (lf 139646433312779) (lf 50031738707987) (lf 50031738707987)) (node (lf 17114325179) (lf 8412697176895033917484) (lf 17114325179) (lf 17114325179)) (node (lf 15101305051) (lf 1130491476795719692) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 7305703361494888349704) (lf 3350935) (lf 3350935))) (node (node (lf 12013887651) (lf 1143997876692402200) (lf 12013887651) (lf 12013887651)) (node (lf 112713432342661) (lf 8043681238323460374586) (lf 112713432342661) (lf 112713432342661)) (node (lf 59930430971941) (lf 1130493676758532122) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178801) (lf 720657309608706068) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 882786897804951572) (lf 155655)) (node (lf 1368103) (lf 116559775957036) (lf 1368103) (lf 1368103)) (node (lf 13490512067) (lf 9371927876426256826426) (lf 13490512067) (lf 13490512067)) (node (lf 61029808136231) (lf 1130494776672829472) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 106507) (lf 3457383) (lf 87967910199328) (lf 106507)) (node (lf 3288719399) (lf 139652204838996) (lf 3288719399) (lf 3288719399)) (node (lf 112713566560397) (lf 8265096220299510841420) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144045712428351662) (lf 138000118644778) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 945853788618653843) (lf 15033491552) (lf 12348883024) (lf 945853788618653843)) (node (lf 34638576115739) (lf 1026940568519524392) (lf 34638576115739) (lf 34638576115739)) (node (lf 14899888326) (lf 1144039658134257764) (lf 14899888326) (lf 14899888326)) (node (lf 2056413) (lf 8255242328) (lf 2056413) (lf 2056413))) (node (node (lf 6375596059) (lf 1008889885857480728) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695665) (lf 1144016568389681204) (lf 141300197695665) (lf 141300197695665)) (node (lf 17114603743) (lf 134699570495500) (lf 17114603743) (lf 17114603743)) (node (lf 3293455) (lf 74773770731528) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3260743) (lf 792723697592205334) (lf 1335443)) (node (lf 26940786647049) (lf 15435874356) (lf 26940786647049) (lf 26940786647049)) (node (lf 57730333745223) (lf 9150539929242110165056) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500754985) (lf 1103473179177041956) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 253969) (lf 3342703) (lf 90166933454884) (lf 253969)) (node (lf 12819226791) (lf 136354877866086) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 9150611993433217990732) (lf 6375989319) (lf 6375989319)) (node (lf 1007667) (lf 138002266783818) (lf 1007667) (lf 1007667))) (node (node (lf 10256524826167014998022) (lf 94565113888779) (lf 107759119499332) (lf 10256524826167014998022)) (node (lf 9224227824150619963546) (lf 981879282806980652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12691900403601361141784) (lf 1103475376321282056) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 14093884496544902529086) (lf 74772696449032) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10625756950164884619280) (lf 837753100688637976) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13624713411) (lf 1035940071326974004) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 134700107169812) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277083) (lf 666609716033650700) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000343173) (lf 3342673) (lf 7453223280784909303834) (lf 10000343173)) (node (lf 102816082649251) (lf 112163071557696) (lf 102816082649251) (lf 102816082649251)) (node (lf 110514207752328) (lf 918844282260521032) (lf 110514207752328) (lf 110514207752328)) (node (lf 109412288176133265261412394) (lf 1130525563267301412) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1695879) (lf 3391869) (lf 999900283486847014) (lf 1695879)) (node (lf 12953460909) (lf 119852807651368) (lf 12953460909) (lf 12953460909)) (node (lf 12396644407632502292496) (lf 9150611997831264501844) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 991349) (lf 134702925938750) (lf 991349) (lf 991349))) (node (node (lf 88520954912905) (lf 116555346771979) (lf 122052770775128) (lf 88520954912905)) (node (lf 11732696719070832476190) (lf 9150485875051465343020) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 9224371956933029675162) (lf 134699302060040) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105569) (lf 8781388844198808289288) (lf 2105569) (lf 2105569))) (node (node (lf 1335331) (lf 8412724187497681911832) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 1035953265466703924) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181475939) (lf 138001863180310) (lf 7181475939) (lf 7181475939)) (node (lf 3408169) (lf 101164465848332) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1122313) (lf 3342685) (lf 1071941381092212762) (lf 1122313)) (node (lf 103915460059301) (lf 136352864600136) (lf 103915460059301) (lf 103915460059301)) (node (lf 113263389532354) (lf 8412724213885960978504) (lf 113263389532354) (lf 113263389532354)) (node (lf 15906480301) (lf 137999850078246) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731940489) (lf 327687) (lf 93465468403754) (lf 9731940489)) (node (lf 1387172460461588500) (lf 1035937872303685672) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 48933972369429) (lf 9150621008329054142554) (lf 48933972369429) (lf 48933972369429)) (node (lf 17181909236) (lf 134703462809670) (lf 17181909236) (lf 17181909236))) (node (node (lf 85232590957989897410068490) (lf 102264782405656) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17114325151) (lf 8486511174787770613804) (lf 17114325151) (lf 17114325151)) (node (lf 15101305037) (lf 1130494775330652172) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 101164197281800) (lf 3178761) (lf 3178761))) (node (node (lf 29139809902627) (lf 12885426216) (lf 29139809902627) (lf 29139809902627)) (node (lf 125908377247941) (lf 900822187169611834) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304280612) (lf 1130500273828397082) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309873) (lf 828752501322055700) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3506497) (lf 909808493958610964) (lf 548875)) (node (lf 10847144904496058220550) (lf 126455380754476) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127007486173379) (lf 1116994970223198266) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143526567) (lf 138001058627616) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9887652990688889487364) (lf 3359083) (lf 6494001601647080685604) (lf 9887652990688889487364)) (node (lf 4228243499) (lf 14630600794) (lf 4228243499) (lf 4228243499)) (node (lf 1062962225558880396) (lf 9150539935839179931724) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15973843120) (lf 1130514568956166192) (lf 15973843120) (lf 15973843120))) (node (node (lf 46732801122309) (lf 868359) (lf 122058139566174) (lf 46732801122309)) (node (lf 11585104751532957909018) (lf 1035951066443415592) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14899888326) (lf 1103458883646619656) (lf 14899888326) (lf 14899888326)) (node (lf 2105565) (lf 5460866824533992112136) (lf 2105565) (lf 2105565))) (node (node (lf 10805829787) (lf 8412490000317058220056) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595545776) (lf 105560230330420) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14967070927) (lf 1103466581033435156) (lf 14967070927) (lf 14967070927)) (node (lf 3227925) (lf 666609712141336588) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3195211) (lf 93464394285078) (lf 1089541)) (node (lf 10920940892388331929608) (lf 105565599039546) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 57729796874309) (lf 8412724209487914467392) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731139051561) (lf 134702523777060) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 385035) (lf 3506547) (lf 999889284209819684) (lf 385035)) (node (lf 35737416622125) (lf 139654620758136) (lf 35737416622125) (lf 35737416622125)) (node (lf 13893198023) (lf 9372062994310682837068) (lf 13893198023) (lf 13893198023)) (node (lf 111830139851395718072385586) (lf 12349038680) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1252017190627065862) (lf 139646432870411) (lf 1071964470836396100) (lf 1252017190627065862)) (node (lf 12685107373) (lf 1116987273641361452) (lf 12685107373) (lf 12685107373)) (node (lf 51133398212635) (lf 138001058430984) (lf 51133398212635) (lf 51133398212635)) (node (lf 140203773386943) (lf 693629115311538184) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123705863954585) (lf 8412616101106624823320) (lf 123705863954585) (lf 123705863954585)) (node (lf 14161600707) (lf 1026937269984591924) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600517664) (lf 137999044263958) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244321) (lf 8781316788803793485836) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074117765) (lf 3490133) (lf 747682206444732442) (lf 11074117765)) (node (lf 102266125508770) (lf 125357211287616) (lf 102266125508770) (lf 102266125508770)) (node (lf 1663051) (lf 8265096218100487585864) (lf 1663051) (lf 1663051)) (node (lf 7315742821) (lf 1130534359360454692) (lf 7315742821) (lf 7315742821))) (node (node (lf 927837191354318982) (lf 3506557) (lf 7453376409769309945894) (lf 927837191354318982)) (node (lf 1466419) (lf 136347495333928) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 9371981933915436531796) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 134703328395332) (lf 2040053) (lf 2040053))) (node (node (lf 828750302635262088) (lf 119853881704459) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 140200686117051) (lf 8412634126500250615852) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810525) (lf 1103463281961631756) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 747672310303211528) (lf 3187075) (lf 3187075))) (node (node (lf 2886000675) (lf 9371954879332323426328) (lf 2886000675) (lf 2886000675)) (node (lf 112713432342723) (lf 1144040757645852724) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789635) (lf 16844980246) (lf 15369789635) (lf 15369789635)) (node (lf 3195179) (lf 909804097522712588) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79791760533807327459983364) (lf 3293535) (lf 828753601639006240) (lf 79791760533807327459983364)) (node (lf 97318390243469) (lf 123158993305676) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 9371954905720602493000) (lf 1679437) (lf 1679437)) (node (lf 69826438324303) (lf 1130534359494672422) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11879456905) (lf 12482723847) (lf 855780692129726512) (lf 11879456905)) (node (lf 12819259559) (lf 981896874993221672) (lf 12819259559) (lf 12819259559)) (node (lf 102762974726248130400632852) (lf 9372063002007264231514) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1040507) (lf 138002265931850) (lf 1040507) (lf 1040507))) (node (node (lf 102265185853586) (lf 116558433779736) (lf 102265185853586) (lf 102265185853586)) (node (lf 175926223028272) (lf 1026915280154820652) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690034767) (lf 1103486371706159116) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293449) (lf 7305793433487435923464) (lf 3293449) (lf 3293449))) (node (node (lf 55528894308389) (lf 14630469672) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670172896167502018) (lf 8265060181606887161914) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 125909316706469) (lf 1103489671180615706) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473717) (lf 765693306419363860) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 81370840498196) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 12482723892) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 8265042170506912530496) (lf 1646665) (lf 1646665)) (node (lf 130857387704486) (lf 1130514567882424352) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 9887797121270128132100) (lf 3506539) (lf 747687705076613156) (lf 9887797121270128132100)) (node (lf 7449600047) (lf 126458870415456) (lf 7449600047) (lf 7449600047)) (node (lf 1695823) (lf 981896876067078220) (lf 1695823) (lf 1695823)) (node (lf 958563) (lf 134701986414640) (lf 958563) (lf 958563))) (node (node (lf 117108257235091) (lf 17046757502) (lf 999903577189777470) (lf 117108257235091)) (node (lf 105016045559963) (lf 1144039658134208552) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426865737) (lf 1103466580228128776) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007229) (lf 828743704423596040) (lf 2007229) (lf 2007229))) (node (node (lf 14966579355) (lf 954846689523826712) (lf 14966579355) (lf 14966579355)) (node (lf 9445602263833815416992) (lf 981894675969933364) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 140202699612319) (lf 1103472078591655956) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211543) (lf 6124985642184786214924) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630585349) (lf 3457357) (lf 107758045659158) (lf 4630585349)) (node (lf 58827831894059) (lf 119859250413626) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729259970569) (lf 9371972915721065496640) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030211084387) (lf 1103490771363348516) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 647215) (lf 3424633) (lf 828759099599880230) (lf 647215)) (node (lf 11215841098488869093392) (lf 954857684640038952) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16040714439) (lf 9371927890719907987540) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 16845832296) (lf 2007219) (lf 2007219))) (node (node (lf 48929945346069) (lf 102261695397895) (lf 108858631127110) (lf 48929945346069)) (node (lf 35738356244511) (lf 837764095804915756) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608357357961242) (lf 1130512367248523272) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1148555359906676926) (lf 720650713075810312) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 123708011454617) (lf 8265060162915189489688) (lf 123708011454617) (lf 123708011454617)) (node (lf 1613893) (lf 1008926169741606964) (lf 1613893) (lf 1613893)) (node (lf 140752589668572) (lf 137999715434518) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195173) (lf 693631314334793740) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3227993) (lf 7453250302382673575962) (lf 13221798021)) (node (lf 26941055131661) (lf 139650862661696) (lf 26941055131661) (lf 26941055131661)) (node (lf 99739700883462732043010058) (lf 9150539933640156676168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693613) (lf 101166210834470) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473613) (lf 3408255) (lf 91266445082662) (lf 3288473613)) (node (lf 1532083) (lf 1008908577555300392) (lf 1532083) (lf 1532083)) (node (lf 14295916739) (lf 8412724223781565628506) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 1130525565414785092) (lf 8121147495) (lf 8121147495))) (node (node (lf 101165808427144) (lf 1117015861950873696) (lf 101165808427144) (lf 101165808427144)) (node (lf 140200686117039) (lf 8412670155297269645356) (lf 140200686117039) (lf 140200686117039)) (node (lf 6510321749) (lf 137998104707084) (lf 6510321749) (lf 6510321749)) (node (lf 3252619) (lf 6494019600652427411464) (lf 3252619) (lf 3252619))) (node (node (lf 15235063971) (lf 1035911484293300248) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311491) (lf 8486367067296275890234) (lf 125907840311491) (lf 125907840311491)) (node (lf 1035953273856082082) (lf 16845176854) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3326251) (lf 101165002047508) (lf 3326251) (lf 3326251)))) (node (node (node (lf 84122371432581) (lf 3440993) (lf 101165808025632) (lf 84122371432581)) (node (lf 6936768500368374268044) (lf 136353133035596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551710789) (lf 9371972920119112007752) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503584176538181550126) (lf 1130507971483648042) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1543675923) (lf 13422878792) (lf 107764488208452) (lf 1543675923)) (node (lf 12752191654) (lf 1117004865827602472) (lf 12752191654) (lf 12752191654)) (node (lf 117112149942421) (lf 9150621011627589025888) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089211) (lf 1130534361910591562) (lf 2089211) (lf 2089211))) (node (node (lf 981886983952621714) (lf 126454038577176) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115691421857) (lf 1116987273641803820) (lf 106115691421857) (lf 106115691421857)) (node (lf 69825364451407) (lf 1130512367516958732) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244301) (lf 7453376393276635529224) (lf 3244301) (lf 3244301))) (node (node (lf 125905692565667) (lf 868392) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172895966150788) (lf 8412670162993851039802) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099004218327990436) (lf 137999044706330) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391803) (lf 101165002588180) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3244351) (lf 882786896194338836) (lf 155653)) (node (lf 125355399856260) (lf 105564659515436) (lf 125355399856260) (lf 125355399856260)) (node (lf 98531217785703672605851654) (lf 8486484160886587736122) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616135) (lf 1130534358689366042) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 900799099506311300) (lf 3424613) (lf 882793493800976416) (lf 900799099506311300)) (node (lf 8707709976289488437388) (lf 126458065109076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 1144024264971468872) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718383) (lf 134701583630378) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161191059) (lf 14630838362) (lf 111063023091786) (lf 14161191059)) (node (lf 136902151184537) (lf 1117009263874179112) (lf 136902151184537) (lf 136902151184537)) (node (lf 9003002017000365523092) (lf 9150621013826612281444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711434936395595868) (lf 138004682096720) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 6375612447) (lf 83566373699608) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171361) (lf 1035930175722176564) (lf 106115557171361) (lf 106115557171361)) (node (lf 140202833862875) (lf 134699570364428) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211535) (lf 74772696924168) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204359) (lf 3162439) (lf 84668301131798) (lf 1204359)) (node (lf 26940786663433) (lf 14630469684) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933703852103) (lf 9150503900445091135552) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273498697) (lf 134700912672800) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112159850864772) (lf 3260783) (lf 855774095059959844) (lf 112159850864772)) (node (lf 11745452199) (lf 15301689444) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 9150593979034708475980) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 134703463465030) (lf 974899) (lf 974899))) (node (node (lf 954846693886673028) (lf 139646432772107) (lf 891820485338775620) (lf 954846693886673028)) (node (lf 102816351084699) (lf 900814488306352172) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769369) (lf 1130493675550572552) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089087) (lf 720650709317632008) (lf 2089087) (lf 2089087))) (node (node (lf 53330676293657) (lf 83569997676568) (lf 53330676293657) (lf 53330676293657)) (node (lf 5570650179) (lf 981896874993221684) (lf 5570650179) (lf 5570650179)) (node (lf 53332690051161) (lf 138001058529300) (lf 53332690051161) (lf 53332690051161)) (node (lf 3162395) (lf 7231790286609372577804) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630683653) (lf 3244369) (lf 130849266401302) (lf 4630683653)) (node (lf 96218878664867) (lf 136351925076026) (lf 96218878664867) (lf 96218878664867)) (node (lf 110514274869385) (lf 8043699260418551283784) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030076604459) (lf 137999715794980) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695889) (lf 3187075) (lf 909828290939273254) (lf 1695889)) (node (lf 11879702701) (lf 1116987273641295912) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632502292552) (lf 9371954912317672259668) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1859763) (lf 134702925807678) (lf 1859763) (lf 1859763))) (node (node (lf 48930482233365) (lf 1026932871938015243) (lf 6980042832) (lf 48930482233365)) (node (lf 69823216705567) (lf 7527172396562072010796) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245066907) (lf 137997836812296) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105593) (lf 738665111048454152) (lf 2105593) (lf 2105593))) (node (node (lf 1008911880453079184) (lf 9150539907251877609496) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55530505183301) (lf 1026943867054456884) (lf 55530505183301) (lf 55530505183301)) (node (lf 140752589652128) (lf 16845832214) (lf 140752589652128) (lf 140752589652128)) (node (lf 3260711) (lf 882806691430170636) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122439) (lf 3440987) (lf 101165405372442) (lf 1122439)) (node (lf 97318390292645) (lf 125357748158536) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410416455883) (lf 981894677043822664) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941677) (lf 1130514568285077542) (lf 1941677) (lf 1941677))) (node (node (lf 3288604689) (lf 83571943735320) (lf 101166479114282) (lf 3288604689)) (node (lf 29140480991253) (lf 954873077803057192) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569923) (lf 8486529214475047567450) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264583272) (lf 138001997496390) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10404224882845061103626) (lf 10200875032) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 140200551866543) (lf 981879283881033772) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832853205) (lf 1103472078054785036) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 792708308187611144) (lf 3449251) (lf 3449251))) (node (node (lf 15235113123) (lf 11543085096) (lf 15235113123) (lf 15235113123)) (node (lf 125908377215173) (lf 8265042167208377647162) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139018789) (lf 1130494776270176282) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211569) (lf 720657310145576980) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548871) (lf 3375425) (lf 8781532965983954173972) (lf 548871)) (node (lf 56628003282983) (lf 119858310889516) (lf 56628003282983) (lf 56628003282983)) (node (lf 13893181639) (lf 8412724206189379584058) (lf 13893181639) (lf 13893181639)) (node (lf 108203214782563847118798918) (lf 1130496975696117792) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 221195) (lf 3539303) (lf 1071944679627030560) (lf 221195)) (node (lf 4228259887) (lf 123159932829786) (lf 4228259887) (lf 4228259887)) (node (lf 121509793849485) (lf 8412670172889455689804) (lf 121509793849485) (lf 121509793849485)) (node (lf 17248936113) (lf 1130534359763107882) (lf 17248936113) (lf 17248936113))) (node (node (lf 1220629) (lf 15301640199) (lf 122058139484248) (lf 1220629)) (node (lf 34638576050203) (lf 1117012562409111592) (lf 34638576050203) (lf 34638576050203)) (node (lf 1818834) (lf 1144050653250650218) (lf 1818834) (lf 1818834)) (node (lf 2056381) (lf 138004682096728) (lf 2056381) (lf 2056381))) (node (node (lf 4228112407) (lf 1026904284635398168) (lf 4228112407) (lf 4228112407)) (node (lf 141300197695649) (lf 954868679756480564) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101321375) (lf 1103512759985618956) (lf 15101321375) (lf 15101321375)) (node (lf 3326223) (lf 1071931485487562760) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3293511) (lf 90165859352598) (lf 1597587)) (node (lf 57727649128485) (lf 868404) (lf 57727649128485) (lf 57727649128485)) (node (lf 48933166964745) (lf 8412697187890150195264) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273269289) (lf 1130494776941264932) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 385041) (lf 3482023) (lf 999889283538681892) (lf 385041)) (node (lf 16040452263) (lf 139653412798566) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 9371972922318135263308) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 16443179088) (lf 811091) (lf 811091))) (node (node (lf 10256524826167014998022) (lf 102258474123275) (lf 1071964470836330564) (lf 10256524826167014998022)) (node (lf 9224218816401005428890) (lf 1008900880973856812) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12691900407449987383320) (lf 1130496974085505032) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 14093884496544902398014) (lf 6272586614173472079880) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10625756967207516225552) (lf 864774698452910104) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161584323) (lf 112157300195380) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 134700107235348) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293467) (lf 666609716570521612) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 6272640667264605274138) (lf 11074084997)) (node (lf 837765199746654370) (lf 116561118134336) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 110514207752328) (lf 9150503904843137646664) (lf 110514207752328) (lf 110514207752328)) (node (lf 109412288167125515646877738) (lf 134701181108260) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1433759) (lf 3416479) (lf 101166210678822) (lf 1433759)) (node (lf 11879686289) (lf 123151745187880) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502259728) (lf 9371972926716181774420) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958565) (lf 138001460822078) (lf 958565) (lf 958565))) (node (node (lf 101715631349909) (lf 1117009264881107028) (lf 130849266532440) (lf 101715631349909)) (node (lf 12953575611) (lf 9371846803936382615596) (lf 12953575611) (lf 12953575611)) (node (lf 9224371956933029609626) (lf 137997836943368) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105537) (lf 6494001586253917896712) (lf 2105537) (lf 2105537))) (node (node (lf 2617548835) (lf 8486511163792654336024) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 125351439925300) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778806339) (lf 138001997414422) (lf 6778806339) (lf 6778806339)) (node (lf 3457321) (lf 882782498684698636) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40134926016521) (lf 3162463) (lf 6125057710773940551712) (lf 40134926016521)) (node (lf 95119232770189) (lf 139651399532616) (lf 95119232770189) (lf 95119232770189)) (node (lf 119860593524939) (lf 8486511190180933402696) (lf 119860593524939) (lf 119860593524939)) (node (lf 1957999) (lf 1130525563401519142) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 1105960) (lf 101166881570864) (lf 10805715085)) (node (lf 12819308723) (lf 1117002666804314152) (lf 12819308723) (lf 12819308723)) (node (lf 51133264076821) (lf 9371981937213971415130) (lf 51133264076821) (lf 51133264076821)) (node (lf 140754200461496) (lf 138001997692998) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 120407194820755) (lf 105563317338136) (lf 120407194820755) (lf 120407194820755)) (node (lf 9371810785588751483038) (lf 1008900881645305900) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 14832804045) (lf 1130496974353940492) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 101164197412872) (lf 3211529) (lf 3211529))) (node (node (lf 55528894275619) (lf 13422362664) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747289221) (lf 9150485882748046737466) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678058756990325784612) (lf 134702523695130) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3375413) (lf 738671708655091732) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3522881) (lf 81369766690836) (lf 286739)) (node (lf 10847144907794660253702) (lf 11543593004) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15503777987) (lf 1144016568390074426) (lf 15503777987) (lf 15503777987)) (node (lf 127008828350631) (lf 1130507970812559392) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9887797105876965343236) (lf 3391851) (lf 828753601907441700) (lf 9887797105876965343236)) (node (lf 7449468971) (lf 136354072559706) (lf 7449468971) (lf 7449468971)) (node (lf 1062970472097464460) (lf 9371900864724097204300) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140753462198448) (lf 138000521101360) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 10182836929063844724740) (lf 868363) (lf 882809985938522174) (lf 10182836929063844724740)) (node (lf 11585104751532957843482) (lf 1117015860944044072) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332287332425) (lf 1130480481410842632) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105533) (lf 7305541231908302716936) (lf 2105533) (lf 2105533))) (node (node (lf 12819112095) (lf 8486276976612030644248) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595545760) (lf 1144019866924613684) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 17114587355) (lf 1130488178797658132) (lf 17114587355) (lf 17114587355)) (node (lf 3277077) (lf 5682263784414951669772) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3244363) (lf 12348751894) (lf 872488965)) (node (lf 10920940892388331913224) (lf 109963645616186) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 44535120437257) (lf 8486511185782886891584) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500509225) (lf 1103486373316771876) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 647179) (lf 3252619) (lf 1071946878650482724) (lf 647179)) (node (lf 35737416622121) (lf 94561490010152) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966972619) (lf 8265123246295321624660) (lf 14966972619) (lf 14966972619)) (node (lf 2056437) (lf 16845832280) (lf 2056437) (lf 2056437))) (node (node (lf 1253401) (lf 981886982408585274) (lf 909835983359918150) (lf 1253401)) (node (lf 12953559213) (lf 1144008871808237612) (lf 12953559213) (lf 12953559213)) (node (lf 52232909905947) (lf 1130507969201946632) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153061709118554334) (lf 6051252706886319079432) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 123708011454623) (lf 900803495471939608) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235342531) (lf 1035944469373550644) (lf 15235342531) (lf 15235342531)) (node (lf 12986944727638820388896) (lf 134700912082966) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277089) (lf 76971719704588) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221601413) (lf 3539285) (lf 6494019610548032061466) (lf 13221601413)) (node (lf 102266259726498) (lf 126456722931776) (lf 102266259726498) (lf 102266259726498)) (node (lf 58829979623499) (lf 8412670170690432434248) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742797) (lf 1130496976098770982) (lf 7315742797) (lf 7315742797))) (node (node (lf 1187857) (lf 3539325) (lf 909818391173873702) (lf 1187857)) (node (lf 3959857203) (lf 139646432870440) (lf 3959857203) (lf 3959857203)) (node (lf 6107586579) (lf 1117009263874359380) (lf 6107586579) (lf 6107586579)) (node (lf 2007269) (lf 138001863278660) (lf 2007269) (lf 2007269))) (node (node (lf 87971199090824) (lf 1144034161180262490) (lf 87971199090824) (lf 87971199090824)) (node (lf 12953575599) (lf 918828889097732140) (lf 12953575599) (lf 12953575599)) (node (lf 6510321755) (lf 666609718919331852) (lf 6510321755) (lf 6510321755)) (node (lf 3195139) (lf 8191102041038283653128) (lf 3195139) (lf 3195139))) (node (node (lf 11208532131) (lf 8486529178191163850776) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853827) (lf 136347495776308) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789603) (lf 16442392598) (lf 15369789603) (lf 15369789603)) (node (lf 3244331) (lf 76972793987084) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 747685506053357600) (lf 79791760605864921497911300)) (node (lf 103915728511117) (lf 125358016593996) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388921925) (lf 8486529204579442917448) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291503) (lf 1130500274902138922) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879587985) (lf 12483354682) (lf 104465953390654) (lf 11879587985)) (node (lf 104465954128038) (lf 1008918473160097832) (lf 104465954128038) (lf 104465954128038)) (node (lf 102762974708232082422267924) (lf 8486529217773582450784) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1007723) (lf 138002265997386) (lf 1007723) (lf 1007723))) (node (node (lf 119857371898002) (lf 119856968712216) (lf 119857371898002) (lf 119857371898002)) (node (lf 175926223028256) (lf 9150611975841031946284) (lf 175926223028256) (lf 175926223028256)) (node (lf 69825498701915) (lf 1130507969470382092) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326217) (lf 882780299124572168) (lf 3326217) (lf 3326217))) (node (node (lf 55528894341157) (lf 15033172008) (lf 55528894341157) (lf 55528894341157)) (node (lf 7822338331541218279556) (lf 918836585679126586) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307497435301) (lf 1130511268944838682) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506485) (lf 828759098391920660) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1071938082557329428) (lf 1106053)) (node (lf 1035923583015338118) (lf 12885426228) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453701) (lf 8412616123096857378880) (lf 44535120453701) (lf 44535120453701)) (node (lf 127008761233574) (lf 134700912476192) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 112709673787525) (lf 3244397) (lf 8781397866791225835556) (lf 112709673787525)) (node (lf 11879702699) (lf 15033253984) (lf 11879702699) (lf 11879702699)) (node (lf 5436465227) (lf 9150566957436944203852) (lf 5436465227) (lf 5436465227)) (node (lf 958547) (lf 1130534360165761072) (lf 958547) (lf 958547))) (node (node (lf 117108257235077) (lf 17046683659) (lf 999903577189843006) (lf 117108257235077)) (node (lf 103916399583387) (lf 1117019159478976552) (lf 103916399583387) (lf 103916399583387)) (node (lf 48933972287513) (lf 1130488177992351752) (lf 48933972287513) (lf 48933972287513)) (node (lf 1941725) (lf 7305577260705321746440) (lf 1941725) (lf 1941725))) (node (node (lf 14966841503) (lf 981868287690702872) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 1008916274136809524) (lf 1597507) (lf 1597507)) (node (lf 17114587343) (lf 1103473178103300116) (lf 17114587343) (lf 17114587343)) (node (lf 3227927) (lf 6272559594774731063308) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409392645) (lf 3490125) (lf 999906875724562454) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 123157785346106) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333810761) (lf 1116998268758081600) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030211084363) (lf 1130512369127571492) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 81605370723245044590002182) (lf 3449251) (lf 792724800862027814) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 981879282806915112) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040845519) (lf 8412724220483030745172) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 1130511271360757822) (lf 2056419) (lf 2056419))) (node (node (lf 18143619768329) (lf 102261695397899) (lf 108858631192646) (lf 18143619768329)) (node (lf 69823350956091) (lf 9150422824656682041388) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608357357895706) (lf 1130514566271811592) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249067257) (lf 720650714149552136) (lf 17249067257) (lf 17249067257))) (node (node (lf 123708011454609) (lf 9150503878454858579992) (lf 123708011454609) (lf 123708011454609)) (node (lf 46734143692867) (lf 1026940568519524404) (lf 46734143692867) (lf 46734143692867)) (node (lf 123709958095008) (lf 137999849668630) (lf 123709958095008) (lf 123709958095008)) (node (lf 3227941) (lf 738667310608580620) (lf 3227941) (lf 3227941)))) (node (node (node (lf 73735) (lf 3277145) (lf 765696606027989018) (lf 73735)) (node (lf 24741897609229) (lf 112163608428616) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291179273090748661770) (lf 9371900862525073948744) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315497005) (lf 138001058676774) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957261) (lf 3441023) (lf 999890383721447462) (lf 5435957261)) (node (lf 1466531) (lf 1026922976333217832) (lf 1466531) (lf 1466531)) (node (lf 14295916691) (lf 8486511200076538052698) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 134703328591940) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 1144037459110920203) (lf 1269787) (lf 1269787)) (node (lf 140200686117023) (lf 954857686116761644) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321741) (lf 1103466580496564236) (lf 6510321741) (lf 6510321741)) (node (lf 3285391) (lf 7305676339897124077576) (lf 3285391) (lf 3285391))) (node (node (lf 11476983971) (lf 9150620972045170425880) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 9150449853951027707962) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 138004682096662) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 81369766215700) (lf 3391789) (lf 3391789)))) (node (node (node (lf 110511187370117) (lf 3490145) (lf 855771895499833376) (lf 110511187370117)) (node (lf 8707709976289488486564) (lf 139651667968076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336231399437) (lf 1035937872572366920) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 1130511270018580522) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812111379) (lf 14227767303) (lf 107764488273988) (lf 1812111379)) (node (lf 12752142502) (lf 1008922871206674472) (lf 12752142502) (lf 12752142502)) (node (lf 121510330671253) (lf 9371981940512506298464) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056411) (lf 16442392656) (lf 2056411) (lf 2056411))) (node (node (lf 1302559) (lf 10201415704) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 1144008871808679980) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913153249393756454942) (lf 1103492968776024076) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260685) (lf 891787498379329544) (lf 3260685) (lf 3260685))) (node (node (lf 125905692565637) (lf 16643981352) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172896167501956) (lf 954865382698156090) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9003074083391570215076) (lf 134700509888538) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440955) (lf 101165002719252) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286725) (lf 3277119) (lf 882786896731209748) (lf 286725)) (node (lf 1026915284114751620) (lf 109962706092076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736546106405347334) (lf 981886980462428218) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029942616103) (lf 1103472079396962336) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 900803497552822404) (lf 3457381) (lf 8191237162221244547104) (lf 900803497552822404)) (node (lf 1433647) (lf 14227947604) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 9372062992111659581512) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773452495) (lf 138000118513706) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013756563) (lf 14630469643) (lf 111063023288394) (lf 12013756563)) (node (lf 136352328261784) (lf 1144030862041055272) (lf 136352328261784) (lf 136352328261784)) (node (lf 1098999269653250196) (lf 9371981942711529554020) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105595) (lf 134705073340504) (lf 2105595) (lf 2105595))) (node (node (lf 2080595991) (lf 837753097467265048) (lf 2080595991) (lf 2080595991)) (node (lf 106115557105825) (lf 102261695397940) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025195679) (lf 1103503963892465676) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244303) (lf 74773770665992) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335431) (lf 3211591) (lf 87966836064278) (lf 1335431)) (node (lf 57727649128487) (lf 15033172020) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874311) (lf 8265096213702441074752) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273498665) (lf 137999447556128) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918828891648401540) (lf 3285391) (lf 882795693897973796) (lf 918828891648401540)) (node (lf 12819226795) (lf 136354743648356) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 9371954907919625748556) (lf 6375989323) (lf 6375989323)) (node (lf 1007715) (lf 138001998348358) (lf 1007715) (lf 1007715))) (node (node (lf 116558232961156) (lf 837764092583575559) (lf 107758045757508) (lf 116558232961156)) (node (lf 9224227824150620029098) (lf 918828887084269612) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526426767385) (lf 1103473177297993736) (lf 66526426767385) (lf 66526426767385)) (node (lf 69826438225983) (lf 101164196741128) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 53330676293649) (lf 1116976278525083672) (lf 53330676293649) (lf 53330676293649)) (node (lf 6644392003) (lf 1008918473160097844) (lf 6644392003) (lf 6644392003)) (node (lf 53332690051105) (lf 1103486372243030036) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195163) (lf 7305577262904345001996) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630814725) (lf 3260753) (lf 122052770775062) (lf 4630814725)) (node (lf 102816082665643) (lf 139650460008506) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490503876) (lf 8265060189303468556360) (lf 13490503876) (lf 13490503876)) (node (lf 109412288176133265261609034) (lf 134701180977188) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1302663) (lf 3219847) (lf 101166210482214) (lf 1302663)) (node (lf 12953460911) (lf 1144008871808172072) (lf 12953460911) (lf 12953460911)) (node (lf 101553310987325458780586000) (lf 8486529211176512684116) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 138001460691006) (lf 1728691) (lf 1728691))) (node (node (lf 48929945329673) (lf 1008922873824018516) (lf 130849266401360) (lf 48929945329673)) (node (lf 11732417495893935505438) (lf 7822320301741961707564) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245001371) (lf 1103503963624030216) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249018081) (lf 8191093033839028895752) (lf 17249018081) (lf 17249018081))) (node (node (lf 8265006124671624741008) (lf 9371900836136794882072) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 55531042054213) (lf 1035951066443415604) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 138001460477974) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 909828289194442764) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3473755) (lf 855768597501820954) (lf 1368199)) (node (lf 103915728511147) (lf 126457259802696) (lf 103915728511147) (lf 103915728511147)) (node (lf 120410282221763) (lf 9150566955237920948296) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676941) (lf 137999850012710) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436088337) (lf 83569997447175) (lf 909820590197129258) (lf 5436088337)) (node (lf 1387172460461703204) (lf 1008916274136809512) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14698569875) (lf 1026940568922259546) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583256) (lf 134703462678598) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10404368998033136959498) (lf 94568200896536) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200551866527) (lf 9371927868729675431980) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832853197) (lf 1130493675819008012) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 891813890416492552) (lf 3514795) (lf 3514795))) (node (node (lf 8338730055520019054755) (lf 426024) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111478853765) (lf 8412616119798322495546) (lf 117111478853765) (lf 117111478853765)) (node (lf 59930162274341) (lf 1103475377529241626) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244337) (lf 8191075026037589147668) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 891794095985967124) (lf 155659)) (node (lf 10846892702916925472774) (lf 123156845821996) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 127007486189767) (lf 1026922976736215098) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798886) (lf 1130500274231050272) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 352267) (lf 3309929) (lf 87967910264864) (lf 352267)) (node (lf 7449485359) (lf 125358956118106) (lf 7449485359) (lf 7449485359)) (node (lf 1062970472097464516) (lf 8486457149184428113996) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17181819116) (lf 1130507971886301232) (lf 17181819116) (lf 17181819116))) (node (node (lf 46732801122323) (lf 15301640203) (lf 12348883032) (lf 46732801122323)) (node (lf 32439015923739) (lf 1144034160575987752) (lf 32439015923739) (lf 32439015923739)) (node (lf 1720518) (lf 16845283350) (lf 1720518) (lf 1720518)) (node (lf 2105589) (lf 138003608305758) (lf 2105589) (lf 2105589))) (node (node (lf 6375596055) (lf 1116976278524985368) (lf 6375596055) (lf 6375596055)) (node (lf 141300197630113) (lf 981890277923356724) (lf 141300197630113) (lf 141300197630113)) (node (lf 140202833862863) (lf 134700106694676) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178773) (lf 999873891047030792) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3342663) (lf 90166933094422) (lf 1597603)) (node (lf 57727112224777) (lf 16643981364) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 981890278997311552) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 1103475378200330276) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647185) (lf 3359091) (lf 90166933520420) (lf 647185)) (node (lf 16040583343) (lf 16643981418) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 9150621000632472748108) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 16845832272) (lf 811059) (lf 811059))) (node (node (lf 1252013892092182534) (lf 119852807651339) (lf 999906875724726340) (lf 1252013892092182534)) (node (lf 9224227823600260169882) (lf 1035922479140732972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1794139) (lf 1130500272620437512) (lf 1794139) (lf 1794139)) (node (lf 14093884496544365527102) (lf 7305604282303086018568) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 87046201075363972919787536) (lf 7822320290746845429784) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235326147) (lf 1117004865827602484) (lf 15235326147) (lf 15235326147)) (node (lf 53332287299617) (lf 134700107366420) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178785) (lf 8191020978444014092300) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 828753601236353050) (lf 13221568645)) (node (lf 95669055742114) (lf 119859653066816) (lf 95669055742114) (lf 95669055742114)) (node (lf 13490503816) (lf 9371864833728054919240) (lf 13490503816) (lf 13490503816)) (node (lf 109412288176132714901618730) (lf 137999715991588) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1695903) (lf 3441021) (lf 1071957877524906022) (lf 1695903)) (node (lf 12953460881) (lf 125351036878888) (lf 12953460881) (lf 12953460881)) (node (lf 12396644407632368042000) (lf 1035944469642133588) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958549) (lf 1130534361105285182) (lf 958549) (lf 958549))) (node (node (lf 101715094446217) (lf 1144030862041055243) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691405487) (lf 7822338316140471222316) (lf 106115691405487) (lf 106115691405487)) (node (lf 9224362949183415074970) (lf 1130534357481406472) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17248821441) (lf 828753600028393480) (lf 17248821441) (lf 17248821441))) (node (node (lf 2885984291) (lf 1008889886529028120) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115941660810297348) (lf 1117018059967332404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181492323) (lf 138002265882646) (lf 7181492323) (lf 7181492323)) (node (lf 3522857) (lf 8191237151226128269324) (lf 3522857) (lf 3522857)))) (node (node (node (lf 40134926082057) (lf 3244383) (lf 738678305724858400) (lf 40134926082057)) (node (lf 103915460059277) (lf 116561923440716) (lf 103915460059277) (lf 103915460059277)) (node (lf 119860459299010) (lf 1008916274808094792) (lf 119860459299010) (lf 119860459299010)) (node (lf 69826438324327) (lf 134701315325990) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879456909) (lf 1105972) (lf 101166881636400) (lf 11879456909)) (node (lf 12416606375) (lf 1144024264971190312) (lf 12416606375) (lf 12416606375)) (node (lf 48933972254741) (lf 1117012562409242714) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712106168) (lf 1130534361642156102) (lf 16712106168) (lf 16712106168))) (node (node (lf 120409073901723) (lf 109961363914776) (lf 120409073901723) (lf 120409073901723)) (node (lf 1581121) (lf 9371954890327439704108) (lf 1581121) (lf 1581121)) (node (lf 1008927827197329612) (lf 1130500272888872972) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3227913) (lf 7305766411889671651336) (lf 3227913) (lf 3227913))) (node (node (lf 29140078370853) (lf 13690830888) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840311429) (lf 9371846811632964010042) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076771388835266596) (lf 138001058578458) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391797) (lf 738671709728833556) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 999880487445594132) (lf 548883)) (node (lf 10847144907794593103878) (lf 136350985551916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503843527) (lf 9372062984415078187066) (lf 15503843527) (lf 15503843527)) (node (lf 131407143297191) (lf 1103489671583268896) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017446539126980612) (lf 3441003) (lf 747687703466000420) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 139652607492186) (lf 4228243495) (lf 4228243495)) (node (lf 8707854107422429315212) (lf 8265123241897275113548) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17181819056) (lf 138000521166896) (lf 17181819056) (lf 17181819056))) (node (node (lf 10182981044251920580612) (lf 16644104312) (lf 882809986475393086) (lf 10182981044251920580612)) (node (lf 11585104749883086422042) (lf 1035953265466703912) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66526963769429) (lf 1103463281693196296) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007277) (lf 666607513118081032) (lf 2007277) (lf 2007277))) (node (node (lf 14966595743) (lf 837753097467363352) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933595480224) (lf 918844280247222324) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 14967070879) (lf 1103469879568367636) (lf 14967070879) (lf 14967070879)) (node (lf 3326229) (lf 5903624713299868942348) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409359877) (lf 3260747) (lf 12348882966) (lf 1409359877)) (node (lf 1400875) (lf 112162668904506) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 1008911876761583680) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282128667113555558440) (lf 1130507971080994852) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 385055) (lf 3375481) (lf 828755801064947750) (lf 385055)) (node (lf 35737416605737) (lf 864785690750451752) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040714443) (lf 8412697198885266473044) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 138003608961118) (lf 2007267) (lf 2007267))) (node (node (lf 18143619768341) (lf 1026922976333217799) (lf 8781560015069509140550) (lf 18143619768341)) (node (lf 105565801365676) (lf 7527109346167288709164) (lf 105565801365676) (lf 105565801365676)) (node (lf 52232909840411) (lf 1103489669972656136) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153061709118554302) (lf 6125039683181291503624) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 106113677861009) (lf 9150485864056349065240) (lf 106113677861009) (lf 106113677861009)) (node (lf 14161633475) (lf 1117009263874179124) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212065) (lf 137999446966294) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326241) (lf 6272586616372495335436) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11074183301) (lf 3178841) (lf 828755800259641370) (lf 11074183301)) (node (lf 1417261) (lf 12885770304) (lf 1417261) (lf 1417261)) (node (lf 50033081278531) (lf 8486457146985404858440) (lf 50033081278531) (lf 50033081278531)) (node (lf 7315742765) (lf 1130500274633703462) (lf 7315742765) (lf 7315742765))) (node (node (lf 1140957193) (lf 3359103) (lf 8781559997477323096102) (lf 1140957193)) (node (lf 3557187619) (lf 900822184887795752) (lf 3557187619) (lf 3557187619)) (node (lf 1745107) (lf 1144030862041235540) (lf 1745107) (lf 1745107)) (node (lf 2007253) (lf 134703328460868) (lf 2007253) (lf 2007253))) (node (node (lf 101165808427156) (lf 1026943867054456843) (lf 101165808427156) (lf 101165808427156)) (node (lf 12953575583) (lf 9150503889449974857772) (lf 12953575583) (lf 12953575583)) (node (lf 6241869909) (lf 1130484879725854732) (lf 6241869909) (lf 6241869909)) (node (lf 3219847) (lf 747672311913824264) (lf 3219847) (lf 3219847))) (node (node (lf 11476967587) (lf 1026904285038542872) (lf 11476967587) (lf 11476967587)) (node (lf 125907571876035) (lf 139646433312820) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007363) (lf 138003608223766) (lf 15504007363) (lf 15504007363)) (node (lf 3260715) (lf 999876090070286348) (lf 3260715) (lf 3260715)))) (node (node (node (lf 79791760605869319544422404) (lf 3342687) (lf 101165807829024) (lf 79791760605869319544422404)) (node (lf 103915460010125) (lf 126457528238156) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921869) (lf 1026930673317609544) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503516619794991923246) (lf 134702523826218) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 792721505079361672) (lf 12482723851) (lf 104465953521726) (lf 792721505079361672)) (node (lf 12752191666) (lf 1026932871938015272) (lf 12752191666) (lf 12752191666)) (node (lf 102762974726246480931749908) (lf 9371972933313251541088) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007707) (lf 1130525565817438282) (lf 1007707) (lf 1007707))) (node (node (lf 119859250970779) (lf 123155503644696) (lf 119859250970779) (lf 119859250970779)) (node (lf 175926222913568) (lf 9371972904725949218860) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825498701903) (lf 1103489670241091596) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178765) (lf 882780299661443080) (lf 3178765) (lf 3178765))) (node (node (lf 55528894275589) (lf 15301640232) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412634141899923931268) (lf 9150503897146556252218) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008066820260036) (lf 1130512368456482842) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3522869) (lf 792714904183635988) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 999880488116797460) (lf 1204357)) (node (lf 26940786663461) (lf 13422362676) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166964805) (lf 9150485886046581620800) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857387475110) (lf 137999447359520) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 112711552868493) (lf 3309933) (lf 828759099465662500) (lf 112711552868493)) (node (lf 11879702695) (lf 136354475212896) (lf 11879702695) (lf 11879702695)) (node (lf 5436465223) (lf 9371927886321861476428) (lf 5436465223) (lf 5436465223)) (node (lf 1007735) (lf 134702926594110) (lf 1007735) (lf 1007735))) (node (node (lf 83572884127876) (lf 94560953106443) (lf 104460584681534) (lf 83572884127876)) (node (lf 105015911276715) (lf 136347495776296) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426865689) (lf 1103469878763061256) (lf 66526426865689) (lf 66526426865689)) (node (lf 1941693) (lf 666607517010395144) (lf 1941693) (lf 1941693))) (node (node (lf 999903581619609754) (lf 1008889885857579032) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 4765294659) (lf 1026930672914726964) (lf 4765294659) (lf 4765294659)) (node (lf 17114587295) (lf 1130494775867523092) (lf 17114587295) (lf 17114587295)) (node (lf 3277079) (lf 6493920523659648335884) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 107759119400982) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 125356808634426) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852041) (lf 1144019866924957760) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030211084331) (lf 1103492970386636836) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1187975) (lf 3473785) (lf 855785095410728998) (lf 1187975)) (node (lf 11215908654132681310224) (lf 1008900880973791272) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53331750412365) (lf 8486511196778003169364) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056403) (lf 1130512370872401982) (lf 2056403) (lf 2056403))) (node (node (lf 48930482233367) (lf 900825487650652224) (lf 1071967769371213898) (lf 48930482233367)) (node (lf 69823350956079) (lf 7822284272944942678060) (lf 69823350956079) (lf 69823350956079)) (node (lf 104576584816600607743361050) (lf 134699301863432) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2105599) (lf 6125057697579801018376) (lf 2105599) (lf 2105599))) (node (node (lf 864779649745617040) (lf 8265096191712208519192) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 55530236715075) (lf 1035947767908483124) (lf 55530236715075) (lf 55530236715075)) (node (lf 1153045214564941984) (lf 138000118136854) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162407) (lf 738667311682322444) (lf 3162407) (lf 3162407)))) (node (node (node (lf 188423) (lf 3342681) (lf 7453277323980437848090) (lf 188423)) (node (lf 26941055082509) (lf 116561655005256) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385855918090) (lf 8265123239698251857992) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13429720636300764741676) (lf 1130507971215212582) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 2214731785) (lf 3506559) (lf 1071947978162110502) (lf 2214731785)) (node (lf 1466515) (lf 102261695397928) (lf 1466515) (lf 1466515)) (node (lf 1794259) (lf 1008926170412744794) (lf 1794259) (lf 1794259)) (node (lf 2039929) (lf 1130534361507938372) (lf 2039929) (lf 2039929))) (node (node (lf 50029859659795) (lf 125351439925259) (lf 50029859659795) (lf 50029859659795)) (node (lf 12819325103) (lf 9150539918246993887276) (lf 12819325103) (lf 12819325103)) (node (lf 6241820749) (lf 1130488178260787212) (lf 6241820749) (lf 6241820749)) (node (lf 3318163) (lf 765686709349597192) (lf 3318163) (lf 3318163))) (node (node (lf 12013854883) (lf 9371981900930087698456) (lf 12013854883) (lf 12013854883)) (node (lf 117111747322053) (lf 7527172404258653405242) (lf 117111747322053) (lf 117111747322053)) (node (lf 59930162520101) (lf 1130491477735243802) (lf 59930162520101) (lf 59930162520101)) (node (lf 3457325) (lf 693635712381304852) (lf 3457325) (lf 3457325)))) (node (node (node (lf 110511187435657) (lf 3514795) (lf 855771896036704288) (lf 110511187435657)) (node (lf 8707655931444491223180) (lf 119860995244116) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132458688525) (lf 9150620998433449492552) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911055) (lf 1130512369530224682) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 14228185172) (lf 107764488405060) (lf 1812127763)) (node (lf 12953526425) (lf 1026937269984591912) (lf 12953526425) (lf 12953526425)) (node (lf 1098999269653364932) (lf 1117015860944126048) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056379) (lf 138003608223824) (lf 2056379) (lf 2056379))) (node (node (lf 2214846491) (lf 136349643374616) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389089) (lf 900822184887795764) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913288357932668928030) (lf 1130514566540247052) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3293453) (lf 891787498916200456) (lf 3293453) (lf 3293453))) (node (node (lf 94569074278532) (lf 17046683688) (lf 94569074278532) (lf 94569074278532)) (node (lf 1630279) (lf 9371900854828492554298) (lf 1630279) (lf 1630279)) (node (lf 1099008066820014244) (lf 137999044771866) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3506491) (lf 7231979442191768993812) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p39725 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4245dc8bd11754bce3c580bc909b233442652f18da20b5417452ef8d820bf28f5c37d1bdd1fe6189837323d61fe2976c2d505cd4bae76084a91d9d4ba637f825304a200ac0669206a5cf064c91252e58c464592971c6fd0dfe4b860808178a5bf03b490e48d791b2235c8f952dd9bd219146fc5215818203c490a52dba2e2347296cc2890516395296bc4bd0b414b561d1801aa56b12ac25392b4a5a7185c28952d181d649ea967c1d503fd4b36060921ca3c71b448f152cb85624b2638387090d31478e16a91e2a58f4ab46d9817f1b6d4b1609580ff01f63652961c23f017a1d5c3e952c1918a1f4295fc6fd1d0246d473f475b8eb61f0c9115273854e1bfc12a81cb24e54a2605e928924454af645a87c2a57722d43b752b980be04b295bc13d03514ad673291b51cc54a1e02f9286a47f03e407f923ea3c70b9c8f18312a56723643fc523fa47e3792958c6fd236a3b92957c6d105ce47c437252ad8302061c6ef47e58fa61f9415d51a38096468a955c6c124920be23bcc8c70ef1488691082baa2cf1acc3829167115d4826904872ca5531b2c90491f28ed31da446b91e4a54f231c3e95289a5121f0a952c06125314a8e3c188c50eed029e02a80a68ec712a42568ee08ebf20bc05e87630f191d4e3df87c70ea61d7c3b5882d25054a863c380bca5074a0c03a529f817a10143c3929d916a20a294dc1cb04a94a660e98210a52f0e8c20452958dfa12a42568e93236a3a42949d1b51dd14a46038800502551f9646387e4a51f012c040528ba51602f2946c8b50f394a2e3ce9289916a1e1a943c0bd0f0e1d6c3ce81328fd71d7c3f55285830e062c6eb528380121012940c6451b9d49fe046808f1bd149f64628798a4f70124051524780be491a93cc05f0072037c09e8071243f02f490f876aa4ef229c3d552758c02102215cc36f057149ce145927180c249be05e87870eb61f0c1075233a4661efa936c187025549ae15582f8a4d31d4c3cc812c85730ae48d5820ea4cf23143df526580ca0202931c8c70f4d498607f853702cd497e38687090dfe0a04142925d854e496292dc28524b3075c12a5257918a209292ac49f00c6062c41bc0bd0f0e1d6c41484028ebb1e9c3abc8c70f0900360b387a70f561d5c3ae8785106e02f4006845aa4a7065437f86fb054249461c0836ca42b1c3438386ff0df64852927d21f0f5d4936360806705f1492e06082d0a4931bfc37d819506fe0db2923c0ff248b02f4921c78724831d6c3ce812ca47f0664903523d80a6028a91dc79f2473229c3e25237825601c491ac799246723143b552318f621e46463879084131bfc104522f8ebe1f1a916d1b50a2548ae0248080a453236c44ac8cd1129489e3e380bd0ebe1e2a104c2a704a1080610080210411489637f86fd02ed488e0e9820ea44302f43f1921f918a1e0a90ec0510145486e37e84ab094e486677791b51df5485e1508690810f01940435215818603cc1cd836ca4271c2435e86b5009a013c2fe52118db21cac8ac86e2a41f008c906c02f03fd482e36e872b2413235c3b488c991921c12903c6ff0dfa05ea902c7090e0e1a3a8adc6d922b5480e35f841909721432900c6ff0df60abc34591ff819e0db28fec73f0cfa1cda8fdc2ff05ba0bda8fcc6d707be15b427f51e3a3c61fe28fbc1df03c21b22373c4f310a61b9c3b3c767118147d636d86290dc547ce36c91e4a3b7476c3fc51f191721d9646687ee8e9322ec3b2881106e51bb6369874906021bb28f7c6d30e8a1baa8f6d195006147ae3b4880ca3d306941ba51e78b6221344668878a3cb1bcc39647f18fe20dd43b28810a3c723643f651e185d2465e38291970fe1477e36586e6a3bb198c391484f917a213a101c0570405218646c8860a3b7236445b51d981ea0b428ebc6d30dd5475637f832906560b8412751d3a39a1b228e8c8bd0fe1473e16782c701a54736015802d0bb5472e0f282a9049d4726153824ca38f0a9412751c58ada199c1f5848ea38716c443dc8bb117a21ea8e0c6d50bee1c7427f51bf803e00b41fa51bd83b2075c8d451bb854e093a135c1d704d609328dcc065236f03cc0405175876245d28dac4b3076211c28d9caf1192618c464651b1a3623e142138f7ea3633e047c3842b1ef946be08f802b040946b615d91ab8f7e23143f1432d8dfe0ccc19651a98dfe0cb2401c8c51005469e19a8722a34b031406781c09f0310f42128f80a3470194078814b0105468600480050002127c2128403233f04b48cec82b2337229c3cf51998e0a22148cbc8bd119d46560ec81db0d91464e6a49191896a11c28c7c68f0d320a8c8c6c4bd01a5462e2b58494a3131b0c2865187893a132a8c2c0f100ca0544040486d918a21b28c1c56b0931072605f80c70389070e0e480c10385460636986eca2ff03340e2517d80ca03cc042517b898e45e64129177918a21028bac4b308d145ce383870b0b8945c669e85371a9145be0cb81bf03821d3c2db8722a2db1c141b988cb119a203a8b5c5590dee115432a91698a721c14430916791b223228b2c6cb0dca17ac8b1c8b911072334441516184c21c143ef88ad11a1457e2b58722a2bb1bdc2ac84550a7d456e372872b22b322dc8abc8d911ad45560848174a2a71b2c31a85210dd1454626d84dd0061453e36586e70d4a0b9a371c6cb0dc5) (q (ReplayFast.packedGroup 6 0x12942548ee91e22395630b868a9b3f367c8f18e549b3f4cd46cf92b52506064c705813d0332397c973817d00ba023c14980bd0f0623143b58e7100e611047334d9f806e4b8c6cf534580ba00ec21d8072a56b1bf495a534385363a329a0c0df01c6387a99cc371057d4a0e0cd8dd7264e06646e393351b7a1cb46df8293032636dc06f817d00ba023c05e878b10ea22a43c388b510521e0c462876b02ba1bac06780cd018e1bf499c92831bba19146e78471005e4cf4300821ca507033c066805d0df61a2c30b86011b9a376c2179282a673066c6eb93270332371c99a8dbd0e5a36fc14981931b6e037c0be805d011e02f43c5887511521e0c4628841019a031c99c8dbb03aa0874300933d1bba185c6ed8dcd1ba610bc99fc5ad09994cf6393867aa67711c40168178a67308bc6ed529b819a1bfc911820f2536383291bc05d252221d43e3820f002a001c91b529180ba1dcc3d09290a66f12bc90d533583321b04999c20b05f94cc670d91b51c314cbe02e813d02614cb6727930f1d154cae4538806979b05f402e86fd0dfe04f45e6524f817a493c0d75329a63e356a993c6fd094e12ac6e791b51b99478e8f18254a64b0a440e9808f0df61e243e280bd042e1804338868b24363c423abc01b017a1d5c3aa532390ea1f62718c6ff1c62496473a532185461a2a987c1d7261d207645a881c905f202c417531f8dfe09a4128531d88e60292951d2a301794c6e0eb81fea6331e1405e5317861a1d7605e875d02c945de05e84cd22ee1e0a98ac2a30d1d4b9e06f92e71c154b1637e86ff258a2f365e6812aa627484c1bb531181de0b42987c6ff04ca094a474c13911d14c2607f9301827a06a297ec14d060d4bee1868164a5f3017406b809300e64bde95d877aa5c303fc09552d3861a08f2956c6fb0dfe066491ec2a106d9478e01581789b33023c11e4d958d964bf2688c67f2409278e37e86ff053e0b44060817693c30adc1bb49cf867a0dca375c30125ce1baa4e4c29d04a91cb637f930c8dd70c0403586eb25c60552375c3010dfa1bfc39686eb028604f49708d90935b4b4c345472d860226b40cd872d06de1bf437d89e31392278468889cf1bad344637f83010dfa06a45e6c0f902f1278637e89c90df6278c71189cf8aea4c044e749ada44a0c023fdc8cd0ff506a602e80df030206a409589aba51a1eca4d2c8a70fad23a60a18db68e5b0c044fd89e111d226b4396837304562f344d2472d8dfa272437f89ab0df6278c38586f10e0e203c40a88cd102e1fec47083130d4a1cb42b885750b7e273a4f0c6eb028604f49718d908dd736dc09c8345a5c63662180d2c9068a365438586fd0d821bec38386bf0602019402580f3010a02040a7814b05ee478c1ab92f71c02143c20692fa8603347437591eb0dd60d146ca8d1113f61b0437d86ff1b660bdc17e82ff06020e246ef813d13c626ac4f089a505aa0ba43fb881711864bf41178de300ae075416581fe9bff212c405878091d31bec37f88e88dd737fc91e86eaa3c71bec37f86bf0542239e97f836c8dd71bac701477f8fb221d43bf47f99bc61f46077827305a11bae02e83451b2a27ec35a8707045e08a43758def1bc6379402b81d505e20c1c0ff8db31be204d40a6825704e609949568ddf1abe37a493f80df006a0a4c039876b118a1e643e8812b002a08fa1a2c9fb021a0d1409a8def05fe1fe40a88db31a3a37fc02f803711ce37c4977818d258a1e64462876b23c637ac07a829f05a248f403980d71abe09cc6f1822f1c0548f62218e02a3c708c470148e785e2494c98747f991ce37bc1a282ff0de21bec37f8a2d14ae2ac452182d5067a1fe2473cddf068a37bc17f89fb0de21bfc5168a5714860dc48f18df1043e0bc46f247ef81de09cc91e43458fde378c1a286fb0dfe239c68e8065009a020406180c114ae2ac4521836d067a37c2909c8bb1021239e4739311134946de1148e02979b1bc437d86ff13c626ac4d6833d23c51fbe47387ee91d3278c4d5833d1359239e086870b0d6a1afc28093088fdf0d144fd86fb0dfe2e1c5eb8b931bde0cf46f882f11bca088c701434593f637bc1808345134a2f543f78bcd1c050d161a28d1d13f6239c3f78de303e623a46f589d7845a380a474c06501e602049098aa48fdf0d1468e8def021a4be43f748e7868a34746f786f10dfe26ac4738de511d2378c8f183390fdd23a603289fb03e6087c4eb8deb242646da473c8e90dfe26ac47386fb13c60d1468e8def021a27ec1788db31be2063496283430f3e229c3eb87ef1bc607ac0f7823f1bd24c360ee82a504a91fbe3868707261a46148dc8396868b37bc180810d1a2227ec37d86ff2622278c4d588e9134a27841a288cd11724bf43158231045e08a44ed8deb1bc6379410c82cb261a07fa1a2c2d500ba34444fd86f10fde1fec1738313062e07ac0f78343068a08fc3ea88b51b661e749625311827236ca987cde5044a37aa986c10d0e161ad435f805b0a0a4c2e516930992fa044454353078dca4c1638288b9119a232a3e6c8ad0f994c0e35f850aa51f0304063928ea6031c2c38385c08dcf1b2c269851f0aae1b9a3b3c76710a54bfe0ce850ca5fb1b6437252fb8b8a1682431c8cd10c52f3635a86bd0e1218c42fc8bcca5f336541bf8ddf026e36ca97bc5710d7e143297ac2b10cda) (ReplayFast.packedGroup 6 0x2f49138787099222d4239882908da10141d18ef8a47f371406786fb019a1a2c300834503521cb402e842f080e49fc0be8829105622d445387870f3e02f41498de91b7e03fc09952399ce236fa913c6fd108a212c45a880b10521e3420280bd073a0e8c149919f88e23a02716d27f1bd237ec1498ddb8b5a45da6e2c1a9068a37146f882f11bdd371606786fb019a1a2c300817d1b8a3b3478181950852389c9138dda9b8b4b2406786fb019a1a2c300817d00ba10bc6e28e2d1c2a3b0c6e380ff080e209441588c5114e21043cf84cd025a168c09a8ea10712070a716c1a905e206547094af395e63b240ca8e229b8b10bc06786fb019a1a2c300817d00ba37140ce8dc7027a03fc716919f080938b60048e2c9b8b10bc06786fb019a1a2c300817d1b8a489e07f92269b8b06840d48345033e0bc46e2522da5762112913c05d027a04b48ce84069cab1bec72a445985260c3400b801902d611641214e31827a38c28dbc3ff0d7e065c289475f8ebe101a705c4a90dfa382c25791b6a43703fc0b251b7895a065c6c851aba36a3bda738c13d25c11d8e3b18eef094a3bea72fc7830179372e21484cc9b7736ec14c829b1cbd36ee73982971d9d36469498ef69033095c15d478b8c8a301a0d4ce7103520d140be80cd00ba1bfc6d98dbd1bae023472b93270f1636fc12a81d71b76088440c8ddd053236443e380e101ae4ca46e04d918c0e376a40cc1a9068a36cc7388dd7019e1bf437f80cd0f1636fc12a802f08e2373c29b8dbd03ae36ec11093271cae02340be805d0e161bec383868b0c0236443e382971b8e4aac6db8dd30b8216b458447c7a44e08423c5c1a91ce2375c9938dbd1cae0d146d9808d02fa033c066805d0df60a4440c8ddd0d1618048d582110f8e21d43c580bd1b23038c6e94819835236f41488e711bae4c9c1a28db3011a05f4066805d0dfa1bec40c8dcf0a6e191467887271b8e4aac6db80df017a1e1446387a71066118400b81669033395c1a28db3011a05f4067805d0dfa46d423684711b9a11cc0168023073a0eac3058dcb0076108c2028825104e20a446288c7116a20643aa87870796006c05e84e901fa037c6c88db71b8a053409051ab8452376a738c19d25dd395e06686ff0396074c12a8dbe9c171bf425484ad266108f68d582be835306a41a280cd135a2bcc11e8df12556377a579c197033a385211ec9ad047a06a40668af304523b349558e2695e703340d489ad1c161b0457982fc9c1f233445886b295e703fc11e81a9019a017438586fd0e124aac72b8e1b0a6e39c414582911c1e383498f8d631c3e125423b8af29ce3017407f817d25361f1c43a87a10265395e0be80cf019a1bf437f8471005e09540998e0d0f3e0a4491c92229c173b249558e22935b1b0419c82fc847b06a406686c11c164aac17e41a9935a06a411e923f260108f61a2817d0ce24c246f58def06fa08f2729c05d044200e403841a9935a04f41a28e53035237c2729c17d1ca626b409e80df052e48dc11481a9068a380a729c345135a04f46f281a981fe06a2727c30d068d38c607f808d1add38b61a28df101fe04f406f817d1b3f017403992690ed535be0b28d6ba4821ea24d6c36f027a037c1a2817d00ba08f46f2808d25c21e643cf88c5114e1ddc3b587890ff202f44d68e2d007201c41178e70979b024c6b549ad81be030402e89ad00e200cc01a8d6b0fde028c72b826d25b126b61a28de5011a0dbc06f80c1019a0ad472b87ef05a235ac12b88e9806a024a3fcc6c1256a39b43ebc19d05f908f609e80df068a05f4338823d1bd61f5c6f1930f1bd20a448db92368faf04f406f834502fa033c066805d0df608840e6923725220a6443a8e050f8e23a211ec17d0ce21fe409e80df00ba023497087990f3e2314453876b0f121f1411e8d6f135a00d411080708ce304f406f8225051648da11ec05d027a05f4970879f114e1f143cc88c50ed6037c06780cd0df608f43eb923700e20a6400380390ce223a610986010d151f5e1108229265919c6746930f1ca508f602e813d02fa4b843cf88a70fae1f143c4808d01be033c06080cd0df6074c14880bd042e1804168868b04ae08fc11e93250ce20c340ce8ece8ff304f406f817d019a01743fc808d25c21e643cf88c5114e1dac3c487c511d208941108229135a1f4472749ad82fa033c06686fb1c62074c14880bd042e4a54300868b1d3923a609e80df02fa033c066805d0df648dc038828b05220a6400380391c62084c98f86010d163a323fcc13d01be0d140be80cd0ff248dc14582911bd64c7c6f447f9868a033411282210ff237aa1a2c0cd0dfa1bfc0cd9335068a367c73643458336033c06686fb0e5a4b9c4748345095e1284255921b0d16185c77248e98dfa1afc0478091245a3a021a2c72d0326066c0cc817d00ba0d1473d8e0d01be26b447480bc935b1cb406780cd0df61afc14d89ad1d1923a694181930e5a2f347064345a506064c99d88e9027a0d1299dd33b250606640be80cf019a031c02e86fd0dfe05e4015802d01f211c4095879f114e1e2441580bd05260a5410e8ec11d9e180430b92971d7d4cee0c99340a5cf1cb49418193033606640be805d1d92388c74480df011e0a4c97380bd179b1e1c45a879d17994b9e0cd80cf0dfa1bfc971933b1ded4b8e06780cd0df6))) (q (ReplayFast.packedGroup 6 0xd160b184bb1dd210a4062849d01c60584046805d03120d147448293014f02f43c18785118a231c42087d3099211cc22a847508ee090476d8d8904ae029a1a2c05d0dfe1cb412a8e6d03ae0a5c1a28e4a82c7058c157828701a214dc37e875d26123b047618471073a38a23aec163055a0a8c14380d10a6e062c046805d0dfa1d746b591b508da11c4239839d07563a4c7338e951dca3b5411280e1095600ec21181a9835202f2749c18b011a017407184a11c5202f47688783086a39964628841099135ae02e8ef31d26399407184a103a60894937475d82c60aa40648537031635aa0b1c19f0e161bf43838709233e1d7437d919f02c614dc0cf86ff1d820db496491cf06fa49328cfc6bf1d5712ec2894dc5844227a20b1c19f0e161bf4383870902c612dc3aec46d08e200a4755416382c60a4c29b818b02c2023402e92931de603fc07184a10eb9058e29b818b011a1bf40b18dc5096e00a42384eab81a60eac8d584989c8308a494c4e0b80ba10a42034dc58a6e062c04681631e2235ae6b592be82c71bfc7798e8109421cb412a878b0396075c720416182c2058c6e28e0b055e486c7644e0b9bae067c37d86ff24363b241b6836f2602388c9248eb69b8b371404686fd1d5612dc238839d233e0a1c1578ec31c164c228cfc7091d561bf425b846d0e1611c41d58499005246da755cdc50a6e058c0cf86fb0dfe4a4c76082af06da0dbc9808e1b24923aaa6e2c5370dfa1bfc1868dc5004e00a406480cb04aa467a91cceff011a127491c8e8905224a2291cceff093a114c046870b0e1249cc74c931f1b12125423b89eea437023437f830d1d121cb41548f1104aa39b477b81cb03ae0a5c725822100723bfc02e86fb01c612743e380bd0c021e1434588c709761d5496a8ee8a36f067c38380d3235703bc34c4dc58a6e058404686ff061a3714973872d055209540e581d71c823c4637f82a904aa00bc37e84b708e1390602e86fb1dc23bcc7328e410976038c250829704421a2c30087c69b8b0c340b08d6b9ad612ac29b808d033e1c2c37e87090f1612dc2368471005e0e741d584991b8a03b471480d31e070aa4741478b80ba1bfc7408ef30e5a0aa4071878a9ceb18743454d6b895614dc046819f0e161bf438486ff1ad612dc2368471005e0e741d584991b8a38a47418e3185520952714c08d1c17038c21492549b8b1bfc143828d01a609540778e749ad7017437f8e1b1d023bcc06f872d05521e2e12a84291cca075c14b8e41068b02f4110803903531e1c95d8074833f0d140cf80e31bf6067c07181a9019e033437e86ff1ad606540cb8dc52562382c6e38e291c623b2477b8f11061a1e2a718ce291c16067c0718dc5256235ac0ca86fd0df61bfc7188c0718163c0c39392dc9e0706a406680cf033e038c6e28dc71e0938c66b58195033e038c714830d1d8538a60d4819f01c61cb47414e0b9b8a067c07192b11de635ac29b819f01c6065c77f4dc79caa3b926e2d1b71ad74d040cfc1a9068a033c06686fd1b8a067c6fb91b51caa49a20cfcdc5068a06a4396927f02fa033c066805d1c16067c0ca81971d9e46ac05e8785118e1e9c0b38dc725b1067e7058dc5068a06a4396927f02fa033c066805d0dfa1bec37f819f033a3b3c7818d6b236a486c6e387a7118e1e1405e929b25d60c346058c071c6219cc7144dc782ce05a407f830d1b8d486e06680cf035237140ce8ecf068a1cb493f817d00ba4b8c91c80bc9e07033406781a9033e39546b5478d8f1a02f2705cdc5068a06a4396927f02fa033c066805d0dfa382c0ca819726123b3c97391ab061a02f43c28789118e229c3d388071e064a048da921b2527375c29b8dcea5031cb4973830d1dde4a547744f03868a06a4396927f019a033c6e28e0b032a3b3c0be805d032e46ac05e8783118a210437e8e551dda3ba477284410a6e13249498ee09c1737140d4817d019e033437e819f033a3b3c9408f031ad646d472a92eb061a4a6c7188e0aa53737742548dce9c6301747184d6b833a37141a281a90e5a49fc0be805d1c32373497d80ff027a35aa781c72d1cfe39549714ecf9e060a4c14a8ebf1caa3b3a781c72d1cf639fc72a8f02a503067c0ce8dc5068a06a4396927f02fa033c066805d0dfa02f43c288c70f4e1f4c97d91b51caa48e494d8165002a03fc12192811bb94a6e0cf92390f0e22d43ce819d02fa058c186929b1c2948e63c388b50f3a06a439692391c194bee6e68e7f1d7e03fc97d4e0b9c1638a2971d2bf09523a3295acf032569067e90281a9068a067c1788dc5019e033472a8ea6a357033c06686fd264e4cdc77492e323554c9e72a8ee909423b9290cc6fd24314c2637e8ebf1d9246d429b8ec0a5cf4afc29b8e88a5bb191476052d981fe36fa95ace7b052a3b3a94dd2831b8d4a56393834aa52711cc236528380ba04f40964d7f819e030437e846d014a35fc29b8d88a4d306a439683450dd71bac920d2dd1c0948fe3228460a4730d140d4872d1bd205f402e92389e070a4c9a14dc5a40a0ffc96481a90e5a0d14067806b0e161ad437e86bd0e121bfc6e284ab094a127c77f8e831bf63c0c779819d085e11b42388ec307560c3422585f71daa12645f385e50fde39126e2c0cf0df60334345860103520d14396927f02fa017437e8dc5247e3a2c78182930852) (q (ReplayFast.packedGroup 6 0x38405780a700ba23a47798e951b060e8c7368e83061a19143ae88c7104e100c37f806d15bd1d763d387d31b7511661ff86bd0dfe3044733412d814e067c37e86fb025a12d42d088190eba11646b792c888b31bf405384b508e20eac8da8ed10df6067c2d085a3005211b42398e631b9e116474892b1044a00ec02e843500ea1dbc45a8845099d373e37e91b508a648642518ee48ebb206437e80a70df6067c09684b50b421d743838709095a127c7828dcf1ade1a626e7c6fd096a11c41d58029033e11646e74e55885a108c76c4dcf852601747338e951daa089401d842300ea1dac46287bf2445206637e80a70df6067c09684b50b42168c23883ab073a11b423991b50eba0a4c0c4808d00ba02f43c18787118a22d4420882910323b449588d7b886a131a6b7c6fd08e20eac014846d0e120a7c06980ef2305206602e88190806108c76a412d8eba0c340c4808d00ba04b46e78ef501fe05046b74bcd855a3952096c12d1d5e126c254849d135a3c141568dc688b31af437d82a30d16359c30e412d8eba0a4c0c4808d00ba02f43c28787118e22d43d387d30f3a11646dd8dcf01fe04b40a08ef488b311643ae8293011a062402e80bd0f0e22d43ce8783118a21040538bcd1cc239ac6bd8dcb1b9d39ae37e86fb033e16842d18e4b2591398602e8ddd01fe04b40a08f0c9c970a7c6e38e55099a11047764d7b8dfa029c37d819f179a16842d1875d052602340c4805d017a1e1c45a879d0f0a231c3e98783118a21041868d7b03a6090c22a8dcb230e374a6e5c189011a39c25e6c4b9097a3bba22cc75d052602340c4805d017a1e1c45a88290f0a231c3e987a7061a11646dd8dcb179a100a6e5c4291de52f363d3808d179936ee1868293031202343228e4a979b005c0b244598e0e1c2434c875d052602340c4805d017a1e0c4628841014e067c37e86fb1b760a7c22c8efb097a168477985a31b9511663ae8293011a062402e80bd0f0e22d44148785118e1f4c3d380a708b220645e64dbb87fe029c35e86fb1b763bec25e8dc1854639d26ddc75d052602340c4805d017a1e1c45a88290f0a231c3e987a7014e116440c8bcd05463c125e6c05d0df623a420486010d163c12474c4bd1e09206602e88e88ebb0624053808d1032114c3ae8bcd1e2236ec90c84a3256136ee256849f1e092f3622992bf093e3a0a3aec6fd096a11c41d5839d005e46d419c805d0dfe37043968f1104aa36ec14e80bd0f061e1c46288b50ed620a43ae8e61179a398a730c05d08061024211860b1cc1370637e86fb033e12d42d085a308e20eac1ce846d08e6114c95f8e7d1b82108c41288c51082131c74148199d1a206425184a91de52066746829b0312023402e80bd0f0e22d43ce88190e5a36fc07f812d02823a1a6e0c05d1d0623a6214840290333a3414d81891d3223a40c4829b011a017405e8787116a1e7440c8d7b80ba36f407f812d028239aa40cc29b00ba02f43c388b50f3a1e0c46287e30dfe37041128d7b1032094a6bdc787116a1f0c02e8d7a9b83017474b8dc1028204c25e6c787116a1f0c3c188c50fc60a6c02e86ff1d2208945e6825704a635ee0e5820e979b0a6c15d48e9811a017405e80a7033e1bfc14e930f1cda094412a8257004e072c4748bcd1acf1c2c37e86fb0e0e12e474985a0979b1e0c4628777011a38f46bd8039012523a6046805d017a1e0c462877711d200e45e6805d0c1608843e348e98f0623143bb808d11d2359a74cc29b011a06247534e8d814e3a6477d8e8d093a3c12746ce8d0e5a0ce46dd8189011a39c46ee4e99831202340cf86fd0df612f42d085a31d321cb41568e551cfe3b7c74e8e8b104a10bc4628841099a3a0a76fceaf1dc23b6e24e8ee49d5f129424f8ef29d33067c74c92c89d4f39c46df4e9d8df612f402e878b07461024201860108523c0c3454e998dfa1bec25e85a10e161af438382a30d1618740348e938b8a39ce07a80d29ce303fc9434c118c42182c6084e6d853a4c7a725c2431c8300540b24e299d86388e1788eae9b8b037c07080e31d863a549298e1e9b130df4753475d80ba39cc7778e9d1dbe089401d842300e9058e01a809682bf0a7c34a40a7a40a1bf40b180a7236a12dc23684711dd211cc1ce83ab1db600ec2118eff011a0174071849f02be0a1c15182ad055e3a647368ec9044a06240d4415f893e038c37d868b0c0213248bc8344814f058c77b808d00ba3bfc071849d014e0a1c15182ad055e0aa474c8e6d1d923a2411281892511029e0b18eff014e057c74492850eb908f6112823c8ebb1bec345860102c63bdc24e80e3011a01746b58ec90eba05847748e551cda3c3c14881d304521f1a0b0c49d00ba0e8c0b04d6b8df61a2c300849d01c6023402e8293017a1e143c388c7116a1e9c3e988290f8611641a28ee91caa39b47208f0e868b01740b0c4290809057e0b181610dfe1cb412a8e6d03ae371472540a782c63bdc77f80c509763ba41d18429068a3b240af8e89250a029a11ec23d2445029e37f819f0df60db421481631dee038c0b0808d00ba029c1448e9906fa3ada053c49d014d1d7677b849d01c6023402e8829105622d445387870f3e02f41448e9924a6388c738929282bf1bfc77f80e3011a017439682551cda072c0eb8e4b044200e403a876b118a1d4400d815f2471) (ReplayFast.packedGroup 6 0x10123d3c2570f4d360e72282731b0524de5e6805f00c637323d3c30d0526249c0c480bd0f0a231c3d387d31c824b4a490c9270e5a38347328e82900f4bbc5e689270e5a49fc37d829f1c9612f434586010312398c38686b50d7a1c1c384836f072a0b2c71685f91cce0c344908807126e39ae71e8e1f01ba358a71ec0e701b2360a49bc0f324f5249e2528eda92431bfc0318921126e249c0f88e3c900f0a4c0c480bd0f12229c4038e4e9ccf2f343968e0d1d063b7c732ce8b1cfe039c21380630746101441288c5108213342d78e869cc701b4696819f1a8234ec6a68293093a018c1d18427253d395605e8789114e21c42be4e4ba40a4bbc9818bcd89762f32716c04d05fe46e2711c2a90d15386e032804d0109352625c8620868701b469692db06863522709c70d0e121bfc92d82509bbb1e2405e4dc1809a46126b6c4771bf535ae05e8787116a1f0c10b479580920304063870b0e121e52006c47700191e563ca80a499bf1044042412d8e0e1c2c2e086fd1d0638346b692e71d1216b409647bfa546025a3cac48f088a02123add24106011bae07980d285733bcc0738e1a847b3b0c0738e14833f01b469080e71a8101b666f823d1ad6337c3df8cdf00d905a6453879480db399c3ad80ab016e08f4036819f00ba1bec37f8de51bd608940b48209054e095412b836d03960ae20b4c06d0eb602ac05b823d033e1bec37f86eb02d237a23adc19f244a08f46b58cdf0eb61efe733806d1bca37ac14587bf24091d6e0cf9225047a1d6c6b5c2f100da37ba3adcd6b0eb5364673192ac8eb7067c3ad92250dfe08f40cf86fb050e0db40368de5051647ac6f5475b99be399c0368deb1bf237943ad849d1bf51d6e112806d1bf2024411e805d017a49cc3c3875b1bd135be02e8d6f0179362624d84a5179a3afa6b7c05d24851efe37e91b500da067c02e84b71e2236ec01683ab240e37d46f58df71bca37a401d842301c2089403a876b118a1efc6c49298935b26b46ee423d847a4b2266fc19f24491bae03686ea93c7023c943423d847a48124d6c6451b7d08f6036819f1ade01b40cf8cdf1ce208f4977806d033e019c5e68c11239e37dc16689e2847b35ac1ff849f085220644d6806d047a1cb40338d6b033e017460891cf01ea0b344f18e011c5a377a6c4c6091c0535be9128df09ad701b40cf80e319bf48946fd493581f24a1a474d2570ed508f60c681911bad029e05e8e650f0501b605380e101c63a5403680a701be384a036c19f00da029c07080d701c608f437e86bd0df61bfc74a8ec31e0a23a41868343180e302c77f86450cde3bcc60291b5096a35ac310423d814e038c06b80e101aa01b40cf86fd0dfe3a5476188e905460c3449a8e7101a505a6157836d06de017411e40a7a592067c733829f014e126c0b48cdf02d2126c25284ab1ad71bf437d8eff1de635bc2d0416989361bf437d849f094612746c892190b422f346b78ee0814f029c0b481891b82395266fcdc724090d0e37e86fb0dfe0c343938c0a82d3029c7338e23014e399c396806d00ba023476181691d05029e733829f00ce067c73a80a71ce63952053ce751cce029c19c8d89014e399c73a8343240a0bc44d68eb686870ffc35f85710a25029e73a8e67053e023402e80a71d9e02f43c188c510820d0c9028bcd1cd63ba21a1c08d00ba39d4733829f014e3b3c05e8783118a21049028e751cce0a7c033819f179a392c2d68e731c31029e73a80a7240a10a41ff8e67053e1cb44d683431d9126b6214819f00ba1bf437d85a10b4626b21a1c06d00d61bf437f8e891ad60c347488ef6814f48142148e751cce0a7c396806700da02340cf805d014e0d0c7398e14868715c41a18dda814f399c14f8e750df61a2c300872d00ce067c739842907fe01b4046805d00d61bf437f8e8d19be383405e830d014e3a465f1846d08e20f4c2254e8da44e4cfa73ec4bd0a2539d6738920482d30c3414980bd0f0a231c3d3816886871c2c38381a10b5a17041a14e71897612f49814cdf9c2a0a4c70643438dfa1bec37f8c0119c6337c11d83431cf5029e3c388b510521e1446387a702c20d140538ec09ccf067c36086fb0dfe4bbc150836d1cc70df417c4e13833e1bec15086ff06da0df49298e129cc30a449114833918e20ca714c29d01a5364637e84a1093a36423c5c0f50f15373e02e80bd0f0623143b58075000e1f1a6e2c2cd01a52fa602a80a48f170e240df412d88ee325a053c18900da023400b83a302d60c343c5406d80da3714036812d17d2029c6c4d205033e1bec38387090dfe0ab45e68ebf06da362434c40a7a40a029c09692c9033e206415180691acd2fa65f492c8935b0ab44d64be980da2fa46e78e289cab05749634dcf97d20a7c0cf86fd014e1bec09685a10b4601742149205135b127c37d868b0c0226b26e0d2531d8536ee37e8470935b26b42034be987fe04b440c9204935b2094462845990821332096c0a7097a4812036c0a7033e04b406a80e101c63a540368459182226b222cc4b91dc901b609680d701c6360c0708e9511d20c3406a819f00d61bf435e86ff07fe01b4608881908b23c14310846d1cce122c3058e5508922fa2608c067053e034a036c0a7096a01b222cc3ff10323bcc782864508b123a66c18e6d1d05206635e86fb1b8101b609680e301ae)))) (q (q (ReplayFast.packedGroup 6 0x19404246ef8da61bba197c6ff065d0cae37f832a864f1bfc19345518dfa1542006c45300191e96026917c8f3f01b46a2479d80da34f23ccc06d1a751e560368d2e8f1301b4692478780da34823c2c06d1a391e0e0368d4c8edf1d043914763811a03f40b246f18ede22d43f382be8d6b22b43ef45338e9616ea240c33504f911fe335827c88c3095c96f43a78312018497043a580a2047a1ccd28d10090e464d287aa86034a44120c8751011067e14b80610312393c0cf922284130a5c0c4830d24460d2c0cfc7c3116a2012096c3990e2a0e42006c23d0d823644360800d05f1020602691b8801b08f492982a101220ce437e86f10df61bfc1be836d258e031c060819d074a0034180819f261e39b4104875b04ae008409680810f060c0c5498ab1155e29e429b85331afe1204954419f801a1bfc11e82a10df60df41b680c1018e1c2c36086bd0e121afc0cf8241009248ac3e88085029e079c0858031014a0f4c24742418dfe08f415086fb06fa0db406082d10602067415883390e1a1c2c35a86fd0de21c2435f8283009a46e43c18303029e2abc28086cb150e295c5498a790aae35fc240916c833f003411e86ff05421bec1be836d033a01b496d86fd152500361d2823d0dfe0a8437d837d06da067406080c724a64b1c1208091067200349878e6d04121d6c12b8021025a1e0c0408135029e4b143cc879d118a22d43bb87a9033e377c9308af2833f095c04883a71abe35b40cf43a7812203fc0b38d7f08aa067e06c8098825b01b468e8d2125b6349468a80ff007e036404981670eee02f646287a4801b08f437f82a10df60df41b680cf0182031c92992c7033e003405e823b240a1d8c3458cdf103102f611e86ff05421bec1be836d033a033c929870b0e1237a4902881907fe118424a812c801b1bfc11e82a10df60df41b680c124a64b1c0cf82d1074a0674067809106720e9c902881908c239ac05e8ddf15e6387c6b180ff094e14dc00644618dfe08f415086fb06fa1e541b640bd819e4b1c120870d0e120a0c71e804d237204d40a792c50f3e229c3c493250ff202f21d3c70b0dfa1c1c6f48e0d1d1214dc2df8e870b562a320cfc06d1a5234b41488645033e353a1d2c23d0dfe0a8437d837d06da067406780c124a64b1c12082b101220ce437e86f11b7a36cc6db8d0f1cae375c94984a705a2095c23f8dbf0f0a0a44617823f19e2301c3ea87d9061e0dcc45a8875101e1f0c41c88cd042e118445886dd074a0e9c359447f847a1bfc15086fb06fa0db40ce8db32526343c15883390dfa1bc47368d5b0f06293c538848108fe45b23c2c0910df636fc4d682910d16374c30080e71ad51e0e3858709092904ae07d813702551d7e01683fa8eb71bfc4e4449780da34ca11ec23d06871afc912819b0a19090602f80611b79067e048806100da1bfc1518d41033e127405e8787116a1f0c12082170396074c12a8d2c84830a8c03686fb0c021a2c25d8d4d0c1234ea11ed2ef0e5a08f46fc875b179a37dc03184a5074609041a18deb1be237bc0368d1d01e21cb46f4829324fe019c0a88dc10102378c0198049009e09646af8df51b66036c23e818d0f7d0d0e396927f1be2377c0c18bcd1bee018c6f482931bd6039405e8787116a20a41b887070e1a0e5c15680670686075493a821c868737ac3968de90e1a1c246f1827d04b2275c55b4241847a37e4977872d0eb62f346fb83a3094a0ab46f88de9052601b468e927f00ce03cc6fd8e03084e09046ef8827009202040a88dee8483018c37d818301ce02f43c18787118a22d44208829080a180434584bd267e380211ec2411d420904977823d06863a3c0368d3501e21cb473d8ec100ce1c34385870902a237040408e3704fa012402782591aea125c75e434380da34d4078872d00ce1c34384880706860a0c024808102a23a82120c2412591125e24b847d1411090611e92ef0e5a019c38686c10e1203d449392b50fa60904403834305060124040875d82a20bda1a1c0f5053e24dc1684241861a0a7c0c4872d24fe019c0368d3d1a9e0d0c0cb875d1ace231c69d878511460e8c3af806d1a82037468a8d4f0c8a12a407a829f00ce1f6c1688257048219dc3ec860110ea087441c8021263a11723e9c23d01ea4bbc396806700da34b441280490fa52096977823d00da1cb4696880701ea0a7c386870912762092403cdc1100d24ee977872d047a0e2473c49378712201a493d2ef179a248635f850e904f03d414f872d0e1a1c2440383891b82209614182d0900f1b0417b47db80da0e2469947d38102054473c47a783aa08123b1c70b0dfa1c2437f8049009e125c51d8a4308aa28da11ed2c9047a48123afc6ff0ec602f4031893b0c8a3bba15cc4110a1d08f672592ef053e1bec25e8bcd0d16180415c8ec11c2a3624761823d1d7e3b3403183a3084e101441288c5108213342d78ec685734bbc14f86fb1c9612f43458601179a1cb493f81890f4e3a0477982b91dc23be41498063093e109c3af47a783124bbc14f86fb1c9612f43458601179a1cb493f8e6301e6249c40382d104ae248414989370f4e1f6c70f8e191c4e03741d184271ac610143e888271c12231c0e787d325a51f6e1498257179a249c079829f0df61a2c300806701ce036471e8dc71b0601241d181cf010a4b4c20d87db105e) (q (ReplayFast.packedGroup 6 0x34a76dd21306e93b6643a88049dab1c1434f91de9da34c143714ecf85aa0c5a766c1d7049d3b26048808f1d7d3b1e45d88969d874c148ef4ec19176477a75fc5cb0c993af6269853e9d6f0184416929d245e4a8400882109d5f024425488309d4f03b40694ea1803e07fa74ec71f0e42123a74cc5670a9d3a5e23684710756460a74ac05704093a4e20288e991d201d2451c05f114646740994e91807a017c06c809302561dde93e87769d1f0a341b883469d1b1b541024e8b80760384118843b00e93a2601d8423080a3a1e47480729d0701240524e81804a05d273fc5931cf7137c2a44e798a8a45522e1c6050ced16f62e187130b791ec604987b1035539d60c692b89ce7137c2b185810a9139c60808e6d832605ca735c0dd0082121404b4e6782e605dc08485488fcb09643f24e658c221b22731c5db0d91398607a81be9cbf08843ec4e57876a0ecc3644e4f811e0a4c98b43a7874e48ec107438f875e0fd21c3c38f070e1c8a725c4d709fd39168f783069c831a0c39a4e3d854203d41c082d09c6f07347298e2da466083a713c4a110610e0e1c187229c3f1d042c587389c334bdc04a4e15887e01cc3ba8839099938360798d4f8096353a704c29103a6023c9384e03a51a04c2700c5550ff137ee15182d09beb1d0c39b4df18ada1c8a6f7c30d031205926f5c2db23510d461a880d29bc706746d947bd839e08fc3de81f89bbf135c8fc4dd78b5e131a6e9c39f0805373602d83f49b97180420c4dc7835602543d8c7790f6136fe1d783f89b7b084400c84049b6f0a2c30386769b670abc8c64d918f261dea6c4d23b0429360e16a83109aff121404a4d7b8ada14026bac5af035509e613c82770e452f365e6876a9adb0ea41fa4d6b840e359e01783f69ac71c7c38a8698935726ac95c4d5f8516181c8d682109ab713bc08b4d4f829e49926a6c9270f1d35163ea818701fe231a6a0c7eb057d34f618791669a770c240b24d35a32a081a699d2bb00e934be25d8d2d87521062694c187126d349602692649a430e7c2024d1d8b92459268ac2af04ff12ec069427b84fe1c7c13d4731855e1cc41b64d0f9082131a66fd1990bdd30be4308538979b49f44484af387520fe255bd28d25711f9614481cf0fca08fa1d7c3af075a1b224ebc18b1061272603889ada46a1f4a4d2c7410b161cd249dc071126f1dac493d27d25711ef63de87d491b303c446ac14b11a7012c93248d1901221dc2d848cf8f8a466c09948cda57a1f62465c13d0fa5231e9468132918b03fc09948bd895e4cf23e3c0610f8d22d637992088ea7018c3a948b3830249e2104c061041122c604792d2915f038c6bd48ad89424cfa455c28d267122a6048923e914f0a5c6e548a3894e4a5a450c6f32551227e04592f8913b01a490148998de6456a449c057235d04ae0c0812a912306049414671830219c21a2c49f0689058e0458162911f015c0ff488b8de64842443c43f1f01221637e919290ff01b48b8407580ba01d2038c05d00e101de02e807680e70174039407980ba01e2327c6f50c9d192e37a864a8c9b1bd432646498dea1922323c6f50c8d14f637b853c8a731bdc29c45ed8d9a17b22f7c6cd0bdd05960468164841f018410740978116025a04dc08b013508fe047823e82cf02340b3416b811a05aa202c0630809024e045809288bb024422e440380c6100a204c0630811101e031840684270184109421780c2085a108c0610421085603082148267017c099412f80be04ba098c05f0261116e048845a88bf024422f40958116025204cc08b01310ba636882e885d71b4417544f58d9e13d227cc6cf09f113de36784f689e71b3c27942e78da20b9a121c08f04851b9636586e48e531bcc39443118df20c4229fc6f70a7d14ee37b853a862f1be418b43158df20c52189c6f906251ba636586e889e31b3c278472b8de61caa397c6f30e5d17c636685f08bd31b342f445eb8d9a17aa43ec8bd1109201e46688068fbb23343ee4759916a1d6242dc8b510b51ef645a87bc8f2722d43c94831918a397a3a8c8c50ea1205e4628830902b205c40a4801902e20023fbc8170fed1f8640b87e08f9f205c3e7487790fe21f2434c87f10d1214e43f8852907b21fc41e4875915a2262438c8ad111520ee456883a90d722b444347df91b21f7a258c8d90961202e46c88928cbf202c32f45619016158242fc80b1155217640588909097202c43b483f9016217a41cc80b1095208e40588228fb721d43ed482990ea22a2413c875111d209645388709037229c42e47b5914e1ed23aac8c70ea92066463881a8f77231c3dd470591aa1c12404c8d30e09201e4658704900b234438247f9919e1c12359c8b30d651f7e45786b28cbf228432f47db913e197a3b0c89d0cbd15864358560896320fc258401b8ec2006a3acc75900351d563aa801a8ea31d4400d47d980c239823e9c0ff00be49b23b1c17f0ec51f0e075804924c91efe36892ec8f571bec8fe45f98daa17e210ec06704391cee37d873a8e6f1bec39b43298dfe0ca239ac6fb0e691ce637d87388a031b5c280454b8dfa152a2a6c6fd0a99153e37e854e8a931bf42a4441980d21062041c0650105022603280888bef1b542fb45ff8daa17fa2fdc6d50bf517f636a85fc8a0f1b5c28345038dae140a27fc6d709fd141636b8504810b) (ReplayFast.packedGroup 6 0x144a9fec7f705d54fee37291f105d14fe60708225051620c4922876b000a01c29fbc06900ca4fd48d893f7084a3e1a9fac42d27e94fde034806523623e2a9fac429085e45129f9c1d30f8d4fc60348f1ea54b0a449524e37844238da9f7c8d71b294fb610f93a8a7d7135c90c53dd827e06040d7479d8052007436b86d507f10036006879ca66b155c99a5343a6864bc29d9c029003a0fe433383f49e3b4ee49ee8f1ca02315b47254f238d4a0ba278fcf1f087e110489e4f1fa272110c89d4f1d9e3e01a403290111e39238e0aa88e29e3f3c7c21493b28e8f1d1c8eb4f1f80ca3c8c78f53e990564a748cd92a1001e4ae29f3c5cb0ca617aa9f2c5d10bf13d96361850e9eaf3d947ab53e3852e48da9bac74d26e94f863b282eaa0234044221900ea7bf15b478753dd804a007409343fd8daa0ff29edc13d1fb94f6626b918d8ada46329ebc6d90e514f5614b9240a7a70cf48f953d1830e491a740c0c71d014f3e45c93cd8eca0b9a9e5c1f30f7d364604a8d91022d3c8e03480651e46109c78e4e938032001c74953c98e660bf29e3c47307f54f1633085f6a78720643b6534f8cb64d3a45ac55511694f0633487229d130e7c74453bf80d2143a9ded34105cd4eee06580c700d24ed42d053b980d24ede26b850ea76b137c28748cf919e085a7b2c21f1ec94ece21790189e83089c7a053b18e7a475a9bdc331072d425e9bd88e29e8b425c1148f44a13f0894110909ea75f08847c353ad8ba2187298fc71b263d4eae3b8882b0852100c00480729d1f060c74753a985161f1a3a9c75304214e9e12a824f274b0b6c9d1c33306514e861cf841f08054e7e0e6829904214e762638d339a6621129cdc04901d6020a41ac81d10694e6625d84189c831cfc7205323818a030c399868a8f5b122c3bfc3ab08d11df6186825b0efa059400280150efd1df63d6927726461df4458800701254e5e29b816aa52b064414d92948eff0a243bf48c5830e23129cac0ed01454e4e27083b90d914e46010811ea71f151c8ba469780b2113c1fb46938d261c4434b538d831a04ca9c5c56708ca39fa9c4c0eb01093b6e76d86e8a70f12dc1dc846aa70b162c3a085baa707201443a8646a70321d4433537f90161fb2913c331244d4df6514897902222a0a9bdc8ef022223fa9bcc06701a54dde45c88830bd14dd637f83310e454dce33e8734a6e31b6c371536f89ae1b228d3c74f234d4db60258086a6d70f1c9b4c5cb0bd14cb635186a526594c961ac9324a6cf137c2a492090a254d960ca926ca6c71b6437151ad878e46b29b0c5d10bed4d7e2aa85750a714d761eb83e900611d7e00f875ea32f1b448cb535ba16e431432290cea6b317449abc4110c394d563fc91d105cd4d4e8728fcb04b643c29a8c3390e6d4d3e0f885f0a6631954998534d8d8617e29a5c1bb07351ace359885309e14d2645c876525e14d1e17493438fee230c8ef534190d61fca99fc5691e1d465e8cb87bea67b22e43b287bea677172c2f5533988aa191a99bc519266b134c27953318b9608e422a864ca65b13cc994c2e9264f1fdc42a53258e861ce298fce8d05054c76402886b0bd14c5e43a8648a61f17443644ed99db21922984c4df0b2a1542981c58b0b7d4c0616a91e0a5f715d429d52f989be153a97bc03500e64bdc0b151eba3d613c2979c2a503ba0872977c43b045e17945744937926e4d12976c29f25bd4bae57f8af1078a2b92905c6f30cae19bc90552e783c6079436452e38d9207948d452e1811e0a2497952df83aa087296ec0f507120b4296dc60b080d4b66235847125ab159c77452d38122129c41852c784624332962c14102614afe2d4857ea56b4ad42d485af210d4ad689785ad21094ac60cc832302e54ab636e872aa55303d4951c19501a54a7e07a929b832e034a94cc29d04ca4a5e0eb824c9a4b03c46925293809a020a46bc8d7116d4a2e8b186e4a513172c2f7528588ee11d47d24e879d0e100a941cfad02823e4a940c0690a2149fe25d8734a4f703b47d548e991d2101a3f2c6450fc949e601a847701291dfe12d877ea4eb015c092477f81261dfc6cc527385420b42938c8771011356e0228d5aa4df191433c526d854e034a934c0fb01fe3e52922c05f2489498607d8ab7830e2adc3d48164a4b7016c01852558e821cd2926c5d70d91492625686050809490e06880c5043a0084042520989664822920c181251604c291fc323239148e63248339246708dc193522ba3a22042913c34d05b60c9a912c1bb0ad21712911c5c90bd5486e2b48722a43315a427f4129820205ca091c129003e048a908c4d909fd48261d88418a40f21f444b52038cc21a621fec6610e450fce1f9802307f91d163a28722a3fb015424583ab07e947ae4298808a36f15d42aa85b2a35f159426c85009d93194c76451ad909a220c2f486ad09e1467e26c8504a3270cf418a518d87d614128c3c3e522f3135c281517181ea16ec0cb918ea2b71d2c2e25155900a21d43264f818d8617e42fb805b075a0fd2787c4d70a013c361f585fc9df33be42794f0586720ca2781c5d500613bfe38f87150d1d3bee2ba853c9df3214c46091de9def1b648ef4ef5854e0db2777ceef05d13bce2ea85d300613bbe35291de9ddb13642a44ee989be152a772c2c51b893b8619987229d7b155c75e4edf8d0a))) (q (ReplayFast.packedGroup 6 0x1b9a75fc6531d7d52461838e32a9130ee423854819dca1a52a1bc6f50b9e1b6c7079480a6031be43689300a3b70cf46ca91db1b054e0697891f11b291a7625b82a929111a6ea1b869b0d3a19349c0853ea86f23248aa8861286d523e238948d87720eac2fb548b83ca075c2fc548984aa00bc238544fa89e2372a43c4e30061521628b851b18dd520e1f0936089e7477c45c8765109a13ca9e7d3cf0dd151163799444a90322e4372547f91721ba2791c8070ff222e48e88f230dc951f625b939308e151ee1b082f6a8f34994224547782222602a3ac5cf22a951ce389868ea8e3138c3645327a64e13da78fd3ff0c31221e78f88869117296452d888b14a951be2718512911719bc445546d8d86042aa35c4e3021551a62ba93eea8cf016c10254658cda1a3aa31d22b06ed518607480a68e8b1b4c3a2545f80460812a2ec74b0b81516e39f8738a8b31d34a2bc2cb0d3113e628b84f890f721ec37454559dca0a1246bc8d723bd514e2e7866f0c9d3be636c8ef8a8a30fbc0fe85fca89f22ec6ca544da3a20ba2a25c6cb0d9e2edaa24c19301a5511e16593eca88b201c45c8d94a483017c9205443822225da8aac6f522a95106379880711724d8aa1fc5150a2e29aaa1ec5150a2e31e247dc02911f54c9e99382ea928300a44a052b58d9a4ad2a1dc0c3018209540158172a8630404093542583260712a09c29d0d3150461548694a5630a9c9588199004a034a95ac6f50ca64ad2279c4f30d620ba295ac5cb22a944a637986d91d85420e98286e89fcf095415486929fc73f8c2d485af256a13bc7f34fe39fc644a42d59082970f1be437a8b86a02f145428b8ba097af1bcc37a8bd69fc713bc80b85ab1fc5269e28b8519134d4e76071939c8efb0a343be47b181b21ec2727c1891c9d046602281189d271984749540981c6504296cc4b725b13d463118f508637039418d4dc781b2371a98fc717263d4eae07193aaa767137c286539781d20afa95fc4a1257d228e0c788a28b8712b42e143a7852e0e9a6afc2271abd4dbe07a9424a6d7194ca09533781fa50221c5c03f07154c0e2ab9336a5b7062c9cb52a98ca64daa944c6d726dd49c625692da9aff03746bf4f1185424aa277dc74126052ade07f8ab69c0b155477d4df98e961a626fbc6630d3122c614988b0915b039c45648ab81ca22aa44fc035113d226636588989bd312749d94de5833649c218cc19b0631221632992888257017c095416381ae058a036c06d11091cb604686fd012237e48da8df7011e37a43968de51e22381435e9430a8571d0ca15426b854e09aa9b9c73f26e54e2602493889cf3066c73c54398c161d4aa1bc6ad0a7d3b3e046808f1d9d50d606180c5049e00bc2355433897a0aa406954318c161884488542f821a0baaa16c4d9243150ae1ac8736a853189c0f8865b244504662778118a84f00ac00f8204a84b0e240e24e938e3a198c78783f284273a4c10954238d8a1872a10c0e10ea5507e36382f8a83b48d403947539d261d4aa0dc4bd033a1ccc2d0541989be165428554178e821ce2a0ac057024d42162ab9084a8270f2494450858abe29c281dc5690a013f36842903b1d223f329fac0f50b7946c62e886189e3f3c7c8d848879e3e3e1c4438f8a9e3f4fd478f4ae387920f1c5714db380ca03ac6d95411887e16bc266540fa47604c2a06c1cd052e083a741c0eb1d05502e26c854aa80f066c09453f78d920ebc9f8c5d900614fb63a68694a7670e8423a845aa38f07748e35377a5ce0952940c047086617941e65271896a151c2d05247a48e49c450081f3142149c60f781f11451491e4f289f703ea279a8fec66505a13fd6011811e9f070a7c10e4f7b9fea3c6c0408fea9edf0a3407491769ec701540514f5d8382469c0df4f5b8cb217a27a8c6db0b924ddc3724f2f8b92188c37288b91106383c38085e89e53155c26984f09e3b1ca48ac91de9b8f00f46e34f15839a4fb2740c10d267d353693885b48633151c0ba426b863209aa4adc1ff0bf925360d5818101f626aa014d3f70051251e39f872291c71b1c17e479981f64ae22dcc18503550e360c792b880534fc4014431da35e0fd218dc25f01250c162b38494819701a400e80271d1a38ea014c06500d23c740148f66813700f406c8094805301a40328f7f00ca01a4794841b018e02fc014801d0276251c274851509de146c7b983f511c6026c2b581c503820c144ad409ba76601940348d390f32026c391838d039216e4940409b80ca01a479480fb00ce3d4406580c9018e00941c2940725721e6c3d092a7048248bc04d8f2f02e60c6c184831d1ede3d7414b834b03a6090c10b87250cde18043458f82813701940348f2901f64ae43cd8779005200741fa847300ce3d4405f808d01363c548fe80a31ef63df41378275093a3d8c7ad80e9248d026e01e926101360c2412b8336928f01940348f29027604344a3894d1e2a02fc00e80a527be23fa471c06500d23ca409d810d11c5253603280691e5203ec7408f2f030e3534a04494780d246bc288858123de251c290894ca81300f408b431b818e009418d540780ca01a479480c7004a06340c38f6f1e5e0c6e18d81729b2300f406c8d90a80b1b0c28254038ada141a7adc28b05223d6a1c5c25f012d0e0e1c58382a8031e3441c84ca8ecf1d9c37453ff8d86) (q (ReplayFast.packedGroup 6 0x143c25c85a0ab8f014409255c58bee570e02d81feab371bfcacd5159a3be456439555c18a46316a894c6cb225156fe25a846cab7b1384364532988a60eec24751e78786130c28a91e71e514c0e0889329260556ee9ae85f6ab730c0c37755b780b6483690683f4ab6b471cad9c2f1064d56c640388db0e5156be37986f51a1956b625a846aa9bf15c4a6f55ab8cda1cd2ad4c3bb2789567e341868eab1f104422754d3839e1d643ea8d98a61f075cacf52fb8a3e540a8e1c5d10bf5405e17f82f69dab104430c4cb58ae21ce264bc66127c9322633085f8975b325c644485189a6115428a83c3098613c4243883b10a12d768e191de969f2d3c32e865516b92d3e6488657169d2cc6a698bad1661322e010802f07e93226645855d0aaa3222645cc8b0ab232d2761c6d5261d310e621855d18a5338637a958e99473b543fb82e70d561a947614b6d89a64bea5a8cb6d0caa195c5a84b6d994619745b64c27984e18a43158ae48a3314644db4cc58a2e146c28f89b098e313c442a88530fee23048a74c2798ae18d458045198a3214746384c19998a148462e4bd38ab6155c67049c5938a309a5e4c6db17a52e8615b837293a327445d08bc90a2a2eda4e8c9d1202e14845cc49d1973a146c5d849c58a4230624dbc9d1136e14544e244f98ab613e2ad3d145211e16b48a555a5ab420c9aad1c5551971447629285211331420e3659082975b19745d6511b8aba15545d25081ab420ca283ed07d223616bc840507d8b5616a483e507fa0fe44642d6911cab430b841718030a3c31b448f04ed591863b52acfc29d049d47563a1835323aa0cacacec2a90e6d566e19391cb0d915666464886122b9251e36a8661128d565e1d5846aa473173c337923925595656aca86550cae2d5aacacb7b0cba32c2a4ac4d10d625252ac9c1ef05cd48ce16d9232a907199ca415495a92a1412ac8d19503fd563e37986f719e1563616d8363064d543637b950cab171bfc01882e127ed56262ae8a78ab0f0eac237544da89a1a7c3559346ab0b3654ac1d16511721abc9e655818d4a4ef2abfc71d09fd55f62b684feaaf707cc4fd5579821a3c3aa17d42f235d55de3328ee0aaeb19842ff5223a682488aab9caa50cb62852aa4c6ff2a9155c60fa81f3157d48462b29210aadf55bc2ac8555194955be670855d193955b62ba950eaad71764364556983ea07cc5625567953e155454a4ba7974e15645dd55658c622b42ab1c655144146ee8d491bb06515586513855514495136365944caabf1c74347555d8dae198c2b69374aab71b2c7615559898616c2aabc1f5157955562aa89f2aaa72a842aa8a96aaa3195c5b1554f949e1554528554d89ae142a768c6cb1da114ce2b48532aa9710f421b842b2241552616d9288aa8f18c44ff554580b20fdaa9fc6d92a7d550e06880c5096e53caa4fc4d90aca527aa26d4bb0ff21a94a2655418cc24d82a9fc6db155954f60f78b10aa7707c456655398ca6195c508553785b60d7c193553594f6157454f55339532157453a55319542157453e552f944e1574510552d8aca136446ec05b00ae1412432c57510ca23747028f05a3e60574782495b8cc2256aa95c2b722d954a665d85591929323632a86531919549e0fa94f8a88f1994a235521aa4229fa3a4c7490dc9549632a9228a6c7470c9b1552385b60cbaa90c55515014a2e329928b26d148a6a6a92292a1d547e32d8806aa3b46649b4551b8aae157c5d255098fee5422a8cc515078e13c2a8bc74b0d1d54562ab855f193d544e02d83f8aa231b6ca5d550f8cde1b74394550d89a647aaa85d3b3236a1442a84c6a505cd541e2ab855b151954162ab855b1775325e2ab855f0ab6325aa81c11109e55406015824ea9ff15ac2dd54fd8d8a1862a7dc66d0d2553e60f78afea9ef209c41654f583e62b1aa79c2d10d253b1e7638646a5cb172436d92e4978f145c5e34f038bfe17e41f78f02995332a41bb54f183e62aeaa77c1f1159153b633694dca62b4c5434c5321a6421a62a75c51714c553a616d82f8a3d71b3c8f554e78ab6289aa72c0ef0d25538e0918d9a972b10442854b9197222e52a70c62f2551537e39a866d0c8d530636d94c0a9bb0ac434954db8a2e52eaa6cd3fd0e09535e402887529a92d4e3298b5292b700bc011895aa9ab173c3378646a9a7195c32a8b26a9a30684a2e4ca985621a625b9c33105b60d341944b5596e6196c32c8b5496e72dcc32e8ca896a7195c32a8b52a827504c127495b87720eac4ad54cfa99e29bc2ae8a80a99f157c2ad8a72a99b014c05254cb9dca1a629b8c51709e54cb6311937089e74cb42794b918cde2e42a64c6550ca632aaa63c6550ca629d2a62c15d1dd1530e1a9945aa983188c3724f518cb23d42a5fc3630e7152f626f850aa9771b4476154758caa51d2a5cc3b1096611aaa5bc66f255952d6223804f089d37ae0ba8deaa967194c40354b186c20c9aa57c6f50b96194ca56d1990bd552ae1578694a7071bd42e58653270552a623894a7896e1a3a770c6ff1dc1529637d86c8a94718d43148b16a3e347c437454a18ada527e1f584fe9a9b1bcc6a64ec18236042a3fec7fd0db23b02a4ec6cb0d9a2f3aa4dc73d0e7124fe014893ea93306641b65497805a008c0925495821a0ba2373c6d90dcd524e2708030a6274c4c8ef46e78222) (ReplayFast.packedGroup 6 0x1f7aa4ac7650df20b543ef88070aa65252b37c66107ca4d82ae8c61724010c6e01e831aa757127c9d55397851e4e5a323c6530c8d548632995d0928f1bec4a35507aa0e5482a28c66b28a14da632993689e1b199c7864db3833a36ca1c5c0db07151cf639e966eac87158cb2156538cd2594a60ac6f318295276368949caceb46d411e48bd853622f2797c6cd1e5d4f5603093d4a7d31d3c912449380be4fa2248c4930e3a1242743c435007601ca448c13d275610a48cd8891002e001474353d1811a4f42a8fc04d23d9518ea3192f085931b34a8f42c385920b0c06956738ab21fe2b38c569270959be39a82af0e7159b63448736abd7473caf5959d8e3e1a52a57c05907e9521639b82a92b3a0cac990c10702e93b7e3418edea0df163c720435d85464a7a1adc35d06b6034a81ad4af2c3140b6990868e9fdb1604a428c590a4233027b5cffb1ed604e481a4fbda0de3fb47de8e91205959ae0278086acd3482424756678a1e586c2865665a86e51c2b31c50d2cc31b1c17b565f882e19fc30c511b8d021a4a5d3d11b174d59762e983dd0bed1df606d877cacb717fc2fc85d307e954362ab950ca4a7494c11e56598d8a0bdab2bd2630ed942c626984f6a15b06741b64c439886156c2af8c46a14b429485690b0ac9b59341405655a2a2427ab29c5d503f617e2b28d30d2c9a186ab27d48b04a9593634082549fcf4a647f3564b8baa3222b24c283050a0b1412a564783fe075417c564584720982b21c5811dd159068518fcb04ba43929bfc2392b824dfc32452cb85aa4b2ab1fce8125e158f61f58498982b1be437a8c1497171be45c54c0187ba136c2824bf3ac7a30042ac8bf297eb197432b8bf4ac7b15542ae8bf0ac7709646c1512f846e360a888c33d2221445e8979116ac7345343495637833a0ca2b1ac6fd2c694b2e19e8312a15b1c9c8564795a5961e522dac55b0b6944ce0a78306a25f44bc3939132ac6b50dcb19c4df0d9158c64ad846aa8830344a20562f84720c42b16d14d0d2158ae02d85f698db309c28b851b18da18ac573524b819a492ab04cbd524e557168a68dfaa88303141684d7f808235fa129c1d704a54f6e36281d92b893f960cc817a9d4300ac7504bf9875600c25f2cfe517ca146c5fc4fe58a2e5822681c6cb2881214666c88511a0534366868fe527b63c82846c5ab0e4e16a48465027a5723cee00788309e570b2c1424d0d99e63cac0a1902699e704dc09c8f3a90a334346438cb310a233cab14c2a704a92e265c48b32ac4f36ec11e5625876e11a23f8c7f105cd588e3fd8e0f0a6a0c4aa25c6d12895588617c82f72c3f0aac10e561d855e1a2ab0dc4b90831586619e8374a2232e8491587be930f0c344c3510da21a1c9c888561795da2c542618afaa13f50dc3644f619ec23d0c84f9094ac1314845f055c183de1efa5eac0c301820db25c4cb8904722f527b3c42708823d9aa1bc2dd2b814ab603380c92c11453606180c50d15452e36594369ec34ab47b0511fa29a447c393914aab830b7c01853f98d161a4a900c2ad0439314e900823c936326c44d7852518a526c628f85171361456636c91589e3b1b6478e4c3780c24fe24dbc6a309e1146628c89b72b82330a5c9cc370cde30d25c8cb911725214632a8850a55b08ac10f8f4ea1eb3db48788225219933ee9ae8ceb89c60b7c3644c19ac2e43d460c4c398a1a144427084189857506c17e4c1f8e5e4ab4675857519f5306e16a93ce938b271460f8c2b0a2a30e24e2c9c50a36145c60d5617990e336428a8d02a1eb146c28b8c72a1df43d4877837120f1585619e83109ec342ec84f8f60ac270164092561182060414364560f897a12eca37560d832a0db2b02d605217608a47b0560ba67a3652b01c4c32c055826063836d05f5581e2c6851297931b946ca8bc8ac0b089c1188f4eac070f0c28a9126a89f513c9eb55298b1a16f21a8c34f06a15456a8a9528ac0313942354463a3163a5c2319190abff57fc28d851f136957fe62c8527138557f622794b524c956160fa9584abf70c1c17c46478b96191aafcc3630f5557de1b18e1eabeb1bcc37a8cd6abe30f24af854f18b164dcaa77c1f529e12ca6a778b288fc31f8413155f39066210aa68c57129a157c61e38c4cabdf0f241e38c44ab3b0d94ace8326abdb1d341cb55eb8e9a473c1cd53558d9a4d52accc6f50ab25662ac0d5810bd557a636493f18bae4fc2af3c51f131557961ec85049ad7016c6b54f05917222dc43191571e0a14ea46bc6d911ad4ef69de8884ab5715c4ad545ef90fa474417582e7021a1abc2f785048dc7194c37155e380b634d2af0c411088d577e3318498abbb1f744074b7b8cb6194c5bd55db8a2e156c3668ca3100e54342f2947eabb303a426451638e7e198c8b155d78e7e458a99dc73f0e6d4776074828f2441458e33e868e8dc71b8c8b1933a985f1cfc8ee4881985e2202a9dc1f52a75575657a8559161153d60fa94f4aaaf07ccaab54f5a9ea2cd28c0c303230117be1dd85eeaba74c644198de88e8b198c3a255d18b961922971c6ff25c646eaa8ec6f52a391f863f08888930b07c44c255cf83ea57369de933aab971bdc37a8ce6a62f20142e59316a95f48ac174427f80d209fa9aac1f526a9121e2d4848696ab2d4c5aa536b8d9a52ba8ccc6f50d9e46649b555c98a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x265e36a86d72a4d13b666387190e1e1ae427684ef1dba17144cb84450a1d265e369943f153e146c53144ed998e3894b9e84ed133216bc6638f0089db331c7128e4d037e04d466384eb0836376409587a3107e14a42d78f0089d71b54026820503ae080438d871727121e94140430b83e62d6a0dfccc706160514712830b198e13ac28f93bf0a4a1c6c38b89970f86349407884ed13325c5cb8a81bf01a226741618284933b1b5492349998daa1b5c65e8afd03e62ec24cbccc70616051c6a544ed9a4a3932275d70d2e210c2e18586d312fd0c2e66386d50d761c6c36986d7136a266c4d389a1133e13bc27584ed0a365cd44cc89a92e721b642b88581133a5c144d18d9527de3cbc45c8f0510c6265c185853a936b331cb9d89b50dae26240f987192e660eec4e189c12e0a26bc290971f2c49270e36b8d1d0ca6270ab99c6d7131207ccb9b89c10db65ccc35892aeae6f1b5cb8289af0a4226fcb9a89c70db24a2c4e149b58a3613bcb9d8cc72e7e5cdc36c928b13695cfeb9d8cc72e7e13ac27797332e0a2732b9fc4ed09d65cec66386bb0e365cd4b9c85710b0225944c089752dee3654782896aae7b1c648ad573b8daa1b5c9be57398e321c3c2dd57378dae26c4b9a89b8a60b4c14a6056e18cb65b82b9ac71927095cce2e486db0dca3cbc45c82e5110617b2b8ac7190e1e5c54069570d8da6147cb86573180b65c7204dc779013545ee8bd84a4ae5f122c1fd572d831a1e62b95c5c926395ca60718e86ae4f11cc3af5725836616342df5723aa161522a8ec6532a395c862ce8e40a87b31aca1e8c549d571c3c38b868f262a4efc35c918f1d56034ab8fd3bf2e0d5c7636a86d715e55c6e3878717231d5c6633693d6ae2f1ae40cb850cae2b16242dd5713997e14944e057118da61b5c54449cd8a2e147c4e6570f95125c360888a2eae171ae4286819702a94efe35c93beae1312ec22757078e321c3c38b9170adfb0d7434751719bf245c48ad4cc7998e5bf4b83851b13da1b544fb86232e0a27e2b83d6fd0da627f2b7ed6fd0c4e18c431997030da62aacb82c6b905715c0e3698a6aae031a0434856fd998e1b5436996fd0a362a9ab7ec6d50da62a9c36a862b2dfe5c045328069198e147c31586d50e1e1b4c36b871708225abc4ea96fd0b1a463ab80c7190daa1c3c36986d72e0210442dd96aeae031b5453256ff8d72143a663c6d50da61b5c35c96ff2e02332c3158635198e143ab80c6d30dae1ae431386310c66334415c8c5aadff1b5436986d70d722bfc582862f0c462b9415c8b00998f1b5436b8c550822331ab7ec7190e1e5bee0dc85c4adf3105c28856f783e6582ab7ac19729855bce1928e792b35150e37c916c876f0edc2a18470ade3584401856efa80e15229a8c66d26a15b860fa9580ac4b589428d96e0addb09241964d678042359a8a0d1411e1d5bae33e8ed4add307ccac056e78cd2483ab72c6690bf15b8e07881c0adc313fc4df5665acca00c2b1bc73f0cfa1984347435d897a0d72b12c51b09ae26fa85ec59f0e7142860cd9636a137137cb124f578ace15227a4d09b1eae3d2284dd09b044a0884850509ba13608ac85e56b781c208c4b5b41ad8b5a06b2b4ec2891bb93a560ea8e949d83136416d81711d81561636c865b2b0904b6b4e83590e6e04b40db8edeadbf1b5c37e85650e455b762ba93d6adb71b4451748358e3a1c8414043cd8742117441a83ccadb3589c1d5823c9eb7135c28648818aae134c2e583c91eb611544405439a67e15a48a0c05909fd44de33385fe842b0a5c10a505d811e023482e5135895a50e286bc0d700e943560c180e70f19434e86990d5226a182c8a050d3a26e434c30290d6a26f18243039136adaf2c6456981f515892f3e0f781f1179d5b560269590ada708c403c56d1807201cab67d1f704395b3601a8092ad974b9c12656c9896a151c3bf56c7896a1dfa927c28d249d5b163b8881b0a515b0e01a8072ad83114c2a456b9803e5ae2b5fc19b02e55af63f588aaad77023c0468fb6ad7300b41fb56b785120afa3c0c8230f015ad6026820503fe5ace33485f6a0ff29b4531857514c135d60738d74a0fb41f483f56b180960492b57ccf5198e145c682485d8c0e4e7c3e4885d0c6d006600980190f8d5ab652d8aa1034a26026ebc4251bad190632b86768903199424045df8c82177aac1c5630b0a152a2c1c5830b755606ac186a12b01560eac186e49a3b1b6c68e56ab8cfa1862b54d6a3286e0be2b53c49d09915a9602d8206a59f10442e89541192e0fa4967861cad47175c20a861c8e531b6c337872887731b0c2a5854f077256b2b50c4b508d15a7e363850cad3b06c41ab812cad37138c28755ed866a0b2caf64bf980b62fe298bc6cd262d3cc607080e91e6144fe25384a1095e44faa10c28b28415a666848659196149460ca9250835301740d45657806e03f406f81672cae01cab4bc47525015a560c78798a74312ac9d05693893e4e82b48c2a501a5129625283a308055a3e07e817f02cd5a360c78132ad1713bc1e5568981361ddc095540b8aca502a65accb50b655a1e19c8cb4ad0b038403a541d8ae216ca3dec0df025600dca0e45df8bbe1ef2b41c55b26e159feb3f82fcad0303a41bb567f8672235a189c2d5062559f61f293c4acf7049c0aa56798d8a0be2b3bc6f905aa) (q (ReplayFast.packedGroup 6 0x26d436982cb162e0c1c0a6841b08e604d41d380f915ce5b443b5877524fa20e40978db51ba216bc2674bcd874e00e416586d3162e26d41838135029a04046958d29179a08bc76e4d2b81c6037c70e4d2985961b4c58b8307026a26d40a683a701f21c6436a86d715ce10e4b68876b24fa456c0978dd9045e179457f8b190a2e2c42573c2cb0da62c5c1838135136a04041d38dfd0f3a37544d696d095cb2b9428b8ae6979b37cc4e48dc8962f0e9c58b80e31d592c5e4da8dc3074e0b2c16686d5284e38cc01c8d29004a3b946958e11027a03e45e68b169a57126c6958135038a3ac42d186b71d5934ae36b81229a5326d436b8d29026a048a694c0cf074e00944da86d5284e38cc0808ded1a563c4470880df1b8603e46948b169a571aec17b49b59a561b4c16589b5060e1b54a138e330fae1b5436b937d12d234de0f989649a570e9c16586d3136a0c1c693c7d70272370a68dd5d10d1d2c5e3ce96d0936b04d44da83a700d61b54a1380f91c8e00e40ac8dd501564ae48cd87710f3a01dc1178f08815702dc055818d1c6e3b141788e68936b0e9c03580250d720b2c0df87d72e1626d477247d78da60c1c6d146b781c63852262c1bf1b450e9e166801f098a021435b8665074e4d5c387868f0d7213b630b850e874f0b14262802b0d7608741d382f91c1a36bc0df8f08874f0b14015821d0e1e1994166868f0daa509c01286bb0d7213b41d38e2b0c1238ec25d80d30fae14321d3c2cb058a00ac10e84ed0cca0b3400f9751098a0e9c35d82f91c1a2c5c3048e69037e367258bcee7037e36a21d3c02b043a1c3c3478135004a1ae425d80d30a1a0674771819b1a9e370c72c8e9f1bda073411183a689db0b14015821d0cca0b3400f84c5010a1b54a1380250d725bfc22297070a1a3b8c6a78e331d46179436a86d30dae2c5cb5782231cd1131669f86d70daa349c3af8473003e13b468d82cb059a5d4468c813501f2009438786650d1e0d746a384a1031e4ae43d18839098a16a46a14d279a360b2c166801f2ea2346402f86d5284e348c09a80f9004a00ac387866504ae34dc0238d4b0d1e17941ae8d47031e4ae43cd87790f7639ac68982691a56023c0e7875503f20e7c1118d392ba2349abaac14d1a2f350c0df8d169a3713b468f82cb059a007cba8813501f25d540808d191a36061c95c87a310725d5c07384cf0b5e350ababc02d003e1b5436b9756aeab0b2c16686651dc65d52babc47307f634dc24280a51a255d5668f80e7003e5d4409a8d47115a16b442385b98f6a16e2ba8d2652e9d3c06369807300ea04d411794909dc7009435d870f0d72463c0cd810a998f37fc264479d859a106c276879d198e3c047698ee3085e5d0469f574d8daa1c6c36b8283263e544ab28d2f325da0a0a663d7512e9a1e74276841b0e321b5438d870f0dae0b3416286650d1e34fc7698cc707e63b5c141965109295d4e18382f6aea313b4780574f8da60c1c698531f805e008c98f47778eee04c2ba6c4ed08360b34042804f1da61e762768f01086e3bf2276c4ed086610c478444ed88361e749c484ed1dae3b742208d369daf0154b8e44ed89da109c2208d388f3b1c3c332868f08361c6436a86bb0e361b5c16682c51dae0fccba6849505061e741d584b71c520fe4010974f04a9594635b86bb0e3601a425d83a92e3a034c9cc80212ca25d3e850950a9daf3b7421e8ed6ae9b1c6436a86d707e6016c24a83ab07f15d2e07196d11d0e38e2937c29524dd5d2600b84029e873d0c85190cd04423db27a1d7490452088c7a15749a12a08bc7a75747865a06641935745836616f22dfc1b30b7d51de4bd8a85022228aa87ad60521e94f6ea3b8a30a0db4f6c1004f4b844608a47a54f4d9e9a259279ad06d04523cd279bc22f04463cda849c55b13e13d364fa81a513d53d2608381729e7f3d247a690931e7d3d367a4822d045e088c7a64b458cb22d12ba1c0f32e83013c042573f886644e2accc6552b315aae36196aaa6070b54981573b87ca392ab9cc73f2e6f198c347573584724c5ab99c29324895cc61ac8e1ea7071b349c1503585aa40d2b8dc71523ad424e1148231045e424ab8bd29d09493d067cc85e51f493cfe7a08f3eae2b4a7420257118e26475ab86c4df0aa13c0e3338f02ae0b1c8438a871f07c212642ff87ef1bed50162b683eb280a3c32b74ca3d0ab628e2b5fc02d09ca3a64b5f8548ac4b2a242ad8a9eaae31c0ca9ec6312dd1549e2ad8a82a8ab28ec2ab8a388edf1bec3b753cd9476155451e5081806205c48404f2f8aba28f2782c28301de0292775c5950e693a6eaaf85ba89db352c2768f00998f10ec220842f1da65cc477149b58a1a12e428744ed88523baa0dfccc71d7226d427681bf2e2e4dba68ec883165b4f3435785ec959b103428744eb8cb256020dfc4ed037e05442758135198e352c6ec8e9b006e03ec07080730ed649f40974abb8d763c4460882fc89d726d427681bf198e1b4c36b86b9083600a44e897170a1e143425c84eb02a2352c21f8f00938703ec09744eb821a1c6c38b815901e24e2427580851c66013c75184ef28aa0c2a4e0caa903e627fa4dac4ed037e1ae428693bf037206ccb8d49a9959a2f140f88b2c934755c4a9e8b68933307cc4fe49978d5e0b9a276c1bf021a13b40aa430b932e1b5436b830b1575) (ReplayFast.packedGroup 6 0x3b140c080fb025609a413993890f361e8c7428e4708364a9c41c81cf116237f477e80e7115a23b46d48f068b071b543d344698da60c1c3b140ab81565bfa196c49f0b5e109426640ab8d7602ac17e40cb80461062055c70f00d21ae416686650d1e378c28640939b0a37547488dac804f009c16586d301960c1c049806b074e1b5c69c8154804f0b2c36980cb060e04d40498269004e0e9c35d82cd058a095c0a6879d03662aec2c1832d08d20bf4608849b037e37540558ec51dfa03ec0718e8511db023cb99446985e2494423488ed20de3c422c1c7190e1e160a55dc7190e1e36846c78b171b26160e0ba8583277e2aea58bc1cf0fa61e6c3d092a7245e22c4693479d81961b4c1658307029a024c1348027059a095c3ce8dad1b42363c0e78b169a4f369c1788e5f1b392c5e9b7942502fa06546c992c51b4e1e6c3ebd2a711611e7606586d305960c1c09a809304d2009c1668257037e3a146ea81cf01f602ac95c879b254e4dbca1281951bfa22c476240cb8126009c1d386d7058a0b2c0658d390f3a1f5c6e181c3162e168c09c80390e321c3c7568eb10b761adc94f849f00d23a9258bc5a3027200e424d8ead0d6e3ac23cec6d7074e024c69c806b02b1032e04983a70dae0b2c06595c70ec71f5c0df8eb08197009c3b181351c22037c013809304d239dc0e78039059a095c038876d0eea1eec41c81f90f3a11cc0658ea3162e3aa4756849d0992106c2148ed71d491e765f48ea30197179475c4093804e00e4165879d0196038c04980730ed649f46938d711a52354c0df8d849a531b4c97e8d59113e3582693c79d012634a244fc1810261024e06580e30f3a009c01c86d30596095c09a83071ba2024c3bd92bb00ea1d8e1178eb881971b4c1658de10f3a095c0654469845e088473740cb913e3602013c79d1b92038c3b18d2b04ca4c7c23482c50596349c6e881351af2009c6bb8e870eea20e4264849b0942127c6c380cb253d009e3328d270e1e1a3c3b18d2b0daa016c10281d51ad219946e487190dae099498f83fb092a009c1658dd1026a038c23484b71b163b9478882291ab205f49f18d729af31b5436b84731af235f602d83fa9af311cc09a80e31aee11d47438d7d0ed635e425b846a9af3495c6c694b90946374c6bc4d279b921d8c6958265263e0e9c16582571bda349c2428db5026a227a6dac6d31b69349e07186d30dae4bdc09a830724ea349a6f6c0e30daa1b4c36b805b07f611cc97b8135060e584c6934dc98ec634ac132931f0daa1b5c165866504ae37b46e4974d00b6106c1fd84731b0237ce06b92f69b931e743b18d81059637b412b80d71b924bda6f6c6d31bc304d41838eac9b931d8c6e48d809ba31b4c1838d709b9311cc3b18d2b04ca4c7c6b28ef108fa3b4a6dac3071d453596ad6950a9a571d8c6b2879d05961f4409a8d2984ae227a3e8c6d329211d8e13987d11a561d8c20d84351dae38e23b1cd2b00d21f443b1827304d238bc047846900ba0e9c36b82c5059634e46cd80371a52008405080551c7236d425d835d2ba239347538e491c563c040be84a10522487a6dace2f1ca252e42518e3f07422f32694c273059a02947268d2b00d21f443b1827308d20e9c38782cb0cca34a434784a106ba3922695c7d10ec609cc03583a7059a0b2c71d84291c9a34ac2258d5d8daa5c0c532863113d934ae214849f04e601545f48d298dae11cc2648127108a366c95d80371e012c5e02a86d50dae2c5a5e6c4751a8e1914573c843106611723e8c2731c851d8e13980e31c8511a616282cb08d2037c06b8e070fa23582234c79d08d20e9c36a86d7058a0b2c12b87631c863b4c70e87d104ca016c5e68d81263e4f1c97b476388d20e9c16582570ec634ac5738e171a5235da573c265263e1c6436a86d30dae0b2c332825700b60fec23984951aba358457392f69abb1b5402d8205004e1b5c132931f07f611cc1d382cb04ae2f34a0a92f71aa600dc0398775107222b42648db51b0e02e46ae91910a5e595a6dac8ad0992361c6d4c49b03363b92695cd651a56227a6a1c059024d1d8e23486d50dae09cc71c80550ec62c5e1d5972e8ec711a41398e3900aa0b2c7038d2b074e1b5c71f876300e600dc0938d9a8ec712743ba88392812391a234c2c50596095c01d8b1708d209cc72184351a5601cc95d8775108a1d8c6a38e3e8ec70b2c1398d2b00e61dac05e8e4304d238bc1d386d7107222b472484b51a8611b423980a1099e132409383190b46128c6cd8de11ca21d8ca0d830d1c69350e29785471a863782695c6d31a55350e0bf86d72cae366c69cc051024d11a612b82cb058a2c5c01d83bb074e1c6436b8665093234e46c08d65086a09945e6931f00e61dd441c88ad1b0e350c25e8d471afa11a429785471aba05fcb2b94151aa5351e23a96a69a87363425195ad099211d46be4d39874e0b2c12b879d00761b4c6948e431cd61dec95d80731a5704d4a484d29913e2f3636b8135028649d43eb4b1780761b4c7038e1d0fa210d46b08e6b0ef64aec0398ae7826a0c1c70849b58e4e313a1d3c6d50da60b2ca1383a7136a040458b8307029a04d45738e471b72378470387d30f46466c41c87711c86037c36a86d7087e16bcba59727099d2b9e4da86d305962c5c183814d074e34ac36b86d5179a1d7c00f802d07f2))) (q (ReplayFast.packedGroup 6 0x5a7c3ae808890bb3e6c7d880f11a8a3ecc6928f9f1b6a020404492651f32106c027822310b934966da8dad1f4e3ec411380f10112349420d84451f3221767a0885c9a8b3e6c7d880f11a8a36b47d38d8d1b6a022469284451e8255d46e44d459f3635141c48e5187020bea6a2c0650546476412b8dad1f4e12ec6c68f110dd63e747d181931f26074c6a28f949b1336240984e49883610ec20c83a91f4938561d096969b1b12ec078806526ca0aa47d180d3052e064c7c98f95118a1e849178d8d039a38541074d158c12181c7d38d151f6536366c68f988a2b3ecc25180e90c020a1c7c9805f031a38fc7cd82a51f3a4b8441486770cf619143938fa91f5e14548da4e3f831a017c46792a1250e4af400a8216919f003c00888ce8a2b105428a8f932b5a18042a38f951c7e3e7c7d6808f050e11cc7248faa9c7f0a1c14f8f9b03a638fa724c18700be03a4a3094010a464f4271fc2172476231228acfb3095a12bc2548fa71f5e3ea47d68411297246d49ef85810b2a47bc60c86731fda320c67f851519a938ee12c82ba9c6f48d49974e358562068407b8e2f1f25376e2508dda9c3b01a470e4e2f81e63e7c4c58fb1044e38ae6ce8f9a931703c47cb8fab01e601fc7d6813f0b5e262c710c74b0d321c748ad4e1d8972067493683232875385e3038fb09c2b088c7d84dfd908a210494690268dd701943754ded83060a344184de1811e0a4c9504dd5875e496a6e8c4051ae318247d847d783ba075413d8fab093e018c12b8dad1f2e039c6b883350fae0df47d047d783ba3e7404781df039600ac7d183271b4e0a4c0b993190fae3e526b8c1dd03aa09ec0798c111f560084042841b053e3e74047806723fa0a0c38a8333231e567c7d7836d115a3e8c41c829321a91ee62518fb283c307740ea827b01e60a7c8fe83a71dfe0a0a023c1d51f322afc0ee8021010a3ec40f084450bf63d046e48c111f4a011c7ce81cb1ae2095c0fc87b9258237440ca81931f4622c47ca4dd19f563eb47cb85af2a522c426b8c1d503ba00847cc8abf010a3ec40f084450bf63d046e4829f1f5649947d682d115820e9c0d8874d1f2e1a3c2d7871d0b8a35c26e4cf9d1f323e7c13d82591b912afe0ee81e901e203cc7cf827b157d37261168ac0957f07747ce82591f5a3eac7cb85af1aae354c6b485bd1f6208b455f4dc3832a39826dbc0e300e918de31b84049b5b03c41ff8dad088e02246dac1511f4136b602791851f4136ae07484cc9b5310947d64da7831a3e4a6d0c4ad080d18dea7b8636876f12d41db4d9d85e23e826cbc3a307423e9c7d28d93888a5d026c7c08f27e536366e08fa09b17089c7d84d87814e3ec26b9cd73108936160748299044a10a489a4d81832e3eba6bcc0e5030a09aa6afcd5f1f3a4a943e4885f0cee19147d48d778a8e46d26afc4b9033a019493680f11f2e35560c08f929aa3181c11392a50f92217c6aa86451aa23ea26aacdb70f8f128c7d5426b8c0e089c135808f011a00447ce8f951abe0c8c153825704a109ae14580610f8e3c5491081cb03a63e6412b8f9d04d648fc8e4831f237535467d580a71f4e46d46a88f95030e3e4a6a8c547104f3ebc320c18f1f2518e6048849d1b9d170e7c982bda50648da053c28f01d2127c03184271aee170c9cb8231044e08b47898fa11f363e646e082f11f2e3e8c0c182bd24920e7400983a31ede029c7d485ad08e656b47d742bd9aee170c9cb822d1f3208c47898fa11b823e5c1138f9b05e23e8c0c180e9051e0af412b849f00c64a74950808f238e3e722e1c5c30462089c1168f131f423e6c7cc8dc105e23e5c1b88fa28b8735dc3028427051e03a424f80631aa2355415d8d79080a20b494e88271052211431b86390b8619ec32095d9099a157416488c911b6202c76492a1068215e48f94d79851e03a46bb82bb0c0a109c24f80630026101c416929d104e20a442292a10c7219ec32095d9099a0d042bc855d114135de3028427093e1f9c6b9d29d080d346e24f8faa998b1cc46f185ba937f2e8491595928847108c7bb8429224d108e20e84231f0926c637a8d1a8a3314644d88cc50a4e14844df43a7874e185c15684bb06d61a2a60fc72b0db2307a5acc65b0cb22d62614cc330a2e30a26b8d53b16212fee614833d17f535a628491f69ac305040a381491fb1356606f92b69a8b35144584d4f9a4e1a2a699c3332e8d34c625086b69a57145c5284b3f967e2d0428b8b429a5350dc17b496792ce282c0888a009a4f1cfc85e4d1b8dee1be46034b17a50a40123cec79d202611f47d5479d890a11d47d443a78c2e0ab425d83a70e7e1a2a262c0e31a66351a1d3c2ad0c2e12ec85e868a8127039c09f85af087a1334422928d0fa5009e165802701260e9cba78d1f2eaa009c69883a7874e024c36982cb098a0c1c0a88d97037e3882262ceb1098a0e9e04983a70dae0b346a796b102963842234c59722e902ae946812a81270e9c165809301561e7436b96b108d12aee2628eb08f3b068404980ab074e1b5c0ab87638096049a055c1a1004e0b2c0ad974e812702ac0d083a70e361c3c36986b905961994183809302aa1d8cb2882191a36143a3b1c6d71a71024e70682cb0da6024c6c781811b5a0c1c09a8dab02624a343d98d748127383436982cb060e04d405582f100ce095c0df8dd50126) (q (ReplayFast.packedGroup 6 0x1064904802307520ecc7d484910106024494281351f264f547d18199033a3e542a88faf0a6e311207fc39f008e3e6c14b820d1f4618dc40180fe873f011c7cd8fb104520e7a45ec08d1f2a06646a7489f883a374a3aec75d1f2521ce42284cc8ebb3eb47d5849f008e3e6c3ae8f9710ba064c0ca8f131f2a3e8c07188a68ebb3eac073875d027e227a401d23500f118de0ca88b31f2d0e7e0238f9b02fa170a1a4c71d0d310c0607280e103c33e5c33c8f1281ff06540cc8f9701fe3e4a056c4a11f55011e0f086371f6602b40608fb1008e3e9c302839f0601011e31b80ad019e0334023821d012618547cf8fa11f660a3c33c8f97015a05f46ab8d5305e20bbc7d186c906e222ac3f1880306921c9c2848fae860319e47cb86371f663e4c43980931f3e039418088b19b3a3e8a439c0c1004221ca0f0cf93015a05f4789928303c2037c7d692c523361dc403c84431f6118de7c980ad0182033445e821d127657443008fa7073e3c4c09e8f971f42064c0cb81951f2a49a47d78fa311625a321cfcfb1026a4994044804d009e106c7d28f41073e3eac24f8636917b030401088bd10e721cc93248bd9e2624dc7cb88bd1b0124de7898f93034204f40aa8936917b07547cc803903ba3e7404780ad02fa3e5c0ca8fa305263ec47d5844101c612840d448b18f361e8c953882f117a072c0ea81dd1f323e74458825704b24b747cf48bd843a57443008fa71f6212ac217840683c33e5c0ca8fa3032e3ebc0c98f95019a078410e893b0c023ecc3e987a1105222f20f0cf97032a3e8c0c98f95015a077c0ee81e11f3921ce09a8f930cf23e5c056817d019e055c1788fa310e6011c49d8fb301260a6c7cf80e506e20afc70187e690e719e40ab81351f263e5c44f879b24c6144417880cd033649a443981dd274d21ce0cd8f951f4637bc7ce41e1865e0c344f440ad9f2607847899283015907860f080c1043219e47cb8fb101263e7c1168f99009a386c9328205026a17447d696b5088a21ca0f0c6791f2e030406692df043a3e640109265026a3ec41168fa11f3e0bfc1688fad03c221ce7d388731f5502b67d88f1302fa03346ab8d53130e08bc1188faf1f323e847cf82f105de3e4c7d180ad1f2e064c96e8f9524d209943e98f9d0f361e84186926304824b6c0b592951f5214bca3e8fb2930f06740cb8f93015a3e5a49dc0cd043a3ec4ae88fa70c0205f47d6842b1f2604c43d1882f1a36101a49bcf1302fa07547cc8039126e261c7d1819503323e5c7c9926901be24ea4c3cf1303aa24dc0ee8f9d03be0ce46358f9703263e54197898698d70ce47d880ad1f2524de7cc822f1f6122ce0a48fac860305f414d84ad0926490404780c780263e74204860125e502b678980df015a3ecc0638301045e3e649768d150c023e9c2178c6b1f5e066c7ca88cb0f46466c417877100e600241a28faa86033c4c06f817d06023e6401c8e3700e10c060568fb31e26037c68a8fa7085e31ac03c8faf0ed6066c93e80ff91963e52063cf1301be3e8c0be8f9f051a0dc41188d41252102b678980df1f4605f405680ff1f2a066c7d78727018e0c047cf40c79e26037c07f8f9503363ebc25780ad02fa031c02e8d571aa622cc1178f991f42075463592ed05de3e9c30a86c9021237547d29345126e3cec3b548b39f463ebc39384af0cda037c0be9291105222f4300873b25da24944598f988603037c1b8823106020d2268ac0cd0c2e4b7a635c0df095622447d540ff815a3c4c3e380ff011a05f46b740ad819e03040638f13015a0a5414d828f1f3a3e8c7cf936503323e5c7c98f95027a31ac7cc8039045e2722635c3612531307603480d324da0aac1508f9d1f363e7c04781d31a2a03846a893a891db11047d54579853208a424d84b9096619ec7d78fab1f52110407186390af21332452c0e30351084e0358063093e038c476876b2576495c9338c1d1f26084c7cd82f125e63e8c4528f9c842710bc1148609042523b621480e3026a5b4c03c96d11f3e08a47cc8f9b03aa23b47c94c1d893e3c4c3008e0a91db038c14f842700ce04d424f82f105de08747d18601031a3a247d288ed1f325b443b5925724fa0d144e5c017257123b60c68d571aa6375402d81ff01f209944768f9c914b06346f040939f260a7c10e809301e602149328135053e08747d686791f2e3eac43984111f4d21ce073889f0ebb0cb441c87a281273e4c33c8f9701e60a7c7d88067009a013c7a091c31f4a3e8417882ef1f463eac219809305fe01f416891fd1f5a3074aeb85af18f631ac19e85bd0e962f9c8c783332141024e33c80f3053e02247d58f971f62019c7d684470b5e04fc30b840f13963ecc06985bd0946066c0498f948cf319e46d68fa68cf33ec433c8fa102a237047cc822d1f3e0e24722467990ba019407886791f5e065c25c80d3055a304434946799f263514452860110ba36747d18fb30e4e15c40c68fad0eba19e44398d248cf321749798f9d1a8a3ecc2578d9d1f461c9c4148679096649bc7d446799052090442e92f31f3a023c6a28fb3095e36747d187270536063402f80f118223e7c94a8679047247747d54d4590ba12ec02395d0914b3ecc42e8d9d1f463e4c0c68fad095e21746ce8fa30e4e0a6c33d88a5104a349695f8faa8ebb21746ce80f1019a033c023821d0822) (ReplayFast.packedGroup 6 0x131214ecf931a6203e415782a91f463e740c689e28127024c14f8f9f06023e4c1558fa3031a0a947ce808f1269024e7c98d3101f236240498fb30c6e4a1c0c688b081273eac0038fa71f2603e40498f130852353c30084071056466c9c688b08127001c7d3802b1f62024c0538f9e818f0e647cd80c71f26063c14e8f951a6203e46c49287011e3e74191930c818f3e8c0038fa701f23e4cb4687a3105e4a341cc8f9b031e017c6988d89250e37840634399800e3e9c1cc8fb30c163e4c0c78d3101f23624467928687330e647cf8f93031e34c407c82a31b124a1c31bc29d1f2a00b4015808f01223e7431b8fa887333e4c0c78d3101f20c044628f130cf23e5c4c38fb307320ece1d99244873300ac0478f9d073238c24c3c3011f26063c0038fa71a62182c6c5801887330a747ca8f9301f20c241918fa32d1a0e6474748c586023e4c0c780071f4e34c41128d71003118de25b825502e211c200cceb700321022262cdcf1f3d0a760038fa71a3636247c98187011a017c6988ddd23362312106c03b03c213142648fa908e64e3a099c3231f3904be09e8f96800f3e4c69880f9000e126c25c84b31f5e3ea47d5818f0122078494340079f5600b409984190c023e4c69881e1041a3ebc7d682151e2618dc0979283087e3e7c3d0919b053a48bc3b88f9b00e6001c10b42158cf2085409f8f968c6f3eb4097919b250610fc3b887b8841b07840168133083218042718f931a6203e46ab8d53031e1284943808d119e3e547cd81071add04ce20d813323361dc431b8f13041a3e6c14e8f9f25061ee242ecdd11f491ee618096d31f610a76015829d053e3882106c6371e2604cc8cd87710f4248bc20d8d31117a08347cf80af053918de09987a31072106c33c84451f2e3eac7d28fad0b5e217431b8f9f053a200c3dc420d883634c410688c7918e01d245ec225117a231e003820e82673e4c09981811f2e19e4789812f9f2603e4941812e82673e4c07c8132853b3e4c02f8d3101f2261c150829d1f463e740c6808f118e362495049879f2634c407c8025008e034c37580d501ea3eac7898f97027a060495c92452336000c3b889869c431f1c7d986170439387607a8f971f6204f46d692369c1712e42598faf0a6e3ea249acd31126937be16f946a9ba73c4c6e8ce8b1f61373e6c38faa9b9336a489a8f129b833e6c6dacfb11b5b011c11382291f3e1bac7894d8d88e211ac2b3854a9b1307847d54d8184aa4e8c1274d6f8c2a1b226a7c02b043934c66988d4f1f660a6c4584d518266467425248a391463e4a6a7cd31050e00ac6a782551f3a0a4c4584d4f850e0094698802d003e00ac6ab8d532b42138c10e8d458c261b226a0d3a3238e0cba698c287004a00ac0238f9b05160a447cf8f9d1a623b941274d319f360a447ce82870056095414c8fb3096e3ea425d8fa7074612f47d78fab05223e7414b8fa3017603e418483231f2a4b6c3d4929d1b523742573c5a91a6119162518fa90f3a217432283a115cd34960c28dda8af3181c14c822904221f2441c885f0af134563228f9c868b063495d805f03c237847ce876b24ae003c00b8831052e0a347cd8f9f1a2a3c4c97986010c2e0d147d34d1583ba024a635c18d027a24ec71b81e1130f05f4039493b831a017c0f080030012001401c92b91f321e8c94692ed105e18041a28fa70c2e3ecc49bc4a305364a8245ec2252d091016202929d108a22b231bc84b105e3e9431b96931f4d18de20d85af03c21fa47d784a1030a131c239863722e91fa61d8841b0b5e07842288dab099e128c2398fb3270e45d43f48f99009a01a46a9963490bb07847d4879d093a131a3f4cfb1045a01a43f48fa31c6a378a3f4c5af03c20dc445587e90f6a4f747c948038976011c3aec2a30dd518de297857c873f037c0a48072842b3ec410a83b11f520ea47d2839d1f5612443ce849d1f5610cc0f086791f2e3eb42d78c47098e211440e92811f321e947104215897219e47cb961b1f5a3e4c10a8f9b0c2e3ecc7d884691f56128c1cf4469808e0a1c1478636873f060402f81e10b5e10f46fe84cc842b3ec42348fab097219e47cb8047073e0854143828b0c6f1bac7cf4215ac3618047c98181042a3e8c0f08d8f27a23e7470e8f9488d319e47cb8f930302586c30080bb1f620e7c6c44215a81e08521cfc223044e3e643d28f9e808f0e7c789804708363eac0608fad2e8210c47d2439f808e3eac0bec4411f61011e7d68fab008e12847d7819d1f463e4c0cb8f97033649a43ae8fa7093a3ea40f085af027e39d43d18839099e11cc23440479f5605f41cf8f97008e3e8c0cc819d1f2649a47d783b325721e8c07fc8391159011e7d581e101fe3e4c0238f9b1f56078414b8e3e876704fc7d6439f9f56078407f80471f3605f442e8193032a3c4c7ca8fa3011a0a5c6e7820d84523ec20f0c0e301ce078207fc6010eba3e9c7d580471f36033c06680ff1e2619e47cb820d088a3ec47d28fad0c0e16bc7d988bd0eba3e9c7d580471f3601840be839f0766377441888251082131c23991750a5e165c2be8fae87671d747d383b1008e3e6c14b8fa30332067496c439f9f56011c7cd806102fa03347d4879d0742131c4228841103a20c4b4b829105163e647ce8f9f03ae0994127420d8cf23e5c3ae8fa71f56011c7cd80cf0182)))) (q (q (ReplayFast.packedGroup 6 0x74e14c80611e26126c6c482091f4e12e42598fab1f5e3ea422086390af2062c0c881d31f2a3e8c7ce8323253207347cc4209885e1d4a065c0470546032c069419f80c23c4c114822f1f364bb47cc40cb808e3eac0308f13096e3ea425d8fa702c220bc3ba84bd1f5e11040f080cb00e63e4c09a8fa1025f1e2c09740cb800a228a030c04700ca032c7d9819f042201847cf82a30cfe034a030cfab0422067c30080611f4e032c7d98fb100ca011c24f842704120ab406984b70c6e3ea442283a32e2908460cf8fb101e63e7c7d580611f4e109c24f8601106e35cc6d5419f80c23e9c7d8819f1f36084406180c501e636b47cf8fab106e1fa2108c0611f4e3ec40cf8f9b0c12032c7d986791f2e019402382091f3e0a8c3ae8fab01a63ea424f8427097a0e8c2028fae84133e6c0308fb100ca011c113820901a6182c7d542099f62089c0308fa70c12032c7d986791f2e0aa41578f9d1f46082495241af809e49920cfc0611f4e032c7d986791f2e019402382ad25e6480496f8d551f3a00847cc819f01a64994042813508361f5c33c8f9701963ecc7d584bd1f5e16b40f0849b011e01847d38063099a376c42382890f6a3e7c0d7836f2881067e04780611f4e018c7d880d501e63e7c7d5828904b208b424f922080c3032c7d9819f042a01847cc82111f362afc90042119f62032c7d9880304223e7a030c2151f62032c7d988031f3e067c7d580c3060219e47cb804d25be3e6c030828b044e090c42487eb11563e8c7c981811c5e48240438fa9026a12746fe4243842a3ec40658fb310063e7c0cf8fab060212ec121841913163e4a121c3a907623e947d484331a8d08560658fb310063e7c7d886171f3608461138fab0cf23e5c7c98fad0b5e08520cfc0cb1f6612ec0328047033e034a104d2bd0fce22aa0cfc6791f2e032c7d982af1f460aa47ce88031f3e3ec41568f9b044e22ac46687e681973ec40328007033e180430386051f363e9c9798f9d1f56078425182091f3201340ea92df0062030c1ce83a90762032c7d28fa908362f32104cfb1033e18147d386071f36180410480c3157e0872104cfb1033e18043028fa71f56128c0f086071f364bcc7ce82950cf23e5c02380cb083611147d28fad0b5e1334322884909661fac6088f9f045a38ea065c0852486032a0cfcfab1f5a067c7d38fb1084e078425686791f2e35cc196419f9f62067c06284b31f563ea4a768f9f0412103c3d297411f4a124494291c31e8210cc62442098cda067c7d586791f2e12e47d785ad153651740e5c74b2abd067e7d88065000e067c0e58f9f044e08b47cd8f99009a075401883a9076a5ad20e5c4690cf23e5c032804701e638a43758c111f3a0a847cd808f03a63e8c03081831f56085c0f092bd126d067e023819f1f3653b47cf80f31821067e23486791f2e067c7d7818504123e8c1088f9f0602072c4554211833e3ebc1048fa30e4e12bc2348065008e03cc7148f9d254a1f2442f867a841312bc7d886791f2e011c6bc8f9f05421baa0cfc4690cf23e5c0cf80b9030605fc7d18d5f1f29067e7d884690cf23e5c0cf8f9f0602072c4558fa30f8e09aa0e5c06100ca001c3f387e3257a3abc108939f1f52072c7cc83b1009a00c20cfc46900ca011c0798e290dd63e741508fa3254a1f1499587c1106603cc0038047033e090c10484a90695090e95287c1254e074c19e82430ce636246c7419f800e011c0cf834709533e54184817b0a5e151c7d484a91b2e22a21d9c3b302e51fa6145849f084e18246d58845253a4af46de4215912219e47cb8181051601847d8830100ca10f46ed8faf042a262c22288bd094612747d98fa91bc61fa47d196bd109122f6145806122ed224633c8f9703020a2c03083011f6202d47d6843d027e37f46d5475d896e1d7241bc6791f2e16bc7d647e5893e107469047b98e9a57aa31bc6791f2e127c25e8faf1b5216b46d5460b9f4e3e6c145806303c2126c6c38fb3096e12f47d48faf01220e8c6d48837030a3e5c33c8f13094a20b4417922f0eea231a2e1cf9f060212ec2598fb31f5208740ea81dd1f323e7411687e4898b0e647d784a103c24bb47cc80391f62110411780750eea20e426685a91f590e6602384b907323eb421f8d571aa63e7c6b48f9325061ee43b5927d043a0aac098818d1f45101e0238399873230421d9c3091d1d0e6607a8f97054b3eac14ecfa105e23e4c6358fa2818f0a2c95d92bd1179024e7c9818d0b85006692b84a4800f001c7d38d1b1f56006414e8f968033001c7d380931f3636a401280191f66031c7d7835d1f3e0a9433c8f131ae25082152c0191f66024c7cd80c71f5e009414e8f970cf20d7478982251f3d0a7614e80191f6618dc6c48f931a6203e40c083b28033031c7d7829d1b12001c7d38f931a6203e400f8047054a3e7c7d580191f2e06044488f130dd603cc25a92651f5204d404892448033006414e80c71f5e00941528f9f1f563e4c0498f9b1b1234c40038fa70c1638fc7d18679253e0e046d48f13096a510493882211f5220b47cc882904ca345433b40199f56001c7d380931f36182c6c48f931a6200640c08f970cf23722152c0071f4e024c7cd860b1b123e4c6988d8b003206047cb86791e2636147d5429d81263e6c0038fa71f2634c46c4829d1f66182c71f8fa30542) (q (ReplayFast.packedGroup 6 0x159c24c4007801e024c7cd88b1002a3eac0498f9b00ea3e4c0308f13008e3e5c09e8007017602dc06a829b12763ecc038876b068a249a049cfa11f26018478980471f2e04f400a80d501263e6472987751072001c1488f9d052e3e8c14c8fb31f560a2c7cf80bb1aae354c1668fb12396110445684cd1f5e168ca0d82ed2c65024e00382971f460a2c7cf82911f3a00547d580751f26018478980471f2e04f406a929906463e547d8844100f248d44654075802a03140618dc1008e3e5c00380611e2636747d1828d054a3e7a023c01501ea003e7cf8007051a3e8c1458e2a800f001c05c8f93002a035406280c300c23c4c0078f9b1c3a001c0078f9b01723e4c00a80d500c23c4c7cf82250579003e7d58d1b1f4e018478984a109463ebc7d986170731001e0038f9b1b3a003a003c093000e3e640e68e2d000e3e640308f130072024c7c9801501aa01c403a813d1f2e05f493d400780c23c4c9418093002a03540538f9f000e0dbc3788093002a03540308f1300e20584001812e800f029c7cf8093001e3e4c00a80c300c23c4c02380c7025e061c0c781811f2a3ebc7cb927b02c21dac3ba92671072001c7d38d851f661ccc1b687d90265001e00a8f9303023e5c93d818f1f5e061c7ca8093017e018478980071aae354c284819f038e08347d241c780b60ea48f6419f802a3e4c0c08f9724f601840be8f1282c300547c981811f2e49ec06a80611e2605f403c412f814e3e7c7c98061186e3c4a063cf93002a03540308f13016248da053c0931f26005406a80611e2603d47cb8181246d024e00a80c5018636d2007cfa301263e6c063812f1f4a3eac003808f1f3a07740488fa9002a02fc5fc8f99001e000c7c980a71f3e05843b5927d271905860308f130456005406a817d00e904be063800f00063e4c0c6801501aa0184789812f1f3e03d47d58f97086a04f46cf412f818e02347ca800f1f26063400a80611e26001c023812f24f63e5c09e92b90f4209041d9412f85623e4c00a80d500c23c4c21a80f7025e49f495c813502c21dcc3ba87eb10723ec41188dab057e168c1b781c282c301846e9412f80c23c4c3b58dd0818f3e4c0c6801501aa0184789805d10621dac7d580a7018e21747cf40c79f2606340308f13002a035405f80071aae354c0538f9f1f420bbc0568f99007208ac0be81a8815b07546ea40a7802a018478980f5025d024e00a8f9304163e8c06a8007008e229c17e8f9505b605ca00cc5ad0afd00560b08fa7002a006425c88268033031c7d18015012605847d3806900c23c4c00c80a71f3608940238f93031e3ebc6f180ad1f65031e6d380159f56024c00c80a71f360a2c0308f13044a0c0400a8fa5007610d40cf81a90ed60044933820e802b071c7ce8fab012605847d380690032029c7cd828b00c23c4c180805d008e0ea400a92a101223ea4259926d01a63e8c1548fb30a2a029c7cd8e17122100560e38f9d1f5605847d380690032011c0638015083249b40698fa30552145200ad2bd00c23c4c02e80190602024c0538f9b051605847d384b31f52024498c9263044a12e47d792d30fc60afc1b781c71f3a011c0f08fa303a61c9477a83090646083c7ca80151c1605aa0e9c019014e3e6c145830100c23c4c02e809302c23e9c2598fa901221e344258fab0972074c7d741e18032029c7cd828b06020184789805d012605847d384b31f5202443c6884b09723ebc7d584bb1f661c9c0e9d2bf1f59071e0498019014e3e6c0308f13044a0c0470440c780c23c4c00c80a71f36106c063419f807610d46db40ad983a3ec2049cfab015a3ebc00c80a71f360a2c18080611e2608940498fa302c23e9c03484a31bc63eca0b0cfab0032029c7cd828b00c23c4c11283010852127c6b88752819715040ba40a7814e0ab4a6e8018814f3eac03380190562018478980471f6208c422080d302c2170c7d380a71f6612f425b8faf1f5219047c98d51094a00144178775019505867d88019056205847d386170d250586300849b00c23c4c220801904620c0402380a71f6612f425b8faf1f520584416929d105e1fac42287751b5622b4b6985a31f2e04d40e3836f2d6e0b047ce8257238d00667cf80191f6104be14e8f96819710a46db401980c23c4c0658601033e04bc7cd840725da36247cc803903a63e9c302842f1f6601d425b876b00323ea20e9c061044e3c4a097c0cb008e181c3048fb31f4e0a8c13f40cb80c23c4c06580671f3608a449180611e26032c03480671f3608a4a1182f903a63e4c0308f13008e04bc47241d380d2019ca1182f91f4e018478982131f55032e0308f13000e011c6ab8d530196074c114822f033e3e6c7cc8fa118220754178849b05de36246ea8fa5087607847d38e89026a22cc3c58f9683c33e947d18fb3097212cc2078faf0e7612443ce89b483a7032c7d980611e26011c0f08f9b03a638a47ce8d89254a499c3b5821100c223b478941e18412032c0238c11082e3e9ca7e8fab00c23c4c21780071aae354c0f082151f3207546ea8fa50fca00ec41787751b6d08260308f1304123e6c20392ed1f32362410a8fa7044f13147d5421580c23c4c2178039093623a2104c0cb1f66018478980470532074c7148f9d1b124a94933876b042a3e9c2568208842b01847898e4900c23c4c108d28300f1) (ReplayFast.packedGroup 6 0x1aca34dc6f70d35355633296489aa7194cae64ca38da2328a6a8c6f72bb5353e32c91989a8f195cae74d318ab6479a679c13b19e5348637e96329a370cd47954d158ad61712678c33123a933b639f959e96db155c5b64ce985ba55aa671c62f294533763a69314906b080410281d71069336e0768be899931b2c3688bc09987015c8f64cbb81b206aa64fc29f253d326e12d96cc8197066c08080ca885b151c8c8442385523b320cfc19f084610b4212841f1ee9067e0cf8c9b087210c47be4c9ba24210fc7b9419f833e448a635c74b29fd30de4be81a514ad30463658517182130763118c7c96072c0c3188cc89823134c404950d10d211ec29c4837ac32484c41b4c0b89a21b0cad484f097a716542b2941929723bb25e1c59526cd1e863a187a09777087497685d50bf12d9e3a682cf24052d8633e942a8b3316647204b0f823a0f9c2814b09a5e60c9a0f3c21903cd2b8e44185c70bd12afe2b5876e93c70b6c1b182f6939b174478649b7882255324dac6cb2889262e3358ee0930f1b549e0495580aa4e5249dc4bb0a21150636b8540926b484cb0c49278e9615ac2e0492387d65502476c09f08c523a646d97190d25067e0cf913891cb54b469a41dd866a1d340ee48d185b6041c736460f8b9e19bc30748cd8d9a1b3c62a48cb8bb20952463c3e127892316b7e8698917b023c96148b389b2160428648b19d425052455c2f705f20aacb6748a9a0e640c409e8f4e8f431e8439c48a789ae3c3c27f805907ee228e1d4850e91230d3416d82f690d71b2c983485fa41e0a44a1b964690bb07cc2f547f18b2a4eca3b4c6d905aa1efc41687f10fda16ac3b4478180820f2c3c080948bd71b44402870510d61fdc2f5482f8cb607d444187650bd7265c2f545a7867a44a477b88d71186169c41748378a4a3bda417c8152c3120b699e8ef6904f156ca6d48038a423bda3f4d53d15ad1f9e049861a8fcb3fbc8388fbf205e42a485584772d111e2e219878a8fc706040d547e18d8a0b7c16e935d27891f6610985db239a4e423ebc521098215dc9b1473586b6349c76f458f8b1e1a1e34387348f930f8489b47c78c461b6c95747a18e860e541c9835d0e6d090e25a82428ebb05cc0bc819b0a911cee39d875d15ed1e2e24285e518911d76975873b07862ba23a9c0591b7d1cee57192ea8de326dc8ef46a78932159c2388490879f08bc2f2807727860f3a23dc47508f6234233dc1451aea48c46ad46798ff21a9c2f44673820a524a322ce232c3a0c9a320c3350cca5b7a31cd6ef25f118de080819302e9182e076860980a20292303c63118f51816b1386c88c03145c76845d7809a021a2e1c7e10bd515fe0ce87aa8af3198c3a5915e8a831d2c90d45158cb2194c64d44c58ca64c5a256c6d122d912a625490df216a08847c844a99e963d64117909c845312a42568f35045216b47a24229a13208a47a344ad9e6e08bc1118f550b5a3d4a254c4a920e242cc2d690aa895312a4256822120ea16b486e44ad9e7a16b47c744a9a75e436a234d227069a101e97982fc880b0b6ca3d43b38e9a1994a2b439d8bfe17e41ccc4451ec90d2e353916485171c4c24c422785da0a2c36d8cdd044e1eaa1a2c6fb0603135c78793b709fe047408d8415286e4fda113c2ed16120bb414586db19ba0d14180865105da0a2c1b5890b044e196c5b0873f2e4252021a2c2ed17760bb414586db19ba54f4180d63719b50bb6145822713490a2e11386d90d4a1a84671828b19d22f0c587863103e60b9c3f9886b0bd619643a59737193d0b069a085ec857f138415ec4150a1d0a9638a87212e490a662eb84150c310a4602b804d02b10a2e14c86d905221b6c67685d1161e1b544aa8619082e104463486350516443c14e954085171b6436d8ced082231a420b841512aa146c1458cbb00b60a7426b94371d7635ba14cc6d90db6325c67642918db21b6c67685d10c350a2e28d828b09ae32ea145c51b243232ea113c6d9044e338c36c8bc30cda1b6c67686810cfe33c41458c972a82016c0f485d10daa1d2c4aa86a50d420a4414c82e70fe621d414e93ad2d4650dc152803103f62d9c32b86490472302c37f95492b160e3c28494fe854b51c417e92ab22e50a76177821905e25b6414e42998cc210446fc958f0dd6163428842918db22c3c36d8ced19e20a2c64b954100b6174436a895505221b8431a8c6908220f5c9d68eb5213e50dc10c84e31ba90a4636c86db19da33c41458c972a82016c2e886d512aa3aec14882190c2e0a6414ed4711ba90a6636382db05be0bccb038c0b1c6205cc87b90e5061a4192148c6d90db633b44aa96a885171b645e18ce90db22c3c32986a50c6207ccae6426b8cd609ec142872106661a7424a425989321254121c3ab08e109060dc85bc8457471c17e42278db619f454842158b3e144a109c02d1fe908460888a26841f2734b89420d896a4a6a104c331072907867b581e11fb6051c79341e1828204ec78d41dd85960e4a0e9d14722321c9c8a141c79f123e343938f70833f108c21a8f7e82fb1d0483796fb01a502b603380ac82c3135ca5041338cd217f2097c793022d031e0729220817353741b940a797a6568c66140938d8a0bd203ac4a1032220c2038c2af254501860808174808f039c713401583aa4bb410095c32a81003e248866b236a))) (q (ReplayFast.packedGroup 6 0x28cc15293cd0e3e454c31a88b9109a13c46d583bb07860ef451f9541146e2904521914b05ae0b943ac87550faa1e6c4e1849904ae09bc13b8275205640a415a8d988dcf291c5209637147d0ab61998a38854b1c84199801d021a3c3c51c8517147903262c6850c817f086c340861a80cf2c1c591851b15dd007605f806723de0ccc19a87210e2a1c7c2dd93850b1a38fc00e82ad13021c8438a85c5270a019c2dd8335066616342c480c903720a9406942ad89ae35cc9dc93b7082a50dc717401d803a1b9c19e87210e2a17140d085bb0b1216342b8938506660cd438f9619101a455c397866d0d2a032477240679cc2163438a8721055a1c7c2dd806700d22312727c13f1e2d019e288850f0b16162403342ad8e421c542e240678d8e0ccc19a87210e2a1c7c2e28e3f05fa019c14f82cd26f1019e03387150e3e1a5415692df1d4e4bcc13d4e3f86da0a84a554e3786ea484c6ca4e219c9e17da4c0c58b13022a2c28f8ab295af4f6c545401d8e8e1c8438a801d0b890aae3178ad6804b00b40118126803b39842c5802506660cd40648335003a0aac0dc8306956f1b14a3642ab9cc2009438a871f231d0a9638a871f1dca5c02012c01d066a1c8438a858d0b7e0c1a00ec01d06660cd4390871b0e1a1c542dd858b255a009426b8d73267e4fac1098e6d286e3d9471088aa804b007405f833312d628e428f8a44803b0ccc19a87210e361c341528e871c6e007415586c705be5a7c28787630b16162455b80d31c7e056200ec01d004a019473a476382ae1d8c0ad4e878e421c54b7d42ab85ee0be4155938506d938de26b8d73267e4fac9dc811b1cda4fc471b4e6da51239b4a1b4e77949218bc52946e78dce4ee473b4e85ac363d9273bc4d70e2a1c7c286858d0b12532a736c3a9276d1b9e3738e609c9f3bcc0fe85fe926f594cadd46e79b920cd42c5893714b61d1c3734cc584360bea49bc7150b1a1c842e281b90e2a1c7c49b8065231d24de19a87150e3e463c034844f127d08966b9933f27d64edc0a683a91b0902fe38f8335066602fc15287150e4216ec2e293850b1206e48c080c9044a034c2b88a5b14b23c74336833b858a1a52064c06700d20324287836d11c5089605f82a50e2a1c842dd85c50b1206e406987150e3e08941339410844b02fc1528721270a1c542dd85890b8a06e449b8335066637247278ab71cda39dc16282870e421c542e28151054a05dc0dc81351ba23314743833b1d1208941868ff320663d7c8748e85217108968128f3320a63cc411292369d13418418690e09d0f419c88c9001207243cc7b890d11d0b038c01b8225139139de38a871f055a057a736c0bf054a1c5439085bb0b8a4e142c481b91c9e2adc0ac8e6d1c7e143cb3082ab283d38fe71f80230816021271fc333066a3614148807d0092586c10d82fb1b0e38fa736c1b901a5393e0dc8d73267e4fac9dc93b7029a393a49bc0bf0e2a1c842e281b90b7616249c282a506660cd449b814d255a2adc6b993eb276e393e1d480d31b0b50dc7364ab7866a0ccc0a692ad156e361c1b68ef505560be416f8d39282a09ea55bc14d0e361c34b2c82fb19d6361469c9415193e09ea49bc0bf0e2a46046e483330e424e142e285bb0ae20a940bb8135066a1c7c49b8a471cee393c3368ab7208249848344e4f948e3c745224ab78666374413382751af23a142518e8701fa2adc81c90331f6a03744798e4e9d0f419c8128fbb06820cfc07d80dd24893a16822926120d539de6c394ab06d924de09a8fdf1fba405404681870fa64a348cd89371b0e0db47fb8287055e03a49e884a3203924de7ee805f026a400449b8f2102a23fea49bc77101c64eac49b900f203a01a480d844106ba03847fb4e75824e0562736d26b1a5102fe38a87210b8a39842c6870d0e361c8438f8f5d017e1c5438f88c49cd329b44b6c62f155120461ba880f10221d9445d8eee8dcf293c5268a59143a1b9c4b64e618e421c542dd4e5fae1e25fa729c5171445392640388db28ca4f5a720d1f705f938fe77a827a9c431c6c3868e209c7738d419e96e89c6f1b144554d5385aa07cc6a94e35949a156c528423f8c7e08fa338d0552092413481086711e5937269d985810b2e1c543f893bb0b263722660ccbd0ca633023fec7fd259538be38d870d1ade0bf256ecadd0ca62b7a61fc5810b8124d649a8ef6987730ec3298c3e9c5b069451e4e2b947204444b54e278b0231aa710cd6f05f10a4e14b8293216d387618388aa9c2f3c3c705d3b91b6930de61b8a9c9c1325bc52481a514c515269c385489bfb0cf446b4ddb84e21a626e9d6430b0239b42e04dd18e2a56726e7c7151b931c7ca654dc18d761b0436393769b7f167493f475d8eba153a6deca6323f229ca6dbc10702f136d608d811d006132ee0bf8cba8c1f1b743074837834a20da234c2df08d136b60c0932e865b039c1964dab8ab654626d4c4672d7d369e32b96449b3f18c4b7b4d5983023562070c0e12da5367625195d88efb06243be4d97844a4b1a320c74d0c81227e24f889e85db168c1764d8f8ada57926c5c0d72d85120616584809b1300d486b4d878542494209dc13b2d29361603396909a37199468d458f8e82163a6bcc08b2d7535ce26b94389ae31af476a4d698df2588a1b2c3652909357e032951e9aaf075c7f346b38d9e) (q (ReplayFast.packedGroup 6 0x74390810d00863c3ca83826f0e3e044c4858a8d09a627d413b821509de0b9445c86e50d421b6c54d8457153207cc16087be85cb007448582d50eca1efc0f98a9908ae2a6c8a58a9c842b1c7c13b821528fd09de31595d71535085626982d50df21b2c3b2884d100e08543df8f29153618ac1724267950e1954537422d90f2203c0d287d523d1085626982d50df21b2c3b287fb109a218c40387bf1e5207cc1dd82a482270ccc6e481d10e2a044c19c90bd02ee145c13786df003a085419c833503860c1c877906304ce0c34871421580860744089871506721cdc85e8739021a167400e8335042a05540e48dce842b019403f8ede8227044c28b855b03a209bc6e4871f04ae08544f984d304ee0b5437c86cb0db654448ef88b911861d943fd8e0f102a1efc18883730512177a10ac1110a2e156c0e8804304de0b540868dc90e3e08544ba822d279e20340f481f303422a3c1ce8154845b372448286310c562a3c22b8a90842b044c28b855b03a2010c20d826f05aa1be436584d3042a1efc8cb93cf0fda1fd4318862b10c24acc429887706223ca41dd822d0ae20a945518c0b0a190a9638f93610eb108b629c85b10c8611ec152421589a6044c28b855b03a2010c20d826f05aa1b2c12b81f3042a0f34116854306e6203c40987fb109a218c43b83111e5214e42d884831c2a190c3ed8820879b134c28b855b0df21ba484188b911821fec426886310ee0c4479485390b62120c32182a5893a0f3210ac517021a1b7c00e8335042a070c18390790b5a442210ac7150ae21ce40f485170ab61c7c288918908220854374880d118606842d6881502ae0dcc178821f21b1085631585f915450746086801d0e42074478782151542145c5454215821a1c84787826f1b920cf410a85170ed227c4152857514fd0a9619e93d327de238440a822d139d085636c826f067a372400e810d0e423c3ca83804305aa1b2c48589f51b3e2a6410a8d950c56115c54d42158df222e445b87fb100e455c188872b0c7e2a720e8c26f05aa1be4365801d1b92095c10a82a512122a8419e86d9126a37f477b91590af620b43fe817f1172230c29887fb100e35a440a831103a218ec4e7828901ca22f2152cdc9003a09bc10a8043039e246c15286e923be1b6c55684572a8e2aa222bc71b0e1a1c7cb2993610ba233ea152c26f1b92007410a81cf0086043438a871f1172230c3b288150f7e32a40f4801d066a1c7c0d096ad02aa0e744e0421585aa240c4838a8d152e0cf449a8dfd1dee15dc3fe81a3034e22e446180fd0962059a021c26f05aa372415286e70086043c10a8457067a24d46fe8ef70aee1ff40e781a3034e22e4461808d02ce240c258c7fb102a49dc188969d139d115e5368a9709a6115c55484b10c6a27fa258c4d30dd24f3c45c81e9109a3ca41dd81330ba22ac48a58aac88af18bc3b38daa842b010c1528dc9003a1c840868f0f2a0e09bc16a86f908ae298418986e9279e420c45c81e9110612c410a84c1951e07cc4f942159b922a4c6e48a9111f60ccc38d870d229619542688a712e4213041ed83ef083250dc10a86c902ee2adc77944c18e3e17fa258ca93255258dc5474457808623ec089810f054a372400e8721021a3c3ca83826f05aa1be426984570dd24f3c84188b903d21fec42688631d9e3ca41dd85e709620ef41e1857309821d642e881328eb32a943d59373067215c418886430a7115ce37481e911721b2c12b86db2296383c2e381d1026624343ac87608983372419987210e3e2a8c53b81330d86174c2ea9669093208540508177156e00c2258ca65026629a42e8914b14cd115e38f83132bae1006533862b13d90c4e31486350e3e09deaeb89f880871b9c1528721021a3c3c1378dc914fe297c0e78a8b008618bc3148a832c6e2a120e7c5751bf9010e37382a50dd2230c40a88c110ee22e43fd826f05aa4f3c02181e9116e372400e8721021a09dc78795070df2420c4808a5f11fa29fc4a0813504ae20340d181a711e60ce4189831106e603f40e78289022e1e3c9608751106208fc22b85730982100425848f39b920074a8387150e7242f439b85710b3a55647728edf14de027c135480d8dd2230443b87151db61f56b4385b28eab21dc65a46e78e420434787801d15020074390810d1e1e298c1528dc92a0e09bc16a86f9151a134c15a86e9210622e44268f29279e0b961dd81e90bce2a640998a9d0ba2452c54d42b58c6a27d2152c721021a3c3c00e82a514c6146c54042a58e42043478785170a42297a13bc10d0dbe007439082771e1e146213bc2a504ee069436f801d066a070c156c30720f10a9647d827704de0b5437c810d1b921c84386897512de15541528979055a25cc15a94770ba225948a9863511724f3c42681e91e520eec09942b589a618a48a5897c855b135c2828c0127b20fc44b894371d8625ec15a897c854b25bc3178d37279d09de00e9443021a2a043908f0e84df1c840868f0f0666286c19982ad1b9228ec269801d147a0a949e6826f146a09dc1dd950d09e2215442987f71182477c3748ef7229e1b6c2f186e684ef1bdc199871f04ee28dc1728a3f0cb23542172d3611482290c15ac6552a2109de1999705147e35443298a4284df0ccc15689e91b9228ec26988f311ee007451e8113021e38ac09a8721066a) (ReplayFast.packedGroup 6 0x28ba12cc7210e3e0962108c19b02ed010e6e4804300525c6c54a40438052007438a804323ae2a7a021c715066600a410885550dee010c8eb8a45122e115c55381c91332465a0e4c653155d010e8f7871f0e2a0ccc01483350086084415288fb148a25fc53582ad1512134c180880f11b60c340e48ab2861b1c5438f8575067a273c97a872e86031d9442687bf1b5607a464b8aa6855b1c8438d870d06010a96152852323de29aa152c1a5195215544098877236e16cc2b8937323de2aca108d1d7145d010e8eb8a588053007419a804304220ab4152802914a20c344f5422d89ae08b2186d34922a50ad61d48dbf083108b627f93b7061a3d6a014c21100860ab497887f711860a9400e8dc90052541c116915326e227c2116c2b51502146c37440298422010c15692f10fee230c152802905aa0074390871b045a0ad49c093fb0dd22a8436d852715360d144bb422d89ae084402182ad25e21fdc4618765054a00a46e487210e2a1c7c29088030dd247d4317839d079a2a8c556965305d208b44bd43cd8e3e0f34aeb8aa8879b1c6c386871f2cba4f942e881fd213d0e762aa8a972bae2a42152c211055a0b5437c8043003a372419a87210e361c3438a871f073a0f3497887f510ee12c4152973b1c963c3c6ef84830aaa157453844839bbe135c8f082e5090614940d2941d0a19120e4b8865912f10b969dc82e4854b135c9788765101e23ec5308555054a47a4241896e854b23ec97887f510ee0ce419e8a6d0e7215c415293430b661b6c704834514cd0a9626b85251e1e13fc152896e8963010c108839d1b920074a839371055a0b5437c91e125e21fdc46188ff14be07445418457150a08544f843cd873a0844021801d1b920cd4aa783cd26e22924526821100860ab400e8dc9066a553c16a86f923c2377c52986590ca6308a241d3b71eb60ba427f83a919d2586a23dc1570ec600ac2718103057258821e6c01d1b920cd4aa7839d0422010c39083cd2e7629221e6d37114990e761088043055a4bc43fb88c3073a00744858a6308ae2a6c10a89f4873b007454c839d0ca6007454e439d84220ab416a86f9008600746e4839d2602541c26b93fb044e15646de439d8c624784a838a631bbe5752189c6cb1e450ab600e8333147a3724199801d279a084402182ad0626145c51c4313866613cc51c430d8752586a156c333066a0ab451942e989ae3c3c9db8db5075213fa156c4d71b920ccc00e821100861c8438d870d0e2a1c7c47a82ad0a4a148478784ff12d628d41dd8ddf2e760f5451b8a3f1b6a3d446748a40855b23d451d84d7279a0ab4716896b1e1e13fc172cf5b054a506c34742ad90220ce4156934705d21b643fa8755148d0ab635291df118221dc2d991b70ae21ce452342a5823a135c9db8e6d07521b147208db484ef1b6c5df4211803a1c8438d870d144e23bc10885250a42145c4b48a1f14463c3c725973b07aa28a46da8ddf14420eec26b8f5119d228aa108c33314360cd450e801d144e372451289e7039e28c4477871f042222e48a986e9042a287c1ce82e484230cd4021801d0666286c6e48a25143a289c0e78a3111de213499a972114463d6c2cf8dce83931c5438f867d26e61eacb9086950b3e0da46e2411581e2386a021c277003a010c36f8335022a27440e481c304221b7c19a8a1d12d2069415641c99b92045400e86df04ee010c4e8810d0e421c7c0e481a102aa28949c48a23143e289c4f391531172213479483bb07861264510426f82f2042401682a48393010c00e86df04ee27446e4956104de0cd450e8a1f144e28940e78a310626203208ac277021a007419a811500ca07240aa9096822b010c6e48115061a289208ac01d008609dc08a82111b9255841378335171a266c0d288370a4a2ee4406827700861c7c172847b15910c36021811512d2010c36f801d04ee045410889a71b9255841378335143a06940e78a31079a2032108cbb10422267a08ac277003a010c08a8e53144d045600e8043144e010c6e48115144a0cd40218a1d04de010c0e78a30822b09dc021830d022a288a23dc62b08ae2ed2186cdc90086289208ac135003a3724021956104de1c541e686e9061a22e407e884d1e52011408a878f24fa1f4c82143cd8086279c38f82e50c560e7622b8a2a86231cdc90082fc861b134c37c90830dd222e43fd88630a763af42b8873906720c543218a2c85cb575c17286230c562b3a172d56517950a966db8177019e066c28981991c5e1062133c6cb0c5e5472021c10d1b920ccc19a87210e1a010c13382a509ae1414b9d8c0107e224fc26b943725123b0c7798ab702ee033c0cd82c18832144a152c3350086293419a8dc90086293c269801d1a56099caa7826f05aa1be438f82a503d217fc9f285f9077629542e386db0d650a9619a8dc90086293c269801d1a56099c2ee954f04de0b5437c87bf232e20b43f687f50fee296c43092b310a6230c79491df07761b6c1528a5484cf010c137801d066a099c6958a5313d618c40f98c1a84cf099c13bc7212af1099e19a80431499085636d862b0dc9044e19e8e368087372400e8721021a010c787950704de1be4365811313e2085454286db0c561b9445c8765100e1efc0f98a832e0a099a10ac8ff1b920074a838457150618c442e81d18ca62a1a089c1d11b92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x456a192c6c9064a5b2a1cdc1b707351896312893f1a0a18cc63f493f8c5a189c63c462595da2c643128b1c91eb0a9c6e047ff8dae584427d8cc28fcb17540ea85f88e6b0dac693435b8e6a0d6c99d478b88ee058a393d369240e191a283d30d04f5001e00385068c87012c04245dfaa4e2a62283c4170c2e019434980f3053e02140258507253e055a283c6170d2601940798417053e0214069840500964dccb318d8702ad12ce4d189a8864f1c5c387868e81b7036c7e480e91f85036e06d80dd21d9001e32186c712820084178807b2712185c2c1821b05fe001c77f83271aaa53ca003c643128200840198617000e074e38e9472800f0c0c10d82f102a2053c4ba91c70e224e243ff85070d8e185c2c191c304ae1eac3a584990966360473c8727127e3ef40038fcd0bca177c532843303a5001e00390150f16401a393c9d1183225ec4b5913f0e4e1f944b880072032402c7f480e7090a23d24b8c9710e7613bc0f98cbc92e33f448448e91207d1c9e4c0897114c610f48968727222926064c08fff0e4e40324c0c437133125ae4b58981086e25c44ccc79d188d260682390911fae3a4480f497b9fc641f4846896b12f625f684885af229125ee8d989710f3912ce259909a92eb4c3435c9577238d25ae7e7903d210e3a448044643928225ac25991b50a1a165c321496b92d60bc411e82ef1add25c621b873b09de31543188c5a92d74e242c187ff23861c5c38d896b0506491c71c8e4d1c8e10dc6ae496ba712471c38d87170b06009c14249418c2e021407986928fff160c027844507521ffc0428087018a053c48b8418924314043858d6e922f20dc78793df0e3a4f941fb483787f20fd433393e48fff013c222808507521114027971d00ca0314a1b841905ee086430a89168b07019402681d50b061f6c04280c3018a4b7c3ff8615106e0ea4a1b829d11be4854694442188425cfa48dd131227a10748a247ff80ca01340ea85830fb6021406192df0ffe184c3d292c9040a20dc49085f503fe4e244a0838f05b6246a4a0c065009a07542c187db010a030c96f87ff0c261e949648205106e0f6cb32493fa086423c7ea8e91203524861ee965491eb23d4265491b861a59323ffc04d0fb6021406187ff25bd245e90a88de921b19a4140490b811602447dc490786660c9a482c50f1eca1afc36388de91ff127423b84c711eb37fc04b48f38cca37e2477c5690a0d237eade96648fb71f6c0ea8837101b075440648bd9b6a140a273c6fd09cd21e63a0966c89cf1b24272c4e709c920f615c84e1290d13962728030906f013410285d12d69208628884df0b41204e335918290230f9410247db83aa1f6c406cf831007480434947db809a075403284450ffe1f6c9ae86130b06248467547ff83aa46c410247df894613323edc04d0f4d041608294148fab17140cb85ba8ed3014c10247678aba27d23b1c6f30df2305a3b0c175065d1d668c4861a8eab02344eb432183320c847a4472f8dae37c238fc331064d1b9e37389fd0c4627e2373c6270c622aaa359ce852311179e2f3908b0b52569a321c06500f6086c069463b80ca012cb7845e78b56569a0b6c16d0b2e3ba22efccf7199a31ecb018cac8b6353d456a81f103e62cd22bdc04f07f515de544855f14f515ce8ce87d28a871d2c2b58699092a03bc258453b8cd23884b29935c8a631b1430d44b1892a3d8c2474487890e32ac32e8b74890f196c32c8b5689072dec5ba86571a110f360f993cb0c4e488a186c7150e3e376c64b43018e421c5438f917085cb07a43df42a58b0a505a137c3692cd90726a5086c31e19010e16f810a803b0ccc390871b0e1a1c5438f8dc9003a00a4152830123de2a7c522804315123c3c0e481a505ca25fa0e4c10d28c60ac46b14043a3de0ccc0148a450df200740218aab1b92559c15281c904de2a9c4fe862710b909be0e491ef066600a452286f9003a3724ab382a504de07a48cb426fa3de0ccc0148a450df200746e49567054a1b4454f81c9101220f454a84d304de29ec18683bb2a1a2abc8b58455090d0c368f7802904de29ec6e48a9509a60a943688133155e1b0c8b585710a1909be15286d123de00a400e8333148a1be46e4956703921fe4427830c839347bc0148dc9152a134c1528333148a0b5437c804315561b44390871b0e1a1c540e481e904f21efc3f68aaf0b9e19543ef8a7b0dba2accb908258839347bc014826f154e07244298457061b00a48f78dc9152a007454f871f2e0a50fc79483bb0bfd09be0e488531b9247bc0148a9509a6007454f86591b5629ec1e68a6a839347bc01481c91026237c3fa87ff054a47bc1998029148a0b5417381e908ae120c08691ef0052245c6e483330e421c7cb82826f061a04cc55b849901423bca186d1ef0052007454f82a50602372454a891706662914021871507de0f6ca1b830d15665c84258873705fa1a14b29821c89630ce41b4836b1b06034c7728237013e09ea241d1ef00520ccc52282a509061fd49784483803a00a46e491ef2ace2a544298a9f266a50fc1528333148a0b5437c91e1079a115e53d8655155d0f368f780292e0a07260e48aa685cb135c78782e509fd0e764b7930314690c0601483352e362962160c6f70df22e02152d71b054905e60bc8177021200b406782c0855b1b34a8e42a58052) (q (ReplayFast.packedGroup 6 0x18bc5c14bc58d02034a5cecb9d0c5e2f125cccb990c5e2eca733cba30c5e2f42730ccf70c5e31ca729cc5d0c5e33324ecc9d90c5e26e2472c4d911c9390620882b905fe14447b284df2cc2506c30c4be597ca034a71cd325097a50aa71bc581297938be15c84110d86144430e858d0b12086c069807f2b1d08261a682089c5b155c5474e2b85be0be2714c7bf2456273a710c2190c3938562ad95028f430d643d048e58dae1bf44724e0f87ce392a704ceb3297537fe37986f51a15303e37a8c0e9bc70d5c0694ddb98fa237a6eac411276d37162708d3682430404090476f8ede297a6e1cdc314c10d461a88cbc9b0b0eec9f54c7783762d225bdc58127652d263a58d14934f147c4d348b58aea22d25a2c74f26951da614091950ed11fa616d819b1a820bf2371c6cd2639188e8f7812c8b370d4c19893250b3650aa096c12d14d516661678694861f15942a7412d91020c3c36b812d06620d4c2cc932528562dcc2cdd6f3244d1666440812d06a657b419887ab1baa2994165866514ce4b940f4835b01da0a12096ca65169629946c285991102166c1ac87ab14d2281c5338a6116f6188c36d812d1b8a1b8a2cccd8514ca1664440859b285619b45c68a0714c629a42aa97348b370d64992873f0cca2314af645998fd22992096c73f264a0bfc2cc859b183604b2440ca6b168a378c6ea833311022d146f18dd506662d2432b8c769bab194439f830f0df61cbc476873f061e194437d872f1892195463b4b458e7e0c3c37d8a651bc619446ea8ddb1689375637d873f0cb219446ea8a5c9be30eec08691789bc7299450f953d13d9376e19b872e9bab00743974c758c5631d26e7c2392a411e8617f87a09b93135c69b4dc594d625bc2928a629b87156452e4dbfab361cda6deca630aba29726dbc0c322fd36d62ce80d29b5736ac6da847708ea3f126dad0f9090a3f1a6d5cfc9220a11f487d46878b3a1a1a6cfcfe5217a05ea43cc36910f136668ca94669b0b59c4187435bae420d6a5f2c1bd0b890c3e1878a5e8fff137cb91430fa7620c3a1b3cc470d310c3e1b38be5061d019603287fe9b030194a194d6980ca5122482c0651209139e03284e689cb019427248df80ca237a45ec065117920f6032883c85d30194174422580ca0892661c0651985327e0328c9e8a77019429d430180ca0c026aec0651b0924de032893690bf019442f47a180ca1e82462c06511890d1603283448fc301943f0420d80ca083214ec065053919ce03286729a7b01949f84d3780ca57a2695c0652d5105f6032817c86b701941ad4d2980ca37525fcc06517f101c603280709a4f01946944d0980ca427a682c065210133ee0328ef2825b01940964cbd80ca5692161c06505851ee603287b8996b019476f435d80ca0d72654c0652c690d46032835098fb0194a1b4c7980ca5682637c0652b15318e0328f0298c301949ae4c5b80ca4d9262cc0651c51315e032929e98a301949364c4b80ca3c42623c0651dc9308e0328ea6983b01946f14c1b80ca473a5f6c065231d034e03280d28063019401848cd80ca4542187ca6b061e0d9c4668a650ede2d2c5c687f911764cb4afc8a6690cf1994aeb4367a7620c3c433806506cd219e4b7830f10ce29ac97d8a1e90cf1cfc4338585297d0d9e2c58e1f134a0d9c1208ede97d71614ac196010a992d1632d8b44861f1fc418748ed8cb2194c625476f8ab6298a39ece670a991bc68f586a32ab50e762ca9324861f1bc43768a5f0de20c3c530873f143e298c8c0839c861f019437886d3061e198c2b5876f20de0cdc476873d2936249c1b58ea704b123b603286630e7e1644772869511da3b7a3f4c7e916fd1bc63788a5e9103196c50346f19102299453086f117cb53ac53546f18de22d2e3298a688de3155c3784aeb95d6028a5a3c56b0cc631ac2e2846301da4e542588aeb80464642440c84f061d219e2ab8a60909f15ac9c246f189a6287c5c68a6b1946420c2f291ea861f4ec41878a5c8c0718c43118aea861f23345c6830f18c2314463395ef0cb2157c3fc88bb109e3194a8e862318c653c462f85170de10c3e5f288cd0ab22fac32c830f18b2316c22a85cb22aa08e45a38bed0cca575c62b430f919a0c3c9b9857109a619642ac8b8d0c06115460b853910ce575c43a866526622d2a301d3730ae215645c68c83182253c4637430f919a134c39f8b8d1102306c6418c7f0b96115432c855922aa4e0cacc830f0c06459a60dc659171a305c60e4881879219642ac8c1b110256ac3934c1b971a5cac63e472788aa1c9a5f6cb8d26092fae2ac8be5119a2e3462a8c7909a631dc32a84552b3245ac2b8937318ea1b6c2e78d3d28e92f965f38bed17c62f841e4855f0cb22fac22a950d17ca4e0a60bc5cb08aa134c1e4855f23d65474acc92b50dc234f25f2c66d134a2f92605c6db10d530062b193849763316caf88c78971b1bd45344b7b943e07d45324b3582e20ee2577c58524a92bb6331918295ab1bdc8b44acf87b255f2564c3811b8529de10c861a946721f44b849eb8e9a480a4ebc6630e5d26a6363850e934f04449a149a38caa4ce24cfc35905f9266e2b2919e93331c4c34a4981893e100a4bdca2d12eb195443549718dee59ca47dc66b050901a64d68d8a80cb23ec0348065089d25ae3a58694928315a42dd493f8ad2) (ReplayFast.packedGroup 6 0x39a460d880711d12d4e3a685bd1d363a940da867f17892c0e4ec80670e9a158c7398581297251bc6e947b98e9a3bfc3dc8357072927664ec806707662d544138b61299e578473486e122512bd62ad855f15e9276641383f30172276256dd0852366156453f4acbaaae2b2a4ecc82707e6019c5b089d915b61044afe8ae5818203142d04adb904e0fcc208958f0a1613842bd49d9904e0fcc20893b4904f209c8bc49b785b61f6e1a687da904f019c3a683b3235e3d6c12188270cc615b434c82cf0961209e7ad882700ce0ecc3a68b550ae22d8473486f30d963c3c74985531c9125b6aad8dc30c6a18bc4fb4827a2f20f541f38c7d136e019c8d7896d104e24fc4d9c1bd070230743494827a83635c4413496d87be46bcb6383d507ce31f411e882788223d9494447db8456489a3accc1b0d311cae36b86c90e161402096c6d70dfa13643644067825a37540334631801a1e5230ac6d7088e52d41ea8d088c271b5c4668d088c2311446a1815485571f6c225412d80ce04b40d9c4111c5e144415c8f6509c6137c2f096ab0c3a4b5c10c8197107a01f40aa8d43089904b603384111352019c20881b3025a0aac30c86df060e0bdc9da941a8c0b03ccac742ab8c0a0aac033460580ce1b7c20894232bf50aae30a8613089e52d48dc869283a70d7c1b080d28367019c20881b30d8e144a0d9c1d30432019c1558613036514c600e828289db1c5c3878698836710445ca86b90d7e06ca155c06708223c7a0e9c06708224ffc30e41b3a96a237a096c0670173104422784472e3e52d4742857b005e2412033c0b9025a19b4033867d1cd23c742b88f5a825b02e436f8299025a074c7ad412d9ae64fac2df83f6817302e42b88067025a19b433e8f1d1cd104b605c857103661b7c1558e690e7e575c0968eeb0cc618d43178b1115fe2bdc6988b0a855713b405c85710366019c73b86d91dee235c6fe88b90eca14c416982db05de2dfc71d8a3f05563822298c067017215c446b83390bc214c427645e3988e1a4a2f0c6c30a121862298c2990a1e105c30a83270c0913b605c85710366019c36f85311cda0bf473487f12bae04b41b189b10ca2198c31a862f175a2c4457f8af718222c2a05cd3731cd21bcc0d98067017213b433682d305b639dc36c8ef722b222e419e8be10eca2dfc17385e1104e2b6c3188c0c8bc32b742f1861089db02e433693730366019c27686170a16134426f872b1dee22dc8ab88b9109a3c7467086cb2a0e201c2f08b031982194cb6e8cb68bc313c42f0907f0c6a27da395ce611cce394c4b68c69190a31ec3298d508c2318d45f344ed817219b49b980670c210aae2f182e6838f009c92540b9ad3e1d6405c96f90a22001c0e382f102b608c66258692838f02e428686b90eb21afc28880072df2086c9b981b300ce13b40aa81a10d263bfc07a8d69065239a473b86d9038e24d49898a3f04620aaa276c753021a3a542798e611cce5a0c72940b9a6e606cc0338e770dbe0c1c2768ef7221a02e446144ed9cc2399c4ec8e151ca506ce74281b30d0219fc33694f100ce13b44d985110c2e1caa4d9ce850e9615c42c680d30372171438e85530d32311c3758b5502aa043478e944d1ccd1cae33694f12d3e184617e833922b239a2303c97114fd16fe3a5973689e7445c0e392ef214906ce74294f100ce13b45bd84f31732399ca8d81b30b121634751821b0a6239b20d9cea50a1a1444b7c875909a2086c00380d3036605540868ef889e72dec74294f10e9613cc2c4858d1d46086c29886071cda0a84a8a86910ca219949238ca289e73a143a58ea50a225be43ac821b000e034c0d985bf02aa154c08684f3289a323458144ed87e61b7c18390fd0e7618c431a89b3189231545fd8b9e80cf1b7c03386e109ae1cac0e9867d0d0213b4b518ae5276e18445a992d71856065c16e8c7d117a382c027815496a71b5c8d7811d19512b9626b84ed060e0bec0ce94e906d9074e14c81d3276e105c572821b0432001c1748e0b02aa315c4cc4ae589ae181c30d819d0bb20ba438e85652bae57220e9c29909ae0c1c743850f0c2a074c36b850122824db424b8d088e57019c7ad86e18dbe3a44a1e863115c9019e74280670ad24cfc6b993eb07ee359c174821280cf3a14a78874b1cee1b2c7488067171a2d4c5bd86e10ae216242c6872b0cda1a049eb80d311b6455c0dc8ea90b8a1a642a982cd16aa201a395c58d0b1215c4a7880671d46086c30383391d3e47ca370ce8516a63a445c694f100ce1d2c37086cb2df23a2475285112d3e19b434080d30c2e16fc17e855306721cac46d880711db23b45324b539d222e34a7880671d0a1d2c36f86cb060e3a3c336867f0d0257fc75385710b1a16049eb80d311b6455c75488c50d321714166855316a6201a754cb8d0ca2370c4644ea78d0219fc75280d30192144430b941e9d4b1d2c9fa8349869216ea751c74b01a61a3c0dc871d0b89181e29882fc80cf3a4436f860700cd3a7e19c88e10173205405c4e918c6a18bc28d8afe9d0b1d2c7424e8f8dbe0c1c3a58e8704361a3c349871d0cca3a2e8ec85c49d131d2c74d4e878a620be25ced11d17393a163318c6b118a2d225aec6d90aaa15d45ae49998e3a26625fdc55f25f52f865fd862f17c139d66b983f727d539b62b8967e9707330c2824b7f96fe))) (q (ReplayFast.packedGroup 6 0x3bcb1c410b820a019c31781b3001e019c330853b0bee2284aba86c30fc200a4085814f08a1042e286810b08a2066c03f8e830b060bf462392b1050118be0338105001e2c0c0d9863b16fe02b65a983d707d21bfc3f086d516123a8445885f3263602b465482fd03a60d7c03f862f02a92c261f486610bf21b0c67d902d16121c4c59a95c896a71bfc33086d50bee55d43618b5296ff2c0c0338105001e06cc5bf863987d21f84330829d03fe1f9417e96092c3a1a4a14ec3d70cc217e43618f6508d640b458484450e26572431c81551b6e476414e869296ff019c08286610daa17dcaba86c30d7a2d4e2e98ea11abe114231dc067020a06cc31d4b51997e18ac57e4b09819a492c9fc4b0380ce06cc08282ff0c7719843f08634836706cc03381050cc24d8464b8aff0fc21b7c5818307092e18ea581c067020a0ecc96741b3820a019cb3781b295ff11142c193ac95d72d4428b8b4e95d319545164adb8922550c35349f981461fbcb1c400f918e1af436183e10f92520c3f086d508a2111c2c182fd2daa003c1398693097658724ecc661278a37342fc440189ae599a082c1050736100214ecdb7229a0a7434549b3a99a0a024b6cc7d251123a626b872a8f3f1d3434893c500b631f43cf82fc8d2319843628690914f59742fb86c30baa22f2450c6c50c691f9e2ff85f907e233ea3dcc5d72cd617fa3cfc6610fca4804a2381fe8d23175417e920125da1a423acc3db27891cee18381c302463fec83c94770c563d32373c6a7294e1242370c5d30d6518d6b1087e505f118a614f96ce873718d431489f8857b031414ec0cf0389041603385d12cbe550464b805b0cc21b54082965d09ae3d6c6548c7d2b92067414e41058dbe019c0829541192e016c33082bc820b1744b2f839b2a82325c02d83eb07b631f408285190c761bfcb6c879f17aa4a4a31dc5d10daa33ac05695fa820b550464b805b07b631f436a85d119520facb2f839b0cc20a7430d8ec319d6237c08280ad291607ec53b8d2b0d0218bc0aa808525a203045ea82591bd518be0ca936f2c1a358c6f5461b8cc21bfc383870b1b7638fc901849504e6492a14ec2f7053a0bf21cdc74d2a82325c02d85d10cc21b54b2f839b057a597426b8d092db20d5c3ac42bd87ea3e0415e439b8ba2597caa08c9700b60fac1ed839b0a32186c2eb879e8c37550464b805b07b631f436a85d10e9a198467580ad05f20bf41be8698873731f417f82f71aba0d5c1cd459186d6164439c46199dee230c40a88b90ff60cf4416963b139d185632a845529ad180e2ad855d191d14ce336933a89f3473467544f382ba4b52225c2db089513762b1872288972c2417e43018cca0d9a033c067060227dc3158aa288274bcc96f827c839706ec207839b0b7a12f40e5440f8376456a1c1c6f9181d0c3eae08b0a86031b7c37341dfa81612d434b40b999c6180c6718c7515d1019e033874d01720bfc0ef835506ae0e6c33f868f0d261c741c085c500ce02e417f81df06aa0d5c1cd841700ce077c1c1874d01720bfc1aa8357073619fc3478663299e194419c8b61082639a445085711e3d077e033874d01720bfc0ef81bb06020e520efc06701720bfc3a68383061e0b3c163840f01a606c41ca965905ee0bec386871b03be055c012863b02b5104e05c8e4100cd103e03383b3040202e43a682ff16c219fc34787e70cc6103c73486e107e6104c25c800709e5103e2078413acb218621c1c0670e9a02e417f83830182033c1ab81b1072a1ee417d96612cb21c3430b8157023a1854042815a87071b5c033874d01720bfc2098355073619fc688868f0706047408d8d3d0c3629dc30c82f31cae382a1cdc74d1836034c6b1839a8827019c05c82ff061e306c33f87e70432112c70582f7082653f2225c0b900ce0bfc1878c1b0cfe1d3434783838e3a3c3a187c74d1ac60e4a05cc30f024602e2187c30f0ad2019c3a687d500ce0c3c1c1893f136614ca1c1c067061e0e0c3a685bf1bee19fc60d438380ce02e4109830f1cea084c2b486d7127e14cc70781bd2b5a047c63e95fd05fa08f426e8d6e861f019c18783b3136d0c3e18780670172048c331874d0d1e19fc34c82cf104e0d5c1d9856d07064b3424c43838ada1b5c02c84fb07b25b6463e83831a8a0bd2187c0b900ce2d8460a810d0d960ecc5aa844b1cd21b6418786e123be22e445d884d15b618d4317873b162213e457f430f8896019c187835709ae1b5c5b08e690db20ecc5aa80cf182a02e4086874d042623a4b138b9d0a1e229c38e85530d1e47841698e6491d32d54109896d08d61a5e26c85650c71112e05c830f251e10446ea844b0ebe23a2187c0b90246135c03380b913b22d843a6812904262bacad68697061e168234bc21309ae4db4062841717da1a5cabf4aeb817204a426b806716c2502cae44adb98861fe24ecc0b91baa048a474d6132d62112a413c74d18365c0406940b98172198c033874d0766337434c868f059e19fc06988270ad606d4a2e858708c6198c5758542904f019c05c866319ba1d3434c82cf0d1e19fc06983570cda209c5b088e91cd21b8478e85712d3e144430b82fc91d3019c05c86630e9a1a6416784112bf9144e26f85970a2502e603383b3136e276403383b316aa209c5b086df0d9630545818b530ae22b6c05c85890b1a) (q (ReplayFast.packedGroup 6 0x157c525473b8ece27ba378ca830abe29d22c3c1b50b0d187e340861e8d5354e4ab9435186620d42348d5891539184e30989f0880310048498afc8d0b24fc99f88d92b1d019e2b180668c7303b414046358d2e46ba308c5850642505a139c2730d2517ee36b8dc8885f3d9c7b4842f22011526547855914e9150e37886a909e110062ad89f48737156c550439589be34da1c7c9b304f90c463a58df6861b1d341c983950362306a180c3630ec10aae99082fc80cf1b0c2c2854915dd00a6979830c802b0aac9d6400d80ce003437d802909ae1b54330965d0602465400a86d507e217cc6ed401580ce003401483010e7e198400a920308a2229c040401580ce003437d8029002a1002180c6fb002a072eaba810587ca100200ac4d70daa17446748ceb002901c6a738a22805318e4014800d0df6019c36a86df0cc21cfc39a97210c761f84069869906022d9c8ec80f3177601c408285f319d618d43088306820b019c00680290cc218ec39f87350d325c8406980f308a101c639f86610d1e1f8464486c305fa1ccc286402983960034082836306b218e40338c2700e21bec36a8543077617cc02d8a2d170e0c443648d21071e237c26880292ca631b4a8291eb0cae0e6c592431185ba1e7a0e5c00d0c72019c39f8c892aea0ad47b241058c72072c082879f05ba075417e4105801a1cfc0338661020a17da0e5c00d0c721cfc0338c89020b1b142ea831080e3003437d80670daa1b7c342807109ae0f94b9d85fb23821c748ca86c50ba2229c37d8e1d0d224804a15407183961a1400680670dbe198439f87352e4218ec3f080d316ce480c3478bbb0c6a0bf4183873300e2072c00697210c761cd406986850e7e019c9018b67060203bc3f3810501e611441dd86611776476434787e10d960bf43f8815506c61ccc08689b10a1a46242688c8903d20bac3fa87f710a613dc39d47e78cc2231c1f085d315b5072e342800d0df6019c36a85d1082233ac9d6821918c2072a3dcc4e32ccd1cee5a787048d0b019c31c84010d091a4637d899f1c391a1600697210e6a18ec06986850b163a92342c639001a1cfc34882b500ce198439d8c8b1f02142c3cf8c890d8a1a123cfc00d2e421cd439f805b060207fa39dc63918da003439f86910776309cb9087350c76034c03386610df61b541f783db18fa1a6434780ef0e7607a42f98ca90d9251f426884950aa631c239dc6b319111a4603386390a851a1639f815f05fa19fe399868e8c770da4342933a802b0054007c3dd001d00562e891c30bee5b9c00a40298daa199c55f8029066d18e6006963700cd18be2ca8e7a880308b4200871d2cb918ae16d92388c3739cca5c8e36848353542b896c080e309042de807105f9184e2af89ee8bf717ec2ff86c32afd180e33489368b8317cc46f45bf8dea2c82186c21d053e09f20e5c2ab0bf5005636a85f70e121c745c1400f8ba20fc4309400d80ce003c00680150a76072c0338661001a4d8464b8aff2b1d072e3a5866109c614342c4902c802b019c330800f001a545c3a593151bf2005416892cf229900560338661001e003400a86030e964c54067863905fe072a14ec5630b0d00563308df9192e00549ac400d801e1d2c03386610dbe0a742b4965d0b7e31f40069653119a0c341d98699059a021418384970a823b0c3308271070f22842fc430d9c1640ea006c00f0e96019c33093150d320a742b48e8b0cc21d2c98a868f0d3215a436a9225059e1ee41868bbb0c0612dc25e800d070e1702301c6610e9640b22c3c5870b8116fe00f83f10b7e1f9a186c6610cfe0c3441345bfacba1b542fb86c30d7a2e0a186c4d701910a76033800f0e96198414e830d1f0216fc347861b053a019c330800f0e9618ac0fe868f061a16fc2fb86032c1e33ea315c00f0e96019c330868f053a0c342df8f810bfe186e6978e7d2059180e33085f72c3a1a422dfc0670cc23e043a585d113b2480c0339541075246c433f9607188d0c363a586610daa16fc6fb830d0c0612dc81646038596462c62982750af10c363a58df7059616fc36a9541192e19fc18683db0af2186cb13429d80ce003c3308e85053a00bc301429d80ce1984007829d1d0a3e043a5868f273240b42c4850a8c07008c0ff965a8a87198437085f6853b325c9078c970cc21d2c34c87ef2a82016c2e8965f0daa27646548e970a8506ce72585650c5e1432085c19d0b41041608286030ab615743158af0820b2d4457a855f0c563282007c1b3020a019c33086df001e042c1f2967d2cba55d436186bd0fc21b5414e8e1c8217003c082810b0c73031420695fc82bf0874900815e821706cc00786390dbe1cec03381b30e9a042a31cc20f0c5618e45a88525131118e628b95e6853b1f84330879f0c6a0df44f5410b8cc240b2007c10500ce198400780ad87ca229a007cb03036604140338661001e2b34584934c801f2c0c0d98067020a003c3f086610daa0a7408583e907ae17cc65480ad0a76594c45884e30a1a0bf4317c19d2b9102b633087e10c6a02b431c429d8fc219842ff85f92c964624816862f0e2a18ec33085ff0fc218d4056829c9613033c06887e10cc21b542068acd25be52d4288890509c6137c17e84bd215a522c77f8dea91634b7c979920125da030c6e889b28c773554142828321420b3462c462f97d2) (ReplayFast.packedGroup 6 0x135c7ad93b72c361b841ee8cbe86af0d5c1864dd38dc23222695c23d06fa125a57cc1bb1ba634ac0ad4af595ea47c457c4ded85fe22426f5d1c705f5097609190eb215e3f5480d825d12cd2be657c8a7083cf0b740f34ddb8ad208b2668c4d71bb63c3a2cdc74d06620d345b983970b3632348d28cd095f32cc44ec86570cba570457c4ddb8426599a6ebc34d2c51374e0dd81569a031b54654417b9a0205ea451c3ad11452fee5fd8a2c9ba32d9c5f495749b9b0eecaba4dc9801a420a538ca711429371625d84bd2bfa06ec2de4dc38b2a530a6e0c0f30509340e4da8a308a87533c2a18d03151510be3098543085d36d64f7865d13c936a637b8a9698bb5d04078815697eb154c9c245e38c8a178a1a8cccb0c12030c12a424b84960d4226ec74b09b92cde97995b2938f5714a8b44f18e0613c45a749b9938e317428f89b895ef146c7944ac18db21bcc6ca886b11722b041648659157127664ec8bf5166d2b06560865d15ed363e7978a36841f420c605820e87731c4c1dc4c0997ee11546044d8d91b2113a262c66d098936168c58c231a2935c63308df8985f1bec6174d638dd60552130c2612bba2e82618cd3302e91ce66128c3d08aa30c2065d3a301961ce26afd1951cc534c6a6496988677199419d4ced952a156453d4cab83e234c2453ccfb114d22c6330873f19da22c256dcadb15312b562698ad484830904a874bb199562ec266fc6cd19bd1a6e22a869a978b138c5e2460b8c1617126aec6f90dea304a6a8cd67075e176a0ccc1770332066c39c46738ce6143224cc49900a2028c24780c52911181e4cf90851176181a6a7c591196930e62c58c3896b32d646a7454ba93242b42a545578d4234c21cdc39b151512be50585571419031e25780c6834b29640d28a9e9a9f32b432e8b769a8b033412794b0989b320c626845518cd34f632e8a7499a31a2c34a491b99aa33443378cd8884f1bccad844218842552c69e912b084a4492210c91b0842449c21391229a7b10c420f913a99973c1413e4cab9a7a32ac6654beb97d62a22655c3c3078e32aa69ec3c5078e324a2a8c54b0aa21c74a538d8c92e7156c4b949dd841e277226ec6fd09b934c636694ac91431bcc4504b99973200c213dd37704f534ae025917c9a23395c2874c8f8866323c1fc4d0183361442671c58d0b12306a66ec8871ada10ce66e8433088610dc21e8f74962f51c46e280308f3b1e7458b900299bb10cc66e843908623e1a66ecf79087e44aa660c02d07f132fe27f871d0bf932860ab939a8867328465f8433086a3e2a65fcf8508764512651c6610baa17f2452c05b07ed05068648141206106a645281a901ae3f22650d131224e11047bb471f858e0df4127871e993701641fc4c8f8752221a646c0c3019a0702217cd03160d0996132930e885310bc7b6910b0852440a645cafb08aa2c325f5c55715292bbeb0f82f892db33ec4b6473d8aba156454646078c0e29ba0bec56b0b2218ec0be4585946e156451d446b8b22158c152858515de1cf425b846b17d600b40b94c7b944a155c5114c7593e6155c4f842a586c60a92323c883112a4da4994864698e338b45414c6d88c631aa634c6db0db2209a631ca870ab62a7233cc6e5117222ec441867898ab542c26f8f5698a74e247a74c498e96389c5a34c438cae420a303c6550c0d30de3a58b46852b3b243238ebf052a534a613ce3111ea1cda59bc655166d30460718072981f28842ac8a248c23184436442e186660b82606c6f50d9652ca170c2e1049246a4699806097f71bd44354be79b0a4a2a5f0d1912a152f36006910e978f199406182cd1b8209f25e2d1cd2949180632b8600977754bc40347bb8b3e36d20fcc7bb03f12cee3118c5c94e3195450449d997ea2cea3f4c9d914e1161e2b185868dc3174437045998cc616623efc3610fd118963689676817302e431240e981d21f7a11fc295047d2eb606b8c9a86971a7c1a548cf8166233a00cc4a100312cd60738b34835b039c0d64b9f8eb2318a53bc5d914ed2e762c697449733159c6d445918e8216423acc5d30eb1242e046890a91eb0c7c47a475b89b6363a141c70d0e120a143ad8282972b1b44a4a4b838da24c12428c3232de5029e053885096ff1bd476c43458dae0d1233cc6cd0cf12d4e24e8bcc879f1b2cb6d403980720f3a2e1c65b0b8518062ad860086cb03341b24b51853e2eea262c6f509890d2e380834a919f02c446740e581ca37b2023c185008d00660c28018966b127c6eb41ad830a06b2592c6f9232d2c862af8d4e8b9b0efc2e685e892f330dc3298a5312f2069454c4b098e9655da0efc6650a8104a634b846b019e04a40ef46118d8e1844ac14b03875e0fee02c83fa95fb1b241d784fb295d271e28d8527138d0e5637e839495eb30548414adb8aaa2a3a55fca930ab229e2550c6f90dea290a542c3e527d529ce388871504f9292e086899a93f32a142ad8a9a93b3155453949b39446157c510499f950e157c53c45bf8aca5cea2a7c6f30b7d15361f2957482df05bc2a7854d0d8e42822a7c16f0a9d262662382651a6524fe069859f0a1924de5b3835a919b1be437a8ade916319843e483e1118e37dc3f785d30d4d229e63093c491431bd4afa85171a01209e669851719f91fd65e38bb48fcf014c4fc479f9516157c53e4767949a)))) (q (q (ReplayFast.packedGroup 6 0xab4841953d062613bc57840c7852a031c5fa879e818f0a5403380c72bee29f2063c067001a29e432980c705590a56033800d052a1c0c45089b2852b26d4094c65314f1031e51b8a2114de1be418984ef2105019e14a80c702520d8c37f8659054a1574033952f2a7a27d2033c5590aba1964006874100ce0bb439b8abf0bd21b9433685cb08f23b1a152c1290cb2003433c83bb052a031c065c36305b6392c15291790e26032a152c6d706c60b6c26b8e4b0e261c846df4295818e04a414a85590abe533c1528a7e852b16144d980c702520d8c32c800d0cf228b437a886b0db61eac47f4129818e0b6c32c800d025215742ac83c908d60a542f483c111664a2c36c95308bd32afc113928a878300345588d9511722b8c0964295801a1964ac081f72dc215642ae830907760f0423c85e90c0e54c439e869112121b646ca899b1172043444a93fb05b20a52303c6d70aa62c222f4ca0d285a283a235c659001a28c4a978c0f1b2a136445c888308d617a42e3812c88d70eec90c43c98c0e184a094c00d02521d9c32c8d028253003438f800d0cb226d4a9e867907922c1a063c6591102031c37d874912021564308846b02521cf2235c00d08d60bb455f86e52516172c4f549018e9222043b3c65915d11d2606387490ab2157ca67846b14fd1d264408585801a1964a9e8679079227c211dc6a30d96168c3a0846b044e1154a6f916a818f220400682c9018e2bac2ae85590476292c2c2928b0db2089c45995308b0b1a444598abe847704a42c240c78cb200343b3953d15d65b842af899f0f3e28e447e89010db2476c19e811304764fbc44c8749030a031a3b3c6590ece26d452d4881801a0b242a18a2d170e2bd457c88812a5e11ac60748818cb2003436f82ad10d60f144408dd514552be64d982ad0792288a57ac6590e3e340c0948c0e80cf1b5c03346118dae16146c7806789b2019c3084ae9801a2ba2525c3bb27d654c439e8a4b27012bae32c953d001a19e418983bb021a45e432c800d0cf20f244da8b0694571b6c5154ae98cf237c4189471f8cb226cc4da871f0cf12b5e5129211144519e636586790d421a7c98e4ad195d22ea2567c9b515ae0c4a207ce0f15f2103c3908b44958f1524189c3130d3e1aac9fd48bd8bba22f23f4c73d0fd12b0e0f18c268f7300b43dc41e78bb2079a2c3c74f0b0d16663a6859889b7136c5674ac18dfa46d4929823d0df612e455cd1730215282637b8c168c2b1bd430a41b389ae06ca490c715168d233636b8920864b4ba4192485181ce34923d0c3a116a5179e2b885e6807310ec01c462f8c520bf2164c00d07660b221c1c353048e57b4b7a8c230d06511a164c2c90a860e0c5048b6116aa18bc3d0873b119a2144b708b83158521466058ad08f432d545b0953d2a5e2e1c3d08c0b165d18be5b0932528560cc49138b730fbe11a465a8851286a05d438c862e8f4307c42ab43838592150c50487a116c227dca998b5515720e0c365886b0e0a1a9436d87f72b262dc255ccbfb0db62f2a3d0d32528560cc49138b730f42214436b812326fa36ba550c65d16492826b9882c893d722e445b83bb17290b261d982c893c7531c55248a1aa7a184c4da471f87922ee2104c2ff0411178e16588f28593150c38f82c90bc62d6400696e12a7a2b1a2abc34b0aae21aa2f1ca3105931c7c2a182c9001a56144508ab916aa178a450d58513ca1964ac285e285931c7c16489e3001a365445c88830de6279c9a783bb1141278e59386590bc62ad2164c71f0a860b2247fcbab07922ed2164c00d11fe0b24ac285e30cb22822164c607001a365445c86f30592280238fc5431552150c508871f001a365445c87650db21bcc69e886b13ee28a42a481ef285d1c7e00685430e3d271eb708a3091ff184c56048bd87920f1459d48a1a422303c16445f1879217c238fc6f11a7a26d2303d5711365178ea9e8a008b3726d4554400f8daa1bf426c921119d2003a2a1cc97012513c627195c886a3037447f424f85fa2cdc4f141cb80a20d42049c1cb012504ce26b88bc8127024c00e824f0266251c3f8856e8267024cb25801d0cd204cc6e98c892aea0fa436186c52312332c566819d0bc658a2217c363089504ce00e866900520bf422586c5178e35545f4813284bb558c516424f849e024c334874b1912545c7b284bb2059024e049824f8df61b543308c890e7e1b0c362918924061a3c31493c8812755d41dd8093299e003412e824e8127024c217447b8d961b94303886a885f19844e38d7084bb31a457588a110d5093e37488b90eca21341278543166213c4358959314e1093e6da842e841f03448ff40939ba61534107809313d60df41a68355001a19846e882cb2c9e3852107c0931ba627ac1c0837d08f5024e6e9854d192e24dc6e280931c3a2284a67800d1ba2346c575820e81273714a6780930ba24f94b728651136e2a846e440939c5a00340498dd12c9618ec68d824f04b9024e7168dc5299e003436a866119123744b2580930d8a346c57a871f0b3538b66e294cf001a38749f28f0b0ca2420a70ec2ff012719843a68c892c96057c0494dc59b8a374a70ac1232c8238526e2d7310e9e198464b8b672a2e37148164e1592ce3ff2707c2ff037611ea4e9c5210a4e274a31ac3f107ba25b2094c635235e48441d581289c13) (q (ReplayFast.packedGroup 6 0x38d419a833100e25ba420082d5102627e4ac987f7118608541d342a9855238d419a833100e20f0c5b0839a87875ba440986ed2c4a0034b0581ef08010e9e376962485530aa41a4c01d10250aa620087150e0601c415485df2a7a475cb1242a984ae0dbc19b82db0e36541c2e88d2085471af4a2886690eb25b942fb83e105461fbc90142a38e1a0a8c04297430186384c14042a38dfa52a413fc23d04c318c41788496845f1d349868ac305f9088e19e826083c31b542fe87090d91045611185bd0e9606d463581e100ce04544a0822f00b63372117cc6b036a16f40f08067022a10ca111c74b0b7606d40f08c6b14ba29a4006865504463a946a742238aa616520f0c74718d629ec3a5894118d606d411185dd1762512c0f081e90b76158c1178b21155d08be32c8cb91466221466a4223945e1d2c4a0944b036a16ec2b1855318d616f4553822f0776550413f82231cbe2aacba282a314f60f0c53542a38372324c65a8aaf0c2a3362111c74b12822a240da8a6b18d61d2c4a085bb0ac606d4117827f077655040f085bd0cda0f0c657822310aa223499a851d083e10dc4de9745037232d46588cb30b9e1b74306427f997232741e18c66845f1d2c2dd8563152a1bdc3a58941289607842dd855318d616f40d0866d045e397c0dd8a591512134c53d8aaf0caa115440388c9100a5664407880b10760ddc1ba864b0efa1222117c553044621548588a88844707a49fe41e183c21d1c5538c6b0e9625042dd81b503c21d1c5358bb10ac619b41118ad317822ebc31987271459088e635874b128206d40f0874714d627f431981f3133d07863a581b50b761c7464b95750bf234bc9ff41b58e9616ec2de81b5037206ec38e81e10b7a1d2c2dd8c6b0446336c0da974504fe1c8438e82851276311a111c5bd036a5d143a585bb18d61c8438e8447037212ec1118c4701a60aa431c4223837206ec0f0cdfb1bf106d63a585bb0e3a37e40da874b0b76158c635894104fe078422391750246019c15893f5059611440358e8324ca0084ae891d71cbe0c1c3ce8f7b1ffa3fe41118ff0836b1d2c2dd85bd03c208bc38e8df905464fd416881b501a508be25d844683c3078406284bb2bf907863a585bb0e3a37e4635874b0b7a2504091827f00ce0a8c9fa95fd088a475c72f80d3036a0c1c0f08feb1ffa3c6c117898e84ff1d2c2de834927ea09fc040844f23ae0a8c25d8ac901a606d41d3830705f509feba2834927ea0a8c13f851086931d2c1a44b75806e1ada599c5472d412c66b6b8b19179e55a45994b1996322f3c5ba4b7d860a462c5724b5b8e0a54244354b598cae4dfa317c00d2b0916564da8a6c87731984a4683b908dd07ee0fe81fb00610ee61dc8b590b2a3794a8545518d8a18ba1dcc661077217e45ad83b98cc2523436195ad077215425b8c4450a212d6e330948d278a016c6804b598cc21d2c3479387096e4f145bd877e865f0cdc836832e96a7037c03c4595a8b61654adf471198fe321c3378c828447088c2f28b19226e2bea145c71105152d1e287851109be2b925a2cb5b29f22eca58ecb1f163a322c9144557801a155a59bc00d0db221aa597d3990d1d2c9e2ac861495f31b44a6c4af583ea0b549de4af18a124652575c4ab2be637a2255c49d08ea22ba1c6d27d24ae12acba4838c828b34346b08aeb19e605147924aeb9ac2393c78c4261856e0982574c01f19812b8e6a281752375084e1098c7d05f12b2e16f91d2812750140494ac7897a352244cc00d11312afe611828494fb19a4b2448df98fa00c446f83431bdd29d636a86c30d7a174c52d4a6faca600c40fe8b9e94b731f445546398c720e3a525d3b70816382a515c66116a102b633080ac9443136437e86d72a5a56424f5c5f70bf2016c46f43db87b60fbc63e49e397ba369c61e440fa7d2103a4cfcbb107e6429a4c8c623184126160f9936a9027204c507498389ae33a417449779596555c0f88b2a914322844c181f313211d6e109875a92e74e4c237490998460a02480d2e7199523fe2b6848e914307d44c24881a8560d648fd82fb2cc2574428748138ab6282a3cfc2b9107a0864a0f461d91964c3430e476782b6190c0ab474989c200c23a0cc5d02b11cf60cb95c88e3f377c2b6822c8d2302841f188128cf325cc4bb46138d8e237a308ccc30c0f00bca2f42c984020b222f6c65b195517a61dd85ec8b331b3432d81f522c1161e28d8521150116162ee9246870712041c18d1a88f75b845be4479902e343a235c5870ad6198c2cc93ed0962119460d43c9aaaa27d21e0ca0d0aaa283a189c3c715ed0a960168174852b2c3c69a423b80ce07a427540678a86019c53a81cb80ce150c0e5800d04760a541899533136a2aa403385432a662f4c1524313801a019c2a1933f1166043456342a5801a2a6454786f7210621ac29086db14ca3754551423b8a86019c51441cb8476072c033854313c508ee00680670a861bc43658295136a186cae5847b1192202c35080670a862a9411d8aa8852b019c2a186551549072e03385430de200344da8a9915062aa428b90830dee1fc45474129803a0cda063c1cb2c91019e063829500ce0a94a9e873b15d1019e0338128854b019c5104295852a031c033967114f90a560638067001a1b645f38a78818f019c00680c7299e288453c86f50ca6) (ReplayFast.packedGroup 6 0x4fc40d87711b163d3c222814b242241cc2d780fe827f010472c8e5d0a5214ac2d4806715e2432a083d0c70002377c3048fc101ba106c86484e90082430c227849f029641cc2d7852910b621ca07fce8322ea36ac0068ca48183377c06090cd219213a400095fd00022fa47e0841b008211147a78d8b0ee2206c061c00d0a55030686490c7008243042289211088e45d48628475137616bc2d490732196065cb7140b78fa6413a04cc42b219901068638041026a1f0c272404189ca01048608135000206ba04bc47722f5011e06e8cc70129010609a80010082106c21a80891e9d01067e08041091241cc03a848501ba132442187791afd01060208f4f21763f0402384850ef621140b1838b1b3a095c12d90950736433a023d0bb06a23d3a020cfc1008e013402590951fe243342f284850082025c40e83d109de432204bc77b1afd011e09a804680eb128c25090cf06ba432a023c00124c900662428780800301d483980011f8203ac7a78019026a050c7f88051042500660008fc101d63d3c07790bb020e432c03a9073218e108c02390b7003209b47b08b5301fe1dd2023c05d011e0a24428401980023f040758f4f00ba03bc85d8107219601d48398185218e16b425082f90d8a1b1c06a80c31cb2078c1268325063e413c85f808d06e2493a000c107219601d48398185218e16b4250842301aa022c00c84c71086210442387790f6a06b40d58095026a000401f8035008e42547a7808121760acc04c4019a18e12148608019218e031423984770efe431203ac10721960be406280c10186308c07a8fc1217601d47f880b70f52025c12b825b028242dc827818b03c6093407e8d3a812f02dc3bd80c1018603146118fc101e23d3c01a8019218e0354735878b012e430486284730efd02de03a8ff10182030c0628c231f8203c47a784232576362c0a390c880eb03c407a8019020e432c31b904f031643d417c80c1018603146118fc1011603c47a7803501ea42ec86381072196128421181a9051a0a2485f88f5216d006629790c7020e432c21d813f20e603d407883211f82041c8658349016e0c8c03a90c3003243121a4c0d5218e108c08390cb094215f44128847099904fe86381072196128406a85ad030a40c42be884b0f6e06ac09f90c88643431c08390cb01da41cc2d680eb01aa40c445487e30f664aec190414185f21b1436380c31cb2095c12d852c820f0be486381412182156c25d8f4f2e521dac3ba927d102e20e4864903106921f4c85f904f2e5a041c7f8859520e616ee31b852f0a8e37a486245958b5e12ac18c90c48977156c0a090c10846431c06a80eb01e23f0483990c9206216bc0c0894d1fe2012c25d877b251a216c3e98529209e13a4a18455b89ca03c48398489891243220a0c14105f514b619290b686433d3c2118d8b16a63f0407790f48283431c81890c9219a108c2ad8f4f02820c841a490730f4616bc41f800d0a59156e17c86c7009e143c1d48c7c86930c846d6907286430be421180c50182030c6118fc11b161dac93e90310fa60c8482740e580ba03941a4451d893a4312272c1411e9d12ee6bf90c688f34314297849d08f237a2244c13f20610d4695d8350887b413cb6490c4887716a4864401981e23d3c01a80f52176006486384a10846035421d84c7273a210c7b0877902c6095c12d839a8877431c0628473090a565c8604019a19e10ec85d80f520e6018c21190c7087a22b44228841091221b433a80188913108c94e8da0887b41cc04590c70846214221dc08b00c6431c250842301aa0a3c07488411062063c818440184da3b321a8cd971b110c8e86390cb0942108c06a808b2062017c0c7840080eb3d3c01a805d2176022c86384a108460354061847706a2131c9ce825704b621047b090b70eaa01d494b904f064642fa200c8311caa210429784c708e611dc2004423a18e432420fc43d219910068ba90c487df10ec86643c3888643321d3cdf30716095c12d90950737108c85b43499082502216ccdb11b5e1c8a131c1ef2221090615b81ef0e0622e446187dd0eca090413142a9801a5b8211ac63b01a501c6a8386fd299e154c11a87452c4a0034154881300e20e6c4a383c280e30aa440995070dfa533c2a982350e8a58940068d950db222dc8ab83490ae247941d38e3b0e9a01c41fe82d8874f541c37e94cf0aa608d43a29625001a0aa440983a70787177cb708070874f0d2416d95070dfa533c2a982350e8a589436c800d1b2a22dc8ab857123ca0ce41948e791d86318ca8789f88693541c2a987fe8553533ca8383490bbe1bf42a982350e8a589415480708693541c37e94cf0daa318c1a489f92a8217443ac965307de13946844349aa0e1bf4a678553046a1d14b12800d128e0e6c6ca88b9112a0ff43a687030b9e19bc44c8649067248cc71d42d98c5e177a154d571080108d60388349074e0aa44fc94cf08e6100415b81ef046a177c2e486272852170c44487f70483564c17582d9078508d615489f9074e10040f782b7299e5c143b7862d04821f2c45c8235042a01bcb1286ef060619e2120c2a913f210041d394cf2e0a1dbc31681ef056e11cca8385530e061f743b2889504c6564c17582d9078623846318bc309be09041cd43c3856e20543e78ba113c208d40a181831b22156c6e343a78552))) (q (ReplayFast.packedGroup 6 0x40c41ff80352182002402085110b021634030904f0356431a034c099219100d68638035218643240208001093e1094034884510824aec03c90c5012e3f046c58f4f11a6052c81890730302039204bc48b0c1101a601a90c300d2025c8648425093e00242d180b71e9e038c2638473089e52ba05bc0352186432400088d302960cb48394097a192109424f80010756525c8628079108a025c7a7974102960f4c8398be904962cd204bc0090b46038c0e0824b098d01e686484252e2d01a686190c9084a127c00485a3000201a41d584db218a2fa47e080dd012d01a627d84e921864324212849f0012168c020852910ae216c92b8845094a43142858581096a5a843d684731f820374263403580b2432400485a30082000403480351e9e111404191a31a8613a481890c70b7a04fc2948857173a160493e8061016d00d686380791f8200d403490c90012168c02080d708e611dc86291750d6e12842c090ca81af0104864843f1b161dd441c87710f6a1db43bc80d70012168c26384a10946127486590cf218a0c641d3904f217632ec03a907280f3432402090c701f23d3c071843f0382211495d96d100f242543f790f481f301640008445010901a600485a30082000407c81012062413c0c380691f82182486380ff25721e8c41c81c12e823d3a0e0d0c70002182486480090b46038c21f814081ff010420d84451e9e43340718141108a4aec03c80ff2c0901a68188101209e01040e0841b088a01a47a741c1a0620404827818701f2432400485a300824ae4946919b0f661dc465d907323463d3c1e18d8a82d700242d1804104a9051e6c98f4e828311cc245851d098d048606b80411b1605ac3b885b92195038685b8bad2175036e8638f4f087e4322060c1810fc603943d740bb9b16035c70c40af88e611f47418fc080ef3d3c02080771b160502004d031219202bc06d90c7001216bc6c69072815f036c86381c12182002486485af20e6048420d8041017602bc251849f097e01d486790c32176111486690f51e9e03843b687730ef21fac1d382bb08c23f02004c1c12182431c06d80092062030424f90c3088a433403a90f50dde003458a40c1801207048608059018204848618213030e051a125c4771f81048609090cb032e07048608059218e036c02080010752111425c8f4f01c6034c14393d1209e04047389425049600c2109d0c9218e036c20d8041234203943b5821318223d3a109c8d90013070486090c9218e036c20d804120e6002422290c32062127c0c080e510820cb2072d25724fa272c2014009a18e41cc09090cb0382430486480db08363d3c004816b1f810026073804100024874304847309164314048849d098e211442192bb10660e7cb688009212a11743f7826d26b642ec60e80e5217d05ae0738041006a362c3b687710ef21ed404a9279197611cc21e4121a18e128486485a90ae2070486080db024241cc818821302d62dc47a7416b883605aa109c18f008249f443687d30afa413c297863682d7038c25085a908b1048686385710382430402c80db0836030402080e72062084c0908511209e11140b587d2842706842b88b7102b5070686490c701b6106c10990cb038241cc126903084ab5ca43ba8839035222ba126c18501ce12842d480410352131c70188448383431c10990cb094243242d48041000240c4126818f209e18dc0c9852f038215f40a5886f1e9e4aecb94424d8426432c86490c7206212842d4804103161f4c0d587a32186212c2be852f0a6e46d48624213842641cc46c821320e640c486380411e9e5ca43b5927d102e16ec05b4213a062431c86485af01ce036c20d81a90426413c080819b063211e40ba4213a18e06a406d90c90b5e039c20d81ad80821f4c3d18839099d06ae2b9889e8353000423984850c123f020b5cf4f0082466c3b88d8b00f205067e090f501ff1fbc7a140db81821bbc86480db138a03fc86081411e9e10e40d486231832146408680011cb2396c72e87671c5653a417d81a1283e361c4e890350c2205ac7b08adc81b703fc86090c902823d3c21c81a90c460304377803b0a32010400087671c56224417c82fb11a234e4a0a8d872062413c06d8f61139106a606086ef2192274408680c11cb605ac32880ff03521b842fe41a9818238aca0a416b80e2478416982f882c7190c7a740ff81fe03046a14147a862413a083cd8b1a723f0207fc0ff218603040208101237e40c482784730fa61e8c8cd88392192041c7a791a320e62cd4863410780824eac86340ff80b2030472c8e5d15e60ea41fa847301fe413c6a1802b01f2040c81881070ba251c2083c1870752010490484192c3634bc86280d10936432c3e985370f36498c419816b08be0c2412a935a81ff030402c94308183431c86480c1027e298c08390c301fe0ea427e84fb218e051c7a780e321920304818813f0082000472c8e5d0b5e16a483990cb032e586c0b1904f0fa6466c3b896d1212a2bc470b81c082c701640808c6f280d03fe0a38f4f218e43240609031027e13a402090c124225ca43b5927d02c616bc07f416380825b14b944147818205060008642827f0004218843f21823d3c02c8084820f135c1ff850e81ff41cc3e98637209d030620d90c9218e13a40208001219a03046ef86ef0c123f04083840b1c16) (q (ReplayFast.packedGroup 6 0xdc20d90cd007242540008819079611cc23e94cd1f8100d60318f4f006a43041f78041001200d48bc8ff12182432427789af00c6056201ad0c7206201040318f4f219a11040048ff1006e038c039876b24fa4aec01a83a9001641cc00087990fa6063c82790cb0972586c0248d6880c700d403590c9218e006486280091fe201048608045074210c423a84ef0796207c40d80c32199017623b8cdb1f8100f625e87332c3900d68618019218a40c401a8069094900d60048ff1008220ac8cd89c28017000401e8fc1006a4304005847317d1002e81880091fe2002c86385ad01ce006486284a7099602ac422403580ba00f47e0800b218e16b400c90c5008200d4629405d8016431c2d680e70032431425380091fe2106c02e90c1008a0e8423a84c7108a2074b4590c880bb0174861803d1f82002c86385ad000203fc5f4405d883600f47e0800b218e16b40738019218a00041d180632182260494e805c80c7006486283a30016431c2d680e7094e11d42638845253a260202ec845013500ee23e8dc680170064862800b093a431a005d0c90342002c1e18f4f007a02dc7e0400b8016433c04c90bf030643248658019218a02440048ff10002018c7a7803701be0e7c02e877105261ed46c0803b0b5e431a031c0091fe2432c00590cf0002026485f80bd00ea018c1498d810336413c07e9031030643240d08041218e00f42d7867b1f8203048608097218501d602f903080c7026485f90c903060064862809110621ebc0208d75218d002e005807480bb0174031400ba192068400583c3016e3d3a005c099217e0a6c0c190c90032431404880091fe2002c7a7805d006e037c031d21f073d002e00590c1013242fc14d90c90342002404b90c300c6431c00c90c50122000407385af21aa20e404dc14117d1025e2228ca08017026485f829b0306432400c90c5012200247f8804109de025c7a7809b001602bc7e080d70176006486283a100123fc402280410796207c0b48116815f11f46c8409b8032431404890c9013242fc0c1829b012e3d3c0048ff1015e035c7e080d908fa026c98c40d788364e22057d0c9013242fc05780bd81ce431a057c019218a02440c1829b012e3d3c1d080091fe213bc02292a1103a02bc1e5409780ba10e406f921f012d02ee2398e82813343240048ff10082431c2d7809916ea3d3a04cd0c9218e0004865803d1f82307486781a1016e039c2d780992186006486283a3219a492494e8845065902660008c1d219e067400c90c5097202640698c51050e0a8485b90bb01d221243d08829218219dc1d484451b9502de004841b1941026600c80011b660674628935a80eb00f47e04049819a431c7a780e300ba000402490bf031a446c03a8c591bc242da024c2af0461006601e8fc10032012405b90cb0132413c86480091fe2010400080a50916431c86084310b5213bc29480091fe203f402088590f22356a00cc0b70032432a05bc0bb007a3f040048ff12192122c86084ef008a431c21884730132413c07e8041016e42546ad8797104643342f283d0816f00f47e087ef007a3f0405d80bd0916430400080b720e623cc1d98db7041902f60048ff1007a3f0405d848b2182431ca0184730132413c07e8001014600247f890c909de011421880410092014c7a790952e521db440c879107a253bc08c40bb8176008cad640bb807a3f0400080a4816f00247f890c90132413c07e817f0cf6431a04cc09921960c64016842c813300f47e090c7003243242d4857100123fc4741848b2182500c2778c6b150101e603c8319276605d203cc1091aee1432035c0011b25011e09d919d2741006686480091fe23d3c01b804115ce431a00bcd7f0ef61e4c06e84ef1ab6005c00c403da18e03740048ff1007a01048648047218210c42778d7f00321dec00b812e808f432486380091fe200f403590c508ee127420f804680d702641d490c9218e00247f8803d008201e403590cb0b52128402386b708e63d3c8ba804f088a0c72035c09900f243248638009000201ac83985af02423d3c027844502ae020a035c09900f20ea4000814700123fc401e80411b1602ec2399175166614bc035904e8133432486380dd00123fc401e90c3084a127c023847308ee43141d595ad218e430c24f90c9084a010486585a9099a21041c6903080f3106c000974101b501ae0048ff101fa1dac3b680bd0ef2059c000818b0312432c85f84b518b6312c0704061a4061e94644403b8082065c81887e320e500d6b94922d095500268188035218201040308101209e01ac0048f4f007626b403b400980c20004004803511a6052c83990c701ce43040d4806b0202413c2d181ac80d700d486090c9086e4332030c035218243240008061083610e40b14061806a0024030904f00f201ac7a7804b27d6049a035d073006a430486480090b460104035809702b61dc43da8cbb074a3f0203cc061209e432400485a3008200043e987a3233620fc3b8852909d201e446a8f4e80f301040834061806a430403090cb00f218dc908812302963d3c86384a102d501e603085bd0011018602f8079218600d48608009000212e40cd83191cf2018406990c5243214bc1438091024602648398181218e127407395d2813300d486080090b46052c8638aeb1e9d025e01d839e80f3) (ReplayFast.packedGroup 6 0x5c6157833a82df1384688416da7d606ca0b5c21102f105a63318c6c802b00548e1416785fe443a0b1c6ff0ba21b54334965301b20b6c58b41578d962d6a0a5c06514c9051e38382a2828300346ca413fa84e05d2097c5cf134504866e793512c5d04663ac8a6e822f0304ac0410980aa3552083c30715dd0406786854281ff11cc0e540f980862f82074c6f7210503961b1807e81bf15ac4c540c5866618aa032c06501be1d2c06240dbac520e3a06cd62b0bf1019603280e480ff0b6c17e40658b12162c06d86610e960364adf902d2a82174464b858d01b219843a58bed0d3203cc03f958f2b6e4cfcb2e806481b716242c686610e960d9a06cc0df0ad63bec06f89270ad6198436a874b01d2325c06c84dd0e461afc35e86c10546078412180da81b3037c49380e9192e1d2c2b5801d01b6198407c80d9096a028c01180c508e103e606f874b124e1984062846281d3037c493856b0cc21d2c07f80f9092a118c25a829d00860c440748c1b066d03e6330874b01f103fe06f89270cc21b543a584dd08c603e63f7869881ef08e411140e984e20a8c4c340e58cc21d2c08a868e81c7302460940df8cc21d2c34781150cc21d2c462409b975e2f6404d8bc081af19743fc40c58ac630fa060c1e900cd010e02180d70e2a037c01082db237603142b380c10cc6123a060c0d700861c5406f802100460154060950b085a0b6c8dd40e18436074c17e40df85b6159c06b873f0cc6010c38a8c5509be1c3c06f8e9902e20e549c5864501c2028c24a40e18cc653945be40df89be119c2168c7925c5035e2b387ff0ace02f402186630402035c90187ef0929035e2b386fd017a010c331820107fa1b549ba920f08ca10b41db820120da035c197867f1d8640b206bc1d72825030e2d88b1b16ee07bc5e840bd8cc61bf406180bd2a16119c21680d7076e119416d952306c61a3c8168e650a1d037658c8e3280c7228403140db8cc6125425880d981de58b206bc71b0d7646a2061c0bd018603162a3950a8187198c02180bd282607940f1950b076e030c33186fd0d1e1ccc194871b0d91030e02180bd0cc6119ca85941303ca471c2328699205a4d5c0f281e30042159c37e859718b203bc94488372bbd02f633183050086159c33191ab0961010e2b38333017a010c060809f02de030ca9b80d28187159c0218e7e817b010c2b380c1066605bc04f82471cfe034a021cc550666198c2b386fd0a8e119402180bd01861c8a05ec3330d76009c85093a32352314404f80bc8187119462a80c30b2e311a061c04308ce31542a385670666198c06191bd00622fe405095de81870ccc1428a7301420924018404398aa0edc23384650a8e1bf42b383330e8a198c015801f05c6341485091a918a2311c04f82852bbe03143a680431bde03dc899858329d1010e3a580c3008503162b386fd07fa509a061c2e3003e1bf4387874d03863b04654814d0be6357c3cf87528183198c18240bd8666198c14082852bbe09245fc40bb819e031406891fd17d902de0d396810b6902be17f840e81570034945409b964e28b204cc36305b61d8204bc73f0103198c34a407faa82325c2e8827f15fe018203bc6c30be6141203ace570a1501ce19e889880d70b2c332833506b238e4992863b2bda065c117890880d3311c9014063932626840f7898c80bb15ac033403980721f8417c40398daa00e42e8803703aa002c24b8ceb18c2550201cc80d006f325c3308387006e32242ea8c97001600e44018f3e8073325c64486c30d7a1b5431491ef0f92150c55580630dba002caba866107d2017401c80370baa1b142a68cfb05fa0df4034902d2c3a312c38a84a9123619bc3678cff00d60674114406b85420ce41b68c472b2a46ec0b888b519dd01a664486c31599018e3e4854323de2acc02ecc890baa1b143618661192e5c8439f815f262a1a3c39a80d305fa4c8c286403799121b0c33087c90a8647bc01b8ac500ba2c8c39f9721262a1a64166893e80bb47bc3e48543001655d464b866107d200dc5628c8919f61c9400e8afb163e1954227840d205a1c4c02e8693188e05b48c48571163901763468e2304f900e63a5805c806f1f242a191ef15f61534582855f0d9e55d41f48c8919f62c7c64b8aab0b8e00dc01c8b2280bb545cb84902c806f32248f787c90a8615345828b1f0d8600da024c58b022900e633786dd15f61954593920b084e2dfc58683390ae208e41dc970d02e22b8201bcafb0abe1b3c32a87f10a1a2c34645857115a9002e005957507323222005c00b009a33ec301803716ce00e493240418bce25f4ad3403985fe217a01bc0370b064d6401c80f324061cfc8a640398016013467d93c5088a229c0ec802f0c0600dc2c186d51bf635c46548c2b0a2100de330800b0b06013467d8603114e0764349868f01e61d3493982fc806b00ac482400b80160066222969a8017160c71584e3005a160c9ac804d23de111c2068c7d0a1a0bf40ce803d001601fc06982a10d25002e3e18081060e00ac6eb8379121a3a82004c19b156e00c2000c00b20e6002423980012182431c00c805d2189002602080631e9e00d420d80091fe200dc86380e300e61dd441c80192d4e4312000c035083600247f880631e9e00dc000876d00ed00060048ff1219213bc02080631e9e006486283a1006a))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc052801d09ae1b5c12a8021004601442989649050655242ed93b71ade59e417e8dd7060d09560b680a509ae1b5c12a9289051a0a9c8fb85db1ade143a153c28d014a0954944816d02fe135c36b9679276e0a9c2ed8e65288e0c1a153c0a504aa4a2414685d90d650a3605282550dae05ba12ac01d010601b426b870b09fd01b600e816d014a135c287850d075215c425c961b07ee095438386fb0dfa2b04b13806d04fa0a9c085819d1b09095626b86d7019234da02cc0590469066e0cd80c682d705ac6f7416d82da029412a86e1251105b605282552512175426b8ec302fe007436b918707ca4864b9d80410b7e1c4c15795c902da14340cb8551072e292c14642afa30e377c15780a504aa4a242ea84d71d8619a40bf801d0052031c525807f069a0c1a157c0a504aa135c76186d711550956385973b0d7a051c37e86fb0e0e029426b88e909fe0f74ac3823d04aa143c20b850d15820a8e085860b24bd0a6624b92150109095626b889d0a1d05fe05284d70dae5c440bf918106060be438391f705d105feb888f0f09ae45040bf82358192047a109c5db1abe066e0108900821311b425b819a814b1b1405296b3021108466128c3d18821ce4a924109814a0b7c16e82db0d82007426b86d7202245e427f86110e3a031a052c10905ba0b7c10880310d8218d430383d905b600745e380a484230b7c360863505ba0b6c00e8d55040a042616e82db003a016c084419b85ba0b7c14c803081074e6c6e08082831f0f548bc417fae22392a016ce5f1fc1006600c818f02fe138c28680c91bde00b400f82b903361c5c36b86d30e321d7c216849504224e540aa81068423009c276419b89c60ae40c780c91bde0d0c27c418f806e0324016801f00561b540c7417f82fe03246f784e30a1a066c1a1801f00565a6c15c827f088a11a4108854704260d54069823504aa17cc36a8cea84ab00ac3af96a50cd6027c182423586aa00ac10e8e2b05fe0df41bf8f3f028a2592109c4e305725a6c16f802b055e0bf20c7c5f311bd05fe0648def09c60d0c16f918725120ae48e640c989c6007c015818f03960ae413f82130192095409186d7150a13f40bf8355046a2b2a12ac1cb04261d1c27182b9031e041e16f802b020e5d4a109c1cb003e00ac0c782131022048a109c2130396138c15c850d031e048c36b83df07ca019c12a91ef03490956b4d82a3259213e2109c1cb2d36111427182b9031e048c36b83e5042600b427c849704aa1e1a151c4e3005a007c5608ceb14b60df42a842138056138c15c82df042647bc083421385be391417b41a5834a25fa0e5c18f005a007c01580870426326cb5c969b0ce6072c16f86d72d36138c2b68cd11ade0bf4732801f010e0a8c349837d1c890a8e27182df1c56125c6b742138daa063c00f808705be00ac09183eb2d3619cc3708afd03972b043ca418f805a00ac705818f237e2ba4151801f005607ec0a38ea0831f138c16f801f005614345668213031e38ac17e94271d1a05342fa85f303963484a528ab8831f084cb4d844505661b542f98ceb031e125a159c02b003e0814109d69b09c61434015801f107a00b4705821305fe053401b875f055e00dc16f82fd033a5a6c25c8b490566042c37e8043247a13b427c42b38e665ce2157c21d2ba20a7c34942a3805a007c41b87b884270b7c016801f0056382cb4d9621082220da0fdc6d507b617020b9c213144d01a615794190e6a5c8439f80690e7e480c39f97210e6a306c02082a302e607ecb1b86610d1e322436291cb1c121cfc37d91bf0ade0ff4180833683f71cd4b9086fb0daa016c2f981fb19d6311c31a920c82e755d431d96370566198439a972102e607ec623906d05f905ce39f92030df61cfc1ac836302520ff415182af2aea1cd4b908c472c623a840b99309276e15ba159c21d25be328a157d6372e421cfc02082b50832174c9e242a3838258dc33097210e7e01043ac81fb0d1e10640778b510d4e0f6c17e803d0a210a762e896ea85271c148f087f705aa0bac57081ef16790106020800b08a10a362e881fd060e29d2020c3e907ae31f4020873f0f56480c51582fc808301040fdc73f240501061b186fb0daa0a4c67583e907ae31f436484d119520d6419c83e500e20f841dd93b1056232240f4828d03f6002c71e844f02aa1424086829d001a0104513932715010a764d8944b00e25654402916d0d6a278c5a142938be600da146c3e907ae31f437d86d50bea17cc4f586c903aa00e4183835911c5005636a8411002a00d40c38c60851319f434942878b92189c2f6427f881a5a6c3a4850e84e3368c6d2872284b707640eb8c31237909561bf91a52c4d09361f983f900aa23ea125c0a3014a007423f4247870a45ba121c285009a20d211cd21100e108d635f96d9243108c63819580845f4bc451e4229996a034c90b8736835f1f0c07881af2305088e3828cdf0fee265a109c7bf1479078e1e28cde83a728b400693e6839717dc36a8ceb114600c20e4c55f100d0706b908735046906ce35281ad801a1b920d5c63d10c906a636884ad164a1c1415881e9100244bc13e418f8dfa0bc4b3a40f78cae03da0c6c653166d062e0e485428313220c0f98b2c81f303e46b2413982721ef201ac01f0069045608a8e88830f1764710417f8e9e2f920bcc6cd1411) (q (ReplayFast.packedGroup 6 0x254416d812d0392252201ac1df001a0244045808f0daa174464b80bf00a61bfc16d803512e6439c2008fd280a7077c006821306de0244047925921ce4174a4c83b8806b1bf433085d101b2550464b86d503be0034048808f05b60ebc2738d6503ae439a009c1df00060044488808d0122023c00985c70d421ab435781ad11721d943fd8863006a248c0328c9700e207a429f831705ce24bc021892c806b084c0468091011e2584b0a89390086254475e95491291004e0ef800300222444048808f0c9a193c32b866d0026258449480351172050201ac1d30cc6084c0468091011e1fec431919312720ccc02189511d7a38144a4854112ad004e33185d1192e55040e980d914ee07ea008c091011e514c48e4003854600444888003117222543fd8091011e257c12a85cf06c614cc3274011abf2000c45c87fb2c6e0952001c1df035a1b6c48887f12bf2077c109836f035a1b6c36f80a9002602d405880b3011a023c0018011006a415c82c83070812408409a8492806b066438780348023077c0068091011e0422001d30d0006478c06683690555000e986805303be06b436d891101a209444658003236a1a74310400384ae004400180b3011a0244485904b20a209a410b905f0f82087c0fc40d183be06b436d8911011a0244068868904c24144467902280a7077c0d686db1222014c0bd81d7261a094c92c8e312c5209b406680d10556242c130d1b5291218820bdc73f04c100d601a817a84c3077c0d686db12221bec04680910116023c34381991bce3edc82d8279241e11c20ccc1df001a02440478d9f2d3604268da90e680a7077c0d686db12221c4c137925903321c640ef81ad0db6244437d808d0122022c0478fb720b6014c246810912e503ae0ef81ad0db624446008e1f0b224e14afb88790b1e05dc02e925d01d5084e13081df001a0a0c10988f9044a050413289628507084c47c81df0282098414a893304cb2d84132426183be084c0a0800d04c223e44b08b6105050a560f481f303ea077c109814111f2249448f838300d5098610981df054a0984152821303be019410a8911052a25748a9801512850a9610981df0546050449242a380ca01a214ac14103bd0a3617795b485071b9436d891084cb53044884261ac6e0854488421391f222e41098895121e3b2448a425592623b3c49c422b93ae019a109c22b042509164ad80f884570d3491382db048a08aa085c34d244e0cc41328ecd07260bfc08542458cc25162109c8f711721fec109422f945a3b3c49e4225a7ce481c76442139d9e23c20efd1ef123103ae1b580d3011a023c6bc9057184603ac07782f10ce1074e1a1872c833f0c242d180e9142629540358aac81d3063c074800d138d063e0a088b9110618bc12b85dd031d066e2d385a527a5063e92381d281d30aa4006819b031e196c074819f21061bd4516419f84ae154c038952f0dae010c19b8c2e81d355840748a248337047437d82570bba145c29085250c4625a451186d71bbe135c14a8066831f047400696e1285619b4516817f0dd222e444a95211b9e08dc9138a1a82ff14944b4814f85fe220208ec2a9144d042e1a78c8d26f5032e1aa8de2818f08bc51340b987525512052c01d03bd020e3b4827c80eb32f4152832a80db1b5c2b68c2e80ab00c463c96ec809f096c018401989ae02940b68019009e015435e88930e55015600c86d7014a05b4027805500da135c6cc406d9c9645e438592891baa1f6202ac04f0dae135c052816d003201540bf806d0172175c3c1406d8c0e357a02ac4d7014a1b5c02a924d003205b4036856d114a05b400c804f112645e2036c0550dae006426b919502da23741024055a76e1bf40278019082a105c8da96270bae0982027c01902da02949db8f5b0972013c02a841500da1c2438386fb0dfa589c0858dbb033a39d46c282251a2901b69db841509ae1b5c8ca94271a5204ca02acf5b276e12e436b822d08321c2c72b404f9eb64edc25c801902da029426b86d71bbe0ae42058d5f0e0e1bec35e86fd0e162b04b1382a30e55006600e84d70dae01d40368055009e00645878a4b0cca0ecc66592e70df6031a02ac06d00ea029400e84d70dae45e427f811d0e3a1c2c665816f25ce382a027c06d00ea3d6c9db84b902da029400e84d71ace5ae41d482e91c1600c4b0d871d119a015402782fd050a312c0aa406d80ea4edc05284d71bbe19ac8088d7b0e3e0fb4036814f000e0be203ac0830032135c03a84ff228208d2063c01d0dfe1c2437e80c71996561c12288e7047901d604180191bbe05b4052801d09ae1b5c38e870b0ad2159427e92890336032c1708dd50bb6008c1da807515ca51e200ccddf02da029400e84d70dae3c3c0c7917911d21c7438583e7003217ec1094083876609548bc8083014a095499f817f09ae1b5c0cf870b0ada49340e18067122e0694027830720f229ac83d84431e71067e26b82550a01020e12a84d71af6095499f816d02fe135c04185050e16067c311828314c9020e12a816d02fe029414680b901050a3636b8d5125110a0e4cd80671b7a320c62687112705020e00e84d70e121c2c3c18505009e020a0cfc25502da029400e84d70dae4a246a88505033e1c7472b8212833f0294944825502da007426b86d70a0a067c38e80830046084a12ac66502da) (ReplayFast.packedGroup 6 0x5c08a8571010632b48b58d0a8107035c040800f001a06b434f86a11b2a1a1408a85892bc21634208808f06da5b6430e958f1d0a2dec032857b01d613843288b552e3e1bac094808281d70eeca8a86e281af0204a9f81ac81a306b436d800d0dd236546408bc90a365b84669801916f102060078011a0de53c40208c38801f003437481ad0db6003c0088b6100d22a6c292817f029e06b436d86a5001a1ba436f89dd13b6275400c8d4713290046007800d0dd2365407580ef0032004406889d312de1494639401181de03ac00686e9035a1b6c6ca841b1baa03c2007c00d0dd206b434f8d950d960204075801901de05840c581e9001e14845138b6f194e54c400880d6801f020407780eb035a1b6c00686e91b2a003c078ccfd0a4a03c2007c00d010203ac077818b03d2058400c81ad0d3e36543658015001e313c5d195530022035c5a640f193be02b464040ef81d6006400686e9035a1b6c6ca80ef0a4203c46ea8b7901d2341a078ca6501d22d32077ccf701d22dba075c00d0dd206b436d8d950dbe30644138411030e52d441e4081801a1ba40d686db00d2020403880ef144e2a0428d862301d633d467c8985162503be0388069001a1ba40d686db1b2a1b7c28b8521167603acb5787f51602261466740eb8cfa4dcc20885e10a1d020603486fb001a1ba426b8019017e020429080eb0c45020600c80690df606b426b80bf01021b6c3528a2701de2da467a87ab067226fc58840ef8e7e1bec0748b6b0f560d8c19b822a810301a437d800d0dd2365404084d7003202fc0778c33023a2d02077c521132203ae6ef8066810301a400686e9035a1b6c6ca86df185203a459f804710ce2f6c0cf8c34809b019402680810592030c100866318d62d240d781bd070a1e24123872f037e538a040c0eb1c4e31ac5a48ce3037a020460e8921072503ae03282c8809b01940dd82ff18ee056c0338583009a0be40ec820681a30bfc42f818a8183019415c8e852bc20eb46be8066817f1b5c8ca95e30406140a05ac6672c7902cea96896c8023474445d80108163055c34f86ab255d014e3a18331298633c41a98dc306ca167c0ba950100a5000e00187568037000c00d40a980061e32051c0031bb902466b98234811f086c30f408d89be3b0a044c65b0bd501fe2bf937280f74e241214017952e005c02fd1ef1529005e00b893700be003454783590c762d8403d8335059601ac03f8665082501ee07483c116562af44c28b6480bf01943118041934a162c0da401780f6005c0208b9b0c462f8c622854300ca07a462f855d164a19546324041811201045d28bbd058258dc0328bbf174e1b6c006897a808302240208c0317e2019414e8bf3180a1b6c00689b112ea301a020c0890df20104176806519320034673865500bd010606087bf0fee230c0208227035901063df87f71186022416a800d0dca4f3c36d8517008232dc6ea8ce4811300340448b8104762fc2044c00d0df20224045c515022d02265d2865901120bb4607886a81132e9432c80e9174e2cac435886704ed005e03d80890e7e198c0068017177a0b04aeb8bbf0db6530445c8a2d0ca621ac2a994650c8d005e00686630116300caeb8c050db6005c019408b85aa198c54789f32bae07cc3e38a9080f7011c03d8473011600341b187ab011a25dcafb80e9165608c4b70936b16c902365de8b63185a339467395cb16161b6c32b8215048221aa045c07b011322c4530407b808e0a8c03cc20100cd017e2a4886a808f0cccac682db06c6219c203403b801a00ce37288b90eca1efc51d401783e62b62003c26b00cd001619c933280034e247e5800101aa03cc078910b21e2005c09a807b000e41ec81b910f0b5e3f2c0c087b10fc600144d54017800203c483d80f321e24e247e585d726da428c7fe831b0ef64a340959036800f095c12f93532636428a000c0852e82012c87f8ffd0002444c0039103221e011c81b40078002444c042804b003e5d0470d8089271243fc7fe910f09de04d47e58007206e04ec3cd88330f224cdc832819302ea01e4297910708fa0e84253845a800f43fc7fe910f09de3f2c83d81850b56371c01d847301fe441c8ba86ef13362a22000c003010a012c7fe974121fe386c8518033004600840448135002e440cb0d8133206e443c8e1800700be03ec2778d5b1506000452f878f039a0efc3a84017a2165d0487f808500963ff4044813527123f2c20e8017221d01d60068e5e80a705dc0ba801f00e900d60328200805b0c1c09181c3034a00b2009d39501463a740778396802306cc1734003922a004400181df001a030411240118006077c006808d012200447648897113622ec43e8869028206b49b483bb2022004c075894f1d7a2dec17640138122023c03892b48023000c0ef801301d224ac00881df0006004c074892b12b2003401a86e91172218c3fd808d01223af44a98043045d00d60ef85170021004e0ef80131172050407589628027218c3fd856b0006077c006808d012228b411796e1008624ac4a98b091d7a1b5c4a540118032252a001c9150006077c0068011112e22ec0a081ad0dd2258436d8911006a077ca4181611286146c4a7401183be084c001801112221bd4365808d0122023c009803512c225140a08655117219343fd88630b8e1ab48c9915d1272))) (q (ReplayFast.packedGroup 6 0xc32042c0272496021435d8068804b021401280bd0da6009c36a82010fa25d3c1838063018603d470880cb82923ac2061c6bb24e60bd205ec2cf06b61b4c01286d5004e080416386d7017a25fc58c8d231c664b74703814329c502f601386d50402003472680270daa1b5c06180bd01960c2c59440cb817a00940068d4b001a021473780270daa018c28f86d906de0884065944f22b2064414b940d0f8a063c9958ab5134e0d1a065c66d064d02f601386d5004a018c36b8b450a3e021435d8eb100d30df417e4025804e1aec04282fd1c7a0a8417c82ff2e7a1b5410087190e1e1b5c38b86b90d1e1434287806928361ccc012854b017a2cbc1fd8450810b009c075829f0d723e0c0798021010a46e416891fb159a032a075d2ed053e009c36a86d70d720874010802b005e03ac96e850d0a1e586c20d80ef024a051468b80631c0e36e409c8d9a81df1b5c14f80eb25ba59ea075c6bb0dae2aec092815b1c7a0bda071d1ef14d6038c075814b0d962e3400788b91696201a075ca1f14d603bc0758a6481df0194071c0f100e200640778a6501e201c4535800f11721d9450f8dbd140e4f6408680e305d503c653580f10d962e3400788b9100e29a432b8a0681e329ac0778a650d962e3401b800f11721d944038a690caa03c42a18bdf05ca2e5a078c3b302c2287c5358049001e22e43b28a6d146a1efc0f48c971492036c53340ef94d61b2c5c6800f117603bc5a587f881df29ac50f80ebaae227b2071c1ef13d901a6925944125ba358a024c04901c601c403486f501ae55ec51640698092038c2ee800f11721d9403480710d96201c32986a9145a27ec0f993cb05ce290c16983630666093a071c2a3001e22dc45c8069009201c43658a83154a2a8c37a85cf0db6201ca9c87f114522a3c2698625147e0ccc217406981c6012403440e3a2c6019c433820081c3003c45c807101b31b2c40380d78e021bd40448a2c816307a40b94093895e31ecb708c708093213c024408798f60b0440340499802024c63d806703d20124006800f117257dc598808681272fd403381e9009201940068b550161021e365880701620b02024c66520de1644623804912d501ae32b95931459010633389cd020215b404983eb093100061518000800f21ec2d940018082001c1ce87250002106c00b86f70d96003c03588b90eca014c2aa86a9100d014e259817280830104000400780a6530c2ce83530b3e0b0c1988743072e0e741b287bb01da37d4003813f16e5004ea89824c80030ecc1ac8e39001a035c3a182c901b2008c00083b11a5a004c24840018046188c00082ff0eb6021c64740d98c46035c71c800d0832000417f80d92cd6108206cc6231c72035c20c88868003000421440d7abae198c33e9447059103365218657140502e651686571401029e006807112ce310c985409b8eca1be43df8bba811b019436f80690072019401b86cb003200f201cc457006e00645178a45006e35740328071076619a401c8069156500f60388c15001e150c45c81e90eca201c12e87bf1486195451b403994b200b619e801d0351002eb298669001600b406680cf033a165ca47823d0daa27ac17e85d1043900b6151800b00ca00b42e8965f0b421bf4046402daca619a40168b51100500b61d982a3001600dc17e923d007a1a4a005c01d054619a436285f903d20364b5982d30ae200dc1d9806523de002c3f0801918fa0f6c177944b1ada52346ab93ad01c20e3c15882c50072311c3458513005900e6a2585710b2612f4016c0b91556084405390d3013638a4071400b805a19a436280d92d6617e436080372ca60ecc032800b0072046431a81271aae03ac17d819d247a035a075c58302a60af464f86388073040c3a0400b8a76002c0818158805b0ecc8f7830700720ecc0328307003200b428c8bcc806f00dc199965302c64bcca9b821c806f03ac37f96530cd21b5416d82fd13d6058c01e86c30dc22b3401b89890d2503ae37f96530cd21b5416d918913d50386166914d04e60a0206dc66f00e502e6038804d0172023a06bcbd501b502e600788b90ff61d941738a2d01722e44337863f2c2a2e12068d39301f103061998db7057a35a40e28361065102e6006944f144e15d45c780731701023e00788b90eca28c43df8a468113003405840838dee3802040c1f5011101e6021807880f71b2c3fc89b50dea2f5c23d8dfe809b003c45c800d0d96201c4da8da8801f003c03d85e300f60204007874b001a1ba46ca804c80f7003c03d80d71baa030203dc0830102003c04780d101c2020404780d1001a1ba46ca800f017226e40758b9d00f65be407785bc80f7003437480811b2a003c04780d1017226e45ce80eb0b120b6c032874b01de171438e872100ba0804a138989282a01ec0aa40ef8372034a075c2db06be086c17e40e185b61d2c021856b18d605a45a487d50b1203b40708c228107003c3a580d7010615ac3318c6b1c4e05a45a487d50b12308c340821b0d2a09841628955091d020e041808f010200346ca800f00ca1ba430d8a97017254540758c4f11da321459d817917dd03ae28d8c9519ae22f413340b980ca00649f58d6b00cd023e040800f00ca00343748d9514ca146c6668019267e4fac9db8c490171020e040800f00ca00340d686a31b2a1b2c20d8b7b1d0a) (q (ReplayFast.packedGroup 6 0x185c0718587223e049c047404f81da03d45a382850822032c21980e2807f0afc63e800905fa08640184013822602fc009807100f21aa4026401385b60bfc01782bf02a2044c05f801d018203d45a3841101c6004c219402f822601c405f800f1186205445b9157001a068436f80e9003a00fc017804f0dfe0b6c225833906ea03ac2ed80c3002e013461d94691726307a027c02f007e36dc10e80bf007e36dcb06802f057a03a40898071001e230443b88b90eca068417e88e30d820b4c2868571032e315c61185a101be14bc0f4820500b605cc173813515ad00be01f8db701d202fc010802b005e0b7409881db03aa030c17e804f2c1904c616e802f007e36dc15e80bf01d200740898071001e230c40a88c110ee0684033866b02620bf4b138413018a0ac426f8377002e01345268c3b14a215d409a4131832a312c55f403f81d20bfc6f681b70262008416e82f9007e4bcc3d3824b0a0d04c617f80e902620a4417f801d00ce19ac05080291ca20a12098c2ff02620b7cb104131836237b405f803109c208140338b992b9103a605f81370ae24ecc00b80e9155215d454c40e981d204c42ba8a18826f044c05f800f118221dc0d0813901d204da09cc071001e230443b88b722ae1b7c54c85b3026a5abc6668729154904de0388a0b141e04d628b85b2800f01c40068587000e2a64098c0e9141d044e05f80191eb6135c0cb95c90226239438f8066817f1bec024801909ae02fc033856d068a1c7a096c0490b0e038c15c8411104104ae821908f1faa5a2480d4127938228c2092c027023b0cdc07841178dfa56fc69541138dfa159407f41118da22322084c043002d02a6335856b0151034601080a114f9009601280d081ff00944c140fb804a27aa079c02509b903c60128c2e81df009458140eb804a05ba06fc02504f503760128b1681ab009458440cf804a15e2065c0251a51031601296ce8187009469040ab804a31ba054c025234d024e012919481230094364408b948e543c5204085804a1b0c3094009804a00ac67584f10012462202fc6cb17522b444b8404187ba0fc463e403b8a46038a019c65b26a9005e02f801700922a5c3798085151e00cc5498653031a54f463a40338076010400b8c7b00662e3c0248a970076003c02688b71186196c32c9157102a2cac5d2874b0ad602f45c0961929a24f4a00bc03b0116003c00688b9002e019c0f48091181e2e9432c855681231d9444193e105ce043435785e911dd005e00b803b0ad2024200bc0930116003400788b9002e20bc00c8b38812700ec00b800f11721d94b1f4017801a00ec2b48033002e2e3c4b48b4902fa02440d08a9702262e02027c333009d02460128b09186d005e00b808b812200ea020c0651779005e512805f001a010407180171bbe022a00bc02500be010400b862f141a00ec2d1822714fe4bec4d3855316125152042c065007501068f7803b0b46289454a82270a4e477c45c884d0082021453f93470d6213d41e3809180ca2a3a020c03b026a4cfc04893ea807747bc0198a4f151a2a5401d8cc9001e22e40208661147600dc12282a319c2024c4038a930cae283204ac037048a4712049c0710fd20fac47f4041807628ec512802700821c0c04a404199c2003c45c8cc9100e2a3c3298a928077289401d81e9008100ee01d80418f7e1fdc461800f152900ee54a80ff00ce13042ee818b0f92325c00680710092038c0078a970a421f5c461833d0226169c30c9159102a240c54883730346069c337828f0cbe02a2019c033151a019401d80c3144a0ecc3768a9500022a5c36c800d0082013404993eb077602ac0628b628077009401d86ff066215e201dca2507661bb454a800f11721d940008a970db2019c0f482e700760b4c198922703ae3a8457140c3944a0ecc3768a9500022a5c03280c2818b003c45c87650c5e0c3c60140c396ca18bc67340bd804a037a04ec2cb062100ce51285a30dda2a540008a97013a013403887e9003255741e080330c5e2b6a020c7030de60634aa840338dda2a540008a970db2003401981e90082019a04eca930cae0ecc5064095951e54f41e44085822229fa034c6610f92520c1f087590fce0a2c37340638ca60312013c02500921cfc1b1945b05b64cec3d587df004e019c0318bc52a9200648e5809880c700942b2957711c9009e012836328b61f7c99d8cb50d061eac16d873f0dfe198c021872f04b251f404e8e9d07b2009416d8bc52a9202640f28030804b13b401380250d7601a417c403f87120e0417b4027841600941b782b10da600fc1be838905fe009c7658e251bb2060c031897f12ca04c4007928d117e1ecc3e68d590465018e38c871b0e1e1c5c09e81371a96383416c4027807e009417f83890daa1b4c006897f004e080458c8e071b7204f409b8d231c1a366a01fceb9001a009c36a86d304020372012c1c70d760094150829f05f9009601286d50d72009ca2093110402476416886eb01aa018c09a973d0572038c0428d131a46347c68c8d3f007e12cc0c084c30eee0252042c0270d72009415c80e30daa08044ce8e43087e391a031c6d504021b4c183974f0fa23844065806280eb03d40e2402580ea00940798eaa80eb009401387190e361c3c36986d70e2e492c04280bd251e09c403a8eb8817b033c38d86b925fe) (ReplayFast.packedGroup 6 0x22e40008027000e1b2c01f80490a8607a475080e1013601346c787e90dfe18d4908404d801e036445c40498002003c45c86cb009201344038043182901260038027001e22e43b288bb0d9601c49ec8095021a031c0418013002d00fe00788b90d9600dc0468c15100e0584038402780ca001a00dca15145a57045214013a93e001e003801300022aa400686a9136a006c013854918922b6a013c00711ca019c0218a3f1452491cb05401b801a0004003801b0b36000400d8027000e1bc47138c70804f003403880070b35006e00980071422195c55240138002004c0038aa88027004c0038aa48027004c2f186650026006c0038a3f0e96001c0368a528037004c3a58665001a365445d80070666035405e80f30aa6017400b81e900be531c0444013800e2a640068d95116e455c45d80070026531c00d8a3f06660b6c021801703565b7200dd4c71b2a22dc8ab88b90ff6001c00d8a5300e60cf49e9863f28d20c542b884f3002d006e6ca88b90ff61d940038a292c164bc40f48481046e360c19c81dd05fe00649be4013800e00346ca88b722ae004c51f89b5000e549c56d819b0c82294a009c00d000e26d4a99804315b50006151804900021bec01380130ad2164400d8067014a080200dd06f18021cfc33180f104b20cdc04f822880270a8c0138013001e22e43b280490032014a009c0490032003c45d86cb0026005c04182a3009200045aa856d0249004e02480010aca288403382a300f20472004c013054627fc0098009006e006a004c01b007e042401f8009009e015429080e31bbe27c202ac04f001215d42aa803f0026006c1848ef716ba235c78e88b91182128c14d886310ee46dc073818300aa114c29c853d09aa059493b88eb014501568e289f0809f002436c86f3001a27ec30089e4807f00242d1873b13ca27bc32e800d1369006e00389f713ce006c00788b90eca27a4017c7bf03d2062a00dc01b005e279c00485a300e227a401f86d9105a44a49a181e9021a150c4fd865713ca325c0058119276605aa01fc04913fd006e01789e713d2003437488b90eca006c3df402f8012148429280e312ca02b4004851713e1006e0f487c90a8500260048013800e27da004c06513e9001e0048013001a003c45c8883003607a49f38007192200341a5800f1172001c365865909d600ba009c01b001a003c45c888303d2004c9f3800714f1006e0338007809e1b2c006800f1172213400380e300361bfc199803f0012012406780430b0e005c18981d1235a57d4403403f809e0064027801b0aa60354038401b809e006400d8087001e22e4441800701c6538451c401b810e003c45c807b0e06013c01f800d2b02220c9b483bb000e038ca7081ed03ee173402a86fd0a5e1fec3b2847325e204344cd804900e202a452688fd00364bc407e92cb1515006e03885a30ac2006a03dc07b010f00fc00788b90eca290cabd87be80f7003c60688b880ab002400788b90eca00fc02a87bf03e6213400380e3002e0c4c0248b07001e22e401f80550eca01ec3df81f3136206344fd407b807e003c45c876500aa1efc0f9800918e901560278019001e22e4426800701c6005c18989b100922ff45ff865328aa2cda004c019009d001e00788b9007e001c086807b27c1001e03d804f000e02846ef8049007e003c45c8765110600349f387bf14861bfc19982db0086033c0758009006201540ba82491a6501ee6ef8049007e003c45c888311760034027866b0d9607cc2a789fb0ca64da43fc83bb00e231d404780f2800f021c03d8ddf009200fc00788b910c61d94441800d08e617742a9856b0ace005c04e93e727c234741dd849108a602c42778007025502c654082e70d624d7c66b409d8dee1b2c00788b9007e201c329957a810f003400788b9007e577c1dd818911064da44fd407b9bbe00fc00788b91106003402786df00f615ac34880d5013a0c1c043936906220eec8dc808f092e033a043c76526164f8497881f315bd01ee02783b31bbe1b7c0248071007e00341838acf0386048c2ee865312f24c2c7f0406d801e230c40a89cf25ea01ca01fc0b1007e01b4024403f810e003c45c8883145a194c0069369077601ec0218239007d01ee00788bb00f6005a043c0b1145a194c027866b0ad603cc06a808681630074027408f95da09d41884087801e22e43658019010d01ee3658083144d013e027800f1172003403d882f145901ee50a804f801a003c45c88830b0a4f9a01fc6cb100e26d45c5402f9366201a009c6590be1001e0178113001a004c0038ded080a0af4096910e800f004c0178113017e068401f81b70362013c03d838106f6023c17c8e2b283e59e4468969f057257242b8820d158e038c74c875d18b6001c38e838e811f06c40178113001a059c10c82f30b0e04b407196f9082e12f413f807d089248140ac83e301dd01ee00690172cc626a488784b90259013e1aa8cc4807f004c0178113017e00346db960d2cc20ae40718587221d004e0178113017e003c45d800d02a2053417f8013007e01c4354807a807f0afc15e8db72c1a589c038800f118221dc45c8765034200fc26f93b30ae2065c62b8c23025a037c2d980b0807f00fc363873d2d3d00fe6db960d057e0af4b13803f003e0084038804d0ca204a400682fd009e07140cb85110822)))) (q (q (ReplayFast.packedGroup 6 0x20c013866b003a03ca015c02b00ee020c01385cb0cc603cc021801b003a011407b801f08d619b45ac800c8057009c0418c010025009e015806100be01c400284d9231a043401387030086248c00d86970122114ca6a889723a24bc4006402b80be0184021800100be01c400d804f001a377c07186331aa60012013c00f002500463df801a801f4ec402387f1002e1bdc015803100221cfc048800505460004a4e865300a601540078a3d004e155401981110d62202c6fb802f025e56ac8b5400f8e7e0014151800100a6015402d8653006202441e6800e80ab1fc400b8011144e1554029802b01161cfc15180050002194ca4e80310122173c0238b7f256a19b422a8097005d014e39f80a5008f0a8c39f91d700a6011a017c05d005e016c02a4053859a0702023c0010fe200c40088005011e0184029936a8057011c01540538122014c000402b80621cfc37d863b06c60b6ca5f87df00ce00ac07291c71a8203142a2809880cf0d8c31d82db0062087417e405b83ea1efc3f987ed10ea4acc16a812080a7189c027403185121eac1ac80310f56575c150860523f900c633e873f1dd658dc07182b122c61eac19c807f0022005c37b95d70ca21994b908c1b276200140478067000252742e581e300a5009600c83330cca009402d827d056200c403a8339000a00dc04480ac8143130c071405b83d200c4002803700b5014e8b6805280b700040268b21000d00c60538333006e010ca13860704b603e401880a100b61242053c005006e000432983330766010c00b86f700ea009423f82b1289601c419c80a8804b02c433286ff014e09a403a831f004a12543898005006e00040218061046e131434740b1806e022405382b1000a01d419c80ad87661bd4a4e805f015345b400f40a7800a08dc03a80370002527432985cb014e010c03080a8814f001401b80010b96194ca4e823700ea017c054800480eb23cc03a80a7033a16f2053c2cd0e9605c403a80d307661d2c05d85bc80eb065405380ad076601d406a85b7022902b60538195076648f4056906f188d02b61d9819500ea029e0ca83b30cca029c34c87310d25029e47981950766199419981c501da0a0411b8005006e00042e58653293a029c054d4fb16fd029e00c8070814b199434c40a382da0014000856d1c96010c0308ddf01c60eec1568633009d027e032800180022a9a01cc00100710276000897e81370004149409580020692048c0011555023e0008b18811b0004b0b408b80022e22044c0011a61021e0008cec810700045f5407b8002120a03cc0010ec501de000857680e70004243406d8002397a035c0012b5d01a6000959480cf0004ab740618002559a02fc0012a6901760008b5680ab00045d7405380023092027c00113f901360008a7a8093000454f40458002285a01fc001176d00f60008b5e805f00045fb402780022cf200fc00114b1006e0008a4480270004559400f80022b12006c001145d00260008b04800f0004544400580022aba001c6ff05b60242000c00d000e000c00280010ba204040b68ea10e9a5504b3780610f0618d2000c005000e05b40028001000e002400985428013001437e80071d42483c0594001802e003c45b9157004e0004004801f009a00bc00788b90eca22ec365801b0cae020c0b981ef144d00be4db8002803f0ecc00140058006001c00788b90eca009c03880010012001401e95c103de035c17583b3001e22e4038801f00d2038c2c3802f014e489c1a682ff1bd500f6002800700060ecc00788b722ae22fc43888b90eca009c0388001001a007c50a86f5007a00bc3df82d503d2325c50c8a130db2173ca87866f229618342b884d107fe142a01ec0070002000c1d9874d001e22dc8ab80270216010c64b804d002d00be36580cd100d007e3a683b3001e22e43b286cb0a8607a408587bf182a2764403400580060ecc00788b9004e01c400086cb17ae02e440340038002000c0028a31143600040038027007e000c017800f118620540028a27017205840058a2d11721fec5118a1d0a2e01cc4e781cf0cda18fc1588017133253148c940058002001c013803f000600bc0b08001000e009c01f8003005e002401e81472ca6002c00788b722ae001451e8a471486046400f82df008a174406e4045811615d40224005800e19840008009004e00fc001802f007a003c45c87650f7e07a42ff83bb0f92038c005884d000a2a2c57b8045a766005a002c0270002001c01f8003005e003c45c87650f7e07a43e480e30b0e002401e8c890d8a171c64b81eb04ae22fc43888b7001a1b7c36c8625008a295c52a888b000a183a022c00f11721d9497889351bfa1ff403991db0a6a5a3c1c8823e807b003c45c8765019a57043df8a1503d2325c5028a1901b6284a017c00f11721d94365808d13b22cc4017803c800700fc01380070002002401b8049000629c432b865d14f1000e01b8703001e230c40a88c110ee22dc8ab88b9109a1d9400680690086038c00b851b15ee4cd41dd8045077a550405c810f009a195c0358a5712262ac454e82d7016e2e843eb833f0682000a026ca151432283cab68a128093001c01b803f009202545058657150d012616d8007006e1bfc01f800f11721d942a18b31169e07a4175810d25123a842ea807714421c84571403f801e) (q (ReplayFast.packedGroup 5 0x134329802e802b00949d2400985b61f6c0068015002e009c007806b0012006600286570089002636880031012478457c88530d6207a40048dcd09ed005e013808f002e01ec57c4017801e01aa00ac00d004e000c022806d003e013c00781ef056e004c379801500020804143865b01021664048806f00be08dc0f3883d08220eec03e401585b60034022801f009e003c009801506720bf417b86ff0cc20a3438a87e502be174407d40158de61b44013952b0cae0012001d1ef002a3d6c9db84b900060bfc057814f0032392c390801706ae017200cc0150006016417f83e507e21d0427e8030802b000c02c801507ca0fac1ee966b0032011c1a1878500aa21fc08b87948033016426b80411d86041200ac0590cc2135c00c8059002a00842fe85d122f2005402c811f0a9a1ee2010cea103fe047c049870b0a09005602c801500b20fc400c8021111e45e200ac3f12ae9000e02c80030042008c1f88d730266027401d804b00a2070c04a803d002a00cc183808d00c23ce201ec059000600ec02b854c802b02540e180148077000c02c83f122f1005618390768007016400193d9267e00f404e80150032009c04a800f00b6011402680490026197401d83cf1a99016e02680a10091000e02c801909ae000c08180c900b6174475081e080b7000c083803d807a046c001403d802a01643709179008223a2001c00f09ae005402c86e100064edc7ad816100b61c2c0238ac1007a13fc11e879517aa5d0202dc01500b21b8426b806b021a009c0b080190c6a32fc0f4806900e9005602c91872e761c2c00a93b70236102c4b6401580b200548c38107023d016602c871323ae01642b6801900e60004006804503ea005c37b855315f237c403740599e1e016c72595b900b100c672593b70752349c14c803080b7003400c949d008a003c013800109ae196c0fa85ef00b501f603e844c80b701ac3fc403f9d021bb4036874f0376082474086ed009e1d3c03681bb1a2a178c0228027001a013400d81ef154100f625a805a801300fc01e81ef001101de013807595f20032037c6cd0445019e00081f30019018603780e280bf18cc071405d8a5e168202dc52f08d90156297846e802f159400b405389be005a023c6fd002d010e0fe80d080731afc04240338ada02d2018c0ff045900be2ac869a805700e40444027805e00ac013933f1ae6135c9f580311bbe136c01981cb015500ce0158027006600049f583bb0036001400c804515ea0032018c031004d00ce015802727d60fac018cb7b010d00be0158027005e22cc043402f8056377c6ed80268057013c013809f000a00ac0f8804500ee) (ReplayFast.packedGroup 3 0x6c016801280030064015800b0002194c002400b8032005c463800b2311005e00280192ca61d6400e800d001e00dc02183b30ca2002c00b88db0eca00440f48c97173e44dc0148c7d28de34b410782fc802f006401b801b00320ecc00780372ca61d6400e8043028e004c00f833d18fa00e476194b70121005600d8263009d001e0038053006e01ac00980270002001432986cd1192202c8ab800d00c6024415c804f00be2172003c015000e004a00ac6ff0666005c06780a2800f001c00b8027006e00040028653002a057437f8333019e1b3403588c910c22db40244017804a0b6c4838237002a057401b8001000a))) (q (ReplayFast.packedGroup 2 0x3c000800b002b00141d980088027004400283b3006a01c2008c00d009e00141d9801103de0112008c011000a0ecc004807100022c9400d4011809e0014032803f00ce3fac0578122801701e438287f70021001600f8005001a0114007801300120052003c00900f10016007800700f2003433280270002) (q (ReplayFast.packedGroup 1 0x417f806c8003003400780050766001c004801100e2512c000809a802300540078005007e01941d9808f00f2000403b400b8026003400881e92896) (ReplayFast.packedGroup 0 0x47bc00180050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39725 : (runProg 6 (evenMask 217) (s39725,get4 s39725 0) p39725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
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
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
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
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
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
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h69 h75 h78 h84 h90 h91 h104 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s39725 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R Z7141 u108 108),(R u1 Z3 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4921 u14 14) u78 78) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1766,Z5559,Z1766,Z1766⟩,⟨Z2613,Z6284,Z2613,Z2613⟩⟩,⟨⟨(R Z188 u84 84),Z3775,Z7458,(R Z188 u84 84)⟩,⟨Z1126,(R (R Z5014 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1934,Z5701,Z1934,Z1934⟩,⟨(R u120 Z2858 120),Z6472,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4083 u14 14) u78 78),(R (R Z7749 u28 28) u104 104),(R u65 Z418 65)⟩,⟨(R u91 Z1427 91),(R Z5152 u84 84),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2185 u108 108),(R Z5849 u117 117),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u62 Z3181 62),(R (R Z6682 u104 104) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4750 u14 14) u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1640,(R Z5332 u90 90),Z1640,Z1640⟩,⟨(R u107 Z2428 107),(R Z6082 u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3380,(R Z6867 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3639,(R Z7176 u75 75),(R u65 Z22 65)⟩,⟨Z973,(R (R (R Z4941 u14 14) u78 78) u90 90),Z973,Z973⟩,⟨Z1821,Z5597,Z1821,Z1821⟩,⟨(R Z2665 u123 123),(R Z6334 u108 108),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z292,Z3817,(R Z7520 u116 116),Z292⟩,⟨(R u71 Z1163 71),(R (R Z5041 u14 14) u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1986 7),Z5733,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),(R Z6536 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4133 u84 84),(R Z7798 u104 104),(R Z488 u78 78)⟩,⟨Z1485,(R (R Z5189 u84 84) u117 117),Z1485,Z1485⟩,⟨Z2259,Z5972,Z2259,Z2259⟩,⟨(R u126 Z3209 126),(R Z6744 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z758,(R Z4793 u90 90),Z758,Z758⟩,⟨(R u1 Z1666 1),(R Z5361 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2451,Z6122,Z2451,Z2451⟩,⟨Z3428,(R Z6891 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,(R (R (R Z7283 u75 75) u104 104) u108 108),(R u1 Z42 1)⟩,⟨Z1047,(R (R Z4974 u14 14) u78 78),Z1047,Z1047⟩,⟨Z1837,Z5652,Z1837,Z1837⟩,⟨Z2726,Z6380,Z2726,Z2726⟩⟩,⟨⟨(R u71 Z320 71),Z3863,(R Z7589 u28 28),(R u71 Z320 71)⟩,⟨(R Z1208 u56 56),(R Z5067 u84 84),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2035,(R Z5770 u117 117),Z2035,Z2035⟩,⟨(R u121 Z2960 121),Z6580,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z555,Z4474,(R Z7842 u116 116),Z555⟩,⟨Z1563,Z5240,Z1563,Z1563⟩,⟨Z2325,(R Z6012 u104 104),Z2325,Z2325⟩,⟨(R u126 Z3293 126),Z6795,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z806 u78 78),Z4863,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1718,(R Z5395 u90 90),Z1718,Z1718⟩,⟨(R Z2504 u104 104),(R Z6192 u75 75),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3500,(R Z6961 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3733,(R Z7349 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z4994 u14 14) u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1897,Z5681,Z1897,Z1897⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6420,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z3886,(R Z7639 u108 108),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),(R Z5113 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5821,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3079,Z6632,Z3079,Z3079⟩⟩,⟨⟨Z615,Z4691,Z615,Z615⟩,⟨(R u91 Z1591 91),Z5285,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2370 u14 14),Z6042,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3327,(R Z6829 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z853 65),(R Z4899 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1750,Z5522,Z1750,Z1750⟩,⟨Z2572,Z6238,Z2572,Z2572⟩,⟨Z3534,(R Z7072 u28 28),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3611,Z7149,(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4926 u14 14) u78 78),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1791 u43 43),Z5564,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2623,Z6296,Z2623,Z2623⟩⟩,⟨⟨(R Z192 u84 84),Z3783,(R Z7466 u116 116),(R Z192 u84 84)⟩,⟨(R u7 Z1132 7),(R (R Z5019 u14 14) u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1949,Z5709,Z1949,Z1949⟩,⟨Z2869,Z6484,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4093 u14 14) u78 78),(R (R (R Z7759 u28 28) u104 104) u108 108),(R u65 Z431 65)⟩,⟨Z1447,(R Z5165 u84 84),Z1447,Z1447⟩,⟨(R u107 Z2226 107),(R Z5858 u117 117),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3197 126),(R (R Z6694 u108 108) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4758 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,(R Z5338 u90 90),Z1649,Z1649⟩,⟨(R u107 Z2432 107),Z6092,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3386,(R Z6878 u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R Z7203 u75 75),(R u65 Z27 65)⟩,⟨Z980,(R (R (R Z4946 u14 14) u78 78) u90 90),Z980,Z980⟩,⟨Z1825,Z5611,Z1825,Z1825⟩,⟨Z2674,Z6348,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z302 7),Z3824,(R Z7555 u116 116),(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),(R (R Z5046 u14 14) u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),(R Z5739 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2943 57),(R Z6546 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4231,(R Z7809 u104 104),(R (R Z492 u78 78) u90 90)⟩,⟨Z1496,(R Z5198 u90 90),Z1496,Z1496⟩,⟨(R Z2264 u43 43),Z5980,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R Z3232 u64 64),(R Z6757 u75 75),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z779 u14 14),(R Z4798 u90 90),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1689 65),(R Z5367 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,Z6142,Z2459,Z2459⟩,⟨Z3445,Z6895,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,Z7295,(R u65 Z62 65)⟩,⟨Z1054,(R (R Z4979 u14 14) u78 78),Z1054,Z1054⟩,⟨(R (R Z1866 u104 104) u108 108),Z5657,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2741,Z6390,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z328 71),Z3873,(R (R Z7593 u28 28) u108 108),(R u71 Z328 71)⟩,⟨Z1222,(R (R Z5078 u84 84) u90 90),Z1222,Z1222⟩,⟨(R Z2053 u56 56),(R Z5775 u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u121 Z2964 121) u123 123),Z6592,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨Z564,Z4567,(R (R Z7846 u104 104) u116 116),Z564⟩,⟨(R Z1578 u27 27),Z5252,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2342,Z6020,Z2342,Z2342⟩,⟨(R u126 Z3303 126),(R Z6804 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z810 u78 78),(R Z4879 u117 117),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1729,(R Z5401 u90 90),Z1729,Z1729⟩,⟨(R u57 Z2509 57),(R Z6202 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3506,(R (R Z6996 u28 28) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3739,(R (R Z7388 u104 104) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R (R (R Z4998 u14 14) u78 78) u117 117),Z1105,Z1105⟩,⟨(R Z1919 u69 69),Z5686,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 Z2816 126),(R Z6434 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4035 u117 117),(R (R Z7678 u104 104) u108 108),(R u7 Z344 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5132 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2136,Z5827,Z2136,Z2136⟩,⟨(R (R Z3097 u28 28) u64 64),Z6644,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z623 u14 14),(R (R (R Z4735 u14 14) u78 78) u90 90),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u91 Z1597 91),Z5292,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u126 Z2386 126),Z6050,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3341,(R (R Z6843 u28 28) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z864,(R (R (R Z4907 u14 14) u78 78) u84 84),Z864,Z864⟩,⟨Z1754,Z5527,Z1754,Z1754⟩,⟨Z2581,Z6248,Z2581,Z2581⟩,⟨Z3548,(R Z7080 u116 116),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3616,(R Z7156 u116 116),(R u1 Z13 1)⟩,⟨Z940,(R (R Z4931 u14 14) u78 78),Z940,Z940⟩,⟨(R u107 Z1799 107),(R Z5577 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2651,(R Z6310 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3800,(R Z7486 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5031 u14 14) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1972 u104 104),(R Z5713 u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6508,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨Z456,(R (R Z4103 u14 14) u78 78),(R (R Z7765 u28 28) u108 108),Z456⟩,⟨(R Z1469 u30 30),(R Z5172 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),Z5890,(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,⟨(R u126 Z3201 126),Z6708,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4768 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1653,(R Z5347 u90 90),Z1653,Z1653⟩,⟨Z2437,(R Z6104 u75 75),Z2437,Z2437⟩,⟨Z3413,(R Z6883 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3661,(R (R Z7217 u28 28) u75 75),(R (R u65 Z34 65) u69 69)⟩,⟨Z989,(R (R (R Z4951 u14 14) u78 78) u90 90),Z989,Z989⟩,⟨Z1829,Z5630,Z1829,Z1829⟩,⟨Z2681,Z6360,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z308 7),Z3835,(R Z7563 u108 108),(R u7 Z308 7)⟩,⟨Z1182,(R (R (R Z5053 u14 14) u78 78) u117 117),Z1182,Z1182⟩,⟨Z1998,(R Z5748 u117 117),Z1998,Z1998⟩,⟨(R u57 Z2947 57),(R (R Z6554 u28 28) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z4291 u90 90),(R (R Z7813 u108 108) u116 116),(R (R Z518 u27 27) u43 43)⟩,⟨(R u126 Z1530 126),(R (R Z5204 u90 90) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2299,(R Z5990 u28 28),Z2299,Z2299⟩,⟨Z3246,(R Z6774 u104 104),Z3246,Z3246⟩⟩,⟨⟨Z790,Z4842,Z790,Z790⟩,⟨(R u65 Z1698 65),(R Z5375 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2475 u64 64),(R Z6164 u116 116),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3470,(R Z6899 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,Z7326,(R u65 Z66 65)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z4984 u14 14) u78 78),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5664,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2772,Z6398,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z332 71),Z3877,(R Z7601 u108 108),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R (R Z5083 u84 84) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2083,Z5781,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6604,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z589,Z4627,Z589,Z589⟩,⟨Z1582,Z5261,Z1582,Z1582⟩,⟨Z2347,Z6029,Z2347,Z2347⟩,⟨Z3317,Z6811,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z821 1),Z4887,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1738,(R Z5407 u90 90),Z1738,Z1738⟩,⟨(R u121 Z2535 121),(R (R Z6214 u75 75) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3517,(R Z7014 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z162,Z3754,(R Z7409 u116 116),Z162⟩,⟨Z1113,(R (R Z5004 u14 14) u78 78),Z1113,Z1113⟩,⟨(R (R Z1923 u69 69) u117 117),Z5691,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2837,(R Z6444 u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4059 u14 14) u78 78) u90 90),(R (R Z7695 u28 28) u116 116),(R u71 Z365 71)⟩,⟨(R u91 Z1372 91),(R Z5138 u84 84),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2157,(R Z5834 u117 117),Z2157,Z2157⟩,⟨Z3124,(R Z6654 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z644,(R (R Z4740 u14 14) u78 78),Z644,Z644⟩,⟨Z1614,Z5298,Z1614,Z1614⟩,⟨Z2401,(R Z6062 u28 28),Z2401,Z2401⟩,⟨Z3355,(R Z6852 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z877,(R (R (R Z4911 u14 14) u78 78) u84 84),Z877,Z877⟩,⟨Z1758,Z5534,Z1758,Z1758⟩,⟨Z2586,Z6260,Z2586,Z2586⟩,⟨Z3566,(R Z7097 u28 28),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3632,(R (R Z7165 u104 104) u116 116),(R u1 Z17 1)⟩,⟨(R u91 Z958 91),(R (R Z4936 u14 14) u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1814,Z5588,Z1814,Z1814⟩,⟨(R (R Z2660 u116 116) u123 123),Z6324,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R Z271 u14 14),Z3806,Z7498,(R Z271 u14 14)⟩,⟨(R u7 Z1148 7),(R (R Z5036 u14 14) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1976 u104 104),Z5726,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 (R (R Z2930 u104 104) u116 116) 120),Z6524,(R u120 (R (R Z2930 u104 104) u116 116) 120),(R u120 (R (R Z2930 u104 104) u116 116) 120)⟩⟩,⟨⟨Z464,(R (R Z4115 u14 14) u78 78),(R (R Z7787 u104 104) u108 108),Z464⟩,⟨Z1475,(R Z5181 u84 84),Z1475,Z1475⟩,⟨Z2255,(R Z5962 u75 75),Z2255,Z2255⟩,⟨(R u126 Z3205 126),Z6733,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4787 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1657,(R Z5353 u90 90),Z1657,Z1657⟩,⟨Z2441,Z6112,Z2441,Z2441⟩,⟨Z3422,Z6887,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,(R (R Z7261 u75 75) u108 108),(R u1 Z38 1)⟩,⟨Z1032,(R (R Z4969 u14 14) u78 78),Z1032,Z1032⟩,⟨Z1833,Z5636,Z1833,Z1833⟩,⟨(R Z2691 u56 56),Z6370,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 Z315 7),Z3859,(R Z7574 u108 108),(R u7 Z315 7)⟩,⟨Z1203,(R Z5062 u84 84),Z1203,Z1203⟩,⟨(R u71 Z2021 71),Z5766,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2952 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z548,Z4399,(R (R Z7823 u104 104) u108 108),Z548⟩,⟨Z1553,Z5227,Z1553,Z1553⟩,⟨Z2316,Z6002,Z2316,Z2316⟩,⟨(R Z3260 u123 123),(R Z6783 u28 28),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z802,Z4848,Z802,Z802⟩,⟨(R u65 Z1704 65),(R Z5381 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2490,(R Z6178 u75 75),Z2490,Z2490⟩,⟨Z3488,Z6926,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3726,Z7336,(R u65 Z70 65)⟩,⟨Z1077,(R (R Z4989 u14 14) u78 78),Z1077,Z1077⟩,⟨Z1888,(R Z5668 u117 117),Z1888,Z1888⟩,⟨(R u62 Z2789 62),(R Z6410 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z336 7),Z3881,(R (R Z7623 u104 104) u108 108),(R u7 Z336 7)⟩,⟨(R u57 Z1245 57),(R Z5107 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2115 121),Z5788,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3019 57),(R Z6616 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z4659 u117 117),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R u91 Z1586 91),Z5267,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u62 Z2356 62),(R Z6034 u75 75),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3321,Z6817,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z845 65),Z4893,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,(R Z5417 u90 90),Z1743,Z1743⟩,⟨(R u121 Z2548 121),(R (R Z6226 u75 75) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3524,(R Z7038 u75 75),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z166,Z3759,(R (R Z7449 u28 28) u108 108),Z166⟩,⟨Z1121,(R (R (R Z5008 u14 14) u78 78) u117 117),Z1121,Z1121⟩,⟨Z1929,Z5696,Z1929,Z1929⟩,⟨(R Z2849 u56 56),(R Z6456 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z387,(R (R Z4071 u14 14) u78 78),(R Z7742 u28 28),Z387⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R Z5144 u84 84) u117 117),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨Z2162,(R Z5843 u117 117),Z2162,Z2162⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6668 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R (R Z4745 u14 14) u78 78),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1633,Z5306,Z1633,Z1633⟩,⟨Z2411,Z6074,Z2411,Z2411⟩,⟨Z3373,(R Z6861 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z887,(R (R (R Z4916 u14 14) u78 78) u84 84),Z887,Z887⟩,⟨Z1762,Z5544,Z1762,Z1762⟩,⟨(R Z2608 u116 116),Z6272,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3589,(R Z7129 u28 28),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3606,Z7146,(R u1 Z4 1)⟩,⟨(R Z913 u84 84),(R (R Z4923 u14 14) u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1787 u43 43),Z5560,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2618,(R Z6288 u116 116),Z2618,Z2618⟩⟩,⟨⟨Z189,Z3776,(R Z7463 u104 104),Z189⟩,⟨Z1127,(R (R Z5015 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1936,(R Z5703 u117 117),Z1936,Z1936⟩,⟨(R u120 Z2859 120),(R Z6476 u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4089 u14 14) u78 78),(R (R Z7752 u28 28) u116 116),(R u65 Z421 65)⟩,⟨(R u91 Z1430 91),(R (R Z5153 u84 84) u117 117),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2186 u108 108),Z5852,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u62 Z3191 62),(R (R Z6684 u104 104) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4751 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1643,(R Z5334 u90 90),Z1643,Z1643⟩,⟨Z2429,(R Z6084 u104 104),Z2429,Z2429⟩,⟨Z3382,Z6868,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3641,(R Z7182 u75 75),(R u65 Z23 65)⟩,⟨Z974,(R (R (R Z4942 u14 14) u78 78) u90 90),Z974,Z974⟩,⟨Z1822,(R Z5604 u117 117),Z1822,Z1822⟩,⟨Z2668,Z6340,Z2668,Z2668⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3820,(R (R Z7529 u28 28) u116 116),(R (R Z294 u69 69) u78 78)⟩,⟨(R u71 Z1165 71),(R (R Z5042 u14 14) u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1987 7),(R Z5734 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),(R Z6538 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4170 u84 84),(R Z7799 u108 108),(R (R Z489 u78 78) u90 90)⟩,⟨Z1487,(R Z5192 u84 84),Z1487,Z1487⟩,⟨Z2260,Z5974,Z2260,Z2260⟩,⟨(R u126 Z3210 126),(R Z6746 u116 116),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z768,(R Z4794 u90 90),Z768,Z768⟩,⟨(R u1 Z1672 1),(R Z5362 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,(R Z6130 u28 28),Z2454,Z2454⟩,⟨Z3430,Z6892,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3690,(R (R (R Z7288 u75 75) u108 108) u116 116),(R u1 Z43 1)⟩,⟨Z1049,(R (R (R Z4975 u14 14) u78 78) u117 117),Z1049,Z1049⟩,⟨Z1838,Z5653,Z1838,Z1838⟩,⟨Z2729,(R Z6382 u104 104),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z321 71),Z3864,(R Z7590 u28 28),(R u71 Z321 71)⟩,⟨Z1210,(R Z5068 u84 84),Z1210,Z1210⟩,⟨Z2041,Z5772,Z2041,Z2041⟩,⟨(R u121 Z2961 121),(R Z6584 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z557,Z4511,(R (R Z7843 u104 104) u108 108),Z557⟩,⟨Z1568,Z5245,Z1568,Z1568⟩,⟨Z2332,(R Z6014 u108 108),Z2332,Z2332⟩,⟨(R u126 Z3294 126),(R Z6796 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z807 u78 78),(R Z4864 u117 117),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1723,(R Z5396 u90 90),Z1723,Z1723⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6194 u28 28) u75 75),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3501,(R Z6982 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3735,(R (R Z7358 u28 28) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1102 u30 30),(R (R Z4995 u14 14) u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1898,Z5682,Z1898,Z1898⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6424,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z3974 u14 14) u78 78),(R (R Z7648 u28 28) u108 108),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),(R Z5127 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5822,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3092 u64 64),(R Z6634 u104 104),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z618,(R Z4719 u117 117),Z618,Z618⟩,⟨(R u91 Z1592 91),Z5286,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u126 Z2377 126),Z6044,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3328,Z6832,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z854 65),(R Z4900 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1751,Z5524,Z1751,Z1751⟩,⟨Z2573,Z6240,Z2573,Z2573⟩,⟨Z3545,(R Z7077 u104 104),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R Z7150 u116 116),(R u1 Z9 1)⟩,⟨Z917,(R (R Z4927 u14 14) u78 78),Z917,Z917⟩,⟨(R u107 Z1793 107),Z5565,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2632,Z6300,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3789,(R (R Z7481 u104 104) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5020 u14 14) u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1957,Z5710,Z1957,Z1957⟩,⟨(R Z2877 u117 117),(R Z6488 u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4094 u14 14) u78 78),(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z436 u75 75)⟩,⟨Z1459,(R Z5166 u84 84),Z1459,Z1459⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z5859 u117 117),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨(R u126 Z3198 126),(R (R Z6695 u108 108) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4761 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1650,(R Z5339 u90 90),Z1650,Z1650⟩,⟨(R u107 Z2433 107),(R Z6094 u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3388,(R (R Z6879 u108 108) u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R Z7204 u75 75),(R u65 Z31 65)⟩,⟨Z982,(R (R (R Z4947 u14 14) u78 78) u90 90),Z982,Z982⟩,⟨Z1826,Z5615,Z1826,Z1826⟩,⟨Z2675,Z6350,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z304 7),Z3825,(R (R Z7559 u104 104) u116 116),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R (R Z5049 u14 14) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),Z5741,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2944 57),(R Z6548 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4239 u117 117),(R (R Z7810 u104 104) u116 116),(R Z514 u27 27)⟩,⟨Z1497,(R Z5200 u90 90),Z1497,Z1497⟩,⟨(R Z2266 u43 43),Z5982,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R Z3233 u64 64),(R (R Z6760 u75 75) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z780 u14 14),(R Z4822 u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1692 65),(R Z5368 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,(R Z6150 u104 104),Z2461,Z2461⟩,⟨Z3446,(R Z6896 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,Z7314,(R u65 Z63 65)⟩,⟨Z1060,(R (R Z4980 u14 14) u78 78),Z1060,Z1060⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5659 u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2743,Z6392,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z329 71),Z3874,(R Z7594 u28 28),(R u71 Z329 71)⟩,⟨(R u120 Z1223 120),(R (R Z5080 u84 84) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2054 u56 56),Z5777,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6594 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z583,(R Z4575 u117 117),(R (R Z7849 u108 108) u116 116),Z583⟩,⟨(R Z1579 u27 27),Z5256,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2344,(R Z6022 u116 116),Z2344,Z2344⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6805,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z811,Z4883,Z811,Z811⟩,⟨Z1734,(R Z5403 u90 90),Z1734,Z1734⟩,⟨(R u57 Z2512 57),(R Z6204 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3509,(R (R Z6999 u28 28) u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z141,Z3749,(R Z7394 u108 108),Z141⟩,⟨Z1107,(R (R Z5000 u14 14) u78 78),Z1107,Z1107⟩,⟨(R (R Z1920 u69 69) u117 117),Z5687,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u126 Z2818 126),(R Z6436 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4049 u14 14) u78 78) u84 84),(R (R Z7683 u108 108) u116 116),(R u71 Z361 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5133 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2140,Z5830,Z2140,Z2140⟩,⟨(R (R (R Z3118 u108 108) u116 116) u123 123),(R Z6646 u116 116),(R (R (R Z3118 u108 108) u116 116) u123 123),(R (R (R Z3118 u108 108) u116 116) u123 123)⟩⟩,⟨⟨Z625,(R (R Z4737 u14 14) u78 78),Z625,Z625⟩,⟨(R u91 Z1598 91),Z5293,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u126 Z2388 126),Z6052,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3351,(R (R Z6844 u28 28) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z866,(R (R (R Z4908 u14 14) u78 78) u84 84),Z866,Z866⟩,⟨Z1755,(R Z5528 u117 117),Z1755,Z1755⟩,⟨Z2582,Z6252,Z2582,Z2582⟩,⟨Z3550,(R Z7085 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3618,(R Z7158 u104 104),(R u1 Z14 1)⟩,⟨(R Z941 u27 27),(R (R Z4932 u14 14) u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1803,(R Z5582 u117 117),Z1803,Z1803⟩,⟨Z2652,(R Z6312 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R Z268 u14 14),Z3801,Z7490,(R Z268 u14 14)⟩,⟨(R u7 Z1143 7),(R (R (R Z5032 u14 14) u78 78) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1973 u104 104),Z5715,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 (R (R Z2927 u104 104) u116 116) 120),Z6512,(R u120 (R (R Z2927 u104 104) u116 116) 120),(R u120 (R (R Z2927 u104 104) u116 116) 120)⟩⟩,⟨⟨Z460,(R (R (R Z4105 u14 14) u78 78) u117 117),(R (R Z7766 u28 28) u116 116),Z460⟩,⟨(R Z1470 u30 30),(R Z5173 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),Z5954,(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨(R u126 Z3202 126),Z6713,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4778,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1654,(R (R Z5348 u90 90) u117 117),Z1654,Z1654⟩,⟨(R u107 Z2438 107),Z6106,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3415,(R Z6884 u75 75),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3663,(R (R Z7234 u75 75) u108 108),Z35⟩,⟨(R Z995 u28 28),(R (R Z4966 u14 14) u78 78),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1830,Z5632,Z1830,Z1830⟩,⟨Z2682,(R Z6362 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z309 7),Z3840,(R Z7564 u116 116),(R u7 Z309 7)⟩,⟨Z1184,(R (R Z5056 u14 14) u78 78),Z1184,Z1184⟩,⟨(R u71 Z2016 71),Z5752,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2948 57),(R (R Z6555 u28 28) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z4311 u90 90),(R Z7814 u108 108),(R (R Z519 u27 27) u43 43)⟩,⟨(R u126 Z1535 126),(R Z5206 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2304,(R Z5992 u28 28),Z2304,Z2304⟩,⟨Z3257,(R Z6775 u108 108),Z3257,Z3257⟩⟩,⟨⟨Z791,Z4843,Z791,Z791⟩,⟨(R u65 Z1700 65),(R Z5376 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2477 u64 64),(R Z6172 u75 75),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3471,Z6900,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R Z7328 u108 108),(R u65 Z67 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z4985 u14 14) u78 78),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1871,Z5665,Z1871,Z1871⟩,⟨(R u62 Z2777 62),Z6400,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3878,Z7612,(R u71 (R Z333 u69 69) 71)⟩,⟨Z1235,(R (R Z5086 u84 84) u90 90),Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z5782,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6610 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z593 u75 75),(R Z4635 u117 117),(R Z593 u75 75),(R Z593 u75 75)⟩,⟨Z1583,Z5262,Z1583,Z1583⟩,⟨Z2348,Z6030,Z2348,Z2348⟩,⟨Z3318,(R Z6813 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z823 1),Z4888,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1739,(R Z5411 u90 90),Z1739,Z1739⟩,⟨(R u121 Z2541 121),(R (R Z6216 u75 75) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3519,(R Z7025 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z163,Z3755,(R Z7413 u28 28),Z163⟩,⟨Z1114,(R (R Z5005 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1924,Z5692,Z1924,Z1924⟩,⟨Z2839,Z6448,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4065 u14 14) u78 78),(R Z7701 u108 108),(R u71 Z366 71)⟩,⟨(R u91 Z1378 91),(R Z5140 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2159,Z5837,Z2159,Z2159⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6656 u104 104),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R (R Z4741 u14 14) u78 78),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5299 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2403,Z6066,Z2403,Z2403⟩,⟨Z3357,Z6856,Z3357,Z3357⟩⟩,⟨⟨Z879,(R (R (R Z4913 u14 14) u78 78) u84 84),Z879,Z879⟩,⟨Z1759,Z5535,Z1759,Z1759⟩,⟨Z2596,Z6262,Z2596,Z2596⟩,⟨Z3568,(R Z7114 u108 108),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R (R Z7168 u108 108) u116 116),(R u1 Z18 1)⟩,⟨(R u91 Z961 91),(R (R (R Z4938 u14 14) u78 78) u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1818,Z5591,Z1818,Z1818⟩,⟨(R (R Z2661 u116 116) u123 123),Z6328,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R Z272 u14 14),Z3808,(R Z7499 u116 116),(R Z272 u14 14)⟩,⟨(R u7 Z1149 7),(R (R Z5037 u14 14) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1977,(R Z5728 u117 117),Z1977,Z1977⟩,⟨(R u57 Z2935 57),(R Z6526 u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z470,(R (R Z4118 u14 14) u78 78),(R Z7788 u104 104),Z470⟩,⟨Z1476,(R Z5182 u84 84),Z1476,Z1476⟩,⟨Z2256,Z5966,Z2256,Z2256⟩,⟨(R u126 Z3206 126),(R Z6738 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4789 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1658,(R Z5355 u90 90),Z1658,Z1658⟩,⟨Z2443,Z6114,Z2443,Z2443⟩,⟨Z3424,Z6888,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,(R (R Z7268 u75 75) u108 108),(R u1 Z39 1)⟩,⟨Z1038,(R (R Z4971 u14 14) u78 78),Z1038,Z1038⟩,⟨Z1834,Z5642,Z1834,Z1834⟩,⟨Z2720,Z6374,Z2720,Z2720⟩⟩,⟨⟨(R u7 Z316 7),Z3860,(R Z7578 u28 28),(R u7 Z316 7)⟩,⟨(R Z1205 u56 56),(R Z5063 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u71 Z2022 71),Z5767,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2953 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z550,(R Z4405 u117 117),(R (R Z7825 u104 104) u116 116),Z550⟩,⟨Z1556,(R Z5231 u117 117),Z1556,Z1556⟩,⟨Z2318,Z6004,Z2318,Z2318⟩,⟨(R Z3263 u123 123),(R Z6789 u108 108),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z803,Z4852,Z803,Z803⟩,⟨Z1712,(R Z5390 u90 90),Z1712,Z1712⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6180 u75 75),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3489,(R Z6928 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3727,Z7337,(R u65 Z71 65)⟩,⟨Z1079,(R (R Z4990 u14 14) u78 78),Z1079,Z1079⟩,⟨Z1893,Z5670,Z1893,Z1893⟩,⟨(R u62 Z2790 62),(R Z6411 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z337 7),Z3882,(R (R Z7625 u104 104) u116 116),(R u7 Z337 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5108 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2117 121),Z5817,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),Z6620,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),Z4666,(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨Z1588,Z5271,Z1588,Z1588⟩,⟨(R u62 Z2360 62),(R Z6036 u75 75),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3322,Z6818,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z847 65),(R Z4894 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1744,Z5516,Z1744,Z1744⟩,⟨(R Z2556 u117 117),(R (R Z6228 u75 75) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3525,(R (R Z7043 u28 28) u75 75),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z178,Z3760,(R (R Z7451 u28 28) u116 116),Z178⟩,⟨Z1123,(R (R Z5010 u14 14) u78 78),Z1123,Z1123⟩,⟨Z1930,Z5697,Z1930,Z1930⟩,⟨(R Z2850 u56 56),Z6460,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4074 u14 14) u78 78),(R (R Z7743 u28 28) u104 104),(R u1 Z389 1)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),(R Z5146 u84 84),(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨Z2171,Z5845,Z2171,Z2171⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6672,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4746 u14 14) u78 78),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1635,(R Z5308 u117 117),Z1635,Z1635⟩,⟨Z2415,Z6076,Z2415,Z2415⟩,⟨Z3375,Z6863,Z3375,Z3375⟩⟩,⟨⟨Z897,(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),Z897,Z897⟩,⟨Z1763,Z5545,Z1763,Z1763⟩,⟨(R Z2610 u116 116),(R Z6276 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3591,(R (R Z7133 u28 28) u108 108),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3609,(R Z7147 u104 104),(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4924 u14 14) u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1788,Z5561,Z1788,Z1788⟩,⟨Z2619,Z6292,Z2619,Z2619⟩⟩,⟨⟨(R Z190 u84 84),Z3778,(R Z7464 u108 108),(R Z190 u84 84)⟩,⟨Z1128,(R (R Z5016 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1937,(R Z5704 u117 117),Z1937,Z1937⟩,⟨(R u120 Z2860 120),(R Z6478 u108 108),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4090 u14 14) u78 78),(R (R Z7754 u28 28) u104 104),(R u65 Z422 65)⟩,⟨Z1439,(R Z5155 u84 84),Z1439,Z1439⟩,⟨Z2187,Z5855,Z2187,Z2187⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6688 u104 104),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4752 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1644,(R Z5335 u90 90),Z1644,Z1644⟩,⟨Z2430,(R Z6086 u108 108),Z2430,Z2430⟩,⟨Z3384,(R (R Z6874 u104 104) u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,(R (R Z7184 u75 75) u108 108),(R u65 Z25 65)⟩,⟨Z976,(R (R (R Z4944 u14 14) u78 78) u90 90),Z976,Z976⟩,⟨Z1823,Z5606,Z1823,Z1823⟩,⟨Z2669,(R Z6342 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3822,(R Z7535 u108 108),(R (R Z295 u69 69) u78 78)⟩,⟨(R u71 Z1167 71),(R (R (R Z5043 u14 14) u78 78) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),Z5736,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),(R Z6542 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4187 u84 84),(R Z7801 u116 116),(R Z490 u90 90)⟩,⟨Z1490,(R Z5196 u90 90),Z1490,Z1490⟩,⟨Z2261,Z5976,Z2261,Z2261⟩,⟨Z3211,(R Z6749 u75 75),Z3211,Z3211⟩⟩,⟨⟨Z777,(R (R Z4795 u90 90) u117 117),Z777,Z777⟩,⟨(R u1 Z1677 1),(R Z5365 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2455,(R Z6132 u28 28),Z2455,Z2455⟩,⟨Z3441,Z6893,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,(R (R Z7289 u75 75) u108 108),(R u1 Z44 1)⟩,⟨Z1050,(R (R Z4977 u14 14) u78 78),Z1050,Z1050⟩,⟨Z1848,Z5655,Z1848,Z1848⟩,⟨Z2735,(R Z6384 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z322 71),Z3866,(R Z7591 u28 28),(R u71 Z322 71)⟩,⟨(R u120 Z1212 120),(R Z5071 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2051 u56 56),Z5773,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u121 Z2962 121),(R Z6586 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z559,Z4531,(R (R (R Z7844 u104 104) u108 108) u116 116),Z559⟩,⟨Z1569,Z5247,Z1569,Z1569⟩,⟨Z2334,(R Z6016 u108 108),Z2334,Z2334⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6801 u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z808 u78 78),Z4866,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1724,(R Z5397 u90 90),Z1724,Z1724⟩,⟨(R (R Z2506 u104 104) u108 108),(R (R Z6196 u28 28) u75 75),(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,⟨Z3503,(R Z6993 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3737,(R (R Z7360 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R (R Z4996 u14 14) u78 78),Z1103,Z1103⟩,⟨Z1899,(R Z5683 u117 117),Z1899,Z1899⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6428,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z3978 u84 84),(R (R Z7650 u28 28) u116 116),(R u7 Z342 7)⟩,⟨Z1296,(R Z5128 u84 84),Z1296,Z1296⟩,⟨(R u121 Z2126 121),Z5823,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6636 u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4733 u14 14) u78 78) u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1594,(R Z5288 u117 117),Z1594,Z1594⟩,⟨(R u126 Z2380 126),Z6046,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3333,(R Z6837 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1752,Z5525,Z1752,Z1752⟩,⟨Z2576,Z6244,Z2576,Z2576⟩,⟨Z3546,(R Z7078 u108 108),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3614,Z7151,(R u1 Z11 1)⟩,⟨Z924,(R (R Z4929 u14 14) u78 78),Z924,Z924⟩,⟨(R u107 Z1796 107),Z5566,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2634,Z6304,Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3792,(R Z7482 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5029 u14 14) u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1959,Z5711,Z1959,Z1959⟩,⟨(R u120 Z2913 120),Z6492,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z440,(R (R Z4097 u14 14) u78 78),(R (R Z7763 u28 28) u108 108),Z440⟩,⟨Z1461,(R Z5170 u84 84),Z1461,Z1461⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R Z5871 u117 117),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,⟨(R u126 Z3199 126),(R Z6700 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4762 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1651,(R Z5342 u90 90),Z1651,Z1651⟩,⟨(R u107 Z2434 107),Z6098,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3390,(R Z6880 u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R (R Z7211 u75 75) u108 108),(R u65 Z32 65)⟩,⟨Z983,(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),Z983,Z983⟩,⟨Z1827,Z5626,Z1827,Z1827⟩,⟨Z2676,Z6352,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z305 7),Z3830,(R Z7561 u108 108),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),(R (R Z5050 u14 14) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1996 7),Z5742,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),(R (R Z6550 u28 28) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4259 u90 90),(R Z7811 u104 104),(R Z515 u43 43)⟩,⟨Z1498,(R Z5201 u90 90),Z1498,Z1498⟩,⟨(R Z2267 u43 43),Z5984,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R Z3234 u64 64),Z6767,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z782 u14 14),(R Z4834 u117 117),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u65 Z1694 65),(R (R Z5369 u90 90) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,(R Z6154 u108 108),Z2463,Z2463⟩,⟨Z3447,(R Z6897 u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,Z7320,(R u65 Z64 65)⟩,⟨(R Z1070 u69 69),(R (R Z4981 u14 14) u78 78),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5661,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2744,(R Z6394 u116 116),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z330 71),Z3875,(R (R Z7595 u28 28) u116 116),(R u71 Z330 71)⟩,⟨(R u120 Z1224 120),(R (R Z5081 u84 84) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2055 u56 56),Z5778,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6596 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z584,Z4582,(R (R Z7851 u108 108) u116 116),Z584⟩,⟨(R u91 Z1580 91),Z5257,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2345,(R Z6024 u116 116),Z2345,Z2345⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6807,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u1 Z814 1),Z4884,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,(R (R Z5404 u90 90) u117 117),Z1735,Z1735⟩,⟨(R u57 Z2515 57),(R Z6208 u75 75),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3512,(R Z7012 u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z160,Z3750,Z7398,Z160⟩,⟨Z1108,(R (R Z5001 u14 14) u78 78),Z1108,Z1108⟩,⟨(R (R Z1921 u69 69) u117 117),Z5688,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2825,Z6440,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4050 u14 14) u78 78) u84 84),(R (R Z7692 u28 28) u104 104),(R u71 Z362 71)⟩,⟨(R u91 Z1368 91),(R Z5136 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2149,Z5831,Z2149,Z2149⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z6648 u116 116),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z638,(R (R Z4738 u14 14) u78 78),Z638,Z638⟩,⟨Z1603,(R Z5294 u117 117),Z1603,Z1603⟩,⟨(R u126 Z2391 126),Z6056,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3352,(R (R Z6846 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z873,(R (R (R Z4909 u14 14) u78 78) u84 84),Z873,Z873⟩,⟨Z1756,Z5530,Z1756,Z1756⟩,⟨Z2584,(R Z6254 u28 28),Z2584,Z2584⟩,⟨Z3563,(R Z7091 u108 108),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R (R Z7163 u104 104) u108 108),(R u1 Z15 1)⟩,⟨(R Z942 u27 27),(R (R (R Z4933 u14 14) u78 78) u117 117),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u107 Z1805 107),(R Z5583 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2655,Z6316,Z2655,Z2655⟩⟩,⟨⟨(R Z269 u14 14),Z3803,(R Z7491 u28 28),(R Z269 u14 14)⟩,⟨(R u7 Z1145 7),(R (R Z5034 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1974 u104 104),Z5716,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z6516 u104 104),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4107 u14 14) u78 78) u117 117),(R Z7771 u104 104),(R Z461 u14 14)⟩,⟨(R Z1471 u30 30),(R Z5176 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2253,Z5956,Z2253,Z2253⟩,⟨(R u126 Z3203 126),Z6724,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4779,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1655,(R Z5351 u90 90),Z1655,Z1655⟩,⟨(R u107 Z2439 107),Z6108,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3417,Z6885,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R (R (R Z7253 u28 28) u75 75) u108 108),(R u1 Z36 1)⟩,⟨(R Z996 u28 28),(R (R Z4967 u14 14) u78 78),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1831,Z5633,Z1831,Z1831⟩,⟨Z2686,Z6366,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z310 7),Z3854,(R Z7566 u116 116),(R u7 Z310 7)⟩,⟨Z1187,(R (R Z5057 u84 84) u90 90),Z1187,Z1187⟩,⟨(R u71 Z2018 71),Z5761,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2950 121),(R (R Z6556 u28 28) u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z546,Z4390,(R Z7821 u116 116),Z546⟩,⟨(R u126 Z1541 126),(R Z5207 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2308,Z5996,Z2308,Z2308⟩,⟨(R Z3258 u123 123),Z6779,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z794,(R Z4845 u117 117),Z794,Z794⟩,⟨(R u65 Z1701 65),(R Z5377 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2480 u64 64),(R Z6174 u75 75),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3472,(R (R Z6913 u75 75) u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,Z7332,(R u65 Z68 65)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z4986 u14 14) u78 78),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1879,Z5666,Z1879,Z1879⟩,⟨(R u62 Z2780 62),Z6404,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z334,Z3879,(R Z7621 u116 116),Z334⟩,⟨(R u57 Z1242 57),(R (R Z5087 u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2102 57),(R Z5784 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6612 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),Z4646,(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨(R u91 Z1584 91),(R Z5264 u117 117),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u62 Z2351 62),Z6031,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3319,Z6815,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z840 65),Z4889,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1740,(R (R Z5413 u90 90) u117 117),Z1740,Z1740⟩,⟨(R u121 Z2542 121),(R (R Z6218 u75 75) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3521,(R (R Z7032 u108 108) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z164,Z3756,(R Z7421 u116 116),Z164⟩,⟨Z1116,(R (R Z5006 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1925,Z5693,Z1925,Z1925⟩,⟨Z2843,Z6452,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4066 u14 14) u78 78),(R (R Z7737 u28 28) u108 108),(R u71 Z368 71)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5141 u84 84),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2160,Z5838,Z2160,Z2160⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6660 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R (R Z4743 u14 14) u78 78),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5301,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2404,Z6068,Z2404,Z2404⟩,⟨Z3359,(R Z6858 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z882,(R (R (R Z4914 u14 14) u78 78) u84 84),Z882,Z882⟩,⟨Z1760,(R Z5538 u117 117),Z1760,Z1760⟩,⟨Z2605,Z6264,Z2605,Z2605⟩,⟨Z3569,(R Z7118 u28 28),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R Z7169 u108 108),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4939 u14 14) u78 78) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1819,Z5592,Z1819,Z1819⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z6330 u104 104),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨Z286,Z3813,Z7500,Z286⟩,⟨(R u71 Z1158 71),(R (R (R Z5038 u14 14) u78 78) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1981 7),Z5730,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2936 57),Z6532,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z481,(R (R Z4119 u14 14) u78 78),(R Z7791 u108 108),Z481⟩,⟨Z1481,(R Z5185 u84 84),Z1481,Z1481⟩,⟨Z2257,Z5968,Z2257,Z2257⟩,⟨(R u126 Z3207 126),Z6741,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4791 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,(R Z5356 u90 90),Z1659,Z1659⟩,⟨(R u107 Z2444 107),Z6118,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3425,Z6889,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,(R Z7269 u75 75),(R u1 Z40 1)⟩,⟨Z1044,(R (R Z4972 u14 14) u78 78),Z1044,Z1044⟩,⟨Z1835,(R Z5648 u117 117),Z1835,Z1835⟩,⟨Z2722,Z6376,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z317 7),Z3861,(R Z7586 u116 116),(R u7 Z317 7)⟩,⟨(R Z1206 u56 56),(R Z5065 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2023 71),Z5768,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),Z6572,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z551,(R Z4407 u117 117),(R (R Z7828 u108 108) u116 116),Z551⟩,⟨Z1557,Z5233,Z1557,Z1557⟩,⟨Z2319,Z6008,Z2319,Z2319⟩,⟨(R u126 Z3291 126),(R Z6791 u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z804,Z4857,Z804,Z804⟩,⟨Z1714,(R Z5391 u90 90),Z1714,Z1714⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6184 u75 75),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3491,(R Z6955 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3729,(R Z7341 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R (R Z4991 u14 14) u78 78),Z1082,Z1082⟩,⟨Z1894,Z5671,Z1894,Z1894⟩,⟨(R u62 Z2792 62),(R Z6412 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z338 7),Z3883,(R Z7630 u116 116),(R u7 Z338 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5109 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2119 121),Z5818,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),(R Z6622 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z599,Z4671,Z599,Z599⟩,⟨Z1589,(R Z5273 u117 117),Z1589,Z1589⟩,⟨(R u62 Z2362 62),Z6038,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3324,Z6822,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z849 65),Z4896,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,Z5519,Z1746,Z1746⟩,⟨Z2560,(R Z6232 u75 75),Z2560,Z2560⟩,⟨Z3528,(R (R Z7049 u75 75) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z182,Z3762,(R Z7456 u104 104),Z182⟩,⟨Z1124,(R (R Z5011 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1931,(R Z5698 u117 117),Z1931,Z1931⟩,⟨(R u120 Z2856 120),Z6464,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4081 u14 14) u78 78),(R (R Z7744 u28 28) u108 108),(R u1 Z392 1)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R Z5150 u84 84),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨Z2180,Z5846,Z2180,Z2180⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6674 u104 104) u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z705,(R (R (R Z4747 u14 14) u78 78) u117 117),Z705,Z705⟩,⟨Z1637,(R Z5309 u117 117),Z1637,Z1637⟩,⟨(R Z2423 u43 43),Z6078,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3376,(R Z6864 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z909,(R (R (R Z4919 u14 14) u78 78) u84 84),Z909,Z909⟩,⟨Z1764,(R Z5547 u117 117),Z1764,Z1764⟩,⟨Z2611,(R Z6278 u108 108),Z2611,Z2611⟩,⟨Z3593,(R (R Z7135 u28 28) u116 116),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3610,(R Z7148 u108 108),(R u1 Z6 1)⟩,⟨(R Z915 u90 90),(R (R Z4925 u14 14) u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1790 u43 43),(R Z5562 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2620,Z6294,Z2620,Z2620⟩⟩,⟨⟨(R Z191 u84 84),Z3780,Z7465,(R Z191 u84 84)⟩,⟨Z1129,(R (R (R Z5017 u14 14) u78 78) u117 117),Z1129,Z1129⟩,⟨Z1945,Z5707,Z1945,Z1945⟩,⟨Z2868,(R Z6480 u108 108),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4091 u14 14) u78 78),(R (R Z7757 u28 28) u116 116),(R u65 Z430 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5156 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2188 u108 108),Z5856,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3195 126),(R Z6690 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4754 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1646,(R (R Z5336 u90 90) u117 117),Z1646,Z1646⟩,⟨Z2431,Z6090,Z2431,Z2431⟩,⟨Z3385,(R (R Z6876 u104 104) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R (R Z7198 u75 75) u108 108),(R u65 Z26 65)⟩,⟨Z977,(R (R (R Z4945 u14 14) u78 78) u90 90),Z977,Z977⟩,⟨Z1824,Z5610,Z1824,Z1824⟩,⟨Z2670,(R Z6344 u116 116),Z2670,Z2670⟩⟩,⟨⟨(R Z296 u69 69),Z3823,(R Z7544 u116 116),(R Z296 u69 69)⟩,⟨(R u71 Z1169 71),(R (R Z5045 u14 14) u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),Z5737,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2942 57),(R Z6544 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4197,(R (R Z7808 u104 104) u108 108),(R (R Z491 u78 78) u90 90)⟩,⟨Z1495,(R Z5197 u90 90),Z1495,Z1495⟩,⟨Z2262,Z5978,Z2262,Z2262⟩,⟨Z3231,(R (R Z6754 u28 28) u75 75),Z3231,Z3231⟩⟩,⟨⟨Z778,(R Z4797 u90 90),Z778,Z778⟩,⟨(R u1 Z1678 1),(R Z5366 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2458,Z6134,Z2458,Z2458⟩,⟨Z3443,Z6894,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3692,(R (R Z7290 u75 75) u116 116),(R u1 Z45 1)⟩,⟨Z1051,(R (R Z4978 u14 14) u78 78),Z1051,Z1051⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5656,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2740,(R Z6386 u108 108),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z327 71),Z3868,(R (R Z7592 u28 28) u104 104),(R u71 Z327 71)⟩,⟨(R u120 Z1217 120),(R Z5072 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2052,Z5774,Z2052,Z2052⟩,⟨(R u121 Z2963 121),(R Z6588 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z561,Z4562,(R (R Z7845 u104 104) u108 108),Z561⟩,⟨(R Z1574 u27 27),Z5248,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2336,Z6018,Z2336,Z2336⟩,⟨(R u126 Z3302 126),Z6803,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z809,Z4867,Z809,Z809⟩,⟨Z1726,(R Z5398 u90 90),Z1726,Z1726⟩,⟨Z2507,(R Z6200 u75 75),Z2507,Z2507⟩,⟨Z3505,(R Z6995 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3738,(R Z7366 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1104,(R (R Z4997 u14 14) u78 78),Z1104,Z1104⟩,⟨Z1902,Z5685,Z1902,Z1902⟩,⟨(R u126 Z2815 126),(R Z6432 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4033 u117 117),(R Z7676 u116 116),(R u7 Z343 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5131 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2128 121),(R Z5824 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6638 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4734 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1595,Z5291,Z1595,Z1595⟩,⟨(R u126 Z2382 126),Z6048,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3337,(R Z6841 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z859,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),Z859,Z859⟩,⟨Z1753,Z5526,Z1753,Z1753⟩,⟨Z2579,Z6246,Z2579,Z2579⟩,⟨Z3547,Z7079,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R Z7154 u108 108),(R u1 Z12 1)⟩,⟨(R Z938 u27 27),(R (R Z4930 u14 14) u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1797,(R Z5573 u117 117),Z1797,Z1797⟩,⟨Z2635,Z6308,Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3799,(R (R Z7484 u108 108) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5030 u14 14) u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1971 u104 104),Z5712,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 (R (R Z2925 u104 104) u116 116) 120),Z6500,(R u120 (R (R Z2925 u104 104) u116 116) 120),(R u120 (R (R Z2925 u104 104) u116 116) 120)⟩⟩,⟨⟨Z450,(R (R Z4099 u14 14) u78 78),(R (R (R Z7764 u28 28) u108 108) u116 116),Z450⟩,⟨Z1464,(R Z5171 u84 84),Z1464,Z1464⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R Z5886 u75 75),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,⟨(R u126 Z3200 126),(R Z6704 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4766 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1652,(R Z5344 u90 90),Z1652,Z1652⟩,⟨Z2435,(R Z6102 u75 75),Z2435,Z2435⟩,⟨Z3412,(R Z6881 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,(R (R Z7213 u75 75) u116 116),(R u65 Z33 65)⟩,⟨Z986,(R (R (R Z4950 u14 14) u78 78) u90 90),Z986,Z986⟩,⟨Z1828,(R Z5628 u117 117),Z1828,Z1828⟩,⟨Z2680,Z6354,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z306 7),Z3833,(R (R Z7562 u108 108) u116 116),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5052 u14 14) u78 78) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),Z5745,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),(R (R Z6552 u28 28) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z4283 u90 90),(R Z7812 u108 108),(R (R Z517 u27 27) u43 43)⟩,⟨Z1499,(R Z5203 u90 90),Z1499,Z1499⟩,⟨Z2295,Z5988,Z2295,Z2295⟩,⟨(R Z3235 u64 64),Z6772,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z783,Z4839,Z783,Z783⟩,⟨(R u65 Z1695 65),(R Z5371 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2472,(R Z6162 u116 116),Z2472,Z2472⟩,⟨Z3469,Z6898,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R Z7322 u28 28),(R u65 Z65 65)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z4983 u14 14) u78 78),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5662,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2745,(R Z6396 u116 116),Z2745,Z2745⟩⟩,⟨⟨(R u71 Z331 71),Z3876,(R Z7596 u28 28),(R u71 Z331 71)⟩,⟨(R u120 Z1228 120),(R (R Z5082 u84 84) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2056 u56 56),(R Z5779 u117 117),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6600,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z586,Z4587,Z586,Z586⟩,⟨Z1581,Z5258,Z1581,Z1581⟩,⟨Z2346,Z6028,Z2346,Z2346⟩,⟨(R u126 Z3306 126),(R Z6808 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4885 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1736,(R Z5406 u90 90),Z1736,Z1736⟩,⟨(R u57 Z2518 57),(R Z6212 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3515,Z7013,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z161,Z3753,(R Z7407 u108 108),Z161⟩,⟨Z1110,(R (R Z5002 u14 14) u78 78),Z1110,Z1110⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5689 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2836,(R Z6442 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4058 u14 14) u78 78) u90 90),(R (R Z7693 u28 28) u108 108),(R u71 Z363 71)⟩,⟨(R u91 Z1369 91),(R Z5137 u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2151,(R Z5833 u117 117),Z2151,Z2151⟩,⟨(R (R (R Z3121 u108 108) u116 116) u123 123),Z6652,(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R (R Z3121 u108 108) u116 116) u123 123)⟩⟩,⟨⟨Z641,(R (R Z4739 u14 14) u78 78),Z641,Z641⟩,⟨Z1606,Z5297,Z1606,Z1606⟩,⟨(R Z2396 u78 78),Z6060,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3353,Z6849,Z3353,Z3353⟩⟩,⟨⟨Z875,(R (R (R Z4910 u14 14) u78 78) u84 84),Z875,Z875⟩,⟨Z1757,Z5531,Z1757,Z1757⟩,⟨Z2585,(R Z6256 u28 28),Z2585,Z2585⟩,⟨Z3564,(R Z7093 u116 116),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R Z7164 u104 104),(R u1 Z16 1)⟩,⟨(R Z943 u27 27),(R (R Z4935 u14 14) u78 78),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u107 Z1808 107),Z5586,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2658,Z6318,Z2658,Z2658⟩⟩,⟨⟨Z270,Z3805,(R Z7496 u104 104),Z270⟩,⟨(R u7 Z1146 7),(R (R Z5035 u14 14) u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1975,Z5725,Z1975,Z1975⟩,⟨(R u120 (R (R Z2929 u104 104) u116 116) 120),(R Z6520 u108 108),(R u120 (R (R Z2929 u104 104) u116 116) 120),(R u120 (R (R Z2929 u104 104) u116 116) 120)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4114 u14 14) u78 78),(R Z7772 u108 108),(R Z462 u14 14)⟩,⟨(R Z1472 u30 30),(R Z5178 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2254,Z5958,Z2254,Z2254⟩,⟨(R u126 Z3204 126),(R Z6731 u75 75),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4785 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1656,(R Z5352 u90 90),Z1656,Z1656⟩,⟨(R u107 Z2440 107),Z6110,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3420,Z6886,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3666,(R (R (R Z7255 u28 28) u75 75) u116 116),(R u1 Z37 1)⟩,⟨Z1023,(R (R Z4968 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1832,(R Z5634 u117 117),Z1832,Z1832⟩,⟨(R Z2689 u56 56),Z6368,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z314 7),Z3858,(R Z7568 u28 28),(R u7 Z314 7)⟩,⟨Z1193,(R Z5060 u84 84),Z1193,Z1193⟩,⟨(R u71 Z2019 71),Z5762,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),(R Z6560 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z547,Z4397,Z7822,Z547⟩,⟨(R (R Z1547 u78 78) u90 90),Z5224,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2310,Z5998,Z2310,Z2310⟩,⟨(R Z3259 u123 123),Z6780,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z801,Z4847,Z801,Z801⟩,⟨(R u65 Z1703 65),(R Z5380 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2484,(R Z6176 u75 75),Z2484,Z2484⟩,⟨Z3475,Z6920,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3725,(R Z7333 u28 28),(R u65 Z69 65)⟩,⟨Z1076,(R (R (R Z4987 u14 14) u78 78) u117 117),Z1076,Z1076⟩,⟨Z1882,Z5667,Z1882,Z1882⟩,⟨(R u62 Z2781 62),Z6408,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z335 7),Z3880,Z7622,(R u7 Z335 7)⟩,⟨(R u57 Z1244 57),(R Z5103 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5785 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6614 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),Z4651,(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨(R u91 Z1585 91),Z5266,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u62 Z2354 62),Z6032,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3320,(R Z6816 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z843 65),(R Z4890 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1741,(R (R Z5414 u90 90) u117 117),Z1741,Z1741⟩,⟨(R u121 Z2547 121),(R Z6224 u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3522,(R Z7034 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z165,Z3757,(R (R Z7448 u28 28) u104 104),Z165⟩,⟨Z1119,(R (R Z5007 u14 14) u78 78),Z1119,Z1119⟩,⟨Z1928,(R Z5694 u117 117),Z1928,Z1928⟩,⟨(R Z2848 u56 56),(R Z6454 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4067 u14 14) u78 78),(R (R Z7739 u28 28) u116 116),(R Z386 u104 104)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),(R Z5142 u84 84),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨Z2161,Z5842,Z2161,Z2161⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6664,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R (R Z4744 u14 14) u78 78),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5302,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2409,Z6070,Z2409,Z2409⟩,⟨Z3372,(R Z6859 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z884,(R (R (R Z4915 u14 14) u78 78) u84 84),Z884,Z884⟩,⟨Z1761,Z5540,Z1761,Z1761⟩,⟨(R Z2607 u116 116),Z6268,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3570,(R Z7124 u108 108),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R Z7170 u116 116),(R u65 Z21 65)⟩,⟨Z971,(R (R (R Z4940 u14 14) u78 78) u90 90),Z971,Z971⟩,⟨Z1820,Z5596,Z1820,Z1820⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z6332 u104 104),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨Z289,Z3816,(R Z7512 u28 28),Z289⟩,⟨(R u71 Z1161 71),(R (R Z5040 u14 14) u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1984 7),Z5731,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2938 57),(R Z6534 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4123 u84 84),(R (R Z7792 u108 108) u116 116),(R (R Z487 u78 78) u90 90)⟩,⟨Z1484,(R (R Z5188 u84 84) u117 117),Z1484,Z1484⟩,⟨Z2258,Z5970,Z2258,Z2258⟩,⟨(R u126 Z3208 126),(R Z6743 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z754 u75 75),(R Z4792 u90 90),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u1 Z1663 1),(R Z5357 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2446 107),Z6120,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3427,Z6890,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R (R Z7270 u75 75) u116 116),(R u1 Z41 1)⟩,⟨Z1046,(R (R Z4973 u14 14) u78 78),Z1046,Z1046⟩,⟨Z1836,(R Z5649 u117 117),Z1836,Z1836⟩,⟨Z2723,Z6378,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z319 71),Z3862,(R Z7588 u28 28),(R u71 Z319 71)⟩,⟨(R Z1207 u56 56),(R Z5066 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2032,Z5769,Z2032,Z2032⟩,⟨(R u121 Z2959 121),Z6576,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z553,Z4422,(R Z7836 u104 104),Z553⟩,⟨Z1562,Z5237,Z1562,Z1562⟩,⟨Z2320,(R Z6010 u104 104),Z2320,Z2320⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6793,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z805 u78 78),Z4861,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1715,(R Z5392 u90 90),Z1715,Z1715⟩,⟨(R Z2503 u108 108),(R Z6188 u75 75),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3498,(R Z6957 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3732,Z7347,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R (R Z4992 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1895,Z5680,Z1895,Z1895⟩,⟨(R Z2795 u56 56),Z6416,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u7 Z339 7),Z3885,(R Z7632 u116 116),(R u7 Z339 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5111 u84 84) u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5819 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3071,Z6628,Z3071,Z3071⟩⟩,⟨⟨Z612,(R Z4679 u117 117),Z612,Z612⟩,⟨(R u91 Z1590 91),Z5275,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u62 Z2365 62),Z6040,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3326,(R Z6825 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z851 65),Z4897,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1749,Z5521,Z1749,Z1749⟩,⟨Z2567,Z6236,Z2567,Z2567⟩,⟨Z3531,(R Z7064 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z185,Z3763,(R Z7457 u108 108),Z185⟩,⟨Z1125,(R (R Z5013 u14 14) u78 78),Z1125,Z1125⟩,⟨Z1933,Z5700,Z1933,Z1933⟩,⟨(R u120 Z2857 120),Z6468,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4082 u14 14) u78 78),(R (R Z7746 u28 28) u116 116),(R u1 Z398 1)⟩,⟨(R u91 Z1426 91),(R Z5151 u84 84),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2183 u108 108),(R Z5848 u117 117),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6680 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4749 u14 14) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1638,(R Z5328 u90 90),Z1638,Z1638⟩,⟨(R Z2426 u43 43),Z6080,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3378,(R Z6865 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4920 u14 14) u78 78) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1765,Z5550,Z1765,Z1765⟩,⟨(R Z2612 u116 116),(R Z6280 u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3595,Z7137,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39725 ok39725)
