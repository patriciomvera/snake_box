import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s40643 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131948911853592) (lf 8191147092427720228900) (lf 57349)) (node (lf 58827831877675) (lf 963864884297777196) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134419) (lf 8855473106447699329120) (lf 14430134419) (lf 14430134419)) (node (lf 206716307161192) (lf 5460866824533992112136) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 112711552835717) (lf 1080987063388209176) (lf 972881985465417790) (lf 112711552835717)) (node (lf 12282388643) (lf 125358553464916) (lf 12282388643) (lf 12282388643)) (node (lf 15101272277) (lf 1130493676355878932) (lf 15101272277) (lf 15101272277)) (node (lf 3195163) (lf 7969849198544423469064) (lf 3195163) (lf 3195163))) (node (node (lf 18143619768341) (lf 1008892084881145884) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581121) (lf 8855464076158700388406) (lf 1581121) (lf 1581121)) (node (lf 1603336999258325028) (lf 1103500666699710496) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490135) (lf 828744804740546580) (lf 3490135) (lf 3490135))) (node (node (lf 35736342732825) (lf 1117009263874179112) (lf 35736342732825) (lf 35736342732825)) (node (lf 14564253893) (lf 1035940071595622476) (lf 14564253893) (lf 14564253893)) (node (lf 7584211047) (lf 1130525564072607792) (lf 7584211047) (lf 7584211047)) (node (lf 2684551179) (lf 7969759134248457289750) (lf 2684551179) (lf 2684551179)))) (node (node (node (lf 1335443) (lf 14227767320) (lf 765703203097755686) (lf 1335443)) (node (lf 26941055082509) (lf 1080958476085968940) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406036) (lf 1103469878763061256) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 210014640652382) (lf 7969660047360073564168) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 3288473613) (lf 85769020833820) (lf 7453376422963449479230) (lf 3288473613)) (node (lf 105015777091735) (lf 16107044954) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008927826794610844) (lf 137998642249748) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3326247) (lf 7010429357724455305228) (lf 3326247) (lf 3326247))) (node (node (lf 50031738740763) (lf 94565113888808) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 9150539925943575281722) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118569510) (lf 1103492970386636836) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3514795) (lf 6125057704176870785044) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 1117015860944044072) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 1080980466318393428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194289) (lf 16845832296) (lf 16175194289) (lf 16175194289)) (node (lf 14362001415) (lf 909809595080851478) (lf 14362001415) (lf 14362001415)))) (node (node (node (lf 10000343173) (lf 1035930175722176536) (lf 855775195645329446) (lf 10000343173)) (node (lf 1450155) (lf 112162668904506) (lf 1450155) (lf 1450155)) (node (lf 119311441649815) (lf 1103500665089097736) (lf 119311441649815) (lf 119311441649815)) (node (lf 3514795) (lf 7969714090555602108424) (lf 3514795) (lf 3514795))) (node (node (lf 14161240211) (lf 117658213859356) (lf 8781650096957661364312) (lf 14161240211)) (node (lf 16644513974) (lf 136355548954736) (lf 16644513974) (lf 16644513974)) (node (lf 1827030) (lf 1103500666028621846) (lf 1827030) (lf 1827030)) (node (lf 3211583) (lf 7305604284502109274124) (lf 3211583) (lf 3211583))) (node (node (lf 2214830101) (lf 837769590141796392) (lf 2214830101) (lf 2214830101)) (node (lf 55531042021381) (lf 7896161332227578953792) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500755045) (lf 1103500667102363686) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457387) (lf 972878684514615316) (lf 3457387) (lf 3457387))) (node (node (lf 10773348923200854310916) (lf 11543461932) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14832738507) (lf 1008923970718351446) (lf 14832738507) (lf 14832738507)) (node (lf 2023651) (lf 1130514570298343492) (lf 2023651) (lf 2023651)) (node (lf 1008918473160097803) (lf 7969732118148251156512) (lf 1008918473160097803) (lf 1008918473160097803)))) (node (node (node (lf 9739988966106397196292) (lf 1080980466318344216) (lf 909820590197129258) (lf 9739988966106397196292)) (node (lf 35737416572945) (lf 126456722931776) (lf 35737416572945) (lf 35737416572945)) (node (lf 53332287348761) (lf 1130500272888872972) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244303) (lf 8191102041038283653128) (lf 3244303) (lf 3244303))) (node (node (lf 47830433718291) (lf 7896044218846057807900) (lf 47830433718291) (lf 47830433718291)) (node (lf 483357) (lf 9150449851752004452406) (lf 483357) (lf 483357)) (node (lf 6913040483) (lf 1130522264061280282) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 792710507210866700) (lf 3342663) (lf 3342663))) (node (node (lf 990879889489084556) (lf 105559156588584) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747289221) (lf 8855473088855513284672) (lf 117111747289221) (lf 117111747289221)) (node (lf 58830516477995) (lf 1130514568553513002) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408249) (lf 720658410730946582) (lf 3408249) (lf 3408249))) (node (node (lf 127005875298467) (lf 8486340038001930223660) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 1117010363385987158) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 1103500669518282826) (lf 8121147479) (lf 8121147479)) (node (lf 954848888546885656) (lf 855771897110446112) (lf 954848888546885656) (lf 954848888546885656))))) (node (node (node (node (lf 548869) (lf 918828887084204056) (lf 891813892295540772) (lf 548869)) (node (lf 10994736881380184383498) (lf 8855401020266358947884) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 48933972369429) (lf 9150666049822886068324) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905708437720) (lf 6124949611188743929864) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 112161729912964) (lf 1117018059967332376) (lf 999906881764573252) (lf 112161729912964)) (node (lf 1499191) (lf 136353669906516) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570708) (lf 1103478675661520916) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3391773) (lf 8191327221019652587528) (lf 3391773) (lf 3391773))) (node (node (lf 48930482233367) (lf 9150593952646429409308) (lf 48930482233367) (lf 48930482233367)) (node (lf 4362477601) (lf 864793389076840506) (lf 4362477601) (lf 4362477601)) (node (lf 1099008066820260036) (lf 134700912672800) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3359067) (lf 6125012668180596998164) (lf 3359067) (lf 3359067))) (node (node (lf 53328528744465) (lf 1035945568885194792) (lf 53328528744465) (lf 53328528744465)) (node (lf 14564253833) (lf 1117004865827848268) (lf 14564253833) (lf 14564253833)) (node (lf 7449927759) (lf 134702926594110) (lf 7449927759) (lf 7449927759)) (node (lf 85769020735495) (lf 972878684648833046) (lf 85769020735495) (lf 85769020735495)))) (node (node (node (lf 1089541) (lf 15301640216) (lf 8191147093527231856678) (lf 1089541)) (node (lf 95119232770189) (lf 105565330604086) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 1103473177297993736) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 6051207670890045292552) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 6862963500321660567580) (lf 8191264204709729747014) (lf 1204243)) (node (lf 105015642841239) (lf 15033253984) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690001999) (lf 1130491477466808342) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195179) (lf 7969660049559096819724) (lf 3195179) (lf 3195179))) (node (node (lf 85232590957989897410068490) (lf 12482723880) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 8486529196882861523002) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 1103512761596231716) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457381) (lf 7305649324896429572116) (lf 3457381) (lf 3457381))) (node (node (lf 11476967587) (lf 126450951569448) (lf 11476967587) (lf 11476967587)) (node (lf 13691871426) (lf 8855446078252865290324) (lf 13691871426) (lf 13691871426)) (node (lf 974931) (lf 1103490773108179006) (lf 974931) (lf 974931)) (node (lf 15301640203) (lf 999881587628425238) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 11074117765) (lf 105559156588568) (lf 7969903258232626429990) (lf 11074117765)) (node (lf 1400999) (lf 123157785346106) (lf 1400999) (lf 1400999)) (node (lf 122609976533143) (lf 134699302060040) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211529) (lf 6272631650169745866760) (lf 3211529) (lf 3211529))) (node (node (lf 10182728842672787832836) (lf 126454307012636) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4228341803) (lf 8486340043499488362550) (lf 4228341803) (lf 4228341803)) (node (lf 1585320401457315872) (lf 1130534358420930582) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3350935) (lf 6125039685380314759180) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397525) (lf 1026920777309929512) (lf 88521223397525) (lf 88521223397525)) (node (lf 14295802051) (lf 8265105220901695832128) (lf 14295802051) (lf 14295802051)) (node (lf 66527500754985) (lf 134701315325990) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375473) (lf 7969903248337021779988) (lf 3375473) (lf 3375473))) (node (node (lf 125355869642914) (lf 11543593004) (lf 125355869642914) (lf 125355869642914)) (node (lf 121509793849485) (lf 1080981565830021206) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056403) (lf 134703328591940) (lf 2056403) (lf 2056403)) (node (lf 1035945568885194763) (lf 8191102054232423186464) (lf 1035945568885194763) (lf 1035945568885194763)))) (node (node (node (lf 1122436) (lf 1026938369496236056) (lf 891813893100847152) (lf 1122436)) (node (lf 11216124826914660876304) (lf 116561923440716) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 66526426865689) (lf 1130512367516958732) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178773) (lf 7969759126551875895304) (lf 3178773) (lf 3178773))) (node (node (lf 47832446984211) (lf 864776896402423836) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564735) (lf 8855392018564662329398) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 1130534358689366042) (lf 7181492323) (lf 7181492323)) (node (lf 3391821) (lf 7453340366678639755276) (lf 3391821) (lf 3391821))) (node (node (lf 2214846487) (lf 1116998268757737512) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 8265096220299510841420) (lf 1630279) (lf 1630279)) (node (lf 1630361895557480490) (lf 1130534359763107882) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506553) (lf 7305649325995941199894) (lf 3506553) (lf 3506553))) (node (node (lf 22542605918217) (lf 864785692495446060) (lf 22542605918217) (lf 22542605918217)) (node (lf 1974497) (lf 123152416637018) (lf 1974497) (lf 1974497)) (node (lf 974903) (lf 138002266128458) (lf 974903) (lf 974903)) (node (lf 1116978477548142616) (lf 972865487422292000) (lf 1116978477548142616) (lf 1116978477548142616))))) (node (node (node (node (lf 548875) (lf 1026915279751708696) (lf 8191210142822503530532) (lf 548875)) (node (lf 102266125508770) (lf 1035922479141044268) (lf 102266125508770) (lf 102266125508770)) (node (lf 1531270608053633044) (lf 1117024657037197418) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056379) (lf 5534689829625983565832) (lf 2056379) (lf 2056379))) (node (node (lf 647185) (lf 136347495776280) (lf 108864000032838) (lf 647185)) (node (lf 65425170161703) (lf 126458199326806) (lf 65425170161703) (lf 65425170161703)) (node (lf 1558297154224209946) (lf 1130507970007253012) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277089) (lf 5534689831825006821388) (lf 3277089) (lf 3277089))) (node (node (lf 48929945329673) (lf 9150620974244193681436) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691323553) (lf 864793390150582330) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099008066820014244) (lf 1103478676735262756) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490139) (lf 8781343814799604269076) (lf 3490139) (lf 3490139))) (node (node (lf 87046201075363972919820304) (lf 126450683035688) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1777801) (lf 8412679184486756958292) (lf 1777801) (lf 1777801)) (node (lf 1974385) (lf 138001998348358) (lf 1974385) (lf 1974385)) (node (lf 11543085063) (lf 7969876227838769135638) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 4630585349) (lf 16643981336) (lf 891813892429758502) (lf 4630585349)) (node (lf 130304007577765) (lf 12214550582) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106488855) (lf 1130500272620437512) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 7305586267904576503816) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 8264916049926136627228) (lf 972886378143219782) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 15301689444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376087639) (lf 1130496975025029142) (lf 6376087639) (lf 6376087639)) (node (lf 3178801) (lf 6051207673089068548108) (lf 3178801) (lf 3178801))) (node (node (lf 12483526811) (lf 14362001448) (lf 12483526811) (lf 12483526811)) (node (lf 15235342531) (lf 1080966172667363386) (lf 15235342531) (lf 15235342531)) (node (lf 135805189808295) (lf 1130500274633703462) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424615) (lf 828753600833699860) (lf 3424615) (lf 3424615))) (node (node (lf 15235080355) (lf 136347495776296) (lf 15235080355) (lf 15235080355)) (node (lf 1663170) (lf 8855464092651374805076) (lf 1663170) (lf 1663170)) (node (lf 679987) (lf 1130522266477199422) (lf 679987) (lf 679987)) (node (lf 16107044871) (lf 828750302701420570) (lf 16107044871) (lf 16107044871)))) (node (node (node (lf 13221798021) (lf 1116998268757737496) (lf 8781650069469870669862) (lf 13221798021)) (node (lf 1958055) (lf 131953878499386) (lf 1958055) (lf 1958055)) (node (lf 9076798002144061571222) (lf 1130484879725854732) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326217) (lf 7969732104954111623176) (lf 3326217) (lf 3326217))) (node (node (lf 117108525670533) (lf 6863008536317934354460) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911211163) (lf 7527136373262611120182) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321433) (lf 1130496975293464602) (lf 15101321433) (lf 15101321433)) (node (lf 3195205) (lf 828752500785184780) (lf 3195205) (lf 3195205))) (node (node (lf 121506572230805) (lf 102260621656104) (lf 121506572230805) (lf 121506572230805)) (node (lf 125908377182403) (lf 9150548936441364922432) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642281) (lf 1103478677137915946) (lf 66528037642281) (lf 66528037642281)) (node (lf 3482023) (lf 8781623037976501747732) (lf 3482023) (lf 3482023))) (node (node (lf 125355869642884) (lf 7527091331768779194412) (lf 125355869642884) (lf 125355869642884)) (node (lf 14832738445) (lf 1008923971389489238) (lf 14832738445) (lf 14832738445)) (node (lf 1728691) (lf 1130514570432561222) (lf 1728691) (lf 1728691)) (node (lf 1080987063388209163) (lf 8191147090228696973344) (lf 1080987063388209163) (lf 1080987063388209163)))) (node (node (node (lf 614411) (lf 1117010363385823256) (lf 7453376415266868084784) (lf 614411)) (node (lf 16174817457) (lf 125358016593996) (lf 16174817457) (lf 16174817457)) (node (lf 12691900407449987498008) (lf 134699570495500) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3162391) (lf 8191147077034557440008) (lf 3162391) (lf 3162391))) (node (node (lf 84023517546408279848181766) (lf 864776897476165660) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362592287) (lf 9150548930943806783542) (lf 4362592287) (lf 4362592287)) (node (lf 15504007363) (lf 1103478676466827296) (lf 15504007363) (lf 15504007363)) (node (lf 3391829) (lf 8191264172823892541452) (lf 3391829) (lf 3391829))) (node (node (lf 4228112411) (lf 1117004865827602472) (lf 4228112411) (lf 4228112411)) (node (lf 12027736550504854511622) (lf 8412679180088710447180) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16175177901) (lf 1103489672657010736) (lf 16175177901) (lf 16175177901)) (node (lf 3416479) (lf 6494001593950499291158) (lf 3416479) (lf 3416479))) (node (node (lf 57727112241161) (lf 8486421102795223040044) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107603027) (lf 1117018059967332442) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 134704670769240) (lf 16712130791) (lf 16712130791)) (node (lf 112155286634520) (lf 7305658340891777351716) (lf 112155286634520) (lf 112155286634520))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214255640) (lf 8191327236412815376420) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 8486511174787770613804) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112149942421) (lf 1130484879457419272) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007261) (lf 6124985639985762959368) (lf 2007261) (lf 2007261))) (node (node (lf 647199) (lf 837755296490520604) (lf 999917876880851032) (lf 647199)) (node (lf 11437512784544503480342) (lf 15033172058) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101304989) (lf 1103500665894404116) (lf 15101304989) (lf 15101304989)) (node (lf 3211559) (lf 6124985642184786214924) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 963864884028997672) (lf 1269787) (lf 1269787)) (node (lf 106115624206496) (lf 7896161328929044070458) (lf 106115624206496) (lf 106115624206496)) (node (lf 57731273252903) (lf 1130507971080994852) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375457) (lf 7305631310497920057364) (lf 3375457) (lf 3375457))) (node (node (lf 15033704604) (lf 1026943867054456872) (lf 15033704604) (lf 15033704604)) (node (lf 58829174317131) (lf 9150548947436481200212) (lf 58829174317131) (lf 58829174317131)) (node (lf 202317723713584) (lf 138003206307928) (lf 202317723713584) (lf 202317723713584)) (node (lf 12885426187) (lf 8191246163922941165590) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 2483200005) (lf 954865381221548056) (lf 101166210678822) (lf 2483200005)) (node (lf 1062946280693907620) (lf 12214681654) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215052822) (lf 1103489669972656136) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3318163) (lf 6051252706886319079432) (lf 3318163) (lf 3318163))) (node (node (lf 10403111059) (lf 102265050841116) (lf 8781623067663315697738) (lf 10403111059)) (node (lf 136902151184567) (lf 131956831289446) (lf 136902151184567) (lf 136902151184567)) (node (lf 15034212566) (lf 138001058545686) (lf 15034212566) (lf 15034212566)) (node (lf 3309873) (lf 7969669056758351577100) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236565) (lf 15435874344) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 8486421113790339317824) (lf 1613893) (lf 1613893)) (node (lf 1108012517094375590) (lf 1103489671985922086) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342697) (lf 747678908983590932) (lf 3342697) (lf 3342697))) (node (node (lf 1351717) (lf 105564659515436) (lf 1351717) (lf 1351717)) (node (lf 182524098199564) (lf 9150621005030519259220) (lf 182524098199564) (lf 182524098199564)) (node (lf 2007267) (lf 138001460822078) (lf 2007267) (lf 2007267)) (node (lf 1080963973643681803) (lf 7453250302382673575962) (lf 1080963973643681803) (lf 1080963973643681803)))) (node (node (node (lf 581639) (lf 1008922871206674456) (lf 101166479114282) (lf 581639)) (node (lf 35737416605737) (lf 117660629778496) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348821) (lf 1130493675819008012) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260685) (lf 6494001586253917896712) (lf 3260685) (lf 3260685))) (node (node (lf 116558232961156) (lf 8264961085922410414108) (lf 116558232961156) (lf 116558232961156)) (node (lf 1126002723126591642) (lf 8265006136212335362102) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101304993) (lf 1130507970409906202) (lf 15101304993) (lf 15101304993)) (node (lf 3211591) (lf 747674510937079820) (lf 3211591) (lf 3211591))) (node (node (lf 121506840682637) (lf 1080966172666970152) (lf 121506840682637) (lf 121506840682637)) (node (lf 15369674949) (lf 8486529200181396406336) (lf 15369674949) (lf 15369674949)) (node (lf 13282196226605860044840) (lf 1103489672254357546) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3424627) (lf 6125039690877872898070) (lf 3424627) (lf 3424627))) (node (node (lf 10847144904496058220550) (lf 819749697295401004) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6375989323) (lf 1026938369899003990) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 134703462809670) (lf 2007253) (lf 2007253)) (node (lf 774704900767711256) (lf 909828290536620064) (lf 774704900767711256) (lf 774704900767711256)))) (node (node (node (lf 80999653353768227677749252) (lf 136347495645208) (lf 972874283515314224) (lf 80999653353768227677749252)) (node (lf 3959873587) (lf 136353133035596) (lf 3959873587) (lf 3959873587)) (node (lf 136903762043093) (lf 1130488178797658132) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293463) (lf 972878683709308936) (lf 3293463) (lf 3293463))) (node (node (lf 14362534034) (lf 954848888949997596) (lf 14362534034) (lf 14362534034)) (node (lf 12953575611) (lf 1080963973643976758) (lf 12953575611) (lf 12953575611)) (node (lf 55531981545509) (lf 1130507970812559392) (lf 55531981545509) (lf 55531981545509)) (node (lf 3539285) (lf 5903633724897170210836) (lf 3539285) (lf 3539285))) (node (node (lf 6375858207) (lf 1026937269984591912) (lf 6375858207) (lf 6375858207)) (node (lf 15503909063) (lf 1008918473831350348) (lf 15503909063) (lf 15503909063)) (node (lf 1080994217999302828) (lf 1130514568956166192) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3441023) (lf 747680008495218710) (lf 3441023) (lf 3441023))) (node (node (lf 57727649128457) (lf 8265096202707324796972) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430150867) (lf 8486529217773582450784) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 138003608305758) (lf 16577781943) (lf 16577781943)) (node (lf 123151745089560) (lf 7969759141945038684196) (lf 123151745089560) (lf 123151745089560)))))) (node (node (node (node (node (lf 90117) (lf 11543085080) (lf 792723701350400036) (lf 90117)) (node (lf 58827831861283) (lf 8265105209906579554348) (lf 58827831861283) (lf 58827831861283)) (node (lf 963886882651390098) (lf 8855473108646722584676) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 206716307161176) (lf 5682227753418909384712) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 112711552966797) (lf 1117015860944044056) (lf 999903583229689918) (lf 112711552966797)) (node (lf 12282388627) (lf 126458065109076) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930389) (lf 1103473178103300116) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244315) (lf 8191210127429340741640) (lf 3244315) (lf 3244315))) (node (node (lf 13745439023113) (lf 85769021243420) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592305) (lf 1080963973644107830) (lf 4362592305) (lf 4362592305)) (node (lf 1603338648727093284) (lf 1130522264463933472) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3178841) (lf 7969669061156398088212) (lf 3178841) (lf 3178841))) (node (node (lf 53328528777241) (lf 117653784674344) (lf 53328528777241) (lf 53328528777241)) (node (lf 13356277897) (lf 8855473095452583051340) (lf 13356277897) (lf 13356277897)) (node (lf 7584211023) (lf 134701986414640) (lf 7584211023) (lf 7584211023)) (node (lf 196615) (lf 7305703369191469744150) (lf 196615) (lf 196615)))) (node (node (node (lf 1597587) (lf 14362001432) (lf 828759099599880230) (lf 1597587)) (node (lf 97318390292645) (lf 1116987273641803820) (lf 97318390292645) (lf 97318390292645)) (node (lf 9002984002601856041108) (lf 1130491476527284232) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 210014640652350) (lf 8191020976244990836744) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 2214731785) (lf 1080949679992406044) (lf 7453376426261984362564) (lf 2214731785)) (node (lf 101717107859607) (lf 16643981402) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 1103512760522489876) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 7231790286609372577804) (lf 3408169) (lf 3408169))) (node (node (lf 85231410240267290920763402) (lf 1080958476085461032) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 1035930175722438714) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563297027211302) (lf 1130514568150859812) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375461) (lf 6493992585651732906004) (lf 3375461) (lf 3375461))) (node (node (lf 2885984291) (lf 1035953265466703912) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 1117009263874228308) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177905) (lf 138004682702958) (lf 16175177905) (lf 16175177905)) (node (lf 14362001419) (lf 8191327228716233981974) (lf 14362001419) (lf 14362001419)))) (node (node (node (lf 11074084997) (lf 1116994970222805016) (lf 882796793409601574) (lf 11074084997)) (node (lf 1450151) (lf 116560715481146) (lf 1450151) (lf 1450151)) (node (lf 135804250415255) (lf 1130522262853320712) (lf 135804250415255) (lf 135804250415255)) (node (lf 3547567) (lf 8191075019440519381000) (lf 3547567) (lf 3547567))) (node (node (lf 7748434236364146507923) (lf 10469720092) (lf 1071975465952804952) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 7527109351664846848054) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 1130522263792844822) (lf 1843297) (lf 1843297)) (node (lf 3244351) (lf 7453178237092054122508) (lf 3244351) (lf 3244351))) (node (node (lf 2214830093) (lf 864791188308672552) (lf 2214830093) (lf 2214830093)) (node (lf 11953868503918561476612) (lf 8265096213702441074752) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 57731273498665) (lf 1130522264866586662) (lf 57731273498665) (lf 57731273498665)) (node (lf 3506539) (lf 999900282278887444) (lf 3506539) (lf 3506539))) (node (node (lf 125905692565667) (lf 123156845821996) (lf 125905692565667) (lf 125905692565667)) (node (lf 15906480331) (lf 1026938369496268886) (lf 15906480331) (lf 15906480331)) (node (lf 2023635) (lf 1103500669115629636) (lf 2023635) (lf 2023635)) (node (lf 1026932871938015243) (lf 828753601639006240) (lf 1026932871938015243) (lf 1026932871938015243)))) (node (node (node (lf 9740061023700435124228) (lf 1117009263874179096) (lf 8191327239711350259754) (lf 9740061023700435124228)) (node (lf 62126769446953) (lf 12885770304) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526426882073) (lf 1130507969470382092) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260687) (lf 747672311913824264) (lf 3260687) (lf 3260687))) (node (node (lf 30238650343447) (lf 837755298638151708) (lf 30238650343447) (lf 30238650343447)) (node (lf 532525) (lf 8855355989767643299894) (lf 532525) (lf 532525)) (node (lf 7181475939) (lf 1130525562596212762) (lf 7181475939) (lf 7181475939)) (node (lf 3162443) (lf 891813890684928012) (lf 3162443) (lf 3162443))) (node (node (lf 990878240020267148) (lf 1008911876090232872) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840311429) (lf 1080969471202246720) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098570) (lf 1130522265135022122) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424633) (lf 6125057705276382412822) (lf 3424633) (lf 3424633))) (node (node (lf 15503646887) (lf 837764095804915756) (lf 15503646887) (lf 15503646887)) (node (lf 1843405) (lf 9150666042126304673878) (lf 1843405) (lf 1843405)) (node (lf 8121147447) (lf 1130522267282505802) (lf 8121147447) (lf 8121147447)) (node (lf 963856087935844376) (lf 7969903254934091546656) (lf 963856087935844376) (lf 963856087935844376))))) (node (node (node (node (lf 286727) (lf 954857684640038936) (lf 972878685588357156) (lf 286727)) (node (lf 10994736881380117200906) (lf 9150548925446248644652) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 48933972254741) (lf 1080990361923174502) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437688) (lf 6272523563778688778248) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 112161730035853) (lf 126450951569432) (lf 107764488405060) (lf 112161730035853)) (node (lf 34638307680295) (lf 14362034262) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909840411) (lf 1130500273425743892) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 972852293282758664) (lf 3178785) (lf 3178785))) (node (node (lf 48929945346057) (lf 8486529180390187106332) (lf 48929945346057) (lf 48929945346057)) (node (lf 1441187619047604256) (lf 8265006138411358617658) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1099008066820260004) (lf 1130534359092019232) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391835) (lf 828747003763834900) (lf 3391835) (lf 3391835))) (node (node (lf 53330676293657) (lf 1080981565829988392) (lf 53330676293657) (lf 53330676293657)) (node (lf 1777861) (lf 9150666036628746534988) (lf 1777861) (lf 1777861)) (node (lf 13503521126143666995278) (lf 138001461477438) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 94560953106439) (lf 999900282413105174) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 872488965) (lf 15435874328) (lf 792724800862027814) (lf 872488965)) (node (lf 130303739125925) (lf 112162400469046) (lf 130303739125925) (lf 130303739125925)) (node (lf 48934106587207) (lf 1130494775062216712) (lf 48934106587207) (lf 48934106587207)) (node (lf 3187075) (lf 6124994647185017716744) (lf 3187075) (lf 3187075))) (node (node (lf 1543675923) (lf 7527046286976412385308) (lf 909835983359918150) (lf 1543675923)) (node (lf 100617327796375) (lf 131956428636256) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338135) (lf 1130493676490096662) (lf 6510338135) (lf 6510338135)) (node (lf 3244331) (lf 8191020978444014092300) (lf 3244331) (lf 3244331))) (node (node (lf 102814874558611) (lf 12885426216) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235326147) (lf 8855464078357723643962) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941383) (lf 1130534359360454692) (lf 135805726941383) (lf 135805726941383)) (node (lf 3506533) (lf 7969732111551181389844) (lf 3506533) (lf 3506533))) (node (node (lf 12013838499) (lf 1080990361923141672) (lf 12013838499) (lf 12013838499)) (node (lf 13691871426) (lf 9150593983432754987092) (lf 13691871426) (lf 13691871426)) (node (lf 974899) (lf 1130512370872401982) (lf 974899) (lf 974899)) (node (lf 15435874315) (lf 1071939182069088278) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 13221601413) (lf 1026926274868150296) (lf 8191327237512327004198) (lf 13221601413)) (node (lf 1564843) (lf 125356808634426) (lf 1564843) (lf 1564843)) (node (lf 135804116066455) (lf 137997836943368) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227913) (lf 6493992579054663139336) (lf 3227913) (lf 3227913))) (node (node (lf 83418980732527781374738436) (lf 10469851164) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228341787) (lf 837769593363054646) (lf 4228341787) (lf 4228341787)) (node (lf 193520556769312) (lf 1130491477735243802) (lf 193520556769312) (lf 193520556769312)) (node (lf 3506497) (lf 828750301761896460) (lf 3506497) (lf 3506497))) (node (node (lf 88521223397517) (lf 1035927976698888232) (lf 88521223397517) (lf 88521223397517)) (node (lf 15369543875) (lf 8412679173491640680512) (lf 15369543875) (lf 15369543875)) (node (lf 66528037642341) (lf 137999850209318) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408241) (lf 8191264177221939052564) (lf 3408241) (lf 3408241))) (node (node (lf 1026915284114751620) (lf 131952938975276) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871693) (lf 1117010363385856086) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056371) (lf 1103512763743715396) (lf 2056371) (lf 2056371)) (node (lf 123151745499147) (lf 747685506053357600) (lf 123151745499147) (lf 123151745499147)))) (node (node (node (lf 106507) (lf 1035945568885194776) (lf 972878686393663536) (lf 106507)) (node (lf 11216124835161333628944) (lf 117661435084876) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 66526963769369) (lf 1130514566540247052) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195157) (lf 828759097586614280) (lf 3195157) (lf 3195157))) (node (node (lf 84022336846697872777953286) (lf 8265006121918684200988) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244535) (lf 963870381855916086) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 1130493677161185312) (lf 15504023779) (lf 15504023779)) (node (lf 3457357) (lf 7453376395475658784780) (lf 3457357) (lf 3457357))) (node (node (lf 4228128799) (lf 954875276826345512) (lf 4228128799) (lf 4228128799)) (node (lf 12027664488512300269574) (lf 8412670172889455689804) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13355938164155175485482) (lf 134702523875376) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3539321) (lf 7969732112650693017622) (lf 3539321) (lf 3539321))) (node (node (lf 57727112241189) (lf 8265006130714777223212) (lf 57727112241189) (lf 57727112241189)) (node (lf 16107962572) (lf 1080987063388209242) (lf 16107962572) (lf 16107962572)) (node (lf 7986798679) (lf 1130534361910591562) (lf 7986798679) (lf 7986798679)) (node (lf 94560953106456) (lf 999887085186564128) (lf 94560953106456) (lf 94560953106456))))) (node (node (node (node (lf 286739) (lf 1035922479140667416) (lf 7453376408669798318116) (lf 286739)) (node (lf 1417261) (lf 94565114265644) (lf 1417261) (lf 1417261)) (node (lf 1531272257522401300) (lf 1103458883646619656) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056429) (lf 5682263782215928414216) (lf 2056429) (lf 2056429))) (node (node (lf 253963) (lf 1117024657037197336) (lf 1071965575314260038) (lf 253963)) (node (lf 11437260579116744491030) (lf 14362165334) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1558295504352788506) (lf 1103489670777962516) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195173) (lf 5682263784414951669772) (lf 3195173) (lf 3195173))) (node (node (lf 48930482233353) (lf 11543085096) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115288670369) (lf 9150449853951027707962) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 1130500274499485732) (lf 1892455) (lf 1892455)) (node (lf 3277151) (lf 6051252713483388846100) (lf 3277151) (lf 3277151))) (node (node (lf 87046201075363972919787536) (lf 7114276904) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 118760544960648) (lf 8486466160781729382484) (lf 118760544960648) (lf 118760544960648)) (node (lf 62129856913457) (lf 134703731900490) (lf 62129856913457) (lf 62129856913457)) (node (lf 11543085067) (lf 882787997316579350) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 1409392645) (lf 837769590141796376) (lf 909828290939273254) (lf 1409392645)) (node (lf 130304007577741) (lf 123157516910646) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641372183) (lf 138001058430984) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 7969669054559328321544) (lf 3252619) (lf 3252619))) (node (node (lf 10403094675) (lf 8412490002516081475612) (lf 999907975907491910) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 131956697071716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376087631) (lf 1103478675795738646) (lf 6376087631) (lf 6376087631)) (node (lf 3211569) (lf 6272568601973985820684) (lf 3211569) (lf 3211569))) (node (node (lf 102265051635858) (lf 737320) (lf 102265051635858) (lf 102265051635858)) (node (lf 14161633475) (lf 9150666026733141884986) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846534) (lf 134702523793446) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457383) (lf 7010510426915794632724) (lf 3457383) (lf 3457383))) (node (node (lf 12013887651) (lf 1117024657037197352) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 9150611997831264501844) (lf 1679437) (lf 1679437)) (node (lf 1666396739890462770) (lf 1103503967247908926) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 16107044875) (lf 7305631313796454940698) (lf 16107044875) (lf 16107044875)))) (node (node (node (lf 73735) (lf 1117004865827602456) (lf 1071947978162110502) (lf 73735)) (node (lf 1958079) (lf 136351925076026) (lf 1958079) (lf 1958079)) (node (lf 9076770979996205891734) (lf 1130485979237498892) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178765) (lf 8191093033839028895752) (lf 3178765) (lf 3178765))) (node (node (lf 85771907383428) (lf 7084369465202851627036) (lf 85771907383428) (lf 85771907383428)) (node (lf 1126004372998078634) (lf 7822284278442500816950) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025179297) (lf 1103478676064174106) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227973) (lf 7969732107153134878732) (lf 3227973) (lf 3227973))) (node (node (lf 121506572230797) (lf 1026922976333217832) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295867589) (lf 105560230543424) (lf 14295867589) (lf 14295867589)) (node (lf 13282196226605860044900) (lf 1130500274902138922) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506545) (lf 999880488116797460) (lf 3506545) (lf 3506545))) (node (node (lf 1368103) (lf 7822239236948668891180) (lf 1368103) (lf 1368103)) (node (lf 15906480269) (lf 8855446079352376918102) (lf 15906480269) (lf 15906480269)) (node (lf 9224480056518695862450) (lf 1103500669249847366) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1080989262411497483) (lf 792721502327144480) (lf 1080989262411497483) (lf 1080989262411497483)))) (node (node (node (lf 1155085) (lf 123151745499160) (lf 7969885249331675054128) (lf 1155085)) (node (lf 132504104607917) (lf 126457528238156) (lf 132504104607917) (lf 132504104607917)) (node (lf 12691900407449987481624) (lf 1130534357749841932) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3211543) (lf 792708308187611144) (lf 3211543) (lf 3211543))) (node (node (lf 84023517546408279781031942) (lf 9150449837458353291292) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228341815) (lf 1026920777310224438) (lf 4228341815) (lf 4228341815)) (node (lf 15504007331) (lf 1130500274231050272) (lf 15504007331) (lf 15504007331)) (node (lf 3424597) (lf 8781559983183671934988) (lf 3424597) (lf 3424597))) (node (node (lf 6375596059) (lf 963886874261880872) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 963882477557563468) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676941) (lf 1130511270421233712) (lf 15906676941) (lf 15906676941)) (node (lf 3359103) (lf 828753600967917590) (lf 3359103) (lf 3359103))) (node (node (lf 26940786647049) (lf 9150503889449974857772) (lf 26940786647049) (lf 26940786647049)) (node (lf 5704933395) (lf 126450951569498) (lf 5704933395) (lf 5704933395)) (node (lf 16712130775) (lf 1103512765085892696) (lf 16712130775) (lf 16712130775)) (node (lf 116553870016536) (lf 7969741127546529169444) (lf 116553870016536) (lf 116553870016536))))) (node (node (node (node (lf 1204357) (lf 12482723864) (lf 972867686445547556) (lf 1204357)) (node (lf 3020251173) (lf 9150593961442522431532) (lf 3020251173) (lf 3020251173)) (node (lf 119311307415701) (lf 1103464381204840456) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941725) (lf 6493920521460625080328) (lf 1941725) (lf 1941725))) (node (node (lf 9961593097067841011718) (lf 864776894657396764) (lf 118759604682840) (lf 9961593097067841011718)) (node (lf 101717107957927) (lf 15301640282) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832804045) (lf 1103503964429336596) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 6272559594774731063308) (lf 3227943) (lf 3227943))) (node (node (lf 32437673631771) (lf 94564040146984) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115221553312) (lf 954865381624414266) (lf 106115221553312) (lf 106115221553312)) (node (lf 61029808136231) (lf 1103489671851704356) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408225) (lf 7969714097152671875092) (lf 3408225) (lf 3408225))) (node (node (lf 15033958561) (lf 1035951066443415592) (lf 15033958561) (lf 15033958561)) (node (lf 58829979623499) (lf 1008922871206723668) (lf 58829979623499) (lf 58829979623499)) (node (lf 202317723664432) (lf 134705074077790) (lf 202317723664432) (lf 202317723664432)) (node (lf 13690830855) (lf 8781541974282720559126) (lf 13690830855) (lf 13690830855)))) (node (node (node (lf 4630683653) (lf 963872580610506776) (lf 1071957877524906022) (lf 4630683653)) (node (lf 1062946280693907596) (lf 131953610063926) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311441748119) (lf 1103490769484300296) (lf 119311441748119) (lf 119311441748119)) (node (lf 3350935) (lf 6125039683181291503624) (lf 3350935) (lf 3350935))) (node (node (lf 12013723795) (lf 105563585773596) (lf 999910174930747466) (lf 12013723795)) (node (lf 12886417590) (lf 136354877866086) (lf 12886417590) (lf 12886417590)) (node (lf 15034212566) (lf 1130507970141470742) (lf 15034212566) (lf 15034212566)) (node (lf 3359031) (lf 6051225687487578062860) (lf 3359031) (lf 3359031))) (node (node (lf 18143888236557) (lf 868392) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505150531) (lf 918839884214009920) (lf 55530505150531) (lf 55530505150531)) (node (lf 1108016365720617126) (lf 1103490771497566246) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359083) (lf 7969759133148945661972) (lf 3359083) (lf 3359083))) (node (node (lf 55528088969251) (lf 112161729380396) (lf 55528088969251) (lf 55528088969251)) (node (lf 1495237412451287052) (lf 1080980466318524500) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007251) (lf 1103512763341062206) (lf 2007251) (lf 2007251)) (node (lf 1080966172666970123) (lf 101165405372442) (lf 1080966172666970123) (lf 1080966172666970123)))) (node (node (node (lf 1122313) (lf 1026937269984591896) (lf 7453376411968333201450) (lf 1122313)) (node (lf 26941055115281) (lf 12885639232) (lf 26941055115281) (lf 26941055115281)) (node (lf 66526426882133) (lf 1130494775330652172) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293453) (lf 828753600028393480) (lf 3293453) (lf 3293453))) (node (node (lf 954848892909928580) (lf 8412535038512355262492) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227823600260169882) (lf 8412580088802280210486) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272225) (lf 1130511268944838682) (lf 15101272225) (lf 15101272225)) (node (lf 3227975) (lf 7453250294686092181516) (lf 3227975) (lf 3227975))) (node (node (lf 121506572181645) (lf 1116994970222805032) (lf 121506572181645) (lf 121506572181645)) (node (lf 14295801989) (lf 1026926275271098432) (lf 14295801989) (lf 14295801989)) (node (lf 13282196226605860028456) (lf 1130511270018580522) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3506547) (lf 828750302432985110) (lf 3506547) (lf 3506547))) (node (node (lf 88859811120682653817520134) (lf 8855256905078282829868) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731147) (lf 9150611998930776129622) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 138001997692998) (lf 2023543) (lf 2023543)) (node (lf 10469212184) (lf 972878685319921696) (lf 10469212184) (lf 10469212184)))) (node (node (node (lf 81000833945388945089052676) (lf 1026943867054456856) (lf 1071953475720249392) (lf 81000833945388945089052676)) (node (lf 3691405347) (lf 117661971955796) (lf 3691405347) (lf 3691405347)) (node (lf 15101272279) (lf 1103469879568367636) (lf 15101272279) (lf 15101272279)) (node (lf 3326231) (lf 999900281473581064) (lf 3326231) (lf 3326231))) (node (node (lf 117659959222418) (lf 963856088204754972) (lf 117659959222418) (lf 117659959222418)) (node (lf 12953575607) (lf 8412724203990356328502) (lf 12953575607) (lf 12953575607)) (node (lf 57731139018789) (lf 1103489671583268896) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359063) (lf 6051207677487115059220) (lf 3359063) (lf 3359063))) (node (node (lf 1318945) (lf 1035944469373550632) (lf 1318945) (lf 1318945)) (node (lf 127008023044291) (lf 8855446073854818779212) (lf 127008023044291) (lf 127008023044291)) (node (lf 1957999) (lf 1103500667773452336) (lf 1957999) (lf 1957999)) (node (lf 3473791) (lf 8781397859094644441110) (lf 3473791) (lf 3473791))) (node (node (lf 10920940892388331929636) (lf 8486457131592242069548) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14295916739) (lf 1026943867457142880) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 1130534363252768862) (lf 16577650871) (lf 16577650871)) (node (lf 125351036780568) (lf 828759099465662500) (lf 125351036780568) (lf 125351036780568)))))) (node (node (node (node (node (lf 155653) (lf 837764092583575576) (lf 8781442902787499622436) (lf 155653)) (node (lf 10994520700901422022666) (lf 8412679162496524402732) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1744981) (lf 9150621013826612281444) (lf 1744981) (lf 1744981)) (node (lf 206716307046488) (lf 5903588682303826657288) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 94568470126724) (lf 1035953265466703896) (lf 104465953521726) (lf 94568470126724)) (node (lf 12550824099) (lf 14227947604) (lf 12550824099) (lf 12550824099)) (node (lf 16711885013) (lf 1130494775867523092) (lf 16711885013) (lf 16711885013)) (node (lf 3277083) (lf 882780300735184904) (lf 3277083) (lf 3277083))) (node (node (lf 48929945346069) (lf 8412724189696705167388) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362592289) (lf 7527136375461634375738) (lf 4362592289) (lf 4362592289)) (node (lf 130307497681061) (lf 1103503965234642976) (lf 130307497681061) (lf 130307497681061)) (node (lf 3277145) (lf 675621314945531924) (lf 3277145) (lf 3277145))) (node (node (lf 53328528777233) (lf 1008923970718318632) (lf 53328528777233) (lf 53328528777233)) (node (lf 1777863) (lf 9150621000632472748108) (lf 1777863) (lf 1777863)) (node (lf 7449960551) (lf 138000521297968) (lf 7449960551) (lf 7449960551)) (node (lf 10469212171) (lf 7969786155846221561878) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1597603) (lf 737304) (lf 7305703377987562766374) (lf 1597603)) (node (lf 97318390292621) (lf 9150666019036560490540) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002017000365523092) (lf 1103472077786349576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 210014640521278) (lf 666607518621007880) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 3288473609) (lf 1116978477548240924) (lf 1071964470836527172) (lf 3288473609)) (node (lf 135802102669479) (lf 125359358771296) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690034775) (lf 1130534358286712852) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457321) (lf 7305577262904345001996) (lf 3457321) (lf 3457321))) (node (node (lf 85232590831888008332066826) (lf 1116987273641295912) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 102261695660090) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 1103500666968145956) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391845) (lf 828752501322055700) (lf 3391845) (lf 3391845))) (node (node (lf 2886000675) (lf 1080989262411497512) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 8412724220483030745172) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507124990128) (lf 1103489673596534846) (lf 132507124990128) (lf 132507124990128)) (node (lf 737291) (lf 972859989864153110) (lf 737291) (lf 737291)))) (node (node (node (lf 13221568645) (lf 954868679756480536) (lf 7453376409769309945894) (lf 13221568645)) (node (lf 1564849) (lf 117660227125306) (lf 1564849) (lf 1564849)) (node (lf 122609976631495) (lf 1103503963624030216) (lf 122609976631495) (lf 122609976631495)) (node (lf 3383707) (lf 720650714149552136) (lf 3383707) (lf 3383707))) (node (node (lf 1220629) (lf 123155772080156) (lf 1071978764487688286) (lf 1220629)) (node (lf 16644571321) (lf 837769592289312822) (lf 16644571321) (lf 16644571321)) (node (lf 53332690018337) (lf 1130525562327777302) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277119) (lf 7969687071156861091852) (lf 3277119) (lf 3277119))) (node (node (lf 1946329101) (lf 954863182198259752) (lf 1946329101) (lf 1946329101)) (node (lf 11953940561512599404548) (lf 9150539929242110165056) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642343) (lf 1103503965637296166) (lf 66528037642343) (lf 66528037642343)) (node (lf 3285391) (lf 101165002719252) (lf 3285391) (lf 3285391))) (node (node (lf 125905692565637) (lf 125355869110316) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758980237) (lf 1035945568885227606) (lf 13758980237) (lf 13758980237)) (node (lf 2023603) (lf 1103503967650562116) (lf 2023603) (lf 2023603)) (node (lf 112157300195339) (lf 7010510433512864399392) (lf 112157300195339) (lf 112157300195339)))) (node (node (node (lf 9740061028098481635332) (lf 117653784674328) (lf 999892582744703018) (lf 9740061028098481635332)) (node (lf 62125695639569) (lf 131954281152576) (lf 62125695639569) (lf 62125695639569)) (node (lf 66526963769429) (lf 1103489670241091596) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293455) (lf 8781397851398063046664) (lf 3293455) (lf 3293455))) (node (node (lf 47830836387863) (lf 8486340029205837201436) (lf 47830836387863) (lf 47830836387863)) (node (lf 532509) (lf 9150503894947532996662) (lf 532509) (lf 532509)) (node (lf 6778806339) (lf 134700510019610) (lf 6778806339) (lf 6778806339)) (node (lf 3195211) (lf 972878683977744396) (lf 3195211) (lf 3195211))) (node (node (lf 990879889489035404) (lf 1026926274868150312) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377182341) (lf 9150666030031676768320) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545429098538) (lf 1130525563669954602) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3449251) (lf 6272631657866327261206) (lf 3449251) (lf 3449251))) (node (node (lf 126456052375714) (lf 8855274919476792344620) (lf 126456052375714) (lf 126456052375714)) (node (lf 1974477) (lf 1026943867054456922) (lf 1974477) (lf 1974477)) (node (lf 974951) (lf 1130525565817438282) (lf 974951) (lf 974951)) (node (lf 1026906483658555416) (lf 8191264183819008819232) (lf 1026906483658555416) (lf 1026906483658555416))))) (node (node (node (node (lf 155659) (lf 963864884028997656) (lf 999900283352629284) (lf 155659)) (node (lf 12550774955) (lf 1008900880974168108) (lf 12550774955) (lf 12550774955)) (node (lf 1531272257522516036) (lf 1117019159479009382) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1121531563521802424) (lf 6493884492663606050824) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 918828892453707908) (lf 1080990361923141656) (lf 909835988728627270) (lf 918828892453707908)) (node (lf 34638307680279) (lf 123159664394326) (lf 34638307680279) (lf 34638307680279)) (node (lf 1558297154224275530) (lf 134702523645972) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211553) (lf 999873891047030792) (lf 3211553) (lf 3211553))) (node (node (lf 18143619751945) (lf 9150611967044938924060) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691389105) (lf 8412580091001303466042) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099004218327990436) (lf 1130494776941264932) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440987) (lf 7305604288900155785236) (lf 3440987) (lf 3440987))) (node (node (lf 87045020344130017658339344) (lf 1117010363385823272) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1613961) (lf 963886874530332756) (lf 1613961) (lf 1613961)) (node (lf 16175194343) (lf 134703329247300) (lf 16175194343) (lf 16175194343)) (node (lf 94560953106443) (lf 101165136936982) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 1409359877) (lf 868376) (lf 855785095410728998) (lf 1409359877)) (node (lf 130303739125901) (lf 116560447045686) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232775721031) (lf 1130496974085505032) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 6493929528659879837704) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 7822194192156302082076) (lf 8781560015069509140550) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 136354475212896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338127) (lf 1103473178237517846) (lf 6510338127) (lf 6510338127)) (node (lf 3260715) (lf 666609717644263436) (lf 3260715) (lf 3260715))) (node (node (lf 102265051635858) (lf 13690830888) (lf 102265051635858) (lf 102265051635858)) (node (lf 13624729795) (lf 1035930175990972474) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 1130496976098770982) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359079) (lf 8191093040436098662420) (lf 3359079) (lf 3359079))) (node (node (lf 15235063971) (lf 1117019159478976552) (lf 15235063971) (lf 15235063971)) (node (lf 1671371) (lf 8486529211176512684116) (lf 1671371) (lf 1671371)) (node (lf 811091) (lf 1130514569895690302) (lf 811091) (lf 811091)) (node (lf 868359) (lf 6051252716781923729434) (lf 868359) (lf 868359)))) (node (node (node (lf 11074183301) (lf 1035933474257109016) (lf 972868785957175334) (lf 11074183301)) (node (lf 1958059) (lf 126456320278586) (lf 1958059) (lf 1958059)) (node (lf 9076798002144061571270) (lf 1130534357481406472) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260681) (lf 828752500516749320) (lf 3260681) (lf 3260681))) (node (node (lf 10182981046450943836164) (lf 131951865233436) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959775259) (lf 8855274924974350483510) (lf 3959775259) (lf 3959775259)) (node (lf 15101321437) (lf 1130493676758532122) (lf 15101321437) (lf 15101321437)) (node (lf 3547567) (lf 7305631306099873546252) (lf 3547567) (lf 3547567))) (node (node (lf 121506840682651) (lf 864793387331960872) (lf 121506840682651) (lf 121506840682651)) (node (lf 117111747289283) (lf 8486466149786613104704) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454227497) (lf 1103512761730449446) (lf 62129454227497) (lf 62129454227497)) (node (lf 3441009) (lf 8191327227616722354196) (lf 3441009) (lf 3441009))) (node (node (lf 125355399856260) (lf 136350985551916) (lf 125355399856260) (lf 125355399856260)) (node (lf 15906480325) (lf 8412724221582542372950) (lf 15906480325) (lf 15906480325)) (node (lf 1859795) (lf 1130534361507938372) (lf 1859795) (lf 1859795)) (node (lf 7114276875) (lf 828759099197227040) (lf 7114276875) (lf 7114276875)))) (node (node (node (lf 221195) (lf 117654858416152) (lf 101166881767472) (lf 221195)) (node (lf 12953460909) (lf 13690945612) (lf 12953460909) (lf 12953460909)) (node (lf 12691792317210438565912) (lf 1103500665357533196) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3227925) (lf 7305703361494888349704) (lf 3227925) (lf 3227925))) (node (node (lf 84023517438318590189256710) (lf 8412580074508629049372) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362592315) (lf 8265105215404137693238) (lf 4362592315) (lf 4362592315)) (node (lf 15369789635) (lf 1130494776672829472) (lf 15369789635) (lf 15369789635)) (node (lf 3490125) (lf 7969885229540465754124) (lf 3490125) (lf 3490125))) (node (node (lf 6375612447) (lf 112157300195368) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106338197510) (lf 9150539935839179931724) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177957) (lf 1103486374122078256) (lf 16175177957) (lf 16175177957)) (node (lf 3187075) (lf 8191093041535610290198) (lf 3187075) (lf 3187075))) (node (node (lf 26940786663433) (lf 9150449846254446313516) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 1117015860944044122) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 1103503968992739416) (lf 7986798647) (lf 7986798647)) (node (lf 327704) (lf 6494001601647080685604) (lf 327704) (lf 327704))))) (node (node (node (node (lf 548883) (lf 1080958476085461016) (lf 7969903257133114802212) (lf 548883)) (node (lf 26941055131685) (lf 1080958476085837868) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530437) (lf 1130480481410842632) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056413) (lf 5903624711100845686792) (lf 2056413) (lf 2056413))) (node (node (lf 647179) (lf 774704900767809564) (lf 972888582535184458) (lf 647179)) (node (lf 11437512784544503578662) (lf 131955757547606) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305045) (lf 1130512368053829652) (lf 15101305045) (lf 15101305045)) (node (lf 3227941) (lf 5903624713299868942348) (lf 3227941) (lf 3227941))) (node (node (lf 10330573015638421454868) (lf 837764092583575592) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115624272048) (lf 8486421110491804434490) (lf 106115624272048) (lf 106115624272048)) (node (lf 61029942616135) (lf 134702523777060) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293535) (lf 6125039689778361270292) (lf 3293535) (lf 3293535))) (node (node (lf 123708011454621) (lf 131948912263208) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663051) (lf 963886875604074580) (lf 1663051) (lf 1663051)) (node (lf 202317723713640) (lf 138002266783818) (lf 202317723713640) (lf 202317723713640)) (node (lf 837764092583575559) (lf 7453376400973216923670) (lf 837764092583575559) (lf 837764092583575559)))) (node (node (node (lf 2483134469) (lf 864791188308672536) (lf 972878685722574886) (lf 2483134469)) (node (lf 130303739076749) (lf 125356540198966) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215151174) (lf 1103486371437723656) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260675) (lf 675614717875765256) (lf 3260675) (lf 3260675))) (node (node (lf 12013707411) (lf 8486276978811053899804) (lf 8781650087062056714310) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 136354743648356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087583) (lf 1130500273559961622) (lf 6376087583) (lf 6376087583)) (node (lf 3244337) (lf 6493929530858903093260) (lf 3244337) (lf 3244337))) (node (node (lf 12483518610) (lf 15033172008) (lf 12483518610) (lf 12483518610)) (node (lf 15235375299) (lf 7896125303430559924288) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 138001058676774) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211625) (lf 7969741118750436147220) (lf 3211625) (lf 3211625))) (node (node (lf 15235113123) (lf 100067101294636) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 1035944469642133588) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 1130525565012131902) (lf 2023669) (lf 2023669)) (node (lf 16643981319) (lf 7969714100451206758426) (lf 16643981319) (lf 16643981319)))) (node (node (node (lf 188423) (lf 963886874261880856) (lf 7969786166841337839658) (lf 188423)) (node (lf 1071961176731369638) (lf 112163071557696) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 9076798001593970114710) (lf 1130488178260787212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 738665112659066888) (lf 3195149) (lf 3195149))) (node (node (lf 954848892909928580) (lf 7822239228152575868956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1126004372998078618) (lf 7896071254737473241142) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101321377) (lf 1130500273828397082) (lf 15101321377) (lf 15101321377)) (node (lf 3342661) (lf 6494001588452941152268) (lf 3342661) (lf 3342661))) (node (node (lf 88521223348365) (lf 1035930175722176552) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369609413) (lf 8412724209487914467392) (lf 15369609413) (lf 15369609413)) (node (lf 13282160193960349040680) (lf 138001058709546) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359091) (lf 7969687076654419230742) (lf 3359091) (lf 3359091))) (node (node (lf 56628540153895) (lf 8264961094718503436332) (lf 56628540153895) (lf 56628540153895)) (node (lf 8707854107422429315212) (lf 9150593984532266614870) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2040053) (lf 1130522267014070342) (lf 2040053) (lf 2040053)) (node (lf 131948912394251) (lf 855785095008075808) (lf 131948912394251) (lf 131948912394251)))) (node (node (node (lf 42334217674757) (lf 7114276888) (lf 7969903263730184568880) (lf 42334217674757)) (node (lf 131954281685164) (lf 13691076684) (lf 131954281685164) (lf 131954281685164)) (node (lf 123709622509781) (lf 1103464382010146836) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227927) (lf 8781442887394336833544) (lf 3227927) (lf 3227927))) (node (node (lf 118209782145171) (lf 9150503880653881835548) (lf 118209782145171) (lf 118209782145171)) (node (lf 11732417495893935570974) (lf 1035927976699183158) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1035953273856082082) (lf 134702523744288) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473749) (lf 972854492306014220) (lf 3473749) (lf 3473749))) (node (node (lf 4228112407) (lf 116554273030184) (lf 4228112407) (lf 4228112407)) (node (lf 14430036163) (lf 8855401037858544992332) (lf 14430036163) (lf 14430036163)) (node (lf 15906676909) (lf 1103490772168654896) (lf 15906676909) (lf 15906676909)) (node (lf 3383707) (lf 7969741119849947774998) (lf 3383707) (lf 3383707))) (node (node (lf 57727649128485) (lf 7896161321232462676012) (lf 57727649128485) (lf 57727649128485)) (node (lf 6107619411) (lf 1080990361923141722) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 1130534362850115672) (lf 16712130743) (lf 16712130743)) (node (lf 117653515862040) (lf 747687705076613156) (lf 117653515862040) (lf 117653515862040))))) (node (node (node (node (lf 1335429) (lf 12885426200) (lf 1071946878650482724) (lf 1335429)) (node (lf 24741897609229) (lf 1035922479409578028) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330671253) (lf 1130485978969063432) (lf 121510330671253) (lf 121510330671253)) (node (lf 137455329968348) (lf 828743704423596040) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1140957193) (lf 1008892084880736284) (lf 122058139566174) (lf 1140957193)) (node (lf 101717107957911) (lf 15435874394) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832803997) (lf 1130525562193559572) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 6493920523659648335884) (lf 3260711) (lf 3260711))) (node (node (lf 32437539397651) (lf 1008900880973791272) (lf 32437539397651) (lf 32437539397651)) (node (lf 1597507) (lf 8265096210403906191418) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 1130511269615927332) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440993) (lf 720657311219318804) (lf 3440993) (lf 3440993))) (node (node (lf 123158188531868) (lf 123152416636968) (lf 123158188531868) (lf 123158188531868)) (node (lf 58829979639883) (lf 1035944469373599828) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194349) (lf 138003608961118) (lf 16175194349) (lf 16175194349)) (node (lf 13690830859) (lf 7969903249436533407766) (lf 13690830859) (lf 13690830859)))) (node (node (node (lf 4630814725) (lf 102260621656088) (lf 7969849215037097885734) (lf 4630814725)) (node (lf 1062944631225090188) (lf 136351656640566) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110881991) (lf 1130512367248523272) (lf 122610110881991) (lf 122610110881991)) (node (lf 3449251) (lf 828750301493461000) (lf 3449251) (lf 3449251))) (node (node (lf 14161207443) (lf 112160655638556) (lf 1071967769371410506) (lf 14161207443)) (node (lf 136352328261814) (lf 16107044970) (lf 136352328261814) (lf 136352328261814)) (node (lf 1835231) (lf 1130512368188047382) (lf 1835231) (lf 1835231)) (node (lf 3424567) (lf 6125012663782550487052) (lf 3424567) (lf 3424567))) (node (node (lf 15944730714125) (lf 16107044904) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042021443) (lf 8855355995265201438784) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870067985174806694) (lf 1130512369261789222) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391851) (lf 7969786154746709934100) (lf 3391851) (lf 3391851))) (node (node (lf 55528357437477) (lf 116559775957036) (lf 55528357437477) (lf 55528357437477)) (node (lf 182524098150412) (lf 1117009263874359380) (lf 182524098150412) (lf 182524098150412)) (node (lf 2007219) (lf 1130534361105285182) (lf 2007219) (lf 2007219)) (node (lf 1080969471201902603) (lf 7453376403172240179226) (lf 1080969471201902603) (lf 1080969471201902603)))) (node (node (node (lf 22541666230281) (lf 1035944469373550616) (lf 7969885246033140170794) (lf 22541666230281)) (node (lf 62125695672361) (lf 123158187999296) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106603545) (lf 1130496974353940492) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162383) (lf 7305658325498614562824) (lf 3162383) (lf 3162383))) (node (node (lf 116558702747780) (lf 7084387479601361141788) (lf 116558702747780) (lf 116558702747780)) (node (lf 532539) (lf 8486367065097252634678) (lf 532539) (lf 532539)) (node (lf 1013431976714764448) (lf 1130512368456482842) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260743) (lf 7969759128750899150860) (lf 3260743) (lf 3260743))) (node (node (lf 720662262378037388) (lf 954868679756480552) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369543813) (lf 8855464081656258527296) (lf 15369543813) (lf 15369543813)) (node (lf 61030076801099) (lf 1103490771766001706) (lf 61030076801099) (lf 61030076801099)) (node (lf 3252619) (lf 7305631311597431685142) (lf 3252619) (lf 3252619))) (node (node (lf 10847144912192706764806) (lf 7084387488397454164012) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6375989319) (lf 9150621006130030886998) (lf 6375989319) (lf 6375989319)) (node (lf 991351) (lf 1103512763877933126) (lf 991351) (lf 991351)) (node (lf 819740897712504856) (lf 999900283084193824) (lf 819740897712504856) (lf 819740897712504856)))) (node (node (node (lf 81000834017446539126980612) (lf 1035951066443415576) (lf 882809992917844030) (lf 81000834017446539126980612)) (node (lf 3691405331) (lf 14227816532) (lf 3691405331) (lf 3691405331)) (node (lf 136904298930391) (lf 1130491477332590612) (lf 136904298930391) (lf 136904298930391)) (node (lf 3490073) (lf 101164197412872) (lf 3490073) (lf 3490073))) (node (node (lf 14362787991) (lf 8265105201110486532124) (lf 14362787991) (lf 14362787991)) (node (lf 12819325111) (lf 8486511180285328752694) (lf 12819325111) (lf 12819325111)) (node (lf 1603338648727339076) (lf 1130512368859136032) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3408215) (lf 6124994653782087483412) (lf 3408215) (lf 3408215))) (node (node (lf 53328528793629) (lf 116555346772008) (lf 53328528793629) (lf 53328528793629)) (node (lf 126458200121538) (lf 9150593979034708475980) (lf 126458200121538) (lf 126458200121538)) (node (lf 62129856929895) (lf 1130522265537675312) (lf 62129856929895) (lf 62129856929895)) (node (lf 3506559) (lf 6494019608349008805910) (lf 3506559) (lf 3506559))) (node (node (lf 10920940888539839889416) (lf 8855392013067104190508) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14295916691) (lf 8855464099248444571744) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 134706147213416) (lf 2039929) (lf 2039929)) (node (lf 126450682626072) (lf 7305703376888051138596) (lf 126450682626072) (lf 126450682626072)))))) (node (node (node (node (node (lf 286725) (lf 864785690750451736) (lf 855785095276511268) (lf 286725)) (node (lf 10994736873683535806474) (lf 8486466138791496826924) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 48933972369477) (lf 1080989262411546724) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775325369) (lf 6051162634893771505672) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 112160656171140) (lf 1080989262411497496) (lf 972885284000301124) (lf 112160656171140)) (node (lf 12550824083) (lf 131955623329876) (lf 12550824083) (lf 12550824083)) (node (lf 16711950553) (lf 1130496974890811412) (lf 16711950553) (lf 16711950553)) (node (lf 3293467) (lf 7969903241739952013320) (lf 3293467) (lf 3293467))) (node (node (lf 18143619768329) (lf 8486511165991677591580) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356162593) (lf 7896071256936496496698) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307497435301) (lf 1130525562998865952) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342681) (lf 6051225691885624573972) (lf 3342681) (lf 3342681))) (node (node (lf 53330676293661) (lf 1026938369496236072) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630345) (lf 1080976068272013388) (lf 1630345) (lf 1630345)) (node (lf 7449960527) (lf 1130534360165761072) (lf 7449960527) (lf 7449960527)) (node (lf 864776894657298439) (lf 909828289865531414) (lf 864776894657298439) (lf 864776894657298439)))) (node (node (node (lf 106663500726404) (lf 15033171992) (lf 7969786164642314584102) (lf 106663500726404)) (node (lf 130304007577771) (lf 102266795671606) (lf 130304007577771) (lf 130304007577771)) (node (lf 9003002018649834291348) (lf 1130493675550572552) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 210014103650366) (lf 5903633718300100444168) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 3288604689) (lf 94568469331996) (lf 7969903275824812474438) (lf 3288604689)) (node (lf 135802102669463) (lf 126458870415456) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510338139) (lf 1130488178931875862) (lf 6510338139) (lf 6510338139)) (node (lf 3162411) (lf 7453151215494289850380) (lf 3162411) (lf 3162411))) (node (node (lf 85232590957989897477251082) (lf 12214255656) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624713411) (lf 9150593969139103825978) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 134701181108260) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424613) (lf 7010501419716539875348) (lf 3424613) (lf 3424613))) (node (node (lf 11208532131) (lf 1117018059967332392) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 8486511196778003169364) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 1130511271360757822) (lf 974947) (lf 974947)) (node (lf 15033171979) (lf 8781623039076013375510) (lf 15033171979) (lf 15033171979)))) (node (node (node (lf 10000375941) (lf 963875879145439256) (lf 8191246172719034187814) (lf 10000375941)) (node (lf 1958065) (lf 12482986042) (lf 1958065) (lf 1958065)) (node (lf 118211661586583) (lf 1130525561388253192) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178761) (lf 6125057697579801018376) (lf 3178761) (lf 3178761))) (node (node (lf 46731190542357) (lf 125354795368476) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 8412553067204515938358) (lf 1531963) (lf 1531963)) (node (lf 193520556818520) (lf 134700241584150) (lf 193520556818520) (lf 193520556818520)) (node (lf 3309887) (lf 6051252709085342334988) (lf 3309887) (lf 3309887))) (node (node (lf 10477894764999764770828) (lf 1008906378532012072) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11953940565910645915652) (lf 963875879414054976) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129454243881) (lf 1130525563401519142) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309935) (lf 7969849205141493235732) (lf 3309935) (lf 3309935))) (node (node (lf 94569074278532) (lf 126455380754476) (lf 94569074278532) (lf 94569074278532)) (node (lf 112713566560397) (lf 117654858448982) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056419) (lf 1130525565414785092) (lf 2056419) (lf 2056419)) (node (lf 116555346771979) (lf 7969741125347505913888) (lf 116555346771979) (lf 116555346771979)))) (node (node (node (lf 9740061028098951421958) (lf 1008923970718318616) (lf 855785096081817648) (lf 9740061028098951421958)) (node (lf 11215908654132547092496) (lf 136352327729216) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53332287332377) (lf 1103490769752735756) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326223) (lf 6494019600652427411464) (lf 3326223) (lf 3326223))) (node (node (lf 47832447000599) (lf 837755299711893532) (lf 47832447000599) (lf 47832447000599)) (node (lf 368669) (lf 8486457137089800208438) (lf 368669) (lf 368669)) (node (lf 6778806307) (lf 137999044902938) (lf 6778806307) (lf 6778806307)) (node (lf 3375437) (lf 101164465848332) (lf 3375437) (lf 3375437))) (node (node (lf 2214846491) (lf 1035933474257109032) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172895966150788) (lf 7896161338824648720460) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630363545428901930) (lf 134701583761450) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3473785) (lf 6493992586751244533782) (lf 3473785) (lf 3473785))) (node (node (lf 26940786663461) (lf 7896071249239915102252) (lf 26940786663461) (lf 26940786663461)) (node (lf 16175079629) (lf 1035951066443415642) (lf 16175079629) (lf 16175079629)) (node (lf 974935) (lf 134703731245130) (lf 974935) (lf 974935)) (node (lf 1035913683047514136) (lf 8191327234213792120864) (lf 1035913683047514136) (lf 1035913683047514136))))) (node (node (node (node (lf 286731) (lf 1008900880973791256) (lf 101166076461092) (lf 286731)) (node (lf 102815948431523) (lf 1026915279752085548) (lf 102815948431523) (lf 102815948431523)) (node (lf 1531272257522515988) (lf 9150666050922397696102) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905573990584) (lf 630578721601978376) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 253969) (lf 1117019159478976536) (lf 972886383511928902) (lf 253969)) (node (lf 34638307581975) (lf 125358687682646) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275482) (lf 1103486372243030036) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244321) (lf 1071931485487693832) (lf 3244321) (lf 3244321))) (node (node (lf 48930482233365) (lf 1035913683316555804) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691389089) (lf 8486367067296275890234) (lf 106115691389089) (lf 106115691389089)) (node (lf 9003074083391570215076) (lf 1130496975964553252) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473755) (lf 7969687075554907602964) (lf 3473755) (lf 3473755))) (node (node (lf 87046200935750735069642768) (lf 125351037190184) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14564237449) (lf 8265105231896812109908) (lf 14564237449) (lf 14564237449)) (node (lf 16108085478) (lf 134703463465030) (lf 16108085478) (lf 16108085478)) (node (lf 126450682626059) (lf 7969849206241004863510) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 2483101701) (lf 16107044888) (lf 882806693175001126) (lf 2483101701)) (node (lf 97318390243469) (lf 117659958689846) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775720983) (lf 1103478674856214536) (lf 52232775720983) (lf 52232775720983)) (node (lf 3219847) (lf 828744803935240200) (lf 3219847) (lf 3219847))) (node (node (lf 1812127763) (lf 774704903854850076) (lf 8191327255104513048646) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 126459138850916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338079) (lf 1130494776001740822) (lf 6510338079) (lf 6510338079)) (node (lf 3309867) (lf 8781316788803793485836) (lf 3309867) (lf 3309867))) (node (node (lf 10470252690) (lf 14227767336) (lf 10470252690) (lf 10470252690)) (node (lf 14161600707) (lf 8855473085556978401338) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 1103478676869480486) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408231) (lf 6494001592850987663380) (lf 3408231) (lf 3408231))) (node (node (lf 12013854883) (lf 131948912394280) (lf 12013854883) (lf 12013854883)) (node (lf 13691871426) (lf 1026937270387376212) (lf 13691871426) (lf 13691871426)) (node (lf 811059) (lf 1103500668712976446) (lf 811059) (lf 811059)) (node (lf 868363) (lf 6125039693076896153626) (lf 868363) (lf 868363)))) (node (node (node (lf 13221666949) (lf 1080969471201902616) (lf 999890383721447462) (lf 13221666949)) (node (lf 1564839) (lf 12483117114) (lf 1564839) (lf 1564839)) (node (lf 8191327264458147414166) (lf 1103463281961631756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293449) (lf 7305649318299359805448) (lf 3293449) (lf 3293449))) (node (node (lf 117108525670547) (lf 136349911810076) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576050203) (lf 9150422830154240180278) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025212065) (lf 1130494776270176282) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178821) (lf 7969714092754625363980) (lf 3178821) (lf 3178821))) (node (node (lf 86322065875085) (lf 954865381221548072) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311491) (lf 8855401031261475225664) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500738601) (lf 1130534359494672422) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457393) (lf 972858890352525332) (lf 3457393) (lf 3457393))) (node (node (lf 1026915284114751620) (lf 6863008545114027376684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758931085) (lf 8486511197877514797142) (lf 13758931085) (lf 13758931085)) (node (lf 1859763) (lf 1103492972668338246) (lf 1859763) (lf 1859763)) (node (lf 131948912263179) (lf 7969786161343779700768) (lf 131948912263179) (lf 131948912263179)))) (node (node (node (lf 352267) (lf 1080981565829988376) (lf 1071957878195994672) (lf 352267)) (node (lf 16174686381) (lf 123158993305676) (lf 16174686381) (lf 16174686381)) (node (lf 12691900403601495457816) (lf 1130525561656688652) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3277077) (lf 7969786148149640167432) (lf 3277077) (lf 3277077))) (node (node (lf 84023517546404981246148614) (lf 8486367050803601473564) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362592311) (lf 8855401025763917086774) (lf 4362592311) (lf 4362592311)) (node (lf 15369789603) (lf 1130496975696117792) (lf 15369789603) (lf 15369789603)) (node (lf 3375445) (lf 7969903243938975268876) (lf 3375445) (lf 3375445))) (node (node (lf 2080595991) (lf 1080976068271767592) (lf 2080595991) (lf 2080595991)) (node (lf 12027736550504384708614) (lf 8265105227498765598796) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175177933) (lf 1130507971886301232) (lf 16175177933) (lf 16175177933)) (node (lf 3219847) (lf 738672809240461334) (lf 3219847) (lf 3219847))) (node (node (lf 57727649128487) (lf 918828888023990316) (lf 57727649128487) (lf 57727649128487)) (node (lf 5839167571) (lf 1035953265466703962) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 1130525566756962392) (lf 7986667575) (lf 7986667575)) (node (lf 105557411561496) (lf 828753601907441700) (lf 105557411561496) (lf 105557411561496))))) (node (node (node (node (lf 548899) (lf 1116987273641295896) (lf 8191264186018032074788) (lf 548899)) (node (lf 3288703019) (lf 1116987273641672748) (lf 3288703019) (lf 3288703019)) (node (lf 119311307530389) (lf 1103463281693196296) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007277) (lf 6051198663690790535176) (lf 2007277) (lf 2007277))) (node (node (lf 253959) (lf 10469310492) (lf 111063023288394) (lf 253959)) (node (lf 11437512784544503578646) (lf 136353804124246) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305037) (lf 1130514567077117972) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 6051198665889813790732) (lf 3162407) (lf 3162407))) (node (node (lf 10330573015638421438472) (lf 864785690750451752) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115624272032) (lf 918836585679126586) (lf 106115624272032) (lf 106115624272032)) (node (lf 61029942616103) (lf 138001058660388) (lf 61029942616103) (lf 61029942616103)) (node (lf 3318163) (lf 828750302298767380) (lf 3318163) (lf 3318163))) (node (node (lf 12886220956) (lf 136347495645224) (lf 12886220956) (lf 12886220956)) (node (lf 50033081294923) (lf 8855401042256591503444) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657386792662138928) (lf 134704671424600) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 12482723851) (lf 7969885235038023893014) (lf 12482723851) (lf 12482723851)))) (node (node (node (lf 4630618117) (lf 864793387331960856) (lf 999900283486847014) (lf 4630618117)) (node (lf 792728653582860428) (lf 126456051843126) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151126) (lf 1130507969201946632) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3285391) (lf 5903651732698609958920) (lf 3285391) (lf 3285391))) (node (node (lf 14161191059) (lf 100066027552796) (lf 8191327257303536304202) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 15435907174) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105784551419033653416149022) (lf 134702523662358) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260721) (lf 7305586270103599759372) (lf 3260721) (lf 3260721))) (node (node (lf 1286173) (lf 15301640232) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 8265060184905422045248) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071983720075411622) (lf 1130507971215212582) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3309929) (lf 8191102047635353419796) (lf 3309929) (lf 3309929))) (node (node (lf 8338730055520019054755) (lf 102266124582956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 182524098199620) (lf 8855473099850629562452) (lf 182524098199620) (lf 182524098199620)) (node (lf 2056437) (lf 134702925938750) (lf 2056437) (lf 2056437)) (node (lf 16643981323) (lf 828753601236353050) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 319495) (lf 116554273030168) (lf 891813892698193962) (lf 319495)) (node (lf 1450033) (lf 116561118134336) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 1130491476795719692) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 8781388844198808289288) (lf 3244301) (lf 3244301))) (node (node (lf 116558702747794) (lf 7896026204447548293148) (lf 116558702747794) (lf 116558702747794)) (node (lf 1126004372998013082) (lf 864791190053584950) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709890961569) (lf 138001058578458) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162439) (lf 828753600296828940) (lf 3162439) (lf 3162439))) (node (node (lf 121506840682645) (lf 102261695397928) (lf 121506840682645) (lf 121506840682645)) (node (lf 13758931077) (lf 9150593972437638709312) (lf 13758931077) (lf 13758931077)) (node (lf 13282196222757368004648) (lf 1130507971483648042) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3391859) (lf 6051252714582900473878) (lf 3391859) (lf 3391859))) (node (node (lf 10846928731713944436742) (lf 8486322023603420708908) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5302214727) (lf 8486529212276024311894) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 1130525565549002822) (lf 2007269) (lf 2007269)) (node (lf 85764591550488) (lf 882806692772347936) (lf 85764591550488) (lf 85764591550488)))) (node (node (node (lf 42334217805837) (lf 131948912263192) (lf 8191327243009885143088) (lf 42334217805837)) (node (lf 1466419) (lf 131955086458956) (lf 1466419) (lf 1466419)) (node (lf 14564384981) (lf 1130485979774369812) (lf 14564384981) (lf 14564384981)) (node (lf 3277079) (lf 855785093397463048) (lf 3277079) (lf 3277079))) (node (node (lf 12215050386) (lf 7896161312436369653788) (lf 12215050386) (lf 12215050386)) (node (lf 106115691405495) (lf 100062672404534) (lf 106115691405495) (lf 106115691405495)) (node (lf 1876069) (lf 1103486373048336416) (lf 1876069) (lf 1876069)) (node (lf 3490133) (lf 1071933684510949388) (lf 3490133) (lf 3490133))) (node (node (lf 6375596055) (lf 1008922871206674472) (lf 6375596055) (lf 6375596055)) (node (lf 15503777987) (lf 9150548943038434689100) (lf 15503777987) (lf 15503777987)) (node (lf 15906480301) (lf 1130512369932877872) (lf 15906480301) (lf 15906480301)) (node (lf 3408255) (lf 8191102048734865047574) (lf 3408255) (lf 3408255))) (node (node (lf 57727112224777) (lf 954857685043019820) (lf 57727112224777) (lf 57727112224777)) (node (lf 6107586579) (lf 136347495776346) (lf 6107586579) (lf 6107586579)) (node (lf 16577781975) (lf 134705073422430) (lf 16577781975) (lf 16577781975)) (node (lf 6040125464) (lf 8781397866791225835556) (lf 6040125464) (lf 6040125464))))) (node (node (node (node (lf 1597573) (lf 13690830872) (lf 828755801064947750) (lf 1597573)) (node (lf 3288703013) (lf 8855473077860397006892) (lf 3288703013) (lf 3288703013)) (node (lf 9003002018649834406084) (lf 1130488177992351752) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7449862207) (lf 7010429355525432049672) (lf 7449862207) (lf 7449862207))) (node (node (lf 2214731789) (lf 1035913683047612444) (lf 130854232637544) (lf 2214731789)) (node (lf 105015777091751) (lf 868442) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832738461) (lf 134700107366420) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 828743704692031500) (lf 3309863) (lf 3309863))) (node (node (lf 50031738724379) (lf 1035922479140667432) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 8486457139288823463994) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 1130512369127571492) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490145) (lf 8781370836397368541204) (lf 3490145) (lf 3490145))) (node (node (lf 1335331) (lf 1080987063388209192) (lf 1335331) (lf 1335331)) (node (lf 58829979607107) (lf 116555346821204) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192107185) (lf 16443179112) (lf 132507192107185) (lf 132507192107185)) (node (lf 14227767307) (lf 8191264178321450680342) (lf 14227767307) (lf 14227767307)))) (node (node (node (lf 9463472261) (lf 1008908577555300376) (lf 8191210143922015158310) (lf 9463472261)) (node (lf 1062946280693858444) (lf 105565599039546) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610110881943) (lf 1130514566271811592) (lf 122610110881943) (lf 122610110881943)) (node (lf 3482023) (lf 7010483398720960593928) (lf 3482023) (lf 3482023))) (node (node (lf 12013756563) (lf 116558702215196) (lf 999917871512141912) (lf 12013756563)) (node (lf 136352328261814) (lf 16643981418) (lf 136352328261814) (lf 136352328261814)) (node (lf 15034212566) (lf 1130514567211335702) (lf 15034212566) (lf 15034212566)) (node (lf 3522871) (lf 828747003226963980) (lf 3522871) (lf 3522871))) (node (node (lf 18143888187405) (lf 16643981352) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 9150503900445091135552) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 1130514568285077542) (lf 62129454243941) (lf 62129454243941)) (node (lf 3441003) (lf 792714905257377812) (lf 3441003) (lf 3441003))) (node (node (lf 10773096719422698307588) (lf 117659287601196) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13758980293) (lf 9150666041026793046100) (lf 13758980293) (lf 13758980293)) (node (lf 2056439) (lf 1103490773510832196) (lf 2056439) (lf 2056439)) (node (lf 112156226453515) (lf 828752502127362080) (lf 112156226453515) (lf 112156226453515)))) (node (node (node (lf 79790579942186610048679940) (lf 116555346771992) (lf 7969903260431649685546) (lf 79790579942186610048679940)) (node (lf 62126769446957) (lf 125357211287616) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769431) (lf 1103478675124649996) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211535) (lf 7969741112153366380552) (lf 3211535) (lf 3211535))) (node (node (lf 1237015) (lf 7527109337371195686940) (lf 1237015) (lf 1237015)) (node (lf 483373) (lf 864791191127326774) (lf 483373) (lf 483373)) (node (lf 1859683) (lf 1130514567479771162) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 7969786150348663422988) (lf 3293511) (lf 3293511))) (node (node (lf 990879889489084564) (lf 963875879145439272) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125908377247941) (lf 9150611986836148224064) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 1130512369530224682) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375481) (lf 7969714098252183502870) (lf 3375481) (lf 3375481))) (node (node (lf 10847144912192639614982) (lf 837764094731173932) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449731143) (lf 1080981565830152278) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 1130534361642156102) (lf 8121147495) (lf 8121147495)) (node (lf 837755296490422296) (lf 101165808025632) (lf 837755296490422296) (lf 837755296490422296)))) (node (node (node (lf 95118293049477) (lf 123152416636952) (lf 891817192172601406) (lf 95118293049477)) (node (lf 12550856883) (lf 123159530176596) (lf 12550856883) (lf 12550856883)) (node (lf 16711885015) (lf 1103472078591655956) (lf 16711885015) (lf 16711885015)) (node (lf 3522841) (lf 1071957875511640072) (lf 3522841) (lf 3522841))) (node (node (lf 117659959222418) (lf 8486466129995403804700) (lf 117659959222418) (lf 117659959222418)) (node (lf 105565935583414) (lf 8855446061760190873654) (lf 105565935583414) (lf 105565935583414)) (node (lf 1603338648727339044) (lf 1130514567882424352) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3424599) (lf 6493929535256949604372) (lf 3424599) (lf 3424599))) (node (node (lf 53328528793625) (lf 1080980466318344232) (lf 53328528793625) (lf 53328528793625)) (node (lf 1630405) (lf 8855464088253328293964) (lf 1630405) (lf 1630405)) (node (lf 7584211051) (lf 1103503966308384816) (lf 7584211051) (lf 7584211051)) (node (lf 3539327) (lf 7305676347593705472022) (lf 3539327) (lf 3539327))) (node (node (lf 1400875) (lf 9150539918246993887276) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 9150612004428334268512) (lf 14430134467) (lf 14430134467)) (node (lf 1693419988264484952) (lf 138004682096744) (lf 1693419988264484952) (lf 1693419988264484952)) (node (lf 7113867288) (lf 7969786163542802956324) (lf 7113867288) (lf 7113867288)))))))
set_option maxRecDepth 524288 in
private def p40643 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac431583cf078a18a43538dcd1bd608140188321023a00628bdd17b0d2d45d68d08097045e361c024824f1a9e07b48c3515f849e0aca3c6c78d0512468404b822f1b0e469462680a500a6457c68582291ad245d40cb824f02aa353c65281ed0c6e00b434b862b0c8e017c6d18103054233228bad15f22e946160a5918e8f1b457c68586110f1a0bfa8afd15f234a31328afd1a1012e093c6a7822f1b0e184445782ff0602457a457d1a1012e08bc6c381ed045235a40d28289230a22ba8d2d1a1009201a28d1c76d0d2d468604b919f848a466a8cec76f0d01466e309824b047546663b686d6a32f026c34091958ede197a04bc0971b45464e053818d2323026c8b4868aa31f1844098518d8c220bfc8c5c24506354606315864700bd025e04b824b1ad2184412782451a9e361c10a82191a5631cc0248085026e460417f8301061e342c8c3915fa2be04340838ca51992462605880f6a2bf07b4053915f00ae063434786330c96019a8c0c24b1ad2025c1228d87042a34ac10c8c73009202141278d4f034a0a2415091811991461602b81d70d2e18ac32380a522be4614083800500bd460602481c700424584674816f015e46040aa8d0b230a461e0348c4ca30b015c08381ed01d6075c8c1c6770e8a1a728c0cce9015e05bc02b8ca500d23134081802d03da02948bfc0eb00be45f6338917b8eda191a346c68d0e9f1dbc3354097812e1d3c12782451a9e361c0f3811b1a5545e61c3844ca2eb342c3c6c30f1b451e2e3ba87548d6f0f141d642038c721a7a04bc9210c2224541258d6904061d3c4e284e30f161e3448d809705d21adc17f8289049e09146a78d8703ae1a6c319866122ea026c05080a518e631348bbc03f00d145d64f9839d0c4e158c8b9c7770e7b1dc439e46b79b460c043c5878d012e0c3c1868d0b0d6e361a8b8c2a101ed074634f809b0c7219920e4c61122dd025e8af8d0b012e33a40b78cc9019a368a08dc1c9003a0742066c61105420c3c17f4097a2be342c04b8093011e1d3c4e28611026204d40a481370296006c01080a9017232946398cc9006601e432986570c5618cc314866d0236072c69581bb0192033400c810502060cf46fa8c4d071e37328afc61102ce05a48b84637834a075a08dc0970c22093c122824b22e6353c6c38d691bf6069426084bd0852046c17f828903ae1a7431b867722be33a409a80a9017202cc6648ca502d203bc685810509a637d28afc16f115f457c664411b8126023c180917504ce33a435881670c56342c3538195040a048408d88aea2eb18440988135032a02e46858169199145ce308817702e645c66648ce922df02e409a516d84ce45ae04d86b122d31db432e46b78c22029c13386b10d6e18ac31b865d0d22026c4f98dfb097a130c0c8813722d204c46745169826e04e409d8ca518e6459e023808493e70f741ec89239bbe44346f5474f8e9e184c2e385bf05d2093c1228d4f1b0e27cc49290dd0b4a14d44918545123d27ce0f68c4d22ce01a23a7c61113e60bfc30985c70b7e16dc28585091bfe182c028830d038e361c0d38d4f0a6a07bc48f851906fe377a31fc63f0e9d459e30985c70b6e010c022850e944717743118a07a1b217fa4f9c9f30c26171c2db838b0a1127ce50389f2942f007c01281c693e7184c2e385bf0b6e142430483550696288c50b89f3075e0e6c6f54a07a2be281a8b2c6150b9216dc1ac841ea2c3184409a4a07a2c237d430985c90b8e16fc2db8cc90a1237fc29a8a0722c70dfc2294a07940e10bc2608dfa940f281c2a48918a1bb177486e5161853e368a8afc2a11b45457622b8602a2b717641a9849b083d190e32186bea2b306bc0d885d2a2af17542428608a2ab103c8a9c6f70c06190632087688c8b19143b95151830613228a7c5dd0c491916322875f0c0545362fa85d5057218328a5c5dd0c0545260d68026a28f13241f7871d0de6103a8a2c5e90c49450e3ba86baa283131c89fc6f10ee21c6a89ec3f5091d44ee1f8840ea2730fbc895429781ce0a5a89bc5f30baa11fc30447598eb216ca379c7650de519f6320867ca26b1bbc384c7750e1144ce2ea86088c7b18f435e82968df71dd437d5131a25a174a897c271063144b6010802309e944ae2f784612253039c21b51278b8e16e487451258c4216543b987750e91448e2ff9121898e447e3b187650e3944762eb85090c36107a88dc5e905de0a5288cc3ef0819445e0d581a905b1445616a911384960b62222c449088a030a888c4950331443e05a80d287530cb41d4510d865a0ec2885c0b101a52e16885853f0a962e12885cb8b0a822e0a884c0d300420732883c00700020764882c26922071a5c3b686b085b3184416c5101889212e287fc6dd21fb1d1433b41ad835606b42e950fb8be612ea87cc6090be217cc1be50f7a1da43ba06ac0b101a9183e243860ea1eb175430750f389b21872878c4cd0c3943be61f848b188d113e1bf844ea1d70c9c87550ed89aa12f2875c3bf075143a624f861ca1cf0e6c2b350e58c0213fc871c7610e4b1dc439250e1892e187286fc39b0925437630090db8c4643663af90d78eea1dca86ac5e108c6180a869c0c1025d43462e685c3219f14e4866c2510a652e5e5cb8ba908b62f4a5cbc45f08ca2e5a865c5e30c0543261fd83fd004d431e25283f50919) (q (ReplayFast.packedGroup 6 0x17c3ff80070b0a07623c7c05701361984319869b0cba18ac3588a12812b1e2402b8097049e171c2df8895012a485461181ed16a633fc886853d19fa0f7c28d878f1352092c2bf8cef123e45aa5a9c05700e20f6c04d865d0cc218ac31986b10d362d4c1258cee96a7015c509c6110c6e4754144858105fe18be180826a812b22544508611061e092c17f8197051204dc04a8a132336020c8c283ad0c5e47040528c2d183e43dc2af8b5304c2264a8e0d1a9242118be8d48cdf197e30fc05780a50c5d0256048809507b60f841ef91c1243616243158653246248ce8768de4a4630eb490c83b3005601ea509c611061e0bfc144824b00ae284c1ca910d0762487401191612352026c33086330d36484c0f68c2d243648a60d2851b03bd484e02b863703ba146c6af4a138c220c3c17f82890496015c5098c3f1ac202940f6806f013646bc31b51bf8eba1a6a509c1370c220c3c17f82890496228402b8071246246148df855f1426484691481ed183a307c057862e9427029460f90f71326096c509462f80ae026c91492270cbe07b4214862f183e130434090ef024946fe65891bf2422484a918c071026e015c910809b0cbe198431786330d5219d434d9233196246fc9098149246148ce0388057034a18dc2af81ed040e086460a52319962321c616922f820603aa910c0a501423052691d2211a4548a68d4805701361984319869b0c6e32c48df92131ac1309e0f381ed184d343e11082191a1d225644a830f032e489603491e719d7006c8b0489580d2185400d803f008601048b0919b18ae05846758c7d199604f411081e71129228630882a1019a0bfc180824b1142029c050921522ee315a450c1c9235218544508cd119de03dc00d80b100d2321c0af8c2d027207b408687d692071a3c325c75d0c9522860e488a11996072407b801b004602c403483b118f2307c66f81ed021a157c3ff48a18392185430880f701fa006c01180b100d20ec40af85890c56191c3459229120630644508c969207240c91252298c22308c67f88a183da157c4ab8993023e2282481c139021a043c61f8c430abe10fc8778902a44b482461181390319162602b865d0d2e026c1ed83df243607b42c491d4a43730fc8868c3ca413015c0f692088f13025c1278611244a48bc90d82a1019a0bfc180824b1a5a03dc0e48ccf19da059c9168615004602c41d88c8502be34fc09c855f0f12240c04d848b0cba351c31584bd0d16130c0c8521b849e48bc9128caf243605a40bb922919d948be0379230a437093c657921b00aa025c916861101361974330862b0c661a2c33a922f19da0c3c17f8289244e10a4260819b1a8e10bc26d8d42a45f48bc90d80550c2203ac076828908520bfc1808193098612ec2558d46a463092c696522f820e040461591b3190948b61ed83df245734fc8868d3ca45343b46a3522780aa026c8d880f2a44b02940508c2b22ee316a90dc0a9015e486a911c429086613046a34ddb8a2e146c6ed5221842a092c6b0521f89b6066a90ec0a501421adc60a521ba2c2333a90cd10d075a0f1463452178a2a302a90ac0a7014a308a909c071234a334404d865f0cc218bc31986810cea0494079848b085213046b252118496029c05280a119de30b462e830f007e02241f1819aa41f092c8b080b3190e463c09b80570c220c3c8c282ff18ba0a2401980790ca61954315862f0d2e1acc0ee858104d148360b4816f1995482e10a8c58a41300b402f52079a7e146c6e852058ede19528b5d16b04d1480e6678cdf0a36443466e5201a1ae1c8a8ffcc69239231ba87bd0f7184547f627f878b8b661e2c39151fb809202128fcc07123f2015c8e48d650c2205cc8fd809b22da1984180863305fe1a6c14481dca3f747246b2848b02e601c402b91f7013647e60528387185947de109807100ae197c330862f0c661a04372869b03b2004c00b8125074204dc1d98077011631728fac76f0d5146be8d7869aa3e7065418d51f180ae47528f7cd3f187e47540529104a3cb479450e51ed82ce04ec8f5c09b00f619743b68652a3d318442bf8b2ca3cf185401f804102c547962bf8a1ea3570f6c1ef8dd08c771b8404d863b0ccd18e634b869f0c5618e432386df2355478e31991e18cc2026a8efc09b0cba198431586330c8e1b6c8d5d1ab00c5477604d836d0cc2476e3ae86daa3b31a7c38b86dea3af015c02c8d3c9b3b341c0668d9ca3ab06940ec51d39aee474628d832306e5473e30885cb0b7e0acc18d82fea39b146c1b651cba30a33ca8e4c4490981471e1ed83df238b35e48868d76a38744346eb51c187c243b46b251bf815202bc8b08cd0a37b33748868cdea377017c00280eaa37301a40208043190146de03c82670caa46d63b786b2a36701040344b638eba19d25b0cb630b0a2d828d8c675235f1d7433046b98c721ae28d6c16f02e633128d5c00906d946a6036806f19a1469e2c289c6a34b33440b78cb0a2cf05548b351a18eda19c28c3c09b22d345a432351758e8a1a1248fc611040216144aa411d9242161448f4097812e09146c34097823a025c30988af84ae1e361258238823b093c3c681371b4604746858629861e065a08ed1a1012e08bc6c391a5189a02941148d691a9e069402b91750f1a04dc8c78ce90092021c03782130c2222bc17f830104ce) (ReplayFast.packedGroup 6 0x1abe38b86aea4cb06a4932527b887e03e2938c17100da49c2369c75d0da549e60e69277835208ea93ac0b122e11b8636486e0a4e70554885527185ea048c36387170d0d49be024822924db06a40e3526b8cbe026a934c3130589499e6a982cf1add499630882230421498e481818c8d77340c35d4c27809a309a930c053013a01e4030925f8c96195a92ec2cf040949661fa84a5091d490e1f8840ca33f01bc1024c81812a335c640919f248548ae30882dd149d07ee08e81fb0d4a1d9a8aad1550135467e0e485cb0b7e184c8c2919f056e0924121823a990332049214ceba2c202cc0b24c8199ae072492c8ceb1956184409881491902040c4164ceb99ae33ac91581c6a4b704440858c76a4b3490c308925905be293a92cccd7037246144e492578c26491611f82410479490e66b8c7d1059482e02980a302d206340758b630d1d31f60e4861118fa0434083920b18ed31f60e486111952040c63e920b816604d266bd20b18f2335c8d98c1e99af335c66a893b03f2339a66bd20b18f246cc60f92452486335a92ac6db06d9335e92280950b9616fc66b8ca705620c4c66581071059335e66b893aa48b24ec9228cd7a4aa02541518cd6a48b091412192448cb71abc38b865aa4a308bc8fd5247848a3352905ccd7248e3334928920b012a18445278a63105a0bb40818cd90542329a92acccf03e2339a929d1e700d1491e9058095127618445278a6319ae0bb466c829f199e07ac673520b812a24ec66b82b9157e482c9238ce6a417494c60f920b00d1494e04a8cd7127620b4081810d194e332c1518313199e07b466a520b818a18542db85c900a201242128163105a2a1406388ca8d4b1d443525191813645a68b4806082670594099518da32206428aac7450cc5340e6818ca902263072681c10b0212308a35dccc31a06041c621409594721aec17980949a2f0c8c1b5488b87e211a48aa46418c821bda3c4d11f0991025604a86bb8c22293a04ac095147104762ee8600812b0b7453186bb012a362c8c68cd7048a45848c280210036466c0e340959276171c2df8789061a093c129877f03aa025462c920b0a6a222a04accd503da307c08e80948f131aec49d8cd91a2e35bc1898611026a04c430a8021003602cc3c481c69a2f184c3088257063204d48c280210036071c034823b186e07b41248d368f1308bc0b2477f8f1234c235dc2dd0d76298a385c7770d7f1dc438546bb8d762afc2f4827912761afc14a877f03de07ac68b8d19061a344a3bfc6bb157e16dc2df8ce71b72182c62c920b10591afe54f85e90c2a1afc366877f0c4a0b8425184b1094e232c5498aa9032a11f426e46bb8bd209e449d85c70b7e491c86e86010af61d7c3ba86bb052a074c0ea8535156d491e2db85c70c26153c2858ab0a417072430a8611061e0c348b0813100360594129806900e6491c071920b012a30c2923cca9248e043460e5251a1ee307a927cb630d55493688f86028ec71d943b1524b8cca026a924ccd9039232ea923d24703920a8407b80b118f1491e6538c5918ed490638087210ef91bc63b886f0a47f0c043089241247d49166678cd90b9616fc3088ca7056e0a3c9208acaa4870c3466b524185e60bb456f523f85de2b2a91ec195063148ee10586ab0d521d743b7869b0d6618dc8ea82ef0a2648e613585910b1d48de2f384ab0c4948d66d683db1b7948c63088211245700848b052118062018a907c54121c9483630880b3029e04ca905c107020631f48c28c508ee71dd43b9914e8cd719ac3b78648819b033448951e599a2157c66f40cd849e033469a81e703da345c61990f7808601a2877d0ef183d12d609084b519c5033606690f6a3830f741ec922aa1ef094c3c44d2383e6343262cc0b322c1309e0d381c6924324846138c5102723152613c13f027631e2490cc7d199604f462b40cd84a6284c066811d22c218ce00d80688c5333fc0b48cbe823b01a400d91e70c5245c468e40cd819a24840f68632819b284c04b81d300ae092c2e385bf019a2d4c2af811d1a3a4584010801b038e309c62c4d1da41a329c0b38ca8823b025c1258a13019a2d4c2af81d30b8e16fc0e48d1d02e6059c6838c23098211240f6811c9a3b074c2e385bf183e337c0f6910d023b14f408e4b5399de059c0b48cd1039232c2066ca130126023c04b824b019a2d4c8d28c2d03da483a5a9c1d300ae171c2df855f16a607b462cc11d0a2614f42bf910d23dd2d4e60e8c3f02de0ec460f802322c1284e12b80948c57026c8ca86a88b131db43534095812e1e244508057049e171c2df8095014e16245098b5300e2026c32e862b0ca60e1c29e8d23005200fc02180452336092c687811d03ce316468e83b500f9343e687920b18b9348e034858896a716241c38789049e16fc2e3853d012e184c034801f007e010c8cd85a51bb647941d88d22942717242df83e107be0e1c6eb891f898212f426884528f030f7c90c83872355162604a80970f1222842c4878107b60f7c90d4781812e1e2445080950b12029c1258c2d00de1e3c319c1ef1895162612581ed014e015c3c0863307b60f7c44a85890c56191c48f8cbf020e161c3ff491fa21a486465e802b020e017a44acd61221a357a3c0c06f0f02041c658463383da029c02b809b0cba198431586330c8e1a6c3c78cb1020e))) (q (ReplayFast.packedGroup 6 0x2bc1479226896b1a9c6e084b5221a375c95592cd256a36d46fc91ad02ce36726fccdfb23d60f7c0368053034a091428d8df903a14ad6966806d02e24ad2966c09d25bd4ad66fd910d1bae0f7c029809b0cba1db432992b51b021adc8f18c6ea56b44346fd8dd707be014c04d86610eba1b6c34d82431bf6375c1ef80531a8e069428d81df06e20a24147842901fa3312955c6a71b8237ec25a910d1bae0f7c0368d650492351c28d92b5049636d40b892aaa56b37046b280a504823602955c2491a8e44346eb824123be37e60f68d80896b1a9c6e08dfb1bca12d40528d81048a36d41208d650abe0b3c1218dfb1a8e4aac28b8df8a557171c2df86110a6a2cb2946cd471bf6171c2df86111bae14f48e6c51b165912d63538dc11bf637941ed91cd1b6a092c6b2855f096a47ae1278d46896b1a9c6e08dfb0496359403681190c2209146c081ed0f1e12d44ab51cd8d4e37046fd83db00da014c0b8809b0cbe1dbc34086a9239a09246b2855f059e4b4c1058013024547363538dc11bf60f6c036817100a6026c32f876f0d52351c8e68d650abe0b3c0d2820aa39b37046a386a71bf60f6c036817100a609046c081ed239a164c6fc51cd813619743b686b1060609aa6e0c6a723d637048e6928d2556027412792b4a557370435391eb239a4a344f9817300da014c04d865d0eda194c955824f1ade478c95a52ab84864732946c17300da090c97b82430c3e27cc029809b0cba1db43298d872556478e10c92c925d147368f586a725f2473404e92b5048a4bda8e6c6a723d6370497c8dbd07620c7488689f302e601b4029809b0cc21d7436d91cd048a4a348f1851b25a947363538dbd00a64b348e68d36a5f30ec418e910d13e605cc036805325f2026c04e861f25554be630f92f8a5f734f428a8d4aa5f319843ae86db13e6014c6ef84b106d54b563bf8d34a51b36f46d58d3d1b8e35da6e0d28d1b8209241278d569b831a9c9468dbd13e605cc0368dc1049609049668d371ade146c05281ed23bd36f604b8dbc9b834a346ab82451b814a368f586a713e605cc03680530c260eb41d883b3004a007c18e832725aa09241218d5b1aa600c4052928d013601cc32e823b0eda194c367807d068a343c97ac4f703954b568f592d504824bd497bc6b725dd4bd635391eb07620c9c4f9817300da014c04d865d0eda191c30f8dcca5e703dc22a4dcd80a6353c6c38dcd03da484296ac6a725a94ba6015807ca3d7122c35389f302e601b46f592e91ac24bcc6d6824f048a48ec8f552f389161a9c978c61f1bd54bb621480fca5d31a9c2458deb0496187c6d6523b814a4ba28f5cd3f1af2371e0f6878e8d4f01b402991eb0d4e48ec12683b11aca0c9c6e380310d6e31bc04e824704a236046a38219034a07b410280630c961aaa91dc6a723d601b40298de5048e0944129824d1b02351c6da8d65014a06940f6817125da375c978839d24754bc6029809b0cba1db41bf86472422371a976c3d703a214646fc52558b1e164410b916aa20707b413591030c6d1a9e1268251048e122c0b991eb00da1a9c88683ad0d6e0ec418e8dc125de0f94029858f0a26478c69e8d7703da4bb28f1c05307ba478c92a52ef814a0274630525580a649526e0c48b02e601b4029928d1aa62254696809d00560f740f692a88d4f0934128824700a635846bc8d3f014a06940f68de9257a37441bf8dc10062018c323876d0d4e085c10252bd814a0f7428c92bca5db06942c7851309660742975c1ed03a14ba61228d78a5cf31ac11d92b184324ac2972c36b259710a407c51eba3d64b2c1298db4a5970b3c1268d64a3d74b2c8f58253259947ae965848b023e0484036805307ba094c95a91eb1b594b2e16792e5049a4b2a972c2cf0916047c090806d00a60f741268d61251a47ae1d6809d00560ecc8f552e3870a1142970cdfb0866332296fc6b718dd4ad66da8c6309164ad2946cd6518ba122c94652dd997632fc96dc39f074d4b666ab92d79aca4b5630f8d68a517187c94546678cce026a969c2cf0abe0b9c10452d199920f6c65f52cf912a0f6c6b452cd9b5636d4886848b1b594b2e44a848b1ac94b261d983aca58f040c03052c5820603b2961c053020e03b2960cc8123cb479467443a78abe0e9a95fc55f0416082400982e702450e7e1678015002e04a41cf820aa57b07e48efc05323bd4aee31d8370a57344346f2520b820e482a8d5d1ab1bbe0f5c6f552b78cba026a95ac6b71b594ace0038062a5630c1c16789dca55f46a466881a503a146f61ec83dd23794ab61ec83dd1b5a44346d552ab8d6e31ca8e1d1c31bc94aa604d865d0eda191c03152a78abe2c920e8c1d103b10b362af82cd16494a960178062a5030f6c1ef92808eaf1dc43ab85b292830bb44a0528385de4a0a951c61115ae0bcc58452a180a6019a94fc1ed253b07c46c2529b80a607a4017805ea5330b3c17a52978c961ad294ac107014607b48bf529380a60182948c06f00d601c4947cc5d251b1adc6b0528b8abe3792944c02b005a316c9068c84a50f014c0188060a50b0c1c135517f80a646ec38b869f03ae004c003917ea377014c3278679237527ce1f089f2a35f46bc0ee52838c220bb4562528199fe443467e46c58e8a1b1293fc1f11b7149f66b7828f1969465600c809b232a18b2332c665040a) (q (ReplayFast.packedGroup 6 0x2284966851b16460b3c984c61f04823592966c65f0ede1aa4340817100c201b46e082cf239f06946d8d2cd024d34763b786e49143375c30f8dde8f1f014c04d865d0eda191c031800703a11dfe6a785191bfd12d61b4836b06e20c7419183b1240e37aa104c2411aad018625a820900c2028c052930b048a47aa030c77f049e1dfc03082091b56443412892351b611dfe03084b5097a130c26084290232016c30893090af64c3498790ed09a2228488691c91a3a473c35d877f0f1e4a048e392d1015e4a5496182890ce20bfc3b683011b231a2c0c9478f80da014c04d865d0cc21db43ae86470cea092c6c881ed0f1e017c658800501d936468f58cb5015e4b0a450c5bf0b9234f467e8d7708a6059c4508d90a61f0914986d3090af601841048dab1b62443491a5309841236f498482531b794c2625a8209098212f403084c3085201b402d8d371b564c3c985910d239209348768d0302ce36b465d8d571b620e7405781a5258619c433b876d0e8a1a2c356818f023e082a6d8c061096a1304214820900da014c6d591c9087a32ec6d880af02de042c8d8c09b236203b2030c4b5098210a425e820900da014c98482511b7a093c1ef930f2616059c089809b0cba19843b6875d0c8e1b6c030800906d54c269848369041212d403680530b8e16fc308930d1b7a14f41ef92ab0db61d74330809b02ce04848f590ed19da146c0f68954a61b4c341eb84b5097a0824129920b1b594c3e2688db0a61b4c2425a84c1085201b4029930d01361974330876d0eba191c36d836b063a002419183b100c635e40f68d3ea61b082425a816704a64c2e8768cf8a613090c10484b500da014c1238dbd07be4aac36d875d0cc2026c0b390ed048a33e2955c3df06d21304214805325560c7419183b1240e0dc2955c3df25554c164d58585135d4b7e4d4857f135548fe30891e9165d082625a85cb0b7e184417482090146029404e91eb1bc60b3c91f8243243243b467f8cfd19da472412382b71952342c95fc28f0abe2b2a91fc4b50412028c04e92bf014a47ac6f182cf04861adc91f52bfa1da315a91fc3690b8e16fc30882470a7a43b467f8d0b19da157c8e651eba1da33ca6f1d0ed048233ba1cbc6810d524afa104c209254a12d2104d1eb059e05c425a806d00a64b7c26084bd0852130c97f82091ba2472421e8cbf1bc602bc08580ed0ce219dc3b687450d161ab41cb90ed19fe064c18382431af10e5e65f8d3f034a0a3c105917f0b0e07b46f582471af1082625a91eb25be4bfc25e84c309820b3c0b8806d00b618441ed8397073a2c5c91f825123564c048e4843d0ce219dc87683e70eda1d1468586bb16621a2c35682430326082412f8d86a47f184417485cb0b7e48fc12391ab25da353c8e4828f056e2b2a91fc2e90b9616fc308930523920adc91f8b11260f43b418c530585d218446bb90ed19fa0c64981c30716214bfe25e84c302e2014c1b483d7235643b42688cff1bc6091c12881131af234fc0f6830700ce240c0c952dfa3d605c425a806d00a6026c32f86610ede1d7434086a90cea4b7c97f92bf1ba2472465f84c1015e10a421e80ed0216378a97fd2df00da05c4029809b0cc21d7433a84b52602094497f5301898210a40298ddf25da10f405780ed021637d297fc4b5097a130421491eb00da05c4029809b0cc21d7433a8d43034a1a9c9768247253e4bf61f4858ea53f014c289929f03a14bb66ef91c919911a9e0b8806d0d4d4b7e8f5806d02e2014c04d86610eba1b6c32f876f059e12d4260842906d61aa4340806d002a005c09192cd85ce081295fc2cf02e201b495f51eb896a47ac952c4bd24170f8c1d651eb82e212d468b920b23d60f7c8d583db259e472412492d121da48b41478cff252a09046bc51eb82e212d40368053013619843ae86db0cea47ac1248d61259a357c8e48cb1098202bc214843d01da042c6b151eba41612d496f824123d612d40b8806d00a6026c330875d0cea4a946a1c0531a7a472465784c1015e10a421e80ed0216350a952c053013619843ae86750cba1db435882e90c22130421492ed239210f407881ed254a0844109830304cd4a96330875d0d3619743b6864700a6067c0d481d7051e4a9465540f180a649f46be8cb5021603c2976c6610eba1a6c32e876d0d62014c3088d7703da4bb410982110042067c0eb8289051e03dc65e52ed84ce0c1c8768cfca3d701b40b88053013619843ae869b0db60da48f58d3f240e35e40f681d903ba005c144828f06e64bb465f51eb80da014c04d86610eba1b6c19191eaa5f30c8c029809b0cc21d7436d92f8a5bf01b40b88053013619843ae86db1ac234b497e8d5f23924b7c65852fd80a60c8c97cc51b25ef46b41b9520b896a345c17485cb0b7e18446b48deb0492353c97b91ab073a472415b8cc921da48fc057828f1a162b2c08f920aa5ef35a41248d4f02e201b4029809b0cc21d7436d92cd1bbe472466492df898202bc14792d38852489a966c3232557014c8f5c36b235b10a42604dc1848235a268bc251098205c41238d171b82472421e824d1a5a358c6a98cb1021607b46fcc28f22fd37066e08d9d87ae367268bc17100da014c04d86610eba1b6c68b8dc1098210a40b8806d2392093469686a7196137061268d5e9a2f130421480531a2e36761268d608d4f) (ReplayFast.packedGroup 6 0x49c166824f012e03c4030806d0232014c2e385bf049634b40f689930b0a15fc4c8853d06d222548fc91a5013647dc8b542cd84a6049e078806100da014c8fd82cd0492026c32f876f0d021aa43728bf51a8636440938dbd1b5644346d6855f074e0e9400a8017076604941038137042608640458c62824f47ec0368611059e2c940948127002602b40578137040a084c10c82152432373496e861f0abe375c8e48dd09b23350c5fa91fb00da014c078809b0cbe1dbc372865d0eda194c0308dd51b7a36446d686b723c6318a6eacd4317ea47ec036805301e20b34124809b0cc21d7436d865f0ede1b94354868100c218441678b250252049c00a8013015a04dc1028213043208546e6861f0b0a4bdc6ea4dcd994a31cc695804d0109350e5fa91fb00da014c1668249013619843ae867500c235a46ab8d551a8637d42608dcc9beb35a40308df51b9b187c6eb4d43859a09246ab8bf51ad247ec0368053073e026c32f876f0dca01846a1928325460c64876861f1ba9350e124806d05120a8c96c8cb1098202bc9694bf584a20b3225ac37f1b4d0b3625a91fb00da014c04d865d0eda191c0789211096a47ec0368053059a026c330875d0cea37346a78d4317e9373625a91fb00da014c166809b0cba1db435880f100c207b48e78dcd242618442c28581164a0bb4135521381e207b40368053013619743b686472602248a8e7c2cd073e09526e6c09b0cba1db435886111a060744144819f250608441098266896b47ec0368053059a026c330875d0d36197c3b786a90d0219743b6864701e20da425a8dcd059e34dc6de81ed0a3647526e6c5bf0b8e14f41cf806100da18445928129024e2c8c00980ad026e16141028ca51b9a084c10c804f010a31ca25ac5bf059a171c1b4853d23f603c4030806d00a6184425a8d371aae36f40f6851b17e607440cf857f1a1b0844109916a896b0b348fd806d00a6026c330875d0db612d46a792ab17eb187c6a344b580c20b342df85c706d214f48fd806d00a6026c330875d0d3619743b686b101e218440f68d0d096a16448b5826b04264a0c1088289033e075a25ac5bf0b8e0da429e806117ea01b4029809b0cc21d7433a86db01e212d46fd92bd1bfd34361b486111ad2484c28d82f316452fd628d92d117e90b368fd80f100da014c8e782cd013619743b686471a1a48466d58d3703da0dfc9088da69a1b01b4029809b0cbe1dbc354868101e20e7c03082cf0252049c0098137040a084c10c82151a1a014c04d86610eba1a6c32e876d0d6207b431b929f05de48e28fdc17102ce4c2c68f51cf859a03c4030806d00a6026c32f876f0d021aa48e78d37059e04a40938013026e08141098219042a343662d91fb1a19473e330875d0d3619743b686b100a607b431b91d50512144c28c858f0b2209ac9418db8859b03c41268d5702e24a9a078c39f00c2184407891cf1b0e499c8e2824b059a354a933c24f1a62361c2e385bf0c2618441b4851b0a7a2fcc591926703fe157c1008d7914221adc11d52678496354a8e7c25301e30e7c030806d00a635bc0b891cf1b0e026c32f86610ede1d7434086a90dca19d49338d77238a03c412492db1aa503c66b78d8702e234c407892b8a4cf0e7c6b7817100da014c8e7809b0cc21d7436d926704924ad2933cd8725564b328e7c251073e35bc0b8806100da014c698809b0cbe1dbc34086a9049a354c93391cea56b4ad46a9530d859e0a3c56252d583da4b5294ec55f253a264a980c06300da014c04d865f0ede1b94340806100520024002800700560e84092930118e60ecc09b821301194c060368053013619843ae869b00c207b48b681d705124a0a078c4c1089210a421e80f0a5a315fc5f952cd9ade361c95cc61f1b014ad60368053073e026c330875d0db6197c3b7868103fe0184933812901520054057836b259632d2953c06d00a6026c330875d0d36197c3b786810cba1db4358864700c234b46ab81ed0f1e018c2898005000e163c09481d70b220bac135520b9b0210cc65a439f84860e7a8d7c47b08a537d621480531abe112421e8cb11ac602bc08580ec9baf18446eb8d651bf6443416792a71bc93756030806d1bf6359495a8de51b230c8c1d34d1f82e205cc6da439f848a0e7a681d1af01350e7e1cf80610c22091c6de88a11b5644346d68241059a355a450cdbd1a6e171c2df861106d2146c29e8bf3164615fc1208bf51aae09bc1008a10873f01842e585bf02e20e7c45084c1097a091c2618d1f18d244348e4843d056e4b449418d03245a0a3c2c38af69a07016c9808df521da19c46818d0b0eda3642634cc690979347e25e836918d3482c8d548a1848e27cc6fd83df07b64ae4450439f82e201b4029839f048e026c330875d0db619d425a92ab1a860e7c0b8806d00a60184123809b0cc21d7436d8675096a4aac32e876d0d16191c25e84c3098210a402d85cb0b7e1a9c87684d118d2472415b8ca90d764a0c0c94c6999fa3754089818f253604dc09d8d1f24a231a225ac4c10852014c25a9300873f091c1cf8d470c3e353a1cfc17100da014c123809b00c218449668369221a0e7c98482cf25162c921cfc17100da014c04d865f0ede1b94354868100c2370449182cf034a0e7c1d08127040a0ecc03b81370426022c63952cd80c2171c2df86110a7a)))) (q (q (ReplayFast.packedGroup 6 0x19c8f781c92396184409a80b3049a02a402984b5098210a448b8d2d195e321469f806f020603b433b87450cc632f404d4917896a12f464e92fc922b245c1768914993b12d426084290412019c8f781c92396184409a80b3049a02a40298513193a07b48fc91d500de069434f929f0e2e19e465e8cbf198b0a3c0794cbd8b9616fc15b820900c232041ce930712c13276104927d196a322c6c2810303e245fa25ac20900ce47bc0e491cb0c2204d4059824d00a612d46988d2d251232bc6428d4700de040c8e0809b1a9619740fc9180896b082403391ef0392472c3088135016609340548023096a07b48fc8c95198a327465f91e3192d325665e91e3192933162df85c925c60df264ec1a500de014c289929f23aa0f6434f8cc5193a1c5c1478103237512d61048d791aee49f465a84b500e2489c8fb91fb88520df28fccc8723c632c28fbcd53096a069494f51ef80c2335466f8cdd199e02940f691ef0982112421e8ca719c205d4147810b22fd47be030824d19a206940388cd503da029402980f119c646f494f925480cf09441b480670392473c10491cb0c2204d4059824d238635e48f5cd3f197e325c0f691e3851e040c8bf51cf80c216fc2e4817502d603c465484c1097a134c22951cb814602948e592eea3870c8c1eb80710c2204d405980a90392014c04d865d0cbe19843b6876f0eba191c31686750d360a448e191c7995e321491192c4a387184409a80b30152072402981a5003200b46458c7703da0a3c31b42918c2204d405981c91aa6321c65882911a59019e0308cdf04a2019a36bc16b01e243b4665406786460f5c104806119aa029466781ed2386130425e806708f63382033c4c108520184029836b0dae1db432390ed00ce044c66551c380c2333c03880f119c64af46735191805a4b1a148c103241108260308c810c22091c1488cd91b7a04d401182090abe378e1d88dac84130824148c24300c218441488de3221a37a61d88cdd004604d26f1c291048e018464080530c22378c0e48135015202cc1209191098210a48d791c30abe34fc65f8c97034a0a3c08180ef0cee1d1434e81df0a2e37a28e1c1c91ac232c40ba8d16a35f014c6648d691a9e05d41478dcd0cee1d1434e863703e237fa8c8c24100c203c41f98d170c3e470a68bc611026a02cc05481c900c23204029807107b6157c6968c871962040c14780eb0cee1d14331809b01460274677918518b90fce03080f10c2204d405980a90392014c6b48dfb1b9a01bc4f986770e8a198c68b809a8523091c03080532322130421491af072a0eb41d883b300460c74193916119b633a4667920300620f7c1b986d70db21b7c3b6876f0e2e1b3c316869f068a0d0c12080611902138c02991a919a206948ea9229003207c40f4829105160fcc8fe51afa322130421484bd06d2091c2df85c9238e07248d751c786d246ac030805319d2333c66f8dd70a360c8c9328373199a1b7c0d081e90e2e1a7c0ec5191848e01848c883b10046458467491a58c3e338a8c8c24706d2018464091ab1bc6090496b806f251637d2881c61f1bc937d630881350152072403080f119924b846a7828f244e345e051809d1a2d378e1208dd780c24b026eac06f244d37360298cc9194a350c6a74dc1997e325c037802d020646426cec175199232fc6c8c55f1961350e147922e9a2f342c8c28c7297e735a428d8d2c873f10cc96242cd8a32339a100c36b024f466432340f182ea05e466281c919c5018603080f1014a049c10092ef0d6e48ec1298097049e34c4125929d1aa50806122812781e202940518127073e090c166806101e20274093820118c636f469b86b71b5a157c93f8992907b34dc6de85c70b7e14f46d5851b17e50806308806104020b3607880a5024e028c166839fa3d64b32166c20901e2028c6f1812726123702093c24701e202943088061024e35bc100c2cf12a203c4030861100ba20f2078c061073e03c41668d17012e093c1d283df245a092c96781ed0401345e12982cc912b014c88144b59af20f646c042cd81e20e7c0308611059a12d44f983a5112a0b3c59285871bf643b418c8d0b18d30c1c584489581e212d44f992351b6a443463444b584a22254078809900a6016c68b8d43255a34dc6da8dab03da130498590ed089210f42148cbb0d7602bc96186710eda191c02f80310969350e68b8895059a0e7c03085cb0b7e18441678d4321da0c644b08b09056e0c1c8e48cfc9a87350c3088061059a0b3c44a8d4703da25426a1c0f1112a47040f682cd059e184403089509a2f225416680f107ae0f7468b8db5254a36b268bc0f107ba0f5c1cf8061059e345c95292fe9a2f07fc30986111bca1adc11d8c6f17eb08644ef489584a20e7c6b780f100c2172c2df88951aee47141ec8d8121da472418c82b712c34a0c951489581e20e7c1eb83dd1af24a946c042cd81e20e7c03085cb0b7e0b344f983a5074e0f7c1ed92cf0492470c8768c6906324a0488691c9056e36b4372c30725450e9e6de8d691bf609248768d4f0632342c0f6830712c10e968e38d86859b03c41268d57059a22541ca83d91a2e3592166c3dd1b3a4a946b24127849a354a078c39f00c203c409382cd012e093c1d292d50403014c02d85c70b7e18444a889930b0a08042af857f132247bc886853c874b) (q (ReplayFast.packedGroup 6 0x65a104c5bf0b8e14f404b8611041236b469b8dab1b7a228428d855f059b2cb408f9253121d08262df85c70a7a0b3c1048d3f1ba237ac28d861f247e3794148c3e90979082616785bf0b8e14f430880cd097a08242af8b2d1bb64bea104c5bf0b8e14f43088d4f1bbe37fc28c8b23165a0e6c1f18b14819b0b3c066855f0c3e4a32066c5bf0b8e14f46ef8dfb09160332100d1e519ad033630882cf0c3e1dfc591409780c2171c2df8611185630dc61f8c4d059e157c59290ef239214f48e68c3c80cf1aa4340848b00c230dc16780671b61024e123809321da4b62049cd61048e35a41ed8d2d00ae018461691a919de024c04d809f22ee3172049cd6907b634b402b86610eba1b6c96c91c90982357c214832317e60dca033c013034a04a469f848b1a8d0186033824f0c2203341d3806700c2024c1258cd0812708040308cd5199e07b4066910d19ba0e540498099011e019c02982cd012e480c31c91d4819b019c1258611041204d400d802103920804033806119020b3404b83f3052246148cd80cd038e343a314c7450cdd0a46049806119022d4c2af86288127019c148824f01250a46329806681270a4430883a705220804886806700c2014c6678cdd19aa07b4049809707be146c12592ae8523019c12780670522194e32982452395194e052806700c2491a148c29100ce018464082cd0b0e025a166c25300cd0a46033824b052201bc0388d6085230184640820100ce0824125825307e6025c029809b0cba1db432382910abe371c69f420980ce092c1298dd684030914033c0610c22019c66c81350046378c03080671902080469b82491aae157c1288dbc840301840339249040205dc0b4930b1b69080610480671ade01849248cd90c2204d40598c910206472c90486470eda19c432e80710152014c04d80ed07b210a42608db480cf08240308067221a08041248251059a05ac07884bd239e072426a8cca859b443403086111bd2184416683a700c2014c66a8ca7235233a405283df013619843ae86db07620c741b584290866130467142cd80c2014c0e48cd5235233a405283df013619843ae86db0762008c18e92e48403019c886820900c2014c166808f013203c426083b1239e10a418e83270392336c66a8cdd199e00c40f6820100c50b361048067221a0e540308611059a471466e8d3d014a072409a81ed01663252166c20900ce184416683a7826a0e7e01183b0859b024c1ca806100a633a466a8ccf24060f7c05281ed0f1e18e400781d8812744340308053049a0ec4011832722c2336c66a8cdd199e334401880a503da018c323876d0d2e0b348ea406780c23204033839f0492375c0e48d9d00ce0e7c1248dd70c2204d40598209239607240308c810126014c1d38923197e325c6b0802d020601bc32985870135194e0299168874f019c1cf82491bae184409a80b30412472c0e4806119020fcc02980710cee0e9c04d83d907b60e746528dfb020643b418c8d0b060e21221d3c0611902092433b80530cba1db432383a70abe464464343a78cba1db43238053232232921cfc09300ce0824030839f03920e9c0ba816b01e243b465443a78412019c049839f0c2204d405991cb03920e9c8f591c4874f019c1048093073e07242e585bf056e018464086d703fe194c1d283d907b60e741d34653a462084c0388611026a02cc054918f026e472c0e4805301361974330876d0eba194c32386751b9a1f2448b9289195e321403c810318b6017c1148d22922f01c4029809b0cc21d7434d865d0eda1ac4329821300c232040f6826922da15f494181d103ba0e6c00381a1051e01f4655822918a51f260298cb51916350c69846d78c2204d405980a90392345c8d7439f80c233a46eb8cd519be3374667807107b60e7c0ba80f12392329a1cfc1ed014a018464080530c22026c32e86610eda1d7432386b10d360e7c653828f1a06075c2be819f1a190e7e0f680a500c218441cf80210162084463c82132412099c08681110602332c90f8ce0873f014c07b82892566075a049c0670412018464080930492375c0e491cb1b3a375c3088135016607241b491ab00a60e7c36b8dc11ac11b5e3088135015207241b480611902014c2df85c900e219dc04d86610eba19d426084bd0852114c2698c7d01d912d6183818c873f375c3088135016602a40e48369235601846408053096a01c404d86610eba19d433b839f0abe4b849628ca4873f014c643839f1ac919de6c88cc8896b014c6b08cbf192e37940378103086646c21f9cd791aa6157c6c3409386d2019c10480930392473c1048067012616fc0e483690b92247c0338209012607248e58611026a02a405983692356014c36b809b0cc21d7433a91c700ce082404981c90dae184409a80a923960da48d583f3096a48c410986768daf17242df836908aa171c29e80711bd632fc6f2920708661f2233bc1ed06d216fc2e3853d00a637d48b6916b0a3647a41758d02896b35e493e8cb5241601c491343f38126472c1b491ab00a6470c96b83f31af201bc0d2920725d5024e1b491ab00c233a466f8ccf0dae01c40308cd5014a4be48d2406784a2019c10480610c2247bc0e4918f026a04dc059824d096a024c0ba816b01e2473c65a8c77196232a4260843d005a46146618c5324b6086493044b58412) (ReplayFast.packedGroup 6 0x30dc87b8d1903ce18ac6b78d190c26355c11c82151235048603380931b5a0c6467c81211b7a35bc2e385bf0c26169429a8db90b260c245b041219a6e018461b825b19f2059c0368db507b209340308c371ade029c02b809b0cc21d7434d8d571b7207bc8ea8519070e36aa033c19121da019a066c2ed0241019e03380cd220637aa066c0cd0322019c0498061059a098430f8c470c57184487b862b00d10b360b8806d00c2172c2df8c4d1b0e353c6fd805713e6122c4b090f705120adc69581970342079c0cd813703ae130c34f87170d0e1c5409284b701524b2a066c09300ce098416680cd22ee0e92066c6130c220e9487b823f019a08421f9c221014245b21d2c06107490b361f9830102e201b40308c4d1bf643dc4f982cd22ee31ca166cd2b0142088416643f380c2184461890f707e618ae00e803f24ae08421f9c06100d230c2166cd4f1a56015c0f3916c8323024c18c806702e201b403082cd187e34fc6bc8deb19fe015c18380a725e237941f98073097a064434887450cc61e0404d43f39af233fc053806d0c2a31ac0b0813b11e212f42c384c323190b36049831900ce0b341f9862b0cca01848bb8c228ccb05c40368061060e029c3328d4f185648b425e81910d221d14331809b00aa475c8e48cae8ccb029c183817100da015c33283db013619743b6868b0ce219de0c884bc8ce305c403680a700ae0f6c04d86610eba1b6c03084c108521a9c60e91c923a230f2332c057014e0c1c0b8806d00c2313425e84c10852064434786910eba1d1433a866301360f5c97680af19890646261803f032204dc1f180868c57128c0b8806d0c2a058425e84c1098610a43158ced1a164a0462b80570142026c353866119521d748e486db23a233f2315c17100da0c1c053862b18b604ec3c386708c5705c403680570ce204ec63983db0d4e026c629866123fe1d74191851b0db60dca1f9c09300ce18ac8bb83f28c570c6430a81610c56342c30f8d068c571844183862b0c3e31bc09d82cb11b918ae6fd8c73091604ec47443f380c231341d2c61f188d0b366988cf3074a361c30f8d810d2e015c0b8806d18c2027c04d86610eba1b6c26084290d4e32d48e491d284c3024c0338254840b0b3c03686a9072e081410c8c72841301843088c4d185a308c2af82cf2605019e126809302e201b40308067187e34fc6b08057034a0b3c10491771ac235e43098611047631ac10c80a113be0814354876f0cbe026c2599232841335841678061187e35e418c8cff060e082412dc4bd0b8e16fc1c383e9059908263088b090c2a379425884a7160e2c2c23d84dc812f35846bc86130c224b9a033c09307e643b43158677041245dc16790ed02e201b403086111856025c8778c4700ae06941ec80670ede197c34c86c10136096c4b08b090512098431b425b859e05c4036861106024a6414480f7015204a434287450d5a081412d895084130b3c049817100da184c308823b0dae082410c80a113be1e544f1848b073a351c04d81a50cc91b5e030861121de2fd460a4677859e43b403086130c2217246188d81091643dc11c8d1313be0874630803f0112459c1c6839122b6322c6b98d7d08162c6a315d0ed02e201846168d531a5a359402b83d9091645dc0308c2d21da35940368c5d0142026c33187450e26494c0cc84c309b612dc6b1842d070e357a1f9c0930c220c641f98d2d1a6233b4167830716222c241cd848b160a351c1f184bc87e7024c18c83f3097a130c3158677059e1b5c8bb80610c22308c1838b1116120e6c1f18b048daf024c1f98319097a130c315869780c245dc618467780c245dc616462b80ae05c403686150c26184411d81610d020b3c0d286970cee1b5c62b82190142278c102839d0c551b5e36b82cf0cee18543098611060e2c441cd8b050eff0e341ea46d780c2184461192b118291a5e167805700da01843088c3119e6318404f813b1152239c471821d07360e748f6803323711a060b8806d1aa63174677813b01420c1c338c19111e223a4348839d22a919be331809a87e7024c18c83f322ee185430986110476058433782cf0ce219dc2458d07256231ba33bc6111612277c183821918ad19c63088cf318c2360409d848b11c519be6a98c5d19de359409d8307091623a21f9c0610c2230b46188c2321de0b3c63442cd8a72163a104c613047618446308c6f0916277c87b8d0e824318445658ac507362b0a049c2410125033600e80688127171c2df86110126091c100817102de347c6d68d371aae36f465d91c90abe14f46d5883d0a36048459640938126091c1008209019a0b340308387186d0b362e585bf056e184416782cd1a7e32fc6f58057034a02bc1478acb0c3e16146f281df09821a7c21487170cf203ca166c5cb0b7e0adc167838707e503361048247040216fc03085c70c2214f40668c371b5a34dc6d58dbd0a36157c166883c819b16fc12385c70a7a082410085cb01260adc30882cf019a34fc65f8deb240e0a3c56440cd8412091c1008093019a16fc2e4891e8ca7234417788dc87e701843088c2b183a4afc6264209848e08042e585bf01260adc0308c2d1aae34b4658828f070e171c2df86111abe14f45f982cb1591025e2e585bf056e01843088c2b183a30dc877930c8127024c123820104120e1c04b43a7a4a6))) (q (ReplayFast.packedGroup 6 0x171415a473ba3b20db2099c17902651ce603591b683a3015c0e8473780ae340a31cc0590c711cce037925c8e6301ac930472d8baa43e2394c49d22211c9e02691088e43184488a471f82d24a5238bc06b25d11c5603090ee8e2701340e3460f8baa183a031c05300c5017e029805e80cb014c032412380da048a0ebc05703ad01f6035807c840f01bc103412580da0492094c06d02510dbe02c836e86db01641b6407980d601e21d1c07107450dae02c836a86e701641b9437180b20dc20edc05703b5077e02b81de83b3015c0ec41dd80ae0772079c05501e503b602a80ec81df015407740eb80aa03aa1d0c071074101ee035807a841701bc10547118eca1d62383c7650e611bfe3b286fe8d7b1d9435e47058eca1c9a374c7710dd11a263b886888c631d7431846958eba1a52336c75d0cd91b8e3b692b68d9b1db4371467f8d9a19fa380c7210e3d1bde39087108ddb1c8438046eb8e421bda372c7210dd91b6e3a887408daf1d4439946d58ea21baa368c7510e5118d63ba86348d931dd439d46c78eea1cb2360c6c90e711ab636487068d531b2436a46a78e2e1d1a34fc7170e6d1a6e3a287128d2f1d1438246918e8a1a42316c76f0c591a4e3b786d08d0b1dbc34945b38eb616ca31ac7550b65006631a80188c6318c400c462d8c5a00621d2c0a300a60e92340c2cf02e20bd231bc0570c6d0e5e0b383968cef17c48ab4675809a443a285c5d70a150b5630882d48843176421045098bae1422288c5d70a2114362eb850c8a1f175c28744278bb2109a211c5d90845107e2ec841e884b1764212460b8baa182a306c5d50c190b6e30882da85af184416b42d38c220b4a338c061243519962f891328cc70184626466180c2311a32fc061188519760308c3e8cab0184618462b80c2308a304c061183916de0308c188967018460f43f380c2312a1d3c3d30c390e96931805e872f01b4056813902450e261e990f2861315dc11c4261814e0c1c1334201a36a1aa20c8c4d5097104ce25884b3244d048602380d2819b134c0ce409b8e2e1b1a04bc05702e24a6431b869b0eba1b0a04ac4ab1401019e0c88d9500ce06446c5406780ce07240c881190b9616fc1588095012e09241288132812f019c08c85cb0b7e07240c882b1012a080418a80970136461430a861302421dfc066409780ce064404b820484b701ac0508221006a01e20c8c20100ce01843088191026a006c0348c3f186e026e038918f029204dc8c281c900c230c460e9221182a306402a81750066096c03c86550ede197c04d83d921da311a12dc061042608649188c2c8323019c030819100ce0184130820104b6092418c8067012e07240308c31242a30746118175060e0c2460c80ab020201840e48c1d00aa01c48c78137031a1a3c348875d0e8a19d433180ed013610a41ec84c1188d0c260308c2d1862184c308920d182a08ec10c82c913b9098604b8c3e84b7019c0e485cb0b7e0adc10083190575082601183668403090c12080670392172c2df82b70c2204d400d811904020252066c0cd12c104860908cb8840b0184619420180d2018461f8c2d0abe091c6264191812e30da099cd550abe368a066c39b019904861478d34819b033456840978c2a1844034917700360104099406780ce092404b82510401025e04b8067048635bc0308c370492355c6d686150c2643dc0348d190472010401f91e7008a08546488c630412369a04bc09703220e9c0c88261059e019c124812102e2184c3088301062a43dc0348239003a010401f91e704b60c2414492990d821dbc1028d79192e31ac687813d115108161cb8d871a56068c10243098b6e171c2df82c103ca18241c48532859b0a8c07b4191812e019c128819084c3019c124812100c230b46b08d530c2a184c87b80690472010401f91e7008a321c62e8d0f1ab608261ea813d076a22aa0c8c061189a43b41d2409780ce092409080971b5a355c1288dbd0abe36f46b78061186e171c2df8613070e16946dc85331b56164c90b409782420c64033824900c2064461f8cff22ee025a0c8c06702420c640c8825b04c20b3c104806884c30c641248d69070e09246a98cef060e187c6b280a707b605c48d48d5f00b2026c32e876d0d1619dc1ed91a902e2354c67780a700b2026c330875d0db60c8c183861f1aca18540b08c5d0d0204ec26188f109761614214837284b7094403342098c2a184c3088041007e479c022892107aa238c473839b11bd064612480611862094410441218486019a078c37908a5024e8bb823c80cf0484876806719be01c40498cd9199e03c466a8061183e184c30890f70c563334668823903ce085448a40f199b203c466a805719c646f40308c1f060243dc66681e707e645dc62a412180ce333c02b8cdf00e2024c66c8cd519ae184418c8ccb02d60c1c053825b0322080467483db013619743b686b1024245b494282130afa08440cf81d0832333646678cd70b9616fc0c883d7073a337437291c9056d0646053816b00e209842c8812103210986053816b00ae026c32e876d0d620484942425b8126019c66c8ccf19aa332c0538cdf00e205ac02b8ce3237a026c32e876d0d6204849428591032233a42c98ce68323015c2c7824d0a264aba090c1ef19cd019e04980671b5a04840bd930b1a6e36d42458d6f00c2) (q (ReplayFast.packedGroup 6 0x42ce78b81031eb541460ef918301e53d0e73d8f8b02063d0a7a9c1f11ea5411e859904f208e145482850b3a3d242cc28b90b4a3d3146428d90c4a3cf131c2bd8d239a461c628ebc7510c493fae31087518ea21df2739c1e71ce53f268eb912a9c873f2472181f11fd53cfe79f8e1b03e23cba8f2c1ed03d23fea8f1c5750a2147662758538a3af1bec38c4c2d82d630b231cc63903b1475613f82d4a3a706840ec51d181b2034c8e7c49d083d35a600f80252192108a343c3270755196616782190cb2048c00280131ad1196634391750d5e1964399800700f147362458128a39705bc05780f2a3930c3c16951c787fe471619a85d2a387007406951c182ea03ca8dec6db0e1d46ee07c82b6a37320a446380c715013ca67948f2b08623bea8dbc7610e4a13f28dac6110c3946c62ef85fea35f0fe42fd85d2a3570df41c951a9890a456a8d2c4e309f94636253918d0b5a16a48c8c56322e618828c6c4a71a9645528c2c5dd0bfd460630d917f82c2057c8b6c047011145ae2758508a2d317ec226516789c633bc2b15155894e1232893c57d09d2158a88ec577010608ea88ac34b06ba009a104c01b04110236025808ca223407c819855f20751c16382874ca21f075481c4ac5958a018a885d0591dce08648365109818e3742882c1bd0a05440e23f8dbca1f317c430550efa1ae188a85cc33f0b6716cc85bc6eb08193c2e2b6861c9d9f0e6c8634e819e2e3c2c09d8e9e9bff120420f4dfb8c3608ea078c5f701e137d624a8475195d37ae789813b1d2d37a617990dc9bcb06f46f1c4e309fd377e2a886009bb70e6c2464dd79bae042c1478f349baf387c0858f46852f17bc14b4dd187de11742074dcd873615a23b5c61b02c118f631e87788c87190c3b54dc78dd61da48654dc1894e123a38bc02b2526497c38b46418c82103a6dec5f30c1936e609e8ece9b6b012c04441b3836606d42e94db1894a36b635f871b099136ae037924a9b4f134c25f4da387b60c8c28d837286e3146c1b84d9d83f240e2112c225011136562f286229b23084c97a47738ee61d7a6c5c4e321c9361e1f8848e9b0b438c3004d8186ea009a280c4e30a0116ae2d582c298c331842b24d7d8b2e35e631f87668b5717cc2d54d779d52042c7484d738e16123a2d5c19b08fa0a6615d860c85270a4c2d582988edf0c3c3b74d69843235a26b7c04d01b135a603c865b233d35960b780af02451f2601d87c88cd7102c949866b0195358e1e980890ae20faa3b6c76d0c39358602a91b09abf13c46adc5f90ba508061338201233d355e0d18215040d35561ef851506d903fe05c80fe9aa715946a7c2e903fe0b4a6a5c6f70efa1c3c36d857f0ac6351e2d386209a870c5c0ab861c9a7f0bdc69ec27f05a534de24f808302c934c66988d37127e153455a4d378aa2152c49b4d31958224f42a78ab29a5b021c11d4d2b9a2e12ac3778d23a1ae188268fc459228d346627084fe9a2f0fbc22c840e9a271b1c3914d0f895648dc26487010ef934360868e809a17125420f40dd8bea182a06bc0dd0036035a683c57f0c45340e1a9842699ff17548998cfd8b7e187267cc50906721032679c5cd0a1133be27e8ced8e0a1cfa673cc9d0775338e89985c10a15338636a83ba99b7129c2644cd98de21c9427e85ad081933561f78ccd8de21032665c5d70c3933262fd8454998b17ec1584cbf86b232f61fc8422997712ac22f84c8996b0d642134cb18db615a2657c3f9084132ae1af850e99531cf4653c74b0b29159e2bf8566994b065418b4c9d8d921b9a64bc71b098d32561ac911c992313bc0134c8b894e1242643c7610c0532160c584ca99030ce427e4c7d89de13b40134c7982ca31de0bd84ca98e709cc18c4c6f80e231a603583b898c701c40378c5298c31d8c39f4c5d82f60c6262dd25918af1c3462ac7630c05314e2718568989b0fc42494c4b80ae1b7c8ed820323c2003c0ec4c4780e20f6c3714c438036071a61fc04b010d30f602681cc986f0db4619c12700c530c609f8078985b0c1c17a4c2b8bae0732611c031014a07e40314c1f860e492c04d82f4983b12640b24c1980620db40939292982b125c097801b010d2fd601f808697e702e40964b618aee0f521d2c30702d60e925a9c175051e03aa591c0b3029204b258dc311033514ae26b861c8a4b149429585d2962313d42e94b0ba2ce05540238233010e0374584c49b160f176430e4b05893a1872198c331065e174a562d17b03b12b0e1e88159010d2806119876c93e7493c10549dd83424a6c8bd81d692c34a4c491d25f00f52486026910a923f18cc8b8491b8b46187248bc56f0c39245616781710245243e23b83f922b523c618f836a91d3005c1b648e7a1720f8485b4759805602743ac48df81da43f400c48dd82b60f4404348d18dc6199c32386e100c600241b548a98baa1872450c5170b2644140ec484983b21a6435086930dc21b041a3836f08b6155a41ec43301e51f2620580ca8f2b445c0e347878c5200623c0c4290a260df23bfc2350c39073e0d681ce8eeb018c3b8d17b0c6d1dbe14482ba8edb0f4c04447658042073a3aec3550ae6449c284475b879e02223acc0790cb6081a195c32b004d1d560ac861c86530cac19485d28ea31c04263474783ce1d16050803504421ce23a0c0f9056b17ec15742ad855a) (ReplayFast.packedGroup 6 0x16145304f119e223c7c09d8eaea73b22f41728a54a6b74d6c1d5539ba22a14229ccc57b0b494e5e2a08600a28f12ac8a3539597fe11645ed5393867e44629c8c54f112d4e3e558854f12754e3624d83bf083e0fec1d8538b830e060443d453d8bee14f29c4c49b270f17648da5385819e009a9c1c4b10919212e42588eca70315fc2588a06978712ac5e1537f8bba31529bec0b301a54dee16e8a46a6f30b74526537794920b7452e53759ade4dce09a8162a6e31cfc3b18ddea6df1734299536d858a34529b5cac126822ab29b4c57f0b294d9e2f482ef0c4532c655a8cb115594d96011801f01b10cd619a83b0a6c7184466553618dee1df4310535f85c2230a983c4e90bca4c1a208c4110dd71bac395535da37a124a9adc335064e14229acc1b50352142a99cca7d26722a129abc8c905ca29829aac5452676328e6518778a36315148d853538bee14ca9a8c5cd0b8211329a7c35522d54d3623284a7265a4d2e35f8c96a69302e4097534785de28e29a2c33922d54d0e46782e514cd4d068c68aa2996332c4996533f8ec218128e3d1c707614cf6174811905a94cd62759334a67717942c08620a6732a1c8c68a7ea66f337c2cb81e70a3d2ed65da8bbaa66b17c42994bb58b022ed2999c57f0b0a2eda998c4a709562e32997c57f25b54cb61f89154a657009c14393298802174a993c3f1189a44d4206532589622f3a664c40101ea3322991ccd90ec14c8625386b2a63f01440e6531d85ca231298dc7090e31222e063888aa633007c0e64cb189c632c43875317a2a6104a98aca4305ba295a88fd11f0c094c1e983856aa6271dcc301456b89d216142b553118afe152c503530f89561322511c57f14454c3646682e514c94c2e91b8a92a61307142874ca38ec60472647cc9b191e187c65153078e221cfa981c5811b294c0646282e514b933b667684fea5ff177487252fd8ec217fa425c18310954bee52f92f985ca231a97bc8bf25eb0b9452b52f191960b9453152ef83161f6a976c24d0b494bae1c28536a5d30b0418b52e794a20b8446652e58166036a971c45f10a94b8652482e111894b7645f82e114854b6e2c28ab8a5b3066418c52d794960b844635285a5a64a1296ac46508b22a5a969c2e505ba22e2968c2dd12514b3e15e8d96a59b293c95fc2e111954a1645d82e1147d1ce60508738a36f15048db52358bca48d2887c549221d34ae2f38d2a914307bc4504895814a225292ec5cf05a9496e056925a80fb00d403e51cd80ae49728c6c57f231946be0b991cc9bff17648d7437187be0dc260ac499182930c60198c3099d3029c942473180561cc214dc4951bfd06be0d7829a99bf14fc68c4cdd85de4512668c0b901ed333e036807119be443466e806f19a20924667824d19d2171c2df92be91bb011c46e52c78a3618e2962c5d105b14b0e00f83aea57f146c29e87aaa57b095c18c4c698ace1d0c37283b88f4f09fc157479d80e201ac95e879d0f4e1c3c36a83b88f4f1e9495f87a718d21e7c240806d00e2124c24883ed07ea128c68592950f464b061bf844f22d2462295ed2bf07c61e9a634c06d00e2313438786db257a01b40388c4d0e1e1b5463452bf8f4a01b403892bf0e1e322a95fc6d50db631bc95ec79d0ae64ae63d48c630f5d4ade62b90c6a56b11dc20f52b3883e4ac62e19132a55f150c0de8d18a55b150c0de86a383fa346439286a2a557008400d81cc85370a6c0f252a7834e0792952c59b254735e4302529f814a18e294ec5d1056516ae18785aa986f0c7c1b74639986e18e294dc1a503bd4a6602680daa52f425c84f855f20b13ed619f85009d8b0b9c4e64db99d8a36e47da5295892a1082459c5f909d614ca456c04101a922ae45588b3067e22b2946c5d30652497e2798026940f177450386209fe33fc40f6925ea517225c45381bd118d488e24c9222a513007c19391d0a507160431187790d7a1c1c14a85af0a3d4a0622e846108c62eaa8dbc5df09c246dc300527f8a36076293ec49f02c9499e24d842488ab16ec2da8454a4cb052c04346458c8a1882910c1a12441498e26884b88d5f467c3578daa9d8b04fc09c8ec48d971c04365526182ee10cc076525f83d23ff292ec06f034a18b292dc033027a032a48bc497122d495e1da807aa4ab1424929c5cd0849493e24d83f9084949266bc8594a48f0a3c38f523f8bee115203ec22100f948ee3b38604a47306840eb52358b021472919c58105de3652917c5d10b8a1152916c5e10c0548a60d281d093bb07a44ee46b38ee60472342c6850d65488e2b8861ca443079c0e84fb38bfe18d631a875e9d9b10a425f4ec189d6142a739c5cd0b82114a29dce731cc514de29d85c10a6d38de82b821920d1384e7098fb3027a3b32709c13f02723b02702c5dd0c410e8619183a09c07380c70a8e010276384a701ce031c0a04f471b4e03827e04e4701521b8e02132261bc017000e30da90cc56d0a11485e0189293242b0d14909c6930c91484627084fca41b09cc18d520b8bea0ae430552098aea1872812c4311ec5306618f8c189fe33fc40f99024a40f079c0f48e6ea4074a5c13451ff85d20ada8fecf6b1ca2041c7e051f983da044479151f79c5a041470d4fc79eea041c7e351ef82223bf28f6c10b1ec547ae73c81091c5d47a60808e2ea16742cc083810d1e01))))) (q (q (q (ReplayFast.packedGroup 6 0x4f62962cc55284651e49629307a8ca4bcea2393c2a58b1c8408c8dc10e1a1bcc92193c306720e6ca0193eca2bb315453f83f1155229bc1cd93df293a51a4555857f293e4bcc9dd92c505d212f48ae52c595520b5c16a8249049a09dc2e28535260e2a9a8aec5dd15524fe43118aa70ef2457496252f39552046409594630e1e1bdc6a586db0efa128c9d494270ace2a9c17481ff0bee0de416985d125e5527e55493a71a7e04640ff9463237a159aa4ecaa914de526c08c94630e1e1b5436d93a9154e5256a4a9402a93715b4390943b050a0a1c88a548d8bee5232a42d3a705ee521469f549984a24d4aa4bc467102d525619c83b6a33f068c31886ab233d524e275850ca7a30de49a9530787e24f440ff9306a58b4eec1bc85f70a72113412492c4a92315b4760548f8ada1442a46c3790a71522e36a86f4a2eb048c8ba8018a243448430154898112058aa43c3f121bd52160a6948384820c626adc5d709d6356aa40c39b269937061f88dc098c33184300547f8bd2188aa3ec25d286d51ee14282d2a50717a4941444fa312113aa3cc9bd05c6295aa3bc54927e52bc691b914515e151d69ac9456a8e7514c1694c5586b23152a38c56d0bae184476085f7035a515aa37c4a7153d4c6e1cd931aa88b1294a2284c707361c7437f92b2a8db0b8c4da52b3952620b451c92b328d70fd489553c3a78626eaa17c4e90afa15929b1c5e30bc228ba98dc4c7263612429a0c9bf05c62962959ca9f094a2a4a62acc55093a4aca63cc4ab094e2a2a62ac49d288231e4068942f18a94c2e54a8a7715423b3c55e4c55a6c6508c63c946926d64e0462a934105d24c2c2a88933125a511c49d534181a20b4c9c2934098ab2a5453b8aa1157a179c1cd8c54a8d32a645468a6f15522aaca16c39b285950be2e78285285d519e49582e312254e0686a882708c62a32985d36b270246143af90d72616288c91b8a94a8cb272c1718a64a68349b428650d588d6117c4114c79893a10942e8872102324d8c24e8427084a17341f684572846143463c94652682115c8c290d50aa224ec499892d0d1a24c2a32ca99151a29bc5548aab28c60e6c2588d4a98f31d843b486bf0e02518ca1f8c78a8c72a6453790df1551435654a90d5105d4d065608abf154629e41cd9340a8c315442a48ab8a6d72afc5518a7907364daa9c0ca99151a2aa455693811555517e2bf8a06a8bb1afca2e82e314c6295486f8a5aa8bb27244dd90df1381516ea2982d4a8b3205c2308a0aa8af514c013945582561c82a29c285050e009aa28c0e7289f0e6c7cf544d8336057a346c39b28890f561d883d48197032c346818e9e17175c785544b8afe3812a24c5d70c220a1427785d2a56b0fe424e92b4a88f0e6c8c652b3890a4acaa22c4a52696431a946c5f72519365627485851aa636529ebc5a905d2159424781ff27ad510e255845f0ea23812a20c3f9256950fe0248088968f12ac5a3543d8ada22a220ac5c3082a44ca8ddc2f704fe46ea9c2c49d0b9a13bc2769385084950ee9dd8508a87312c470254379afa0472a1ac3f908f2107aa19c5810a8a16529b1c49d0ada4d8aa18c2510a7150be0e3850ca69f15cc9a7542d87ea12c46a5848ca49315fc924811ca85718fc2ca44938232124a9c1c3f5270550a62fa827f05a60b54124812b2375509e2bf85630b4e188aa12c17b02bd451e22c9146a847175c308857321d14a363088027050a4a32a10c4ab22a1507e38686ff2255507637f870c98ab31549fd541b8ade22a29d2d3a51195502630894089787129c5e1541985de48daa0bc2430b4950568958830a7c34f8453354138bf213cc2e954118962129c5ea540f84920b4a677c4e327521504677540d8ae246d2a05c56f2711502613f8dfea2bb1d8c8ae4bcd89622f32762cec5119d501e19c8d84a80b438c2ff54038ada45aaa00c1bd12694ffe13f82fd05a54ff639f87070a3d4fee253870d0ef2322c99ed33d229d4fe62c293a922e636529fbca7d14fe2a0c25393aea7eb44848c253b784fe0b6a9b7d36f089936166c291a4a56f117c95b53afa75245cc9f450b7a76e2722395d0b70e554e869d093ae8dbf1a9c36f53f394c20b8c4e353db8c2243a29e8c3f109d216142f293a927a21cfc3bb871127b6188a9e8c4e907e21afc39e8757189a4f442b553f183fe0b629f7c2e91a794fb69ee93df265a129c9a686f715764fae3be93e8a7bf4f7c52e53e98b0a17943104c878eae321a9f3c33f19b14f961f884e30bba4cb4253870d0e1e1bdc38886db0efa09dc6298d4f229d4f8e0de90e4a7c30b8c4e653df85c6270a9eeca5b05c627029edc2e904ee0b4a9ecc70926594f460ff93d0a7af046416b53d58b6a16e429953d387ca0eb29e8c11904ee0b629e7c9bd05ce22fa9e6c1ff18a54f2e34f86dea79309fc69f82f70bea0ae49e3c249055d4f1617388b6a7870b8c52a53c1895618829dfc2e7118d1b1e363875ea41f13842ef920e9923119455343638a22142c1b18c90a77b06f449753bb8b9e1c829dcc5f322654ede1718a62a76b0b8c4e253b381ce1be433f8114a76317dc1bc844ca75f229c17188baa75b121c89953978bbe4e5a8e2c33323894eae22d846517994ea627485850ac54e8617293a0a74f09fc17b82d4a74b0b9c4e453a385c627229d0c2e713714e7e02480869e3f) (q (ReplayFast.packedGroup 6 0x52849e484a715264acc41686ff08c2528e38e84c6a9432bac25d829900ea184424f941b279203f4a148611093e506c9ee5429a85215fca35c9cb037a24f2a14d45d094e18843bb87790e7a1bfca4d821b137e26d4a3588028ecb01343b253dd894e4f24a2e811b1eda4d849008a951476039c41752018afe153431092011bc54d863f6892701ce24c2575c2992792184463c8a9f15d62a8466f9361138219dc54e93e90eee1c949578932a6c34d8437e86f1151629f453693d788b24e4a66fc49f28352bae63c93c90afe2bac3bb87790e4a1cf437f949b26c2270410d867719be2a72575d35515d54d8663c8a8b14fa28c489c88249a8f351c2b24299a8460a649ee913726c24f0c25382e3216e4d041cd93af218e271c37b86bf0cca1df438d8457246e0c14264536194aa354e85b934109c60e6c2f383f5218e1c3438786f70e221b6c3be82770ad2353c91b4ced818a04525e3c5a9091d0a6603a941f093e1844a0d829914ca184424f941b05c6272a14ccd531392354ca148ced05324f5c27184a726c2200c4da818b08ce09fc26487210e3604645e353d7921e26f2313c4a709c615fc31393d70c4150a64e08d5385c633b25a3c263168d33b64dc8a630532296c2538ced09c615fc9b08a2904fe354c10f854d28cd4d861f884a70bd24d543bb86bf0eae370413b943a99db243c52b421f89c6165c10b821f19da526a5e3c6bf1b0d2d1e2a6859695ef040c7c2429985320464308849f28362d1ca3282e3012a2704a5089be95d72bdc5e38aeb0afe50a4174862695ef179c91b862105d215fca148af6968f29945a38a5b268242dc2f392590afe4d82a50c5e724b21bdc3be8cdd246e1884174857f28522762a4fc5e70afe348e69184c8a93b129c2558bc8812b129c04a545d8bce17a451742998e42171413f828705312d1e2538b4685330a64242945ca937138c2b25469837a1fb2956c1d52559517e27485ed0afa147e0ea851ea8bb127c90f930aa83b507421b5445a37a158aa1ed4251b0d508e03a941fa76a297a9e6c39b067e490c99386f502321b6c9e682d8a2070aec88153f98e121c8a198c33106f94f6625e8450a6e328cc546882701ce12c47cf4ce199c21c3a985c15f02c24bce02380d8a1b7142402881c69fd744ac4014fc9a25620727bbd0db0c05316e2f08c5a9e97177c9b8912699f3154413192a498ab02f407d4c319f92131a3cac3770a651cd6a0e90c680eb01d42fe8cf882a315142c0947c80eb01d4554942300ea33e454f8c5514ea2a1485b93c9226e20b45498467288901d603a8a99284601d467c8c5514fa0544550856d293644dc08c8a8b097631e422c83ef0aa61bc4a2e840d27920ce451880ff104a24cca01851101ce4a9c54e81d51eed154e38d93f882a315fc9ee93c9226e28c44128c790bd2119c7f54075a84601d20a6c5970e96509c3a4407580ea33e4537839b27be4f2489b8a33104e2a34a3484bb0962039c1d6814d0f2901d6a118cf925e6315489b84bb18f201d425d93c9267229a453d8a2d10420eb43ca839b01ce053607f8f9e80eb31e49e4861107e24f6498583ad287a1e540a98119029a054407f8dc10e1a1bdc37f877d27d201d4515881f225629aa03ac4f7026e0e6c61890bb1de23f947a58f9f0aa601d408080ab0e6a1d3c06453d9a31a0e6c515881f14d64d54920912aa61720bc54a8a3b283e4c2a979d42319f23154a3c945f0b8a173c97994652266486422b833927b1517ea2f8459226e4d02a2fc4a727b2517c19c877727d24bcc9f9940328c9526612e859aa92b0ffc2e954858aa2097495254758afe50daa38c551286d518e08c9486a8bf1afc6e0943b82321c82a13c73d21ae365299cca6914fa2a141cd933898630fc490584a7231a4cb49d7870d0dfe30c44ed881522562822618d4230bfa13dc30883ad287a1e5485d815302a205342a98ef11e963f9439a809f240a30c2a12c70d0de6490a9fcc4ab098d4fde255933a8ea71c043a953ed87ea129489553eb8672490a9e8c249053e0b4a9ddc6f727d54dae1ae850c8f2b4eec2b6943b0a1601443ca4d538e961d2439e90d70c42189c2d38d52a6ab15fc2f48620a60f15fc12f943699f3315467c8a7d15322a8c9ee8465153e4c1c550857f28862a2c8d88a9d269713ac2fb8379293214e28d8d4331af246c2983c465153e175c2b691b5290a28c49838a9d28060ce41ae834b28ea514c16982e921961d843af86f121ae103491b83ed28e22a2a983c5dd0b0a13a449986030a920754962c7670dae147a67cccf9157e508c53c839b155a3154544936b094e4cb49d7870f15761b54a4a515d85c628a26e3c4eb27a133e6a118c5522ba4b14983934b1b8e520423283f114ee129c2bf945f1c0a15143bb877d14e61bc435f870109d6103c67c8dc10992031430d81192849371e2eb856d236a5214a408dc68f0f09ec3c380c89b8f1194515949b094e04646e38dc124861bdc19c877d28064fa4539534b98aa29a41cd84a727ee4ce4a01856d29360d741a5811928a651d464582d30dee0ba43be914ea60f2a14a3783f108ca4c1c55e84c726aa1c6c55b86f10d7e13ac207924319f2370406283390c360464286943f02c54c1e232949b02324d2c6e052c5a84631548ae90b728f2119496285cf27b20ce490c9306a7b3490c9e186ef0736) (ReplayFast.packedGroup 6 0xa6455a401980322aa407486290ba212741a084570842139e068841f050a0d24a2b44e58a9649221a0c34100321bcc4e143418532006455640e981d20064314827f138628cc2f19400803318a414382850ba20d0424e8d45003218a413f829900ea2afc4e4946f05c6298c8ae92e886830064074834108ca2a121a0c62901d200642ee827700ea04dc16387af0f5a2a1454f946f07e24e3c8c287610ebe1bc435f875719b2435c2078dc109ca139c1a0914f015a05c48ba40198032354c3148287050a174424e84771959354e8c891c708ca354c4de51c7a32218a42de8277238e27044de84a727ca4c441cd92b6a38f138c2ee869b126624bc1f88c869fd702b49384d538bba4a326a2c457195b108420f80d115d70d2401340198c52006463c827f23224d8c14c90d5238d00668c8862904fe00644e089bf08be351200cc019232218a413f90e31fd632b200cd1910c5209fc14c813715d631e4a3c931128ca00648718d5307ca4f0a248c563237a12428c8c62905322a8c13f8a3d26aa03a424e84e3094e17a44878a7907364ebc55d91910af6189c14382850b9e1714068802706f614ca9aac2990c5209dc13f84e3147a2a5c2f78aa3094a0fd43ab86fd2829497e2fb85d309e313c492f51ff8df6435c1fa84b1086e189406f91fe8c5318a49aa8aa88de7177437953558c52270c9aa85dd28030cf449a53e388d21fe29eec4b114054eee25892d4a6ff0d3421253558c520a64556533d8bce039c66e9241a48210da8ddc54b1946512a677c46b08be203262dd2d50c0518a631491bb08d620b462d8629237611ac232845728aa33bc86a528d867a24ba10dc57f043533be41085d9093a0fe4657890f083e034440f833906920e6c677928d10554c4e1f892d4a5d34e3c8c252d58ec21d7c35f90d7267a123a95bc9cb0ade26ea91dc4a70bba471e8ae8602a377316c8b986288d3706f434d5173894e1774890433d89c60cf28aec75f0ed2435c380914f09920ba40bd92e8a02f1bc42a94feb88be4d0210fcfc905d20b5408c821e9f9317749894d87a79a0f9452a4d7382321c326a2c9bf136a12941fa90cb0ebe1bec7f54cada2ba17649b182e314b212941fa92b707364f0c2b78a650a9617fc3af86fb1f91315e62b84fe98b718a44e08a9f104a11ac49981bd0a9e1ed2578d23726fe1de2575c45f25aa29ea388c45f08ca27d2314c29900ea184407485d90e222bc431485fb023612f48e384a7157e273449f81bd15d6316c80b4629894e2afc51e85e90e42046431481ff05a60ba431287770d7e322c1cd890f14f118a655f84e3147a129c3148cad15821d0ca0586f714f232c61cd8c8a95e31c4414c94551b0e2bc469f93a7049204648dd85f9094e2afc54b8abb27764962578c71101d20a645788119094e2a5c6b9925905d21c3c16986db03fe32b2578c4a705aa0b6417481ff15e21ddc39e8cad957e28f427185690c52316e1cd8ac1281629e2388c29915451c3622f8c5a8c4f11dc657453d87364fea19ec54f27c50a36129824f0a6d03a619e8299155a503c074827f0b7a09dc14c8abf147a138c2f48aa307e2129c388870d0e7e1de4246862707362b042b78a7881d3361ca078299157e0a6403a84e301d24e9c08c8d3f03fe2a8c6588dc107361c3c53c86db0aca15fc1f28ac081d3138c14c8075026e28f455185e907e2129c8b981191b8203a4385870d0e1e1bdc17487110db61df4169828b051a36549aa862103fe092455d8ac10af632c41cd8a790ade16e46568d45089214f28b9c4a709c60b640ff8cb10c520e6c56083e514f1361e14c8d8713992bae2bf8aea8f230ffc6af470b894e370438591448c5315fc9aa91730ac90cf614c80751569006623289c113921e4c3c889b9136a0fc427185e321961d843b486f10eae1c04921840f04f609f419e8341003218a464280c88437152c10d50e385c6296a6c3c2e30532299a62bc6d12475087e62b8d868437087c3a587250e7a378c10d949a8f6b438c30247878a82153c4cd46f3926a500434dc54f27f103a654b8aa30f6e1ed455f8a3d25aa0fbc252925909c617bc9ee943d0d361c3419e834101d21bcc38887871a2d503e14c8a888c6b18d486553f98bfe438e8718de2a7bf11a422d88668adf15bc9ed53dd8bde039c252869a8a034fe428053c983fe15a29b8c3f50d375074247429980ea0a6434d8aa4a40343bc3a4469b8532480455444b78cde1a6c25b5201a26e48029b0c27f281e1e9a900c29926c212ec9ee8a9924024f4c9e48a6f073652849b85201a79248029eed36127920a64308849f2836480654c89c3151a2aac90084b10afe086c9ee93dea4032a34555945d0962480449a4d738bce0fd42588d730c494e0e1cd9382a7bf28cc9aa8aaaa7bb45cca4d536185324f7a959c11902bd2bae0de854d1bc61c1410f4299a26e0a62376c479195d0a6614c807515d62f0c54d93c90c222a3c5588a3510520fd489586fd0dda1afc3be915526aa0e6c5598cdf14e12bae14c807509762bac9599361279252842538a93139228e441680e7023624ec0de8f6ca6c34f24a5084a727ba50a49e99361037a26fc4dd89b528a2200a9b0c92d26c2513a9eed3c92942129c9ee93d30236405ca5294a7873629aaa52cf6d202e0e6c51580e7103d528607f80fb050e1c82959caeb0532))) (q (ReplayFast.packedGroup 6 0x2d860418b60995715cc655407d814201f2a0ec57528394a2605880f886670ccc9444dd78206375a60fc16b183d47e60f491f8807300e418f84fb08160d1a39dc51b0e7649faa50c169266152567fc8018a8b3120426e545787ea047c24754559e8239e40818f888ee71dcc8c2545184da08fa8a2c4a72289513e07a82b2a37b39c48de543d8b861714061543b89da0d44284465981421962a14c24500cd50962e785c1056114b629685d2983b065460e483385da20caa11c5f90a71507627781c30a1550460b28161016635ba5f6c28302692f2ea088bcb17d9506e1d68066a82b13bc76e540f804e04aca2d433787fe0cdaa00c5fb29294f96a12932ca79b0a9c2e9532992660e6c49651e985ba26da859d459143541568598e3d23d238727fcc61114153b7e2fb93289dbb15b42854ed39da6415476f821d1ffd3b4e769821504423b72769ced304323fe29dec2e921b94dd60288508a1b70e7c9ba5049835208420d5c5cf0356436a621c02118853a1e8248e8703da41d29d7c709191533ae6758160a7470c9c013524d8bba49329c7c2df13814d561d784ed064e143a9a6d2b71e3638840838f02a66302ac076531184e608fa974c46510714ade7208e33021a3d7a720c10102063902946d3a705814836160920c840f157c10352718762019a91dc3330755479607c82b2a0c7172430e4ae19d12418c83b889520951d063a082ac959f17e473885d292b72b3c570494d805a4a4a4a1c2df12b525064a68941128539ae7358e4d23ca3fba5a2cb4505da2c828ffc2b3238f02f42e951bd8bf64ca2738c2811ce11d6e025875aa0530a742e94f77888610ec2e94e6ba37a39aa738c283004d3986738902903f23982738c1ef03e239c24a6c2ef05e62532589c5dd1eed19162ee864495c32c4c1798ae0979712ac5e54b9ba6622e6a56fcadf0b0a2b7278fcf1f14c546f60f981e71cb5464687a90af8bea0aea423d0af0a32412a422c845108d45d673e906d03da40e28aec5fb08020a0c2e9514f893a432401380cf084144a6968892aa23745a42fd90c78ba20aba85cc8250962208a7d9c26312692e6e5c784b1173539ae81191e51cd5361e02780d89aa7299c16e8a52959f0bbc1768ace9a9f12644544d47816a02dc2e94be397c6408c0f88e6a96c3127c5b04cad858a0aba651c1d52235321e176930297c707bc0fc8e5a8e170bbc3854be199463812505c4990c39211e5058b44908b211422d884508d2211a42bc85708b611a44324ba3995a341a42fc85f08b611a44364b8d88c62182422cb4108c6211242bc85708c62e325a8cbbf112611745f14a0b96a21174428480d9416116c234880c941727d4231880a90bf2e54231885e87870f0c30e481793fe282c22e8816971312645c4434181ee114a10dc341043617645d145b383fe16ca5e4c5f5226528562e1841e8a03140486f45b3872a15a22b0c2c5056513962f391fe8437086c1a0c3e90031086e10d85610bba2af42a585ff0ec22a140da8cd9067e29d213bc4b117c1086e00c83e900320d0410d82770ac213940ca85b307e2138c2ee8c868c6b0fc41f78bc8843700641f48341003206542b084e5043618d49e683e31375086e2728019032a16cc9e6821b13fb0f8c53b45b38b662a82272ca1509ca27f262ec019032a34fc17b9482942b086c5434635942a16ce2a58a2317ee0ba495e4341a16e51e41a0827f0b7a09dc2b086350ade138c62e93c3067e0b8c4e089b507e2178c2d94c5d94b628a452a83f10bc642e231ad479068209fc13b856118ba138c17189c1136a0fc42f186349a8b039c7c44c5da8f20d0413f82770ac2296c1f884e314ca28a42a585e31f650d0685b8c5d28f235144e093cd068226ea6a2c2e318ba51e46c38a5a994f0de423d839298bb51942b08c5d194e4e8a656cd4f2935329e2a58a2306062fda62eca63043626e262dc5f90a692fde2bf8d7d23092f861fa9128977b0ce48db456180320fa42b085bd1747006424c8611036a2e22379c2bb0c1515862b09137157e15840da913718b61bca5c4c5790c391bce2b081b5226e006424c8611177a2db45d1839b08f60fa42bc83ad1bc21872377c725194d11f62f9847d226515860da85610de6316c5f08b8917ee0fbc19f84b1081a1bbc384943b091d316e53c93cd15451bce0da8a890ac3006424c861111520fa42bc455da77a26f2273c5f527590d061f380188533179c9208620843f17c49d641b587c60062074c49d084101d68de90de803300640748075154903a603a8019156206d42e8821f0aba1274074845709ce32ba074c075068206d413f80e900320a622aec075036a09dc07480190f5e2a6c54084a707e2157210fc075036a09dc07480190de62a6c54785dd1786180c1fa87610ebe1afc39e875721ae087c863455d8bba180c9a687610ebe1cf43ab90d7043f15842ae8d46836b01d410f8341093a03a400c8611195a0bdc69f8c5b07f237fc0da824118ba115c20f834906b6515a62eca9b0bba129c30187690e0231742644cad80ea03a400c8cad00ea0064074834105332a6c14c923a98b701d407480190de62a6c54785e1094a0fd462d46f388be1bca10fc0e9003201d43d78a9b094e177410f8a80995b11ac41447af88ca2a023d6c46b10b51bce23588688c53117c5c843418032508a074c0750032) (q (ReplayFast.packedGroup 6 0x4692aa0c0ab02ee03b2a9ec2430a6954ee05580ee83b706840f481daaa4b08341694bb985ca23025d6c935154a06f44e1455da3321c0a204cbb90812043c684840917722eb4234846b0222043c06285d70bb2185ca92917721ee54f4a9a953b2372065ca2885d90ab954fe0de89bcaa6b176453f5525881204445dc8c48975b044408785d50bb25494a9a8bad151154f687b8d26aa6b0314a9d5525aa6a5492a9dc5d52a760b146cf553b832a30748bb8c20881310242ea883088132ee422b85d91042208c20584092a76209425185bd023a1acc3b092d50d7e206c165848eaa7716d42dd952b089954e609394c8aa6f065426e478b8f1613f2a9ac5d508d2031c46755338c8e017aa98c12700c90f1e1e38366aa5f0e4ca96c3cf187d54ae1bf8dc8a19f05d49984bad8baa119c55647ad8bae1eb42348bad07d2433c44288878a8a221a5d6c46908ca32442a0887a8f5b175c2ec8bad07d254a42a087ad174954a65d3846b10b954962ea85d91511433e5d6854b0a82433a440c46508d22202867c46911192eb62eb85d9219e15142a58baca19f175c2ec8bb10a822eda5dccbb92a4a54a486755258baa1764a928b98aa53175c2ea8a970a9e21a62348868a19f17542ec87f512e611a44c64bb98bae2ee4867952908d21fec2a58541100254ac3fe5529a19e175449f50cf8bae175486785430a9e54a4698952b8b6a16e4a9555298baa2aeaa93c58d0b49433e2eb85d5156a15248678bb908d215242eb83791109433e2da85b9219e175c2ea85d929ce0fa44d14bb98bae16e42da85d50bb254b45dc8bb30a9215445d695272a522ec25dcc5b90b6a17542ec85430a9e15345dc952b177d54b62eb85b90b6a17542ec89791302152c2a0897f12f654ae1bc95298b1a14caa93c5d70bb20de45d655258bae17645c8854f12e5531601d94c4a6bb17e415b449189220e6c87385ad26b912461cd84908a3f17b428f541784a2505aa91d0391f1a0a3c8424c6189d215f42a28c60aa4315f42ca551f816604baa8ec2570da12c162ec8b04aa37336497e54bb841e0b628dec575047d40ae2ba850aa007126c1af841e9feb46f4013464385e6178c2a48e550c86047272ac1d5297514ee7fa853b1ca93fd67fa81ed03d2400a7facff503e640aa342c0a5034600bc10a81f304ce1a140df551980a602943375517860e1d1261ec1a7187954562538e04a24717842529122a4830fbc2f392370956116492040cb815605a40655513893204baa6cc49d29b1544601f8088aa1f49c41938066aa1b17746c24df59bea125423a950b809e107a6edc3f51bb5431e2bf8564980b178c6ef49ada18e26b460254a18ae614428b6c3c522d94b1e24e8424a42b14fc2c085e52249431e09f8c049d7b04fc09c8ebca0ff41fc28c902c911f2f74447845d17712c3e2e190c695bb2c3c1798adc9ff70f7c9634fb18862528278cc03106420ed490a8f0f813a018a5e3c709201e41b40f390388e131c240fa81eb20451c267fd81ef1fdd188625390d70e122f1c3104f0d8936109a784c483226535e66bc8ea49813302474c4ebf9d523c3c09d8f1a9af33c6409d8f0c98133c2409d8f148e773a8c74c8ea507be068418f873a980b3b2c09c8ebe935b04f47d849a3934630144d389b30a7e26b24d5c1bd156926966bc859a934730244d589a50a8a268aa84ca35037a26d24d5c5410a9626aa604c5490a9e15446014c05aa1230242a38c04aa13150c2a68c0eaa0f07b476c550583f24a828f5c02f25253e268f58113020e3e22a81d5030226041c7c25503aa0a38b2a61d5030226530aa82c1091cdd540e72881091c51540601080d2a9ff00ac03c40af815e03b2a7ec495160d04960578124831b05a4083818ca9f7463c25954f983e2146431c54f7886211b2a7ac32307ae0db2a79c02b252553c61208d3f0581241e35c8ce88403068c10a820091df15d428447e7920e1f9c0c588eea9df209c2558822a9db236444e81d5120d53ae05c80f8a9d3010406c54e797f22eb42328c04a9cb0cb41be46c18a2e474c35086c10aa90046008801703a11b7e36f858aa9c70f8426354e18ae208e22c1c583095a1882a6fc0b101f55376052920300c5525e2f9847922652bc622f8af09437177c2c28620901753744078465101527fe4ff949714355376235846913f1205e4068816a9b716042a28de88e0b165438284fca95b4374a1b82e929595366864841ea9af1b5c3bd54d58802114aa59c52f07251b4627186d10db652cc27f54d38afe4ef418c8257286d32a66548562a9a30f141f5548b88b20edca45911899ab116c66a50918a36145c84854cf841a0062a66c14f025d4aa602992a8854b06bc1be8331004a0a940f254cb87ba23c2a64c3d706460daa4b0c3b512c1531e96180868cd700b4335483d82ee20f2a62c31f08160d0aa61c1071ed553060528062a97f0d642ba916aa97b1934949463d8bce18f491b54bb84f20a5221ac3ef08690636051818d1207240c94954b986b24862a5bc4a7262535e66bc8600a96b040c0808e448c8319042ff54b3a93606e40ff8238a9632b0c3bf54af8ae209cc2d24cd5a29633543b054ad84ae0c5299bc4e10eee1de43bd87250e0e18fc99b54ab8bbe377ca19c7670c7e50ca929c57524a6143aa3ec55128f952a62b694a586b245aaa50c1012941) (ReplayFast.packedGroup 6 0x3ab475385930abe162a34cc05d1d2205d4054802300420df421485aba44e14b614481e4888b094475783db2ab50b6e341864b06fe0e1c7518e0104d3308c756405d8152008c05c8e9300da562402e8eaf048e094c12682511d3a3a8474d8e992ae60b3c02b826905b63a948ef8eab07623a9c8d783d9232d0b6e02e8eaf04a23a6416d824d1d36069400d82471d3a1114ab181d8888b07b473342db80ba3abc1288e9900ae02e474982471d3a55ccac4806d004646fcac191e084d3017475782511d32093474d82471d3a55cc1298ea101723a4c05e80bb18a2313c28985251d4a3ab40f7958480bb09a474e824104863a6c74c852d0d32017428991f12a9e55d4700405d8a5a1a641348e9d04863a6402b80b91d26091475082411d360b3c0d280bb05b6562403685ab24d61114752851b24fe553c700805d108111161348e9d0172091475080bb00460df42228ac58c3e3aaa296c0b91d2609a474e82451d42090474d82cf04863a640d2802323ea082c2af958084d302f405d80230042314462782691d3214b4752852906fa03d40f2452d84d23a64ab986331c021b0474f80b91d2602ec05e8021054614b40f246c183f23ab2134d5612ae609a475583e10d8255c23c7d5730a364884aa646c1ab1215565628eac84d355cc00d80210f1e0f7c2d58ea50a260dfc1c38ea31c023ab42c98c230d82193c35c869f04d236442aa478faae655c4ac4805701723a4c03691e100461e3caaf8ea48f1f11241be85130f1d562605c8e93013205c475082530e7609141278eaf1c023a7474c81ed2b0f2284756558582e2008c914958387ae56061d88ea6a3bf11241be45ab817602e41f083df07b63aac7528ea7088a5392298c3df07b6556c75245298a5214c42e9452d989e31442938eaf07be144c03685ab23bd149e293852caad710cc28d956aaaff07b4a6053cd850602f49e6557d8146044c949557b8d42468c370864706da0024032557984064a6aabbd2871d4555d60f88eac958b07c45625573814a55c639d8e00aadf0f7caacc3851d49554e1248e9aa797164c1354e9786fe3a8a450c24b049e091474d8e991d3a01bc0d29553014a22840e84e6780d2380239dce67070e3a9439d8ead071a3a8c18f90f704a2090c75793cb1d39399e39d8ead21ee3a5c0fa884984863a7239dce991d5a212475790f700d23a5c02281eb070e1cea360ce971cce1b02424ce99048e3a74aac8ead03de0e44754838d1d460c7c28c806921ee00a474b8e67034221229e5c5932795554e28b9552801f092474d806f04863a741288eaf00aa1b8c345800ea0a3164c756400f8c3e3aac25f84c309aa134474a8ea9060e04240c9400d82ea0154147800d23c2489c8df801303bd0036006800f20a14aee214851306f23a9402c92baaadb090c1228e991d420694147956b83be460c8e551c78176471a8bdd17b00c555a60b586e2aacf01bc8f05565a2f60772ab1c5191d594f2e28a8e671aaa4f2c2aa522980de48a2ab0c1ef1d59557e28d83df23b646fc1b6801724fd55768758ea29143023c450555ba21a3a9aaacc3871d492286aac85930a2e07bc45081d9237e1ad4171826aaab3069472cc24b1d352b1628b8e590006003c562555786f20642aaac1751d221124a754df99d2235dc6fc527da4fa4d222d5c5ab1d3d554e1298eae8b57554c74a80f7017203f474981710b563a82aa9c16719a23a4aaa8c0a901ed553e75681eb2a9b43dc74b4e818a360c7c1ef8372964f08bc3ad4b2188d211ac5d24b0d9642119c5934add85be0b8c51f49ad935a3a024a7c2ed129d2b1e5638adb05e62c32563c2ef05da2b1a564cadd05de0bb45644ef99fb638f40858f5a9d6b042c08881131df13ac6758821d042a3ad2758ceb104323d9a4ffc80b13fd552e7388cc4aa6b17ec22855079006229c06389bca6db0fd478952cf863e35528bacdfd1bb2146c6a44f3f88621022783c05106cd1c5e04e87169dc3011c06d43c78096175c2ec8327078d3b562ea936c9cb307c43c74e4d8baa4b3a6a6c4090baa17646a6845908be2a226a6c5d51c9a54d25eec45b130d26265ee854f131134ee69d85170a32377269dcd4d0a2a34ea726c45b1559392e1628cc49c8f175415e8d9e9c1f00541b54e0d97c6403c81c81e91cf92f8e5f181f103d639325f1cfef03ee396a4b1c96317c638340f78e0897c707c40fc8ed492c73b84a838e0e906b2f8c8ba4833906620d244ec1eb03e2395a3ebc7d7113a062c0c1889a913b258c0c0889c8faf1fe43f781870fad38de79f8e371c4a07b479c4e379e0e07bc70c453b8a76396471b8e470a76396471b8e4a9cb314ec0fa81f703d63962723c1ef1c8d511602780b101b143a61bf8508881f0fbc22d840e9d7f0fc4063840e9b7336e475f4cf386b233cc14d4fed86b2510265ac495090232d27d6c33928813c4e1cd944509193c1e0f881f91e5d3b8e2bb90e89d9317142e785328e7300ac39c4deb9bd63c1a763cec71f5a04f47894e3783e207e40fb8fec9c2704f47644e0b9c6e3b8a6bcce131af1381e705954b1c0e0854706554b843208747254e679d2e13ec7514e498276063a705ce0b1c92088473343638ae60d8a681c4851a0551f62bf947caa9315cc2845405a80a4692665c57519954c262ba83652611551e043823caa8b15d48da5543867e)))) (q (q (ReplayFast.packedGroup 6 0x380400780eb1d3207b4ab98ffa80233a4400780eb1d321cec70081ed2ae6014c0798eaf0a360f7c00887ab03a21cdc371800701ce54ca079c00f01d63a6439d8e0103da55cc7568519049a3a6c8f891a30c8e4a846118d7707163a8a077d5630c7103ae007873b1c021b041288eaf20a2092474d824f1d4255cc39d8e01000603ac07786470d624a84674826b1d3e3a54180921f059a35da077c06f2ae61cec70080530dc655a40bc839c81d709442988eae801f3a74756820b001e145c222405d83b600bc8bd400f81d6082c1238eaf0e7638041208e9b001e09148f88ea12346191c02e8ea507be18e202ec73b1c024a84031803100ba3a8c1c08d7681d71cec2948e00808b011403440e383da55cc001864b237e4a842928d77051203da066ce9102ea37e204dc0f901ee10ec2219028801f3804ab98e9d0122000c123824304823abc74c8e9b0a2e07c48f886a10dc2003c7528d5506e255ec18f84291d4603e41c58d76801f3804ab98e9d048e3abc1228ea1001e017600180f908922b12007c0a31d2a55cc74e8e911d3e0c4c007921f1aed003eab98e9d04863a641228ea1051e07c41238eaf0a2e090474d91f12346191c34e90fd011e03ac0028064801b091c74a8e9d1c0209441298e99248e3a82001c02300063a94ac1809b001e3a640018ea500ba3a4407180cd1d5e146c0068ea1048a092c74e8e9b2ac247c435086e11b463a04aae8ea681c7026c0078e9900063a9402e8e910152023cab98e9d04d2091c12080f31d5e3a6c33c851b2af1033604d800f1d32017474880a904a609347508e9b02ea0a3c6ea409b81363aac0018ea500ba3a4421484310251003e06682491d3601bc1218e9d2ae60174748824f1d4205d495d800e819b026c75582491d3601bc1218e9d2ae60174748824f1d4205d40548021235a16aa04dc0cd1d32093c0668e9901c63a840018ea501520174748809b107a2d8c0668e9902ee0154ab395528137033474c82431d3a55cc144805d1d2205dc00184a301363a4c060802103ca48fc00740cd819a3a740018ea501de3abc28d80031d4a017474880a90482091474d8ea1051e04cc41e40ef819a091c74e40cd819a55c2008c51b2ac20042066d57300ba3a440bb80031d4a10cc0f695630023312c00883728137026c077844481373a74ab980ef1d5e033474c805d1d22000c752802304a609347508e9b051e560c04d40ef819a3a6402e8e9102de01b40018ea50a360f7c0d28e9d2ae61e3c0778e01051e14bc75041a580063a940668e990a3601747488241048a3a6c75081a52ada0a3cab5842908623aac094d2631d5103be0018ea507be0174748816f00da015433386e12496080c0668e990a3623a40ef40cd819a038eab98848819b038c06680210492093c1218e9b1d423a74296809a819b000c75283df05b5026e0018ea500ba3a44036816f0152489c2188ea908663aac02a924b013649ac8ce8915059e1a0409b8c1f0602033474a40e38232000c02e8251287a3b2429985cd0185000e1c38e010006144c077805d1d2204a474c828f1d42161c04780e30496091474d8e9d034a07b40ec91a30c8e4a822c3c05d1d2203bc0948e99051e3a841c38e010b0e000c289852f848a092c74e8e9b2ae607b49144129870e38042c3800301de017474880550a5e090c1248eaf1d5a3a7474d824f0b2655cc0fc8ea102ea04a46d582eb0b171ae413545878b0e0e1c700458781de0174748858b0b0e35dcab78eaf04a23a64147869984a63a822c5cead03f207c41058e9c8b0f161c04892a08b0f03bc75682691d3a07e432786b90c8e468c048800301de161c74c852f049e09247578ea11d364f2c17581288b0f000c28980ef00ba3a4414791f11cb23a82134c05d04d23a42001c05d1d2202a4011837d08520e141c38e011aee000c04c809101da45f42c34529848607c474c400381de017474880031d3a09a61228ea104860a3c74c4003870e3804756805d1d2255cc0fc800302ea3a8412988a11d5d000e011837d0852017474880a904d203b40018d6084d303bc144805d1d22041c74f8e9504d23a64147876f1d4109a601081e481df017407790fd0c9a0e1c70085291d3a162c6bb838104d23a8a2c5d5732a0a3ab22c3c38506fe35dcabb452583da55fc00381d681df0174748802318a2313c2c58ea10b0e02640bb816f0a523aac7498e9d0e7602fc0608e01049e3a640f680ef06fa1494ac38eae81df017474880a9085210f46bb80ee8b0f017474880a90b0d162e02e8e91015205d42c3c0eb0e7638041c28d768a53017474880a9048e090c12282411d5e3a647508e9b070a3ab428b929b04060e1c33c8e011aee2d4a099d1832535000e87e8003297904a60948e9d0266082e1218e9882670174748828f034a04a474e817500de0154054802302661aac8f0820b0b0e11161238eae82530174748817500de01540548023221a3a9c0948e99051e04cc36191e1185a0f641cece9521da3aaa094cc4f18a204a474980bf018214a48868ea700de1a641ed82db84a23aba099cb63237e03cc3c0929a8253556c054805d1d2205d416d812900de111474c828f02663aac0d280230b160df4214922723960e744f9458b8a264a6c34e95570d8a30b474a444580de0174748817500aa11146d586a704a23abc34c8513221a) (q (ReplayFast.packedGroup 6 0x35dc53a84970aee37542ec8c8f032a1bb26bbc45727ce35da647c8cb0bd22afc41683e9157a348c2278457230a1d9c31f85950af6312c53185d9150a035c0638c8d191e34ae17d82c099af17a455f882d1a56232c66b8dde9a570fa455e85e9157e113c22b8d2b0aea312c53185d71a4646143b3863f0b2a15ec2cd82570932065430e8391257a0c6c315866102da284a6eac257092e187466b81950106466c95e4d2b87d22af42f48abf089e115c4e494851275348e1f48abd0bd2399a625c3e9157a17a455f844f08ae3802376c083282208fa2f4c487089f20b41f48d2b14c639944658c4b157e113c24a8a8501ae031c376845d08fa2a4a227cd2b14c6312c55f914d1cca232c416844f150a035c063847d0bd11bb610f8dd48bd328e44168a9301fa039c22e8f02889f34ac5318c4b157e453451c85e91cb20fa455e8a9f089e2a4c25891250b02087c55b444fa86a113c3764c4b9a56298c73288cb1cb220b41f48abd0bba3a4474a8ab7236211a46918463150a2ac45498fad18953a564168d2b14c639944658e590bba3a4466b8ddf1562190474a846315263a5e1bc85f707f2113274aca9f105a232c2ee8e91156219048c292cd1bf2107c94a804f0c6e547c749d4532226516a6fcc5d107f2080c54946418bba232c4168a8501ae11a40639185193219046fc87610b5a29d4392869c9d2312545428a9f08d20fc4740c0c70c81377e2ee83e9157a175c17389c90aea24ec30e8ddf092a1d845428a9f0de211a475f4e5987d22af472c8e679b022afa732c4992a6d39661f48abd226638be2f8893b0a8e2ada695c3e9060234ac6c88abf1c3b43d485791329a570fa455e8e1d157e177430087670c7e166c1f48d2b1579387610f830107d22af455b85e50b0242dc16e8c4f149e0ba49a3827f2a49380667c893a889f0fe422740e58aee46d2070c0e501c246526fcccd711960b9c30e85771391375655e8ab70b1e16047a84dada26e2a4a6d5c4e10a3d368e89b8abe9b232af46c0c551127535de2408a849a8b118c6a24d61867e4e4c37584fc9a57098c49d4d2388d2118c5428fed1525335e4658611231e335c527811f153d33f617288ca86570cac5424c0f93920b7c1738a4f0032232a606cc0d181e16146084c0d8afe160460640bf84fe02fc09647418e8203da3b9c16d02d61dca648c3e9091131461aa92188ddf15fc37791a4989f48042ca4c4b8b020dba619c49b083d20f641e8eb11d650cae2ec86110bf60fe423a94091bea107c0d9832a8683114c0588340985b093c1694c1f8a8e517a5f6d15f05612f9e17f908097ab3f0c7b981071cb52f1680f82cf205901d61cd80750ac52e3e3a687070a3d2d06235914a8d5701643554ac588be4fe24f9c11b039a15c493b49eb887e53aa2cfc59f0c3923a608787c8914310fc07e489d8b9e0a0c1409115243121c631b84f5225a470a42cc35529412126a9a916901ea3602420c2e705ca27aa41ec0731d623d941108f7c906f232454180c7105520ce2bf949a8f1f15b49ac455d87ba1314216836b0aba11b23c0c6d90c920dac048929284030b3c100476f83ee13ec0329213068d19ae056866a8e7730cca644737849a094c16947058a1213b41ea46c1808e021a35ac4a71a45123e2538dad091d1aae96783df0c750a662f393c1053234ac3be810124351a9e3539053203a07a474746a7913a39940fb8ff68d434e9c69f82f70172092415b469d867e13f21b0c36124cd1a66275936a8d030de48ec46798aee08fa31cc24926b918de011801f01a516ae54380c71199161e53e80c7118514c6940853108d211ac5c74555992254a2298d28117aa4a042338b988a5f2f142558be68a5b52745f54445888a220c431845910e114a613f8bec8a4b51542928f01022238ba292c10b020a3872222c44527be2162222c46525c50e762e185d105610dce9d484e927f90dc6139831486df14fc270870485e33e2477c42db86a63c32147c3590846173490c42698aea143a105c5c10b863252101c3f52775077e1718a0283b70ce41ca8b6083b3153c4c241d188b64e4a0d2c5b519f904ce16f8a48825315dc00c40f38c222c12077c5cf0b820aba075c0d720a9038e05994cc819b029c8f0401190660bbc1798836801f04fca8b400d878a4b0c04440098c9a4a1a002c45f08ca2d02001c003000a3a94007873b1c0255cc029800d1d5a093474d806f002247843258008802300340028ea504a63a840bc81711d565554749400d9d5e00147528003001e03ac74c873b1c0207b4ab9838501c6155475686b511424f2c1788ea080070014752800f01d63a6439d8e0103da55cc001800d019a35dc750824b1d360044757837f1d4600c402f86471d5a468c28b91f08023003c0758e992ae61cec70081ed000600340668698801b0014aac4003800a3a9439d8e01001e03ac74c81ed000603dc07c828908923aac1f08eaf1d5a093474d86372346191c004cc231d2d0016001800901320012004c73b1c02003cab980eb1d3207b40774005800a4b2c00780eb1d321cec70081ed2ae63fec7578ead049a146474d91f10d42468c370864706de0024abf4005801e03ac74c873b1c0207b4ab98e910022144c0798eaf0c720f74755800d02521a640f6828f03ba1a748d190fd0c8e4704002957e825310a40c840f38e76) (ReplayFast.packedGroup 6 0x47c47e4ec98b9e171429c82511d91441e2b9835f0936495287fc3552a9143660609488a19b44cc2e0850c884f12742134c958b82170c2428c94881f031c2074ec78bae1844a24932a9d77190c4ea49f989de069c28547118e22280c22d89f89bd73aec6f54901920212c447e4ebb9d8e04fc09c8eba9ecb31e47b28a989d8701ac0388ec2826b14a41698134a19709641318a249feb120424a84269f3f43242124531a8023fd2222c53108893e6602c83df23b93e567cf8f9507b23e627cfc3dd07ae3e7a1a3c40b00760d1a562c5e115894306232897ea15f0d640e6505188b611944c249699366249412f89689e2713a42be8f12a05318043b0873d065608542b24c618bbe3182801c04903993fde17088ce971b116c5c64fad885e02ba7c4c0a5220e53727bec0a503f2480c6114f6589622a32488d0cb21b24d9a44fc911114a150444f49118a86153c4884f51a13e424481c45ab8b5620ba749ce9305fd3c3e8b7815c9e1b43fc057405f805a028c086805e9e0323c401895309d4f15d4753941d22293be62e285cf0a693afe041857707a93ace1fe80d29d63400c2e68caa9d5f179425386249d5b119489d4eab88ee035a754c5df0a921802708c1091c213a9e7538508818703d40614ea798fa07142884ea5a83a4e6a5b1cb630d1d0e761ce824f14c5234e7388ea48ca7234c3294201814a080225bc06d09160f6425b4b6396c602ba469c2ed11a53a962fd915f2a95234e17988d29d4705c40b78f8e8b0f161c4124ea19036031c5214e9f87f2342a74ec19709b93a6e41888cf018e2a2274cc5810b293a5678e94b51ec13a462e78bec9ce7062c0c188ec96532ca416e8b589ccf0b145f64e5987160dfc7394e558b9e1714124824d0a69392652282e111812a4e0b38a928d430a0c3504e418bce4f02717c06f2a31086e27b821a8cb305c432c4d9d83da36721d0c3d70741380624d937e9a07126c6814df9813a53ca6fac27329c1377e0158f0e9baf10b4a654cbf88ee32fa6d6c5712621368e0aa86c09a6f0524a8f4c0f87f237d25e4c5bf0b8e163c29c910d157f094c0334abd8c260f941d694290b492ade14191fe9563016c6eb42778bce09da554c1051c810cbe1409412864b0c941978424953f01348a44a93813e3922057c16f015d29d610c94fe94c7170c94e49eb81a2033c27845f3867e1194a8d45db88d6447c8a840bf817e2aa4a3785f3157e02fc55485db13d602fc55484c90be6493455f49eb9526298c05f8da3155120b699186048be736b469b8ab717922a4c53180bf155212ac2f989eb157a163c2c093f721821df42428701150a134c41649eb817e2aa42558d37156e179454992f114c648ac6078bc919be15c42a98a75160a2a7c37886bf150a44649eb925906722ac408c91d72432173c4f54d379a6e377a6d1c18b1059364625591d685d715c4582429785d60a5a66bccd7003133f68d485c322ad335e2bb93da979333f46d64a93817e2aa46d18a9319ae2f246c88abe97932f249058a389793368c5498bc9157a02fc55484ab098e1c6486b93f7156e1c7437f882d22560fbc6efc6771509364605f8aa91b462a4c22f8bc9153e36448914da3817e2aa46d18ddf0bb62afa6efcda308ae4ee26eac5ed1ca9368e6d180bf155237543b4870128de131a6eacbc91b221812647c0e7191d1e263c4922c979302fc5e48a93155212ac05f8c0f1baa0dc4639817b17922a4c67e8aa909921c743b186ff245a2afc15c8a39105a44ac1fa8a9e9bab2a7c5e48a9319fa02fc55484a5098e2f2454980bf15520ba438c90d7246d2f2605f8aa9226e2afc2ed8bc89b0315c413989f326212f2689b8abf017e303c55485dd28de2f2269bcd37105935f62f893351aef09448ec4d379b5a02fc55484ab07de02fc55484671a6e2ac4263871b0e3a1bc437f911922560ce451c916b241615d485b4d37817e2aa42338d7714c6134c38d86f11ba24e4c17180c5018e29d44e488cb033634da6bbc3ef017e2aa4233920b186228e2691c6ff294533f605f8aa919af11844164c8f85e609e431e4bc9a3ce52ba2f9c0bf0979176e235882c8a4313ac86691d889a7062c23384c8889f07840db40bf817e2afc9d683e9157a113c25180bf157e17c455b933b0ef21c1c2c0858f0be6134c54985f51472176c5e48487127607542908fab0862430a5e4c0bf157e0fa455e8e2f017e4eb455f4a4f8b024cdc99d429784f20a5a4f5c2e905da0b5452744d3991e134c07e80bf17922afa269c499089e134c4f5927b0162057a647d2f101fa53ac9d392cc9897462c65246ed8562133e9a482d4865735f430040bf87d22af46c0844f09461acc17480bf149e0bb453192bf032a0c6416f826d139102fe22784a30d660ba408e80bf14c64d1c67e827f089e128c24c82d505a604ac54f820325aa2a4c1f8832a817f0fa455e844f094604743b3863f0d660ba405f8195099d190606292b2817f0fa455e844f09462f842c08ab70d660ba408e88cb05ce272432080bf04da0c52320c3e9157a047422784a30ece18fc35982e9099f4af42cd40bf8c2217f422784cf09a64a3416080bf21a6356c5588641153e37e4210841f0c6e547c027945a8bd317dc1bc936e889f24ec66b8ab107d22af4691844f08ae17a455f91850ece18fc2cd82570ec2312c53194851392))) (q (ReplayFast.packedGroup 6 0x17f472c848910d64eec3fd8ba7142e2e442e0921906ba0e345fc926d1a7e4c7c06b8549106e38840f88f3490d72e9c2fe886aa7771fec2b6850b0b8214441ae83e527761a8461f806928a2505c138853b263d39662fe87fb113a17ec72c82c517da03d475393a0a77715b4288941522294cfe07a82b69cb30664138933e974f15542a48e59174e11ac3f94e5988ca4f8a5c8c2fb17212f3e2b685110a160d7463e80f51cb12e4e5e78b9308be2e9a5e7c46508b62f3c2a48984a763180c3b086f122324e6e52c937f85ba29129b7c2430471104e30187610de2104c97b4ba7974e15244bb4b93972615244b9536b8ff62d0e2758b42999b2c6422f8b1c968717e42c681e30a6900160028b4908b62d0a43ed14b0c8a1d846668b9a8fcf1f9c0c0818710f94d6605880d3009a3be2941d39f047545762fd83f9257d2e465c8921900a239c45fc82b6972315b42e78b90a25b0ba4186939916253be6288850b06ca31f20d5c5cf035539ce73c8f41021a3f6a5fcc56d13f20944a5781c69723505c15b486b858a067406b8f411fb620dc2a487d6835706ac2854371a95e094c1b847898c221e22434d28310d22e4242ec86b1726118c42e486b88d2116c4354be587362a6a5a0c2dd14952ca6896915c932311dc7ed487b90f6119442d49878692453a3fdd23f07d23be45fc898713221fec4cc89651682062c3b4870119b62fbc77c899113322fe43fd898712ca062c5a087690e02336c4c749919df22fe44c385410a9e1e1c3fe896703162d043b4870119b626424a9cbe512a615245944bef8a922fba44fc89f17f32fe42a0854f0f0e11ac3fe4bf98ff611ac4cc489f8c061da4380889f0ff6266473984ca913f1e1c44f84ca931326243c38bf9224126262fe8999224211944c494e6a5834dfc5fcc5410a9e1e1c5acc46512f525965ac854912c9072e012801f0395227e2fe85410a9e227c0c38966930f48fc1f489871a7e093491f8987295e006477c923f295e2f9488f49898a9225e24c3d23f07d20bec9ac857b1df22fe44c38787288626224c3c987288626625fcd36f247e4dac63990ed258212740cc499997f226623fdc7fb0a9222129b7cef9264648fc9a38c7302f64dbc9bfc5410a9e1e1c8b98990a6df452c3b4870109962a925f2c54117af153c49c4987930e15245eb4bcd979a2f929b5cef9268d4d6677c923f295e4d1e98f854f0a922aba4c4c5fd0a8226225fcc54917f14b0623b83f928824b0431353238aaa15242a08b210ff54bf613895269df33be499182f71a7e4bf4120923d26214bf69918ef9247e4bf417b8019033244ba99fc2fb06314c8e91f8ef925fa0bec2fc82710b1a078c12a853509e6084298fc92905be244a31cc27f05ee006431c531184fe0bdc31cd3a71a7e4d2431c52e1a5c231e489052fd8b1a52ba971c7f70d6a1fe296acc79098d4afe2ec85d30c2a108277cd23f0b1a48fc95f85fd25aa0b140f185f90a6a14dc77c85cd056603e405892eb06fe108a96ac3f908ee0a449d848e3a5a6238a5d2c6f127ad07660ec92c50a9e18a63148ba4a58b25cc22f8976a5870b745214e05973638120ecd3ab08b611940ec52bf83c64b1495f92c3097d4b1696292bf0bfa111484cc489058a3d9484c52cb85fa0aba962c1e3258748fc1bc858d0a6d4afe1f4923e91c724ac2a78a5e91c3238425888e2856309fc15850038472400c11d52bd81ea034a95dd50b08414ace30d85a4a53f2a7c212529da53620842318a7aa537116c2348822965f0b7c59748a391460b844ac44e5905e118c2fc827f09ca2a82946c0cf153d4a0e231845b10b5133e26782b685630ac416a527b84fe0b54a7582b6a4bf12ac8a08dd092a7254c16e89649f3f033c7cf52559a0e2d6a925c0b11b71491e55b91e4a47f17f4698490b96b20b9448551e78c36107a1ffc3ff24bd475e2ee91e705d2475c91e4e8188d23a02065c101019548de19c922d88ea3a7a625c2c1189548ae041849f02c118f6073863ca3ff15fc8ff4c4b832a312a8f3d1e70d65124e24f8492a4530bac00c522788be12927e0c3f924bd3d5e126823a9c73530c71c8fc102163d5a71cd4c31c713f3ea818fcea44306b498f521b99a25132909c73d0e5d1e26911821a856353ac15844a5894a1e22395c0e503690a8615080fc8b5315dc45444fd867e17cc2d385a90e5613f2901d3e725f91d4e23487528927020c5b08163072a124a900c577010608f28ffc63f2a3a165a8b3c39b22cd1d4e9f3933e8dd71bac9c947338ea616521a6c34d1865196e6d1815501a6035c05b915a806b00d410e81a300f2196c3994c5b83c2316a8e3d1c701f147c618f8342a3cf128c732512388be448a8efd0191d1207a48254f2f83aa151c9414f23810e360270dcf2f1c3607a479151dd81ce3e328ebc2571349472e243914ca387031c0c181d51e29470622e911895ef2bdc79e4f099c56079c7144e0783d23dc241ece071da6042c41e44839e12120c2e19294a37f468c323957ea32f15148cb51b18aea2c128d7c0e71ebd46b61eb929ea32f177c8cb519b8afa02fa8cbc57d0655465622f87888cf3020c33c46cb8aea353a185c6cb0615463e0479292a2fb45f4057518b89123f6a8c2c41b1b0d460e27092c4a1633e9421990b0a2f707cc72f515189c214fc27e511fa77e271247ec4b1094e) (q (ReplayFast.packedGroup 6 0x3ae83590871efa39e2008c7110ae20a7c2fe88e51d4e507400d890b0bba07941f482c100d22e9c1b8819d00220a1c1378721106a33443eb80eb25c6399c7e14011853e17f41608371033a15c4753801b121601a406b941d03ca00440758bf307ca09bc0438835135a226416e889a80230a7c17f819d109a00443f38fd492171a049a78249048634b2472c711053e17f4160837111ca0de463b48e58bba0fa4472829f2646180c3af90d7121615242a091e71291242e5eb890a97cf0a7c8978be698ef15c4137858d18134d4c29b84f30492400a4cccc091d7a384c7d7496598ee0c62314d3ab0c510d962b6849d29720d641b293848e230fa4388452f8a5e129c99247118e22175c4b2856d292a26624b3c2df14951c461f4871112ca00649a3496587d2441a3fec4690ff923964b285410a9e259a45ac8e5116a0b844f048e585ce0b7c47251e7a6ce47662c280be95cf2bf42328ae6a20f441c2a491c79642225a883c71110c12c86173891290f72c8443d4e058b8e08141c6921893331c4498f854910c11e1e3c389988e230fa43884ccd893a21f25e0c01915b927e651382df136921f62fb837908ee0fe41a086268e23441c00c87112952471a388c3e90e21203640682e310891c461f2910700320a7c8ec856d2806524419c835d038e27e43408ba90af621f438882df148233345248a47290202fa43ed3630c061d7c86b887d0c8a38141f883ef18f22f028ecd1070032471e98f854f2383292c16f89c495bb2b748f489b8a25f0a7c4a0854f158d444e17382e1136d441e88394a92806524419c835d038e069c3409113137a33544df511385ce230466a88be8d0317dc3405107a20e447c2a78912a20f447c173939091030d7c4404ec7a50608e274fc57716110d4627585f707f211d46078e9f06a23b1a860c9cb21330b7c5284fc18bb23f026bbc5dd0c452b364ed82df1599329e1778d0698b71d6c60e4c2793960b9c4664bf99282188a5e4c5a504862ea25dbc2c106e12ea61bf853696df065400c4b138a520ada3b5c0b30ed50d3e1a79548930709249b7484d8fde152442648b3804e31f4a0047e78fae15243f34881893a15cc88394a1019e2c4a435c27f1b2921864e382df05ce293400c88c88ff722045d4846b10c1100e53b80bf07362a8214fc7fb16de0a7c4358403196a0d64240829b07f646cc8d544038ff60a7c5b7886b116615d43098cb506b20a6ca4985d1184e100a459d4a50ff521ae24a8fed0ff5139692187f72382260a14fc86b053e518414f855110d61fec5db8575150e272c459929b0bba2a54301875f05c60b7c5328a511a7e09242724bb790d60a7c3fd84eb0aa2142419c8a8710de22ce2fc83791aee22ca437ccd515290a7e435829f10dd2e464bd854512fd2ade68393050c45100e27585f90bae2fe429a429f96de1fec84c829f0a0e43dc65385751886285c3098ab70806356a55bc7fb053e15d45c8429fa1321fec27585f910d645ac028834b1ce22edc752829f08ae1fd41bc840101ea114a3fac65f12e6118c3f9465f88b611a43fa429f8bf242643fd916b00a2175c1a584eb156e43dc19c934f1792197c1d7838100ce0a7c8ec4bc9959e0fb48a587610de210344974bb7a2d6014427585f90bae071c4fc8c5b23b22f241bc8bf8956f42643fd916b176e445487b82050ff613ac2fc85d703c62ada5dbd16b0696014473884eb176d42663fd85218bf2524c1bf8520976f17e40f08c5b04a60aba5acc50d0a2217348f3499b976e42642a28b5913354266860899e976f15442a48c0108ca2eda828c5751d493be630d85089da7552488385c10b9e4a245f64e678a2e1ff272cc4a123692dbe4358b6f1c435184437c93d0a8a24e23fac86f0aa21fd25fcc5f904a6471c9ae4b97972e15445e7d05125892e4613f931e96df1fec435934f07d521ae1f4886a86cb006c1b28ef9162750ec2eb85090b9a171c2e0929e95c3119422d8b6e923b53ac925486b8ff615b42eb886b123a2b841ac94b9287617342e385c1251a4b1a570d36b123a21ac3fd889d15c22c4c5fc80191d4e50740e280230256444ca074b1390d61fec58993a7003204ac7534b13923a1fec2b685d7162652bc1398ea7038a093417d8319004608ec93894b096272b849b58ba7263e152455385dd0c061da43808bce95c317f43fd936b10d622742fd8ae1058a2fb407a8ea716252b863fd85fb10d60bec5c8801915c12e462fd889d295e3a9c128933e95c31fec9b5886b07ca2e9c48e8c43142e50fc5708d6f172205ec7874bf997261774301875f21ae02fc7b286451f924fa478f82ed14992f3e7b284c696270064a3b931e95c34c7c2a48aa7249a132a48ec86b26d617f43fd856d0a220d645e78b93097642642b6851106b2142c2e3835d0bae505c2448069060212ec2c8828905f609c489785a50a761d541268dad1da62b8404a891c90d71fec2b685fd10d60d64a5c943b291e17342e08bf926b2108c65f842508ae505c71082c501de0ba458980f90af6310c13792b29c4321ac3fd8359297217342b685fd2876523c2e08bf926b2108c65f94eb0bba115c9d392e097f322745c88e6690d74dac2fe8e59091221ac9dd8bf91c4252bc139825325b1388662180f897f34dac2fe8e59091221ac9dd87fb07ca4e7c2b68bf9295e09cc7ab4bf9a6d6) (ReplayFast.packedGroup 6 0x50149f381b9067229ac2d9821b27352e9e07e8d44972f120414d83fb075e425440f8b93873620925aac48105360fec1d7909514d60e6c545484b8b6628aa3f2c7e52716212c5aa4961813a25825c8cbc1274113f623284fc8e57127c3954a4f8bca293a53ac09d14e90d8e1a78362971b1854675434f89da0d3a5a0c06d1d852c861fd8e0081c3015407048d180b2234258cc61126550cce01183328edf00bc3b743738b0a0dca583c54d266d258601b8960949f1534527473b80621cea382c5730e0919ae088866a911f029cab4405d83d2017242ec85d111d2bbea6f921a95930b7440d4905a83e23b610d8adc8b6748042d98b608fcb23b43f2818b12092afe47588bb103a060c52e48eb85ca4bbc462486f946a2acc3fe8a5e9083362c05f480585c60b74402483b908223aa41cc83908b611a441d48399072118c58c47f58ae253f23f9c01f0102013c1ea4711809e0d9a384c11d23fe1d9a32fc1b927f113960818fa48827122484d41d9958e4952002c0051c42001414f87110e124d2ca5f85fd09ca15d40ec8c4b172e45ac19c87f30826197c54347f38bfa0a7c38484e50e224d2c2ba81d918964d3c8b58339297e15444978931017e24d449689330736522a388c4e5000a0a7c2fe81d90e224c7c2a890c08e23312c00c44e58e1200143888abf0aea3884679916b26960ce4272886f150d139614f93630e1215443fa86030ec21d7c37886fb09ca25143f9897304ee25d255fc00528ca1544a33465fa2a6197a50ac61b0c26174c6a390d8901b17f440649f3890223946a249ad80324302249c339092515a69f88568931f00648e044a5955620bc54a818b094a2a824c4ca6505ba29424a9cb4114bd24462bf8e408ffb15fc48847f58aa2151400287f526961ff45c847d5909e35145a747d38faa318c3e94941a5b602fa485c22f0111239607d94df07fa4a52471c4771d2d22668898899114d236e49a8465125d227e40582e7117e1194462489985be22e20ecc1d9113215445908551112d226e23293de9133001461381d98e12076444c85510a8a15d449c889709d63a94170892905f21f9a44cc7090e2215d4679800511324d2c7104899800a2a545438e21268a335238bca9508c620ba388c0050e121c449a78e208e13001491f465f8c6a1032329c2e511b5104e2f085e315dd07660028e210bfa00140ec94bf1a610f4623b8e97097a0a3624a887c83b307649a581d906f222620ecc5fd053e0af400281d907c64d3c5cb88e3051a0f441c3838501ae067473943d18766084c1468387070a393473c80e50e2e0f4477241d983b213ac2ba902b0a1243a49cf833907160a3414f9363000a104c32f92f688270bfc2fe82bd21023b9420981450ca50766002870903b12266471828d9d920a34a924711800a0faa384c8690a9614965c68a9483b3001414f93630c061d8437892f7273a4bec2a581d11529001629280050e2215c41f281d9295e2c141d68abe83b30764002852506ca0fa44a985358c2248a2292c711053e17f45db871104de1c241f2829f0bfa0af429a939f03b24a9c1f480050e22084c2c8852511c60d640e2819d0fae01a47e68ecb1c7a3f5c01b94dc909b11dc65e4535800a14d43c3c359291d14d60ec85dd07d2227a0ecc3e50e22001414f85fd0f0e076424e8535075a0b04033837105fd14d62b88b06850f14dc975853506fe28520ecc3e5000a1c442b894a503b209cca578287003a3c8a0ecc71104de0a7c3c3871105fe00142b894a5225e17f415e83e50a2621349cf90670ae2084c2c88ec713e60924021883503b1213614f87870e220bfc0028571294a44bc2fe82bd20ce0f942898591200e07d483382131d8e08fc1248bf503b30764816478787d2001430892290e131c4413783e50ae20834763400587ca0012312cbc31799149614f82ff0a922b2481681ef20cd03ae026815c800b1c4414f85fd176e0fa438880051d4e008c1d5829f0bfa0af40758525174e0a7c388941d03ca3a9c2d0857b0bfa0a7c15e87110bba094c3f386250a9220d4564839121011896301875f21ae2fe2292c71104de1492293c02300361f9c0958e9281d738142eb83e90ae2144c275940321d20e341c58ec921a2174c2fb80eb0b42149c41a8bcf211e425473c906b235a40d2075c57117910016388829f0bfa2edc1f480050f0e17744c484a725822fbc07545258e2215c42d240eba582263a002c71104de1c44002858d01d50a1e126900283b33e2473b40eb87d215c407581d906f23022075c5910ae20fa414f85fd057a0a1c87b821301d644bc17f8be720ce39dc1c58f7d20f903ae87b83e90ae2084c2c88525039a00940d3836725d603aa292c01d299e400a143c2130472092497585370e120de41bf8387179e03aa008d37914c100160088711053e17f44268ea7050e006c161806901ae00143f382e901fa0fa42fe8489088a1494a778fc8800b1c44426829f050e004431283e900092136008884d07d20a7c2fe82c303b212240ce8fdb0fae153c06b91b91e81213614f87110bfa2eda3f3c02300360834a39462587d22e4c14f93630e220fa4301875f21ae17f415e82ff1d4e008c1be941d03ca1f9c312907f0a5d1f9e14f8ac90a922502002d40306721f9c96980048fcf4d8c9d892f6850f3a9c00d857104e652bc1f280871ead)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x295c495861102fe11ac23185fd057e178c00285d9093a1d5c30087670dae1f5c91187d59fda52fc3ea8c1f16991f5e7f68b488eaf178c0028a5d094b297c52c92371b09086e300876109c636143ab8339094905fe05f817f1032086c0bf838fa8da28a210dc7d7043605fc63b421b84361f5c0bf82dd071e289a10dc7d702fe086c49380051476098c5fb421b82fe001410d8a350c0a1d8439e872509c6315c8d28a2d03720ce49f3884a843700142fe82c302fe1f5c2b886050ed21c0410d8a330316336c51847d782fe28a23eac49509023fb447287d482ff05fc3fe87d6852f0b8c401417f852e05fc41742978fae1ff414b494184b2282214bc7d7052e05fc00285e30bfe1d7c37d90d7128226449a58a94932309dc55047d7800a1f5c2f189058bfe23b63b3886f8c7e4da23ebc17f14c9103e12e89e6852f21bc97d886f0d3621bc0bf82970ffa4c3214bc7d7000a178c2ff876110de0a5c37885fd058622ec20780d714ae2964063847b1e811f5e437869b052e001443785e30bfe1d8439291a50fae0ce491685fd05860b944f988c08faf178c2ff87610e4a469419c922d0bfa0b0c3eb486f82fe21bc00285e30bfe1d843928de3120a05fc4c881bd11da1ff42ff87610e7a272c5778a8691db00142f185ff0ec21c948d28339052e17f416188ed157e2e5a476c0050bc617fc3b0873d17ae23b255fc0050bc617fc2fe82c3052e1d8439291a5067248b44f98b5493230a5c00285fd05861fb44c88b4b157e23b25a5c5e3181126462f185ff0ec21c948d28339245a27cc498490594be207400282970bc617fc3b08725234a0ce46f181b909c6126439e85fd058633ac2d98a5527ce295ca2087d793e62962252c3ed05350a5e25282970d372e9c40e42978bfa001416184a5033a0a5c65c80d7033a297445d818314ae031c78b4297894a0a5c2fe82c3033a23ac4c8869a852f06742fe82c3117629740c18fdb08ee0a5c52c44a582fe1f5c25287ed19f220ba252c9050fae05fc0028b91094a33e400285e30bfe1d8439e8a8715662bbe9018bd714ed12965f38cf9094924163eb80050bc617fc3b4870112092afe2f185ff0ec21cf45eb8936920b321449a47d7903a00143eb80050bc617fc3b0872519d61cf44828a5f17ae34b2482cabf14bd1f5e2fe82c3093a426c23b8aef1f1a039c52c417f87d22d2c002817f0bfa0b0c0ce8fdf0fae426c4828d8b11d632da6c5d4a92696122265bc5fd05864a9c65b4b4b82fe15b42eb85fd058600145a58ff915ba175c6d092229a8f03440678c7c96972e44002817f0bfa0b0c5a58bc11a8e241496885fd213612249a592a7221e4de26a3c5fd02fe2f0400282c3120a00140bf85fd0586426c244934b254e24ac65bd10f14c12f0624e87871d4e0d64a0e81c51f3d2d2e1c7817e920b426c293c38b291d0e3e2938ea6843753f45a5838f1b3105fe10d92fb043605fc9da8829000a178c2ff875f0df617f41618905151e32dc6c58aa4920b20a413b8a9a871f0e3c102421b82fe00142fe82c3043624145e085fd0bc6351c17292d325ee184490188bd08f6393448b4d478586067465cc8eb1fbd2f0600285e30bfe1d8439291a5067248b40ce88eb13212416482817f1782086c2fe82c31b1600142f185ff0ec21cf45eb8d47196e32e26a3c8212406207a65cca7f240629ba65bc0050bc617fc3b4870119093026497920312592f0610d80050bc617fc3b08725234a0ce495a421b82fe086c60485e305ca2f0446080e70fb52f062fe82c3196e001417292d325ee2f043089203122e22f265bc19d11d6462a604c5d90d361254969940d27411a6e2fe82c3033a1a6c5d3c2e50fb51a6e4758bb9052f039c07e8f5a843705fc00285e30bfe1d7c8a187610d362e9c55f8c0904360a5a604c5fd058632446a34bc181fa32da55fc5e3000a17fc3b08ba70e7a17f42448abf1042480c4768bd7103d2e9e5e08a7a957f17f41618ba68d3700142f185ff0ec21c948d28339157e3024476429795920a5c4db869b125130262b88b4a957f05fc24e80050bc617fc3af90d70bfa0b0c4768aef18122afca0c882698131d7c86b8a8d18f2337255fc0e719720baa0bfc0050bfa0b0c0bf8a5f157e302406b88bb103a295c702c0c71e89302600285e30bfe1d843928ceb0ae230240ce88bb103a2974700c18313212afe00285e30bfe1d840bf8a590de22afc207c8bb103a103c52b4abf800a178c2ff87610e4a469419c8ceb0ae22d2c0bf8a59157e29749138a5a82ff00142f185ff0ec21c9467585fd058605fc52f85e30bfe1d843928ceb0e7a138c6f191a503720ce42d98d2d1b1711ec6a3ce4d1b32488a696d1a50672178c95a8a5d14aa17cc52b4ceb94be378c0e8c92b037a26e20bfc5e302fe297c2b880050bfe1d8439e86f10e4a46945eb83391696296452a81d114ad2d2ea7e85c9053505fe40e80050bfa0b0c20985fd0586001424e8aef19d6144c8ee8b4b1692178c2ff875f0df6435c3b0873d0e4a318c8d28bd714b2295407384ab1c820cec21c9195031205fc7cc4ceb94c200142f185ff0ece1b5c274892b1e3e147a63bc2e5116d3026a7e84751b312fe60629316928325049b34bef84f228fa5f3c5e30bfe1d84392849d28820ce48d2886e97af4fe42719405179306e419c85b297831cf400293f909c6) (q (ReplayFast.packedGroup 6 0xca61948ace901f203c859485390f20e6c4294ad3844e48f2452c8a512e201dc4924ad19fe239740f38e6c91f3432c5b290cb11f12b3e0d68b10957f09247ba49ed84860c624d0c981176615345df490b8092242a4acc46b25d120fe234883e91f309744f648f7934223dc1fa88f892af449c9098c1e8d8f30143638c1e92ab25644ab952112a928965128b7c94074e545d949a187e20fbc47d480f99de203c2318a02921b2ffc486818716bd26365e789a1131a11644c04a2588b22dda511c25d065521fe5e8846310fd1cce39984ca93370f8c1d7499197560cfc5be4909893e3afa428c85126e5140619f850091e7137c64047f78fee0b52428c04b14451916a7184ad0c8906060c0885103162422428c851030223ca208c33f08221a72301c60313361802441c52516a11fa644187e891af264446b8e24944702249b94a09a6662ed234dc8170d3621120c0c18303022d5a449c53f1125220e441818710a127ce4f9852c842f085c81049f393e614bc29f8bc293e714bc29f8bcc8b17289416f8b3286f70dec76444b39bbe162c32741c982ce05a425981c90c1113967a784e51d151f7e17987de8ff31fe470149e7a3fa07a47e349919d2a04340838f0487ff3b7c1ff80268fff385c0f38e188fe31fc43ff4973a5662366129831491af52d471a47f99bd607a44cc47f7a9d60ab23f8c7f90fe22004a2387f691ab40d40858f72916322c428b8519212522c681885152075226e7f48e8b020e3e9243ec87d240e39440f68ffe90fb409c8bd8ff29097406483b81f31d1120ee41d81ed15ed20ee79a81031ee9204e8798198843b3fbc76b821d203d2046121824f06292036016802b0005202686290650abe42ea402cbdb09622fc23f1c57f189d14b6a4e852c8fc325c41cd89968fb3251407389728a5b2f4c258852c8faf424c81d8519213d1f562558a4e8eaf2e3c2ca44f19abe13c456745e98b2a132c263859b29c605b48c9445b88b6480a249d13b24860314249451f89c636145e48de287ef13a42c2851e852f0fdc631919f18a5086e5b4845f16cd077e44d8a7b08be29fa0ecc2f3144505fe05f817f03b220620bfc1d902fe11a40ef821b15a60b9446a421b83be05fc235846303b2086c3ab82970ca617a23abcad515b2194e24a8fec8437077c0bf846b08c60764002821b052e17a491683390bba361432945e985ca236214bc46305ca235a10dcad515b22b6c916890f051a0ce45688adf22ce2b5a0efc17f08d2077c0ec8a2c83bf05fc0ec8463093a077c7f68a2e83bf05fc24e800503b2118c23581df043648b419c950d1469086e2318a2e83bf2bec576887d28822ef457e41d983b217a40ef821b0ead077e2f481d90bc600143ab86010ebe435c0ef829705c64d9c2bd85851b8e204a14bc1d90bd21d5c2f180050c021d84392829705c6001440884e30d3a20240da880483bf077c0ec880d02fd1d5e2f4881c8d37097c29245e982fe11a414bc1df03b251e20efc1df03b20a5c40e421b85ca0b8c3ec41df83b205fc231846b043617a40ef84951fda05fc0ec84630bd20b8c4df41df83be0d6495a82e505c622c22f4c21b02fe11ac23181d90bd21f5c24e883a8437178c002869b0c021d7c86b87610e4a1d5c10d922d0672469414693670b0a2aba10dc17f08ae1d5c231869b177204dc2fe82bf07c6086a3abc1d917211a6e0bf846b08c607640028a5d0bc618043b0872514b248b419c91a5283d129619f916684f71f8422d87e283b309ec0ec869a84f707640bf846925ee09ec0bf846303b212943ab87a38aea33ca3abc5e3000a18043b08725177248b419c91a525f5129613d817f08c612942f4c4951fda2962252c27b02fe118c00285e3094909ee0bf846b260207662f1817f08ae00142fe82bf03b218043af90d704f61d5c94e8cdd26ce128c2bd85850bd220aa3d0c82108ca209a3abc5e3000a18043af90d7093a1d5c3d088291782329c41747a1800a18043b0873d0d7e115c2718d8521ca0ce40dc8427245a342c2d994df10460fec41283af103e376c1cd842f1f0d1d5e2f186010ec21c9422b938107f2107c1ac8339234a20a213dc1d902fe11a413d82dd14861d5c2eb817f03b2178c00286010ebe09ec318849908d2435ca068ca7150d1d5e002817f03b20b7413d84690bfa0afc3188a4308d2178c300875f21ae1d8439e86111502138c6c290e514fa0ce40dc82ef1a0e16cc5438a6927a6488c1cd8d928c6311ac2348a7e84f705fc22b849d04f609f41ac8cb5053603442e694d9038609a213ecfed270109ee24e817f08c6178c00286010ec21c942fe82bf026e115c3ab827d07c60fa410d922d051a0ce48d2932f1bd2292a10dc5e3000a09ec5478279043509f6002817f093a1d5c23185e30c021d7c86b87610e7a1c942fe82bf026e115c16383e304f648b4607828d06720d248d294531b2a2aba13dc5e3000a18043b086bf11ca2a3c53587a10f46138c10d8d8521ca16c413e827b067200f419d829b0c620fec5458683075e0e6c86f8d651f0d1d5e23585e30c021d84392845727020fe420f8339234a2a920ecc81d02fe11a452b817f08d6118c2fe82bf0bc6001424e81d90fae0fa430087670dae3fb43ea895e83b31d5c5f785e3000a212c1f4860104361d7c86b81d916b9212e0bf87fd88d629723abc17f08d2) (ReplayFast.packedGroup 6 0x2b5a23dcd3f274e09244ce405d80ba17f423d84cf2696111226bc581213d133e23d84cf00ba001457b852b04ae228c26b452b8bba180c3b0873d0aea1fec2aa823903fe50bc05f44cf88f62d346d68af688f7057423d852b099e204a3fbc5fb0fed133e12b800500ba18143b3863f02ba21742ba85d71cb2133a451c5750bae396242ec6050ec21cf444c8d3f184e4e940ff942f10c1204e02e92d88a5705742eb856d169a36b444c82711025133e2cd92e6822f15b476e941701dd01760ae82fb022e057402e847b89d640ac4ca405d82ba017423d825707d2001426784d7a59a51d497344cf8bfa09fc69f81ff0492133c2fd885f0a4a318442e447b82ba0fa4002847b0aea2b8c11c823f03fe30fc287811d09be1d8439e92cd218e4b9a23dcaf700bb017408bc3590536173413485c315d2057202ec15d000a017408b857504e614ac23d902b0b8e173c2e08ccb1306135c451830d0496479400d95469147133c451452b822e0174139815d000a14ac17b8311114514ae08b857500ba035c760827304ae001429588a306264b349738f41232e20da451d2cd29a64b9a295c15d022e09fc69f8249099e1704815411780ba057444c808d848234fa02ec15d0bae0174046857526aa0bec18c80670a5502361f4805d08f605740028995184e4f3c9d2889915de181469f87610ece07fc63086f10c7e20dc6e88adf11fd01761f4815d000a01742ba8ae3047208fc76081ff04922fd443e86050ec21bc457e88a280bb057457f83e9000a035c02e9493011a41e480d8f4f1dea0884a83405d82ba0a240028899062a0c64302827f1a7e4f440bd808b0ed207fc33e80d7184e4e945778c61106e000c79e8f2b1e6a045c050805c95ff0bdc44c4ae991324e9c350812e95cf12549d390d3252a4aec9be4ae38aea08fc17b831516220c6255bc49d003603449b94a3980ce0c3410249af832a12648bf45e3a546178a4d2cb97017d267e308827f05ee4d844cf85c11bfd267e13f82f71a7e09243fb499da6920ab24cad3111131113e140844e92db0924815824b01dd204e30882f710260c624aad35500cd22d63b3863f0bc72efc4d64373984e52ac45a427d8aaa177c3fd85fd13fe4c7c2c08a2282bb0dcc00285fd02ba178c0bf8787189628e451d827d11d9178e0ae89550bc615d45d9800512da2654760811d15ce1d9c2c0942a932b05745d9895512da00144c9c60512ff1d9c31f896fa6d202fa4b6cae916062b8c57f948115f125560bf8b490bc705741b98bb3003227e20aecb33178205744aa87870aea178c49e495582ba05fc5e08b4b166615d44b785e3800a178c30087670c7e1644760895482bb0dcc5e085750c222c144bf837316662d2c5e0817f0b2200142f186010ebe435c2ba815d04d2524c27784ed134a095c11f807f281e0ba455b899d228a264a3f8c63f0b35057600286010ece18fc3b086e9067205740398595077a15fc4b6415d867216440028575047a08fc1078257065644541ae834b1d8204aca078a090fe20c442348bf902b925fe5998b4b178205fc4b7cb4912fe26bc4b789952902267a4aac93929b625525e0cb4b06e60064599931e977f02fca90886096972d2c599800502fe02fc5b4893c977b534c05f4bb5893a09a46a3925296ef15d463e807f28a12d2e4828372966700142f18b3316ee2ed430087670c7e02fc9b480050bc618043b386d7297e2d2a5dacb7706e62ecc5da827d893a09f25dcc35929252ed61b98b3316ee2ecc05f89ad0d8e0d64a499485138d2ece1b9817f175717f46254b778bc62ccc5bb80050c021d9c36b863f0aea02fc0028ec126d22d2a5c6c403265a2a825bbcb3306e6178c0028b77017e18043b3886f13592dde599837302fe00145bb817f032a02fc2f186010ec21afc5c68b972302518c5c74b97a9a62a1a320d4870c8244ea5c7d4d315412e364dd947d14ed2dde0ca85d71416171c2878db517192cce0bf8b33169337d412694ae96670dcc4829491000a02fc08e876710c21b5c1fb49058ada175c50585c71db904ce09989c291db1774482437386e62ccc476941502fe24bc5a493ce969b30fca4748ed91da0dcc493941502fe2d345a4cdad17ea09cca4881e50bfa2d22476c0050bc605fc1b99491282a07944768b770bfe1d7c86b87611dba523c2e78c3f1b5a02fc39e88611b2a22625bbd491000a11944628a6f126a2a9ca4781d5187e36b476c807713852d7e5fa8b4891db0fa41b9c8ed147623b449e80bf0bc600145af85751d82100c55c81d506e52d7e61388ed91da22dc4938a2b017e2d7c518839b16ca3d2c51b4b698bfa2d9e2bf82c1295915a61cd81190ad12d962ba8ec091db02fc00285e311da18025afc2e713692d662348b5790360b843ed4b55912e0b844944b5193820b9c4614b3386b2478c5994b4b87ee2ae2599cb3306b21e1c5a691c729262d2a5a6d3c513692d2e05f8c270d8e21825a4c2c11cd52cce1ac848116b12c66464807714e52c462ba85d7236a30fc1878269182a497257ec0bf18c220dc541913b15392bee57688c495ef2bbc23493ce95df200c17387da95db0b9c4e14adf85ce02fca9089c695b70b9c4dd4ad98bee2c624a7c94f12b92b5e120830d05a5176e25385da95ab1184a104a059e66387c0f48f2692d30cfc50248f98c86274243cc8f912d1))) (q (ReplayFast.packedGroup 6 0x18fc3b0873d07d20a3405f84cf09ae140e9b492e689af02fc69f81ff1066100c62944cf823a1d8439291a5067248b45b48a9525ce0a6c2e884ce851b0fa408e87610e7a1c94281828d1a7e07fc05f883309ad0a3614685dd25ba2d64901450387d204743b08725017e2da426bca772a862a1a146c8bd05c229020a3c00504d2017408e87670c7e0a34538814709ae02fc9b48ab31b5a0bac8bb8a9b075a0e6c32e44d7828e0174538811d0ec21afc46384d7154a02fc1708a4b274e2a6c08c8cb089af176408e87610e7a125405f82e1149634fca0681ff15662f942b3414780ba051c552846990f645cc54d4147828e01740ca83e906572ef4559414780ba231c08e87610e7a1a240a382e11495051e4638a810bba34fc0ff80bf028e2acc86385ad1d0220a20a3d3a702320bdc6d68c7300e605ec8dc8146851b0a3408e87670c7e09a402e8aa5065628d408e875f21ae17f413981e105d2451454d432b92de2aca146c26900ba0a3419581950bfa4832146c05d0bfa0a34195cab316d202fa146c93704e637d46d6824916bd09f66f180be84d30a34134827d08d20cac209c29f023a1da43808413126a24cc25387ed08d6131a267c20315410cae13e8269051a0cac14f84cf09020fa48eb893c899f11a4209c29f023a1d843928412865709a4195828c88d30a7c23489c3099e1274401846b017e04743b087250bba469419c9441137e12ac89044cf853e135a234c29f065612041f491d713950cae44c848115cd0a3613e826900ba0cac14f811d0ec21c9414684139bca02fa195c29f0bba26ec4de920308d2200a13ec26900ba0a7c4e2911f082624dc13e832a88270a7c08e87610d7e259c9d38a711502046454d9487017d0cae08e87670c7e104a13ec48123ae0fa45594269800a0cac13e8269099e471c49a8ccd1262448c49944cf80ba09f419585030bba1484267450384d209f4195811d13861da438085fd09ae333440792d489af270c57788a70bb62702267c937023a1d9c31f89c5223e104ea4c89670a6a2aca195c27d00ba0cac49b892d126a13f4497432b80ba09f42ee832b0a42017408e87610e4a17744dd89bd0be60cfc5d685028657263c26789c484fb09f4209428d823a1d843928937125e24b4aa180be84fb09a419585fd189609f42ee805d0a42447a13ec5fd1896120457785fd0582017414688e504fa402c23189be84fb09f4a84432b80ba2eac08e87610e4a177426789c506562b6c9e78af72405133e08e87610e4a447c88282e7279e0cfc45e432ba51622ac2814269800a0cac2678269238d133e2ee811d0ece1b5c02e84d7099e148619e80be899f271c26789b489af04743b386d7155e28d4267c3f7017d0cae19584138bfa312c8e3432b823a1d8402e85fd0582312c045911f06561c940de92af16323b42195c5fd05820fa44e594ad0b02271a13ecd45137d09a600c931e83c30b0418a415d849e0c6208bd50705ce4a2a046c01d03c9017608b8b65022e2ee408b8ec10d32524c02e85fd292205740028275058a41b4046934b0d3502362fe82c50bf213ac84d83812846078404693a0822f09f4292811706b22ed208bc4cf00ba045c19580050bfa163c3fd8555058a135a08bc4cf0a4a15d4195805d02ba00142fe841304d2260c2e785c1058a045c45782ae8827149402e85fd065600140ae835d2056104c63e44cf8a4a0cac02e815d0bfa3b7475385c1099e148422244cf865614947538edd00ba057400285fd0827170426782c501ea104a292c32b00ba2e421cec0f517d90cae13e849900ba05742fe832b06b232d47f6829b019e0b1407c839c865701740ae85fd0656017456e86030bc601740ae80050bfa14942fd82c505fa4d82292c85f0a4a211498388168bc7178c02e85fd02ba0cae8158575058a260c4b6832b01dd178e2f1827d093201740ae80050bae551413f86050ebe435c3b0873d216e36549f94603920a09f22f1c05d15b9166e16e8a548a5704743b0875f25e24a14a13935684fb057402e800504f9148607a84cf858a3a4213ec27d02390cae122823884fb1d843af873d21ae4bc4942886b26ad01760ae852100b902361a585d71ce2285488a405d811a0d6402e850d0b9a351c96341178c0a1d9c31f84ce811b057417d805d011a15d413e811704e6095c002832b022e02342ba800500ba09f413986050ece18fc12b84cf8b3618143b3863f0ec21afc2678b8d155509f62eb89551415045e02e808d0aea08e411f85fd247a2d2412481ff22ee057400281170bba122422285ff10fa14aa08bc5750a1617ec2e7933f16ed02360ae82fb04fa01740ae80050bfa023408b8603088a178a301c5fd032a3294a788bbd2181045e2eb856d1dba523c08b9495282e173c2e08db506260adca228f0e811b09f412b805d02ba0014301808d0bc60cae2ee85550ff61604195408d8bf6090c04689af22de2c4a301c5fb0bae15b476e948f022e5254a0b85cf1b6a0c4c15b8f0f01ea361a13ec05d247a04dc00285fd04fa122422285e3060215b4a47941720f2413480d8db50e8e3bd213ec05d247a0064002860304fa178a301cedd291e0c641c5837f21da4d42295c76112761cf449c942f1279133e5048597150d017602e82fb02b9017602e835902ba133c8f1899f1131133e02e835923c6204c0ae889904fe) (q (ReplayFast.packedGroup 6 0x201e05294f88787112407f43c1a342466421983dd1c1e498212ec3c10785096612e8259100d246648c8977130e079c56884311c55261e72784311c5125de7f881f303da40924afc11123f2042c77e4815a69a3ad440a8aa9021e389a40aceb51c22385212cc26304b22052427d01920ee079c825425d84ba0964427494188ba11844bb4919930e10c47b38e071c59103e79d8e6902063e0212fc40f1232257c12f898a881f25042078b4e934b404474181e9207d139671b84e5134a04140888e2d03de38aa4d2c83b1cbe07bc73744e589ca04140888e34930b09241218236928f251c0738984933f4ac4211499d825e1c824cac57321c1261e5688ffc9283098c4a0496d850644c2394c35f29410c6e394831a902f170c40b4967a0620f7481b4959853e4372400c5ab0b0220da3f7c9a307e51fae40087eb04be1fba4aac50f11fe0a6a1fdc5c11d21083e10783fa91a70d741a588d3222924ee242914c862f066418b490589da0e722f1c4a70bc50d8ea0e8027038a0d8a1cec5fb1ce20e7401348d381ea234a287c57509de070c28748ff8b9a4c2486448fb8c6e35a2475c8eb19b523ce251912491d744fc89d485f8bf6217a465cc4318f9030e14180c2917717fc3b3863f2a4122be52f818b105122ae284850b00a214c2453cdb124b111ee17b847a891f0fc424741db8dde076c65448a39a2e44fc56a489f926606f44e0487f8ba20a0414192bb08421974069486da8d2200a42fc283289d217631b8b20908b47141d7484188ee197441fc0d106b64b1a40bc5cd0ba2491a409cff714a5203e4e682df14a51ff60d995468fcf0bf43f347b5a34a02fa10dcae104351ec625894568f4309fc278479ba65e02fa061c40101851dce25d88088e5f083ca3d46fb80fe2ada357c24b278d13ce397877709e51a6e17b87a68cbb261ca6c465ba2b63acc16d4357825205fa0eccb2d05be2872094c0050a560d5c1a981410a5604a408e87610e7a2d841ca826d223a07fc62980be825314ac1f281410d360d5c29581d90bb2184424f8195025218720ecc69b028214ac0ca8357121e4e0405f865b0cba1abc0ec89b48d5f196c4e5469b8bfa1a6c62581408d3714ac1f286af017d0d5e0a0852b0d3609b427b911d0cf24aac34c81a9004e0d5c48446d18d322a7a34dc69b0282006405f86310df61b4432d865d03b227e237dc3e50a551b464d681408d5f534c14b46318c621e8234dc3e30a5714ac0704699804a4c62292c1b90a491a264ac883f163917a63b487010ece18fc3b086e918de17a2301c11b01c1176e2fe84f71a61050600281410bb61a24301849b0aee4e1a301c5db023a1d9c0a080bf0ec20f942bb91ff0ed21c0435f86f10c8a047405f86890282176c24b8577236a1d9c8ff83e50bfa180a344c141023a1d9c2ed8577017e47fc97383e50bb505060a0811d0ece18fc33ed3a526d2309a32ec11d0ece18fc9b489e48cb704743b08725017e138c6f190c10bba15fc8144141823a1da438087610de2176c32e865b1132502c5a88aed279e227c0a08eac8cb704743b087250cb519761f385da8cb713dc9458de311950506576814119b519164668aa1150e2aac23281399d5a370409c8cda8c070b0406b85ab1919178e25588fa8bb7001422d852b8372177442045258f6a02fa290c5d10535116e22d805d25f2038402e8a5f08b7038422d939c8a071b04922445b8a420a7c07085db05ca140c460845b08be4c7222dc29f08b64bdc2ec93a1250a1254a06930d25e2138c2bf85f31185140e07085db05ca148414f85e3263a140c2ee847707f20b94978928504fe0a7c6c286010a560ce43b480f1109a19f42928ba711d6037c67645db8a42038414f85db14b2180c52e845f88be12ac9fa4603853e116c97b85d927424a1424a940d261a4bc4271857f14b617ce258936c88b7178422d45db81c214842f1829f14ba13f497b85fd103a22ec2ed819d058a38022f1c0e10a420a7c97885dd1b0a0ce419f922d25ed176e3fe881c8b0748b44798dfe8a4b231423587da8a4303840bf4503917e13f445e44f3a67610b491a44cf937e0b9c460444f8a8636aa1fdc4f3089d0d361fd834c896f32548ab443986be3b4a19dc46124bd0b1e0b984b6852f26b4613428d808e196a134c5e71b21099609b85868377548c4fc418997b2117c26340f381e60bdc5698d3e828f21fc22f846b10d90386002814704d204743b3863f04ca0a3414b80bf099e0b1c08e87610e4a46946f1803d06721cf463187690e021d7c37d90d70ece18fc2ee936906762aac49e92b50376435454a882f0c8a390425591950b0a1dcc0c480e11f3210e2267c11d0ece18fc26782c7a6d229da14bc28d04d2051c132811d0ec21afc392819509320b1c14b80bf234a534c19c922d28b22a542518ddb171d0b1e134814704ca06541468bbd14ed0a5e0ca811d0ec21c9405f954313490a361348147023a14943b34265823a1d7c86b87670c7e1d8439e87250bba084c14680bf1bc6148414b892d0f3622f45378a7703760b848dd883328ea160c13242978e4a02fc8d28de3007a0cec28182c726d22aac3d880bf0e7a1afc2018aa1052e4552290c11d0a421d9a2aaca4d05c22322132c4af04ca1aba292c521017d133e9b484ce8a4315c426bc27327321b42267caab09fa2a1a146c11d0ece) (ReplayFast.packedGroup 6 0x47c435486511bf24a4c76b80a51616408a01cd02f0722396c01c8fc280f740d41d98405006255f4324869306860c849c690328073028c0188035070a4a4c81886490d2647c201ac63b1f8600e472d807b11aa40d40888f31231202c421f803502920bf409640358c763f0c01c8e5b00f6235401a84d5206e130c81a81111e624a2421481731dae02740298fb7058e40cc199899a887f18ec7e1803509aa40dc1f1843e806b18ec7e181731dae00e472d807b11aa40d40888f31006a408c2599289016206640cd813706020fac4878d6f1fde39ac3a244b3813a16441f4819b060220d425940358072396c03d903502223cc431d8fc31a6634d401a83e90b4606640cd8b1b1a8500d601a83e3048a18ec7e184d5206e10fe26180391cb601ec46a903502223cc49448429231202c40b98ed7013a014c3a0911b15fa0ea47db8163858e40ca01ac63b1f8600e472d807b11aa40d40888f31251202c40b98ed7013a066458d8137029240b47db824107d6407c48780351ade3fba03dc63b1f86136c0cc81731dae00e472d802b070a0e2c0b1859100f61684811883529ba084c10c8221203e262c7f7407b87ca40bc8189039026e05cc76b80391cb600ac04e903b259e1b6437092050ca201ec03c8ddf076a084c5f190330f42072c1d74163871640bc1c29031063e40e409b863b1f86136c0b98ed70072396c04e806b087e2bb4811824502c640b47db8247029240ec79886ab020605e45888f72887f05cc76b80391cb600ac04e8649240a01ec1d983ea82c740c40b98ed70072396c04e806b048a40b41238171207622c47cc4039872218ec7e1816309aa40dc81a838d205e0e1c81c90311bae1b6434991b321ee3cc401c8fee82c7058c57f43d381ae034c05b841e82c718ec7e181990336058c24f83eb04e225ca0b1c0c50c763f0c81a81051ee606640cd817302c602e4668869b26e505ce0b983d30c763f0c586815915ed05ce31d8fc3161a05547988b1d1cb6040c7b98111206a2c6490f843f206e05cc12383112076187c81641738c763f0c58681551e622c7472d8111206a0e140818f73163210fc4b3814b1f6e05cc016806d204620d405292a8963b2c6431d8fc3161a052c0aa81592a2251341b883ea963318ec7e18b0d02aa3cc426d903502222c62586c63b1f8645dc72d819909b640d446a8111161a3cc258cd1771cb52c4e24080d682e705cc588d037087f10fc25d4b0d808e49ca57fd1b31e6118ee31d8e5b15fe3cc40878b03872240d257fc63b15c346cc72d463b822640d41c28aff00b605ec089903515c204347988bd51f6e259c818903702da028c05880f9085201b431d4aff80b605ec089903515c2259c81b816d021a3cc45ea80a301c63b5c818806b29d610a4058863b80a64614817863b11e12bf681a88d502223344798827f16452bde6998d350c3904ee09b813f02762ba47984ae19f862b8472d45598a2600142ac4aed9b3a377a574d51f1f6d2b9e0978fb695c705b40b490371ee610fc9314ae197aa043421f92891e612b7e21f8f7295b7328464f861c83b7138c0ed4ad78baa335a359c29f0d65277608689dc856b39c415a4987930e171c2ba83550a1107260e4862a95ab2b541a783b095ab0d545b04ad3a8361872568c253295d2b1e106823a957b060c4754ab79346427a453c461114d2aa68dc83571d3529c64ad8357158d246648c887c8ea312ac3a88e40949b117422c8826944b2984415818b154d27362ef9183272d146e00e9500857f17f414f8129057d001e1ef851b2af649fc00b80072a620db22d5c8011d3616ac14f94369357046c69387f7935624fa34dc2f704fe1fdc34d49ab9356273250ac00521b90dee1bd83fe9167175c45945ad823a1d8439e86bf094e0e6c359915519160ba42d6811927920b5a475c46711d527ae8b58381870235f24f2c1b901c127161798dd4938709fc9e8927a9383150474c49af800a4bfa4d6c00528e922960e281c3004d203615d85f505891f7e40692928d130bcc3448b0d0fbd21467f08e3f03e23f12421ca2516d9201e1ee88068fbf0bcc42147dd8fbe1f723d0d21909da0eba3cac05900e20f5c8f0478983ce48e2368c1eb114905860b28161016653a2357cbad031607460e88a5e8b3f167c6868f468b3f043c0898e1e8b1b00140a3c3570bf2051a20cc0510096491220bc49d01d2109c1fe8850828f10642b88417093a17640a386050ec21c943da833920c610920a3c571093a176422b80e9084e32bc2e48339141654340a34419882e0f942ec84f7023603845c88add216e1e2422b84270bba501a20bc0cf01a20f941ab85d909ee17f420b84190b1a0b142cf8abd065e4e8c1ab86d11caa1aba368d297017d167e2fe84f706ae0f9420b84190b1a0b142ec80d1019e1e8424e8da1065e167c0e686d1201e41b473e81f322511b4606880688b1b1634368441787ca0d5c24e84f70bfa105c20f85c90f2a0384175811a8f2b127420f83f90b92176416281e3102d105e06780d106ae176420b858d157a0cbc4f58795004d1b4606785d901c22af436847a18c221e824c5c11b0bae15b44c58ff92091262e00c9048877b0cfc7da81b9295e37d46d6857b03fe01cca4d8c9d07791bbe19f854d0ddd0a6622c84ab07de0a624c3c5d7132917de1bc85f7068125dea1f823521e1)))) (q (q (ReplayFast.packedGroup 6 0xccc9498647233243ac81a832d205d0cce6998d3504b90cb66eb83a92061053e0b180351bf21cc43239199029e408c123903b21d640cc196837f20610cb61918d54829f084c028821924da407a09dc0371e6200d421484412a823dca06dc0db0722396a06dd031006e3cc406d86470c9a4664348813b026e04fca638ed682770e2c8179039259e40ec571812481b7028c01b8f31005a00d494940cd806e3cc43418397019a408c1208245178903360b38125207600d4053818f01b640d40668385206103360b3806d00b20f7c06640db898643ac81780371e6202b401a80db0f9213143349037233212e4880842920620f7c4784125806a091c1299023016e40b206dc0371e62036c72d80a30cd60486875902e81b700dc7b98f31015a00d41c6902f0f9219a48d08fb101ab0e1c81840b7814e12d201cc00510c500de01b903101b640bc06a8039070e396c018841a8073192434980372062036c817812501aa00e41c383e307d2396c360903921ea00c476b80b7063a0cb41bb9033076a2e141a240b7806e40c481c8125007243d41f18387016e3dcc05880db205e03546998d35024217442e285cf153e3fbc706850d08b613ec4d34121806e40c406a803907c61b0476b864d0d2202dc7b98125098600d40908fc315263edc5f9813b08920f0c1be85f9259504ee05b8f73007202c4a8980d5024a00dc81884dd02434a248c484d509b23a7422582fb055d02de06d902f024a40d406a8039098600d405b80b31f6e46cc72d80310836191c32691a10d223eb481b83e309aa1b047e18a931dad02de06a80b71f6e04ec0908e5b0082034a090cfc301b640bc092903501aa00e42618035015e19343488a9302423b5a09dc0390276135481b413b816e3edc09290350072130c01a842f1f5a19ec87e86ad0c9a11b42028ae101aa00d46fc8ee11dad02de06d812501aa00e48698d0b01ad02be018957c806f036c092903501aa00e42618035006e101424a841f016e04ec7b9843129ee1c0c8d080af15cd04ee01c8037092a036c092841f016e48b407c4037806e0f8c01c403781aa1b0476b8369024a40d401c84c3006a00dc7b98431029e259c26a8fc315d22d8c5494037824a40d406d902f01aa00e401a88ad1cb637e432391991bae40dc26a93491f8604ec01b414f81aa049481a80db205e00e42618035086223c436e90fd0d2e02bc2388fb708b602cc94c40db824a0e3472d80d52a5a3b5c1bf9031009e40d401a8df90c8e19348d08697029e101406d80b101663dcc7db8431015d053e09290350072130c01a94f708da3dcc2149288824b00e458980d5824a40bc06a8ed702aa3f0c0a78fb702ce00e409b84c3006a46cc72d80310146240c0c7412581aa3b5c0aa8fc3029e3edc0b3813700720dfc0928163871a396a092c4c3006a028c0c7868f0d22192c09291eb1fdd04963ad83cf1a6634d4593822912ee408c80f89671c5d035606a8fc30666396c092803882930e2c81a4125813a04dc26180351bf2192432692050d22063c0b5902d0496091480f8a75204503561998e5b01aa40bc09b803902923edc0928f73251210a404e8053098613548758163206d049601a816f09aa136c81b90351f5a19cc8ce8125091643ac819433381aa0a1e1c6902e806f3edc22b80370072130c01a80ed12c237e41d990330c9a1a445498fc309aa462494485fb24760ea422640d5826e03541d983b5075a40ca06ac037006a03b457040399a6634d401c825d01a903b66fc809d124503561d6803980723b5c0238d6311ba2bda01cd03900720a1c8d980ed1cb640bc8198321006a258404e83b5026e485c27d8fef009a0352143cf73206603b48179039066640d414380470082013476b8e5b1fde383427d8f18866703b4817803507220e1472d903107ae12cc0b994c91e023b5c36e88351c1a43f4199925089670e1481884290866498c81b43cd848e408a143c2870852115c01c90f508890a1e7b9903301da40bc01a8287070e40c4a6486d90dba481487e80af1f6e0f3409b8149029e3f0c76b8037013e495a1e6c035070e40c4a6486dd21fa02bc7db803925c90a1e7b9903301da40bc01c80351cb600c41e6841b0c8e468405782868837396c01a80651bf220d470692511dad0f36076902f006200d409b89611dae05540a78fc31f6e45f4abe40ed806a0e2c1c6837f206a396c81880ed1ee610c4875903302e6532476b86dd2a5a43f4199c14f079903b601c9444802b46648d0836b002a03b2143d2e51f6d01ee03d8887111101ee2a08892807301ec01c9033025a40bc1908405006a10a4a2088dd1dae00dc1da83430d9e1aa48cc8651299237e481883871cb504b601a84bb29de40da01cc039075901ee01c837f083610741f58d331a6a01ec2ce861c80f740e487a85371162001455d40399a6a00e4096903106660d3424d902f1866170c2e683f90c1a0e1c1be8e5b269e0a1c03d910104a640dc587843e80f7170c30683f914c612cc03d8fc28967064481b843f97960d5c312412d807240d42028035025a3f0c1a9902f18660c7c1fc855d097240da1e6c0af1f6d04b601c8d35025a0cce1e68b08858f10c40b9d5391bf104b681a8035205e30cc1fc81911a6e4a2481b8fb71ee610bc7868dd680730ecc20280351a6a0e4420d8e5b205e00c401c83852062) (q (ReplayFast.packedGroup 6 0x396c01680131f86002481980351a6634d4190840b20721dbc7f7803f0c9237e4032841b1dae20d4024875512160e246b1403f806e3cc401d9035081600d40198e5b001240cc190802d20721dbc7f780131f861a4c3a7834307660ed476b939f026e052c06d87c880770e1400a4033870e00560049033006e3cc401a903107ae0054019803b026e00fc1c6902f072240d4213840b11e2215436c90391b7a1d3c43187c9053e554201fce5b006e3cc4016803b026e00cc004903320620c8c0098fc3006a05cc3c08ed70e9e052c7db80ad019100ee00a80131f8600fc26d84d509b240dc01d8009206600dc79880fd19a232bc7db848b0b0d00ee0098fc3007e136c00a8d331a6a00ec0098fc3007e13540cb84db05f6446a01fc01303323f0a01dc817006e4a5481a80131f863cc401a819701fa53ac9d3914d1f6e3a6c13d8857023e20e2019c42900263f0c01984db025900ce8189035085a40dc214812d002613547e14015a0623dcc019801508622c0a00ac0151ee600248199031299200dc798800920660c8c1eb80350db21b7468e90fd0746433c816825304964442019cf732062002481980371e6200d472d802d006600fca6440339ee640c42148433086240dc81a80131b4e3f0a00ac0371e623dcc0558009206640c41eb80131f8600d41d98033205e0ed476b80151cb6033481b84d51d9a00ea04fc005134d00ee01d88f1007f1b7437090fd0ca2463c9984015806e3cc4055800920660f5c0098fc3006a00fc5fa9265072204dc7db903502de10c43e480150cd100ce7b9903100663b5c0b18009206600d41c582c7206900ce7b98009206640c41eb80131f8600dc79880351a6634d4a96814b1f6e05bc0199023071a396c01680a5029210c494980150c8d00cea96804b14021d52009c0092066004c1eb90310066023e1bf902e806700cc004903300260f6c81d9035006e3cc40478e5b005a55f432686910c921a4c32385890132102c190834307660ed41cc8ed7049a091c80f8125204604dc6ab939f1fdd023e004903300260f5c06a4013811e40b40b58033206a00248198071006e3cc40658013207603b404f80b681db029c1e640b7802640ec047902d02d600cc81a8009206601c401b8f3123c21b8c369868b01ee3b5c01f80b7026e021c1d98387071a40c4a62902e816f05ac004903300e21b8c34580f71dae47843698035016e408c1c6903901da40ba07bc16b006e3cc401a813f016e0f32009c08f205a05ac0199035001240cc03880371e62004c065ce5b00a600b405191872af9004e143808f205a05ac0199035001240cc03880cb1cb6004c04fc05901a9004e004903300e200cc81a808f205a05ac0658e5b0026027c0538ed7204640e407686cf23324b3c06a40ed801240cc19080371e62102c01d8347068613ec1d9890b1fdd004e004903300e205ac0658e5b064200dc798840b007600d48f0926b188e19b436991f50d160d0c1d983b51dae00fc5fa9511026e084c05b87c92046004c1128207203d032e02980a3230e02ba047c033206a092c80f808f205e032c72d8053014602bc325956702ce05a47db8f7322de02e417e80f68197032c129903a81b702b47db40cb811e092c1229023203e0024819855f205e40e42c980d5259e145436f408f82c6028c01b8f31005a092c01990352afa1924902808f1dae04fc03c821d029e40e2047c6490e9e191c2c480371e6200b4125901f001240cc01a875b2a5a094c10981372076081c00980c8807333a444786b080670e2c0049033070a40c41eb805900e200d481783911cb6028c943864715c61b8a004c033070a00e476b80091f8600dc798813f019640bc01d8033006a036c1d9839101da396a01cc03900123f0c019838501b5002601b8f31019640bc01d8033006a34cc69a80091dae0f1426d838507d640c41c880591cb640e409d903b25d622c496783df0f563064047812082770f142ce8755298d048672d803523b61b848f08651014a0194811890b17c500260198391024201cc065902f006600d472d809d027a10f481b813b21fa002209ece5b0852032c8178033006e3cc401a90310fbe191c8cc91a111e202644b3933115bd048601b803301963cc40908fb7027a0e4472d902f007600d496480ec8243032c8178033006e3cc401a94eb1ee602ac6d39037024240c44b380cc82430e1401940cda4c210cc33d86e111e1032e1c5803280730f2c1e48af6806700cc35b8ed6806740d401b8f3100e600cc01c8fc3013e04fc0b69037019a3edc875902f081604847b980cb098612f2090d27d0759033601c8fc3006e3cc409f9035015a033433688e90241033634780cc807300e472d8035206a44348188df90c9a1a5c32486930c8e46641ca832d206e00dc79890eb032240bc214840b063e23c461b846f068e0f7c2a089cc807344348189035006e3cc401a838d205e40e420581451ee600e481b842d1bae1b6436e874f0d2e496c2378fb7053e334201cc4d5033243d42138038828b40c418f80371e62102c02c803300d600d40558431028a23c461b809911624cc446f824d0ce619ec80f86930d5a068c1a3920f08dd051636c874f028a1f220b6c395065a00dc7989035006a027c0b6813f098a063c1c6868f205e476c6eb80d4865b396c04e9033006e3cc472d802d006a) (ReplayFast.packedGroup 6 0x1e6c0a4833919aa371c54a413d800a04743af90d70ec21afc09d8a51154203dc5438a1517c237a4a8a943905da128c51d8aab152a29940a28395221a04f46268cc90932065408c930a8293047c2ba916b0f35051608f85750bae28541748067141604f209dc0bf028a04ec07b87fb000a18143b086f10ed21c0435f811f052e2b54322414581ee04ec5558a871542520453b413b954204ec08f946502fe09fc002811d04062a543af90d70ec21cf430885d71b2a4c3455c8ad509d63b7c3c888a500b904ee09d8499027b23342ee80f7150e2a84445882e8277001408f85d70c22265420185dd14ee03dc5438aa107e204ec0ca86010ec21bc435f848d0c82128c22b8e648277175c9048c26824b083417c82d6823f48fc08f8aab156603dc543882f0ea627f208fc11f000a03dc5438465156618143b0873d0e4a13f453b80bf09c6378c8d281b906724c342d99464823f03dc543846509862acc094829f09fa181453b87610ed21bc435f873d0e02047c0928339017e138c14b85b30c89049607b8a8708ca2acc094829f1059047e07b8a8708ca2acc094829f0a4903de07b8125023e00145558a77017e4b9c2d68aa0824b0494559849d02763fb454a413b823e2aac14b9443297e1e6a092c0f7023e2aac092813b152a04a414f80e103722b1405f413b824a04a414f811f155620bc23586050ec21c9495a813586721ed2092c11f155629940928a95105e062c23585db0c0a1da438084c909464ad44718339236e2ae2092ca65023e2aac417818b244e2a8208fc11f0e2e0494559922d06721774096c0bf000a3612092c6530e2e047e55080f70bba047c559914b06ae0a7c092898901c2197c05f4125853e1d84392861104fe160c1018a94823f452c3b086bf0e7a03dc53b80bf08064ea455c94bf139642641a89383152903de07b811e82430014891411f8936176461380e525cd03de002811d0ec21cf439285dd017e03dc5598de30a3e51aa07bc3e315aa0a5a077c1d5001103b605f833d0fd9035640e8ac902fe207405f80d5292220a400285fd058a138c08e87610e7a1d7c86b80db0af603b49e9824b252d03b62fc81e30f4d036e6bb80b70aca0ba440d81ff1a79035605f81b901aa20a427189ae81ab17f400282c51b3e36840bf85f9103a13aca018051023a1d7c86b80d50af635dc05b82e910361e9c158827f034e0ffa06ad40309d617e41bf8532819b098c3f640cb9e5a3cdc0f48e2281930fc4249403b80764c1205ec07f047502de1768958811f4a2407c80bd084501d6698807502360b148074075a8ca074403a826328cd01d69f08d3128ca01cea3a80be80cb24c40de89be807f00fc55d4033891211146f84017a26e005c14f893f002e019400491370d020a7c55d8517006620d40f882471cfd005e047806500120a240198e7d00ea005c773807320b1023e019820500ca00d442f85fb0bae012463e9051142e071c73881ad05663ddc223875b0725005e03a80331cfa019401a8009051213dc0d4926f11a63b9c845802b1bbe3c643238649212e468c34981dd03ae005c1a283b30752093401f407580ea0194019883510be023c44e82450e81023e0328033106a023c00e8025048a0ad2047c06510be00d404781c5120a4142047c0650d02234c8458075001200cc73e81ed106a00d489b81c704ea01240268247197e3d1484f85ab14123074205909b088200fc430407580ca00cc41a8245055901ce3b88dde80cb4d2c01a81a7006644dc1218249049e4a9c102806500ea0aac07a88b3009201340e28cbf00e60a7c49f4075806a4a9c0d388d3049e090c1fd8cc50a1209fc2ba831515b9019601a92a7034e234c124824f048601942848575062a4ffc56e4065806a4a9c0d3824f0492090c89b8505284a241407a8049009a071465f806500e60a7c55d8547158101ce773908520da41647a2910b2a0e04dc32c81351f75019612885a4806b00d4a47838b006a523c1f48edd06fe12f49a8403590b2017489b803500ca26c44d98971124a4d2c55d84e90afa01cc28685110b9e186c7f68981132e0fc403a81190e42250a039d13710b20174032934b157625c419c89b113661f8489387430dca0eda032d34b10b2017489b8c0d006601942c7803680cb00cc12382430d4d00de01b80651d1e07cc80e406583f207d472b4037a0f639d40fb9004806b44dc42c805d0066478c81585750672137c2758abb130600dc0398035136226cc4b887e10afa339c2b140378aea40ac275898300ba2aec8de823d04ae07fc01a89b1136650bc2be873d0e96166201acc0d0b1e1a9a019c38d006644dc16290f70a22186c42c91e32a2244dc02e850d09de173c0198069236600dc1878065003600d4108403782ca3b1201acb6f133900ce04790f710b2017489b8033071a524c8f182510486093c18a8034806745dc04790f710b2017489b8681006601a4022801f0a1a14448f1861b1fda010405b8161006e2f1c49f4037957609d41888c1d16de091c1d580ef006d02de74d80031e4a1b447a2408fa1ee523c1ae806880cb0b4c407403780ca303449f858b0a8e00da032c5df000a180445a8898807f42443eb403b8b0215fc4d44037a0a6429477b90bd03aa0ed45724035981a21e483740158b3e2142009c2472a79002600a808f007640d401b8f310066))) (q (ReplayFast.packedGroup 6 0x115c53f83e515323d945378ddb226a4e4a181c133016e2a9c1918a8d0bce02fc1498aa509c629741818aac864702fc1498aa509c604cc05b8aa714ba44dc55685dd0607001408e89af025a1d840dc83390e4a1cf41818a6f0b664c72181c3b30d3a116c2c68a7e852702dc553829326962a32149c0b7154e04cc2b894a514fe500c19c8cd5155a0e2c33240b7816e0a4c14f8aad126a151c5559137151a0f9405f84e90b0a02fc53785f315310a4e14980b706062ab489b8f64852702dc1818aad14ba28cc17785ed19ba1ddc3bc86f10d7a1c1c49a85470a8607546518aab154a0a4c2d79137096e1bcc5468a7f0b82486419c9119017e10c42c285228607152449a40b786062ab40bf8303155a04743b0873d14ba02fc27485850aca02dc86e81ff27de2922181c51314ba0c8c555832d2466321c9818a33149209fc05f8d950e7a1d2c1818224865b1dec31f83231556144c52e80bf1f660892191ca5d02660c8c8ab85bf05d64c72191c017226e2a3452e8a7f07de293425d8f65213a42fc99e860714664ddc84e82fd1385085e2a192af1a260fda099cafb003204ca0fdc21703f50c5605f84e3155a0c464f289ae858f0fe442042b587362a62159c54d12690ac61378ac684b309643f54173a13e05cc96f42ad869e0d8a155c24127fd0a1e0ea881100110896997859684230b148af42078afe1d420edd19b158105267628019101d050e39a93ec81cb32ac02e40cd884e105c62d8018802f005c41780e5029220c406a882903b6081c0a180cc83b7076c0a4c149292e03920a4c0e5029212dc41441498fda005c4178149105642e452741498cee03920a1c0d51052039400b882f0292050a072c0e51052035441888210556207c19f8017105e1fb42a68225043e20ac2f2858122a2087458387231032188c36491cb04222072112c0e510520354112883081cb1fb400b882f01ca207413182871062078ca384287a26e09ec14340e581ca089441080e5104a0fc400b882f0556207c89b821f217220ac78980be81cb1fb407284570bae0aac00b882f1062177402e929d0c62078c2a88a2317c20ab44018b57295a128c0e281c30c220b04424827f0b9a14c2156c8f31cc9039607282ad002e20bc3f69137050e087c24393ad105617d42c0881921860754128904c81cb0ab400b882f0fda44dc2a380e5050d0ab600b882f10620ab42a887ec855b20c400b8993105d0aae15583e3050d0aae89b81db8766005c417883101aa076c414428f87d2089689b8286802f08941f48017050d08961478017044a20c406a882907d252a4a7793810555089640f84b704490a3e67e883101aa20a41f4835f28060014415811d0ebe435c00b94ef143602fa00bd1371062035441485d70ada0fa400b84570c620fe414791650f0e50ec1058a9f01624f6200bd137055a20c406a882902fe0b1400b42ada26e20c406a882922961da438083e9104e15b4156837104e644b44b242ad81aa20a42b685d710062bbc16f949510350a1e4108827104629341f78287055a20a4158901708190ac619f83e5103d0ab6411856d0aa61bc488c833922d620ac05f85850ea10aae415800523b2281a143c82f1042208c526882703c61d4213dd3ad101a183a076c33f09c214fc8a88d610e4a13ca06ac5fd01aa02fc27180ed105e26bc0dc83e501c103b62a585fd017e035427180ed135e06e4384857701c1039610f882a81b7125c07240d59062207413d882b017e138c1ab8005023a1d843af873d21ae036c2bf80d5105d09ee05f84e310620d5c13d881d272e1d843af873d21ae161406d427b90624e5c3b3863f0ec21cf405f84e3000a177c87281b901da16142b281ff1bea270441740ed906217740768802844b20a43f6827b1056150c27083b3017e16141438831044a04741ab881d0ec21d7c39e90d701b50a1e13d882b017e161441484e1226e208c2f9882484f71fb441482ab105e0a1c2a7827b10610aae3f688290a9a0aac40e8263017e15fca3a859710621d2c3a4821f0e4a435c41391a52a86244419c882110464ad45d3428790520a1c06a88310be219948ab821f226e115c410882710464f9c2a9428787660a1a155c3b310520a1e112827b8cee087c89b8821104e208ca778a4d22824f5a112c52b106108762278d132421084617682ef017e206c43588188287207c0028aef0fda15d441387db017e15fc108859502861d3439987630c623aa4a52882a842315fc2ca874b0dd22e4c1dc4207819a052402e85d7092a48b428391b516ad033641185e1040e04dc1ac8005019a25543f6880303c6288a066c8230bc2207c3c18827270217fc2f48767019a1fc2103c82300ba0014103882722462092103c359092a32d4240804d07a5078e2bf80be83bb06545de41db903e076c9a7882b0bbe077445d80be83bb07741f1938083bb243c1f1863083b715142a5882b269e20a20ebc2f905fa05fa0e8c58507ee535c9b341c7838e0f641f090ac838f42a41ed90b4835b0a7407d419784de16920c8c8531121063e9ba850a807f0af401f417391623d420b7d509124d05b6436882882d30be4169416784824bb201fc03f0011058e2bf81da82c3537c62a9266829f1184255949e829312747f6414591ca3ae209ec0c71459047e51d81d5127903de09d90c101ee2a1c08f813d0af6) (q (ReplayFast.packedGroup 6 0x872259d1b300ed112e02d81f3089621f4189835c8897042c0898f5906263dc220dc41b0925019654780650966106e8f68ff280ef453410b913706120e04246801701fa2a445178a6b151e07542a1807708360194259844b02063daa20dd14d06e2106a03bc8c1000601dc4df83711e71124e2a186a2891b44cc2e0848d226e40ac249448d802e43d48a692a7042e12dc06b9137091a0c4c07e90f709c9123625b914d042e035c89b90f701fa2052238c54703aa414a1c0c471070244ca238d137042e45342388727255603ec246801721ee2052246c21707c60662238d137229a123402d84710965010606b80410cb512ce5178a91137e4ab45474471a29a44dc87a848d061211c410b8577002e08fc18991b307c60b6c4608a2f152229ec8e18292891b453487a9137061211c410b84b30aee08fc189848d01fe537c3fc88c0891b43d418484b30aee08fc189914d226e005c238848d0d763a7a259d1370927085c267447184920794953824306e20074010801701f601a441e89be8613085c8a69177092611c412481e5254e090c00e8308892744cca9785c121fe022c2ba90e888e345dc10b84710e4e4aac9289137229a03ec272801688e345dc89b821708e2120424682db008e196a246c21721ea035c245c017079b205418983cc8903453407e4471842e30fc87a9177226e085c8a68471062614ea238c6c12356008c07d8815104511be00b846f1c31047e08f81d5116e1604788411f823e2ae2237cf3502263c520d7c249035e30b2236c2f31e5d04f640c813d116d0c260428309010d11ae72f810501fa38aa22cc5bf2265113e89b8a908897042c0888efa879b0f3443e4217a772085c3328a90888f093c4f6415d82ba14ea21ed36523561c446c3876b0a15082e08d8c43041635ba211c699082f3c1c8d542b5a2ee43dc11f4217a772144c8a68a2f082e2a542119417056a15b44df8a8f042e02fa211d0f5082e2a54899914d145e075400b8423061e0c34150843d209a3de40848fca887b17042a18a8f07d24864149838d18f243ec7304423882e2a54899914d145e075400b8423148a0bcc820903d0a862a3c1f4820b0526119c53d4423882e2a5489985c10b8a453451781d5002e0b4c16a80ff0256106c2a18a8f24321e3c88a441ba09a3de4082810b1e7246cc7314417a26617148a68a2f03aa151c79782e905e629141698249098239947b2904e881b4aac6b744058532005a021d17700863602134c46104d1100e99480be87ff1724a878d0a87f702fc13b938107e717f41f4835e812b025448082e727ba283204ac5e305ce02520afc49d0c4e057ca758ff509020f6e1c6881487a738cc7ba83830a323e5a03dc07b111a22142a58aba879b0f4c4af83cd020a3c221e9ce1b0ffe07cc0f68f20879b257c8fb43cb9cc23ea21a0c3f906810f268c891568787060c0a743bd88c230c21dbc0bf000a378a1d5cde307ce27921d4c26313590e8e179947e873324bc06388968713116480b43818b8243fa1bdc93d06f6115c1c085f5090a154c37883890672446449743898bce12ac2b684290a12173ca0b82690ea2131c174857b0e3a0adc2d286ff01be53ac1208437276e0fbc4a74381890a15b41bd84570aa61bc41c0838922320ce41cbc5090b821bca1c4c94505de25721c0c45704d10dee22b84b724160a3e2558927051e24bc1f78c3086ef031c55e4371a54e26121b1c54b0b2906b605d81ac86bf03dc560435d80b6279a1aac5470ead0d4631e85b126790d3e30884eb0bae15d4a0e818f06f62b621a3c02f237e1e221a2c29f0239088e11192ec867b0bfc39b8196866752bc2ba8ea706662b44a87832319950ccea5783710aea486416085c71152094c191c01b04e631cc5618f56826704cc05b81df15560a4c5db83158526077c55580b7062a0a4c556829f026602dc0ef8aab04e63a9c00d94af00d215ec1f98323199631cc561832d849a37ea18acaa507ca0c52191c293277a2ab215ad2a7049237d2159c30f049e38ec72f810f0212386493a8e2a852704cc05b81df155615c490583e5226e28cc00b80fd14de2a340738293154e199433b89eb017e115c53f8aa50dd60ef2149ca33126a04cc05b81df155609cc2b881d5282e3de47b8854303ea07e45528f631c56071403441e185d207820efc0bf03be02dc9058aad04ef001492441df926a28cc1498aad04ee2a943638aa7026615d4a528277154a0a4c5568a330d8e2a9c27581330aea142419c8c050ec21bc49a58a7f151a077c88c4293826609dc5528575126a0a4c2f8916b070244ca149caa7052629bc15a8a32852704cc13b8aa5126a15d45198591283a0a4c8b58aa703ca15f40ea85470b1e414a149c27706aa2a9213bca33016e04a455685d505262a342f782b304ee0c8c5378677154e24d415ac2b512ad0c8e0998577093646d452482f30fc509de1598a8d064629bc5468a7f1532005c526832d0dfa09da196ca7f02661bc4181910911890c8e53f84e3149a3582149c0b7025244dc55640b794ba0a4c55580bf126a098c4d68aad226e02fc05b8a6f15320e6c1498aab151a3d946a58dda816f02dc49a43038de21afc06440b786060a4c55580b7154e15349a78aa4860729741498aab026602fc98e8ad502c62a92149c0bf016e2a9c1498aa506462a3418186650cee) (ReplayFast.packedGroup 6 0x332c0768077011a0a9450b853a80ef43d400180ed032a44cc2df8ccb034a0c4c8a68065085203f410f8393069601da076c38d21ee433203bd0f50052019421491ab0a0e24640d78898800701dc0018016811b087c8fd806480ef065487a8313229a087c01491b30a361c9c0f2853a800743d4187914d00ca10a407e821f0baa000ca728067054a0df401490f5003e1a6403483cc8007065487a8313229a019421480fd043e00ac014800322ee4e7c043808d1231000e241821f21ea45340018371032a0c4c032842901fa00ac014816f1b5a246402d80410b1e01dc51d8a35145628dc0768a2c80ef039c03b8837100207547bd416f80ca10a410f802b21ee108a0afc58f04a901de77f81e71df90106794813d106e46e40ea84928007065487a8313229a019421480fd043e00ac014808b0906046c0018f29027a20dc8dc80e703aa124c0888f6a800754240738041000601dc77f845d044226f2015c3e300ca10a425d802a8213323c4da4041aa0e06f48dc402b8baa010424f8cd7005645dc8d9863326e500ae0848065002e04cc23080410eba046c8a6842901fa00a40ad8e392a12111c015415b80ca43d400b813308c200a421483131eca212a020c065002e04cc0848029085245340ad94df01ae146c3898eb1008206642308e39251654240c191ae82b7019400b813308c210a48a680fd03323d940a2cf4d1f4604047f34109828a127c24d83e3021243ec899410980ca453406b8017026611842148f651e9a04f408483bc828b019400b83e30266118421485a91eca12ec6f7413f98aa06b42e9410988520fd413288f681b311742308a7e819b0c3c938402b81ce0d7471940298056019400b802908c20a4c33b8939096e24dc49984b1242a0fa449e4029819a042401580d9005218dc28d806508524534a6f80170cee0794493893901ce3dd40ad8403075e3e8206cce9f0b9246a2066c0cd00ca43d4015801701b20874073893307ea04246618e9f229a10a409f830f1f1e17bc01484b70cee24dc49c84e1133e0ce41ad8c3f1b020dc449e8f750a7e0a2c3c5413f9e063d7c40a8183027e45dc0a2829282b714641be8f96821300a48e340d98052225a015c01700520e6406b806508524534015892701ce03f4781402b802e019422e892e8053005c0328429229a00a422e802b12821f641f181951cca0fa410f80fd094624f44bd810926ca46cc1be80d9085625ac4be8f1312e904268a68065085203f40ca8c1d22ee2052015c49d0056108420a8426805746cc33b893900ca005c014846100560654149402b80ca005c014846100560a4a06ccf5d022638c2015c02b229a019421480fd002e00a425b83e9127a036429f893681b338d40898f608057019400b80290cee12dc2308429229a039c0858109128e25244a5819507d2057c49e91b30a7e3912014c029096e00a4332801700ca4534493893901ce00ac22391330b8203347d280d91eea3c0c28c93650e5a3e5a06ccfa51ebe031495b810d22ee0f4c77c8164819b01942148480805743d40328017229a249c0738429062603f40ca8f850526005c49380e7125e3e9414c828f0b2624f2014c16f125a0c240b780650852453401480fd1986036401582eb01a20332015c0d9005605bc1848201002e007c8a68065085203f433291330b82056c02694e9008e10f20adc81522ee011411740d9805200ac8a68065085203f4100801701b2056c6c383da82b70c248a68065085203f46618201088e0bac08d91330b8a170432e8217036d0366015914d00ca10a407e820101b2050e95891ce81b3005c06c8069102900ae032842902de1994010801b0046453c1048069235500a60328429229a03f4184813721ea0c04014830d1f0a00ac0d18f6b028645dc719815b045a1a147c041a3860243d4184830d1f0a084c09b90f71c66056c11a840e82873ae47c281b90e8e2afc11b402b8612046c7b5802905d2005c032802b04d22eb2015c309198605bc2ea8b88805308040b783eb005212648bb91b302c900a6014816f0af2056a014c937043a0c2400b8065005245dc02291b31d72109c7c88c1d067e0ed44ba814314fd00a618480170402330c18c802b1ed600a41098f5f026e38cc051815b0466089c75c8f8100f2068c32b8695037d056e1008017102a0c24661816f160a22a49b2871102b608be7c88eb9076a0ebc7ce402ba55643dc1188815160a35ba014c02900d238cc017802b1ed608bc75c430980ca005c073821da29a249a100d0f502de005c0328429229a1754180830f062603f40ca8309043a084c09b8cc31f1e3e141008f6b21ee38cc1c0840f8e723ae21c0c2350ea908066618137002e1d1475c917702aa052c3aa822d1c663d54100840e861310a407e8137002e046c10e8f6b1f0a2eb43a28eb922ee052c0448e331eaa00a4052806d1d464aa425484b91f450876073892682df175422c8ee302dd085e125948282df1cac98f407782363c0c79580e702dd019603293b912610196332821721ea453489b848d00ca06e439392a7255603ec2278077145e075400b8a8f102a0c3c1898493156247bc41d40778372016c51781d509262a3a032d137152243d48a6821700ee146c0f2913706120e04246801701fa28bc5358a8f03aa150c0328dad152a106c22584b31c1202fc2be8957076a))))) (q (q (q (ReplayFast.packedGroup 6 0x17ec2ec8027008a09248ac82c50c26024c102404587f2019495a8477008a0dfc8b440458262020402585fb0ac2019495a83f9107e0d2400e80cf004e03b409880cb0102012c2fd85d9089202340d985fb058a32b4122804529c239ac4d1811e811b46cc07f4065803a11dc1fc808d083e4aec032408d803a243c09e401d88ee243c065804b0bf60fe42ec8627018621348ae80e90c3618541ad808d1f820072098c477121e032c02585fb07f2176407681311bfe050c31380c301d2186c00e41438bb204c42fd804b07f203b40658dff10e20b1c0d98df5036209b417d815e826311dc48783f90c2a107c34382fb00cd03b623b890f009617ec1fc80f101ea04c42e392bf075a46cc076413188ee0fe407880f5121e012c2ec8d5f065e04c416384f1257604f630d8502826321341ad8026823f163c0b940ffa1d603b6102917100cd033624d87f281970fe42fd8cbf06b211dc14d92b5019624849ec40cb86b24ad465f890f0aea140a032c06501a5007627a8acf003a1ff2040c4790bf644ca025c08100960a0c23b884d256a03b406940818096032c1418081249e034c294922a809f1a64922404b80960a041418aea8097032c13f8081009e0144025841901da186c23c81650199032e065808108ee03b2040c3f90aee02041b0804d248903b61fc92bb0c36127420c8cbd0cea140a065c0cb08ea125443f40cb8502032c163819c8197172c07682810506009c30d80ff01a6032c19284bd245d03fe14082c681db2c140cc40cd88b6204a065c2a9053a0c5a061c349109902d622d819d058a010c0048fd71f7e38f47ec8ecb03d20ed44b8408d8716023400d802300420e7405a847d058902d607a84010bf64f62046c065018617ec350813080cb100407a85fb1d5603c4032808d01ae176432982fb07fe25b2046c06508fa01de07a82830bf6084472540658036008403290af01ad019603285fb1d56035c1a9845b00ee44cc021407788b617ec35093b91025019607a85fb1d5653541c1840101e2035c2ec835900ca008c5948205019a18aa032c5d901ea17ec20080f1033a18ac4b6404383021fa2020c4ed066d00ae3978018805304a443d40038cca43d40328003006e005c06c914d085200ac07e8029062646cc25d814509560a4a014c065000610a425f914d005601a400e81e500ca00a40018017006e036487b8041085203f44278429070e01dc8584041a29a00ac046804100d200740f28065000600dc00b80d9085200a41c380430a8612ec3128846808743d48a6802b00d200740f28065000600dc00b80d9011a010c21480fd236600a425d852f028a0c4c427408d805615b4046404180ca000c01b801701b2453421480fd0082039c7d2408da1ee338a020c02b0082010e021811a808301940018037002e03640159177005245346d69509203500ae020800300560faa03bc52d0a8e14ba020c017229a43d40328029000600dc020856d19c644cc214807701fa16fca0b808d01ae082c785815704e631cc44d8fcf03de07e4159407781b2005a020c037005600a40328429229a108c020802500ed01060158037008201942148423229a00a41b3801d00ef0794138853a8083453487a80650852010401b91330b7e46ac1c9936500ee02d2020c0fb004646aa01bc041028600da020c04500ca10a401480030082032c0ae84bf02b5032e01b849d226616fc001802b0baa246c1f54041806e127402092b1083e141c67f4041806e050c34c802b00a219940e681a70352067c01b849d0baa046c1098065085204dc0018029226616fc0d282eb0efe08c41c68963097e163c21483af0082032c40490650eb23a32065c4291ec901064f98e60806f00dc87b8040810f04bc88b4041806e010489985bf010e12dc8a68065226617c49538429255603ec05ac017011b00a487a881506261392043c727083a141c454404180ca10a447d8040806f019401b899f0c6e46cc21480418cca46aa01bc00321ea00dc014806508520e34020830d04860d6c04380d3016a02cc16a8b5702663d9423091de810f0e348a690f500560104121831300520d6c0438065006e1994001830d091610a407f94df035a0b543fc80cb134a02343ee40cb885212ac480408d8852477c0658461022253b423540418082000c12792d880ef175433282a480830e3403b403780ca10a400184ba802b434c95d937d0841000e001861b006e338c8a680650852005407e917700b6125424c80d7043e00ac01483e909b20e1c034801d00360794a898041248a02340b64037a1ee005600184cd01da005400184950932087c01490f507d200dc186824f0a7500de06b80290632090c12380371002281430f80ca81db136400140778a7600a200ac00309b201940158003099a00a48a680ed063210a448584950932186c10f8241048e108c1f4821f254e035c21491330b8a170416990e900ee03fc07d8017002a068c0b788c9023e04f417988e0823f035c08f846e8347035c82388371c463d4c79b416f885224742168d7880ef035c03b40eda1ea000c24a849901ae019421482a1102a0be45ab408d811a231c45f80bf117a1bbc466408d8b1e36e44cc8d7908ba07ac2188a091f5500de3538243006d01de40a80168007000c032842909821372001c21f0052019421490f50baa0c4c00191330b7e) (q (ReplayFast.packedGroup 6 0x29a405f8dcd14f90496092827f0c22175c098834500ba070c298875f21ae1cf409e8d95150504f65ca8203173d04c609885f5151104c6092873d0d7e09fc2eb86110ba60fb45348a83017e13a453e856921bd049635f80b9151229a41a78a7b043e29f405f8ecf14fd047ea19834481ff21840ea89f881eb28bc0ea8a9081e30dec49840e981d223fa076cb9f0afe2e82074c1c3041d03069d391b50182544a069d2d5026503362cd8a40817702fc9b480f681730a7c1a2897f168603da025c3e30c0500e602580388137012c468409980964aa204bc04b0c5902460258666810b012c337406d80961b8a030c04b23c101060208d9680bf4a9c4c1405b8ada09340cb404983fe3b1a020c4091919003617180d301d2091c02d83dd07b201041c28049001a0a9c221839f01f5003603083dd07b201041c2804904260934006805f00da021409f8f770176026a042d3cd013501b61ee83d9066a010202fcc671aba08646ba4049849a41a410990571c1608540369008808301041c2908c80830e148388041003602a405c8fbd0426093482d82191dd61d6c0428253214604dc850891521561a0c3258c2280830e1483891712142010402f8061070a41c46e7843b0886093482d8219042a3bac80980492291017ea7580fb1f7a0a24151904503da025c02f404180c20e1407c843b0886010402fc24d20b5010600f8dcf0426086410a8eeb20261d6c02081ce80b7018402d83d9042603346f0907501da03c477780f51e92017c7f1824d20be085480a8049287e2b0c1d3405f81220264086805f0c9a1a44256819281eb084c0788eef1bc2018402388dd0ed903c610c824d20bd03b61288e86819b0f741ec910d019903a625183e107ba0f6403080ed01d209741d640ed91ce0e140e340e99be60e146ee40d387ba0f840698f9b070a3e9a069c3d90946034c7ce83851f29034e1ee910d01a6091c7c140e38eca35ba069c0d3049a3dfa069c2130432085475b8f6900db012403640cda14e41cc0668eed0432093482e40cd84260032061c5910ab102ce74d829f1551024e1c8800280e3151c0a6406f8606325a035c17d095e1322025c04b00d601bc2ee804a80df1804002804a80d701ac03780710ec1023639283b680e31cf495c406f8f6615b49e9816700960014038806f20c1021e1068d3e80d71d8405f873d00de01c42b3404b811a1e6402587b7011a024c035879905c61e4a036c3c5011101ae0438ad7075a01b40358071168201bc76d82d11dd201ac038806f1db6093425e8ef30c3e3bc2043c79905ba1e5a036c0b3199e020c0368071010e0bac06680c30f861f043df8c8b0e1e1b6c63187c48187030c3d440cd8ae201b4038806f27a63ee41148ce30716478a061c06d00e201ac06187cb14fe313419f8ce081871e94036807100d6322c38786d50db60eec631833f0f8d021e05980cd01060a4c03880870185033603680710fa21ef43e780cd1916129c38786f70db61df466e87b904fe475416c82e904521f4c7578b650f55021e036807100d60ee404386e7275e1f32066c7bd05ba1eea061c7c5231a1efa059c1530baa02cc3ce861c8127030c04980b380e201ac66780cd016631aa066c0832522092ca0d40c380e201ac0378093199e48c494740b5890e000a059c39f22c1024e3ce8d4e811b1edc3d2808d000612143cf408d8f3a000c22b806d00e201bc62693270e1e0ce436d80bf18c61ea42b5916b0f55021e038806b00de31a2032c41306ad012e1728784808723d459f818716f900de93c8678804315dc0664015803a0f44010862700860d6c02580d30166007401b8065002a04a455d85e506920d6419c85d910265034a2d8c0d05d243bc0948abb0e46268c9084021809600dc00e8065002a04a4021835b069202340108027010e204a046c61b003a00dc03280150252012c0218359121e023461f823e811b09cc04640218042010c1ac835b0399012e02582eb006e007403280150252010c1ac808d981a163c1608ab6802b019401b801d176e0052040d277047d005648783eb00860d640328477092a020400a812525ad02060328037003a312a032c043010215c401b835b069211dc1fc808d012603a40678d5300ca038c1584093806e4d0c046c01d02fd020601b804306b20ce400e808102fe2ad2040c35f02fe2aec0ed836e806f11dc00e80372205010e95a8081109a0fe423b804d23a202c431b808d003a440c161922d033a243c1d7804321ee0bc2046c47727720234a20801d05820c6a046d22d121e023495a884d08ee020487b804d003a0fe4916890f033a440c161863723a20ebc05882f100870b0c0ce817f0322010c7ec4081803a020488194410c36243c42692b50d8208f4124922d010218dc1d786c1236602d2040c081121e48b4046c27307d50206a20861b256a243c42686c1047d019601394532975012e23b801d0c22243c30a94410d0e019c17f93b90b7e0fe42e585c7257e45942fb834104a60e0ca5787ee803b0fe402580cb003a11dc03280810bf6458c02880f500d203fa040c01d0bb2012c06580650bf60fe49104065a882213495a8615009a37fc438847707f24af40784045803a032c02585fb07f217646ff832910e20074065804b0bf60fe42ec84250c2a1a64567401d80ca4ad41a483f9107e007406781310102) (ReplayFast.packedGroup 6 0x14600980a5013a317a007c4a3000e004c007803d1b9231246c18d271b6e02940f9805109aa0fac1d980630c8e192432591990d9a4814349807d18e253446f383210686022c22b83851bb21e5439d94f5074205d40b885eb26e1022e30c86171be2102c1468ada80a3004c6c18c49000e349c0f980a51b6e003c01e85d70baa342418c80630c9e1ae4130821300e9010e08980a50bae17542ec816b060e0e940c98a57014204dc261846500a22434021840709f21042028cda518ca0e9413081370426022a01ec0f9187200f4612400f86fe001c0098c491b06349c6db8dd9014a07cc017800f09aa0fac03183b3079e1924638920500f9003e624802f0026360c0f986190bae176430b8d0902d601441eb8de7078e0c9c1df8c710e22003c56d40519892004c6c180a50131001e0288006816734ec8ba4079802607c40f78c2e800f001c03c85d70baa063c4d140ab8a322aea03dc5d702b501e603d800702ca004c2eb85d50bb20e146208d7b1b8602940fc80311846192432792050d7202ac64c8c3d1ade038c06b8d410162084c09b8cc104ce01e41808c6d05860a34144871f1a0102ae01885d70baa268c28983790156330408180168157004c6bd819101fa3504144815e80f7001c0b285d70b7a17542ec8457072601ec0558c3902d2305c20584090166041408784292502118c60d8c2129d60a840ca8c3505aa2d12055c5d70bb2103403d81130222042c2eb85d50bb2324c63a8c7b006202ac0cb8445110603f426a8181193614fc40241978bae17541bc89a281570a7c3d6837901f901ee2eb85d50bb201ec4188379057e21a200dc0130bae17542ec8d711912102c088885b057e20c2003c6190bb2185c0038385189237c400d8adb1ade02c4663810b002d006e00383851be210242148c49022217541fd8830800f004c30c861718920e4c6c18dc91bb200c418f801b15b6001c66381911a9202ac324957e8323004c2eb8617034e0924801811a8157004c6c180a51bb235240f68ffb1bfa09346b38775239a0a24aa8401b8026360c05285d70bb230f407180d71a9235bc10981372afe02a432491cd240a359c03c822918e1001e0098d83014a3764081894d0c8e46841e08df709a2001c144953b0852006a003cdd9031e001c9538d48800f040c0098d83014a253432391a1015607b40038b531bfa094c6db418f8b7216d40c3d43127a906060098c8905120a8c0af8c8282d3175c2ec840c81030a2418082ba80a3014400985d70bb2185c08d869918560d9c1e7808082cb05946cf415f83da5594abf415d8026236207cc031005e346a039c629140500ce2ea85d90889006e2ea85d90065004e2ea801b24d201cc009401b8026006c039c0051b3d006e00985d505820a7c68481690baa0b0414480730c32175c30b82a301f24a246a4801b25562b6c0348d271892028c4ee40138baa175c0ae80130fed05760af801384de16e42da85d5048609b400982c502b9057e2eb811b02be09c476a417d853e0b020b9c5391345057e2eb85b90b6a17540af8013134505be370809082d3331c00b86190c2e041c0808c4923662b6a0b2c5d50bae34c2039c073048616e4a46415d8b6a16f42ea82450482091c15782d312b630346dd41538bae176443d8065101501ce0a985d70baa268c039815302b9057e2eb85d5135505762ea858f181a37f20adc5d5134501ce0a980050b1e37f412b91d902b601cc605415b8bae056c2bf8c0282b700142ea8357068a1d9c31f822506bd055e3fb8c7e82a7090c13885d504de175c08d8ed5058a1fdc2da85bd048a0abc0bf414d88ce01ba0a2c0c7114501be253806e82870e6c9f2413f83aa3ce2024d4750afe439c12b8048827b15fc39f877917450286050822104cd04ae0998953053e4c5427e80cc821b072c20b405b8436210a008d13707d212ec008827100b503fe823886081e303fc004401181e217d4899847f00b6090c07885f5002215b40d5805b021a310c07c8245056d043607885f50a4e44ca078c56d027a0e5a05ec5e31201016e02d80778006387202dc0110ada06ac2d2838b049a144428494170b82094c89b8c4301f20adc30582bb02d217342eb8a170b8e2a7c1f48391263e44dc71b8f65002e0f2c73081031d19004603b913718f2005c09585c7007e332c2b6805b0022168411d88dd017a2b0c14885c1226e44cc1c8941701e239847218e37021a3a32008c12b09d617048998575052204bc01183e9226e0e14a0b8f65208e0042095c12f11de04ac09ec2bb071643d2095c8ef0bea0e2c899407787d204ca01fc12f00464a1201ac2530b49008e308941d025e15d42eb803f004609fc45584ed006a229489b8076806b00d401f4023807e00d4106812b00463a9a095c1c5025e15d4a29833d28e500fe01f88ef069615d40c7850b027a3a9ca29812b04460b6209ec03f11de31442ba8c3f056100fe01f85cf2a4900fe2e784eb0b8218442eb833109d6173c39b85c1025e15d42d2824305fa075c379803e81e30fa42c880f1026504c63af90d70ec21cf49ab8d9525e104be19985750bae52bc75383e505f60c8c569412584fe15d4092801b038a04c416c823d00fe04ba098c13109be04940e2805d0c224bdc76e93390d962a22098c1ff0e7a04c2092c12518fa137c13f873d25ee04ac16c81ff0263))) (q (ReplayFast.packedGroup 6 0x4dc0a58d511912334c16780ad0245003e029800e801b014c052800d07ba007c6e48db711e205e40b7401f87ba07e400f8da511e2049c611401f87ba02940bc809a801b02940298dbf1bb236a461181790c963df400680608037001c2dd85b50036113400f80350036001c1f28033005e014c00985d70bb237b46bd8daf1ba602940bc83dd00da191c1c98df1041207e440380630136350401684331b0e0b3463a4035800e004c30b80348037001c00986170b4a094c2da85bb0036114400383e9005e004c2ea85d9007a35b46d780391b6d00f62da85bb00361144003801306fe0fa401785d50bb200f4a958d710072370a01ec007005e006c01e81790b6a16ec22883e507d2014c00985d70baa176401880431be2331c6c1810b00e6016c052833f252629fc32384ad00d9010e003802f003600f42da85bb08a20f941f480130bae17542ec8043196635ec217807300b60cfc5cc829f06ad010e0178031000e006c01e81790b6a16ec22883e507d216442eb85d9014a07e46118f7d0132193c10983d90d3e030c08694e51a4213ec312403d8b6a16ec22885d907d2004c2ea8d7f1bda37dc01cc1f91319006e00380130c2e16941bf83e9005e1644129801b1afe37146fb8db3014a07e4611864f0d7209ac67483010336341200dc0070b2200bc1f480130c2e169401c837f003636946b68cf71b6e02940fc8c230c9e066c35c862e8037001c2c8802f00660fa400986170b4a00e406f8179007a00c400d8d7b1be202940fc94dd001a026200dc0070026185c2d283e9006600bc2c885bd0baa176400d8d091b0609340cd91c91ace1a241808251112a352200dc02f0062001c00986170b4a0dfc1f283e9006616f42ea85d9008633c412682510036066c8e48d511a5e1a246d1807900a21dd2021c03102f2164405281f918460264327869f0186175c2ea85d9264612b44c8855a807b0dfc00985bd0baa17646b88dc319f60934128819b2392356469c83010d12225201cc37f0026028c01c952b1ae2370c0fc811304a64a846d289070c9d00e600980391af637c40fc8c2304a6193c4838dae807313140994033805e001c2c880130c2e35ac6cd803319ea0fa401c8d97098a00f41bf8d8d0b4a367c05781f90c9e094c35c8ce91b1100f66cb8d9b0b6a16ec6c7844d085a2a3201cc0131ad6014c2c88617070a16946cf8d8f03f20f7412980391b1100ce003803307d2066a019c0130c2e05742d2402f800e16d42dd802f00663104228801e8067001c2ea85d9192200bc1c28454805f31140098c2f000e17542ec8617005e31046488429088230ec02c83dd071616946248c3911e2094c3708c3502f202440538c21243e4bf41288005015630a2017c013185e001c2ea85d90c2e007c2148409182e02c49798d6f182608fc612822107d227fa00fc5d50bb20fa4222400f82f20182003c013000e003c019801f072600bc6178c41184a010c0fa803c805f00cc007801f0726001c009802f1af634446b881f709f600f62eb85d50bb2268c4d3897906f22f72017c033001e007c1c98007007a175c2ea85d9014a07e403186472346011c01789a30a260de44c683e300f6269c4d08971067e346c8e98d3880f7175414f80e1057a01f2017c047000e007c01e80a5001e07e4031864f0d3e00cc1c985d70bb200bc28994b306f224f42c98d291b9613ec4348556808f001c0198d25001e007c6e184fb03f2175c2ea809e803f003c1bf801f0b7216d4128853300f5010e61284fb187100ce1c2801f04a20e1400785d70b7216d42ea8533134500be03d800e803f003c2eb85b90b6a17540b9400f800e004c007801f070a0e2c01e8dc91892360c6938dd9008e191c8cc802f085223c41ef82531bf900be00f8c49000e0e2c01e80131b06349c02386472332003c2ea85d9005e1344244402f870a37641c58dc9063e37dc1ee803306d9007e6f88c49000e007c021802e80fb004c735800923a63452023c1f3298100be0098d831a4e0e4c6ec81f3014a00bc0318647233253d48758de68087007c624800f000e004c1bf8d831a4e00f40f980a500c6191c8d191d3049e352200fcc49001e001c00986190c2e144c021837f2a56360c693803d03e6029403186490d26011ca72837d1bce007c18e807d15b6102c1a183b3076a31c43c6808880fb17649b24047800e010c1bf803d1892349c0098d8303e60294031864f0d721924902952b00a6003c30c85b90b7a185c214837508122b6c03e80470116093c6f38d490642068404b80a9004e092c0db407d9a4e004c6c185d70baa185c11f8c7100ea1fdc30183b300f9022e0098d83014a07cc1278d49068e0a24723830104ce0284109916d18e1010e0078033849e094c059400f8066003c2dc85b5070a061a019c00f031e003c0038c491be20dfca9583790066349c01780131b0602940f980630c9e1ae432686970d2219249028db70c32185c26183e30116010c56d840b022211cc22d8137074a096c3358d0918e2052c6724043818a010c26a92891bee10bc6634043805e004c6c181f3008636da045cd27005e004c6c181f31b6e186430b840915b6022c6d180438632010c684408b9a4e004c6c185d70bb2185c11f8c71044201f44b489f4801f003c2c78007002631246c18d271b6e37dc6fe80a503e600bc0bc83e10131) (q (ReplayFast.packedGroup 6 0x1b6010890f09762c140368bcb06ae2204312406da2ee1982031c00719ad017e003872b00424e242b9857700be0d5c88f405fa71215dc762405985824272028c0210083052401bc3572381008601b804100424e8201bc04100a212dc162803680a301041f1819b121e00841f183e500820d4c03a8d03090a12ec02880d100d2046c0098059011e38e202cc275175a1abc2538fe71fa2118412f404180420f8c487893b00b2017c16d91b30026046c25d804110621fdc5e58e532032042c9448f6c80830a7c09991230081017e49d802107c6243c22b838509763d9402f827f0c7234fc39b824901fd017e009813322e6203a02cc729000e0bec2b980210936285c938861c806f243c21c4021800e00dc0108391090a0b141028ee3093615dc021928480430d4c16d80590042196a02cc34d121100de24d8353010e00dc02c841e806f0e4422b805f0aee24ec1f283e3121e018c04186fb00da2f2c296829f254a095c01b406d8976198474f406385f621749388e9e80bf0f8c49d8353121e143c56a88ff22b6115c15687e710260d143b4870101a5016e09981211c9101662e48e9e80a3046c13a94ef02da09648004043800e46d2020c9bf00ca2a3a01ec0070c3900d61018012806745cc009c035226e00d400984b7007a482c0018487151600d40018457008200cc3a88132806700d4008803317d615fc5f44033806a000c22b84ab1a4612ac01a801109ee010c028858100662e8431a912a80a32bd489c8b9c808715ec2f3803500224cd41b4843501d9010601a801110e6219443b820710e9004e01a8013090e43d40098035090e000c27382ba8027001c54d80350026010401e800308ae121454582931eca005c53e945d1462323c07383ef148e10dc39586fd174a29b201ec03d14b5010601e8a5b241600d201ec035226e00f454d8035096e29f40208a3105de004455083011516005c073924104f6077a020c03d006a01040088a9a808300f454d8035096e02fc55080350bea29f42bf93ad226e005c0218314807b00f401a8a3109ce4dec0038041154200f45188315006a004c2b7853514da29f489b8a8b07124f5a020c9330a9a078c5a3874b0e921c9486b82dd148e01440ef8e411516004c05f801902c6469400a804114d9014601e8a31126600d40f18b4705ba291c3a490d70e961cf405f886b043e2a72021c2991515010619f8a7c807b24cc020803d017d010654e8035010243e201ec54303a100d6551803502fe00d4871803d148e00d416e8a5a807b00f4020802304fe2a8c1a2875f21ae1d8439e80bf1b2a010c54e4047860a4c3a021ca9b017e2a8c1a287610e7a1c9414f85dd007a004c2c6851f14fa550c5364041800e02fc55183450ebe435c3b0873d0e4a0a7c01e80130082277c308827f292a006448b856d13de36545079543142216344fb4041806a0b744f4403d817e2a84551803502fe0d143b3863f000a4da201acaa3006a04a401e811f15420f9401a803d09c20c44551403d808200f4551803502520d143b0873d0e4a0a7c2ee8013153a2a842c68a7d01aa1d4c536851f017d0106551803502520d143b08725113e0eda01aca9b008200d49c74041953600d455180130082010c00c8b2512a251f44ef4043954600140ee801280832a6c02083e91541010601a80130032291a01ac035007b2a8c01cc00512fe047201ac12f154100ce579801115f100be13f86ec805b310c4ce401b800e036a009c0bf11862d449af8a4705ca296c00d8a9b005a2a8c0978aa1126615440098b66805b04bc5508575241600b45188933017e163c54e805f0afe11c200dc8c305ca296c00d8aa300061214243847f002e29f409981451515006e27b935f148e006c0a0402d8aea27ac001401b91862d441a287610e7a17f41728a9b14b634fc05f81ff293620cc2bd94af06bd004e1a2875f21ae1d8439e827f1b2a02e454e400f88b606e41a287610e4a0a7c97d8de325e100360b181b4800f001c8d9801b001e003400380130c32175c2ea8617070e16949ea89a31bb2331c79f8ada8037003c0068007002618642eb85d50bb2185c2d291b3070e43dc15a93d500ea268c6cf8adb1a4e247c08b923d1a99003e00680130c2e1694007800d1be6004c6bd8df10b26001c87b8d2503ea24f2007c391000d003600390f7000e0e44007802d081210a4062801b001a17542ec8e9b088a001c2ea9177183a0b12016c01b000e004c2eb85d50c2e34943fb9177047d003e00391b30c2e004c007823f0036175c2ea81568037001c016801b072237c2016c02d001a15ec017811d0ece18fc019800721ee004c30b8153049a08e2019c457000e175c2da85d50bb216ec1f48387089a220c1b18868805f115c00385d70b6a17642dd82bf22f221a2016c57b0946007e0028be0803700342ea817c801f45dc003400d800e00341c88d97000e16d42ea85d90b761114214804129d202c41c38452801b0fa400385d70b7216d42ea83871b3e09440b94007801a0a44003400d805e001c2c880130c2e006c1c585a5001a35fc6e28df7014a308c0fc864f0d72004c6bf82531b6633a41358d050602487a006c0130c2e16941c5838508ae0f941f485910baa1764648842908aa037c129800d1ae235d46b6831f07ba05e41b586d923b6467400780a300a233c40cc824d1b46) (ReplayFast.packedGroup 6 0x5fc02d8029006604ca01cc007131d00be0038aa4803b001c4a9400f8072003c01780050046047449e87670c7e1654017800f0072008c49e801d0aea00ec2bf94a512f9011e009846522961da438087610d7e1bc409c401d803a1194019402f801e00742618019238d003e01c802f16aa0d940074039800e24da017c01d0986236c0194027a902004a00ec13307d2003e01c893c800f0d5c1a287610e4a0edc00385d1037217242e1802f00d20d5c14f8013001e17f404b80bf07360b1484b400786ae0d143b08725053e001c017807508b6007409a91ce803b001c017807508b6009c044801d04fe033c8c283450ec6003c05f829b011e02da00ec007005e01d422d8027019e461402f801d01120d143b487010ebe435c3b3863f053e005c14d8133008e0b7452c80bf000e4da472089890b1a3c7a023ca3f148a062c65d4027800e00bc03a845b068a1d84392829f026a4b1a007c02702520d143b08725001e152c01780e1037209f2013c027001e05fc1a2827f0ec6026405f400f805e003c046814108b60a7c1a281b90ec21c946f18b3b000e017c0238611005e02340a0829f08b606e41a287610e4a378c5c387f5003a4e9c0098b731ae62de2046c047001e001c017805f002a023459e8b75025203cc9d38b7b1ae6004a046c00700be0054023800f005e15c4027805b14b200140484047801e001c017805f008e005407b858d00b6001459a8b39023a1d7c86b808c8123117c59b408d9676004c2588a1a80b7020c175404782820a7c017845b03720d143b087251bc62c5c0098141068a1d8435f800700be00740178a6b0f6222f2007c00f0602009a007c00700be184400787f501ed003e017800700be00541fd8005023a1da4380800f16ea2dec023805a801f0c040bf811d0ebe435c3b0873d005e001c27b805f002a0244359808d10d6003c0a3852e812300bc003805f060200540bf827f023a1d7c86b87610e7a1afc39282e923aa0b4c08c81ff0122378c435949b0372187c22d8147152244f4009409196e62de492c8012811b2dcc5788b7880b72dd45788b7a800f001c1ab4027805e0332003c02f00b60d140468007004e1d8c066827f017e024404cc5dd0279024609d80cc804f0d143b08725053e009a003c08d068a1d84392829f000e009e19f869d0b4e04b2003c091068a1d84392829f005e017c07081b9000e378c1158d3f162d001e017829f068a1d84392808d01221afc0dc8de309fe346458b84df1702184413f93a70bf2009c08c800716f237040094097805e0382048c08d00b60d143af90d70ec21cf401780890bba024404b82dd167a341c1648832812f0b7459d4091867e04b2046c05b068a1d9c31f829f12de2a1a02dc07500be00bc22d80890bfa023402d82c5244a0812046c02f01120d143b184f7025609fc18a80bf011a023e29e8012811b29a4a5b8012811300bc070807583720d14046876080cb1194181402f86ae0d143b3829f00be15dc05f802f09ae0d5c05f805f053e15dc38480f6805f01941ab83450ec21c941db81b90e7a02fc02f84e3053e469419c85b30bfa02dc1a2829f00264a1413f8131264217e417482c5005d01961ab83450ec21c941db81b90e7a02fc02f84e3053e469419c85b30ece17f424b886f06be00c4942405f817e01d4094829f068a1d843928de303720224070805f07ce019202fc07502520a7c1a287610e4a378c0dc80e10ebe435c39e808f04fe365402f9311138d023e009807502520a7c1a287610e4a378c044875f21ae1afc27b89b705c24a2c04781332a2a4c8448991a70596051c6e0953e811f022403a8129053e0d143b087250755022604481e301ed022603a8129068a1d9c31f836301ed01d61ab93a1000a01d4a3c8add068a1d8439290b7036a550c9e140758026001408e93a1000a13dc2fe87610e4a022419c921127e6051c03a408997222b7491693410a42080a041c08f0c26020c11f9177011e184c04182390cf21954102808903920c641268a1281130c3ca0d40838c26023c922808322ee0222047d0f7040a023c03383ad0c2a1844010808321b5023e187830d039219541298a12811709b405a923d1a5647ca044c3ad1471021e063910908ba4eca040c47f000501f6253801280f7470400e87af000a23b203ccbdb000a0fec4764035956600d4543861100f246c498640798f4612dc0108073019634fc9d381ff0232004c29680791716303424840798a5a004c13f83450ebe1d8c86b807927d20e6c5c14079802614b49fd93e9180100d66038bbb096e032c5ef8c11068a09fc01a407384fe18440748d5a80db15dc24b803c800f001c0604069800e211202fc0070e55016e003922280a3001c771404f800e3fe2020c007141500de003856e8063001ca064027800e174a012cea11171008667e890f0026017c01083e300b6008402f881280430f8c440805f09360d4c012842507fa00849b9808300f1009602f8021121e12ec440843f0082243c010843f0976009c02f82c1004a15dc08d900d006e1fda012c02106a6243c0b082c11f164224180802501a204dc24d80691cf600c40c68fdd02aa0f52020c2ff00e5009e1a980410936014438280d1019e009c02f8021009e01e2028c05f0aee15cc02840418042017c041806d0ae6010203cc037101d01ce1618a712105)))) (q (q (ReplayFast.packedGroup 6 0x455d403f8002354a01dc001101d00e60008ec4806f0004409403580024f82019c001268500c60008a96805f000453c402d8002299a015c00114a500a60008a3c804f0004544401f8002233a007c001127d002e0f1835e800f09240f2824f28f5001624b80428003001c00080b900550006003802700020d940194001802600ac0138029000e0004308802d008a04bc01840018026007c01583450ed21c043af90d70512009c01483010016001c002800f1132084c06583fb062a4c84a8a8cdb29c601ac000401f803e2264016c02b004e00a4003827f274e0bdc23d93d126920adc2e0802d01c9007e01580270052002c003812f019602f43cd801e805700a4003802b025e00ca015c007004e008402e802b254e002c00785fd005e006416080f0805f001c013802100ba00ac1ac800b001e00bc0098373007600d442683fb22e500d61ac9219009a232a017c02b000e009c010805d0016003c01b856d035600b2015c007004e002c00285fd297e4d2c015809509760162015c00b000a001c013802100ba4d2ca5f85fd0052003c00c8c43058203ec40890f7106a09140dd4027800e002c01c802700564d2c1fd402b800a177430087690e021d84378934b005629fc5cd84c6805700ac0094027817e001408e87670c7e002c013803526d20a5a013c2770016009c14b800700162924002803909d615b4628816726b604743af90d70026129ca8a857b1b8e1dca013c007007213ac017800b000a0b7c01f8c51008e27544e9802713a1011ea01811d0ebe450c2ee82f31bd209e42bd829503a62ea201fc00b052d00e60178005001e00e401f804700920f9408e875f03b2435c0258b2f143d012ea3e857f13c20e8c4eb4049808e00fc01c800715aa1552023c03f007200bc0148007001e011c0978ad529564b9a023c00507ca04743b3875f0dae450c023804b295601244e289da809728844ec94db13c5011e002804705be05445984047823a1d9c36b94ab07ee2b3201fc039005e002c0148007000a003c02e81b9254e00cc0979049007604743af90d7007e011c02585852a2a004a025c00505be2b2c0ea81fa808f001402389d90c86278a023c11d0ece1b5c024804711f101261fb89ce808f04743b0873d00260e6c9d4403f807e27ec50e802713e100fe16f81d9163e009c58a403b949200ec16f8a1880770b7c75d4033800a17f408e87670c7e00ca01cc005001617f40038039004604743af90d7017e0d7ca25807d026500e6005800f003200d401bc8612956309a01ac00b0032001c2b683e50942010a017c02f068a1d9c31f8005017500ce4b7835e806309fc1a2875f21ae1d9c31f87610e7a00141018a9110d63a645ef402f8052001c097800b026602fc01782df137a0f940099481137500be099812f0602001401780130062290c00c88be806311941a287610d7e1bc4144913b26423fac6e0402f826604bc1738047137900a6014817f0016001c0178b9100462b540668315017e0d940139314805f00a40058007007e2e42014c0f702fe0d143b3863f000a25ba005c0290016001408e87670c7e0fa433e4029805202fa015c575269645ac1fd93ea8053001c1f48005001600a44c38575002600ac30894fd005e177400785fd06be52ac2bf94ad0582005c05c888b119100be002811d0ec21cf42fe8a8506be0124534402b80160fa407b92cd000e0fa40058575130e017401589ad0afe095c76390f7049a198ca7e92dc8057001408e876100261cf42ee92e7259a26b42bf82571d8e2d5c0ff888b21ce22f2014c00b250a05fc003800b000a047413f80b90261007603981248017001c00e805d21ee001c00585fd01160b1424c82051995002e002811d0ece18fc00783f32932002c1f9401d801e0fcc00e947d017d00761f9800715aa002e002800f00160654a6989c8801727241d489b8800f002c00e8007223d002e05f85fd001609dc1af400b87d20074005800725ad00060c280008017002c1f28571003a116c9cf82b0801700a40174001823a1d9c352800705c20bd436186c50d2a021402b80530002002c0e081fc8053001408e875f21ae17f400995150afe0d7a00ec005000e0074018811d0ec21d9c3af86bf0c7e00a40158033006e4e9c08c8013007200d49b48bfc806b18846e0857f006900e6002811d0ec21afc0038bfb0e1a37045ec8015175d00de05f801d006200a40158005023a1d7c86b80070bfa0d7c099891100f601e2019c01d006200e4015c005000e06541954029806200a4045804a8053001c4c78007000a04743b4870100522fec00984a700562ebc00a81888057119426340298026001408e875f21ae17740188007003a17f40148bfd135a341c12b81e08053001c002811d0ebe435c3b08031003a5454990857f05d200cc595802b006e03845bf8029039a52042e8883f176100de003806500422ec2019c00717fa2c041799321002500c6007801d006203dc1d480be806300740bf83450ece18fc003800516b64da45ae401d800e00c44a98031000e007404591c08063007424c8031006e001c301941e803b00e4017801d02fe09cc009817f000a17f40f09320803b00e400e802f006e0d1413f801300531d8c00384a704064fec9898029002a2dc41cd8bd880532ebc1cd8b6a803b00e4014801d000e016c23483148053) (q (ReplayFast.packedGroup 6 0x1c6486b8cdc80130144023806700d20024541406980a2011c516406780a200cc0348a91145e0026033800880d3002c033801f02660144019801709a61c6c3788dd1018a41546d38f42803f002c09980510066019c2558045152224c4517800983aa0bbc00f800880cf0e44028401f849e090c953801e8017014c02840038006002a025c00300950076001801c8023000c066400180220002032c0031449018e00188ae80c3000c942405f80060e3a02ec0031721016e23e800080b3000400186f280af087c00040558006487a029c4870001014687a8000809f44cc000404d8bea0002024c5f10001011e2428000808b000c52c40438006295a020c00314a900fe0018a60807b000c532403b800624aa01cc00314bd00de0018a28806b000c51f40158006295c00a84c308ae0b74521827f00c60b545348119002602fc253931a806711fc00040318002119c89b8a7a805f44dc000402da75a0002015c4e70001009e0018a5705de28b200ac015117d009606e80008047000400184850791006600182ba802b000c97a40058bca179c548400380020054001800521f2008c53985f514560a1c49640058002000c00a8017016a04cc0028a69003212ac1f782b9077a28aa011c60b0001000e00080bf003202d4099800308ae1a340094019800202d40998005002a0094001845714f629ac00c8011151e0cfc05f8143002500660008025152a482c51780bf00322a44274857d06aa24c200cc001004a008c19c800514f60054535833f151e02d48b58575137e0b9c00c88c08047000405a8133004a2a540028a7b002e000c22b920b12620e441c2838b004603f4547854d19b23a147c9871b020e132a011c0011afa008a00cc01905be2912011c001004a2a4449885470006482c51780f5050e008c0d7846d1489008e1c59042802b00040118027016a005414b80010046009c016802b016a018c4db8133002e482c084402d800202d4011875d004e018c8e08001016a00ac00b802300c61d74013802505be046c494920b037a153407e8a2701ce3dba015c001004602d40318027004a291416f89be802b000400a8cde804f020c0284023800200940028023002e035c013802b0022482c87f885909be4a9c05f802d14f6230454a8a91126228bc0638547027d00b600b8025000a00b4541892f150e28b42a380e703aa03f47bc402d8002005c05a8133005a2334464857d053100b60008017016a04cc0018457030600b488480870dea28dc51d86d70bd6151c2be80330a3900ae0008017016a04cc0128005151e2a040a288c6804f000400b80b50266008c0128005269e482c5478a81118e00ac51a402387ca00040128005016a04cc00b8023152a2a1c0a288cc8047005c00280d7004e008c017854d1c0a00c2019c0c70306442437c8d1f0cfe10cc08a4031800243e405a8133004a23043ea88c8805f225c016c001016a04cc00b8025028a24c2011c001002e02d409980250572008c4988897124e00ae0c180868047000415c8003016a04cc00280d7002e009422b854d0046230445b83ef0056128c450912b0dfe1c74264817b0722235a015c0010572009407e8001002e009446082b9116e039c05a813309563ea2011c0c70045009e0008017000a009453d88bf016a04cc1e180be804b020400040238986001406b854d002e060c0cc8f1c802b000400280030c22004c24380810976005406b80230cc253ec2db88fd0049008e0498000802b4894000920b010216fc30580fd0026000c24384bb000a19843048015004618ac08085b726ca0ec462c8714804700040408003090e12ec330817700aa0c3c18980670caa0e5490e867107ba10cc03091db06d60c749384005800a0002005ca9514ca002c51d4021a1f2000200ac4b10029007e73b900703e6419a00ac4a710cd003e03b8000801b1994000c001007600340008038801b000401a800100323174625400b88c212ac1778350800b12140014001800200ac1af4001800a00bc0098591001e000400a8027017e002c69884a4800b004c2bb801f017e00340028132803f004c01b803f010601b40998021004e05340224015805e16440078001017e002c2718015006217cc009400f805a007c011835f001e02fc1af802f069e00c4014d42d0025008e011801e801f007c05f800f0086151c274858106aa4da4014874b0e9209fca13401f808e004c2ba835f003e04cc01b803f01060102016c98700560d7c099801f002500ae01e8023007d007e05f800da88e00bc0068ad5009100360009447005e1644006802b05c2007c6988162801b00b40138001288e00bc2c880331a620032019c033003d012600f80bf005a009c019c377008900b6a238021005d008e01e8033007a00b42b880230c2201040998049004e004c02682d705a6046413f870b0051013630885710082533a025c0d7033a1f948dc8f1a808f00fc01e803a8047008c027803d008e00ca011c5710496008c1378238804701340dc80bf00460004009804b0232009c01783f10a01012e01e80330496012c16c805300fe03aa029c023050a0732026c61100a20132027c571009e013601e803280970fa40cd803d87ca52bc139857104a631cc01e824d1d8d00f6041803d02b20cb2024c047060200ca023c05b0a6a00fa000c0011569011600088308087) (ReplayFast.packedGroup 4 0x6e02d801b005628ba00dc023003600ac516401b817e179c00d862300ae4cba00dc45d003600ac51d80291455006e3bb801b00c21afc37880c9002500860118026803b00640168023026600743cd8021125e00ec49c846703161794023c6b500250086011801d02660084541806500d1008603580bf003a1e6c010800b04fe01c4131807480630064033401d8046015c03a813303160074034892e803b008c02a806b00ea015c099818b004a098c03c854d006200749a78a8106762a3c0238033009500c6011813301b200c200ec06b004a01540108057026601d40c5826300f21534005807b00462a04265801d0e3501ee0c584cb0e361bc489d801280f3002c01082ab1fa5008600c802d026601d40c5800f006601dc8a3802080ef008c9614075803201ac0278023008600b40998033008a01ce0f1829880db115c027406b8046006401e8a87005a04cc0c5806991d6004a033c02d0265015602e80518056002a023c14d002500fe0c5830b190900d62338132803301340054007800e0a2400c402580aa0032010d37f0089007e08c848f0025002e00c8007804a014401980fd000d002616a80130232229a003c0210016014401981330012011401b8017007600fc0778c8f000e00d2004c00b003e04cc004892700a2115c00b818b0992))) (q (ReplayFast.packedGroup 3 0x8c021845700a600cc0018133008a154c37893d707ca0102001c017005e008c00380510006007409982e9003e006c02180770316002200dc00700a204cc00e8003003e006c039803c8037001c0288133003a000c00f82e90316002402881330316001c176801b14a1002613f8008803f008c174804514f60bb40c58a45003e4752001c1330042000c014802b05de0112015c073026500a601b8a2f0316006e0a780be800f001c00d401d804600d406c8a7a8037008c014801d003604cc5438467005600bc54a402ba482040468740298036009c017813304d2011401f82631261009e005804d00d9006e00d802b00bd) (q (ReplayFast.packedGroup 2 0x5c099802f001a001c0c5800b0032013c22b8005001e2a448ec8046801b003422b80bf005e015c00381330092005c0c5805d00b2009400784bf27a6008c53d800705ca004c4608c7900de529c7f2400f8046001c0c584570aa6343c37882e907ca00549eb80090021001e00380018002000a003c039001e) (ReplayFast.packedGroup 1 0x1c0018027000a0004557804900ae04cc0178059151e005c0318d0f05ba0ba40048a4a800b00c4011800300022a040178a8f23b21012001c00300a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40643 : (runProg 6 (evenMask 217) (s40643,get4 s40643 0) p40643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h63 h64 h76 h84 h87 h90 h100 h104 h109 h116 h117 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s40643 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4765 u76 76) u84 84),Z7519,(R u1 Z3 1)⟩,⟨Z1032,(R Z5277 u109 109),Z1032,Z1032⟩,⟨(R u121 Z2125 121),Z5844,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6713,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z292,(R Z4886 u76 76),(R Z7737 u28 28),Z292⟩,⟨(R u121 Z1276 121),(R (R Z5376 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 Z2279 100),Z6116,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3443,Z6852,Z3443,Z3443⟩⟩,⟨⟨Z547,(R Z5029 u109 109),Z547,Z547⟩,⟨Z1606,Z5496,Z1606,Z1606⟩,⟨(R (R Z2585 u54 54) u58 58),Z6334,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3722,(R Z7043 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z770,(R Z5155 u84 84),Z770,Z770⟩,⟨(R u100 Z1846 100),(R Z5743 u117 117),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u63 Z2830 63),Z6524,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨(R (R Z3979 u76 76) u84 84),Z7234,(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4789 u26 26) u76 76) u90 90),(R Z7576 u116 116),(R u65 Z31 65)⟩,⟨Z1088,(R Z5307 u117 117),Z1088,Z1088⟩,⟨Z2185,Z5970,Z2185,Z2185⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6744,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4917 u84 84) u117 117),Z7776,(R u7 Z337 7)⟩,⟨Z1373,(R (R (R Z5394 u26 26) u90 90) u109 109),Z1373,Z1373⟩,⟨(R Z2396 u109 109),(R Z6164 u116 116),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3506,Z6892,Z3506,Z3506⟩⟩,⟨⟨Z615,(R (R Z5069 u84 84) u117 117),Z615,Z615⟩,⟨(R u1 Z1666 1),Z5549,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2638,Z6378,Z2638,Z2638⟩,⟨Z3763,Z7082,Z3763,Z3763⟩⟩,⟨⟨(R u1 Z814 1),(R Z5176 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,(R Z5765 u109 109),Z1893,Z1893⟩,⟨(R u104 Z2914 104),(R (R Z6564 u28 28) u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R (R Z4277 u26 26) u90 90),(R Z7281 u116 116),(R (R Z4277 u26 26) u90 90),(R (R Z4277 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4821 u76 76),(R Z7603 u116 116),(R u65 Z63 65)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5329 u26 26) u90 90),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2224,Z6014,Z2224,Z2224⟩,⟨Z3337,Z6789,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4943 u26 26) u90 90),Z7850,(R u65 Z431 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5415 u26 26) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z6218,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3608,Z6925,Z3608,Z3608⟩⟩,⟨⟨(R u30 Z664 30),(R Z5088 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1732,Z5608,Z1732,Z1732⟩,⟨Z2668,Z6434,Z2668,Z2668⟩,⟨Z3806,(R Z7133 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R Z889 u26 26),(R (R (R Z5200 u26 26) u90 90) u109 109),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u104 Z1952 104),(R Z5789 u109 109),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2955 121),Z6608,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4527,Z7407,Z4527,Z4527⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4865 u76 76),(R Z7676 u116 116),(R Z163 u36 36)⟩,⟨Z1199,(R (R Z5347 u26 26) u90 90),Z1199,Z1199⟩,⟨Z2249,Z6060,Z2249,Z2249⟩,⟨Z3385,Z6815,Z3385,Z3385⟩⟩,⟨⟨Z497,Z4970,Z497,Z497⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5441,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u57 Z2509 57),Z6280,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,(R Z6990 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5119 u84 84) u109 109),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1756,Z5644,Z1756,Z1756⟩,⟨Z2738,Z6472,Z2738,Z2738⟩,⟨Z3859,(R Z7200 u116 116),Z3859,Z3859⟩⟩,⟨⟨Z958,Z5230,Z958,Z958⟩,⟨(R u7 Z1997 7),(R Z5812 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),Z6658,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4741 u76 76),(R Z7459 u116 116),(R Z4741 u76 76),(R Z4741 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4773 u76 76),(R Z7524 u28 28),(R u1 Z7 1)⟩,⟨(R Z1047 u23 23),Z5282,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2140,Z5860,Z2140,Z2140⟩,⟨(R (R Z3118 u116 116) u128 128),Z6718,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4892 u76 76),(R Z7745 u28 28),(R (R Z296 u69 69) u72 72)⟩,⟨Z1341,(R (R Z5380 u26 26) u90 90),Z1341,Z1341⟩,⟨(R Z2291 u76 76),Z6126,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3452,Z6878,Z3452,Z3452⟩⟩,⟨⟨Z553,Z5040,Z553,Z553⟩,⟨(R u30 Z1620 30),(R Z5513 u109 109),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2607 u116 116),(R Z6342 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3733,Z7055,Z3733,Z3733⟩⟩,⟨⟨Z776,(R Z5160 u84 84),Z776,Z776⟩,⟨(R u100 Z1853 100),(R Z5748 u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u63 Z2842 63),(R Z6534 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R Z4105 u117 117),(R Z7253 u28 28),(R Z4105 u117 117),(R Z4105 u117 117)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4793 u26 26) u76 76) u90 90),Z7585,Z35⟩,⟨Z1108,(R (R Z5314 u26 26) u90 90),Z1108,Z1108⟩,⟨Z2189,Z5978,Z2189,Z2189⟩,⟨Z3317,Z6750,Z3317,Z3317⟩⟩,⟨⟨Z387,Z4923,Z7820,Z387⟩,⟨Z1379,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1379,Z1379⟩,⟨Z2406,Z6176,Z2406,Z2406⟩,⟨Z3519,Z6897,Z3519,Z3519⟩⟩,⟨⟨Z625,(R (R (R Z5074 u26 26) u84 84) u90 90),Z625,Z625⟩,⟨(R u65 Z1694 65),Z5572,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,Z6398,Z2655,Z2655⟩,⟨Z3780,Z7088,Z3780,Z3780⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5183 u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z5771,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u57 Z2940 57),Z6574,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4291 u26 26) u90 90),(R Z7290 u116 116),(R (R Z4291 u26 26) u90 90),(R (R Z4291 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4830 u76 76) u109 109),Z7619,(R u65 Z67 65)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5333 u26 26) u90 90),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2233,(R Z6022 u116 116),Z2233,Z2233⟩,⟨Z3352,Z6794,Z3352,Z3352⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4947 u26 26) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u30 Z1449 30),Z5426,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6232,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3613,Z6933,Z3613,Z3613⟩⟩,⟨⟨Z679,(R Z5096 u84 84),Z679,Z679⟩,⟨(R u100 Z1740 100),Z5618,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2675,(R Z6442 u116 116),Z2675,Z2675⟩,⟨Z3826,Z7159,Z3826,Z3826⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5204 u26 26) u90 90) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1959,(R Z5793 u109 109),Z1959,Z1959⟩,⟨(R u121 Z2959 121),(R Z6622 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4603,Z7420,Z4603,Z4603⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z4870 u76 76),(R Z7690 u28 28),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R Z1205 u23 23),(R (R Z5363 u26 26) u90 90),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2258,Z6076,Z2258,Z2258⟩,⟨Z3412,Z6825,Z3412,Z3412⟩⟩,⟨⟨Z509,(R Z4983 u109 109),Z509,Z509⟩,⟨Z1553,Z5470,Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6292,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3672,Z7003,Z3672,Z3672⟩⟩,⟨⟨(R u7 Z710 7),(R Z5125 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,Z5710,Z1765,Z1765⟩,⟨(R (R Z2744 u54 54) u61 61),Z6492,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3863,Z7208,Z3863,Z3863⟩⟩,⟨⟨Z973,(R Z5239 u109 109),Z973,Z973⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z5819 u109 109) u117 117),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6668 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨(R Z4749 u76 76),(R Z7484 u116 116),(R Z4749 u76 76),(R Z4749 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4778 u76 76),Z7536,(R u1 Z14 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5287 u109 109),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5869 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6731,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4899 u76 76) u117 117),(R (R Z7752 u28 28) u116 116),(R u7 Z306 7)⟩,⟨Z1359,(R (R Z5385 u26 26) u90 90),Z1359,Z1359⟩,⟨(R (R Z2319 u46 46) u61 61),Z6136,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3472,Z6884,Z3472,Z3472⟩⟩,⟨⟨Z561,Z5049,Z561,Z561⟩,⟨Z1640,(R Z5517 u117 117),Z1640,Z1640⟩,⟨(R Z2612 u116 116),Z6358,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3739,Z7067,Z3739,Z3739⟩⟩,⟨⟨Z782,(R (R Z5167 u84 84) u109 109),Z782,Z782⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5755,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2878,(R Z6544 u28 28),Z2878,Z2878⟩,⟨(R (R Z4189 u26 26) u90 90),Z7268,(R (R Z4189 u26 26) u90 90),(R (R Z4189 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4797 u26 26) u76 76) u90 90),(R Z7590 u28 28),(R u1 Z39 1)⟩,⟨Z1115,(R (R (R Z5319 u26 26) u90 90) u109 109),Z1115,Z1115⟩,⟨Z2198,Z5988,Z2198,Z2198⟩,⟨Z3321,Z6757,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),Z4930,(R Z7828 u116 116),(R u65 Z415 65)⟩,⟨Z1390,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1390,Z1390⟩,⟨(R u63 Z2413 63),Z6188,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3545,Z6903,Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z5079 u26 26) u84 84) u90 90),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R u65 Z1701 65),(R Z5581 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2659,Z6408,Z2659,Z2659⟩,⟨Z3787,(R Z7097 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5188 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z5776,(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u57 Z2947 57),Z6588,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4301 u26 26) u90 90),(R Z7297 u28 28),(R (R Z4301 u26 26) u90 90),(R (R Z4301 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4836 u76 76),Z7631,(R u65 Z71 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5337 u26 26) u90 90),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2238,Z6032,Z2238,Z2238⟩,⟨Z3359,Z6802,Z3359,Z3359⟩⟩,⟨⟨Z484,Z4952,Z484,Z484⟩,⟨Z1487,Z5432,Z1487,Z1487⟩,⟨(R u104 Z2485 104),Z6248,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3633,(R Z6949 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z685,(R (R Z5107 u84 84) u109 109),Z685,Z685⟩,⟨Z1746,Z5623,Z1746,Z1746⟩,⟨Z2684,Z6450,Z2684,Z2684⟩,⟨Z3830,Z7169,Z3830,Z3830⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5211,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z1965 104),(R Z5798 u117 117),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2963 121),Z6632,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4663,Z7441,Z4663,Z4663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4874 u76 76),Z7712,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u87 Z1217 87),(R (R Z5367 u26 26) u90 90),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R Z2267 u36 36),(R Z6094 u116 116),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3422,Z6836,Z3422,Z3422⟩⟩,⟨⟨Z518,(R Z4987 u117 117),Z518,Z518⟩,⟨(R u63 Z1563 63),Z5479,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2547 121),Z6306,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3708,Z7024,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z719 7),(R Z5146 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1790 u36 36),Z5719,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u126 Z2813 126),Z6502,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3875,Z7216,Z3875,Z3875⟩⟩,⟨⟨Z980,Z5263,Z980,Z980⟩,⟨(R u57 Z2089 57),(R Z5826 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R Z6694 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4757 u76 76) u84 84),Z7494,(R (R Z4757 u76 76) u84 84),(R (R Z4757 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4784 u26 26) u76 76) u90 90),Z7561,(R u1 Z18 1)⟩,⟨Z1079,Z5293,Z1079,Z1079⟩,⟨Z2171,Z5960,Z2171,Z2171⟩,⟨(R u126 Z3205 126),Z6735,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4907 u84 84),(R Z7763 u28 28),(R u7 Z315 7)⟩,⟨(R Z1366 u28 28),(R (R (R Z5390 u26 26) u90 90) u109 109),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2390 126),Z6154,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3500,Z6888,Z3500,Z3500⟩⟩,⟨⟨Z599,(R Z5064 u84 84),Z599,Z599⟩,⟨(R (R Z1656 u94 94) u128 128),Z5542,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2623,Z6368,Z2623,Z2623⟩,⟨Z3758,Z7075,Z3758,Z3758⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R Z5172 u84 84),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨Z1874,Z5759,Z1874,Z1874⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z6556 u28 28),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,⟨(R (R Z4263 u26 26) u90 90),Z7275,(R (R Z4263 u26 26) u90 90),(R (R Z4263 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4816 u76 76),(R (R Z7595 u28 28) u116 116),(R u1 Z43 1)⟩,⟨(R Z1124 u94 94),(R (R (R Z5323 u26 26) u90 90) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2214,Z5998,Z2214,Z2214⟩,⟨Z3326,Z6779,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4938 u26 26) u90 90),Z7839,(R u65 Z424 65)⟩,⟨Z1427,(R (R Z5409 u26 26) u90 90),Z1427,Z1427⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),(R Z6196 u28 28),(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3550,Z6913,Z3550,Z3550⟩⟩,⟨⟨Z653,(R (R (R Z5083 u26 26) u84 84) u90 90),Z653,Z653⟩,⟨Z1712,Z5603,Z1712,Z1712⟩,⟨(R Z2663 u116 116),Z6418,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3800,(R Z7105 u116 116),Z3800,Z3800⟩⟩,⟨⟨Z864,(R (R Z5195 u26 26) u90 90),Z864,Z864⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5781,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2951 121),(R Z6596 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4359,Z7337,Z4359,Z4359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4861 u76 76),(R (R Z7650 u28 28) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1193,(R (R Z5343 u26 26) u90 90),Z1193,Z1193⟩,⟨Z2243,Z6048,Z2243,Z2243⟩,⟨Z3376,Z6807,Z3376,Z3376⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4959,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1498 u94 94),Z5436,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u104 Z2495 104),Z6260,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3644,(R Z6969 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z693,(R Z5112 u84 84),Z693,Z693⟩,⟨(R u100 Z1752 100),Z5638,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2691 u36 36),Z6462,(R Z2691 u36 36),(R Z2691 u36 36)⟩,⟨Z3837,Z7189,Z3837,Z3837⟩⟩,⟨⟨(R Z940 u23 23),(R Z5218 u117 117),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u7 Z1992 7),(R Z5803 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6646 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4734 u76 76),(R Z7447 u28 28),(R Z4734 u76 76),(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4881 u76 76) u109 109),(R Z7728 u116 116),Z268⟩,⟨(R u57 Z1248 57),(R (R Z5371 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2271,Z6108,Z2271,Z2271⟩,⟨Z3428,(R Z6844 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z5013 u109 109),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R u87 Z1581 87),(R Z5485 u109 109),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2570,Z6316,Z2570,Z2570⟩,⟨Z3715,Z7038,Z3715,Z3715⟩⟩,⟨⟨(R u7 Z725 7),(R Z5151 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1799 100),(R Z5734 u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2821 u117 117),Z6512,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3883,(R Z7225 u116 116),Z3883,Z3883⟩⟩,⟨⟨Z989,Z5270,Z989,Z989⟩,⟨(R u121 Z2112 121),Z5838,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3059 121),(R Z6704 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R Z4761 u76 76) u84 84),Z7508,(R (R Z4761 u76 76) u84 84),(R (R Z4761 u76 76) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4768 u26 26) u76 76) u90 90),(R Z7520 u116 116),(R u1 Z4 1)⟩,⟨Z1041,Z5278,Z1041,Z1041⟩,⟨(R Z2131 u109 109),Z5854,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6715,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z293,(R Z4887 u76 76),(R Z7738 u28 28),Z293⟩,⟨(R u121 Z1277 121),(R (R Z5377 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2280,Z6118,Z2280,Z2280⟩,⟨Z3445,Z6853,Z3445,Z3445⟩⟩,⟨⟨Z548,(R (R Z5032 u109 109) u117 117),Z548,Z548⟩,⟨(R u30 Z1608 30),(R Z5503 u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6336,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3725,Z7049,Z3725,Z3725⟩⟩,⟨⟨Z771,(R (R Z5157 u84 84) u109 109),Z771,Z771⟩,⟨(R u100 Z1848 100),Z5744,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2833 63),(R Z6526 u116 116),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨(R (R (R Z3985 u26 26) u76 76) u90 90),Z7241,(R (R (R Z3985 u26 26) u76 76) u90 90),(R (R (R Z3985 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4790 u26 26) u76 76) u90 90),(R Z7578 u28 28),(R u65 Z32 65)⟩,⟨Z1103,(R Z5308 u117 117),Z1103,Z1103⟩,⟨Z2186,Z5972,Z2186,Z2186⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6745,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4918 u84 84),Z7797,(R u7 Z339 7)⟩,⟨Z1375,(R (R (R Z5395 u26 26) u90 90) u109 109),Z1375,Z1375⟩,⟨Z2401,Z6166,Z2401,Z2401⟩,⟨Z3509,Z6893,Z3509,Z3509⟩⟩,⟨⟨Z620,(R Z5070 u84 84),Z620,Z620⟩,⟨(R u1 Z1672 1),(R Z5561 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2639,Z6380,Z2639,Z2639⟩,⟨Z3775,Z7084,Z3775,Z3775⟩⟩,⟨⟨(R u1 Z817 1),(R Z5178 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,(R Z5766 u109 109),Z1894,Z1894⟩,⟨(R u104 Z2920 104),(R Z6568 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨(R (R Z4279 u26 26) u90 90),Z7287,(R (R Z4279 u26 26) u90 90),(R (R Z4279 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4824 u76 76),(R Z7610 u116 116),(R u65 Z64 65)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5330 u26 26) u90 90),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2225,Z6016,Z2225,Z2225⟩,⟨Z3339,Z6790,Z3339,Z3339⟩⟩,⟨⟨Z436,(R (R (R Z4944 u26 26) u90 90) u109 109),(R Z7851 u116 116),Z436⟩,⟨(R (R Z1445 u76 76) u84 84),Z5420,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2454,Z6220,Z2454,Z2454⟩,⟨Z3609,Z6926,Z3609,Z3609⟩⟩,⟨⟨(R u30 Z666 30),(R Z5089 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R Z1734 u36 36),Z5610,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2670,Z6436,Z2670,Z2670⟩,⟨Z3808,(R Z7134 u28 28),Z3808,Z3808⟩⟩,⟨⟨Z897,(R (R Z5201 u26 26) u90 90),Z897,Z897⟩,⟨(R u104 Z1953 104),(R Z5790 u109 109),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2956 121),Z6614,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4531,(R Z7413 u28 28),Z4531,Z4531⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4866 u76 76),Z7682,(R Z164 u36 36)⟩,⟨Z1200,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1200,Z1200⟩,⟨Z2252,Z6068,Z2252,Z2252⟩,⟨Z3386,(R Z6816 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z499,(R Z4971 u109 109),Z499,Z499⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5461,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u57 Z2512 57),Z6284,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3661,(R Z6994 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R Z703 u94 94),(R Z5120 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1757,(R Z5647 u117 117),Z1757,Z1757⟩,⟨(R (R Z2740 u54 54) u61 61),Z6480,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3860,Z7202,Z3860,Z3860⟩⟩,⟨⟨(R u87 Z961 87),(R Z5231 u117 117),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5814,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u57 Z3022 57),Z6660,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4742 u76 76),Z7475,(R Z4742 u76 76),(R Z4742 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4774 u76 76),(R Z7527 u28 28),(R u1 Z10 1)⟩,⟨(R Z1049 u23 23),Z5283,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2151,(R Z5863 u117 117),Z2151,Z2151⟩,⟨(R (R Z3119 u116 116) u128 128),Z6719,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4894 u76 76) u117 117),(R (R Z7746 u28 28) u116 116),(R (R Z297 u69 69) u72 72)⟩,⟨Z1352,(R (R (R Z5382 u26 26) u90 90) u109 109),Z1352,Z1352⟩,⟨Z2310,Z6128,Z2310,Z2310⟩,⟨Z3469,(R Z6879 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z555,Z5042,Z555,Z555⟩,⟨(R (R Z1631 u28 28) u64 64),Z5514,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2608 u116 116),Z6348,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3735,(R Z7058 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z777,(R Z5162 u84 84),Z777,Z777⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5750,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R Z2848 u23 23),(R Z6536 u28 28),(R Z2848 u23 23),(R Z2848 u23 23)⟩,⟨(R Z4121 u84 84),(R Z7254 u28 28),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4794 u26 26) u76 76) u90 90),(R Z7586 u116 116),(R u1 Z36 1)⟩,⟨Z1109,(R (R Z5316 u26 26) u90 90),Z1109,Z1109⟩,⟨Z2191,Z5980,Z2191,Z2191⟩,⟨Z3318,Z6751,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z389 1),Z4926,(R Z7821 u116 116),(R u1 Z389 1)⟩,⟨Z1381,(R (R Z5400 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u63 Z2407 63),Z6180,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3521,Z6898,Z3521,Z3521⟩⟩,⟨⟨Z631,(R (R (R Z5075 u26 26) u84 84) u90 90),Z631,Z631⟩,⟨(R u65 Z1695 65),Z5574,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2656,Z6400,Z2656,Z2656⟩,⟨Z3782,Z7091,Z3782,Z3782⟩⟩,⟨⟨(R u65 Z845 65),(R Z5184 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5772,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z2941 57),Z6576,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4295 u26 26) u90 90),(R Z7292 u116 116),(R (R Z4295 u26 26) u90 90),(R (R Z4295 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4832 u76 76),Z7627,(R u65 Z68 65)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R Z5334 u26 26) u90 90),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2235,(R Z6024 u116 116),Z2235,Z2235⟩,⟨Z3353,Z6795,Z3353,Z3353⟩⟩,⟨⟨Z462,(R (R (R Z4948 u26 26) u90 90) u117 117),Z462,Z462⟩,⟨(R u30 Z1450 30),(R Z5427 u117 117),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6236,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3618,(R Z6936 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z680,(R Z5097 u84 84),Z680,Z680⟩,⟨(R u100 Z1741 100),Z5619,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2677,(R Z6444 u116 116),Z2677,Z2677⟩,⟨Z3827,Z7160,Z3827,Z3827⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5205 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1960,(R Z5794 u109 109),Z1960,Z1960⟩,⟨(R u121 Z2960 121),Z6626,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4623 u109 109),(R Z7421 u116 116),(R Z4623 u109 109),(R Z4623 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4871 u76 76),(R Z7693 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1207 u23 23),(R (R Z5364 u26 26) u90 90),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2261,Z6080,Z2261,Z2261⟩,⟨Z3413,(R Z6829 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z514,Z4984,Z514,Z514⟩,⟨Z1554,(R Z5473 u109 109),Z1554,Z1554⟩,⟨(R u121 Z2535 121),Z6296,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3675,Z7016,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z713 7),(R Z5138 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1787 u36 36),Z5711,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2745 u61 61),(R Z6494 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3864,Z7211,Z3864,Z3864⟩⟩,⟨⟨Z974,Z5240,Z974,Z974⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),(R Z5820 u109 109),(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,⟨(R u57 Z3032 57),Z6672,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4751 u76 76) u84 84),(R Z7486 u116 116),(R (R Z4751 u76 76) u84 84),(R (R Z4751 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4779 u76 76),Z7546,(R u1 Z15 1)⟩,⟨Z1076,(R (R Z5288 u109 109) u117 117),Z1076,Z1076⟩,⟨(R (R Z2162 u46 46) u58 58),Z5954,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),Z6732,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4901 u76 76),(R Z7753 u28 28),(R u7 Z308 7)⟩,⟨(R Z1362 u28 28),(R (R (R Z5386 u26 26) u90 90) u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6138,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3489,Z6885,Z3489,Z3489⟩⟩,⟨⟨Z564,(R (R (R Z5057 u26 26) u84 84) u90 90),Z564,Z564⟩,⟨Z1649,Z5519,Z1649,Z1649⟩,⟨Z2613,Z6360,Z2613,Z2613⟩,⟨Z3754,Z7068,Z3754,Z3754⟩⟩,⟨⟨Z783,(R (R (R Z5168 u84 84) u109 109) u117 117),Z783,Z783⟩,⟨(R (R u100 Z1868 100) u116 116),Z5756,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2885,(R Z6546 u28 28),Z2885,Z2885⟩,⟨(R (R Z4191 u26 26) u90 90),(R Z7270 u116 116),(R (R Z4191 u26 26) u90 90),(R (R Z4191 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4799 u76 76),(R Z7591 u28 28),(R u1 Z40 1)⟩,⟨Z1118,(R (R Z5320 u26 26) u90 90),Z1118,Z1118⟩,⟨Z2207,(R Z5992 u28 28),Z2207,Z2207⟩,⟨Z3322,Z6760,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z418 65),Z4931,(R Z7830 u116 116),(R u65 Z418 65)⟩,⟨Z1391,(R (R Z5405 u26 26) u90 90),Z1391,Z1391⟩,⟨(R u63 Z2415 63),Z6190,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3546,Z6905,Z3546,Z3546⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u65 Z1703 65),Z5584,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2660 u116 116),(R Z6410 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3789,Z7098,Z3789,Z3789⟩⟩,⟨⟨(R u65 Z854 65),(R Z5190 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,Z5777,Z1924,Z1924⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6590,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4303 u26 26) u90 90),Z7300,(R (R Z4303 u26 26) u90 90),(R (R Z4303 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4857 u76 76),(R Z7632 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5338 u26 26) u90 90),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2239,Z6036,Z2239,Z2239⟩,⟨Z3372,Z6803,Z3372,Z3372⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4953,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1495 u94 94),Z5433,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2487,Z6250,Z2487,Z2487⟩,⟨Z3635,Z6955,Z3635,Z3635⟩⟩,⟨⟨Z687,(R Z5109 u84 84),Z687,Z687⟩,⟨(R u100 Z1749 100),(R (R Z5628 u109 109) u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2687 u36 36),Z6452,(R Z2687 u36 36),(R Z2687 u36 36)⟩,⟨Z3831,(R Z7170 u116 116),Z3831,Z3831⟩⟩,⟨⟨Z917,Z5212,Z917,Z917⟩,⟨(R u104 Z1966 104),Z5799,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2964 121),Z6638,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4683,(R Z7442 u116 116),Z4683,Z4683⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4876 u76 76) u109 109),Z7714,Z247⟩,⟨Z1223,(R (R Z5368 u26 26) u90 90),Z1223,Z1223⟩,⟨(R Z2268 u36 36),Z6100,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3424,(R Z6837 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z519,Z4989,Z519,Z519⟩,⟨(R u63 Z1566 63),(R Z5482 u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2548 121),Z6308,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3710,Z7026,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z720 7),(R Z5148 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,(R Z5721 u117 117),Z1791,Z1791⟩,⟨(R u126 Z2815 126),Z6504,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3880,(R Z7217 u28 28),Z3880,Z3880⟩⟩,⟨⟨Z982,Z5266,Z982,Z982⟩,⟨(R u57 Z2093 57),(R (R Z5828 u109 109) u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3047 121),Z6698,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R (R Z4758 u76 76) u84 84),Z7497,(R (R Z4758 u76 76) u84 84),(R (R Z4758 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4785 u26 26) u76 76) u90 90),(R Z7562 u116 116),(R u65 Z21 65)⟩,⟨(R u30 Z1081 30),Z5296,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2177,Z5962,Z2177,Z2177⟩,⟨(R u126 Z3207 126),Z6737,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4908 u84 84),(R (R Z7764 u28 28) u116 116),(R (R u7 Z317 7) u23 23)⟩,⟨Z1369,(R (R (R Z5391 u26 26) u90 90) u109 109),Z1369,Z1369⟩,⟨(R u126 Z2391 126),Z6158,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,Z6889,Z3501,Z3501⟩⟩,⟨⟨Z602,(R (R Z5065 u84 84) u109 109),Z602,Z602⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5543 u109 109),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2632,Z6370,Z2632,Z2632⟩,⟨Z3759,Z7078,Z3759,Z3759⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R Z5173 u84 84),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨Z1879,(R Z5761 u109 109),Z1879,Z1879⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z6558 u28 28),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,⟨(R (R Z4269 u26 26) u90 90),Z7277,(R (R Z4269 u26 26) u90 90),(R (R Z4269 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4817 u76 76),(R Z7596 u28 28),(R u1 Z44 1)⟩,⟨(R Z1126 u94 94),(R (R Z5324 u26 26) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2219,Z6002,Z2219,Z2219⟩,⟨Z3328,Z6780,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4939 u26 26) u90 90),(R Z7840 u116 116),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5410 u26 26) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6200,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3572,Z6918,Z3572,Z3572⟩⟩,⟨⟨Z654,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z654,Z654⟩,⟨Z1718,(R Z5604 u117 117),Z1718,Z1718⟩,⟨(R Z2664 u116 116),Z6422,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3801,Z7114,Z3801,Z3801⟩⟩,⟨⟨Z868,(R (R Z5197 u26 26) u90 90),Z868,Z868⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5783 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z6598,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4411,(R (R Z7360 u28 28) u116 116),Z4411,Z4411⟩⟩⟩,⟨⟨⟨Z141,(R Z4862 u76 76),Z7667,Z141⟩,⟨Z1194,(R (R (R Z5344 u26 26) u90 90) u109 109),Z1194,Z1194⟩,⟨Z2245,Z6052,Z2245,Z2245⟩,⟨Z3378,(R Z6808 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z491 u90 90),Z4960,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1499,Z5437,Z1499,Z1499⟩,⟨(R u104 Z2498 104),Z6264,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3645,Z6976,Z3645,Z3645⟩⟩,⟨⟨Z696,(R Z5113 u84 84),Z696,Z696⟩,⟨(R u100 Z1753 100),(R Z5639 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2692 u36 36),Z6464,(R Z2692 u36 36),(R Z2692 u36 36)⟩,⟨Z3840,(R Z7192 u28 28),Z3840,Z3840⟩⟩,⟨⟨Z941,Z5219,Z941,Z941⟩,⟨(R u7 Z1993 7),Z5805,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,(R Z6648 u116 116),Z3018,Z3018⟩,⟨(R (R (R Z4735 u26 26) u76 76) u90 90),(R Z7449 u28 28),(R (R (R Z4735 u26 26) u76 76) u90 90),(R (R (R Z4735 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨Z269,(R Z4883 u76 76),(R Z7732 u116 116),Z269⟩,⟨(R u57 Z1250 57),(R (R Z5373 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u100 Z2273 100),Z6110,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3430,(R Z6845 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5021 u109 109),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u87 Z1584 87),Z5488,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2576,Z6318,Z2576,Z2576⟩,⟨Z3716,Z7039,Z3716,Z3716⟩⟩,⟨⟨Z758,(R Z5152 u84 84),Z758,Z758⟩,⟨Z1805,Z5735,Z1805,Z1805⟩,⟨Z2825,Z6518,Z2825,Z2825⟩,⟨Z3884,Z7226,Z3884,Z3884⟩⟩,⟨⟨(R Z992 u28 28),Z5272,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u121 Z2117 121),(R Z5839 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),Z6708,(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨(R (R Z4762 u76 76) u84 84),(R Z7512 u28 28),(R (R Z4762 u76 76) u84 84),(R (R Z4762 u76 76) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4770 u76 76),Z7521,(R u1 Z5 1)⟩,⟨(R Z1044 u23 23),Z5279,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2136,Z5855,Z2136,Z2136⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6716,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4889 u76 76),(R (R Z7739 u28 28) u116 116),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1279 121),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z2282 100),Z6120,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3446,(R Z6861 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z550,Z5036,Z550,Z550⟩,⟨(R u30 Z1609 30),Z5510,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2593,Z6338,Z2593,Z2593⟩,⟨Z3729,(R Z7051 u116 116),Z3729,Z3729⟩⟩,⟨⟨Z773,(R Z5158 u84 84),Z773,Z773⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5745,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u63 Z2836 63),(R Z6528 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R (R Z4059 u26 26) u90 90),Z7244,(R (R Z4059 u26 26) u90 90),(R (R Z4059 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109),Z7581,(R u65 Z33 65)⟩,⟨Z1105,Z5310,Z1105,Z1105⟩,⟨Z2187,Z5974,Z2187,Z2187⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6746 u116 116),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4919 u84 84),(R Z7817 u116 116),(R u7 Z340 7)⟩,⟨Z1376,(R (R Z5397 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2402,Z6168,Z2402,Z2402⟩,⟨Z3512,Z6894,Z3512,Z3512⟩⟩,⟨⟨Z621,(R Z5071 u84 84),Z621,Z621⟩,⟨(R u65 Z1689 65),(R (R Z5562 u109 109) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,Z6386,Z2651,Z2651⟩,⟨Z3776,(R Z7085 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u1 Z823 1),(R Z5180 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,Z5768,Z1895,Z1895⟩,⟨(R (R Z2926 u116 116) u128 128),Z6570,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R (R (R Z4283 u26 26) u90 90) u109 109),(R Z7288 u116 116),(R (R (R Z4283 u26 26) u90 90) u109 109),(R (R (R Z4283 u26 26) u90 90) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4828 u76 76),Z7612,(R u65 Z65 65)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5331 u26 26) u90 90),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2226,Z6018,Z2226,Z2226⟩,⟨Z3341,(R Z6791 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z440,(R (R Z4945 u26 26) u90 90),(R Z7852 u116 116),Z440⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5423 u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2461,Z6224,Z2461,Z2461⟩,⟨Z3610,Z6928,Z3610,Z3610⟩⟩,⟨⟨(R u30 Z669 30),(R Z5092 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1735 u36 36),Z5615,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2671,Z6438,Z2671,Z2671⟩,⟨Z3823,(R (R Z7135 u28 28) u116 116),Z3823,Z3823⟩⟩,⟨⟨Z909,(R (R Z5202 u26 26) u90 90),Z909,Z909⟩,⟨(R u104 Z1954 104),(R Z5791 u109 109),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2957 121),Z6618,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4539 u117 117),Z7414,(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4868 u76 76) u109 109),(R Z7685 u116 116),(R Z165 u36 36)⟩,⟨Z1201,(R (R Z5349 u26 26) u90 90),Z1201,Z1201⟩,⟨Z2254,Z6070,Z2254,Z2254⟩,⟨Z3388,Z6817,Z3388,Z3388⟩⟩,⟨⟨Z500,Z4974,Z500,Z500⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5462,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u57 Z2515 57),(R Z6286 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3663,(R Z6997 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R Z704 u94 94),(R Z5121 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1758,Z5650,Z1758,Z1758⟩,⟨(R (R Z2741 u54 54) u61 61),Z6484,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3861,Z7203,Z3861,Z3861⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5232,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z5817 u109 109),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6664,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨(R Z4745 u76 76),Z7476,(R Z4745 u76 76),(R Z4745 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4775 u76 76),(R Z7528 u28 28),(R u1 Z12 1)⟩,⟨(R u87 Z1051 87),(R Z5285 u109 109),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5864 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z6720,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4895 u76 76),(R Z7748 u28 28),(R Z298 u69 69)⟩,⟨Z1353,(R (R Z5383 u26 26) u90 90),Z1353,Z1353⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6130 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3470,(R Z6881 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z557,Z5045,Z557,Z557⟩,⟨Z1637,Z5515,Z1637,Z1637⟩,⟨(R Z2610 u116 116),Z6352,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3737,Z7061,Z3737,Z3737⟩⟩,⟨⟨Z779,(R Z5163 u84 84),Z779,Z779⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5753 u109 109),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u87 Z2858 87),(R Z6538 u28 28),(R u87 Z2858 87),(R u87 Z2858 87)⟩,⟨(R Z4123 u84 84),(R (R Z7255 u28 28) u116 116),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R Z7588 u28 28),(R u1 Z37 1)⟩,⟨Z1112,(R (R Z5317 u26 26) u90 90),Z1112,Z1112⟩,⟨Z2194,Z5984,Z2194,Z2194⟩,⟨Z3319,Z6753,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z392 1),Z4927,Z7822,(R u1 Z392 1)⟩,⟨Z1388,(R (R Z5401 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u63 Z2409 63),Z6182,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3522,(R Z6899 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R (R Z5077 u26 26) u84 84) u90 90),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1698 65),(R Z5577 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,Z6404,Z2657,Z2657⟩,⟨Z3784,Z7092,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z847 65),(R Z5185 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),Z5774,(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u57 Z2945 57),Z6580,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R (R Z4297 u26 26) u90 90) u117 117),Z7293,(R (R (R Z4297 u26 26) u90 90) u117 117),(R (R (R Z4297 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4833 u76 76),(R Z7628 u116 116),(R u65 Z69 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5335 u26 26) u90 90),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2236,Z6028,Z2236,Z2236⟩,⟨Z3355,(R Z6796 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z465 u26 26),(R (R Z4949 u26 26) u90 90),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u30 Z1455 30),Z5428,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u104 Z2482 104),Z6240,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3620,Z6939,Z3620,Z3620⟩⟩,⟨⟨Z682,(R Z5102 u84 84),Z682,Z682⟩,⟨Z1743,Z5620,Z1743,Z1743⟩,⟨Z2679,Z6446,Z2679,Z2679⟩,⟨Z3828,Z7167,Z3828,Z3828⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5206 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1962 104),Z5796,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2961 121),Z6628,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4635 u109 109) u117 117),(R Z7434 u28 28),(R (R Z4635 u109 109) u117 117),(R (R Z4635 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4872 u76 76) u117 117),(R (R Z7695 u28 28) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u87 Z1210 87),(R (R (R Z5365 u26 26) u90 90) u109 109),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R Z2264 u36 36),Z6086,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3415,Z6832,Z3415,Z3415⟩⟩,⟨⟨Z515,Z4985,Z515,Z515⟩,⟨(R u63 Z1557 63),Z5474,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2541 121),Z6300,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3677,Z7018,Z3677,Z3677⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5144 u84 84) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1788 u36 36),Z5715,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2809 126),Z6498,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3866,Z7212,Z3866,Z3866⟩⟩,⟨⟨Z976,Z5245,Z976,Z976⟩,⟨Z2083,(R Z5821 u109 109),Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z6690,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),Z7490,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4781 u76 76),Z7553,(R u1 Z16 1)⟩,⟨Z1077,(R Z5289 u109 109),Z1077,Z1077⟩,⟨Z2164,Z5956,Z2164,Z2164⟩,⟨(R u126 Z3198 126),Z6733,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4904 u84 84),(R Z7755 u28 28),(R u7 Z310 7)⟩,⟨(R Z1363 u28 28),(R (R Z5387 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2386 126),Z6144,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3491,Z6886,Z3491,Z3491⟩⟩,⟨⟨(R Z569 u28 28),(R Z5059 u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5537,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2619,(R Z6362 u28 28),Z2619,Z2619⟩,⟨Z3755,Z7069,Z3755,Z3755⟩⟩,⟨⟨Z800,(R (R Z5169 u84 84) u109 109),Z800,Z800⟩,⟨Z1871,(R Z5757 u117 117),Z1871,Z1871⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z6548 u28 28),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨Z4197,Z7272,Z4197,Z4197⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4800 u76 76),(R Z7593 u28 28),(R u1 Z41 1)⟩,⟨Z1121,(R (R Z5321 u26 26) u90 90),Z1121,Z1121⟩,⟨Z2210,Z5994,Z2210,Z2210⟩,⟨Z3323,(R Z6762 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z421 65),Z4932,Z7831,(R u65 Z421 65)⟩,⟨Z1392,(R (R Z5406 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u63 Z2417 63),Z6192,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3547,Z6906,Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z5081 u26 26) u84 84) u90 90),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R u65 Z1704 65),Z5599,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2661 u116 116),(R Z6412 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3794,Z7103,Z3794,Z3794⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5193 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,(R Z5779 u117 117),Z1931,Z1931⟩,⟨(R u121 Z2949 121),Z6592,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4305 u26 26) u90 90),Z7303,(R (R Z4305 u26 26) u90 90),(R (R Z4305 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4859 u76 76),Z7639,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u87 Z1177 87),(R (R Z5341 u26 26) u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2241,Z6040,Z2241,Z2241⟩,⟨Z3373,(R Z6804 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z488 u76 76),Z4956,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1496 u94 94),Z5434,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u104 Z2489 104),Z6252,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3641,Z6960,Z3641,Z3641⟩⟩,⟨⟨Z689,(R Z5110 u84 84),Z689,Z689⟩,⟨(R u100 Z1750 100),Z5632,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2689 u36 36),(R Z6456 u28 28),(R Z2689 u36 36),(R Z2689 u36 36)⟩,⟨Z3833,Z7184,Z3833,Z3833⟩⟩,⟨⟨Z926,Z5215,Z926,Z926⟩,⟨Z1975,Z5800,Z1975,Z1975⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6640,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4711 u117 117),(R Z7444 u28 28),(R Z4711 u117 117),(R Z4711 u117 117)⟩⟩⟩,⟨⟨⟨Z266,(R (R (R Z4879 u76 76) u109 109) u117 117),Z7719,Z266⟩,⟨(R (R Z1234 u72 72) u84 84),(R (R (R Z5369 u26 26) u90 90) u117 117),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2269,Z6102,Z2269,Z2269⟩,⟨Z3425,Z6838,Z3425,Z3425⟩⟩,⟨⟨Z535,Z5010,Z535,Z535⟩,⟨(R Z1574 u23 23),(R Z5483 u109 109),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R Z2556 u117 117),(R Z6310 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3712,(R Z7032 u116 116),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5149 u84 84) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1793 100),Z5722,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u126 Z2816 126),Z6506,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3881,Z7223,Z3881,Z3881⟩⟩,⟨⟨Z983,Z5268,Z983,Z983⟩,⟨(R u57 Z2095 57),(R Z5829 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),Z6700,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R Z4759 u76 76) u84 84),(R Z7499 u116 116),(R (R Z4759 u76 76) u84 84),(R (R Z4759 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4786 u26 26) u76 76) u90 90),(R Z7566 u116 116),(R u65 Z22 65)⟩,⟨Z1082,(R Z5303 u117 117),Z1082,Z1082⟩,⟨Z2180,Z5964,Z2180,Z2180⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6738 u28 28),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4914 u84 84),(R (R Z7766 u28 28) u116 116),(R u7 Z335 7)⟩,⟨Z1370,(R (R (R Z5392 u26 26) u90 90) u109 109),Z1370,Z1370⟩,⟨(R u126 Z2393 126),Z6160,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3503,Z6890,Z3503,Z3503⟩⟩,⟨⟨Z605,(R Z5066 u84 84),Z605,Z605⟩,⟨Z1659,Z5544,Z1659,Z1659⟩,⟨Z2634,Z6372,Z2634,Z2634⟩,⟨Z3760,(R Z7080 u116 116),Z3760,Z3760⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z5174 u84 84) u117 117),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1885,(R Z5763 u109 109),Z1885,Z1885⟩,⟨(R u104 Z2907 104),(R Z6560 u28 28),(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨(R (R Z4271 u26 26) u90 90),Z7279,(R (R Z4271 u26 26) u90 90),(R (R Z4271 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4818 u76 76) u109 109),Z7601,(R u1 Z45 1)⟩,⟨(R Z1127 u94 94),(R (R Z5325 u26 26) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2220,Z6004,Z2220,Z2220⟩,⟨Z3333,(R Z6783 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4941 u26 26) u90 90),(R Z7842 u116 116),(R u65 Z428 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5412 u26 26) u90 90) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z6208,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3575,Z6919,Z3575,Z3575⟩⟩,⟨⟨Z657,(R (R (R Z5085 u26 26) u84 84) u90 90),Z657,Z657⟩,⟨Z1720,Z5605,Z1720,Z1720⟩,⟨Z2665,Z6424,Z2665,Z2665⟩,⟨Z3803,Z7124,Z3803,Z3803⟩⟩,⟨⟨Z877,(R (R Z5198 u26 26) u90 90),Z877,Z877⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5784 u117 117),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z6600,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4459,Z7377,Z4459,Z4459⟩⟩⟩,⟨⟨⟨Z158,(R Z4863 u76 76),Z7669,Z158⟩,⟨Z1195,(R (R Z5345 u26 26) u90 90),Z1195,Z1195⟩,⟨Z2246,Z6056,Z2246,Z2246⟩,⟨Z3382,Z6811,Z3382,Z3382⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4966,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5438,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2503 u128 128),Z6268,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3647,Z6978,Z3647,Z3647⟩⟩,⟨⟨(R Z699 u94 94),(R Z5117 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1754 100),Z5640,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2731,Z6466,Z2731,Z2731⟩,⟨Z3854,Z7195,Z3854,Z3854⟩⟩,⟨⟨(R Z942 u23 23),Z5222,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u7 Z1995 7),Z5809,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6650,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R Z4736 u76 76),(R Z7450 u28 28),(R Z4736 u76 76),(R Z4736 u76 76)⟩⟩⟩,⟨⟨⟨Z270,(R Z4884 u76 76),(R Z7733 u28 28),Z270⟩,⟨(R u57 Z1251 57),(R (R (R Z5374 u26 26) u90 90) u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2274,Z6112,Z2274,Z2274⟩,⟨Z3437,(R (R Z6846 u28 28) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z5022,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R u87 Z1590 87),Z5489,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6324,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3718,Z7040,Z3718,Z3718⟩⟩,⟨⟨Z762,(R (R Z5153 u84 84) u117 117),Z762,Z762⟩,⟨(R (R Z1817 u67 67) u103 103),Z5736,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2826,Z6520,Z2826,Z2826⟩,⟨Z3885,Z7227,Z3885,Z3885⟩⟩,⟨⟨(R Z994 u28 28),Z5274,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u121 Z2119 121),Z5840,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,(R Z6710 u116 116),Z3071,Z3071⟩,⟨(R (R Z4763 u76 76) u84 84),Z7515,(R (R Z4763 u76 76) u84 84),(R (R Z4763 u76 76) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4771 u76 76),(R Z7522 u28 28),(R u1 Z6 1)⟩,⟨(R Z1046 u23 23),Z5280,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2138,(R Z5857 u117 117),Z2138,Z2138⟩,⟨Z3107,Z6717,Z3107,Z3107⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4891 u76 76),(R Z7744 u28 28),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 Z1280 121),(R (R Z5379 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z2285 100),Z6124,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3447,Z6870,Z3447,Z3447⟩⟩,⟨⟨Z551,Z5037,Z551,Z551⟩,⟨Z1614,Z5512,Z1614,Z1614⟩,⟨Z2605,Z6340,Z2605,Z2605⟩,⟨Z3732,Z7054,Z3732,Z3732⟩⟩,⟨⟨Z774,(R Z5159 u84 84),Z774,Z774⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5747 u117 117),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u63 Z2839 63),Z6532,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4069,(R Z7251 u28 28),Z4069,Z4069⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z4792 u26 26) u76 76) u90 90),Z7584,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1106,(R (R Z5313 u26 26) u90 90),Z1106,Z1106⟩,⟨Z2188,Z5976,Z2188,Z2188⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6749,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4921 u26 26) u90 90),Z7819,(R u7 Z342 7)⟩,⟨Z1377,(R (R Z5398 u26 26) u90 90),Z1377,Z1377⟩,⟨(R u63 Z2404 63),Z6172,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3517,Z6895,Z3517,Z3517⟩⟩,⟨⟨Z623,(R (R (R Z5073 u26 26) u84 84) u90 90),Z623,Z623⟩,⟨(R u65 Z1692 65),Z5570,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,(R Z6394 u116 116),Z2652,Z2652⟩,⟨Z3778,Z7086,Z3778,Z3778⟩⟩,⟨⟨(R u65 Z840 65),(R Z5181 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,Z5769,Z1897,Z1897⟩,⟨(R u57 Z2939 57),Z6572,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4287 u26 26) u90 90),Z7289,(R (R Z4287 u26 26) u90 90),(R (R Z4287 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4829 u76 76),Z7615,(R u65 Z66 65)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R (R Z5332 u26 26) u90 90) u109 109),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2230,Z6020,Z2230,Z2230⟩,⟨Z3351,Z6793,Z3351,Z3351⟩⟩,⟨⟨Z453,(R (R Z4946 u26 26) u90 90),Z453,Z453⟩,⟨Z1447,Z5425,Z1447,Z1447⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6226 u116 116),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3611,Z6932,Z3611,Z3611⟩⟩,⟨⟨(R Z674 u46 46),(R Z5095 u84 84),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1736 u36 36),(R Z5617 u109 109),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2673,Z6440,Z2673,Z2673⟩,⟨Z3824,Z7141,Z3824,Z3824⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5203 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1957,(R (R Z5792 u109 109) u117 117),Z1957,Z1957⟩,⟨(R u121 Z2958 121),Z6620,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4575 u117 117),Z7419,(R Z4575 u117 117),(R Z4575 u117 117)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4869 u76 76),(R Z7688 u28 28),(R Z166 u36 36)⟩,⟨(R Z1203 u23 23),(R (R Z5350 u26 26) u90 90),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2255,Z6074,Z2255,Z2255⟩,⟨Z3390,Z6818,Z3390,Z3390⟩⟩,⟨⟨Z503,(R Z4975 u117 117),Z503,Z503⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5468,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2516 57),(R Z6288 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3671,(R (R Z6999 u28 28) u116 116),Z3671,Z3671⟩⟩,⟨⟨(R u7 Z707 7),(R Z5122 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1763,Z5708,Z1763,Z1763⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6486 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3862,Z7204,Z3862,Z3862⟩⟩,⟨⟨Z971,Z5238,Z971,Z971⟩,⟨(R u104 Z2070 104),(R Z5818 u109 109),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6666 u116 116),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨(R Z4746 u76 76),Z7483,(R Z4746 u76 76),(R Z4746 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4777 u76 76),(R (R Z7529 u28 28) u116 116),(R u1 Z13 1)⟩,⟨Z1054,(R Z5286 u109 109),Z1054,Z1054⟩,⟨(R (R Z2159 u46 46) u58 58),Z5866,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6729 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4896 u76 76),(R Z7750 u28 28),(R u7 Z304 7)⟩,⟨Z1358,(R (R Z5384 u26 26) u90 90),Z1358,Z1358⟩,⟨(R (R Z2318 u46 46) u61 61),Z6134,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3471,(R Z6883 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z559,(R Z5047 u117 117),Z559,Z559⟩,⟨Z1638,Z5516,Z1638,Z1638⟩,⟨Z2611,Z6356,Z2611,Z2611⟩,⟨Z3738,Z7064,Z3738,Z3738⟩⟩,⟨⟨Z780,(R (R Z5166 u84 84) u109 109),Z780,Z780⟩,⟨(R u100 Z1859 100),Z5754,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6542 u28 28),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨(R Z4171 u84 84),Z7261,(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4796 u26 26) u76 76) u90 90),(R Z7589 u28 28),(R u1 Z38 1)⟩,⟨Z1114,(R (R Z5318 u26 26) u90 90),Z1114,Z1114⟩,⟨Z2196,Z5986,Z2196,Z2196⟩,⟨Z3320,(R Z6754 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z398 1),(R Z4929 u109 109),Z7827,(R u1 Z398 1)⟩,⟨Z1389,(R (R Z5403 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u63 Z2411 63),Z6184,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3524,Z6900,Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z5078 u26 26) u84 84) u90 90),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R u65 Z1700 65),Z5578,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z6406,Z2658,Z2658⟩,⟨Z3786,Z7096,Z3786,Z3786⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5187 u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z5775 u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z2946 57),Z6586,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R (R Z4299 u26 26) u90 90) u117 117),Z7294,(R (R (R Z4299 u26 26) u90 90) u117 117),(R (R (R Z4299 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4835 u76 76),(R Z7630 u116 116),(R u65 Z70 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2237,Z6030,Z2237,Z2237⟩,⟨Z3357,Z6799,Z3357,Z3357⟩⟩,⟨⟨Z473,(R (R Z4950 u26 26) u90 90),Z473,Z473⟩,⟨Z1461,Z5429,Z1461,Z1461⟩,⟨Z2484,Z6244,Z2484,Z2484⟩,⟨Z3632,Z6942,Z3632,Z3632⟩⟩,⟨⟨Z683,(R Z5105 u84 84),Z683,Z683⟩,⟨Z1744,Z5622,Z1744,Z1744⟩,⟨Z2681,Z6448,Z2681,Z2681⟩,⟨Z3829,(R Z7168 u116 116),Z3829,Z3829⟩⟩,⟨⟨(R Z915 u90 90),Z5208,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z1963 104),Z5797,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2962 121),Z6630,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4639 u109 109),Z7440,(R Z4639 u109 109),(R Z4639 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4873 u76 76),(R Z7696 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u87 Z1212 87),(R (R Z5366 u26 26) u90 90),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z2266 u36 36),Z6092,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3417,Z6835,Z3417,Z3417⟩⟩,⟨⟨Z517,Z4986,Z517,Z517⟩,⟨(R u63 Z1560 63),Z5478,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2542 121),Z6304,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3707,Z7023,Z3707,Z3707⟩⟩,⟨⟨(R u7 Z716 7),(R Z5145 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1789 u36 36),Z5718,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u126 Z2812 126),Z6500,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3868,(R Z7213 u116 116),Z3868,Z3868⟩⟩,⟨⟨Z977,(R Z5260 u109 109),Z977,Z977⟩,⟨(R u57 Z2086 57),(R Z5823 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z6692,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4755 u76 76) u84 84),(R Z7491 u28 28),(R (R Z4755 u76 76) u84 84),(R (R Z4755 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4782 u76 76),Z7554,(R u1 Z17 1)⟩,⟨(R u30 Z1078 30),(R Z5290 u109 109),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2166,Z5958,Z2166,Z2166⟩,⟨(R u126 Z3204 126),Z6734,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z311 7),(R (R (R Z4905 u26 26) u84 84) u90 90),(R (R Z7757 u28 28) u116 116),(R u7 Z311 7)⟩,⟨(R Z1364 u28 28),(R (R Z5388 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2388 126),Z6148,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3498,Z6887,Z3498,Z3498⟩⟩,⟨⟨(R Z572 u28 28),(R Z5060 u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5538 u117 117),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2620,(R Z6364 u28 28),Z2620,Z2620⟩,⟨Z3756,(R Z7072 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R Z5170 u84 84) u109 109),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨Z1873,Z5758,Z1873,Z1873⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6554 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R (R Z4259 u26 26) u90 90),Z7274,(R (R Z4259 u26 26) u90 90),(R (R Z4259 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4813 u76 76),(R Z7594 u28 28),(R u1 Z42 1)⟩,⟨(R Z1123 u94 94),(R (R Z5322 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2212,Z5996,Z2212,Z2212⟩,⟨Z3324,Z6764,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4937 u26 26) u90 90),Z7837,(R u65 Z422 65)⟩,⟨Z1393,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1393,Z1393⟩,⟨Z2423,(R Z6194 u28 28),Z2423,Z2423⟩,⟨Z3548,Z6910,Z3548,Z3548⟩⟩,⟨⟨Z652,(R (R (R Z5082 u26 26) u84 84) u90 90),Z652,Z652⟩,⟨Z1706,Z5601,Z1706,Z1706⟩,⟨(R Z2662 u116 116),Z6416,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3799,Z7104,Z3799,Z3799⟩⟩,⟨⟨Z859,(R (R Z5194 u26 26) u90 90),Z859,Z859⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5780,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2950 121),(R Z6594 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4307 u26 26) u90 90),(R Z7322 u28 28),(R (R Z4307 u26 26) u90 90),(R (R Z4307 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4860 u76 76) u109 109),(R Z7645 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,(R (R Z5342 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2242,Z6044,Z2242,Z2242⟩,⟨Z3375,Z6805,Z3375,Z3375⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4957,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1497 u94 94),(R Z5435 u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2493,(R Z6256 u28 28),Z2493,Z2493⟩,⟨Z3642,(R Z6961 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z691,(R (R Z5111 u84 84) u117 117),Z691,Z691⟩,⟨(R u100 Z1751 100),Z5636,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2690 u36 36),Z6460,(R Z2690 u36 36),(R Z2690 u36 36)⟩,⟨Z3835,Z7188,Z3835,Z3835⟩⟩,⟨⟨(R Z938 u23 23),Z5217,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u7 Z1990 7),Z5802,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6644,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4733 u76 76) u84 84),(R Z7445 u28 28),(R (R Z4733 u76 76) u84 84),(R (R Z4733 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4880 u76 76) u109 109),Z7727,Z267⟩,⟨Z1235,(R (R Z5370 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u100 Z2270 100),Z6104,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3427,(R Z6839 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5012,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1580,(R (R Z5484 u109 109) u117 117),Z1580,Z1580⟩,⟨Z2560,Z6314,Z2560,Z2560⟩,⟨Z3713,(R Z7036 u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z723 7),(R Z5150 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1794 100),Z5723,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u126 Z2818 126),Z6508,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3882,Z7224,Z3882,Z3882⟩⟩,⟨⟨Z986,(R Z5269 u109 109),Z986,Z986⟩,⟨(R u57 Z2102 57),(R (R Z5833 u109 109) u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3058 121),(R Z6702 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R (R (R Z4760 u76 76) u84 84) u109 109),Z7500,(R (R (R Z4760 u76 76) u84 84) u109 109),(R (R (R Z4760 u76 76) u84 84) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4788 u26 26) u76 76) u90 90),(R Z7568 u28 28),(R u65 Z23 65)⟩,⟨(R u30 Z1087 30),Z5304,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2183,Z5968,Z2183,Z2183⟩,⟨(R u63 Z3231 63),Z6739,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4916 u84 84),(R (R Z7768 u28 28) u116 116),(R u7 Z336 7)⟩,⟨Z1372,(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),Z1372,Z1372⟩,⟨(R u126 Z2394 126),(R Z6162 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3505,(R Z6891 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z609,(R Z5068 u84 84),Z609,Z609⟩,⟨(R u1 Z1663 1),Z5546,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z6376,Z2635,Z2635⟩,⟨Z3762,Z7081,Z3762,Z3762⟩⟩,⟨⟨Z811,(R Z5175 u84 84),Z811,Z811⟩,⟨Z1888,(R (R Z5764 u109 109) u117 117),Z1888,Z1888⟩,⟨Z2908,(R (R Z6562 u28 28) u116 116),Z2908,Z2908⟩,⟨(R (R Z4275 u26 26) u90 90),Z7280,(R (R Z4275 u26 26) u90 90),(R (R Z4275 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4819 u76 76),Z7602,(R u65 Z62 65)⟩,⟨(R Z1128 u94 94),(R (R Z5327 u26 26) u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2222,Z6008,Z2222,Z2222⟩,⟨Z3335,Z6784,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4942 u26 26) u90 90),(R Z7849 u116 116),(R u65 Z430 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5413 u26 26) u90 90) u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6212,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3579,(R Z6922 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z663,(R (R (R Z5086 u26 26) u84 84) u90 90),Z663,Z663⟩,⟨Z1729,Z5606,Z1729,Z1729⟩,⟨Z2667,Z6428,Z2667,Z2667⟩,⟨Z3805,(R Z7126 u116 116),Z3805,Z3805⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z5199 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 Z1951 104),Z5786,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2954 121),Z6602,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4523 u109 109),(R Z7401 u28 28),(R Z4523 u109 109),(R Z4523 u109 109)⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4864 u76 76) u117 117),Z7674,Z162⟩,⟨Z1197,(R (R Z5346 u26 26) u90 90),Z1197,Z1197⟩,⟨Z2248,Z6058,Z2248,Z2248⟩,⟨Z3384,Z6814,Z3384,Z3384⟩⟩,⟨⟨Z493,Z4968,Z493,Z493⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5439 u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2507,Z6272,Z2507,Z2507⟩,⟨Z3649,Z6988,Z3649,Z3649⟩⟩,⟨⟨(R Z701 u94 94),(R Z5118 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1755,Z5641,Z1755,Z1755⟩,⟨Z2735,Z6468,Z2735,Z2735⟩,⟨Z3858,Z7198,Z3858,Z3858⟩⟩,⟨⟨(R Z943 u23 23),(R Z5227 u109 109),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u7 Z1996 7),(R Z5811 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),Z6652,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4737 u76 76),(R (R Z7451 u28 28) u116 116),(R Z4737 u76 76),(R Z4737 u76 76)⟩⟩⟩,⟨⟨⟨Z290,(R (R Z4885 u76 76) u117 117),(R Z7734 u28 28),Z290⟩,⟨(R u121 Z1274 121),(R (R Z5375 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u100 Z2276 100),Z6114,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3439,(R Z6847 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5024,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5491,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6328,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3719,Z7042,Z3719,Z3719⟩⟩,⟨⟨Z765,(R Z5154 u84 84),Z765,Z765⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5740,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u63 Z2827 63),Z6522,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3886,Z7231,Z3886,Z3886⟩⟩,⟨⟨Z1023,Z5275,Z1023,Z1023⟩,⟨(R u121 Z2123 121),Z5841,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6712 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,⟨(R (R (R Z4764 u76 76) u84 84) u117 117),Z7518,(R (R (R Z4764 u76 76) u84 84) u117 117),(R (R (R Z4764 u76 76) u84 84) u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40643 ok40643)
