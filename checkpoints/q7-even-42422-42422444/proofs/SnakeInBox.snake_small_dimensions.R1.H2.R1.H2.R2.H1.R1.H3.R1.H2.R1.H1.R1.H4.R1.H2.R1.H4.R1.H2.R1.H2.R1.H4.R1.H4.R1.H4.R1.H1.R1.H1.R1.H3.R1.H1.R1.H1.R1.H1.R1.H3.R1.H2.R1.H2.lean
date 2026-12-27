import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s25669 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035926877187244056) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 981886981401952314) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 7305658333195195957270) (lf 58829979623499) (lf 58829979623499)) (lf 16577781943)) (node (node (lf 1663115) (lf 128650914381848) (lf 1663115) (lf 1663115)) (node (lf 102816082665643) (lf 112158239801420) (lf 102816082665643) (lf 102816082665643)) (node (lf 5839167571) (lf 8781587015776552484896) (lf 5839167571) (lf 5839167571)) (lf 3244351)) (node (node (lf 3422724115) (lf 981879285223211052) (lf 3422724115) (lf 3422724115)) (node (lf 12282388627) (lf 128650914431082) (lf 12282388627) (lf 12282388627)) (node (lf 1827033) (lf 936859785516154954) (lf 1827033) (lf 1827033)) (lf 819754097288069172)) (node (node (lf 102814874558611) (lf 8486340043499488362550) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235375299) (lf 7674521151578461880332) (lf 15235375299) (lf 15235375299)) (lf 62129454227529) (lf 1035937874518523976))) (node (node (node (lf 1335435) (lf 102258876825624) (lf 1335435) (lf 1335435)) (node (lf 99517413499043) (lf 116556286296128) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388921869) (lf 7674737329858134196246) (lf 44535388921869) (lf 44535388921869)) (lf 3350935)) (node (node (lf 7526974222789667537028) (lf 837755301054070812) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 116556688965716) (lf 24741897609229) (lf 24741897609229)) (node (lf 48384216432660) (lf 936849888703545382) (lf 48384216432660) (lf 48384216432660)) (lf 3219847)) (node (node (lf 46731190542357) (lf 900818886352961588) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517749035156) (lf 7969669054559328321544) (lf 99517749035156) (lf 99517749035156)) (node (lf 15504023779) (lf 999913472794427460) (lf 15504023779) (lf 15504023779)) (lf 98965375615028)) (node (node (lf 15944663597068) (lf 8412634131997808754742) (lf 15944663597068) (lf 15944663597068)) (node (lf 56630687899719) (lf 7969786150348663422988) (lf 56630687899719) (lf 56630687899719)) (lf 1071985919098699946) (lf 126452897726550))) (node (node (node (lf 9463472261) (lf 1053952271081603096) (lf 9463472261) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 8456634432) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5302214727) (lf 909828290133966874) (lf 5302214727) (lf 5302214727)) (lf 3227927)) (node (node (lf 1695883) (lf 1026906485403975708) (lf 1695883) (lf 1695883)) (node (lf 385067) (lf 1035953265466703958) (lf 385067) (lf 385067)) (node (lf 48934106603545) (lf 792726999885283370) (lf 48934106603545) (lf 48934106603545)) (lf 125353654517784)) (node (node (lf 954862087049461892) (lf 918833288083767348) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3959840811) (lf 909828288926007304) (lf 3959840811) (lf 3959840811)) (node (lf 57181383442468) (lf 1071971067906293840) (lf 57181383442468) (lf 57181383442468)) (lf 100064014286859)) (node (node (lf 253979) (lf 100064014549046) (lf 253979) (lf 253979)) (node (lf 44535120453701) (lf 7453178241490100633620) (lf 44535120453701) (lf 44535120453701)) (lf 62129856913457) (lf 125353386295396))) (node (node (node (lf 13745036271621) (lf 126450683002904) (lf 13745036271621) (lf 13745036271621)) (node (lf 12416508041) (lf 1026930674257133640) (lf 12416508041) (lf 12416508041)) (node (lf 44535523156041) (lf 972878685319921696) (lf 44535523156041) (lf 44535523156041)) (lf 3227943)) (node (node (lf 3288604689) (lf 94566053576748) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 1053962167626055770) (lf 11879702701) (lf 11879702701)) (node (lf 50033282596890) (lf 7674755358550294872112) (lf 50033282596890) (lf 50033282596890)) (lf 85771236016156)) (node (node (lf 18143619768329) (lf 8486529193584326639668) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959873567) (lf 7969903241739952013320) (lf 3959873567) (lf 3959873567)) (lf 135805726941383) (lf 116557561364544)) (node (node (lf 87045020344130017658339344) (lf 954865381221597242) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57730333810761) (lf 1071957876316946452) (lf 57730333810761) (lf 57730333810761)) (lf 2023603) (lf 9329164408)))) (node (node (node (node (lf 548899) (lf 98964502642712) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 1035930177333149754) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 7453250300183650320406) (lf 120410282221763) (lf 120410282221763)) (lf 8121139288)) (node (node (lf 42334217805837) (lf 774704905868115996) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167038635) (lf 1026932873280389196) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698586323) (lf 7969759141945038684196) (lf 14698586323) (lf 14698586323)) (lf 3195205)) (node (node (lf 10403094675) (lf 94566053969964) (lf 10403094675) (lf 10403094675)) (node (lf 29140413874196) (lf 7453115184498247565320) (lf 29140413874196) (lf 29140413874196)) (node (lf 1826977) (lf 972891881070067792) (lf 1826977) (lf 1826977)) (lf 954862086377865268)) (node (node (lf 120409073901723) (lf 100061330014262) (lf 120409073901723) (lf 120409073901723)) (node (lf 55530505150531) (lf 7453178237092054122508) (lf 55530505150531) (lf 55530505150531)) (lf 1925227) (lf 1026932874555457612))) (node (node (node (lf 1597603) (lf 102262634922008) (lf 1597603) (lf 1597603)) (node (lf 11611185285) (lf 8053768256) (lf 11611185285) (lf 11611185285)) (node (lf 43985633099788) (lf 909809595080851478) (lf 43985633099788) (lf 43985633099788)) (lf 3260681)) (node (node (lf 139275) (lf 900805695434719260) (lf 139275) (lf 139275)) (node (lf 24741830492172) (lf 1026937271326900308) (lf 24741830492172) (lf 24741830492172)) (node (lf 14295908500) (lf 1071957877524906022) (lf 14295908500) (lf 14295908500)) (lf 98965375057944)) (node (node (lf 83418980732527781374738436) (lf 98963563216948) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 531454995955236886) (lf 720650711733633032) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 15772475619) (lf 7969930297422576746566) (lf 15772475619) (lf 15772475619)) (lf 100064886784054)) (node (node (lf 86322065875085) (lf 918834387998048310) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687948871) (lf 101164465848332) (lf 56630687948871) (lf 56630687948871)) (lf 69826572574823) (lf 8053768203))) (node (node (node (lf 11074117765) (lf 1026932871938015256) (lf 11074117765) (lf 11074117765)) (node (lf 12282290339) (lf 954873080219074632) (lf 12282290339) (lf 12282290339)) (node (lf 4058707078566841499718) (lf 7969903251635556663322) (lf 4058707078566841499718) (lf 4058707078566841499718)) (lf 3195163)) (node (node (lf 1433759) (lf 85770363666460) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 126451354222678) (lf 11879702695) (lf 11879702695)) (node (lf 66526426865737) (lf 7674755355251759988778) (lf 66526426865737) (lf 66526426865737)) (lf 9329049624)) (node (node (lf 47832447000599) (lf 8486457135990288580660) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550815914) (lf 101164197412872) (lf 12550815914) (lf 12550815914)) (lf 15369781412) (lf 981886982677020730)) (node (node (lf 10805829787) (lf 981884782781349942) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852103) (lf 7969714097152671875092) (lf 48933703852103) (lf 48933703852103)) (lf 62129789796400) (lf 126452897874022))) (node (node (node (lf 9740205143286557491204) (lf 8456421400) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416589961) (lf 1035937873511891016) (lf 12416589961) (lf 12416589961)) (node (lf 62127843418129) (lf 909815090625675296) (lf 62127843418129) (lf 62127843418129)) (lf 3162411)) (node (node (lf 10805715085) (lf 900814490990870572) (lf 10805715085) (lf 10805715085)) (node (lf 3691421747) (lf 1035953266137808996) (lf 3691421747) (lf 3691421747)) (node (lf 122060489244826) (lf 972874283515314224) (lf 122060489244826) (lf 122060489244826)) (lf 810742500255236140)) (node (node (lf 48930482233365) (lf 1035926877858742324) (lf 48930482233365) (lf 48930482233365)) (node (lf 11732696716321784971294) (lf 8191291192222633558024) (lf 11732696716321784971294) (lf 11732696716321784971294)) (lf 1108016365720846502) (lf 125351036977163)) (node (node (lf 10805829789) (lf 102262098100282) (lf 10805829789) (lf 10805829789)) (node (lf 3837319128084159971396) (lf 7674755343157132083220) (lf 3837319128084159971396) (lf 3837319128084159971396)) (lf 135255098540210) (lf 918828887084204056)))) (node (node (node (node (lf 1204357) (lf 954863182198259736) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 102263038083130) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314800843) (lf 972878684648833046) (lf 129207314800843) (lf 129207314800843)) (lf 3162371)) (node (node (lf 95117487743109) (lf 6863008536317934354460) (lf 95117487743109) (lf 95117487743109)) (node (lf 129205167022243) (lf 1053954471044661324) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698569875) (lf 792723701350400036) (lf 14698569875) (lf 14698569875)) (lf 3293511)) (node (node (lf 12013723795) (lf 819754093999734836) (lf 12013723795) (lf 12013723795)) (node (lf 3557064724) (lf 7969660047360073564168) (lf 3557064724) (lf 3557064724)) (node (lf 1712289) (lf 1071975470918910040) (lf 1712289) (lf 1712289)) (lf 1035926879670681652)) (node (node (lf 8043618172539877081226) (lf 100063074844726) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042086981) (lf 7969732107153134878732) (lf 55531042086981) (lf 55531042086981)) (lf 60480320782378) (lf 116557292945492))) (node (node (node (lf 1409359877) (lf 125351036977176) (lf 1409359877) (lf 1409359877)) (node (lf 15369281669) (lf 119854821228608) (lf 15369281669) (lf 15369281669)) (node (lf 114362968260748) (lf 1071939182069088278) (lf 114362968260748) (lf 114362968260748)) (lf 3162383)) (node (node (lf 81605370723245044590002182) (lf 918820093944234012) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768634470564) (lf 1035944470984310868) (lf 96768634470564) (lf 96768634470564)) (node (lf 52232641372183) (lf 7969903258232626429990) (lf 52232641372183) (lf 52232641372183)) (lf 109960491499544)) (node (node (lf 117110136283283) (lf 8486403092794760036404) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107986675685277862) (lf 7969714090555602108424) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15772442787) (lf 972886378143219782) (lf 15772442787) (lf 15772442787)) (lf 1026920777309929483)) (node (node (lf 87971467575436) (lf 8486457137089800208438) (lf 87971467575436) (lf 87971467575436)) (node (lf 127007486189767) (lf 1071933684510949388) (lf 127007486189767) (lf 127007486189767)) (lf 131407411994831) (lf 1026940571136852058))) (node (node (node (lf 73735) (lf 981901273039798296) (lf 73735) (lf 73735)) (node (lf 15503646887) (lf 1053952271081717832) (lf 15503646887) (lf 15503646887)) (node (lf 16040730831) (lf 7453232291282698944544) (lf 16040730831) (lf 16040730831)) (lf 3178785)) (node (node (lf 1187857) (lf 8412535047308448284716) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 128651317035094) (lf 16040452263) (lf 16040452263)) (node (lf 14564368585) (lf 8781559999676346351658) (lf 14564368585) (lf 14564368585)) (lf 9060728856)) (node (node (lf 819742003734659206) (lf 1026919677798563892) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 102816283967642) (lf 972852292208853000) (lf 102816283967642) (lf 102816283967642)) (lf 1892455) (lf 102263910432826)) (node (node (lf 14966579355) (lf 1026920779055136822) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964745) (lf 7453250299084138692628) (lf 48933166964745) (lf 48933166964745)) (lf 974931) (lf 8053981195))) (node (node (node (lf 900799099506311300) (lf 1035953265466703896) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101166882275464) (lf 1053952272424058952) (lf 101166882275464) (lf 101166882275464)) (node (lf 114912858317001) (lf 7674737335355692335136) (lf 114912858317001) (lf 114912858317001)) (lf 3309867)) (node (node (lf 11879456905) (lf 918828890037256236) (lf 11879456905) (lf 11879456905)) (node (lf 3691405347) (lf 1053967665184194660) (lf 3691405347) (lf 3691405347)) (node (lf 52232909938767) (lf 114361557975108) (lf 52232909938767) (lf 52232909938767)) (lf 981879286095626284)) (node (node (lf 1269787) (lf 98964100481076) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 999873891047030792) (lf 4765294659) (lf 4765294659)) (lf 9076870067985174806694) (lf 7516717067)) (node (node (lf 2617548835) (lf 918836586618650682) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013001) (lf 972858890352525332) (lf 119311039013001) (lf 119311039013001)) (lf 8121147479) (lf 94566053412888)))) (node (node (node (node (lf 1204359) (lf 1035927976698888216) (lf 1204359) (lf 1204359)) (node (lf 10773348927598900822020) (lf 112158239719488) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8634058124478226456714) (lf 909809593067536406) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3252619)) (node (node (lf 112710479093893) (lf 819740902141902876) (lf 112710479093893) (lf 112710479093893)) (node (lf 8633913991695749628042) (lf 1035944469373567060) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933972254741) (lf 7453250308979743342630) (lf 48933972254741) (lf 48933972254741)) (lf 3342697)) (node (node (lf 1220629) (lf 819754096281436212) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 675614715459846152) (lf 101716973625493) (lf 101716973625493)) (node (lf 7181475939) (lf 999907975236206660) (lf 7181475939) (lf 7181475939)) (lf 98965375549492)) (node (node (lf 15944730714125) (lf 8486403093894271664182) (lf 15944730714125) (lf 15944730714125)) (node (lf 43435608825923) (lf 7453250294686092181516) (lf 43435608825923) (lf 43435608825923)) (lf 130857656139978) (lf 116557293224020))) (node (node (node (lf 2483134469) (lf 954873077803057176) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436549) (lf 126451891093568) (lf 125906229436549) (lf 125906229436549)) (node (lf 1695823) (lf 7453223280784909303834) (lf 1695823) (lf 1695823)) (lf 3293455)) (node (node (lf 1433745) (lf 85769960734748) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 116556689244244) (lf 3288719403) (lf 3288719403)) (node (lf 4353854987594686316566) (lf 8191291208715307974694) (lf 4353854987594686316566) (lf 4353854987594686316566)) (lf 9060401176)) (node (node (lf 117110136283269) (lf 7822338320538517733428) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107986125593821334) (lf 7453250292487068925960) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 57731139264549) (lf 972888577166475338) (lf 57731139264549) (lf 57731139264549)) (lf 100064887177270)) (node (node (lf 2214846491) (lf 1026920777310191670) (lf 2214846491) (lf 2214846491)) (node (lf 1035937878814244998) (lf 675621314945531924) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1076488969238724782) (lf 119856096542810))) (node (node (node (lf 1122439) (lf 116555749425176) (lf 1122439) (lf 1122439)) (node (lf 12416508069) (lf 981894677983346760) (lf 12416508069) (lf 12416508069)) (node (lf 14966972615) (lf 7674638256163890004000) (lf 14966972615) (lf 14966972615)) (lf 3195173)) (node (node (lf 5435957261) (lf 837764092986343468) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446929) (lf 1026940569324912730) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232909905947) (lf 101166881767472) (lf 52232909905947) (lf 52232909905947)) (lf 900805696709787676)) (node (node (lf 819742003734659206) (lf 98964502921268) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523358267) (lf 7969885227341442498568) (lf 8523358267) (lf 8523358267)) (lf 4353927054535982596166) (lf 102263642112058)) (node (node (lf 35736342749209) (lf 1053942376416755766) (lf 35736342749209) (lf 35736342749209)) (node (lf 44535120437257) (lf 909828289731313684) (lf 44535120437257) (lf 44535120437257)) (lf 679987) (lf 9329164400))) (node (node (node (lf 614411) (lf 1053968763756265496) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 954875276960628812) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027432081) (lf 7969903254934091546656) (lf 14027432081) (lf 14027432081)) (lf 3260721)) (node (node (lf 14027202705) (lf 954857687458938924) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 1053968764695822438) (lf 12148170915) (lf 12148170915)) (node (lf 14967070927) (lf 936857586492899398) (lf 14967070927) (lf 14967070927)) (lf 94566053412871)) (node (node (lf 85232590957989897477251082) (lf 7822257256844736544822) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624729795) (lf 7453151215494289850380) (lf 13624729795) (lf 13624729795)) (lf 66528037642343) (lf 9329115200)) (node (node (lf 6644097059) (lf 1026922976333447226) (lf 6644097059) (lf 6644097059)) (node (lf 972891882211819656) (lf 7453205264187376533526) (lf 972891882211819656) (lf 972891882211819656)) (lf 8523800631) (lf 954862082686615576))))) (node (node (node (node (node (lf 286725) (lf 1053941275965161496) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 1026922977675739194) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 7453232285785140805654) (lf 58829979607107) (lf 58829979607107)) (lf 16577773750)) (node (node (lf 1155085) (lf 8053981208) (lf 1155085) (lf 1155085)) (node (lf 129204361732267) (lf 981896877006602316) (lf 129204361732267) (lf 129204361732267)) (node (lf 6107603027) (lf 972865487422292000) (lf 6107603027) (lf 6107603027)) (lf 3277119)) (node (node (lf 1812127763) (lf 1026915281094344748) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 128651317149802) (lf 12550824099) (lf 12550824099)) (node (lf 14967054497) (lf 972888582535184458) (lf 14967054497) (lf 14967054497)) (lf 837768496066019380)) (node (node (lf 120407060603027) (lf 837769593765707830) (lf 120407060603027) (lf 120407060603027)) (node (lf 1017928978064261315) (lf 675616916899020812) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 66527500738633) (lf 109960223391816))) (node (node (node (lf 1597579) (lf 1026922976333217816) (lf 1597579) (lf 1597579)) (node (lf 125905692565667) (lf 116556688949312) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 7674755344256643710998) (lf 42336231399437) (lf 42336231399437)) (lf 3178761)) (node (node (lf 7527046280383705464964) (lf 1026906483658850332) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 981901275053113428) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530389) (lf 972878685722574886) (lf 119311307530389) (lf 119311307530389)) (lf 9060679691)) (node (node (lf 46730922074117) (lf 954862082686713908) (lf 46730922074117) (lf 46730922074117)) (node (lf 101167217803412) (lf 675614717875765256) (lf 101167217803412) (lf 101167217803412)) (node (lf 15772459235) (lf 114356189265988) (lf 15772459235) (lf 15772459235)) (lf 837769595309211702)) (node (node (lf 17594132365324) (lf 8486421108292781178934) (lf 17594132365324) (lf 17594132365324)) (node (lf 47834057990211) (lf 792710507210866700) (lf 47834057990211) (lf 47834057990211)) (lf 1957999) (lf 9060614230))) (node (node (node (lf 10000343173) (lf 109958679560216) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 8456699968) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731147) (lf 909811792090791962) (lf 7449731147) (lf 7449731147)) (lf 3277079)) (node (node (lf 1302663) (lf 1035913684256079900) (lf 1302663) (lf 1302663)) (node (lf 385063) (lf 125351842578518) (lf 385063) (lf 385063)) (node (lf 66526426882121) (lf 909828291207708714) (lf 66526426882121) (lf 66526426882121)) (lf 126452897726488)) (node (node (lf 7822230220957683957892) (lf 954862082821095476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959775259) (lf 936849886690279432) (lf 3959775259) (lf 3959775259)) (node (lf 55531914428452) (lf 999917871512141912) (lf 55531914428452) (lf 55531914428452)) (lf 100064887291958)) (node (node (lf 6375596059) (lf 8412697182392592056374) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964805) (lf 6272613642368306118676) (lf 48933166964805) (lf 48933166964805)) (lf 62129856716849) (lf 125352782102539))) (node (node (node (lf 9739988966106397196292) (lf 128649974693912) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 1026930674659786824) (lf 12416589989) (lf 12416589989)) (node (lf 62127843434573) (lf 999900283084193824) (lf 62127843434573) (lf 62127843434573)) (lf 3260711)) (node (node (lf 5436088337) (lf 94566456229932) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 119854821408858) (lf 11879686289) (lf 11879686289)) (node (lf 423388398255423514) (lf 8191264192615101841456) (lf 423388398255423514) (lf 423388398255423514)) (lf 85769960259591)) (node (node (lf 48930482233367) (lf 1026919678603984948) (lf 48930482233367) (lf 48930482233367)) (node (lf 8523309111) (lf 8191264170624869285896) (lf 8523309111) (lf 8523309111)) (lf 131407143297191) (lf 5771886603)) (node (node (lf 10625473221738958618640) (lf 102260353269818) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 48933703852041) (lf 909808493555908628) (lf 48933703852041) (lf 48933703852041)) (lf 1859795) (lf 85769423388696)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837769590141796376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1053944575440011322) (lf 1351717) (lf 1351717)) (node (lf 129206375243971) (lf 7453277321781414592534) (lf 129206375243971) (lf 129206375243971)) (lf 8121024600)) (node (node (lf 80999653353768227677749252) (lf 7527082315773431414812) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816082649251) (lf 1026932873683042380) (lf 102816082649251) (lf 102816082649251)) (node (lf 14295916739) (lf 765702103586127908) (lf 14295916739) (lf 14295916739)) (lf 3227973)) (node (node (lf 12013707411) (lf 94566456623148) (lf 12013707411) (lf 12013707411)) (node (lf 3557179428) (lf 7674476113383164837896) (lf 3557179428) (lf 3557179428)) (node (lf 1777873) (lf 114361558171728) (lf 1777873) (lf 1777873)) (lf 98965106901044)) (node (node (lf 120409073868947) (lf 981884780365217846) (lf 120409073868947) (lf 120409073868947)) (node (lf 46734412161093) (lf 6272613637970259607564) (lf 46734412161093) (lf 46734412161093)) (lf 61030076604459) (lf 1035940073810214988))) (node (node (node (lf 7158066364012550996100) (lf 102263037575192) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 8456421440) (lf 15369347237) (lf 15369347237)) (node (lf 42336164282380) (lf 8781559988681230073878) (lf 42336164282380) (lf 42336164282380)) (lf 3293449)) (node (node (lf 253969) (lf 7822338307344378200092) (lf 253969) (lf 253969)) (node (lf 26391299260428) (lf 1026937271729553492) (lf 26391299260428) (lf 26391299260428)) (node (lf 14497259668) (lf 909818389160558630) (lf 14497259668) (lf 14497259668)) (lf 102263909990424)) (node (node (lf 83418980840616371454885892) (lf 98964100087860) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101717107957911) (lf 7305631303900850290696) (lf 101717107957911) (lf 101717107957911)) (node (lf 15504007363) (lf 8191291226307494019142) (lf 15504007363) (lf 15504007363)) (lf 900819990092513334)) (node (node (lf 88521223348365) (lf 954863182332723254) (lf 88521223348365) (lf 88521223348365)) (node (lf 98530627489893313900199942) (lf 909804095509397516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 62129856897103) (lf 9060728918))) (node (node (node (lf 11074183301) (lf 112157702848536) (lf 11074183301) (lf 11074183301)) (node (lf 15503515811) (lf 954873080621727816) (lf 15503515811) (lf 15503515811)) (node (lf 14027448523) (lf 8191264180520473935898) (lf 14027448523) (lf 14027448523)) (lf 3244315)) (node (node (lf 1695903) (lf 810742498980167724) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 126451891093590) (lf 16040468655) (lf 16040468655)) (node (lf 48933972287513) (lf 7969903260431649685546) (lf 48933972287513) (lf 48933972287513)) (lf 9060679704)) (node (node (lf 84022336846697872777953286) (lf 954862084565925940) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550815898) (lf 891787497708224520) (lf 12550815898) (lf 12550815898)) (lf 15369781412) (lf 1026922978950807610)) (node (node (lf 10805829783) (lf 8486529194683838267446) (lf 10805829783) (lf 10805829783)) (node (lf 57729796874311) (lf 720657311219318804) (lf 57729796874311) (lf 57729796874311)) (lf 62129789599792) (lf 128652189499498))) (node (node (node (lf 9731907717) (lf 1035947767908483096) (lf 9731907717) (lf 9731907717)) (node (lf 101166882275492) (lf 1035937873914544200) (lf 101166882275492) (lf 101166882275492)) (node (lf 12396576851988690042896) (lf 936836688792551456) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3195179)) (node (node (lf 11879456909) (lf 900814491527741484) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 1035953266674679908) (lf 3959857203) (lf 3959857203)) (node (lf 122060489179290) (lf 8781623053369664536624) (lf 122060489179290) (lf 122060489179290)) (lf 819749693805658123)) (node (node (lf 48929945329673) (lf 1035926878395613236) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362477601) (lf 936823496263729160) (lf 4362477601) (lf 4362477601)) (lf 1071983720075411622) (lf 125353654517824)) (node (node (lf 10805813393) (lf 102262634971194) (lf 10805813393) (lf 10805813393)) (node (lf 119311039013063) (lf 7969903248337021779988) (lf 119311039013063) (lf 119311039013063)) (lf 2023543) (lf 954857684640038936)))) (node (node (node (node (lf 1335429) (lf 100061329932312) (lf 1335429) (lf 1335429)) (node (lf 55528894275589) (lf 954873077803057216) (lf 55528894275589) (lf 55528894275589)) (node (lf 129207314768067) (lf 999900282413105174) (lf 129207314768067) (lf 129207314768067)) (lf 3187075)) (node (node (lf 95118293082253) (lf 819740898383806492) (lf 95118293082253) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 112158240014412) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 981901281160872082) (lf 909828290805055524) (lf 981901281160872082) (lf 981901281160872082)) (lf 3178833)) (node (node (lf 14161207443) (lf 8412535051706494795828) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 666607518621007880) (lf 101716973740197) (lf 101716973740197)) (node (lf 122060287901856) (lf 130854232637544) (lf 122060287901856) (lf 122060287901856)) (lf 1053941278180196404)) (node (node (lf 1286173) (lf 100063611715638) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 738667311682322444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 58830449360938) (lf 116557561380948))) (node (node (node (lf 2483101701) (lf 7516717080) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 1035953265466703936) (lf 99517413499013) (lf 99517413499013)) (node (lf 114362968260748) (lf 6272613645666841002010) (lf 114362968260748) (lf 114362968260748)) (lf 3211535)) (node (node (lf 1187979) (lf 8043735265026314502172) (lf 1187979) (lf 1187979)) (node (lf 96768634470540) (lf 1053958869091172436) (lf 96768634470540) (lf 96768634470540)) (node (lf 4353854988144777773126) (lf 8191264187117543702566) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 112159514787864)) (node (node (lf 99516339626117) (lf 900818889037381684) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107986675685277846) (lf 720650714149552136) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8634112179769926238370) (lf 999907975907491910) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1026920779927552054)) (node (node (lf 86321998758028) (lf 954863184077553718) (lf 86321998758028) (lf 86321998758028)) (node (lf 127007486173379) (lf 828744804740546580) (lf 127007486173379) (lf 127007486173379)) (lf 131407411994799) (lf 1035947770391609434))) (node (node (node (lf 188423) (lf 1026937269984591896) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 109958679674952) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 6494019613846566944800) (lf 13893198023) (lf 13893198023)) (lf 3211553)) (node (node (lf 1140957193) (lf 819749697698054188) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 8053981270) (lf 1450033) (lf 1450033)) (node (lf 14564360392) (lf 909828291610361904) (lf 14564360392) (lf 14564360392)) (lf 810733704162213916)) (node (node (lf 86871553228934) (lf 1053941275965440052) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362559543) (lf 999873890375729160) (lf 4362559543) (lf 4362559543)) (lf 61029942616103) (lf 102262634921991)) (node (node (lf 14966579351) (lf 1035927977370370102) (lf 14966579351) (lf 14966579351)) (node (lf 57729259986953) (lf 828759098391920660) (lf 57729259986953) (lf 57729259986953)) (lf 974899) (lf 9329115248))) (node (node (node (lf 106507) (lf 125351842578456) (lf 106507) (lf 106507)) (node (lf 101166882259080) (lf 109959216758856) (lf 101166882259080) (lf 101166882259080)) (node (lf 14027448525) (lf 891800694129475616) (lf 14027448525) (lf 14027448525)) (lf 3178801)) (node (node (lf 14026940553) (lf 954857684774584364) (lf 14026940553) (lf 14026940553)) (node (lf 92484965266054652776169490) (lf 125352379547748) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 69825364451415) (lf 118759604551748) (lf 69825364451415) (lf 69825364451415)) (lf 1035922481624170540)) (node (node (lf 50031738724379) (lf 98964503134260) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 1071931485487693832) (lf 5033730115) (lf 5033730115)) (lf 62129454243941) (lf 9329049664)) (node (node (lf 2885984291) (lf 954865383100809274) (lf 2885984291) (lf 2885984291)) (node (lf 118761216090310) (lf 7453178242589612261398) (lf 118761216090310) (lf 118761216090310)) (lf 8121147447) (lf 94566456066072)))) (node (node (node (node (lf 1335431) (lf 100063074762776) (lf 1335431) (lf 1335431)) (node (lf 11611185315) (lf 116554004594752) (lf 11611185315) (lf 11611185315)) (node (lf 8634058124478159274122) (lf 936831191234412566) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3260675)) (node (node (lf 112711552835717) (lf 819740902544556060) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 1053958868151484500) (lf 1417261) (lf 1417261)) (node (lf 48384216547396) (lf 7453277330577507614758) (lf 48384216547396) (lf 48384216547396)) (lf 3285391)) (node (node (lf 46730922074131) (lf 819754096684089396) (lf 46730922074131) (lf 46730922074131)) (node (lf 101167217918116) (lf 7305586267904576503816) (lf 101167217918116) (lf 101167217918116)) (node (lf 6778806339) (lf 108858631045188) (lf 6778806339) (lf 6778806339)) (lf 98964099989511)) (node (node (lf 18143888187405) (lf 900819988549009462) (lf 18143888187405) (lf 18143888187405)) (node (lf 56629748359235) (lf 7969759128750899150860) (lf 56629748359235) (lf 56629748359235)) (lf 130857656139946) (lf 116557561659476))) (node (node (node (lf 2483200005) (lf 109956934729752) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 126452293746752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465223) (lf 7453232287984164061210) (lf 5436465223) (lf 5436465223)) (lf 3326223)) (node (node (lf 1695889) (lf 981870488727535644) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 119854284357718) (lf 3288719399) (lf 3288719399)) (node (lf 1777753) (lf 1071947978162110502) (lf 1777753) (lf 1777753)) (lf 9328836632)) (node (node (lf 810733704834072708) (lf 918833285802065972) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416639157) (lf 7453277314084833198088) (lf 12416639157) (lf 12416639157)) (node (lf 55531981545509) (lf 972891875701358672) (lf 55531981545509) (lf 55531981545509)) (lf 100064618807350)) (node (node (lf 2214846487) (lf 1035927976699150390) (lf 2214846487) (lf 2214846487)) (node (lf 1035941177416278150) (lf 5903651739295679725588) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 131407344681134) (lf 1035953267949748324))) (node (node (node (lf 1237127) (lf 116556286296088) (lf 1237127) (lf 1237127)) (node (lf 11208532105) (lf 8486529204579442917448) (lf 11208532105) (lf 11208532105)) (node (lf 16040714439) (lf 8781442900588476366880) (lf 16040714439) (lf 16040714439)) (lf 3227941)) (node (node (lf 2214731785) (lf 837764096744439852) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 1026940569861783642) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909840411) (lf 1071957878195994672) (lf 52232909840411) (lf 52232909840411)) (lf 954848892238331932)) (node (node (lf 18143619768341) (lf 8412697181293080428596) (lf 18143619768341) (lf 18143619768341)) (node (lf 8523358263) (lf 8191246156226359771144) (lf 8523358263) (lf 8523358263)) (lf 4353927054535982596134) (lf 102263910547514)) (node (node (lf 35736342732825) (lf 100063612108854) (lf 35736342732825) (lf 35736342732825)) (node (lf 57730333745221) (lf 936849887495585812) (lf 57730333745221) (lf 57730333745221)) (lf 64877763379250) (lf 8456699911))) (node (node (node (lf 1155211) (lf 126451354222616) (lf 1155211) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 954875278705459276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027399313) (lf 8191264183819008819232) (lf 14027399313) (lf 14027399313)) (lf 3309873)) (node (node (lf 7674638256168252833928) (lf 94566053756972) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148170899) (lf 126451891175526) (lf 12148170899) (lf 12148170899)) (node (lf 14967070879) (lf 972886383511928902) (lf 14967070879) (lf 14967070879)) (lf 94566053412875)) (node (node (lf 85232590957989897410068490) (lf 837769592020877366) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 7674512144379207122956) (lf 14161600707) (lf 14161600707)) (lf 62129454243913) (lf 9060728896)) (node (node (lf 3422904355) (lf 102262098280506) (lf 3422904355) (lf 3422904355)) (node (lf 118761216090248) (lf 7969714098252183502870) (lf 118761216090248) (lf 118761216090248)) (lf 7986798679) (lf 98961818288152))))) (node (node (node (node (node (lf 548869) (lf 98963563118616) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 1026922978078392378) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 7674593214670058078230) (lf 120410416455883) (lf 120410416455883)) (lf 66528373178456)) (node (node (lf 42334217707533) (lf 8456634392) (lf 42334217707533) (lf 42334217707533)) (node (lf 102815948431523) (lf 8486529206778466173004) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107619411) (lf 7453232293481722200100) (lf 6107619411) (lf 6107619411)) (lf 3309887)) (node (node (lf 5570256915) (lf 1035922480349102124) (lf 5570256915) (lf 5570256915)) (node (lf 12550824083) (lf 8456700016) (lf 12550824083) (lf 12550824083)) (node (lf 1827025) (lf 111063023288394) (lf 1827025) (lf 1827025)) (lf 98960341893131)) (node (node (lf 120409073885339) (lf 837769594302578742) (lf 120409073885339) (lf 120409073885339)) (node (lf 55530236715075) (lf 6272586616372495335436) (lf 55530236715075) (lf 55530236715075)) (lf 66528037642313) (lf 109960223457352))) (node (node (node (lf 1335443) (lf 1053944574500093976) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 125351037157440) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388872717) (lf 7969903249436533407766) (lf 44535388872717) (lf 44535388872717)) (lf 3211529)) (node (node (lf 7527046286980976582794) (lf 85769960554524) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26391299309604) (lf 8486529211176512684116) (lf 26391299309604) (lf 26391299309604)) (node (lf 14497259730) (lf 999900283486847014) (lf 14497259730) (lf 14497259730)) (lf 85771235328024)) (node (node (lf 46732801155093) (lf 98961818386484) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 7453178234893030866952) (lf 1499191) (lf 1499191)) (node (lf 15369789635) (lf 118754235842628) (lf 15369789635) (lf 15369789635)) (lf 837769595577647158)) (node (node (lf 88521223397525) (lf 918834387058524214) (lf 88521223397525) (lf 88521223397525)) (node (lf 56630151012419) (lf 101164465553420) (lf 56630151012419) (lf 56630151012419)) (lf 62129856929895) (lf 9329049686))) (node (node (node (lf 11074084997) (lf 109959216431128) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912193109417990) (lf 918844283200045128) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6375989319) (lf 7453376403172240179226) (lf 6375989319) (lf 6375989319)) (lf 3293463)) (node (node (lf 1433735) (lf 1053928082765594652) (lf 1433735) (lf 1433735)) (node (lf 909359) (lf 125352379449430) (lf 909359) (lf 909359)) (node (lf 48934106505241) (lf 909820588183814186) (lf 48934106505241) (lf 48934106505241)) (lf 128652189450264)) (node (node (lf 954862087519248516) (lf 8043735278220454035508) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 32438948806682) (lf 972878683709308936) (lf 32438948806682) (lf 32438948806682)) (node (lf 57181383196708) (lf 1071975465952804952) (lf 57181383196708) (lf 57181383196708)) (lf 102263910039610)) (node (node (lf 253975) (lf 981884781841825846) (lf 253975) (lf 253975)) (node (lf 57729259987013) (lf 828750302298767380) (lf 57729259987013) (lf 57729259987013)) (lf 62129454063665) (lf 1053968765970890854))) (node (node (node (lf 79791760533807327459983364) (lf 7516897304) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879620745) (lf 8634112164368642523208) (lf 11879620745) (lf 11879620745)) (node (lf 62127843434569) (lf 101165808025632) (lf 62127843434569) (lf 62127843434569)) (lf 3309863)) (node (node (lf 5436219409) (lf 900814489246040108) (lf 5436219409) (lf 5436219409)) (node (lf 97318457409680) (lf 119855224062042) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610245001371) (lf 909823888732012592) (lf 122610245001371) (lf 122610245001371)) (lf 85769960259595)) (node (node (lf 48929945346057) (lf 1026919679140855860) (lf 48929945346057) (lf 48929945346057)) (node (lf 11732417493144888000542) (lf 8781559980984648679432) (lf 11732417493144888000542) (lf 11732417493144888000542)) (lf 135805189808295) (lf 9328836672)) (node (node (lf 10625612834976808796176) (lf 1026922976333267002) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729796874249) (lf 936830091722784788) (lf 57729796874249) (lf 57729796874249)) (lf 1859763) (lf 85769960259608)))) (node (node (node (node (lf 1106053) (lf 100059853537304) (lf 1106053) (lf 1106053)) (node (lf 55528894275619) (lf 102262635364410) (lf 55528894275619) (lf 55528894275619)) (node (lf 129207314784459) (lf 909828289865531414) (lf 129207314784459) (lf 129207314784459)) (lf 8523735135)) (node (node (lf 81000833945388945089052676) (lf 8043591149838238384156) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204361715875) (lf 1035940071998275660) (lf 129204361715875) (lf 129204361715875)) (node (lf 14295916691) (lf 7453277329477995986980) (lf 14295916691) (lf 14295916691)) (lf 3162439)) (node (node (lf 14161191059) (lf 94566456688684) (lf 14161191059) (lf 14161191059)) (node (lf 3557179412) (lf 828743704423596040) (lf 3557179412) (lf 3557179412)) (node (lf 14564335777) (lf 999917876880851032) (lf 14564335777) (lf 14564335777)) (lf 981883684142137396)) (node (node (lf 6862900449933387776138) (lf 1026920777310011446) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55530505183301) (lf 7453205258689818394636) (lf 55530505183301) (lf 55530505183301)) (lf 60480320979018) (lf 112159515082828))) (node (node (node (lf 1089541) (lf 116553870213144) (lf 1089541) (lf 1089541)) (node (lf 12148056197) (lf 1026940568519524416) (lf 12148056197) (lf 12148056197)) (node (lf 13960323274) (lf 936831192845123606) (lf 13960323274) (lf 13960323274)) (lf 3195149)) (node (node (lf 385041) (lf 8412634117704157593628) (lf 385041) (lf 385041)) (node (lf 97318390292621) (lf 1035944470044786772) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775720983) (lf 7453376409769309945894) (lf 52232775720983) (lf 52232775720983)) (lf 9328656408)) (node (node (lf 99516339626131) (lf 7822320306140008218676) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669463) (lf 7453205256490795139080) (lf 135802102669463) (lf 135802102669463)) (node (lf 15504007331) (lf 936857581124190278) (lf 15504007331) (lf 15504007331)) (lf 100064618528822)) (node (node (lf 720662262378037388) (lf 8043735279319965663286) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217785703672605851654) (lf 972854491232108556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 69826572574799) (lf 8456421387))) (node (node (node (lf 738671712145571973) (lf 112158239719448) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 12282355879) (lf 1026930672914841672) (lf 12282355879) (lf 12282355879)) (node (lf 14027448519) (lf 909811794104107034) (lf 14027448519) (lf 14027448519)) (lf 3277083)) (node (node (lf 1695919) (lf 6863008545114027376684) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 126452293746774) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865689) (lf 8191264189316566958122) (lf 66526426865689) (lf 66526426865689)) (lf 8053260299)) (node (node (lf 84023517438318590189256710) (lf 954862085102796852) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550750362) (lf 909801896486141960) (lf 12550750362) (lf 12550750362)) (lf 15369781412) (lf 1035930178205564986)) (node (node (lf 14966595743) (lf 1026920778115612726) (lf 14966595743) (lf 14966595743)) (node (lf 44535120453641) (lf 7453223277486374420500) (lf 44535120453641) (lf 44535120453641)) (lf 62129386946608) (lf 128650914381835))) (node (node (node (lf 13490004101) (lf 119854284357656) (lf 13490004101) (lf 13490004101)) (node (lf 96768164659336) (lf 1053952271484534856) (lf 96768164659336) (lf 96768164659336)) (node (lf 12396716465226540220432) (lf 87967910101024) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3244331)) (node (node (lf 14026940557) (lf 900814491930394668) (lf 14026940557) (lf 14026940557)) (node (lf 3557187619) (lf 1035953267077333092) (lf 3557187619) (lf 3557187619)) (node (lf 120410617757850) (lf 1071953475720249392) (lf 120410617757850) (lf 120410617757850)) (lf 94567328645164)) (node (node (lf 48930482233353) (lf 1035926878798266420) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362469408) (lf 8191327221019652587528) (lf 4362469408) (lf 4362469408)) (lf 1108012517094375590) (lf 126453166161984)) (node (node (lf 88521290514576) (lf 900822188109135930) (lf 88521290514576) (lf 88521290514576)) (node (lf 114912455614601) (lf 8191264177221939052564) (lf 114912455614601) (lf 114912455614601)) (lf 8523817079) (lf 94563771711512)))) (node (node (node (node (lf 1597573) (lf 981884780365135896) (lf 1597573) (lf 1597573)) (node (lf 10773132750418740527108) (lf 109956934729792) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8043708269824413548682) (lf 101165136936982) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3195139)) (node (node (lf 112710479126669) (lf 8412535038512355262492) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633859947400709554314) (lf 112158642733132) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1744981) (lf 909817289648930852) (lf 1744981) (lf 1744981)) (lf 3342673)) (node (node (lf 14161240211) (lf 8486322028001467220020) (lf 14161240211) (lf 14161240211)) (node (lf 101716973740181) (lf 6124994647185017716744) (lf 101716973740181) (lf 101716973740181)) (node (lf 1859683) (lf 936857579513495620) (lf 1859683) (lf 1859683)) (lf 98963563118599)) (node (node (lf 18143888236565) (lf 7822320307239519846454) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681115943860034904068) (lf 7453232280287582666764) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 131407411962027) (lf 1026937272601968724))) (node (node (node (lf 4630585349) (lf 8053587992) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 125352379449408) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758972044) (lf 828750302701420570) (lf 13758972044) (lf 13758972044)) (lf 3244303)) (node (node (lf 1187975) (lf 954848890963263516) (lf 1187975) (lf 1187975)) (node (lf 95119165653132) (lf 116556286525524) (lf 95119165653132) (lf 95119165653132)) (node (lf 4353854988144777773078) (lf 909818391173873702) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 116557292929048)) (node (node (lf 117108525670533) (lf 900818889574252596) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 7453223270889304653832) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1876069) (lf 1071965570348154950) (lf 1876069) (lf 1876069)) (lf 1053942377691824182)) (node (node (lf 87971467526284) (lf 954863184614424630) (lf 87971467526284) (lf 87971467526284)) (node (lf 927851487757353094) (lf 7453160227091591118868) (lf 927851487757353094) (lf 927851487757353094)) (lf 131407344877774) (lf 119856096477274))) (node (node (node (lf 319495) (lf 1035944469373550616) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 109959216545864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972619) (lf 7453250305681208459296) (lf 14966972619) (lf 14966972619)) (lf 3244321)) (node (node (lf 2214731789) (lf 819749698234925100) (lf 2214731789) (lf 2214731789)) (node (lf 35737416605713) (lf 8456634454) (lf 35737416605713) (lf 35737416605713)) (node (lf 1794139) (lf 936849889374634032) (lf 1794139) (lf 1794139)) (lf 837755301926486044)) (node (node (lf 100065692762246) (lf 98963563397172) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362559535) (lf 74773770567688) (lf 4362559535) (lf 4362559535)) (lf 65427989127207) (lf 102262634921995)) (node (node (lf 999887088878043286) (lf 1035927977907241014) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 48933703852101) (lf 7453277320681902964756) (lf 48933703852101) (lf 48933703852101)) (lf 811091) (lf 9060728944))) (node (node (node (lf 221195) (lf 125352379449368) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 109959619412040) (lf 1400875) (lf 1400875)) (node (lf 14027448521) (lf 8781541979780278698016) (lf 14027448521) (lf 14027448521)) (lf 3211569)) (node (node (lf 11879587985) (lf 954857686519414828) (lf 11879587985) (lf 11879587985)) (node (lf 12282405043) (lf 125352782200932) (lf 12282405043) (lf 12282405043)) (node (lf 69825364451407) (lf 12348883012) (lf 69825364451407) (lf 69825364451407)) (lf 1053936880133685292)) (node (node (lf 85231410240267290920763402) (lf 98964503199796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 6272559594774731063308) (lf 5033746499) (lf 5033746499)) (lf 66527500755045) (lf 9060679744)) (node (node (lf 2886000675) (lf 954865383637680186) (lf 2886000675) (lf 2886000675)) (node (lf 114362699792520) (lf 6125039690877872898070) (lf 114362699792520) (lf 114362699792520)) (lf 8523800679) (lf 819754091852234776)))) (node (node (node (node (lf 1597575) (lf 100063611633688) (lf 1597575) (lf 1597575)) (node (lf 12148056227) (lf 1026937269984591936) (lf 12148056227) (lf 12148056227)) (node (lf 1679437) (lf 82470351962134) (lf 1679437) (lf 1679437)) (lf 3293443)) (node (node (lf 112711552966797) (lf 837755296893321244) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131685) (lf 116555749441620) (lf 26941055131685) (lf 26941055131685)) (node (lf 48384216547348) (lf 8781442903887011250214) (lf 48384216547348) (lf 48384216547348)) (lf 3252619)) (node (node (lf 29139004465171) (lf 8412553066105004310580) (lf 29139004465171) (lf 29139004465171)) (node (lf 101167217918100) (lf 7453160220494521352200) (lf 101167217918100) (lf 101167217918100)) (node (lf 7181492323) (lf 972888576092618820) (lf 7181492323) (lf 7181492323)) (lf 98965107179572)) (node (node (lf 17594132414484) (lf 900819989085880374) (lf 17594132414484) (lf 17594132414484)) (node (lf 47834058006599) (lf 765688909446594572) (lf 47834058006599) (lf 47834058006599)) (lf 130857655943338) (lf 116557293273172))) (node (node (node (lf 4630683653) (lf 1026930672914726936) (lf 4630683653) (lf 4630683653)) (node (lf 56628540137507) (lf 128650914381888) (lf 56628540137507) (lf 56628540137507)) (node (lf 6376005711) (lf 7453250302382673575962) (lf 6376005711) (lf 6376005711)) (lf 3195157)) (node (node (lf 1302667) (lf 1026906484464451612) (lf 1302667) (lf 1302667)) (node (lf 401455) (lf 119854821228630) (lf 401455) (lf 401455)) (node (lf 48934106603593) (lf 7453277332776530870314) (lf 48934106603593) (lf 48934106603593)) (lf 119856096296984)) (node (node (lf 954848892909928580) (lf 8412634130898297126964) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416630964) (lf 101164197117960) (lf 12416630964) (lf 12416630964)) (node (lf 57731139018789) (lf 8781623070961850581072) (lf 57731139018789) (lf 57731139018789)) (lf 100064887242806)) (node (node (lf 270367) (lf 100063075024950) (lf 270367) (lf 270367)) (node (lf 1035941177349128326) (lf 6272586620770541846548) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 131407076245678) (lf 1053967666459263076))) (node (node (node (lf 1368199) (lf 116556688949272) (lf 1368199) (lf 1368199)) (node (lf 12416589991) (lf 8634103157169387765832) (lf 12416589991) (lf 12416589991)) (node (lf 16040845519) (lf 909828290536620064) (lf 16040845519) (lf 16040845519)) (lf 3162407)) (node (node (lf 3288473609) (lf 837764097147093036) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 1026940570264436826) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 51683154083914) (lf 7453376415266868084784) (lf 51683154083914) (lf 51683154083914)) (lf 1026906486276390940)) (node (node (lf 13745439023113) (lf 981883682867068980) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523358255) (lf 891787499989942280) (lf 8523358255) (lf 8523358255)) (lf 131407143526599) (lf 109960223064128)) (node (node (lf 35736342732817) (lf 100064014762038) (lf 35736342732817) (lf 35736342732817)) (node (lf 48933166948361) (lf 972878684514615316) (lf 48933166948361) (lf 48933166948361)) (lf 2023651) (lf 9060728952))) (node (node (node (lf 1269899) (lf 126451891093528) (lf 1269899) (lf 1269899)) (node (lf 90068884532267570048622602) (lf 954875279242330188) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 941365585509941392) (lf 909815092638990368) (lf 941365585509941392) (lf 941365585509941392)) (lf 3277107)) (node (node (lf 1204243) (lf 94566456410156) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 126452293828710) (lf 12550856883) (lf 12550856883)) (node (lf 122610177917086) (lf 108864000032838) (lf 122610177917086) (lf 122610177917086)) (lf 94567329103916)) (node (node (lf 102815008792731) (lf 8043618185729653817398) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235342531) (lf 675616914483101708) (lf 15235342531) (lf 15235342531)) (lf 66527500755017) (lf 9329164352)) (node (node (lf 11476967587) (lf 102262635151418) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 720658410730946582) (lf 1663051) (lf 1663051)) (lf 7986798647) (lf 981883680853491736))))) (node (node (node (node (node (lf 286739) (lf 98964099989528) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 1035930176930496570) (lf 15235113123) (lf 15235113123)) (node (lf 129206509478091) (lf 747680008495218710) (lf 129206509478091) (lf 129206509478091)) (lf 8121139304)) (node (node (lf 42333143932933) (lf 8456699928) (lf 42333143932933) (lf 42333143932933)) (node (lf 129204227498147) (lf 1026932872743518284) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107586627) (lf 7453250307880231714852) (lf 6107586627) (lf 6107586627)) (lf 3350935)) (node (node (lf 10134659219) (lf 1053936878858616876) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 630578719186059272) (lf 1482805) (lf 1482805)) (node (lf 14966988961) (lf 1071967774337515594) (lf 14966988961) (lf 14966988961)) (lf 98965375156276)) (node (node (lf 102815008776339) (lf 954863182198341686) (lf 102815008776339) (lf 102815008776339)) (node (lf 46734412128323) (lf 828747003226963980) (lf 46734412128323) (lf 46734412128323)) (lf 13282196222757368004680) (lf 109960491892808))) (node (node (node (lf 1597587) (lf 102262098051096) (lf 1597587) (lf 1597587)) (node (lf 12148121765) (lf 7516897344) (lf 12148121765) (lf 12148121765)) (node (lf 43985633099844) (lf 8191264178321450680342) (lf 43985633099844) (lf 43985633099844)) (lf 3227913)) (node (node (lf 7527046286980775231620) (lf 85770363207708) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26391299309580) (lf 1026937270790029396) (lf 26391299309580) (lf 26391299309580)) (node (lf 118761551708308) (lf 101166210678822) (lf 118761551708308) (lf 118761551708308)) (lf 94567328481304)) (node (node (lf 46732801187861) (lf 1026919677798383668) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691307031) (lf 828750301493461000) (lf 3691307031) (lf 3691307031)) (node (lf 15369789603) (lf 130849266532420) (lf 15369789603) (lf 15369789603)) (lf 100059853537291)) (node (node (lf 88521223397517) (lf 918834387595395126) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630687883331) (lf 909828289194442764) (lf 56630687883331) (lf 56630687883331)) (lf 69826572574827) (lf 9060679766))) (node (node (node (lf 10000375941) (lf 109959619084312) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 954873077937373256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 7674755346455666966554) (lf 7449862223) (lf 7449862223)) (lf 3162395)) (node (node (lf 1695879) (lf 85769960947740) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 125352782102614) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882073) (lf 7453376411968333201450) (lf 66526426882073) (lf 66526426882073)) (lf 9060614168)) (node (node (lf 1237015) (lf 8412670159695316156468) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 999900281473581064) (lf 102816351084699) (lf 102816351084699)) (lf 1876194) (lf 954865384912748602)) (node (node (lf 778271) (lf 981884782378696758) (lf 778271) (lf 778271)) (node (lf 40136939708425) (lf 7453205263087864905748) (lf 40136939708425) (lf 40136939708425)) (lf 62129789796432) (lf 126453166243942))) (node (node (node (lf 9740205138888510980100) (lf 8053768216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416491657) (lf 1035937872975020104) (lf 12416491657) (lf 12416491657)) (node (lf 62127843418185) (lf 891800691847757856) (lf 62127843418185) (lf 62127843418185)) (lf 3326247)) (node (node (lf 9731940489) (lf 8043681230626878980140) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 119855224127578) (lf 1466419) (lf 1466419)) (node (lf 122060489244874) (lf 7969930285327948841008) (lf 122060489244874) (lf 122060489244874)) (lf 85771236081692)) (node (node (lf 18143619751945) (lf 1026919679543509044) (lf 18143619751945) (lf 18143619751945)) (node (lf 11732696719620588290078) (lf 7969930263337716285448) (lf 11732696719620588290078) (lf 11732696719620588290078)) (lf 1108016365720846534) (lf 119856096297024)) (node (node (lf 10625612834976808763408) (lf 1035930175722225722) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 57730333745161) (lf 7453376399873705295892) (lf 57730333745161) (lf 57730333745161)) (lf 1728691) (lf 900814488306286616)))) (node (node (node (node (lf 1138821) (lf 900819985864507416) (lf 1138821) (lf 1138821)) (node (lf 29140078338053) (lf 102263038017594) (lf 29140078338053) (lf 29140078338053)) (node (lf 129206509461699) (lf 936849887629803542) (lf 129206509461699) (lf 129206509461699)) (lf 69826908110942)) (node (node (lf 81000834017446539126980612) (lf 810733702887145500) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167055019) (lf 1035940072535146572) (lf 129205167055019) (lf 129205167055019)) (node (lf 14698569923) (lf 7969786163542802956324) (lf 14698569923) (lf 14698569923)) (lf 3227975)) (node (node (lf 10403111059) (lf 7379517383576880857140) (lf 10403111059) (lf 10403111059)) (node (lf 29140413874196) (lf 7453151213295266594824) (lf 29140413874196) (lf 29140413874196)) (node (lf 1777825) (lf 118759604682840) (lf 1777825) (lf 1777825)) (lf 1026919680415924276)) (node (node (lf 8043492070650799079562) (lf 1035927976698970166) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042054213) (lf 7453223273088327909388) (lf 55531042054213) (lf 55531042054213)) (lf 60480320978986) (lf 112159515148364))) (node (node (node (lf 872488965) (lf 5771886616) (lf 872488965) (lf 872488965)) (node (lf 15369412773) (lf 119854284357696) (lf 15369412773) (lf 15369412773)) (node (lf 114362968260748) (lf 972859989864153110) (lf 114362968260748) (lf 114362968260748)) (lf 3293453)) (node (node (lf 647185) (lf 918820093407363100) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 1035944470581657684) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106488855) (lf 7674755353052736733222) (lf 48934106488855) (lf 48934106488855)) (lf 109960223064088)) (node (node (lf 117108525670547) (lf 900818887292551220) (lf 117108525670547) (lf 117108525670547)) (node (lf 828762948696850582) (lf 7674566185375712411656) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15772442819) (lf 8191327255104513048646) (lf 15772442819) (lf 15772442819)) (lf 1026920777309929479)) (node (node (lf 87971467575444) (lf 8412670160794827784246) (lf 87971467575444) (lf 87971467575444)) (node (lf 127007083520195) (lf 7674755338759085572108) (lf 127007083520195) (lf 127007083520195)) (lf 69826438324327) (lf 9329164374))) (node (node (node (lf 1105927) (lf 116554004594712) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 1035937872303800392) (lf 15503581351) (lf 15503581351)) (node (lf 14966989007) (lf 7453223284083444187168) (lf 14966989007) (lf 14966989007)) (lf 3293467)) (node (node (lf 7600842271574581133446) (lf 819749694476828716) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 128650914381910) (lf 16040452267) (lf 16040452267)) (node (lf 66526426767385) (lf 909820590197129258) (lf 66526426767385) (lf 66526426767385)) (lf 9329115160)) (node (node (lf 84023517546408279781031942) (lf 954862085505450036) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 102816283967642) (lf 936823494653018120) (lf 102816283967642) (lf 102816283967642)) (lf 1876132) (lf 1053944576715079738)) (node (node (lf 10671579287) (lf 1026920778652483638) (lf 10671579287) (lf 10671579287)) (node (lf 57730333745223) (lf 7453232284685629177876) (lf 57730333745223) (lf 57730333745223)) (lf 974947) (lf 128652189565034))) (node (node (node (lf 13490069641) (lf 119854821228568) (lf 13490069641) (lf 13490069641)) (node (lf 101166211170440) (lf 1053952272021405768) (lf 101166211170440) (lf 101166211170440)) (node (lf 12396716465226405969936) (lf 7453376406470775062560) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3260715)) (node (node (lf 10805715081) (lf 918828887755554860) (lf 10805715081) (lf 10805715081)) (node (lf 3557187603) (lf 1053967664647323748) (lf 3557187603) (lf 3557187603)) (node (lf 1826911) (lf 111063023042628) (lf 1826911) (lf 1826911)) (lf 954857688331354156)) (node (node (lf 396334361072549908) (lf 1053941276905127988) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 1597507) (lf 972852293282758664) (lf 1597507) (lf 1597507)) (lf 1108016365720617126) (lf 128652189450304)) (node (node (lf 1335331) (lf 900822188511789114) (lf 1335331) (lf 1335331)) (node (lf 119310502125705) (lf 8781559987581718446100) (lf 119310502125705) (lf 119310502125705)) (lf 8121147495) (lf 94565516541976)))) (node (node (node (node (lf 1138823) (lf 1026920777309929496) (lf 1138823) (lf 1138823)) (node (lf 10773348923200854310916) (lf 109959216431168) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634004080183119200394) (lf 891795194289618966) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3227907)) (node (node (lf 95118293049477) (lf 819740901605031964) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633913990596238000266) (lf 1026937269984608340) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48933972369429) (lf 1071946878650482724) (lf 48933972369429) (lf 48933972369429)) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 819754095744565300) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 828744803935240200) (lf 99517816152213) (lf 99517816152213)) (node (lf 6913040483) (lf 972886377069330500) (lf 6913040483) (lf 6913040483)) (lf 98963563118603)) (node (node (lf 18143888236557) (lf 900819986804178998) (lf 18143888236557) (lf 18143888236557)) (node (lf 1630279) (lf 7305676342096147333132) (lf 1630279) (lf 1630279)) (lf 131407411765419) (lf 116557561593940))) (node (node (node (lf 1409392645) (lf 8456241176) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 125352782102592) (lf 125905692565637) (lf 125905692565637)) (node (lf 13960323212) (lf 7453205266386399789082) (lf 13960323212) (lf 13960323212)) (lf 3260687)) (node (node (lf 1302673) (lf 1026906483659030556) (lf 1302673) (lf 1302673)) (node (lf 96768634421388) (lf 116556689178708) (lf 96768634421388) (lf 96768634421388)) (node (lf 4353827965996922093590) (lf 8781559997477323096102) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 116557561364504)) (node (node (lf 117110136348821) (lf 900818889976905780) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107986675685179542) (lf 7453232278088559411208) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 57731139264581) (lf 7969930299621600002122) (lf 57731139264581) (lf 57731139264581)) (lf 100063074762763)) (node (node (lf 1302559) (lf 954863185017077814) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 7969669061156398088212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131407344877742) (lf 119854821228555))) (node (node (node (lf 581639) (lf 1053958868151468056) (lf 581639) (lf 581639)) (node (lf 11879637157) (lf 109959619199048) (lf 11879637157) (lf 11879637157)) (node (lf 16040714443) (lf 7453277327278972731424) (lf 16040714443) (lf 16040714443)) (lf 3277089)) (node (node (lf 3288473613) (lf 819749698637578284) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446957) (lf 8456699990) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232909905995) (lf 972878686393663536) (lf 52232909905995) (lf 52232909905995)) (lf 85771235622940)) (node (node (lf 100066162565254) (lf 98964100268084) (lf 100066162565254) (lf 100066162565254)) (node (lf 4362559519) (lf 7674737322161552801800) (lf 4362559519) (lf 4362559519)) (lf 57731273252903) (lf 102263910498362)) (node (node (lf 1318945) (lf 1035927978309894198) (lf 1318945) (lf 1318945)) (node (lf 57729796874309) (lf 891813891221798932) (lf 57729796874309) (lf 57729796874309)) (lf 811059) (lf 8456634379))) (node (node (node (lf 352267) (lf 125352782102552) (lf 352267) (lf 352267)) (node (lf 58827831877675) (lf 109959619477576) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027432137) (lf 7674755349754201849888) (lf 14027432137) (lf 14027432137)) (lf 3244337)) (node (node (lf 14027071633) (lf 954857687056285740) (lf 14027071633) (lf 14027071633)) (node (lf 12550840499) (lf 125352782266468) (lf 12550840499) (lf 12550840499)) (node (lf 69825364418639) (lf 909835988728627270) (lf 69825364418639) (lf 69825364418639)) (lf 94567329038380)) (node (node (lf 85232590831888008332066826) (lf 837769590544482358) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3615931174303144902723) (lf 666609715228344332) (lf 3615931174303144902723) (lf 3615931174303144902723)) (lf 57731273498697) (lf 8053587979)) (node (node (lf 3422871587) (lf 954865384040333370) (lf 3422871587) (lf 3422871587)) (node (lf 118760746303624) (lf 828750302432985110) (lf 118760746303624) (lf 118760746303624)) (lf 8523800663) (lf 900818886352863256)))) (node (node (node (node (lf 1204363) (lf 100064014286872) (lf 1204363) (lf 1204363)) (node (lf 15369281699) (lf 116555749425216) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921925) (lf 7453376400973216923670) (lf 44535388921925) (lf 44535388921925)) (lf 3318163)) (node (node (lf 6346382602072256233604) (lf 837755300651417628) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 116556286312532) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734747664404) (lf 909828290939273254) (lf 46734747664404) (lf 46734747664404)) (lf 3187075)) (node (node (lf 29139004497941) (lf 837768494790950964) (lf 29139004497941) (lf 29139004497941)) (node (lf 828761849185206420) (lf 7674521149379438624776) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6913024067) (lf 972891874627551300) (lf 6913024067) (lf 6913024067)) (lf 98964099989515)) (node (node (lf 17594132414476) (lf 900819989488533558) (lf 17594132414476) (lf 17594132414476)) (node (lf 56630151028807) (lf 7453277316283856453644) (lf 56630151028807) (lf 56630151028807)) (lf 129207784521898) (lf 125353654517846))) (node (node (node (lf 4630814725) (lf 1035937872303685656) (lf 4630814725) (lf 4630814725)) (node (lf 56628540203047) (lf 8053981248) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449747535) (lf 7453277323980437848090) (lf 7449747535) (lf 7449747535)) (lf 3162391)) (node (node (lf 1433739) (lf 1026906485001322524) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 119855223881814) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882133) (lf 7969786166841337839658) (lf 66526426882133) (lf 66526426882133)) (lf 125353386082328)) (node (node (lf 954862087519248530) (lf 918833287546896436) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1531963) (lf 891813890416492552) (lf 1531963) (lf 1531963)) (node (lf 57181383442500) (lf 999913473465630800) (lf 57181383442500) (lf 57181383442500)) (lf 100064618856502)) (node (node (lf 2080595991) (lf 100063611895862) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 828747003763834900) (lf 1646665) (lf 1646665)) (lf 62129856913489) (lf 125353654616164))) (node (node (node (lf 1630343) (lf 125351037157400) (lf 1630343) (lf 1630343)) (node (lf 11879637129) (lf 1026930673720262728) (lf 11879637129) (lf 11879637129)) (node (lf 1712209) (lf 936849888300892192) (lf 1712209) (lf 1712209)) (lf 3211559)) (node (node (lf 5435957257) (lf 94565516705836) (lf 5435957257) (lf 5435957257)) (node (lf 11216124835161333678096) (lf 1035947769116541018) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 51683154083866) (lf 8781541988576371720240) (lf 51683154083866) (lf 51683154083866)) (lf 1035913685531148316)) (node (node (lf 48929945346069) (lf 981883683269722164) (lf 48929945346069) (lf 48929945346069)) (node (lf 8523358239) (lf 7674755336560062316552) (lf 8523358239) (lf 8523358239)) (lf 127008828350631) (lf 112159514787904)) (node (node (lf 35736342700049) (lf 100064014827574) (lf 35736342700049) (lf 35736342700049)) (node (lf 57729259970569) (lf 999900282278887444) (lf 57729259970569) (lf 57729259970569)) (lf 2023635) (lf 8456699915))) (node (node (node (lf 1400971) (lf 126452293746712) (lf 1400971) (lf 1400971)) (node (lf 90068884532267569981440010) (lf 112157702930508) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 8781559994178788212768) (lf 1728595) (lf 1728595)) (lf 3211583)) (node (node (lf 1812111379) (lf 981879284820557868) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 126452293894246) (lf 12282388643) (lf 12282388643)) (node (lf 14967054545) (lf 1071965575314260038) (lf 14967054545) (lf 14967054545)) (lf 94566456066059)) (node (node (lf 120407194837147) (lf 8412553067204515938358) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161633475) (lf 7453160222693544607756) (lf 14161633475) (lf 14161633475)) (lf 66528037642341) (lf 109960223178824)) (node (node (lf 12013838499) (lf 102263037804602) (lf 12013838499) (lf 12013838499)) (node (lf 43435877294147) (lf 7453223278585886048278) (lf 43435877294147) (lf 43435877294147)) (lf 7986667575) (lf 1026919677798285336))))))
set_option maxRecDepth 524288 in
private def p25669 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d40e082471936326459b8c03172a0af41a1805102060a7c13e866d0cd61a7435086410cfe38540a7836902c205942798c51167732c42818cb2848f070403a80550586384c59d8cbd18162e7c1a181f50206034c017827f0cda19ac34e86a10c2e1984319800b048e02c41b783a50aa210e466e83bd80be0ef2709c2c300aa01d47098e63868607d470cc27f0cda1a743308dac9c270b0c0e08c0916722e6471280dd18aa36e40b28ccb0a0600bc66680dd03820b0c6dc81651996389462a805500ea14346648e4f0c621a7c31180671c070f6466246819cc61a046f1cc3b187e2e2461e8055058601cc14f8e028d03398c03a81c11c32070403a82c30d0232f4605834303ea040c4c5c17b12fb384c13f49778af6333a340c2c3038225f44c5897701ba1a046f18e251b72399c62a497796720d0c1a6897693170b0c0e0836b1bc6040c4c58b3918aa03746dc8e6782ca39962818cca93170b0c02a81c100ea0d0c4c54de38586015403a8c0916fe0d0c6d6829f1bc609f2731ce6318760c9c5f94e6380ea07044e48e19993632646018b95057a0d0c081829f02f609f4709ce130c9927260e0807500aa0b0c1938c0b163a30245bf80dd068607d4017829f04fe19b433586710d3a1a8434b86270c6619d4317806300ce02c416e82db0116023c0ed83bf0872119420e8bf9184603dc23e46858d2e1a12340c2c300aa070471486811b59262e6d6817b1c321992340c6610d3a1a024bec4eb131627241ac834d12f9398664f8e5f864e3032323c69f0c8d397622884329cb701cc06b82a30072022a72cc5571b5d37e66fc827e9caf17e42ed4e558546035c6d54e5381ce010402c81e50326028423b80709ca301541214e4f81ca10f40584e2380aa388a726c0f9089a033a44ec4851abd2246448835b1139392e0f882409c930c9c6d64e4782ba018a346c68d0c4539160c981ec9c870a6c16d4e418006018a6e8cdd1016138fe15f8dac8833020420c4e3d81d6033a20dc081083538ee1938db89c7309fc00381749c6f17fc2ed4e35805e023a719cded0cd9184e06e84450aae184a6dacdb5016118ee31d80b09c630d4c0f0461387a601443094e2f853a0b6a716c4b11ba538ae31880b09b5f36bc12146378c6e02c26bbc04b1aed389e0288e269c530d0c1b24e278066018a712c16101b60aec6dc42df86d60b7a6dcc0511bb61a5c3328241000e000c6dc4ddb80a218ac3228dda9ba3374412246378c6e1a0e34d86829c47040c0df807706860c9c0ba8e151baa192a6e0c00b0162370430a4e218d2e19c270fc1071c3b016c0e981529c37070403a836502ea1a1470cc6970c9d385e31980b09b870d0c0588dc302e937be6f781e09c2b040c0a5427980ee09e2709c69b0cdd38460458e0f8ce21a5c3174e0d80f603ac1578de88c43188434a4e0b89063826266849c9c0f37543364e058c7202c26c2c2eb061919a63348d8505b5380e0fa8de59bca36b26e6c0e91b9936966d288fe9c0311440674dff81ce18d26d3c0b7017a369a6fec2eb061537ee13d8df9816237043354df78d3e19a26fac16100c537ce0588dd11b5937c634e86609bdf19546f6c69d0c4d37ae02a8dea9ba7014c0588dd3029d36060218d809bd700c4031462d8d4218b26d4cda905b937a6024809e9bcf01dc02a81f51bbe379613d8de38cbe3786350866a9ba337443304dcf80aa377a31ac07b0082027a310c0b10c4218ea30cc6350161184e05886310c6a184c30c86230d1e373c03346918cca1a5c3484ddf83ea090a6eec1ab03d919ee081867a9bb7018c000814a9bb3022c16d862d0d4219d26ebc44b019d19ee33d80b09bab1a743204dd38c82374634e86348cf718dc6bf814a8c3f187c33d4dcf800a0eb26e6c07b0356369a6e5c69b0c9936de6db865c9b9306fc0a54dc78d3e19726e2c6a10c911a3634f868c9b8719246e0c6a10c6536d66da86389b7f02c431886130ca2078a6dec10702a136ee321869b0cc536e60a580630c7e36de34f86228c7b1a8431e4d79810235e26dac2411b67187c3324db18a3216326d7c6650162187c31c4dad83ea09026d5c2db1b5302c4339869f0c61369e023809e9b4b13cc47d4da388be10b20c8c07d0321368626188fc9b3f17b430343098232082c1844d9d812a10da6cdc1730339366617a831c9b2f07fc0154d95890a137a6c9c34b069a0c0c14a4533804a009c2994d91812a07ac0d84d8f829212d26c6c2cd0529362e206842c9b13120424d4d6786f2359a546c08108a60de420d4a85950a2a342b9857f151d2a36549857515192a165448a870af22a126c3cd8716ce0f2c5ac4d879b062dac1e78b569b0b1a7c3394d8387c20f245ae43b580be0ed26c0c05901de01c26bfc69b0c8535f617b831a84030304063802a83ff07fc10085e89af7017c22983b49af3115420d4d77863204ea6bac05901ee0fc40384d7381de35c60e581ec9adf04342494d6d863205126b5c0f505c935a616585bc9acf020422984149acb08bc2a74d63839a07b26b0c44d07da0ed2112c239044a00aa6afc40109b9138e2008590888713d427184430c1d357620084e088eb11d423d80ce9ab717c46acc4c70c11355e08a818e9aab17cc3044d53891612340154d518c12353e2e9830a9a9b0b5c2e64d4b84060b3412a4d49890a13726a3c2d70549) (q (ReplayFast.packedGroup 6 0x19dc14d81af0c6919de16d86770d3a196c10b853d19891a2e15e807703ea1974345897d171230dc14f8de384f619ac35086750cc925f60fa82bd12fa2e9c62e80d7053e065c6054ddb81fa041c3268d619ac2065c0ca8b789ac32e340cc8bc692fb07d44be829f053a099c5c7497d857a01dc1a1827f0cd61a8433a866d0d3a196c3328b8d01ae302c0cc897d00862f1a605c077068609fc33886970c5e1934000808a8ccb0af4332497d83262e340cc8bc7020e04ec1838319189e00e410a468b8d16090e62081f500ee0af41338c39053a090c13d468b83ea01dc15e81c1068609fc33586a10ca61a2c605897d18b9302e33586a10ca607d4121829d04ce313c4bec0e106d60792345c0e703ea064c31a829b048519a662e819517b11996070836b05b5090e33586a10cea19b434e86610082039c02a82bd00b601c4121866501ca038463b8c7d07da155c6374665857a0b6c16e836b18fa155c2e28c6f07da31da32ec05b0396055a326c07703820d0c4be817482230af464c8c3b03820d0c0888c5107270dac0708343057a0e4c64f464980ee195c329869b0d4219bc3248e38872701dc1338c8503e60a74334827e822301dc02d81cb02a2009400f801101fa04440838bcf07262e5406b829f006e0664320ce1104f90e4e02d80ef00e235cc11dc3bf01de01dc0c981750c96193434e869b0d1619bc13f827d0012000c0f9829b190a028c133841d063a08ec29a8393195505360a6865d187e326c65e8c0b00ea07041a1810300aa0b0c0fa832704fe091c336866b0ce21a7435086970c8219fc32783ab029e38a41b4817503b613cc0c98c5719c603bc6b1465d857a190c3478ddb187a30245cc80750382040c19386390c8b321c1338cc28c73035c02a805903e20a8c01c82410cca197434b869f0c72187431786450ce602c4005808f029e0b741b783a308c6331c6b08cc89bb70af403b81f51bb62fcc5bf834304fe19b4335869d0d42196c3308675181a0a7c06b81f500aa099c5ff80391bbe0b7410b85731851376e19381f500ee015415e8ddb17120a7c6f24ddb864e35d60fa807700aa0af41a18e188d1f0af464c8c3b18062e5403b81c10686014c08180d7053e09f433586710d421a5c319864f016205d40c98197033231445e780ef1b0207b40e68cb31c9e111465783ed1959190e15e805901ce010416a80550d1e30f4604807503820c9c32180711aea315407081631986332c13383f107de333c6438cc9198e07c421d8e589aeb0164073804100e2040c02a8cc31b5a376c33280e50d2e33243228d7507da053c66584af198d376e081807500aa36b466786650cba1a5c34f86390c8a193c33980b1029e376c0c981ab02ee2f44278815f1cca33326edc04100b2039c038807b0c6a028414d82dd0b8a11dc6644643864e0eac321869b0cc60af46618dad80aa099c7258c868d1f0af43478bf3064e07d403b80551b5a198434e866d04f60a744c5cc3904ce3102347c1f500ee015415e834304fe19b433586710d3a1a8434b86610cea193c34780e51c9207d402a804101ce0af402c8c2300e230a41f682430aae307a347c3430382015415e8dad1cc20c9c347826717f22ffc1b58e2e8d1f399c073863504ce0ac21d5c1c100aa0c9c70a42d58082039c02c8c991876300c029898b015e03940708caf18a235d465882d50cda1a743478071077e0fb46558cad095e0dc41d542d59806040c1a1807701ce0af413f827d1bd207cc16a8193190a386c1338e609317300c08181c119320d0c03b82bd1316064c0ba864d0d3619bc13f81f3190a099c64f498b80820164073807100f60af431a80a11bd20a6c33586a10cea0b7465a84770b8a32ba31bc0ed0859091e03a898a829b091c7098c9b19322cdc61d8c0300ee0d0c06e81c10206376c0bd817503260534628816106d618dc33586a10ca6079a31bc0dd00a201dc15e827f1bd2000c0768caf00c632d431385c50d3a19dc16f414d8326014403b82bd01d237a4336869d0c82378c65986371a9205326f1c66b0d4218cc336869d0c82378a6f4c07700f609fc13e81f3053637a46424ddb81ba01441a18077057a192c326869d0d36189c337827f04fa000c14d8ddb1bea31426edc0511b9a391c5e7463f8206070406e8051068601dc15e8e6302f613d4659863f02c218dc628463f838203740288343057a385431f869f0c46014403b8ddb0d2e19c4720827e8c6f05942818cb089eb18dc6e9814f09ea191434283688c6f13cc278863706d1398e02880770c96193434e869b0c8219bc70a827d02c2057414d8c511b9a2f3a709c24700aa0b0c709832717e6302c58e8c0900ea0d0c0fa827f0cda1a743138e629cd3064c0f24e6780ea064c0d5817501fe2ed2731c0dd183200d403383df1851384e16180551c262c9461f8c3d17e6037403b81f5038a38946d68db9186e19840ae869d178219b46e6829b04f5384e161805500ea398c0e082c3197a302459c8e2501ba31546dc89c982ca1a062878cca848f1a0412389c91936326459b8c3b18062e5415e80770686014406e81c1020600bc14f827d0cda19ac338869d0d421a5c31386410c6618bc045819718a2378c65985030a0e32c4657816507c601926f1c0dd00a20af40588e4f09e232bc0a681650a1a32c24e4c32713922fca123cde30d02) (ReplayFast.packedGroup 6 0x90c30c81c70a06312a121c5110a06311c21e8c4a815f07bc0168325065e02bc0f7802d064a190c1218c55198630f407081b906d60aec1338c87199e07c412086631b8e195c33982df0b8a2e7c66442439aea090a237c0ff0c990e4e32f8de1066f0d0c13f40af83de00b419280af065f30fc65e82dd85820d0c0fa82d584fe19b46f8824084770cbc2f08336815f010407381ef00aa00b419282bb047630f403a81c100e20efc0578cc31b5a199c6d98dc7199e19f470286730cee33342838cc90b8a0b74237829b083a028a057c3bf057602bc0728cc907da33146678cc706e2155c1228691075908ee0f782bb005a0c940fa864f0cbe378413f827b053a0d0c4c541ef805a0c9461d8c9919360d0c16081c103de2e5414f80d704fa19b43378de11c4237b46ea8dcb0d0619d431783690ce20dac6288c9f04762cdc017869b0116064c16a8c03039607b407b8caf05ba119c03342d5820619040a7817b02ca13cc59d423b972a035c64c829f18761a3c1338d73190a064c0f98c0a83df30ec0e08c9905820d0c64d802d064a07bc59b80dd047631441b5836519ba19fc5e78de1008e09fc13e80070536386c0c98de90c6e029a11dcc3b0c7e300c0e58651047606ac5e7423b987618fc60181cb0ca200c461d80ff0c7e300c0e580dd00a20704160834300ea064c0ba864b1b8a37b470b815300c6019c21c8027022605ac1df83b509da32c465684fd0a1a11141e68cb883df01ec61d81c119320b041a18c9b005a039c16a8393008231440e58d73007601c45e780ff12fa07bc11d832b193d13d60e384f499bb06e466e4c0b8582302a671c0731bb12e7e03d8e528d4301546d7469f80aa3742309c2bb0c251936160864c85bf0af416f469d80be39320ddc1bb1c491a6e0398e348d330afc6f3469787c6360a34ac04b1ad9019e028806680c70144031406980a201a2032c05100c905d603a817484830154120408f80e6023a13dc07704f505de03a817682f701d40bd43ad80ae0eb2045c073011505e603a8178848b0154122414f80a6053a0a5c05302950236039808c84ff01dc13f427d80ee09f230bc69d0c2d196e34e865a8d131a7c71546118d3e1842343c6870d3119f6343869485e71a6c17946578d36195a30ac6a10c29196635086888c3b1a8432c42f38cfa0bca005c61d0015186e30d800a8c2f185c00546158c2a002a308c61100151a2e06d805119c519c61a181c105820d9232ec051037203740b38031032a338a327c0551c7d190608180531b91189e03f8d8c882b020420a40a780f6029a051c07b0145105e040841684ab017412a429980fe0a62149c07f05250a5603f8294852f01fc14b43b780be0eda0acc05b02b101c602c8070814301ec050409f80f6027a052c07b0149054e02d8152877701f46ab418f80fa063a0c6c07d03190ee602f83b882ab017c1dd414d86f235ea088c05d1a9500ee0d58650805b0534016803b02aa30fc64d8cbd173e01d40e082c3068607d413f86710d2e193c08886350d15055615e865d02aa30ec5c48c3d186e01cc14f81f51bc505560e0864102aa189c59c4ce39bde018a0aac2bd00b607d46ed81548c8301d415e8c99166e31445ca834301ba065c017829f0c8133860e58bd580b636f201dc14d007630fc64d8cbd00ea07041a182c303ea09fc33886970c9e0544345cc570d1619545ea468b80ea03fc0ca817482a3016c0e5815101fa25f201dc02d029a00ec61e8c991672070432e862798aa0dac313866b8caa2f42330c52f00551956083863380b60552313c0dd02ce06546f78dea807700b40a6868b00b6338c01d8b25186e02c46708bc08b57011c09d8da706320ac2058c36b037a03740b38deb0c4e1a7432a81e68077016c0588ce1007502c615e807703ea0d0c13f866b0d4218cc336869d0cc2189c30b81c100aa03fc3268195165a037401880b11bbe002c03384390aa20dbc1cd83bf076e31ba01dc2bd00ee07d41a1827f0cd61a8433a86330cda1a7433081c100aa016c5878bc701ba0dac0588ddf05be10e42a885ab17de16f405c80c900760542671c2bd00b62cdc61d8c5101ba07041a1836b19ba2f3c670c10702a933760b381950c920782646c0dd1bd525f60748e450c991a2e32e814c82af016c0ab465181d207b201dc0fd00220d0c03b82bd00f609fc326866b03261a8404f86751c8500b60a6802d187e326c65e807503820d0c16181f504fe19c434b864f00762e7c088863518ae03540cb8c0b054232341338cd28c6b016c0e58150822301d407e810702ea06645ea403b997a0b0c03a81f5068609fc33586a10c6619b434e8661038200ec62b804101ce015402d80711bbe33942ab8cdd07da338407180b1087a338c0e981568077016c0e58d7302a2064c07e864c805b053415e81110d1630f403a81c10cba3154070836b00762e640cb802d0c6a330a016c02d008a321c1518dd88c6b2e6461e807500aa016c31a810702a202dc0e9807104ce333464386771ca918d65cc8bd1006e315461e819701c201d46ec82a30c63099c643403b98aa0dac61e81c1057a330c02080e718aa038461e807500aa016c03882670076041c0a881d3199a18d40c98677016218c434f865103c919de21e844519920fb4663463581ce0ac431a403b84ce321c0f88ccf01ce31540708bd10076))) (q (q (ReplayFast.packedGroup 6 0x19dc6704635857e07d41a1864d04fe03f43368df10cba18dc31a4695857e1a460fa81930cfe0d0c13f866d1baa0eac6b88b1c8cff0afc0fa834304fe19b46f88d730cbb09a4730864e8ca305d415f86510cba070433f8649965a0d0c0f1c64903c519fe0ba802d057e07d41a1864d1c4609fc07e866d1be219fc347c64f0d170c94319467f84d2303232ec65102ea07d432e8b090c9a388c07f8b1d161e072c6ee465d8ca205d415f81f50cba0d0c3268e2304fe03f45bf866d0c6a19de6f886368cbb19440ba802d04d219fc33b865c8cff00b4134865102ea141c33bc1ab0ccf07d432680ff17b119460168175057e07d403b80550ca207043338b09068601ec13f866d1bc2375470b83ab08722c7402d80cf03a62d8c22386758c862d92333c6670ce709a45d34667832637fc14d86659c1a198e15f826919263414677853d007e00ea32ec175057e07d403b8055005a016432e8343038209fc3368de11baa385c1d5843916fe072c067834d0d55197615f81f51bfe0a6c13d866d1baa35cc13483ab1819194601682cb06860d342ce88248c97064c6ff809f165a011c0ca8b0e8a0f03240f6427d85360b920bac63f166e05d45ca80d3193230ec0018c3b193218fc59b8175172a034c017802d00c6065c62880f503820d0c16080d300a201d43118df70d1209f414d82e5059632dc21f8447195e141c6594175805a18fc59b8c3b1932192c62880db0ca2000e0ba862300c60004001864c82eb0d0c16086471bee05d4003827e8ca3036c0758193032a38345e78c85008e027c14d82c103dd192e64f8651193230ec016864b03562f3c07f864d03e6194e1318c8482eb0d0c0e081748ca3064c325c02d1876326431f8b371c1a321401980eb05820d0c6f4866d1bda01a465a83df195518fe31f8c9e807707cc13d803b042d191609e814502160c6a321c5bd0b761906294859e8c7f09a4016463982a6009c1da4637864a193a318c1e3011a18b4329445988b2055230fc5230b3d184e294856c8b5711641da408b8542022a2aac6890c46380c03344d9889a0ed2213c03518310e7e096821d00550e661b88c6e865f06fc0b28e1717d610f42818bec85ab1a6415dcd050aae33da122c1f500ee34045ec8d05181a06fc0af8d0307de33dc2ab843b0d41090e14d81af1bfd07e63278dbb0c8107be0f9803304f638cc031408b807207cc0458e0f04f50796174830a83771444216403b8cb619b2016c02d03de00ec61f8cbd03ea0b04095c34301bb0c9416a40af833211ba01dc03b03de00b406e80af19862e6462a836b187a065c0958c87064a079459c81bb0cba30245e8810700960c640d8813a83cb2e6462a836b187a065c318812b8576035c01c82a319c5037601681ef015e30f401d8b9901ba0c940f28b39198600bc06b81c100ea0aec02a812b1b6618ac70280670c86332c1f38cce83ef119c213412b8396070415d83250482091400381f903ee07c4643824302562f4416fc10702a504ae01780d700ea0aec02a82df1c2e1864316863d1b8a37b4046817502ee019c031816b1bfa04ac241838b09350b7e01780d705be188c31286470c7a05d40bb8dfd0c6e04aa16fc39f00cd090e0c9819901622f420f2c64501ae0aec01c81f10546090432f862d0116064c6b940dd8476302419280750382040c06e8b3901ae0aec6dc8165199619d419280d70576070403a810301ba2ce46dc815d17a200bc0f081f1190e059466581f703f215440f28ccf0326154c2ab855519a2331c22d82430c9605dc2818ccd09b2176a121cded00ce07fe1df815483cb35dc34a80270c86134428183b91ba633342588cc683c3015412086631b6635fc3158e05029e10e4033800b077e0e741b785aa81bb0aec1338639190d02c60838d76815f07bc0fa82bb007600b41928d7517120a7c13d866d1be2193a01dc1ef005a0c9419780af03de00b40588c3d167201d40e0803b18aa0dac32e8bd1064a06ec6048107008e037415d807b00aa07840b68ccb1986387466681e5048207c464381ff198e184c66741e586d6198c6d98dc70cae3814339843d0cca332414d81e501da064c04f41e1864a06ec604836b01ba0aec0f0824100061a2c03181930c560b7c30f829b0cc9078619281bb18120dac06e86631b8e195c33981e10cca064c14d82de80770aec06e82430396070403a8055064a00ec5e880ff00620e640fc81f703e2321c32881930c7e05ac66586670ceb190c34f4667809203a406e86430c3218ec6f6867d00ce25dc6d4829b01461074288846d1991190e281850d199a10f4664439f887215441df839f02aa331a31fc03101fe070415d8c8d0c4618943238dc70c7a05dc12281290c6f120c2ed8555199d0e660e5803b17a200c406e82bb00aa090432f8db30c56381421c80670c2a0efc1b783990b570ed46634243838201d4192823b1812040c6dc815d02ca2f4466581ab0a06194466680cb0b56009c18083390c020ef466384451c5902c60f780af005a090c05841ff820e016c196832b0632050425185e903fe0df401540b183ea0aec192864f0cbe198c6f0865704fe09ec1a1829b164a30dc06e80b106d606ec0de8bc117e639a416fc1071b4e054a121c32503ea01dc15d80550c9e197c6d98df11bc218ac13f827b06860a6c5928dcd01ba2f04646816b1892) (ReplayFast.packedGroup 6 0x10403883ed04860b521cacbd918ba05a4681436f805a09a4620802d000e09a413281c101e207d402a8d0100c610fc3318d07053605da0bacd6106dd00ee00382bf000200b407a803b02ea000c592839b057e07d402a8077036e072c0e68b1d16c60d0c0ddc103064e13d41234003800e00b4132800303560b043318c3905422e22001c265057e000c33f8b891872310c6268039054218a20bac1f502ea2c9458781bb01ea35c458e850d048b057c5b041758c9205d40c982690ccd05d607a8269072a0104050847700e100ee01680f5000e0afc0fa8055048a00ec5928b5f02ea0e6e0f6819303562c240458b3504c62d0201dc007057e00b4132839b187231340018b8900720a8401d853d18850e6e016826904ca001c15f867f032606ac1b7cba70116324a160c2bf0a3d0916016800705822d040168007058231040168001000e0b04122832d8326199c0034245872a03d415f804100e235cc12242c185820cae1348b248583014407a81f500aa09a40ba81ed0377064c13e4175836e07340ba8b62815b19341d280ff01162de2028cb5f04d23402003c001005a30ec31f8b3700a202b462880db02ce05b40b08c9f179e32c460181071c3a32cc0038439087a11146578cad07d618cc1da80b186560cb4054c37d06f617a2003cc510372018c00381f3015232140c98e0d016102b631f8b37015a037c2888cae815b327c01680010c7e2cdc0568bcf00a230ec0dd8b9506de32bc1cd81930582022c329439b81ea35c42868c0302ca32c21b7c63f166e00b40008c3b00a202b45e781bb172a03d432981c1058207cc0458063032610f40f681cd196506ee07a8dcd03560abc6b181ed0a22321465981b7195e07cc0bac43d00c502b607a8051187603fc0ae816b180632c46b881930a1a140c6578cb3038610f4054c0770582370a031c07705820d0c6fc400381e2010c0d581bb01410006001800100c62ce406d80df18aa01a62888cc880c700b405280018006018c06d80df000230dc2888c468003000c03180d301b602b4068817500022e3403481f5068609fc3368dd51be20eac2378b7e80d32de407f81f50686193413f81930cda37541d58d71066d0006054800300c6037c06d817503ea02b4068802d06de0d0c13f866d1bda375432d8df10756373c5fc81070736064c326834d000201a4413857b18f90e6e0238e0d013e04ec627829b060e00cc10a436f83ea373414d827b0cda37546f8864f064a338428883ab184505461ef8c688153000c03180df01b605d40fa80a9015a01540a88bc718ee0d0c07f803104fe19b46f68df10c2e0dbc0348dcf077e0e6c2a8863718dd054600180630c6a05d206ec1f5068603740a8463581a202b406f85110c6918de22683b68c6b07d45f4834301fe09fc326866d032637541d58d711845018e01680630ca118a629e803a8aa70fac0aa4377974e035462e41f998ba038c680406386ee018c0ba8003015a00b42a981f5068609fc3368df103f21846083868e8aa709a40fa80ad0686193413f80fd0cda37c432783250c66397a28fc1f5068609fc3368df10cba11be327832519c10dde0ba8003015a034401686910c6e0ddc3398b0886ef00b40ba800301a202b4348834d06ee2d0405680d10d22192c14d81930cc90dde1348b2d06860774410406382ea00b400180d100c60ddc333439583ea121a1bbc17503ea00b400180d100c60d86134827d88de2c3a0fcc1f5163a0d0c1d58e0704fd018e03186950cd1018e031826903c72c3c0ca8b2c80c7064c6b88269163a0c9c0fc40038006330c001817503c600b461e827d00c62e62094c193032e315407a8d7080c700bc03186250c7a18b40e0805500ea0b0c31186891b8e38ec6048263190e07c41b08e51064a04a4335436183e2389c6db824084fb03ac1618263190e333c0f880331c4e188c3128dc70c3a39442a98cd10596331429e827d042d086617a831a83df0fbc03841e3800600b459c80a584d2330a001c1e3000600b40ba80a517120afc0fa837704f60a8461c82631881029605281bd186e07bc3118e2700c630e40188e0d03562f020f7c2bf03ea371c6fb864f06c209fa052c51f186e310415f81f5014a07bc31186291b8e37dc32b864f1c6209fa0f7ce2704c630e2052c0eb057e07d40c98e0d187207bc713829b0c4a029404f861d0cb210740238bc118863134019853d07be086409383948a3f03ac15f8e3b17e6072c6b881ab178200c403186231b8e193c1928156816335840588b7f032e2fe2058c1930a3e02c431a8ba68a3f2e3c0cb8c4e890f1a645d343a5971e02bc5e6433796fe02bc5da400382ea078c15f81f500060ddc19b41298c8e04a21bbc66d1bda018c01a802f1755000e01681750006078a0bbc2cb05c9000e15f81f50686000c13f81930cda38346f68e2700c600d464a412981fe06643088177011a04a428f83a5090e0e1c1bb4699815e2f6233bc5230a8d18d60cb8c5c83c705d415f802d0c6a03c407580f5164a2cb458481c10686065c0f14635805a18d4328cb250c9309a4620463582ea0afc01686510c6a070431b8649057e022c1328269192518de04182bf03ea064c0cb8d61165a010c1a1827f0cda375432d83ab17f2376c132813b189e0c1c01c82a1042918d615f81f50d2a18d41a180af1c4609fc5878b1d0cda)) (q (ReplayFast.packedGroup 6 0x1a2003c031014a2ce461e803b173200bc0308c0919c204a419282c304c6321c0f88241000e197c6d9862d0c560234033846100d1018605289c9167101461318c86807703d403a8dcd03560abc6b88c871812070416181f10066040c19381e08063029459c8bd102d61a02003c07500aa0b0c0e08db48007000401680070062034400180db01be0184069803b18ee2e3462e8c37057e07d402a805100c62fe408381ba80c705942858c7880a330dc0568bc702d631e407f80770686193413f8193023e19b4706865b0c2e313c10a829b013e0044057839918d100ee2888baf0076308c0b2850f1a6d00ee62382bf01b9000e0168651000600c40038001005a00ec0288063168200c406880070086090a031c0ab057e07d41348b2d03be018c58e8107068609fc33786830ce20d9c19281590192032c0e98b630c1a19d2031c26902c6142c5b0405183ea078c134805107e20e52028c0d100e201041bb403b800600c401681f9011609a40718b5e8007014401d8003164900ee016800700a200ec0ba405180763104288803b168201441968d728077001c15f81f5005a0cac031803b0256338201dc02d0062001c03181cb0075018e0288031015603440038001005a018c0018b1d020607d406c864d039a3912031c0fd0a1a09a412280b080a300c4016806301c60142031c063005a143c0bc40d9857e07d45b18343064e09fc123866d0cde3754341814f09e60da2031c031000e0004016806301b205e60458c5c81b303640bac2c11681036605580d1057e07d41348b1d16be2d8408180d9161237340d5829b04f6358c193866d16c63754256814e80c7018c05880fd02be09a45b040fd84d22c72058c269161d022e1348b2c807703440fa803a80c7340c5ec815f181900ee0f6819306c100c600382bf00aa01dc000803b011600c461b816702da05846208bc118922fcc0838e1d189606f40318c47015e31142228174815f0fac31980b109b1018e0b38bc102c22fcc0de81071c3a312c15f805500ee05e2018c02d0002001c01d808b015e00c40db806301fa07520ddc34304fe19b46f8868e80c70b7c0e080f9057e07d402a834300c609fc21c8e210c5e06ec0b68161184a309c22384451856307c165869d07d601ec23e8b7f083a00bc0cb808c83770d0c15f81f500aa01dc5fc81bb18f506de045802d0002001c01d80af006207fc0e982bb036d0b562de86130b750aee0b081d302da30940fa82bf068609fc3368df1089e30a46e785510aae154c60f427d8a6219820ffc2df036e05b40b084ff184906de5fc816509fe31e2057c031015e03f608380fc82f310f40bace051b661a3a07ec68b05b902be01880af0196070415f81f500aa07541a1806309de09fc3368ded1be203f40b08c230876307c21382bf1b9e019c2a881fe82a3009c085810d077a04162ae85610bd103f60fa82bf068609fc33786830cda375463b8bf90876040c0b28327048e053c1b485f7090a12ca057c2df03820afc0fa805500ee0d0c03180af05aa040c0b08327048e13d463d40af83ea0afc1a1827f0cde372c0e0805500c613bc05780fd03b619340bc810509b903f60fa82bf068610e45fc8103048e135427e40af857e07d402a834300c609fc21c866f1b961a0c338832717f213f426a817b02f213b407e8193032e122409e804716fd00c60db80ad057e07d402a834304fe19b46f680af03a605d40b3803118fa0544033417583ea0afc1a1827f0cda37c40e0805500c610e45e3817502da2fac6e783eb0aa20552057c1c100c610e407c80ad00b609f40b3816b015e31e45c684ff00f631ec0678447059631fa13ec1c100c610e40568bc702da2fac27f817507d618e20dbc05503ea0afc05681c100c609f40e981b702ce31dc21e8c7a84fb10e4056805b04fa059c0578c77171a10fc03d80eb18fe0b2c067427d887202b402d8be9036e10fc5f78e1d0596007c71e8dda836f0aec5f440ad815a2fe40b38bb4815b05740b08bc6811700ec00382bf000200b405681b7178209f4623808b03962fcc0b2850d189109f60db8bc1057e09f4045c08b188109f60e68c4b087a09f40e58bf284fb0afc02a8077038a0c9c6f9408b81ea07b40c981ab04c62e240458c38836f00c40b58c490a1a140c6238c4b087a0afc02a8077038e18646f6806707ca3132056c511005a0004003803b015a03d413e81b703da064c0fa864d01fa040c0a98c0c84fb0cbc0dbc1b70396073415f81f500aa0d0c031827f0cda37c413e82d4865f03d40f6819303560afc0fa83430c9a09fc081866d1be211bc5bf808b04c62ffa056c511015905d65f68be70382111403140ad815a07d40ba8486857710f45f640ad857e07d402a817501ea0d0c13f8de105760cdc6b8819304c602b215dc07702ba0cbc5f4417581ea0afc0fa805502ea0afc0fa805506860704031827f087219b43378df11b9609f415d81cb039a0b56611843d184d0aee03d81ed019e016c733427d864e193a0bac0c905960704031897d01fe2fa421f8bee8077001c0fa8001007605d45928b2d03c62c9415f81f5068609f413f8b1d0cda37c4308427d83ea0afc1a1827f0cde1a0c08183270c9a076c33841e383c609f20bac007005a0dbc32480f102ea010c134824380e20fb415f81f505760e4c6e7417584ca0afc134817501e2) (ReplayFast.packedGroup 6 0x142c5ab46bf96be058c310850b163212c435f4b1980b6016458c83c1163d2ce61e58b388d7f058c25d87ab02561e9a310c1630a161afc1ef83d90c42017c696408f8546023a35fc62100be1afc361cb651a291afe02f862102c6016c60b850d18ce05845a086cb0afa160c36186810d7d2d06310805f1a3518861e983cd078e348c0b1850d16820f4c1e3862102c231b25a0cb5f078e0f4c31084b10d71188602d8c1c88db188423644af8b06182a256c3cf07b62d2a0b1c4af16be144425683d116be016c02c816316422dbc2588b6082c7016c02c83cf1666058c59144ad80be016c02c8b4116b22c6c5ae84ad16c31e8c2c287a69683017c34bc6971a2e0f9c68d469787ba2d021e8c3c707a60f4469244af80be01645b0869716ee12bc5ab4b77879e0f445b54b6196ee2d842574b7780be01646c38b6e96eb08441884b6187a60f3469d4b5f96be2d8402f8b75095e141469783e71a6512be02f84ae96eb0f341e983d11a86141469d4b6196be017c02c8b611b0e2d7402f80591b0e2dbc02f80591b0e0f245b54b6196be14145b04b7196ba0f0c5aa4b6d96b22d441e28b6e96c3017c02c8b6d16b60f3c5b84b5f8a162d8402c8b7516ee14045b84b0b96be108c5854b7d830a1df25bbc059079614045b44b7596c2017c02c850116b52d8625d805f00b62d841ec83df078e2dd46958c210a0631c40b086cb0d7217c43024b7580be13fc6994b618a022d825b2c3e51a352d8e63383cd18d52d8602f8d19079a0f4c2858d3e96830f7c6984b3b8ba60c32257c4af07c60f9469844af9a520f9c696416382c612bc35c4b39878a2d3a2b7c5210a9115ae2b785dd0ad52cde2ec85d309652cd62f6860e965b10342cc4b25813a10da4e4c5170a7d0dc602d8059139100b61b8802c963b17d42d4860e961f2d140b18b169393262c4e48b0d00b6016452fc15b162d272602d898b00b22c9a4c5c98b02c2059c5d9498b978a05745fb497d82c2318a13dc185035d08d611a827b063525de02e805b05ea0cd2412c05f00ba1e7e290856c8efb0bf41a546db839e054a352c4a502811a8602080e700e11a7e29485a089b716c4294856682f7136c0bd4381870217a2272c4e51acd1a76025854c8d37054c19c469987fa163234ac08903451a462bf8d9e861f175c187468f8a3214fa346c5410b9e181a345c5d50b191a162f686048d07103421a46818a42151a122c245061919fe20384328cfb10dc33ac50b094919ce2d38db08ce30bec09883208cdf169428e858c8cd702741594641810201fc320466985a61722333c07b00fe08d415a4665844e0c8a331c1210c2119862fe851d0bb5197623385c68cb7020403e84ea8cb319645c0841f16f91966210842318350dd61ba8dc08ca715fc3034651810201ec21a464f872214fa326c22f0a91192e092830c8c93020403e847f090613b4378464789a2129231fc57f0c7b17cc30346399ab61e7a31ac2e90c5118be174830c8c5701ec03e81b28c53047c1864447842237f20ccc5190a81065e13b819580fe111c0ca819703322f0a0cac44700f601fc5ba81951715188e03d807d0c3304640d9446f810201f423746138c26186435481270d6d1866090811f0e11184e35286d3024a1b6a308c4810982127225ac5ff0292130425a455d82320c322aac51904ee154e20085928a3f049424e44f580f601f40d84487841637f2237c48909d9118603d807f0569113e27784de888f01ec03f807d170a30cc0cd8bbc888b0d8c3be443f80f601f461a8b8703362efa213c01f017a0562103c4830939081610282070bd10fc60fe8292808b011403843ad8b0615fc53343ab8af215f42ba8a5e874b16a4539439b8906137a1ccc5190a850e56210841f16ed09e614e82788727158c12a43778c2a18921b7c1f3054209e21b4c52b06cf18042f44365817602e42dd4361839e043c0ac42bf88a60afa19bc58f065f09d41a4432d8b9e183a195c2fd06910c7e04e81b485bf145c2a042dd844e0c6a0a2c109031904fe0a28011027d0b0624484a4857f0de41db42bb813a0ada157c5d70a8509ee2f2854c848f122425342458bae14fa121c2f7069d07fe24484a883f301cc03b80aa83eb17b405741e3899a18220f0c5e30a8d073617a831e83830a241a741bb897e12720dcc5a70b2106de291859882f310342734175830a13a20a7c2e7061904ae2f68608825312742e8860881fb173c29f40dd826a12a206cc5270a4a00aa069c48909cd03462f88608816307ac0f480ce815f12ec30440ad826e0c82055c2d7054d029609381a0811b12fc304408b845e0c6a034c2890b350196291854880c70a241a4406185d60d12028c1fd052900ee28c8592806b120c2704033886e1062018c5290b3100be15e836b1c0a1a141b2402d806a0f1c1d6868d00c9001e02080a08007073c087818c800300b400080031932029459c800718aa059c0b6816119862f446658c09020e387466682c301b630f40dc807500aa00c45cc802f006633240578cc7088a1a24311803b00cd00ce0838e1d199a10f42aa4031820e387466682c301b630f40dc807500aa00c466480af198e111434486230076019c019805080770f4c6674031808e03ac0838e1d199a036c21e863b0d1219f43118e0300ce11ac019841d190e0abc05140079986029459c800701be)))) (q (q (ReplayFast.packedGroup 6 0x2a0a725c42f1b61389e2798e269c9317dc723c4f31c49391604c81b4865b0cb42c7442f87fa0b5c15580831a8e162c2178db89c87169c71f4e418b02338a217c45f085d38fe28c858e9c7b0b941364e3b84220c2a71cc1250c5d347605483bc8c630e443184bad8716347c68e8421175938d60d781b1008e0502719c4cd1aa9113e0b8844e9c630ff46d1444b86760c7220cc44b083138be0d483209be30bdc6ff8df117b108e60998239064138b62d28e2b85ae1722714c2c70691389e2d385f90c1d38962d3860e9c47115420b4e1b8c12174c657830a9c3313346834e158842172a074c1af036603a40514e1389063572708c5a70b8d2f462008bd086cf14841b34e0f8462153a706c5f30bde26c2703c015013231a26e4c0bd1b911abe0b186ae9c0b37941a44e038036082414580ce9be337c46f44d2f89e634ba6ffc07d069537e62f685f30bde275a6fbc153047537d628e85a50b1d24462f985f1122137ce2b68567049e16ea6f8c0c5052937be4aa8d5b100924c62c289309bdb0d2c1a6807f1bc937ae03e807f069937a66f2802b1bcf06041a54de586060c140154de38be617c44c44c6998d210d26efc2c705293776118854a8cf7014c33d43378a3a16bc19b4ddb8c020944290856897c32f8426f4dd9897612aa65bc401196d2eae2798baa9bab05c46ae4d339a660c2a6e9c401065e06e26e8c2fd065d373e2b6856908b60ed26e4c0c91b25371e14e85c89b8b13cc3074c6d890a31b234dc3490696189c0be81810d35066e16b819a8c33020c30c4dc38932182a6dec5e30ad136ee2d185c89b730b5c2e54db785460c42577c21118b92976577857f0b0a2972577caef0b0629b26dac4ab0976182a695c5f10c0d3486023809e96d3348469583c716d136ce1c089d89b5f271c518835b15cd36b64e3838111fd36a6300852d0bd1369e02380eb013d363604c84369b0f18242f68c20957f17b42f88abe9a2b17bc2f88acc879f0f841ed83cf1a29360e2f283489af710dc6ff83f4843f149c10f854896772cec30440af8bde02ba6bbc527044615226bac14d0ad535ce3008251067135c63178d55023212ec2534d6d809612a2612cc250529358e17e83509ac30b4c6634d57890a2a7a6a5c48309022af2612c5271849350e24c82af855e0c2a69fc1d70a2534de2f78608977b09445de4d3385ce0d22683c125025133de1c8849e99cb0a541a44ce384220662670c0e9013d33762f085e50acd334628e85af0ab1333e2eb858c83370db4155819b0621333665c81e4996318046584ccb84222fca664c17106a1331e0eb836c998b0b3c1a44cc385d2395a1c0c21103c90dfe1bf83809973082c2b74cb78a3a16bc2c64bbd8c022ef2154c089055132d602480a099670ba464d4cb184a215b2657c20b0a9d32b61c88cab824e2faa64fc1710149326e105830a993312440c584e897d72fac24f4c9587221282649c481191b0e4424d436985fa0da2643c37908a6105a642c44b094a122c244841a98ff130c3024c7d910213145374c7b8c0617a263ccd85061a0ba44bf4c7783da144a637c12f005531b627984dc98d702ec06581ec98d3106c225843698cf169c59ac4f31669318e2bf858114dd31762c0854498ab058c3c2475d82c61d72628c17100c1313e0128190989b133c3044c4b82321272624c5ed03c5311e22f85cc988b04947054c4384a215aa620c17d036130fe2408aba987b05cc0304c3b824e361261cc457059e30e25e8cbd10b2530e614c8029083530de2bc8606839f15e46cf410f839e043c0c74c3584161532619c4570b7530ae59d860697c305c41a54bdb8a2e15cc29f492197c2170c5ed490f92420d6c4874a678b4e16bc53341bb890206ea614c1211c1515661d08558984f0d644fd4c2583fa1532610c5f112b129965328a6c983f12fc06841bb824e06ea60dc477086d305e093862e981b049c24e4c0b846e1532604c5d70619300e463812715692ffe105831097f3049c1864bf3824e0c425f7c22b0a9d0b3611585488407080c166829887d70fac2b54bed893a2fae2ec830c97130b3c2dd4b419aaa246a1cfc22d073d2ce62ba8b40806f035401b415188b6054234bc45f1711023e01c808e87a30f4c59c41c387a21a5a0bdc1c302f50eb62ba83ac896b120425a46db821e1b6a5f3c57305bd0e4e168839297b30bdc1a44bcd979a028c0098015052a033420b4bd18baa13825e7c07500ee01825e6c0b901760a540148416978f117416780ce978708441544bc182320c425dfc18516c92ef617e8330976b04943084baf8afe182a5d5c5f70c1d2e7e2f2856c866b179c19a4b9585ee0d2a35dc39107311ade36786b7097e1aea5c7c5fb0be217dc57f40f581f203d42894b8d89e622725c5c5810af616145754b89879a1b0a5c3ca6514d616945384a658b52169c5324b81908a15e441f4b77955e0e445474a5b8ae616042bf8a68875729841d58a5a800f039c0034b65891213a25b0c1d102892d7e296802a8c4f080c31345b78a5e102c2cc45b58b6a03342db4b5985120ac25a0c5ef0c0d2cbe17485da96570f045b446318906126a01bc0370c612ca616b836c8d871b0c1ec83df1a592c7e2f884b28c63066c3184b198bc612a235fc1e1095118865948b2f07822caa0b1c62102c6017c02c86bf16962d7402f805907ae) (q (ReplayFast.packedGroup 6 0xcc17e844f16fa39447488a1319c62c142c08a76806700cc479c8f3097e13344348e5710c923ce4798e57153a23d6263885891e721742638aa0905b286c263882c889f0bf47318e4705fa11dc7318e5111e6355c17e84bb11da215c16b836d03ae0d2c227851291e72ae455a8e49153d00ce6868d1100661fbe6c78d790996130452a4033897611dc236803305fa394447687ef03ae144c6e484fd08aa10b2476cab51106130456947ef8b4e1fbc59488579452130441a47ef97562a7a236c185172900ce55c888709822b5a00ec1750976007401981a70fde21042f6846d0c0d21066d088ec8fdf05d425d801d006637c43f747f394e2130c56847ef8976069c420463f926e130c4ac4033803a05d4019863f099a1fcc34887ee8c7f23e434888f4806700cc00e863f02e900ce00e8175097600cc23b885711e61a6e264869a91e7215c4ca84cd1075215e25f84c313291f9e3f388e50fdb133c3f647e78986131c3f348419082215c52884cf10c5215e42b8583099e338c3fd4857932e0e0449748418986131c42188411c9e1fda3f5c7eb097e13343f647eb91e6131c3f5463f942a18fa427ca9b098e215a31fc84f153a18fc4d54a15897e133443188651c9e1fea427c5f1098e194c42c469b899e213a00ec175003a1a6c48688e106b6235234dcdb309761a6c0d38e911a120e044ed80db1339284e6718be115a6160452a469b8d3636cc28c8a131b5a392c17382e913be2f844df4a1392ae2574649897505ce2f8234dc1851c6a0d2a0d3c2c10d3500760ba801d034e363c6bc84cb098228544cb835b14ad2656509899506b6292a6c7ca9f10b613145244d79908a12f443341a782ea12ec23b803385ee00cc2898dc90696061427e80cd08aa35e4717843280670bdc0e2834b064206140d38d79019a00cc2194d7980a22f62688cab3159e13044404d0d91ee23ec26087f09a1329dc4868e411609340e2ff8d8e82eb05d4305817519f715fc7304c858bda17cc4ee4bc38aea15fc4b4469b88ee1294255848b086e10b40d58d790a2511b62c1857f11d110be13a8e96858b0614276417582ea0bf47318e47085e1a6c2558e87058a05d417e8e6308da3a4c5e044d78bbe1292162ce870d3610bc26b890712de084416246a5823212aa26bc6a5085e1a6c255842f1d0e05d417e8e631ca2135c34d8bc3035212942458c6897870d3c0d8827501062f0c4868e4312111a9621781750d3612ac17e81c489af25c44ab8e4912e911b64b8895d1282374c4ba41c5834a0d2a0bac42f1d0e1a6c0e28db31c4e179c1738175094e157471b42c5978212aa0e2ce9b1cc6379c20e8e99067a135c6e484fd02b2033405d843908e6117422a82e519ae30446308d031a12344416281c501c2014c03c85c308d9135e6d98e9b1cc6394419e8e991bce14642898c8508e611dc748834b06c2343468184d719f60ed400a848b0d4a129a67dcc111a1a33ec25889bf19862b5a74cce991d37179c2524e99869606942554e958bea2b2a71bc95712ba25d4279895712ba22744a0469b9d2a10bc7478e95085e389c34d85df0951389e7438db3069606147438e371b5a3a6447d890d1212389c46a4e999c760ba44ef89bf1c92276a74ace8702323a5417382fd061a38da74bc3fd0b253a5621784a31d0e13441a581851c8e3a447368e93842223ec47f8be112193a464b888cb126a036c4ba4db39b66241a747c5e709513a36138804504d53a2e2bb8afa9d0f00742174e7388022a02728ce8715cd37c617b81371ce60c8200ec2f7026e0c846ff8e511d1600746f84e8b843a39c26c7c4f31b1d30fe2418c3e9cfb05246084e559caa1812217ce7d085d3a26734831a9cfb2ebc730c6091ca717b42f88ad49b1f12146c74d93872239f2217ce53085d05d62f3818502ea13b427c85090102105c0d88d93002a02e40514e5385fa0bdc1738e371c6a392c28c89d9147a0d6c5814e4b9b5a355c2ed85f91cc2243271ac2f7060a179c0c281750a1238d271bc92b12320d6c4ba4c9392ba25bc4ab89191aae146471b45598b4a156262ec909042225c2318c38f18b9036e2c085a71ca500b606d8441005910be2178e4b1cc6324c3188a9517c22a02725ca9f1572392c5f08aa29c972acc55c8185069e09d471f85a7156937260be8dc89c8f2b3c5818be115c110be2178acf16062f847318ae0885f10bc7238e631d0e355c7258be115a5392e2d38bab11f6392c5144e8795c63a162d38e8386923a0613a8e3e9c97392c24d853d1ca517e62fb85f9137d391e54f8ab50bee398c7238aa2885f2b5c55c8481121a290c5828e6315ce127408c834b02e21384217820b04220c844ba4cc785ae331a73fc0bb09f90bce179861a9cfb0e3c5224c9399262af26abc4831aad39ee2b985a51ca539e623c8473019d112e09b844a9cef2b1c6ad88769ceb04643174be189e62f825afc52b16bd2f862428be09ce7129c2458df09ce3354c2544e578b4e395a737c2111cdb0c44735c119095137c610e822d1be139a610e822d0055399e30082510a560ebc2b64e6593ba242e1c0890a9cc706141a54e6192ea0e044ef4e5f8be217cc4dc4e599aaa03444dc4e578afe394a6d9cdb312dd39562e785409ca706642e4829d1c7d3946099822d0641393e2bf8ce29c9b09d415246bb95c21aec5414c939926) (ReplayFast.packedGroup 6 0x1cf435e8b3b0d8b131c3d246bd8e7a192405981d7017e020403f85790d7a0db43b68521059a0b943768cd3197a0cf413b8eb30e891af62e08ccf06191ab632d81d70d5a1b2435e86b30d8a1004705c30d06da175c2e0858c9c131b2408f86e08fb31344255476b86da1c1a3b0c4d1094d192632d80bd016607b43158119026e1cf432487610afe1b243da8e0b0f2d1d8636087b11c161e52377c73d0ed615fc3b946498cb602f405981ed0c5604dc08c873d0c921ab43b38e0b0ec1192632d80bd016607b43158119026e3aec33381d70e7a19243cb8b290ddd1926324835916521f62324c6a70c92382275dc2430e7a1d1c3558e0b0e911d2e39e874b0afe1d423c9c4c7099a1e4a32dc5090cb53ae6237801700f6008c00f800f00423ade09e8ba102811f8600b807b0046003c0108ba08e7b1cf43bc807f00fa358c3f04743884236e2394c33b05ea022a222c743088a1ca23a1c6c306a61d0a34fc08100fe1a7a75ac51d0b4a337e13b858e8e4b190c2ce46c386b20d6c392444187a61b0a1bac44106e91f863ab83590fc1327664e855719bd2e7e2f08b9e9d670bf46ff4eb1810201fc2cf473d8fc21cf41ad8778848701fc03e82428def1bdc3e582770ea13abe013848f031b13b40c684e69d5b3ab41428e04942b1224252850b14293ab6015818b1bd9101620284f909cd3aae291802705120c14034861f069e115c0c584149d5301fc040861e81d70a245ac82b501d60282753c22705610bbe2c0865c823b0bbc08e830c9787101c21640ef81de01124b1c57510f525865e189610af2258a752c5d706153a8e26687fa9d4315e44394e9f900e084443a4e9d916a04944474e99954e15d45564e97899a217a74ac60106713a4e294859a994f329c1938c149d231b6c19c4dd385a6374a5b0c4ed16c2139a743c2110d1928ee142834e8ab3119c6914389808e029a0e8c1d10695085e2bd855881470bb4186408f869e0c541828140803700a4010801b00263812020c041014500262d3858e800b0a8c00480050cbe18b430e808f042e146c1c4853e84330cec10c49e7959621f42608aae931f28ec4f38363131d18ee0de80e30c7539fe1678298984f11340aa4b0f871a14fa33cca27184e2b5232bc6570cf105b6587816d02c23042102c20505252ee60b08bb89ce713540c74e5781f211f24cbc5f30be2265a72ac0b7019611f2728c0890fe106360e8818c9c9f055c31980b7002201c2478c45306f20ef2477c40d09d91fa647887e901a223ba3f4c8ef11e2131c3f44e4b8afe3952686c7eb1a19391e12886010a5215a26d5cd5309490396072843d1b55374e28c8dd30a81375e25f812a81ef072403e80f71bad39061b9803f0c352e262cb8b889c6f148c2cd4ca3864e328a71ac1191b092d1e294806892fb304c4be8b469c5f0ff42cc4e27878e348a6f8c3a7075237026f3c601067625da599c15d02b62cca6eec05b00b22c8a1bbc37700cd374e71f820b04ea0ac26e4c5e909460c826dbc601189e179419c4db385122f626d6cb190a99368603482891b0530e604e843481af165c61c408f81ae023a017c1bd005d363e6db836c9af308ac2b74d11808601c2684c281069918a6175862899c7120c5eec12109392096290864c8603180441285211cce37741804b4597ba2d140ae8c1099af032406585ba997f01f404084ec96db070c5b64637857e18dc21643338666096419c40e78bbe178408b40a381ce028a649c5250a8d323e56b8a77097a2ae2644c5e50bba0cca63ec249041129462f68a5098cf12fc52b480b86b2202a627c6010ad906460e481909437286c5214ba1836a06c40968ba094bf09dc152498b93162c9c52f8b0c97f70e8456b4bc9891612a25d0c07d00552e6e627829297232e4465f8ba10542323a5c8cb91053a0a8c5cd4b9197220a7c64448cd86b60d644664bb78bbe373a3f6c1830fd92e3e16382cb0b352cfe17b831c966309dc0304b21957a39cc5674b1196422f245888161176d2c865988b2102ce2fea598c15b02ba2cc2568cdfd14012a6e05b8e7e94a32e3c74a4995932a243250dca1106a6277a50ac4090859284e0bf84e891d3180418085e8905b20b447449e194420d644fa4995960609dc508497b87960f9459f48f9825a00aa479c2f905f600aa180c2ff060200aa474c9eb06c6264a225c1370645036e06d844a91cf354c015812f094d239604e843290c70d641ad897a90af335c1b58c60909f0d4c415484193c20d8c4c3482d86b60d644c2410b821604342f445f98bda17e23f9c4670b991fb624884e88c7f181c6cf8d14889f148c166444b90ae288206dc82d097e20b4266882e80670124051401d82ea12ec01981a7003a036c52e8d9f0fe5036e0ba84bb003a00cc0d38c7d159d00760ba84bb003a00cc0d38b7d01b6112c22788410fda18fc47447ed89861fb231fc8e518ce239a06dc01d16fa0bf406d884e889f113c31f8d9f0b06294c26388428c7f2b542618a74889f393c72b863e81b705d425d8033034e036c5398ad3098a220a06dc175097600cc0d3801d16fa0bf4728844f01b6169c5d58a54889f29dc56b84c5110d112e17e844a806705d400e8b7d05fa00cc2278e46806705d401988f30fd500ce00e8b7d05fa00cc427ce51121a2f8447d4033803a00cc0ba444f909e12fc26688628067))) (q (q (ReplayFast.packedGroup 6 0xb0409f43ed87da184a19ac5df06691f162ee85e50e311efe09a812f16bd1ef623b842c8f7712fc6c447958f2a25ba3dac2d3188d1ece64985470bc6149c25480dd18dd1ec62d485c683fb07f473f47a584a608223cbc17309bd1e564a985f10c12131c401479388ba16ea3c6c48117b91a562638e7c8cbf15dc28b8b0e8c5b048434a461d82220d22151c21515f616bc58042158b4e16a457c403995fe2c142d28b02800b07c402a82a3007201cc32f80050c5a187430a8e5b023a08523c5c08905550a66294852d05311e262068b61092204f402386828ee72a8426688688edf167c2cc82cf0b791a6e3b784c30d351dbe3b784c7099a291a3b7c839097e20ea3b6c0771bf51dae14882088ecf145c327475f9d4a15023adc3fd01a51d462c0857f14ed1d3e263877e8e9b17942a3474b969e10845a647498cb230623a3c0a90769004e00980250279141e05c85068e8b04cc0968b5e8e7b06c402381ae86eb01e41ba47398212063a0e4c1090392063a39ac2fb0c651c6605483b88e27218c4c4470f952a0d6c4d343ab87562e2c38785830afa2ba2387cb8b0e1e2bca388c4fb14251c3e29a8b8b1d151c360148293052e0b3c2db46b18a621ac22a5c0d90a951c2614482b48e0f151c70780d88e07089c10c41138bd23a5408981528def009c00a813a853f0a7c459811f12890a7e090812511190a7614f8ba317260a745ce46a7918e047c4b8416b8b522eaa0b2cb4502ca2ecc0b58b1682cb05940af8b0c82db05b435343098bae14542a6830909511bce1fe8c388de3131c09546ef8512167a358c40d0b3d1a260ed82d718ae316c2c58c528c4710b421a843d81da027a1d6c43d038e1a22150c6230d620d6c1b1882083df010c0f7429f853e33041508c90853f0a8c14f8c8a87570eac1d68a5b14e51bb62da85bd08ae167a374c40700611b8617b83208dbf0dec25446d981f21b622cbc5971cfd090619382408dbb157c2b285e88db30b2c70043bd81760ef2033c0df00cd1b5e04981b48d931b2436986d51672286a36ac98f14120d4c4eb46d393a228dc1a98a048d9320b435b8b390d831b044c6836313c91b061ad835912fd1ade4c7835b06b22602359c6b3119e23641b188e28d67233446b835311b91ac6311884f106d188e311881e8d4f3184593816517ed199e4168a1a8cb72884452812712550e561ca8be48847196c5f4842316f5196e212841f16f119265bb8aea8287011c0a1463983122e52311c80b1019184e0798d10888b26dc4fb8353144510fe4ff89c106a628aa1a1c3cd07822d52166c3d71a51065e09b862a832b1adc3764017811209dc05540018e7a01ec03e80010cb60d0c7548017087e065c38687190e263ae42bc81ad0e221b4c2908195059a09dc3744197802e0d0c000873d032e3ae431c87b50af215bc3d941978686199c21f833f1d5200040cb873c887f005c000843f04861d243f086d5088a1d1221fc0170cb60004386870308de3ae413d8612802f10fc00b83430e7a090c3a88579104a1d3200bc017087f196c32440178002005c19f83431d521cf433381978dae15e4412807b00fa06b436f87c5032e1bca00bc65b0002005c03d8023001e008421f86230e322e843704623887e0d0c32d80010e7a005c03d8023003e003c01085790c463ada31cc22f0685188e3118137104a1b7a21fc119067e0d0c00f800f032605cc09d86670ca2068421f86b301121a9a21fc65109aa3aa436186b10cce1bb21a1c73d0db2090c3a583430de218e42bf86c90d821b840b9843f02321dcc361c1db033910fe1a186f10db2090c3a5873d0c7215fc36086e102e60004377843f06760d4c39c46c18db200043f046398e7a18e436043438db2090c3a580010e7a01ec03e846f1d7206b436186ef0dee15fc36e83430d811bde03d807d1d7206b436483430dc11b6632d873d0e3215fc38746d780f601f40d686e10dee0652361c73d0f2e15fc3ca46138da6184c3838eb908de1c24354807f00fa076c5e2833d0686358c381434383b63ae41a181948d570cec6cc43439d7201f409083431775111600082431d72111423787470d5604840ed833b1789111636184450eb51ade36b86b18ede1d9c3af87450d5b09dc040807b00fe01f40448b99170a10040b9874e8cb7000439e86b70cb60c1c007801f028201ec03e81ad0c262cea32dc73d0cb6161435b86ad060e007c007813b16761b6408f87d90d611b663ec86d88deb047c59d46c583c2191a35bc73d0d8a1e4c35b46c5860e007c00786ad0276376235ec3bd07e51ab600084f48cb71cf436486c50002196c03d807d023206b4704465b96761cf2000c6510001192639e87190afe15e438786238d021c42000c64903ae1cf400087190afe15e438787110a420b34374870705ae1daa000c0bd016607b4311865b03ae000437786f10d5a1af418682eb05d21d2c75987388d7b382c35e46f18e7a1ed42bf87b08d5b1ab439e84010d7a1efc3e585750c821f1a35ec73d0afe15e43de86410f751ab639e878d0afe1e22000c73d0cb6075c00086ad0d7a1d7c3c685790f1614841668b290fd11af6754873d08021dbc3e585790f8a0db429082d7059a1bd2356c73d0ece1ed42bc87b30a420b3459486f080033aa4356873d010201fc03e86bd0f9600042bc830d0f8a0ba412887348d7b) (ReplayFast.packedGroup 6 0x9bc13580f100e11cfe09b86aa8e77178c2f3889a801b00343fe4491801a1242396c00d0f951cae006895283cf00340f34723801a1efa38ec00d0f65152e006854a8e1700345af4707801a1d1236cc00d0db11c060068e708da3003475646cb801a23a206cc00d01b11b1e0068daa8d73003470246b5801a1c1a357c00d1bd11a8e00688e68d3b00344794697801a39e2312c00d1cd118560068de48bfb00346f640b1801a02c2112c00d0449033e00680ce88eb003423a402b801a00aa28fc00d1aa5143660f892e896f076c1b644b183ca18bc105811909330aec6b0831e81ef003404e831f164a30e407b81b286ef0bd43a3437184221d7a194c49906190bc604e82b485ab374c2e440fd81fa181a162c11903ae020c0d6427d9ace166211fc39117b508f61448d830ddd085e34e84a883bf179c16241d99492364c5304191860a0bdc09d4163801a09f20adc00d1d11050e006821d1cd214bc3a44141832206d209fc00d00f636ac0a141238356043609d813f021a129208dc00d026623e206fc74b160d031e28e8216818b120424e405d80ba0c72061ce8f064102be09b82d480cf052432c405f878e31c202ec5e7094d016e09b84a880b3082c032404f89aa1052006c04f001a031406184bb0281013e06180af001b031c06184d10eba030c00680c50f921b2c1b887990246046c092871d06761cec0ad85fd0d46058c02f805d00b6016402787a70292019c6008bf5162a0e9c2868c0501be0ddc178832880cf003406180c50f921b2c3cc8371024a1c7419d873b0f4e052424085fd097612dc00680c3018a1f24365879906e2049438e833b0e7608f40a4875d0246046c0ad86a302c6016c02783a70aae18543128ddd00ce2ff42868c2c82b71a8c02f805d00b60164027816702b6077c0ec8b1b162a08f411f8df10f4d0dc63cc80c30f4e120425d849c8253048409442d59d1e02b2063c0c502c61e040618163015e1e12062c0c518aa031406184bb09a21e9c3cc8481018e1e64365851f0e39031e3ae8de7096103161b880c30976017402f856b018e031416a86011aaa1cb21b8c0c309760342061c0c300ba017c2b5875d018e031416a860106e212c63ee835b0e750dc600680c500be01742b580c705aa180419e85bb06e21f5436386f10f450dc602f816300b20dc425883f70efd12c602f8059098e0fdc35743718c02016c09586d10e7e1eac0a48c2f0afe1f040fac22f00c9030e061816300be01641fb8780828303443d040c380be01641fb8c550bde30dc0b1805f00b20fdc3c140b58b4638aa00cc20b0dc10036395805f00b2003400c86b509a20fda00cc00d0d96307c35c400d80be016c02c8019001a0dc405a8495028205944c5850301861c743d3812517662f5c2588bde8187016c02c800d003212540a081650976341c6ad870a816b02d43ee87750e760d6c3ae40b586e21cac02d805903ea286c395805d00b6134405a80c3066b328c60840c3816a1d74263835b0f5502d606180b503da016c02c872b09a205940d281190eba0dc419a87010e7e0d64391814f06950cd602d872b09a2017419a84a483eb016c02c8019001a05043ce81f502c90dc61b8805b00b21a5c0b684bb0eea1d3a1b8ca230f321a5c1b881190c221e9a34bc6970f4e288c34b8799146e046430846978d2e030c05a81ed146e06943ae8b950eb11a5e511869712ee17ac30484cd098e1e4234bc6971026182251bc05b00b2143c0b2475986a60d6c3ac4a238e56030c05a805b00b2288c0f684d1026e0592511c72b00b6016450dc4d102d91d3e34b86088e5731540b186af0eea1cac3a78d548ef712a42f3831c8eeb016c02e823a8ebb1dec3ae812b0ee91d7625d875d00be01641fb4a1385220d3a504c28906990eee24483ba8d2f17c42f9872c86870d0c5b58e271a5908162cc859f059e08121a1c69706862d722e2c98f0b8d0e7e01380190d560e7c10c45bf8b7e17146754a05941a16044f649ff94ba2bc46318b00859b0f1416649f79a4a34c41e08d3a8cf701d433d484f8be2213a3a4c5e909231244247802a8cb319643a48b7f084a308a017c079005d01a6377845700d1279626784c310c9275e50689c1947e0d6458249b785120aca47ac4bf11e922860c58491022d1ff603f8bc68caf195c3fe88a0931f107c2c6405580a60154603498192b212fc4a748139302263c40e84bf1025263e26084cd137d260640889ab098e26d24b7cd3d0b82339a151caff160a15cc57b4039854600e24a9c5e70916123473480ac91c717842f2856891bb027463448d9850e14c463e48a7850e082244dc7470ae1224e246813a8da712343694891894a178c2a6485188ae105232bc7fd11210b6e1d58d0e83cf086c114802a81c3038416d865703cd1ff644d88a706c6224a14fc29f10a2049c3fe48d791ae3a74090811f1299235e42d87e5024e201a44dc35906a6226a325c2eb0c95233e5e58b3317f923364668c590b823202466c5c50b7e316a369c09b02751b0636086d28967121427984b2909f17cc2f689c08bff17e42ff89de84830b0c120434387960d0a41bc4091d5d202e2f1880a803b14d400e41a789a2069a416c0f902ed208622b8b88839306940e4481f8606380a017c0e1005d202e2478bb6900717b468a47ef8d361fba3f0c2ff1b511f2e0258d968f8f)) (q (ReplayFast.packedGroup 6 0x15d4564486b92c621ca432c3af07ed2186142820890bf23d454e84cd10c92166642860911ea2a740f1886490ab0b5c3c5484381a227342ba89d2907f26e42638816907726f4263881a811b2a940468ac09073177c2f18df2900303444d9857f135d16ee22885ba8ffb04ec380479f830200aa396c18909d91b5601380110d7217f41408187019d1ade35b86d48ba318242e885f30bde38344d18c8d13951c5e18288a08e2b1bc4116821d0d7d1a6e2b58c870d351bc618d832302661a7235fc11b0d3a0c7234dc4e70bbe36f22bec2f71afa0146028834888b70c2c29c869b0bb511066ea834e820311040808d6507550dde30485f10be626ea080c45b0afa110435f81010de21afc6aa8a4f098e0dda378c57914da0ba4330869b88fe35c22bec57d0b0a110406889d30be618242618ac88d33217c158445b8d36116a25fc92d097e24ba22dc45b0d311afe06889990af2266a22dc4410afa116c26484cf10a91a666aa844101a234dc4cc445b8afa1104068845b1c36355448a445b8afa160c0688d5513950bce068845b0f32265c30484bb05e5110622080d10d021e62220c58513ca03442c28c850c110f4622083d116960f5c5ab43d392f62d0c1e98cf88a1b32e46a8449b82e22cc222dc69b01a2136a229c70b0ad10dde5c088428217042c09e41cd8092012c0da411389a20bca080c1010af224c2080c9330afa25a2068c10101a2073433b81130ffa0bce000854f05e612920e6c377039a16142bc8839149e1bc45354377839a15e408080d106ee19dc089886110fe15e433b88790b4e134459a82c110d50dde0e685850af220e441f41cd839a03443628100839b07341bb857d14a61bc453a4377839a20e457e86f115910d0635f854f025e1cb20e6c10101a200040e683018c8e153c179c48b091a087a0e6c83910f615f4421410181a2114c0e6810100ca08bc179894f0de2250a179c1cd099a03440808065045e114c6c3410188a6034408085790b0a0bcc3948949022624b2179c0d10e5204042bc845305e60734624896c85e70404229858501a2044c286410188a60344080872912950406068872901a2114c0e686811ca625a44aa857d126612044b989690f2a16bc26683250d3204020e6c8f10602073442c857910a9073618080d108a60bcc2bc880110ba218419d822f039a120462542f381a2114c4428805067608bc6be883306b2209a0fdc7bb12a904063ca851d0e2a1c5c49f849d0bb6163c24d803d068207ec080838705e50c0622980d10c0209446ed81130f3e116c1bb830112961614496430181a2044c18080d11bb61804128879f08b60ddc402845388a620ec2bc883911d11a662a387bd0a2a1a62474c85d11d120e634080d088a7034433b8453107615e442a858501a2044c41c445388a623c633b80d088a720ec1808803011a15e4430430181a2114c089c25100020c0408944538b0a114a41dc8f3107623c2479ce1911e3216473084bf10c923a6683812b1561239e17e8336846315bc10fc21f046200aa44dca8d07e5044e29086010ad2180466b81128e5b324c00085470bc6177439647fd89761ff2436c5f11541217e65a82b283c3078425245338a66042a3eec7dd1d2e2a5a42ec85d1532131c42a485d899a12fc430483d91e235ea3fec8030c1111565b284550f9312245b047c7891217a23e0c51f0d951dce09c87fc8e47178c39184a68e5b1cb42544751899e295a37ac6f50ff2131c4a146f5897e3a8a198c773097e131c42e4037806e0aaa068c7c90aea15fc0688ac91ab621ea068c6010f9215fc12880d10dea0cc44aa46f58dea1f242bf8e531ab11bd606882510c021f242bf83311009034606883070326094430087c90afe160c3a88a53144e219408f81db0dea133454e87c71576366c3df89fa8deb15fc37a88648ea31f242bf85830ea21f242bf80d1060e064c72987c111ea131c3e3883310da20f4413888505fa13cc2428251166a168c6218e95072e051c25c483d8f9215fc1ac88848f8333ec3e440d184a218043e480d10f7e15fc33c40d18f9215fc0688d5b0fc503463e4857f0b0603443a8c7510de2210a068c57f0002399c06884bb11ea131c3e0883d10da168c59a888490a723c41fa483d84a2180400085690bc61c8c254483b9ab62a723fec13100551f7626384bf10a51f2e24284f30f2d0cc617a833b06611f1e26882478f8e091a3e4c7c90f6615e456085791ab621c23e4c7c90f961f566ad8a248f971f2412886010f961efc09584c706b227e23e5c7c91ab62b1a3e4c2510c0221dc41883590f7e208a3e0c48903fe1f8409a86a28f7f0bf4748834a84a7094c62747b584a20cc23d9c8731ab62b0a3d5c11f10bd1e9e2408c0c8f47042409e472b8816188a0cbc1970e551e7609b81970f391e8604e81b08f231e443ccc7990ea21e842bf88430de2294a3d0c7990ea220f43788a4c8f3b1cac25347999b3e267c3a8863c8f2329dc4ce836313d91e162d382d48f07367c4f7478198ce292a3a8ca630ea229d23bfc5b10b66033a26dc84f0c11114e60f883a867316c426d84530061043e08783388eeb1b6c5ca475d823237623acc51f094d1d3e17082e3019d10863a78421083e2e923a7ccef084a2e9a06fc0df1616107c2128b08828305040d9474b826e2cfa3a4c7b516491d1636d8d7284d7) (ReplayFast.packedGroup 6 0x12ec1bec57f01e107b62b98882832b15fc43540f18cf21e344f98a1f06a626ca02ec06b01e208741168427048601ac078821d045a109c23780c1017e02f4040807f09a20174117822706fa01bc13281ed09fa144c23b86430b3a14341ed81950d121552213c51f0c8d0df618b84d106fa02cc05e8001084e07b40b082a087a713f4289437d8ee6147c1be42718a5e16f463d40f18636179c323806b84e208cc03580f10c8a08bc0c787910d82199c3f784ae81e309c4077823301e603c428980bb016e0b0427e40f181e2134a0c7c2f70fa62cfa078c4bb04e208cc07986a100d602dc05c80b301e203bc72783d305ee35f459f834b06920b74105821d045e096c3b981310946063c13a82950d0614bc0a18413137617ac3018383020a1a74466899b93a6266a466c60b194e207234ec69d00cf019c48a865912f616044668a3503b622fa4bdc9db02922b4a033c5830b0a2a1c4e6806715851a7634e897b122b269c54a835b14311a7625d860487a71a7418d822f07a51a761388233016601ac34e8bc9062e0f4c032881887a70f4c3c848198a1a199a1e9c4bb103109c61e982f7167e35f411682710fa704f4084834a84e30f4c1218d7d043a09c411686c684e3134c1e98d7d045e09c43bdc7990e6b285c4ce835b14ed09c61e9827109fe2452138c9af167e04c41218d7d043a1dcc17b82dd06f202a406986030aca233c4a4827087a7359439a8023018202cc1da808100f61e441e9843508f91a2637e86e70d121f4a39ac77b063a27bc39a816505411dee6b287910ef6253c4f789f913f713640e149f98f220f5c4f7c77b09a5274e2c2858310e5206636084af0ccd1dee3bd805d0ef604c440c84a48aab14342aa48198bce20623bdc77b027204c44e9822f0a95274e3c8850b122926be28583d284ab02e412a480d8d6e15dc360433590ae0cd44064963804e06324a4c0c9016e0b92467c18f069521fe1b0834a8de306645f38af88aab2204437882910ea21342aa87f0893b352c24e46bf96020664579462d90fe15e42bf8aec8b7b1dfc2b5418d882606322d0cab51106231c6718ae2840f217410344ad952a2ae431688c8884714bc4b482010b790f9e205859e87cb14bc2d0415187e6054411243e187222ad2103cadf040e2aba0b0cb4918ca058460a437d87ee0ebc1be8c7a87bb0a4c3764233808a01c4021832284431bc411082330d7d0f6e4d789d8864f303c1938ca082cf233c0b38bb887af0f741eb83e707b60f845a741c396da070c256894887c7274c591439588460e545f143dd87ae0f8c1ee83d516d50f8e5aa83e31a450f7e21682bf068503be077896287af0f941ef83d707b22dba1efcb6707be34ea4f3cb33164527964e78ac51a062b6a4e9cc2d07b230724ddc79911d6291415488a893631b6c11d49af96060d8c50549a395b613cc562499b9106160443a49999b4a243247cc86710de13cc44343d187a223e2498c69d1261265e3cc884492f7342c67a8425175125de6168c1d084a2e0a16dc4d30fde0b6a207c77f049e00c420780ce82af055c5b746ed8dda166a4b7cb5316562d6a4b6c9691ad21bb4297820092d3166c2ce808102c5258e6c0832287cb349468f83e516a1255601483b492a7304c1938ca482af055c5f8402d96de320c6988d39005a34920abc15d02ad253e0138015027919163228322925f15b405482010e8d0f465c3892e86870f441a1494983862dc24a1c31909521b7c2ef85e3077209646e74915922a250c1f283d71679250e5a483d919e9170e2e18581158a2b6c2798af68b872b4c57184f3160908961128d4519d2170c69d49338bca0e0a498c773063924be5338a74925b0eac689455799fe32a42ab8d12910b02ec0aa43d387a6221248acd0b16860f7c67848f994ca29c220dc41b1b5923d654d8512883719445e48c6900921c046bb80ed813e02ec076841b085923ce56384c710ed23c6105868c91d304046cf48a189de34fa44dc5d5093d12fe25f84c90986250a415c303050a0d2240fcd9f10551d2609a812f01b11b563a482ba8a6714cc09e41cb859209520cbc093019d055e61781570caa393c0e58bf116de059c641405b832e016a00fc01f0da917fe2f885fe896717dc259437580ae0dd2010c021103d217642e89e68e3b01e472046d18ca21c7235ccdeb0da117ee6f586b8818f17ec063442f85e210bc61c488599ea33f41e08d0a90c3142c21b483f8706177c2b644558f92105c065814508a920ce23b864709a210b4244889a904b087411683190eb11e063c084c309922a8240cc48b02b516fe10c81310c4914360808377909e181a112c5bf12dd044e1258860820304044198579107e0894068811306ee14344d889151c322062286c825107e0ddc28648258202089441f811301a2204a1bbc0d1044a0404419883f0af2044c41289b1103213341bb4825904a20fa286c0d10c121434488483f81a220cc2bf8225137217c441f8608844b0894419857f1cee0d6c3eac7d5106108960808225110a17cc0898609199a1bd2442c101022620cc2bc885d1aa908960808225045e35542b788330af22172112c0010fb2191c2a781310916089243fcaf50aea2bf23cec4d10f3921e660f887890670344642883310761822419c83301a2321430484c7144e0d6c56a483390660d6c44248799586))))) (q (q (q (ReplayFast.packedGroup 6 0x14a412588a6818700b402d80c30a1a199c28687ef01e1055e07c8e2905c903c60ba826a818700b402d877b018610e426987ef0542199c21f81568187003c016805b0ef60c54211802d00b614aa016c0c3079600b4078867484d728d44e7835b15ed05263a7826c81e3177c2f1848b09b220e42288566818713fc39a84ff0cce00b41a1814d04d6089c06183d7094604e400783150caa19c41e584ff04861b74385826d02260b4c3b98349076609d4156874f086a1cb40a480f0863b28f41ad89d8829327fc2e181490b0228fc4ed835b1609052656d8ac5113a2a22078c3d709760f8c191831d06362c840a487f301e110660668ce484d713fc333802d001e13fc39a834312861b8401683cb04d6128c098800f06320bdc1a1814d020a1b741368949085a233c280869a879700b400785510f22112c18a83cb0a1610622a8c529005a003c12182f70aa2142c255882504661556125876a8aa300b43bd800f05ee14a41eb8343128605346e480fb8ac21662016c0fb005a1dea07dc52b0aa21b8410584ff09a61fbc3ba8511162203ea2a8c77b129e14ac26989fa8a570cd43bd44ff909e1e6421f8606889714a425485df0916373c12c80c2887f16142c187b288730bdc19a842389a6070c226814d0e8e1584018442184da20b42b544198386129422685df0e8d0f2e29483d70686128c0a681050b310cd626983d6864f21d45548adb19c622fa191c97b11050c7616d831b12f606e44ec8149159d0c6e44082d11c7e21d216dcad705b6221a18bccd7119d0b6e0a489de85a3220444185a7110d059e0b389e7162509ae0078243104a1b8417b86710466092c13542738e720d2a135c4a50582177c46780cb19ae1cea12fc80d04de1b041c7843e84ab04e4213402f8a6200ba119c1390d8d080630486668397046413941a588323954160814509fe2d92016c65704de00b4139416d85ae1fca078c60b134d015633383c3109e31fa022ca0304ee240a017c163079601fc4b4402d82420a82011c0a904023472007c00f005a0bdc16e8d7d005e008c117850d011600e473185b50e96344c151804501b60d6c409404582ea2792017c02d05ee003c1218715008a008c301837f015235f430e8b3f038a08bc07a834b069205f41478475069606a40be887f067e0fd40378265019e10e402a8a850cb2014c2108d01064e33540178c5e80ab01546828ca718ca00bc66c408b903a221c1ad8834808b00b40078d7d045e1d2c01182da805b2064016831b045e008c364402d804600b411786c8805b019400780230bca3ac438a82f9002a00b407a844b0cce03c42e8402d839609ac12a82328047003c011824305ee1d2c6be8b3f0e2a0b740458655038a00b4286857d0172093c662856b075e1fbc269804502ea05b443a402d801e008c17b874b011635f4121871504be00b42db81a5075e15ac127825b05930d2c0be847507e906963f784d30ef60174679402d801e008c3a58d7d05ee0b740458b3f04861c5412f821d005903ee441887510b618c44cb402d8b6616c432a81c50a56082c1a5834902fa06a413a877f09fa00b423a806f01f60b4c12b81a512a625f440e41a5854a2662016c7ef005a1dea07ac40b0f7900b62698349069606940be86550aa216c43bf882109fa03d42898613066a05b41c9899b0059097e011800f0e960b2426d4023801e008c18e813701df199c1378c1f0785008e00780230e2a190440c402385f618cc12f8323045e008c1d786df0fde134c150816504ca03bc34a402384be003c66e8b9f05a2108c1918b9f04b63374168802305f618cc2d880b113160a8212fc01500460bec31982f90bca003c09b831704be0ebc1d9864d0fde134c13582a10726093c05886950aaa05b212fccdd173e0b4412f84239866108a12fccdd173e0b4418b800f026e008c17d86330b620194058859504be1c3434a87138592199a34ac8570542343c33386c1078615fc34a89908e1b12ec34ec4db0ccd165617d8b9f001e04dc18b8cdd05a2008c2d880b10b2a0fdc18b82fb173e003c09b8cdd05a2008c2d880b10b2a1a2628583f48b2b0194319879109a60a840b6823301e60b32295c185091e104c276433590fe0d2c0d2816d066910fe36089c90d6d108e2f3893287ab15cc16a43cf8e1a0f9a1e5c5b502c6165405f8422879314ac41f43c3887e1c4c1b1886313c50b3616683cf0786348c1e48d1a859b27dc1668d1f0796345a1e1c3d5078634b233cc4130705199640089b48c8b2ad42d38ab88aab097c47142738d8209bc139838f0941017602e85551551190e5018a3506b22bda316c63d13a1111674c8ab484e7199c264826f888a21041ac835b12f1072e13981cb04dd1676297814d06f608122aac38b071e2a2202ec38d071e29f2007c05d001e08d66be818f845a063a035cad9154e30a445e400f8542199c035805d001e089c332864500da195411a816d0a220fea11ac06b001e12ec332805d044e19140368655046a195c360850f06fa0582007c00f054103c642f87dd0d220cc2007c00f045e017410580f0895f2b4c55a878d118d0f6e56b8ab90f1a2322078c6570d82199c07882c981b6204c1ad833081e3392c07842a38c5a0a8a007c2a100d60174322806d0646003c18d85e50c9a195432b86c10cce09cc1378949059211d46b583fb02c2) (q (ReplayFast.packedGroup 6 0x30e0078023044e001c19082fb0bc236cc29480050ad218cc13080bb87f614443898b110541008e0028023000e1f62047c6e1043a08b42134023804603ba033c2610ac60fda011c0670a16008c00780070dc2099c17b8243000a0d2c1fa83af020a04543124023801e001c370852904861dd40118259000a15ac1d786250e2e09f2033c2f706920bdc121800f000e1b841338775000a0fec23d825900ce1dfc410834b030e18941d783c880cf1b8412185290ad615a41d7862501ce061c2cd828f08e9008e17b80070dc208b401183491042188a011c023001e14a417b80070dc2090c25d877504b215a459680310b6e177c2f583fd0c4a045c0b88609016600d46d74023801e001c3708267000a11dc1fd4007801e0c6418a800700461904078811b0caa019c2878501011e097415b81a901260754207408f800e003c18a8319004603c403386410976001408d83af1b6614a42b685eb0401019e0028007004619040078315063203c408d83af1b6604dc294806704c215b42f587130401019e0028007004619040078315063203c4432811a8047008c0078007026e0c54002808f00ce01bc130804107de15ac0778243038a31043bf4067811e1c34002800700ce092c061824f001e0c5412182c880cf001c007808f000a0c5418c80bb09760fd41d7869d0486019c08d408f800e04dc04780ee81870ebc1c9869f023502ee1368421105a03e41d7869f0186046a047c007001e0c5418c80050486019c08d83af011e025613083f6811f00140038243001e0c6418a806702360ebc0998529026e15ac2b685df012a10840378271079205f4410808e812b0ebc294856d0bbe0fec037827102fa0d2a011c007026e003c18a83190a520014320847701ea046c12582090ed60a34078802305ca030c32a809503de218428785010b7a06a40ea409588ee0fcc2168c1b1b160e5c41081ab0a2613bc38982250cce09bc1e18c3f163d008e05b80951b2210cc2068b9a800f00140078319062a001c01180a98d3a029e05d86668047090c0338254800f003c011826104d2001403683150632004c09e87a3014e001c15b80cd01520fb42b585b306960a4c3898b910d65033625d834b0cce0a84360865706fa182a054c34b0e26136c0a884af1105029e0028477001e14a4002802300da042c2ef87a311de17ac09e826104d201bc0538db31d4e1c4c05481ef0ad6035c21640a982a218242d040a7813e306a011c00f062a0c6400280a90046029c1fb83af08f619043b980f1018714a41258209051a38f2011c02301dd02ee15084c7078502ce0168ab8815300141fd80a78976008c34e40678a521552011c00500461a241fb4023800a003c18a8db304860c641d7802302ae09b4125824f0dba095423a86391add01563ee857f10bd008e00283af1b6604641fd84bb09a2008c6c584db122a010c1358c950059010e44388c9121a290c0ed84ac805b26d41ad8a208047003c18a83191ade1b74136894904e50016002800f005a008c13380430ef61b8402d825e808704cc3098071017604dc3bd815509a60b32011c00500b600b43bd8335184e134c0e14005801e00b41d580230a1a16d440c803905ee010c5b986a104d2099c1308bb119da325c65d887f03e200141208c30808700b4011850d0e6a00e42da83ab1a4e143401c85b5078e0f6469a8c271a81008e007802d0756008c3bd804304ce1b8402a40438ef6008c007802d0086309c28581c280870eac1a180550dc2250c19a4023801e00b418c83150046010c3098071016602ec3bd8155059a019c33881630c063722033c7d30395008e0078315063200b4011825d0222019c0238ea70ef6029c21e83de80cf04441d582b3053a04441a486b28047003c18a8319005a09b4011807b1b4e0ab417083490dda1e4429785310ee6072a011c00f005a0c64136831501860ad414387090f22019c054850b0686134c33881390c06008a061c77b00ce02a4061850b0685030e44282bf02ee0b9406682c707ca0eda054c1c307ae113472b406790c210d415f81c2805b003c01686a104d2099c13080670152143406181b5064207ac2f085e500e200546e740c38d42010c309813700e20d946ba87ef09a610c41128a7315262eb455a40a98d4202a40da83210c5607a40f5877f11c502a635080431b020c543098137025a01c40d884d30a261dec6ce82cd09ca00c4082837b1016124a033c00f005a09a4133826100ce143405486e10ccd02a6007802d04d2099c13080670d42010c18a8071017202ec1b282b70ad61434333834912aa0a52033c6a1056e019c37083210bc22e7c294859d1b9d019e35080431b020c543098071016602dc0338791017602dc054870d05820f4a054c4d3129e0ed4166406797aa14a43b5834b0f461ce4084892f0ee60eec34185eb08261dcc294823307060414054877b04d624541c6806712ee156419140a989761e64302806780ce266a016c02d00b6030c11380a90dc21e4440c83210bc20ce419a85110dae0c7c23e40a9818600b400780fb0a1a199c016800f018603ec2868315044e016c121846d0e0e044c08d84d30152265c53b899d1492296452a814989e612d2054c3350386113454680a91872159472a814881f70c54113805b0a5219046d98791066a142c0e180f1023602a41bc80fa81e3) (ReplayFast.packedGroup 6 0x1ac00a8029197e109a035cb61082e388c065814509d1011604781f50086050c02280af024101761168532808b003c244846f12c616fa001c0af00061fbc2698d6500ba050c08c894f0772345c2508a9f155e0e8452440038086023c0078703015e00b40a18389026204e46b2806b08aa00a414b80b304160114001825b015a0d0c1d5819914dd02b60d287c8808b2a2445f8903158a2bac0228a6101120e845cb406b88de003c05682188087010c02fc0b3045e02bc0a1820b023202ea021c0af0086023c0078703022a050c09c80b3043a109c0578043016608bc10580fb00d604dc528805f071a2a3c5488a810aee334202fca5100be054209bca9514ee197c57f405d80ba076207dc0fb00d5010e05781f50086050c090c1190166082c05dc643024219245f381368087023c0078143027204c405d8149008602ca0a8ca7714aa371452c4149828604e4047800f026202ec0b1870302a208740a483dd01722e3c74641518432003a0a4c249049a0f720a1c08f1b32003a09ec6f10d7d04de1f08a928243150c2ea8517093e2aba022c04515e1045e22a837f0f9104563e786e70eae1bf43c786ad0f7104465628875064e1304554410b95522b143088874820b28a43088a2081f7150c1cc851715f1039e0738a3e81f3230c2b988be803328fc51a8019147103c644187f1106a21340b6884481df23b42d040e7946a28e450c823f1441037e07580470e11030e05d80c281af26c41a540cd892219e2001cdf70476074c0018b648187058c1e7802a817b034430340bb817a3ac40a98c888167086400240af800a0bd4047809f000a034431f40ad843a12440c68624813f18043da40958b5238aa047c33b000902363ee8e5880df090c09c872b0ee501ae5788a8915d62bdc65b8ada80bf29bc2d78a68805b0afc22c80d2804718845b183d900bd00865378a4508022962003c51d0b1d00166b280050a1a199c003800517b209d4286803900422c0c71f8af68043001c0028bd904ea0bdc28680390042008c286835b1c7e2762011c35b139d00862868a3d066e28e200fc1db1651006651e8e7b11c100160028667000e37e4002801900d61adc3d985751b3d006600380050d6e37e461b4005800a36cc010879d000e008c01682a315fe2ae457b85170a82007c00c402d8046001c1358095004609ac003802d003e1b8410582df0119007e6d98021004609ac17b8243000e001408c806f023603d400f4023800e37e403580071b3e008c0ca857f013e1112011c023011e15e443c409f9c66210a047ca3306b6272a011c66506b62872010c243000e00140118021011d01be148834880a308b41218043843a109a010c2f7048604c409c816306920a440104023801e0bdc43f8007000a008c370820b045a099c0288043016601bc1518aff05be2bda037c26b00de02560468573147e0d6c4ed408d9472022e1ad89d480df09ac045816719c201bc0908c1b003d01be44c835b114901ae151860680a31b8411682f710fe090c38b86030285010e6fc860700862ce40ca857f03c62ab2021c04300d621aa021c5790119008e17b8007000a003c18c802300da1f4a011c61d129e09b40ab8349051e0b941de83f48043147c63d401f803e2bec3b38a92803f007c38783911136193a00fca39047e2862009c0471835003656b8887157213040104007800e20640098227000e143417b86e102320034056846d069209d400f8ad7110e184455c401f8a1a007c18d80231c7e169c4ed8ad315c623b4681402393b22acc567814915c1007e43a8aa9139e2bdc56289a309690036009822705ee010c3708243000a09540078013044e1b8417b8243000e1434002801f06920a0400684bb00a215ac1308021063a0d2c0b887a3008e0fd460d8475122a18e401180b280a316ec1a587a300da0fd2006c00d012a15aa006ccd706ca00342dd8c76808714b4089401f8026089c370800f003e09742b2855f0216011c15b40239c2636ba010c3db110d007e00380050762004c113824305ee1b841a4850d0042046400f826d0e9e0ab431c8daf1aae306c48a8cf70165007e036806f003e04f2010c87515522b1433188be8027001c2868667001e004c189825904ce08b410e83190416001c0028243069610640b8836100a20324662856b075e189438b84fd030215ac54680b90a1a141c04f802107d610c448a80df072a196416d815d0bf20b4447c860e8043109c011850d0166144c23b8d4b122a010c35d8d5d0639004e003850d0cce001c01180050026008425d817480471434135402185ee1b840e28023015e01bc010856b198a16ec3c985128043090c370870705ee0ebc1d883ed0236144c0e88020815f0bdc37081c504da055c4a483f90a2611b41d884fc80cf02241534013800a001c17b80230dc2004c26880668027004c1a587a300da09b46ef834880cf001400382f70046019c12186e1026204e426b870b0f8e0c5c22940678dc20bdc1a587a300da0fec0ab826c8047189c1a440078046001c6d98227015e03ba003c0a9001e0014003802304861b8410e822d00ce096413386af01d20ebc0be85bd08f60fd2033c0f50d5d008e0038023044e0c842f384a900ce12ec0118db30d39019e002800f0186019c0118227000e0c8417d80050c660be46d98641173e0ebc015806d0175))) (q (q (ReplayFast.packedGroup 6 0x10d20b6c21b11b1059e23b842d18360ff404184dd1142068a036c77f0b35004604b8010809b025c114806d026a01320abc4a5112612aa082c4d10006129425586d31835029e429842c80ab136c25d850d024601540ab812300aa136c29a8b2508ee1e642c184c9099e18f440840558006136c29a805508ee1e642c184cf09861f9c74387fa80ab015429a84db0f32160c6cf80ae80ab048c286805509b612ec16084a50956306c21685e70356101c28984fd03a2029a02ac4db0a6a015426d80030a6a04120abc15702c71444592415781f213d418f8157025e1a8c0f38161850e0bc20aec40b0055056e3288c3908160882079c30f0a8101c6079807082af04d4722414199ae1b6461988e481e703cc6ce413182821aba091c00306ee055c286812302b605740988161196605420b0c57f06b6242a098c15d02b60ddc2bf813082bb0ddc2bf8157000214340918917112e05740aa88d282bb14d42c187990422332c09e880082b70ddc0ab857f00021434091892913220e0446f81558512054403180fb02a9055e0ab83770afe056c1a9857f06b6283a0adc9e906c629020abc3770afe245c2bf8897130618a440d4155860a079a0a8c2890e1203ec04d85fa82870b9c0314141852217ea099c09b0d0504b6206823c824714d4001812d024604cc0a0412d824605042bf893e824703f4091820b0d1a160c3cc813d0259048e09181410afe04c448b41238282050c2bf8991024604b20a1c1410afe24a20a0c8f101fb000c0a080b301fa24f454580b301fa05044568143022226820a1c6351091050600180b301fa050406881431a5603444a887ab1855050e0688d2b116d050607e80b3028605040a881550c6a21da0aac0fd016627420a8c141016603f44b34141828602cc07e814102a205541ad80b301fa0d6436081bb023a367c28685890e621cbc4e6880101ae234404482d7165202ac15581bd03ba0d740f9827f041e19b46f086171c2e0ffc1d184630b5a13dc224415586b626e20a8c35b1225050e0a080fd016622541ad88c0828305040688142828302cc07e88a30282249a0a1c0b301fa34ac5124141931a043e31a883081fb000c0a080fd021e03440a180d11a5624ea07ec0030282043c06880fd02a2055461581270c0e17c453c41559272307c49d4151911622ac6e18c2a8283000c0a08151021d054e29486ca82a3034461581191b6a03440a4c0fd072205166cf886d0c0d05060a0810e828730ac3ae860a828303446cf8c210c0d048626a8d66821f000c08781210afe24fc099c57f134a22bc0998a7b024732140914133837629fa090c10f1b3e0482087c003021e02cc2bf8c85025a04cc0a081230afe27720a0c0b30b061e642bf8c850a1a048c4c883591306035c469813f842204f6188813782321f62099c57f122e24a4098c35b12e504b62bf8c85025a04c455b8e1907221f8c60b87bb137904c62bf812b0262287c1ad880082630e445f58cab092e225c597853903c904b64a5839103f5043e00180b301fa0e343cc812d0fb20464615810e825b03f41c881298c0e17c42f989aa82470ba422d41218c7a26a208bc2110549044e28b8112822b000c4ac411384221502088c0d11b3d043e4888606821721cc2638ac2820b1fac3ee8e870de903be29680ee813f14b404f40fb8a5e0f9a07cc48b094903c6023813e81df0c0c08940eb808e048a073c1bf0cf503860c9829e81bf367c31640d7851203ac06f801503fe360c066c6ef00d21052065c5a70b8902ce2b780b2818713e420880d2817719740fb85a31c5d02ce02e863e815f02bc26384c3108d02be3a88868815b178c3a484a88023004409a8140813f0bfc3d2408f8a9a1d246d6406f857a0dac070406b821e0d2a02fc4cd02510176032810080b721bc200884c805b07fc20d400d91f6022454040058cee0402001c003011e001417a809e800700340028219045a0cec6cc81190e521c0c1218003015e00b439f839f0e2a016c00e810a80b7058c2db840b01ea1dbc22e845109a619fc0d58512805b00340028219043a0cec6cc82f7005a08b4121834b0212056c05780390b6a1ca44a78427125900b600680050e060864116821d0676366417b800300de1f4a007c5731c550036001800d015e0014381833b0d561ca410c8133025a082c10e80c3001d00665fd8a76801b02bc00680050e0602cc105822f001f00640168643027a0d64151400d8006001438180af0286016c6b281190f1203bc007800d040e2c742d488f9133238ac082405b8006001419d8703026204e4061821d043101461bf8434805b281c5018be71419003e08880f90ae62abc56f885d19c621f2001c08f015e003c17b82dd1afa08bc0018b3f0232082c3a58e6301ce00b468688ed008b0b5c021c32f054900b624e8aaf15522f9c55a400f80be016c001c003011e35f417b834b045a2cfc3d1800f011e000c6be8243045e08b410e80af084e16d401c892c801f003c04782350005003e001800f011e35f410e822d167e04c4121893102c6109c01680cc801f023c0018d7d031e003c047800300a235f2007c08f001e000c6be822f075602bc17b82dd1afa2cfc5ca80d70db6072412d816101e1000e0a18043011e003c17a80450006045c059822f00b9000e02281430086177c035894f0006050c02185df008a) (ReplayFast.packedGroup 6 0xb601680c786b20b6c1ad8b7d103900b608081a9089e000c086802d11ae18bc063881c805b1224252802d0cfa14040238b64818f0d6416d82fd03521f944418003018e04320d4c35905b604040d4888106b620740adc2fd066e04466bc808a82030d6416d88830fe20b5c1ad881d05fa0404142832f054d04061ac82db1106000c08687e506b6207417e80c7818e0af442d40c78006122413c836710ce056c14a808b018e2202060c20b00ca07d2055c2a71c2a1642039c0730202030408881cb0156113c37f40c181820d6c0dc4111822201cc06081b90be6181c2bf835b0f85072e06081f9022106e608880ab018206e4398844f03f21baa0dcc11100e61a443a041118e6e03041ad87d68203044405e85f10f5903362f382e71cd60c32060c0730182034430385f10ec503060e5872700e603041108768818301cc39385f30ca61dc2055c07300f3040408a860a80ef0344119407583b60432039c77700ee1b9403a8073033e076c366407780f21bec3bb807300ee02ac3e840798182033413687cd00f201dc0dc87d0819b03343db40c181821d52066c07500f203320e5c0030e0900be0498097013a09b40be818105122d6411b8029005e072a066c0cd09c106e60dc87de81832f3c06040cd890a1ea2060c0030e3d00462f1848d0912122c01480cd002200aa05fc57f05f1026621684370132057203fc07f010202fc06087248433086449a4227844e29da014c0290a620c6a18bc07f062d0c6e1438316863300ac30a8a3a82bb02040ae43178b3621442cf43159336056a189c19511950c3e2fc85ff15ad0bfe0868d8505b50bee6fe897e834b06941da420f891a122c10780b285eb181c3408802822b0bd408084bb1b3e181c2f884ab023230ac08a42f980060b3217ac8e906610bce43a811f117d07b60f6887b10e20b962bf808a85bf0e3415742dd824a2faa15cc6770a1909e626882c083e70ae40f9827885b720a441382db020215fc33b882285b7207c414415b8476056c42282db054215fc6cf884685b7211416d820b046603440f2880e85b702cc42241a99d5206a2129c52d04a503be10d80ee859b37bc4b842c78b621ba2017c529005d096613a8d4680bb0794105805c844b37fc3cf834a84330a8416385470a9e148433b85b507a2177411282fd0456086412c8d1319b6034412b808b0f8a155a12cc26304b233b4068808b0e32327210cc23b04320b2e50b82d711d508660688218844b089410e42c986b2285a112c0d1044a1e0a02ec05d0c0d0b1e15082bf857e00144ce42bf933e367c4ce42bd995e2fca156cc3506210a86150879914c10a86530811114c502ee587838d0a2a02ea14fc3a118e50a7630784ef0eb616320cdc211033506a60d48064852f11dc32384d1086e12246908dcd11e9003600688b885271fc4465812511ed07c610582110a9e2b6a0adc003021b056c402880703e204343ff415b82b61ffc0f8880682b7056c4048807052612fa0adc80702b62024342880683e307c440242958d0612240ff804711dd07c62bf8d2b0ff5043635481f106021fda025c7d909a2012c08642938d8a1fec6eb87f883e316140f887fa80b7016c440428d90de2a8c2658a588517000c49a406b85fa01aa142c84d1ca21f9213fc8db121a0d64470427d85160caa139c2b70562026c142802a83bf06142d38e431b6209d41fe81df069d06ae2d381aa846f1dfc5a341a98a461bbc11182371d56104c015416188f23672076c0ed18d104ee0b8877c808f011c08481a90275056e6aa80d10fe9046e61c840b02b60c640b0811a84df027413782f0831b25840c64271845601720f6c1ed1d4221d20f6c57503d906ae28c81aa844308840f2426f836609d4628426d830a2822135c003128d07f62948cb0828307f4165814083fb0aec0fe866a84ab026421a4027804e07fc20a424f880e39740db408b81162fbc127408b95fe28e40458aeb04d62be401c8e8104aa0cac503426b84aa281c17e8063049d09a624681e684c301645f9424f9472241412782d715f5097e6c781a2849f28e412788c306da076c43e425d84ea34ca12dc28505220072127c255140e28e457f835b13aa0bf41a5817104b62b7c12784df09e62b2a12dc255140e28e45be89d506b62bfa12acaff06b228e2127c48515950936604858e8497199c02a86c08487243c49b424180061e520c6c18d12c908d611a854a847f2d1c537423b84760bcc539423b94ea367c539423580ca381a119cd4f0c0d089e1d28a68839f295c5298a55044e073c527422f8a4608b661a8dfc844f1a0452b8a53149a1a4452a4225890e02ca110c20b016508663038d9f0431087653b8a1706b227b210cc5ef14d5083e11b822300550826001833c83330664105842e840f16941ea42018b8e38c42c641fb8f02323a0fbc92117a507d674f87f083e317c463f41ef9aee0764323409f850a027a0f5cb6912de0f341ec8d1883b3178c605851e81cf039c25c41d38d02074a0eac3a118e9074e23b883d0f7907465818995000e2bfa0e5cb8f12d907260d482b2838b0ff42cf41c3918a049c55941bf91ee049c44441ab8de616320d2c6f70dbd0656444811f0fe105b637b8bc882af0bfc0b6401389a212ac0098156831f03e43518135095506364b8857312d5061e17e80628093012421e4177829a)) (q (ReplayFast.packedGroup 6 0xd64060420f838a008c56d81cf03be047c5ba88fe8347073c0ef811f17fd008e0e781df023e2ffc0e28ae3039e28c40ed81df023e038400180231506068c041808911fe019457082b5061a030413a85d70011008e1df816d112215bc032863718d21a84285850f0045077e00181de81c3000c07081df838a2572070c1cf000603841df81c5051a2fb455141cf9176071655f8c4c837701340778123138506a6026812282d3000c4ae837111fd043e14b87d881df000c19280ef0246228c0878926826b0a4400d40ef86b60c94091863d11822bd42c280030042259c56381bb155639d43ec40df8006259a06ac8d1131a0b5c28680d50006244c1a5834d05ce09d4594830d058a0a9a06ac8d101aa000c48940d581be06144e1817103260b5c2f6872f0e662ca4095835f06ba075c25d80ef04ea0a44153808301aa04d44008c450906110c03941358d8e04d40da40ef86920b9c594830d025605a440b40d78ae60b9202dca11141a169c50540218042016c026879880b70084026800300420afc059820b03ca090a010c28b142e29dc077802106b626740c3821c804308ec0d480d700b629dc1508a6f004219ca077c23b00b60a8447582cb0422086206bc05b0542071445480d711d608446fe81e513da2df44ce40d7838a22a402d8a77054208ec10e826d03be29ba02dc21d0476016c0d4844f14de03bc01080d681df0714454820f149203bc0e7420f977e1404160405b8476285c4758cc711d608ec165821904160194537805b03b227b202dc23b11d606a4165820f02320864105806514de0714454827b004219bc02d42199bfa0a9412e89ec841f14d41838218835308ec0e288a9142e0c1c3c3820f13da06a429a8bef11d60b2c59481d70446046410cc62f0431088e0da81af04f6020c0c082ab041608d20d4ca170476071445482a1044623ac165821116520c4415581d70351088e53b82a1047607144548a17041e27b4258899d030e0bf47428a6e841f0b2453b41c5838a27b410788eb047629dc11185a30b4e08fc113422393da083c4758157133a0bf4111806314dd088e4f682230542055c4ce82fd1d05088e0ab83070a6a0862107c157060e285c11d819b043107666fe820b1d6a016a0abc635005904561818a1281df2ed401640bd9406084448f4037806e0c42057ca21009a027e510809f130e000c1108922813f28745108a1f0afe18f44c3407783b2088c04f404d81a2182c6cf8331000602bc0688d9f017a17c44ac807711fa083c563860b022a17bc56685290f5e1a341058e6702ae03bc02687c0815f03446cf80af0c15083e05e80d11b3e17c43d7860b0976083c252407781a2367c05e85f11d0e2b1c03b80b28467038c0394207865214fa03bc20b00ed01ce0398dbe840301cc1d641f980e618ea0fac0731b81039603980e483db01cc30d400b80e6002a0e5c0730c2d07166c2811f005906e60dc8677158906e656988fb1652075c16b819b042222e418882ab0353046404181b483333a4c0454143802212a2086ce3704ea0416032820b0549030657380c1020a2b74066c005019904160868901020a3a1a086c0cd04e22b74082c57f15c903be08280fc819b2afc30340c18006257a030c8c7118a169c464402d906a00b4441405b8ade022a016c0c11102000c08680cd10ea00b403087f103ea0b5c0cd8a5f0fca007416d402d819a21d40608881005a016c1688db080c3030444080cd10ea1464016886f000604340a1811901de0b6c6fe820b09321f9446b81730fb2018418a8867090a13842c5820081df050c08c800301822204066887501de235c3ec83150f0a221a077c0cd10ea000c08680c11102081c04580ef0286046428c86cf0962066424c881d062a08a473386ae8287033443a8003021a030444082ff0c5e2074103808b0223180412887be819b2fbc06640fb865e002206bc66f0221033606088810fe20b5c06682db195e297a066c7f105ae000c0868caf04ba0a92060c003021a030406682db110603ec06b806504160c2c173844f008a1fc206bc08b109a000c44186cf10ea07b432f8be70ece211410581f510b6134406b8011094903ee01680c1019a0b6c441814310ea03ec2948d6700ca187c377820b04ea351c3f841438a52000c086802d0182220c06682db0a6a03ec6b386ef0fe207d412e8d4681f714a4443835b19622072060c0c105b603361ac88868183220c016886f019a216c060834d069205c42f281c500690306001827505121fc416b80c10549033606680fb10ea148c227854d0fe2082c16b8e4d05ae0d046dd8e3681f703ec3f880030a6a07d4066810d0d9e079440e832b04b639bc0c7850b1b1a147a07dc0cd05120bc407d820b0006043436782691cd90336001810d0fca050c42d88830cee21d40cd87f1051203341a441438fca000c08681a910ea332c3f8814317f106a60018261021900b60168886818f0464137402d80060434441802d10ea031c3f2819b0fe206a444081b910b6235c5f98beb0a7a1e120dcc1b906b20b6c001810d005a21d444180c70fca066c3f8800302da1ae4160809b10c106e601688750352220428c82d1018e1f94001810d109a32b442d88670bee0a720d4c003021a00b443a8883018e1f940cd87f106b20b6c096884d195a216c2448e6d0416035a080c5a31c8d) (ReplayFast.packedGroup 6 0x2ec1664001800a02340148000809b1d141a84001809a02cc07e820b00f2000407780f7112a27344688855134101e602680790166034407e822b01de082c001800105f6244a03cc07901d602cc06880fd0452086c046800309a201fc3fe8759032204240e040d1811a00a6026802881931fb401140c38912008a060c2fd0bd102ce0758079011a02cc00980110c8d02ce05980010006001406080c3123a0d6406f40c3811a001400080b309a201343528c78818300043ea40b3800200143ea8001000a013472f8609021623cc1ad80d4800b001417a408d811a19dc474808d066202cc1058d5101810236000804d01190306060804d021e000c5a040c1818200146cf40c1800209ac0018001183e2542036c5291d6202e4064828300d9027e2d384010d16357202ac4f7046500a600980c08003013400040118912122c2f180108003027c00084890916178c02a80d10a1a048c008c31700210006026814101a2015400080fd013e143406e80f900520a1c06187110e9e0ac20a0c0d108c2000610580790282000475885150a810506068821b0452027c02680f98a6a109c27f40bf83fe008a04fc055009a050404f80f90afe02fc4d28e391095050602681490afe216204fc04d0a6a027c0a2857f10020d6c55b413d831e142c5924139850e1ac209ac4e7004504ae5b280228253072c336411b9d66058409884731785034608d80d10afe000c1668e65025620ec1ad838111bd046e026837680ab013402a40f9800614d402680f8821f000c4c040f98c16181c6cf81290b9e174c2f989d1040e246a07bc12301de2632079c38b004103c625e802080d701ac51a40ed83b6047c12f406b80d62b14321802315ee0d6c4e78af3022205ac045406b81e222fc03581db10e901ae07680f301e222fc07b862f00d6273a07bc0f105e503ce50180f1117e000c4b2862910e903c657b8a3501e2280c1ad8b7d139d03c61ac8a3481db000c4b240779d660bf403b836680df06f403740eb809a030206dca2901b620ba063cdfd1b0a082c063405d945217b400189251b3e034402e898881b7013406d82b91449036e6f180eb01da036c30240ed81da289c5d78a2881db133c0108765060228940758d9f145503ae2bf8a26813325d41758a1080270264009824b0ca20c0204cc0eb034e1f6423b879d183604bc04c8047022903ae13c84d10fb2043c32380f9183620ac24680f1027219443b98135105603b2009c651000620cc00980f709a21f6423b8c1b031e3a6c07582490a2603cc70f8e9481e703e435e40138006004a066c0b51c8d030615c84fe8177169c3ca405f8af60082011c023009a017c06089c506b628ba02fc0c10176008c06880cd0afe270c02f8a2c819b033401140cb81ba109a05dcd9f00472b8c0a080c102362b6c001895d027a28c41ad89c70176056c186811900461a3c570818706b22802011c0c1027a046c56d80f315061ee4011853b0722032c551814315c1056e05d80f31506046c56d80c1000604f44ae85d705ce0bac29f8a010196018c57040bb8182046c56d8003146225741ad89c701ae094430080bb05d61efc50040bb8282030408d8adb0a7a00b455e85f70a7202ec010800312ba0c3416e85db02322a8c23f87608177046c56d8ae30b0203cc541838d0d1e02ec570414181e62a0c08d8adb0006257416f800312ba03cc541811b15b6008418881190616175c2a183910fb22a8a09ec13d154623fc08d8adb01e62a0c1c8800312ba0844157413d95c6000c4ae811b15b623fc10880f31506050409e802082830e34577411b818228c408d835b138d046e08d8141089e056c570414194020864518411b8006257447f811b14022b8c0ec822f15c1046e57180c10cee2b842d388ff01e62a0c5188daf05ae0bf41a482750b221d0c15340f395c6030408d8ae10b4e008c0798adb1c0e2fbc47f81410a2a17942928527044a337c500414181e6151c56d413185fa0d241a5828f02fa033a08dc0f30cee2b6a07bc471178503ce001895d01ee23fc0f88ad101ee03cc2c08021004600743dc802301eb11dc07a8d8d026103de079800312ba035c011809d01ee0acc1788263041637f40f28a01177a271a07bc0f301ae030413a80f714020a247218ae081ef1ee4011833f01ee0504101856b151a30e207bc33f00460a1c07b8597187103de0608e4706c6271a079c0c10f72008c0b481ab0daa2c94570820b08be171c0a8828301ee046408d80f312b905462d185a90331012e23380208047008c025802c82770e3c010405f86b60302025c1a900062afc025895b000a181a025c1bb0046088402688148047000c01180210276017c009804b01f9017e09d8abf00be078c459405f80be04ec70c8635009a26b202fc13b0006223402f89448277000c4ae80c1146222ec08f8359140218d44e380e182761b0a035c13b0339008e0e781df023e07140118adb0346083c0358a83071a2b8c2c08d850fe61a3c50082d316b22b82035c1c501c22af40118adb039e28c40ed83bf00062b8c2c0815115c2088c0d2806b011608741d085a51a6a141c2dc4223838a008c56d8ae30b02000c070816d157a073c51881db077e31ac03583b9043901ae0e281df039e28c4060863506b2271c50082510c0201aa10ec29f011505460e2820f034628c40a88a010433)))) (q (q (ReplayFast.packedGroup 6 0x58c3d040f1836e007a062c0f10189080e0b8820280530014014821105890b460e780df0c960522165c10b024e03ba164c2cd009608fa162c01f0052297c02d42c3845e169c0d142a582320a3606184a685170b3406a807580ea00c459480de84fb0efc235427b877e09ea010c3e9004109e61ce802084e70f04010426d88ca0082123c385004109061e28020846f1314010423187420082112c5810041008e2748022840713ac01141f189da008a0cfc40d0045062e208802282ff05fc01141898312008a0c2c413004505e6204802282b713e4011415389f6008a09cc18b004504ce0c28022825b123c01140e58c8208da018c2cd033e0004072801f000a00c406b82d48063042c018812d044a080c110412d825a008423b819f0002039400f8005025a0084009821b1b620ff447280d5005a198c12e412d82160394002819f0002007c6d883fd0b020bbc7088da3047d0396096803101ca089410740e58216067c000829b0516022c06b85f50a2e16a43d8855b163a03942e4412d83e2042c018828d025a04e441b8133044212441b18179043a13bc0a9815a83e300c4136820e806308c4011810b0482007c0f885a9011600c41fe8c6d04b9090608580231c920972118c5a303e3008c10c810a81cb0b0c0e381f101c9089611f819f00020894177802104f208c400f819f0002042c28c821b04ba120411ac5f70bb60b9c07d4231821607c411142258b462d1c002419f8216113c00f8005033e008c10ccbab04b9067e111828d06b6087412e85f70c1e0d6427782211932239c045819f0461030629086010181001e71f82a5000e000410582158ade022a107c221040f042c101c359044507fe340808a83e30d641ad8221030e08720f7c01300420d042c0800083db03b401641eb842238ac2d182591d25079e00180d483ab000c11f41c38006042a0cfc48f06d1060e018808a829b0d6407b40e19afe07b206ec38d0041034e0e78077805a2ed40754071847e08443f4406b8d1e007a028c1830045007e0f8821901ba0b4407080710912007c28084a4803f03840ff8051003e07bc03880030f2a0084069814d00d6089410c802d048e076c31a850f040601dc04580390b6a0752038c0dd004607c4279820700e2056e58e808a80e3007c6bc805180e208d406e8207003e067c0f881c3004613cc58e808b013a08641ad82030c020d640ad82fd00a223720e1c0e1003e067c0388235013a122433e419f844a070c0cf815a838708940e18203000602343ca41c381c201c411a801f03fe0b140118489142a10140e184ef16ca32640c481e70e9e09ca0e1c0dd040e2c740ddc1110115067e0018795031f18a40164071840e00040388225043203741ad820305a207c407080dd031e13bc2798bbf004501c610c80dd06b6080c1ac815b040e01c40ed802c831f03740f885f70c1e044410a40718efa04440b8808b01ae067c5ed84250f61007e10c81bb040e01ac112801f0002066c120401f80d6089400f82350376086410382d7195e1e2a00fc0e1043203740ff801f044a01c40c7835906b6056c101801d003609f4612800080e3086406e82cb0432037416880e103e2007c1128013004203745be80230a02142c70384f3085a01c454681ea803f06ec10c8207003e00b2070c20f00d6089407082c904050386001806b0432089406e879503860d640ad80e100590b6e340800080d701ac06e821905a30d640ad406b80d6080c10c835b01b901ae0358b7d004501ae10c80dd00d60b2e1ad82028593305c120406b80d6056c162c2fd01ba2f840f8406b84320d6406e4001800201aa04cc00101310546000815080b7000402d40bd800202f20ecc00103b10b060008312837300040dc406180020182016c00100590afe000830e857b00044e0400d80020032149c001052509fe000827e8117000404541d18002074215cc00118b906560008194837f00040df41c38002070a15ac0011805006600080188567000432242a78002275a150c00114090a7e00088d68073000401c42158002085214ec0010d4d0a5e000865a852b00044f0428f80022652146c0010e410a2e000871a850f0004371428580021be213dc0010b0d09c6000879a84df00043bc426b80021f6a134c001153d098e0008ad284c300044df425f800227f212ec00112ad096e00089ea8497000451f4249800229f2121c001134d08fe000894084770004540423580022a42119c001143108be0008a928457000445842298002231a113c0011111089600088c48447000449542218002247a10ec0011231086e000894c8433000451e420f80022aca103c0011601080e00089d883ff00043e741f180022b3a0f1c0011325077e00089b4839f000447b41c5800224220e0c00111c106ee00089068353000448641a78002290a0d2c0011609068e0008a9483330004508419180022b5a0b5c00113bd05a60008ab882b700045054157800227c20a4c00111b505160008a0c828700044c24141800227d2091c0010ead043e0008752821700044ba41098002235207ec00113b503e600088a481ef000444f40ef80022322075c00111f5037e00088ca81bb000458140d58002223a068c0011171033e00088988177000445a40b380022ad2046c00102ad01e668480ce8053000448489070b4e2432002c00112ea) (q (ReplayFast.packedGroup 6 0x7a046c64b005901fe0ec800080f319dc000404f841608440bc402382e213bc095401b83e2388c0114015803601e4144823d1b420d241a68457011a0a241a48303060a368411e8457069a01fc04880930312005404d815c802b028400a804e81270a241a483051b4208f422b834d01ca39cc6b4819f0d3102461448349060a0d3411e80b7012239cc0c28614811b01fc38489b704ae35a417181550bca0a242cf80e5031204845cf407980f20bf4049407980f205ac001801b01de0234018409397de000400f834904ea38fc088803880f301e45f78001003e024c17e8e848127007c03c85a717de000428c82bf000600c46d8860f07fa13bc07d80930bce0b9409a4079803e069403c88e7037501e61258079034903a6001803081b3067c21640cf9ba2093205ac0ef019e0d6c07c409f841608442b780008127175c17382e901f605aa047c275049901ee0d382d7035100ee001821d0076042a034c28b0445017606187e10c0214a410b8205030a1f02021c0f7024e050201ac2dd005900be00e8677005e01a401580430906007400f803502d6000c08581e505d2082c3308214806b01a400f802f003a00d402e807986b603f202ece4902a500d61258e4900b900be17e834b00f206040b882fd0056010c6f58069003a148c06c8239005e00d41fe825480f3151c00e402f803e01a40158043090605f46ae8233047e01e4117402b803a00ac1058deb011d00ae001802b0da20072015c17d0056042c0d381a503ca05ac17e8044805705f401581190622088c1668d471ba20102015c069003a006c6f58bc900f603a40b88181015a00ac00f82811aba027c017407b815a12ac2a6850f039901c604081f08083087401dc35b0445007600e817d000200ec0b58381038500ee00e82fd000601ea00ec003003a01c401d401d8006000400d801d02fa010405a804301260d6c08d821c816b006c0208001003a05f405a80f502260e0407e411383de38ac0f585a9011503d61ad821c816b006c0008013008200746f5817d016a0eac0ba801b1bd6007405a808b022605f2020c01b000200746f5806902fa088c12582110082004c01680f503c602d45f3808a81eb036c11b8d02816b0b1c0b08130808300040be821100360074034804309061d7c157853702360b1201dc041031a00ec0be8001016a0844111835b043a1d140ba40b582fa02d41668045044502d60be8b7502320454117823301ea010c25487d90bc6089405a8598822b0abc06e83910fb2010a03dc17d0002042c0d381a504220dc41c0807b05461d140b540718bca00ec0c68041068e167a020c01b1bd600ec0348001022a0d2c2f382e705ee0c1417e81870086120c0388c8d19ee12ec08c81af036607a4020802d041205640b24187830e05f20c6c01b1bd600ec034817d00020ff40c681150696179c17382f7032e010c0c3c0cb030d065e241819700e308fc038830a832f0e4467b8619085506361fe806902e2063401a8042831b000c0b883fd00d205f400084e118da11fc737825c805700ac14889690b3e115c02741879cde0b3411182c905ae08942e64175859a022c0c68094807701a401d81d502fa006c00081750076084411d81870492350c188418782fa006c0ba802d027e08da01dc001003e05f42008187042200ec18582750bb20b9c2204187830e065a0d8c0030445065e001825c830f2e3400f417d803606a40e081c500d203ac5d5835b0b5206ec084417980ca0002099c0c3094904b61a5834902e204cc13a8bd0820b000c06f40f580360c1c24a80690906024c3f4829319ed024e04981050422006c00e8deb055e03d409d410584220794121809787220aba049c07905fa0d2c0b8806907360694279826280f30bf416b834904ea045c0008079011637d4082801e80f332e46a340438036073c001821b016602bc16b8079000208440f281df05fa010a03dc259069d01e60ff801b039e02cc0b48deb0b5202bc1ad800f03be000417e834b03021ad2034c1331bd601ec03c8069022a008c284873d0d5d01ee03d807903e101ee00d8079004614240d8873d069a2f340bc85fc80f3179c1a54069825a06140f8406380f6065a017c48504c5006e03c813302fa05c46f5801b090a00bc00f806305fa0d2413a809317a208ea031c07902660b7c00d402f80f204cc00d8485030e36cc0178261196600c200dc06300f205f46f58bef0002025c1a4801b0bce0b9c2f282fd057e0bbc00f8069005e35b4380874f03910bbe28c85da812f01e4099817d1bd62fbc00082750512007c28c8093012d0a0611d81a305862eaa031c2ef00c60d2413a828117de000403c813305f6007c0be81711bd6357428c85931c7e0ff4161869711c90bee00f848302d2390c05942ef80f204cc17e82ef09060bd60b480af06b6077a179c1a304660d6c12142ef97de0bdc0188079068e0bf4173813302e20004177801f0a320c2c6ae820b05e2068c661824285df0bdc01882e700f2326c017cdeb005e1c22162c1a71986078a03ccbef000201e41a682750512007c28c82c5012d0b9615f85db05bf12140c880db02a70d6c13040978b1e154c16140938502027434b843680f337ac03c81b1069a0d2c14085e70162056c01140799bd6025c04982df02b6054c03c42df8192008c096831885ab169c5d5823a858b) (ReplayFast.packedGroup 6 0x6600c8001000a004c11281a5002a00140098001044a01d41ac824a80eb001400982a080e70d541ab8001057a019e3af820d042600a408e81f4803300540028013072e000400c808b00ce066405481fd003e1a3c1398e110289019e001803100ce01b60c780f880cf0e5c00a80190116000c018800500260d64054819101de09446db802d028e047c0ed823702dd006600a800500260064118825f00b30d6406d405587fa010e007801e807f357c00f4037818639b201ac19f002f030c09a400f8b4616a40c1400b80be1ec2003c0030571001600282f9000e003c00282b51b0a00540a24007801e001411482f9038a07b412540058016005c0e08007001e03e4057800519962fcc02c8000802f001c183800f00160a5c6c2801504b5002e0078007002e002c00a809a8017005c0058007001e00d45f980ee806b003c00b8007001600145f98311050e089c0928b291a8e0b5c0de827505560d7401b8151010a01cc2318db8802f002c003820b002e00d4000821100ed00d602c8004802f003c00a800d000e0054002800b002e049c5fc8c3b0bb2055c67b8178802f001c0058127000a2fe45f68beb0bb212ec03280010276059c23b80d88017005c105800b000e003c05d8005002a073c0cd8178802f005c0058007001e02ec0b48015039e0c443c5811f06be00dc1b6401780160b5c00a81ce8017050400b8168800f003c0f381b1000601d2002c007006a003c00380050016003c001828a8017007c006803f0b4e002a01fcc3b0331002e093831106b20d740878bf919560474051824d0bae00fc2c683730e3a002c6e58e2106de174c052817b0c1d00a616c81dd06d900360a680ee800b001c0078015000600140778287044e018406880d51b722ed42fb8b2906be0d7402a860e800b000c003801f001a001416182f3047e049c06740058006003c00a8007003e0014000828b008600a40cd80ea8087066c0d440298902146411a40058006003c003801f002a00140e9800f00520d6c1458127018a033c13040298322042c0fd87a6800b000c00f85a70072001416585210559001e00f816905660a5400a82690bee02bc0e782d7001e02ec138800304360bd43078007033613cc13a80010d6a04e46b1400d803e003c006816905660a54001821b05ea0a7c067401786b202ba006c01f001e005c2d38029001a043c07b800304422fe40218bf3195604742ec82ed00fe093401f83870396172c33681f2801b00d400f800f002e169c1ad802906be0d74001800f0516005420e800f00ce05c40368481001a0294068406d801e01b46dc846908c62ca403f8127024a0a1c039407f893e0c342eb898e80db003c1428227037e0294188849f023a028c126808706de0e1c0944067801e005403381bf0212023c6b1406785ae02ac13a8d6306a202d41738bf8806b003c07c80a101b500a6007801706b203e461d81b0802f007c0d380ef0052066400b81a9187603a2014c1a7002a06a416b808900ce09d4014816b182e2f64085402985fa2f641a88c9f0215003e07a80b3001e00d40b481a30126007c014819905fa04b2014c1a7011a06a400f82d7067e01b40558003021600a403f4093816600d40d38169011a06a416b8b2903ae024c1558083036a00b408c86110321024e01a8169011a06a402781c2811b00540cc8003011a042a01ac003012600d40be800f012e027e1ac8156812f027c04b8001006a05f41c8802d05ba00c4168409f806a05f414a4097812600d40be835917de0522049c03502fa02bc12d8003011a088a01ac02f006a003c11980b304b6024c00f85a704ee138c2c78591065a175c1fe84ef04060d12049c035036201e612d804f1bf900d60178034808b011400f4035816601e40078b2906ba0d6414a8157012e14d401a80f3021e024c00f805b1c5636e4231841f03f219bc343827a812b017c04a4097860e000405e8096808b0bf4022820b066e085203cc02f06b202da007c00f0006081c03c809f0a4608b4007409f813e0004053821101a5029e6fe800e813f000c04f800e80f3000c0078079013f031c0184079803e000c007802f016601e413b820f014e02c40d3809f1a8d02c6058851905b502c600780b30b4e337a053c01f1d6a022a03cc02f04fd01b600f8277051e0d640e0400f800600bc0a08199021e096c20e80b301ea01b40a482d700f2016c0078681000238ac1508b290b960d74071825f0bee183c27b82010d2609f2007c02f00b6096c04585b5001e0004715808b005e0884091805f0e9a1ad42a785470bba0ccc0838477005a029c092826504ce07da03cc02f0292066412d80b1011616a40078078816302c4041802f04b6052416b8681017a0aaa058c02f029200bc12d822101620664340800103d60a8472384770b46097c2198bab033d02c60cc808b0b52003c0008523049e1dbc0cf8bab04bd01b6017819901662fbc000806d0116035c2d48be7041619a415d406d97de000401782210332048c05980fb00da06ac00f406d80da0b1c0588bc1063d03ee017822104b603d410582bb05a612641b6811903ae1e840a7874481670be4059802f011a051207ac02f0151039612d814306b6066205bc00304410286331802c8093067c0db85230b3e0b3c2a680d9086a0fc40178048813737f4021831081270e4403c409180ca))) (q (q (ReplayFast.packedGroup 6 0x13c01c81d0800f00041ac825f0bee1214279860f09ba168c1fe81b700b5000600c8017004213cc24285f700060034007801d0022001c000835909ba137c1ad835f04fe088405e8311096612e407f80148043003c00e80310021003e001800f00220064006801709e6121426f817106b20d6c01081490efa0422010c0170002006400784f30022121426f85f7000e12e408184b31a920d7c1ad8069002b014c1088b75055e0c2c0af803d06e60bb4070814a801f003401080ea801b005400c8011002e0d64018800d09e62eac6a4889d07fa007c0078144802f00140618647002d006600c80ef004606a400a80030332063c08540238042006600e8005002e000c04c810b026e0c32006c011001a027c0d14017802e005400e80030042037c0ca8018804301340084019801a00040e287e9044a03741224017801a001c000802d002e006412f81570542051411b80dd004100661ac8010802f00b40068007000206440d181a5046e037411280208023005c00a825b0006088c0368017002a096c002800d0032000c11182eb09a208cc0d380db0022007c5c682a50619004600b801504b6001400680190006088c17580110aba1d8200cc02d0002003411980db000e037411b801904960086025802080330004112824a802f00040e08017003a096c00184470445005e00181c104460004108800501f2003411982a904ea39bc0d3800501b6179c06184f3007e33246ca400d8032003400b401981d2008a006c01900460054002801300020a9c1128015007e0a6c00680290062121401384dd0f2e0ff40cc8e4900862eaa018c19106b2097a013c1c700021d7c106848509e213cc135819902e630f41aa807309c2100c3b64017804600140018031004e006400a8001006a005c00f83fd1b62016c0c78060804f00142808003026600640118015007e003400c8023002a00042778031054e00fc0028013044a1d7c014820b004e09b401b827505620b4c01d403f81b603e40d387cb04b500ee03b800c806f008c00a8019006200140098007006e003461e819904be17dc24284b31b2a08dc1ad835d01cd00de07c8c3d04b5009e01180150032000415380050026089428080270b56142414d80070b9a14146388d2906d601bc11b80da804f00145e480030ded008e0018019000a004c003802d006e009c11380df038203ac1608237061a1b0c59b84b3004500de0d48027804e00b400c80050026000410883710622089414e4027805a006406a822300ae037a00cc01d0032000c1074019806e00ec01380191bf9009e01d8359004d00ee01b801d029200740cc8027000a004c0008145054238ac089805a806f031c0028013003a00b412f8237033202740bb800700022c9461c81450356007c0cf85050a1634ba013c0050026001c06d81a7004e027401682370966030c33e4027803a096c17580011c760702003c005000e12a401b8e35004d001e01380371c6a001c01d803f034a0004020822500b2058c18f4059800a00ec00380010346004406e806a80831f64002403f806e001c013801d000a00fc054805901160d6406d80410461016601f806300b2001c00080750466001406d85f704de1f8412580cb044a0374347860f0202007a03ac359006d00fe0318059000e00ec002847f0186004400f803f05aa08ba031c037000e00ec1cb800500260d6413780db06c608c40f1808b04a604f202cc03b000e00142778037004e000402c84f3002e04ac1fe808102fe0d641258dfd0ce6082c00f818b0e9e0adc158828300c5010671a8760806f001c00e80050332097c0208037011608c4268807509e604ca03ac007003a0664020803701162c740a24041800e00740724037800e00741cb8001006e055c091800503fa007c0208cb109a21c8a020c0dd05421a3a01bc007003a00dc128820b0c0200ec1cb82bb05e20b8414c8571104230e201bc001000e00740138005006e055c0098074806f001c00e800504be066401d8027083a00dc73684f3090a004401f403b8002009c01d8211008201d63af8241055d010609f80048077001c00e827e804f000c003801d041d001e0208015000e01d40018031001a063c0cc814504be0d6c0a1800100520474002835d06be00ec128802d03b6047c186831101460674173821306ea05c474a8c6d0256030c0ad8e1d1c3e009c0f8400d802a003203ac01501f2096c0c780e88083001c00080050082013406d80f9034e092c119800304460dc410880370f1617045d5404d8006000403380ef045203541ac82d706e202d407b811701ae0bf413a804c80cf00b402bc1db165203b416640418002070413f80eb03520714113835d06be0d6c084800301be044401dc0570116035c1d483a700cd00660d480010422070a003c005002600ec139843b00ea006402b80010d1e007c29f851b000e07040d481c5044e0d741af807a800f00044e4808b0a8a0dc4003800302160104066822280ef12dc016403b80ea0064000803b038a0dc417c403b80020014009801900ea01dc12380570076070407581a9044e0d741af827900f7019c082403b800201ec3d88e110b8e0dc4045801f0b46391c01d407b9a9a069a03bc0010d1e007c29f8545000e173403d85d50b8e183400783fd09ba067a03ac019000a004c00082250482000c17c82b9055d) (ReplayFast.packedGroup 4 0x10a41fe800b01861234724821f0121002e00080050952046418881a1041605c403281f11c92007a003c005000e030c009864700160034025801103890036009800d0002005400280070186191c00582c90fd208bc115818f06b6055c12180c1012a022a005c00b002a004c113822905ae005c6dc400b802a000400280070186191c03380df038a063c1ad814902120304005808a802b004c00e81a88027001400380c3002a000405685490002324c0028001000e030c00a800d00260a3458c802b0032009402880c90036140c0d6803301720f7402e80a88033001400080070186005410f4013800a001c0618013002b01f40384013800a04bc10f8000801b001c00280c30952129433e8501008e04aa003c00d002a004c16b8007002e006410c4007801a0054003802f003b019c0774019801a0054003801305ae005c000835b175606e40228260802f00042d185a7021a007a009c00104c60694009822e802b000407587e90352004e24284f30bee183c26e8d5f0b460ff4078400d80021a04006800501d60004009808b0462078425d84b303510036003800d005e00460338228801b0004007800d041615bc032808b1c5a007a007c0050026000402f81fe801b0b5c1558d4d0106117c21b4007800e06a400381990002042c6fe820b0ade)) (q (ReplayFast.packedGroup 2 0x70400080050446036c00680c3009202fc184801f023200242d38dc7062100367248bab00aa31b2005c0070382002c07c82230022003400f4011800e070400580f90496001406d81a70bee088c7128b8d09de00bc095849b04b5003601780788017092c0d3822301b609bc0448193000200140b683010096) (ReplayFast.packedGroup 0 0xc5f780008007000c00381a7000e002c119824b001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25669 : (runProg 6 (evenMask 217) (s25669,get4 s25669 0) p25669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h54 h58 h61 h64 h76 h84 h96 h98 h107 h112 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u112 Z3293 112) 126) 128)
  have u124 := (R u128 (R u126 (R u112 Z3302 112) 126) 128)
  have u120 := (R u128 (R u126 (R u112 Z3304 112) 126) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s25669 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4794 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z5564 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,Z7220,Z1879,Z1879⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4899 u76 76) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1051,(R (R Z5723 u107 107) u124 124),Z1051,Z1051⟩,⟨(R u57 Z2086 57),Z7482,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3609⟩,⟨⟨(R u1 Z395 1),(R Z5291 u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1277 121),(R (R Z5869 u120 120) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u128 (R u112 Z2486 112) 128),(R Z7754 u28 28),(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,Z4254⟩,⟨⟨Z631,Z5426,Z631,Z631⟩,⟨(R u65 Z1704 65),Z6912,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2678,Z4494⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4813 u76 76) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z895,(R (R Z5615 u96 96) u124 124),Z895,Z895⟩,⟨Z1928,Z7273,Z1928,Z1928⟩,Z3328⟩,⟨⟨Z295,(R Z4978 u127 127),Z295,Z295⟩,⟨Z1082,(R (R Z5760 u107 107) u127 127),Z1082,Z1082⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7592 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3868⟩,⟨⟨Z453,(R Z5340 u96 96),Z453,Z453⟩,⟨(R (R Z1339 u94 94) u122 122),Z6760,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u121 Z2535 121),(R Z7809 u98 98),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4308 u124 124)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5458,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1773,Z6988,Z1773,Z1773⟩,(R Z2771 u125 125),(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4845 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5651 u96 96) u120 120) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1990 7),(R Z7356 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3425⟩,⟨⟨(R u71 Z326 71),(R Z5046 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5802 u107 107),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2246,(R Z7641 u116 116),Z2246,Z2246⟩,(R Z4028 u76 76)⟩,⟨⟨(R Z490 u76 76),(R Z5371 u124 124),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u31 Z1458 31),(R Z6842 u28 28),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7848 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4367 u127 127)⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R Z5480 u107 107) u127 127),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1819,Z7062,Z1819,Z1819⟩,Z2885,(R Z4690 u127 127)⟩⟩,⟨⟨⟨Z152,(R (R Z4871 u76 76) u107 107),Z152,Z152⟩,⟨(R u84 Z1004 84),(R Z5696 u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2031,(R Z7449 u28 28),Z2031,Z2031⟩,Z3501⟩,⟨⟨(R u7 Z342 7),(R (R Z5245 u96 96) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1209 84),(R Z5833 u124 124),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7718,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R Z4112 u120 120)⟩,⟨⟨Z551,Z5403,Z551,Z551⟩,⟨(R u31 Z1565 31),Z6870,(R u31 Z1565 31),(R u31 Z1565 31)⟩,Z2656,(R Z4432 u96 96)⟩,⟨⟨Z779,(R Z5511 u96 96),Z779,Z779⟩,⟨Z1835,(R Z7136 u28 28),Z1835,Z1835⟩,(R u121 Z2957 121),(R (R Z4732 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4798 u76 76) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,(R Z5580 u127 127),Z859,Z859⟩,⟨Z1902,Z7232,Z1902,Z1902⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z267,(R Z4935 u124 124),Z267,Z267⟩,⟨Z1058,(R Z5741 u124 124),Z1058,Z1058⟩,⟨(R u121 Z2115 121),Z7508,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3633⟩,⟨⟨(R u65 Z418 65),(R (R Z5310 u120 120) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z6725,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨(R u128 (R u112 Z2490 112) 128),(R Z7759 u28 28),(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,Z4276⟩,⟨⟨Z641,(R (R Z5434 u96 96) u107 107),Z641,Z641⟩,⟨Z1718,Z6926,Z1718,Z1718⟩,Z2719,Z4532⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4824 u76 76) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z902 84),(R (R (R Z5623 u96 96) u107 107) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7281 u116 116),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z3355⟩,⟨⟨(R u7 Z302 7),(R Z5000 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5777 u124 124),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z7596 u28 28),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,(R Z3988 u76 76)⟩,⟨⟨Z462,(R (R Z5349 u96 96) u120 120),Z462,Z462⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z6785 u98 98),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u121 Z2544 121),Z7823,(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z4320 u96 96)⟩,⟨⟨Z683,(R Z5463 u127 127),Z683,Z683⟩,⟨Z1782,(R (R Z6999 u28 28) u116 116),Z1782,Z1782⟩,Z2830,(R (R Z4615 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4853 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z945 84),(R Z5670 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1998 u167 167),Z7384,(R Z1998 u167 167),(R Z1998 u167 167)⟩,Z3443⟩,⟨⟨(R u71 Z330 71),(R (R Z5056 u124 124) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R (R Z5808 u107 107) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2256,Z7673,Z2256,Z2256⟩,(R (R Z4040 u76 76) u120 120)⟩,⟨⟨Z503,Z5377,Z503,Z503⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z6846 u28 28) u116 116),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z4392⟩,⟨⟨(R u71 Z733 71),(R Z5487 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1823,Z7078,Z1823,Z1823⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z4702 u124 124)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4875 u76 76) u107 107) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1013 84),(R Z5700 u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2046,(R Z7462 u98 98),Z2046,Z2046⟩,Z3517⟩,⟨⟨(R u71 Z362 71),(R Z5255 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1239 57),(R Z5854 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7728 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z4192⟩,⟨⟨Z559,(R Z5409 u120 120),Z559,Z559⟩,⟨(R u31 Z1579 31),Z6875,(R u31 Z1579 31),(R u31 Z1579 31)⟩,(R Z2661 u116 116),(R Z4447 u96 96)⟩,⟨⟨(R u112 Z788 112),(R (R Z5518 u96 96) u120 120),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R Z1839 u164 164),Z7158,(R Z1839 u164 164),(R Z1839 u164 164)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4773 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4803 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,(R (R Z5586 u124 124) u127 127),Z882,Z882⟩,⟨Z1911,(R Z7253 u28 28),Z1911,Z1911⟩,Z3317⟩,⟨⟨Z285,Z4952,Z285,Z285⟩,⟨Z1067,(R Z5748 u124 124),Z1067,Z1067⟩,⟨(R u121 Z2128 121),(R Z7520 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3649⟩,⟨⟨(R u65 Z427 65),(R Z5318 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6744,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u128 (R u112 Z2500 112) 128),(R Z7765 u28 28),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,Z4296⟩,⟨⟨Z651,(R (R Z5440 u96 96) u120 120),Z651,Z651⟩,⟨Z1729,Z6955,Z1729,Z1729⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4832 u76 76) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z906 84),(R (R Z5630 u96 96) u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z7292 u116 116),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,Z3382⟩,⟨⟨(R u7 Z317 7),(R Z5010 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5782 u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2207,Z7619,Z2207,Z2207⟩,(R Z4004 u76 76)⟩,⟨⟨Z476,Z5358,Z476,Z476⟩,⟨(R Z1389 u95 95),Z6789,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u121 Z2551 121),(R Z7828 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4347⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5468,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1797,(R Z7036 u116 116),Z1797,Z1797⟩,Z2863,Z4628⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4860 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),(R Z5676 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2013 71),Z7417,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3469⟩,⟨⟨Z334,Z5216,Z334,Z334⟩,⟨(R u71 Z1174 71),(R (R Z5813 u107 107) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u112 Z2279 112),Z7677,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R (R Z4046 u76 76) u127 127)⟩,⟨⟨(R Z540 u76 76),(R Z5384 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z6859 u98 98),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2613,(R Z4412 u120 120)⟩,⟨⟨(R u71 Z746 71),(R Z5498 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1827,Z7112,Z1827,Z1827⟩,(R u57 Z2940 57),(R (R Z4723 u120 120) u124 124)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4889 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5704 u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2057,Z7469,Z2057,Z2057⟩,Z3524⟩,⟨⟨(R u71 Z366 71),(R Z5266 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1250 57),(R Z5858 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2412,(R (R Z7743 u28 28) u98 98),Z2412,Z2412⟩,Z4224⟩,⟨⟨Z599,(R (R Z5415 u120 120) u124 124),Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z6881 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2665,(R (R Z4459 u96 96) u120 120)⟩,⟨⟨(R u1 Z814 1),(R Z5540 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1862,(R Z7168 u116 116),Z1862,Z1862⟩,(R u57 Z3021 57),(R (R Z4782 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4808 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z888 u20 20),(R (R Z5606 u96 96) u124 124),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1921,(R Z7266 u98 98),Z1921,Z1921⟩,Z3322⟩,⟨⟨Z291,(R Z4964 u124 124),Z291,Z291⟩,⟨Z1075,(R Z5756 u107 107),Z1075,Z1075⟩,⟨Z2151,Z7572,Z2151,Z2151⟩,Z3800⟩,⟨⟨Z440,(R Z5325 u124 124),Z440,Z440⟩,⟨Z1328,(R Z6756 u98 98),Z1328,Z1328⟩,⟨(R u57 Z2512 57),(R Z7800 u98 98),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4304 u120 120)⟩,⟨⟨Z657,Z5449,Z657,Z657⟩,⟨Z1766,Z6976,Z1766,Z1766⟩,(R (R Z2766 u118 118) u125 125),(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4839 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z910,(R (R Z5645 u96 96) u124 124),Z910,Z910⟩,⟨Z1977,Z7314,Z1977,Z1977⟩,Z3388⟩,⟨⟨(R u71 Z321 71),(R (R Z5027 u107 107) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R (R Z5788 u124 124) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2215 u171 171),Z7624,(R Z2215 u171 171),(R Z2215 u171 171)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z486,Z5363,Z486,Z486⟩,⟨(R Z1393 u95 95),Z6823,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2564,(R Z7838 u116 116),Z2564,Z2564⟩,(R Z4360 u120 120)⟩,⟨⟨(R u7 Z707 7),(R Z5475 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1815 u107 107),(R Z7051 u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R Z2874 u120 120),(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4865 u76 76) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z998 84),(R Z5685 u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2021 71),Z7439,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3489⟩,⟨⟨(R u7 Z338 7),(R Z5222 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1202,(R Z5825 u120 120),Z1202,Z1202⟩,⟨Z2308,(R (R Z7695 u28 28) u116 116),Z2308,Z2308⟩,Z4076⟩,⟨⟨(R Z545 u107 107),(R (R Z5389 u107 107) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u31 Z1557 31),Z6865,(R u31 Z1557 31),(R u31 Z1557 31)⟩,(R Z2634 u179 179),(R Z4418 u127 127)⟩,⟨⟨Z764,(R Z5504 u124 124),Z764,Z764⟩,⟨Z1831,(R Z7131 u28 28),Z1831,Z1831⟩,(R u57 Z2947 57),(R (R Z4728 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4894 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R Z5708 u107 107),Z1044,Z1044⟩,⟨(R u112 Z2071 112),Z7475,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3548⟩,⟨⟨(R u71 Z370 71),(R Z5276 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1270 121),(R Z5864 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2429 112),(R Z7749 u28 28),(R u112 Z2429 112),(R u112 Z2429 112)⟩,(R Z4245 u124 124)⟩,⟨⟨Z623,Z5421,Z623,Z623⟩,⟨(R u65 Z1698 65),Z6895,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2671,(R (R Z4464 u96 96) u124 124)⟩,⟨⟨(R u1 Z827 1),(R Z5553 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1869 u116 116),Z7196,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u57 Z3031 57),(R Z4789 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4795 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z5575 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,Z7221,Z1888,Z1888⟩,(R (R (R Z3069 u107 107) u124 124) u127 127)⟩,⟨⟨Z247,(R (R (R Z4901 u76 76) u120 120) u124 124),Z247,Z247⟩,⟨Z1053,(R Z5730 u124 124),Z1053,Z1053⟩,⟨(R u57 Z2089 57),(R Z7484 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3610⟩,⟨⟨(R u1 Z398 1),(R Z5301 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R (R Z5871 u124 124) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2487 112),(R Z7755 u28 28),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4260⟩,⟨⟨Z632,(R Z5428 u120 120),Z632,Z632⟩,⟨(R Z1706 u98 98),(R Z6915 u116 116),(R Z1706 u98 98),(R Z1706 u98 98)⟩,Z2680,(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4820 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z897,(R (R Z5616 u96 96) u127 127),Z897,Z897⟩,⟨Z1931,Z7278,Z1931,Z1931⟩,Z3351⟩,⟨⟨Z296,(R Z4985 u96 96),Z296,Z296⟩,⟨Z1088,(R Z5766 u124 124),Z1088,Z1088⟩,⟨Z2166,(R Z7593 u28 28),Z2166,Z2166⟩,(R Z3967 u124 124)⟩,⟨⟨Z455,(R Z5342 u96 96),Z455,Z455⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z6762 u116 116),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u121 Z2538 121),(R (R Z7810 u98 98) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4314⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5459,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1776,(R Z6990 u116 116),Z1776,Z1776⟩,Z2825,(R (R Z4610 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4846 u76 76) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5652 u96 96) u124 124) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1993 7),(R Z7371 u98 98),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3427⟩,⟨⟨(R u71 Z327 71),(R Z5049 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z5804 u107 107) u120 120),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2250,(R Z7646 u28 28),Z2250,Z2250⟩,(R Z4030 u76 76)⟩,⟨⟨Z491,(R Z5373 u107 107),Z491,Z491⟩,⟨(R u31 Z1461 31),(R Z6843 u28 28),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7849 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4368 u127 127)⟩,⟨⟨(R u7 Z720 7),Z5482,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1820,Z7070,Z1820,Z1820⟩,Z2888,(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4872 u76 76) u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1007 84),(R Z5697 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2033,(R Z7450 u28 28),Z2033,Z2033⟩,Z3503⟩,⟨⟨(R u7 Z343 7),(R (R Z5246 u96 96) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1220 84),(R (R Z5835 u120 120) u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2321 u61 61) u173 173),Z7720,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,(R Z4113 u124 124)⟩,⟨⟨Z553,(R Z5405 u120 120),Z553,Z553⟩,⟨(R u31 Z1566 31),Z6871,(R u31 Z1566 31),(R u31 Z1566 31)⟩,Z2658,(R (R Z4435 u96 96) u107 107)⟩,⟨⟨(R Z780 u48 48),(R (R Z5512 u96 96) u107 107),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1836,(R Z7146 u98 98),Z1836,Z1836⟩,(R u121 Z2961 121),(R (R Z4748 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4799 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R Z5582 u124 124),Z864,Z864⟩,⟨Z1903,Z7242,Z1903,Z1903⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z268,Z4941,Z268,Z268⟩,⟨Z1060,(R Z5742 u127 127),Z1060,Z1060⟩,⟨(R u121 Z2117 121),(R Z7510 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3635⟩,⟨⟨(R u65 Z421 65),(R (R Z5311 u120 120) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6726,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u128 (R u112 Z2497 112) 128),(R (R Z7761 u28 28) u116 116),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,(R Z4278 u107 107)⟩,⟨⟨Z644,(R Z5435 u96 96),Z644,Z644⟩,⟨Z1723,Z6934,Z1723,Z1723⟩,Z2735,Z4536⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4825 u76 76) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z903 84),(R (R (R Z5624 u96 96) u107 107) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7282,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3357⟩,⟨⟨(R u7 Z304 7),Z5002,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5778 u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),(R Z7606 u98 98),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,(R Z3996 u76 76)⟩,⟨⟨Z465,(R (R Z5350 u96 96) u124 124),Z465,Z465⟩,⟨Z1370,Z6786,Z1370,Z1370⟩,⟨(R u121 Z2547 121),Z7824,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4322⟩,⟨⟨Z689,(R Z5464 u107 107),Z689,Z689⟩,⟨Z1787,(R Z7010 u98 98),Z1787,Z1787⟩,Z2831,(R (R Z4618 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4856 u76 76) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z947 84),(R Z5671 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2007 71),Z7385,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3445⟩,⟨⟨(R u71 Z331 71),(R Z5206 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R (R Z5809 u107 107) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2257,Z7674,Z2257,Z2257⟩,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨Z514,(R Z5379 u120 120),Z514,Z514⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z6856 u98 98),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,(R (R (R Z2610 u98 98) u116 116) u122 122),Z4400⟩,⟨⟨(R u71 Z736 71),Z5494,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1824,(R Z7080 u116 116),Z1824,Z1824⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4878 u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5701 u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z2052 u48 48),(R Z7463 u98 98),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3519⟩,⟨⟨(R u71 Z363 71),(R Z5256 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R Z5855 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7729,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z4195⟩,⟨⟨Z561,(R Z5410 u124 124),Z561,Z561⟩,⟨(R u31 Z1614 31),(R Z6876 u116 116),(R u31 Z1614 31),(R u31 Z1614 31)⟩,(R Z2662 u116 116),(R Z4448 u96 96)⟩,⟨⟨(R u112 Z799 112),(R (R Z5519 u96 96) u124 124),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1849,Z7159,Z1849,Z1849⟩,Z3018,(R Z4774 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4804 u76 76) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,(R Z5588 u96 96),Z884,Z884⟩,⟨Z1914,(R Z7254 u28 28),Z1914,Z1914⟩,Z3318⟩,⟨⟨Z287,(R Z4953 u96 96),Z287,Z287⟩,⟨Z1070,(R (R Z5750 u120 120) u124 124),Z1070,Z1070⟩,⟨(R Z2131 u107 107),(R Z7525 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3689⟩,⟨⟨(R u65 Z428 65),Z5321,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1316,(R Z6746 u116 116),Z1316,Z1316⟩,⟨(R u112 (R Z2502 u110 110) 112),(R (R Z7768 u28 28) u116 116),(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,Z4300⟩,⟨⟨Z652,(R (R Z5441 u96 96) u124 124),Z652,Z652⟩,⟨Z1735,(R Z6957 u116 116),Z1735,Z1735⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4556 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4835 u76 76) u96 96) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z907,(R Z5638 u96 96),Z907,Z907⟩,⟨(R (R Z1974 u110 110) u118 118),Z7295,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3384⟩,⟨⟨(R u71 Z318 71),Z5013,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5784 u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2210 u171 171),Z7620,(R Z2210 u171 171),(R Z2210 u171 171)⟩,(R Z4008 u76 76)⟩,⟨⟨Z483,(R Z5360 u120 120),Z483,Z483⟩,⟨(R Z1390 u95 95),(R Z6791 u116 116),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2556,(R Z7830 u116 116),Z2556,Z2556⟩,Z4348⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5470 u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1803,(R Z7043 u28 28),Z1803,Z1803⟩,Z2864,Z4632⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4862 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R (R Z5677 u107 107) u120 120),Z958,Z958⟩,⟨(R u71 Z2016 71),Z7423,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3470⟩,⟨⟨(R u7 Z335 7),(R Z5219 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R (R (R Z5814 u107 107) u120 120) u124 124),Z1182,Z1182⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),(R Z7691 u28 28),(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,Z4060⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5386 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u31 Z1554 31),(R Z6860 u98 98),(R u31 Z1554 31),(R u31 Z1554 31)⟩,Z2620,(R Z4413 u124 124)⟩,⟨⟨(R u71 Z749 71),(R Z5500 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1828,(R Z7118 u28 28),Z1828,Z1828⟩,(R u57 Z2941 57),(R (R Z4724 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4891 u76 76) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5705 u120 120) u124 124),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u112 Z2058 112),(R Z7472 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3545⟩,⟨⟨(R u71 Z367 71),(R Z5268 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1256,(R (R Z5860 u120 120) u124 124),Z1256,Z1256⟩,⟨Z2413,(R (R Z7744 u28 28) u98 98),Z2413,Z2413⟩,Z4236⟩,⟨⟨Z609,(R (R Z5416 u120 120) u127 127),Z609,Z609⟩,⟨(R u1 Z1666 1),(R Z6883 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2667,(R (R Z4460 u96 96) u120 120)⟩,⟨⟨(R u1 Z817 1),(R Z5548 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1865 u98 98) u116 116),Z7182,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,(R u57 Z3022 57),(R (R Z4783 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4810 u76 76) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z891 84),(R (R Z5608 u96 96) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1923,(R Z7267 u98 98),Z1923,Z1923⟩,Z3323⟩,⟨⟨Z292,(R Z4965 u127 127),Z292,Z292⟩,⟨Z1076,(R Z5757 u107 107),Z1076,Z1076⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7582,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3823⟩,⟨⟨Z444,(R Z5326 u127 127),Z444,Z444⟩,⟨(R (R Z1336 u94 94) u122 122),Z6757,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u57 Z2515 57),(R (R Z7801 u98 98) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z4305 u124 124)⟩,⟨⟨Z663,(R Z5451 u120 120),Z663,Z663⟩,⟨Z1768,Z6978,Z1768,Z1768⟩,(R (R Z2767 u118 118) u125 125),(R Z4584 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4840 u76 76) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z915,(R (R Z5646 u96 96) u127 127),Z915,Z915⟩,⟨(R u7 Z1984 7),Z7326,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3390⟩,⟨⟨(R u71 Z322 71),(R Z5034 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R (R Z5793 u107 107) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2242,(R Z7632 u116 116),Z2242,Z2242⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨(R Z487 u76 76),(R Z5364 u107 107),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u84 Z1422 84),Z6833,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2570,(R Z7844 u116 116),Z2570,Z2570⟩,(R Z4362 u124 124)⟩,⟨⟨(R u7 Z710 7),(R Z5476 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1816 u107 107),Z7053,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R Z2875 u120 120) u127 127),Z4676⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4866 u76 76) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z999 84),Z5693,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2022 71),Z7443,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3491⟩,⟨⟨(R u7 Z339 7),(R Z5233 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1203 u20 20),(R Z5826 u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2310,(R Z7696 u28 28),Z2310,Z2310⟩,Z4084⟩,⟨⟨Z547,Z5391,Z547,Z547⟩,⟨(R u31 Z1560 31),Z6866,(R u31 Z1560 31),(R u31 Z1560 31)⟩,(R Z2635 u179 179),(R Z4420 u127 127)⟩,⟨⟨Z770,(R (R Z5506 u120 120) u124 124),Z770,Z770⟩,⟨Z1832,(R Z7132 u28 28),Z1832,Z1832⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z4729 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4895 u76 76) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,(R Z5714 u120 120),Z1046,Z1046⟩,⟨(R u112 Z2074 112),Z7476,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3550⟩,⟨⟨Z386,(R (R Z5283 u107 107) u124 124),Z386,Z386⟩,⟨(R u121 Z1271 121),(R (R Z5866 u120 120) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2431 112),(R Z7750 u28 28),(R u112 Z2431 112),(R u112 Z2431 112)⟩,(R Z4247 u124 124)⟩,⟨⟨Z625,(R Z5422 u107 107),Z625,Z625⟩,⟨(R u65 Z1700 65),Z6896,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2672,(R (R Z4466 u96 96) u127 127)⟩,⟨⟨(R u1 Z828 1),(R (R Z5556 u107 107) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1870 u98 98) u116 116),Z7198,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,(R u57 Z3032 57),(R (R Z4790 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4796 u76 76) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z5576 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,Z7222,Z1899,Z1899⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z263,(R (R (R Z4902 u76 76) u120 120) u127 127),Z263,Z263⟩,⟨Z1054,Z5738,Z1054,Z1054⟩,⟨(R u57 Z2095 57),Z7495,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3611⟩,⟨⟨(R u1 Z405 1),(R Z5305 u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1280 121),(R (R (R Z5872 u120 120) u124 124) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u128 (R u112 Z2488 112) 128),(R (R Z7757 u28 28) u116 116),(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,(R Z4263 u96 96)⟩,⟨⟨Z635,(R Z5429 u124 124),Z635,Z635⟩,⟨Z1715,Z6920,Z1715,Z1715⟩,Z2683,(R Z4506 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4822 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,(R (R Z5619 u96 96) u107 107),Z899,Z899⟩,⟨Z1937,Z7279,Z1937,Z1937⟩,Z3352⟩,⟨⟨Z297,(R (R Z4989 u96 96) u124 124),Z297,Z297⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5774,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z7594 u28 28),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,(R Z3976 u76 76)⟩,⟨⟨Z456,(R (R Z5343 u96 96) u107 107),Z456,Z456⟩,⟨Z1341,Z6773,Z1341,Z1341⟩,⟨(R u121 Z2541 121),(R (R Z7813 u98 98) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4316⟩,⟨⟨Z679,(R Z5461 u120 120),Z679,Z679⟩,⟨Z1777,(R (R Z6993 u28 28) u98 98),Z1777,Z1777⟩,Z2826,(R (R Z4612 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4847 u76 76) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z942 u20 20),(R Z5661 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1995 7),Z7377,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3428⟩,⟨⟨(R u71 Z328 71),(R Z5052 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R Z5805 u107 107) u124 124),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2251,(R Z7661 u98 98),Z2251,Z2251⟩,(R Z4036 u76 76)⟩,⟨⟨(R Z492 u76 76),Z5374,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6844 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7851 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4372 u96 96)⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5485 u120 120),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1821,(R Z7072 u28 28),Z1821,Z1821⟩,Z2897,Z4696⟩⟩,⟨⟨⟨Z163,(R (R (R Z4873 u76 76) u107 107) u120 120),Z163,Z163⟩,⟨(R u84 Z1008 84),Z5698,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2036,(R (R Z7451 u28 28) u116 116),Z2036,Z2036⟩,Z3505⟩,⟨⟨(R u7 Z344 7),(R Z5249 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5836 u120 120) u127 127),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2336,(R Z7721 u116 116),Z2336,Z2336⟩,(R Z4115 u124 124)⟩,⟨⟨Z555,(R Z5406 u124 124),Z555,Z555⟩,⟨(R u31 Z1574 31),Z6873,(R u31 Z1574 31),(R u31 Z1574 31)⟩,Z2659,(R (R Z4436 u96 96) u107 107)⟩,⟨⟨(R Z782 u48 48),(R Z5515 u96 96),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1837,(R Z7147 u98 98),Z1837,Z1837⟩,(R u121 Z2962 121),(R (R Z4749 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4800 u76 76) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z873,(R (R Z5584 u120 120) u124 124),Z873,Z873⟩,⟨Z1905,(R Z7251 u28 28),Z1905,Z1905⟩,(R u31 Z3231 31)⟩,⟨⟨Z269,Z4944,Z269,Z269⟩,⟨Z1062,(R Z5744 u120 120),Z1062,Z1062⟩,⟨(R u121 Z2119 121),Z7516,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3642⟩,⟨⟨(R u65 Z422 65),(R (R Z5312 u124 124) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6738 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u112 Z2498 112),(R Z7763 u28 28),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z4284⟩,⟨⟨Z646,(R Z5437 u96 96),Z646,Z646⟩,⟨Z1724,Z6940,Z1724,Z1724⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4544 u120 120)⟩⟩,⟨⟨⟨Z35,(R (R Z4828 u76 76) u96 96),Z35,Z35⟩,⟨(R u84 Z904 84),(R Z5626 u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z7285 u116 116),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,Z3373⟩,⟨⟨(R u7 Z305 7),Z5006,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1105,(R Z5780 u120 120),Z1105,Z1105⟩,⟨Z2196,Z7612,Z2196,Z2196⟩,(R (R Z4000 u76 76) u96 96)⟩,⟨⟨Z472,Z5353,Z472,Z472⟩,⟨Z1377,Z6787,Z1377,Z1377⟩,⟨(R u121 Z2548 121),(R Z7825 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4334 u107 107)⟩,⟨⟨(R Z700 u110 110),Z5465,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1788,(R Z7012 u98 98),Z1788,Z1788⟩,Z2833,(R (R Z4619 u107 107) u127 127)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4857 u76 76) u124 124),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u84 Z948 84),(R Z5674 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2010 71),(R Z7386 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3446⟩,⟨⟨(R u71 Z332 71),Z5208,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R (R Z5810 u107 107) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2258,Z7675,Z2258,Z2258⟩,(R (R Z4043 u76 76) u124 124)⟩,⟨⟨Z515,(R Z5380 u124 124),Z515,Z515⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z6857 u98 98),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,(R (R (R Z2611 u98 98) u118 118) u122 122),Z4404⟩,⟨⟨(R u71 Z740 71),(R Z5496 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1825,Z7089,Z1825,Z1825⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z4715 u124 124)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4880 u76 76) u120 120),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5702 u120 120),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z2054 u48 48),(R (R Z7466 u98 98) u116 116),(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3521⟩,⟨⟨(R u71 Z364 71),(R Z5257 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1244 57),(R Z5856 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7732 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R Z4204 u96 96)⟩,⟨⟨Z564,(R Z5411 u127 127),Z564,Z564⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6878,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2663 u116 116),(R Z4452 u96 96)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5530 u124 124),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1851,Z7160,Z1851,Z1851⟩,(R u57 Z3019 57),(R (R Z4775 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4805 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z885 u20 20),(R (R Z5589 u96 96) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1919,(R (R Z7255 u28 28) u116 116),Z1919,Z1919⟩,Z3319⟩,⟨⟨Z288,Z4960,Z288,Z288⟩,⟨Z1072,(R (R Z5752 u124 124) u127 127),Z1072,Z1072⟩,⟨Z2136,(R Z7540 u98 98),Z2136,Z2136⟩,Z3696⟩,⟨⟨(R u65 Z431 65),Z5322,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1317,Z6751,Z1317,Z1317⟩,⟨Z2507,(R Z7798 u98 98),Z2507,Z2507⟩,(R Z4301 u120 120)⟩,⟨⟨Z653,Z5444,Z653,Z653⟩,⟨Z1738,Z6965,Z1738,Z1738⟩,Z2758,Z4568⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4836 u76 76) u96 96) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z908,(R (R Z5641 u96 96) u124 124),Z908,Z908⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z7297 u28 28),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,Z3385⟩,⟨⟨(R u71 Z319 71),(R Z5019 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5786 u120 120) u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2212 u171 171),(R Z7621 u116 116),(R Z2212 u171 171),(R Z2212 u171 171)⟩,(R Z4010 u76 76)⟩,⟨⟨Z484,(R Z5361 u124 124),Z484,Z484⟩,⟨Z1391,Z6800,Z1391,Z1391⟩,⟨Z2560,(R Z7832 u116 116),Z2560,Z2560⟩,Z4356⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5471 u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1813 u107 107),Z7047,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R Z2872 u120 120) u127 127),(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4863 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R (R Z5678 u107 107) u124 124),Z969,Z969⟩,⟨(R u71 Z2018 71),Z7428,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3471⟩,⟨⟨(R u7 Z336 7),(R Z5220 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1196,(R (R (R Z5815 u107 107) u120 120) u127 127),Z1196,Z1196⟩,⟨Z2295,(R Z7692 u28 28),Z2295,Z2295⟩,Z4068⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5387 u107 107) u120 120),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u31 Z1555 31),(R (R Z6861 u98 98) u116 116),(R u31 Z1555 31),(R u31 Z1555 31)⟩,Z2622,(R Z4415 u124 124)⟩,⟨⟨(R Z754 u95 95),(R Z5501 u124 124),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1829,Z7122,Z1829,Z1829⟩,(R u57 Z2945 57),(R (R Z4726 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4892 u76 76) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R (R Z5706 u120 120) u127 127),Z1023,Z1023⟩,⟨(R u112 Z2061 112),Z7473,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3546⟩,⟨⟨(R u71 Z368 71),(R Z5274 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1265 121),(R (R Z5861 u120 120) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2415,(R (R (R Z7746 u28 28) u98 98) u116 116),Z2415,Z2415⟩,Z4240⟩,⟨⟨Z620,(R (R Z5417 u124 124) u127 127),Z620,Z620⟩,⟨(R u1 Z1672 1),Z6889,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2668,(R (R Z4462 u96 96) u124 124)⟩,⟨⟨(R u1 Z823 1),(R Z5549 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1867 u98 98) u116 116),Z7189,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,(R u57 Z3029 57),(R Z4784 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4811 u76 76) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z892 84),(R Z5611 u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1924,(R (R Z7270 u98 98) u116 116),Z1924,Z1924⟩,Z3325⟩,⟨⟨Z293,(R Z4966 u96 96),Z293,Z293⟩,⟨Z1077,(R (R Z5758 u107 107) u120 120),Z1077,Z1077⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7587,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3854⟩,⟨⟨Z446,Z5334,Z446,Z446⟩,⟨(R (R Z1337 u94 94) u122 122),Z6758,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u57 Z2518 57),(R Z7804 u98 98),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4306 u124 124)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5452 u124 124),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1770,(R Z6980 u116 116),Z1770,Z1770⟩,(R (R Z2769 u118 118) u125 125),(R Z4586 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4843 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z932,(R (R Z5648 u96 96) u124 124),Z932,Z932⟩,⟨(R u7 Z1986 7),Z7337,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3413⟩,⟨⟨(R u71 Z324 71),(R Z5044 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z5794 u107 107) u124 124),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2244,Z7637,Z2244,Z2244⟩,(R Z4020 u76 76)⟩,⟨⟨(R Z488 u76 76),Z5367,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R Z6840 u28 28) u98 98),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨Z2576,Z7845,Z2576,Z2576⟩,(R Z4364 u124 124)⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R (R Z5478 u107 107) u120 120),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R Z1817 u107 107),Z7056,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R Z2876 u120 120) u127 127),Z4680⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4867 u76 76) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1001 84),Z5694,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2023 71),(R Z7447 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3498⟩,⟨⟨(R u7 Z340 7),(R Z5234 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u20 20),(R Z5827 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7712,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z4100⟩,⟨⟨Z548,(R Z5395 u124 124),Z548,Z548⟩,⟨(R u31 Z1562 31),(R Z6867 u116 116),(R u31 Z1562 31),(R u31 Z1562 31)⟩,Z2651,(R Z4422 u96 96)⟩,⟨⟨Z772,(R (R Z5507 u120 120) u127 127),Z772,Z772⟩,⟨Z1833,(R Z7133 u28 28),Z1833,Z1833⟩,(R u121 Z2955 121),(R (R Z4730 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4896 u76 76) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1047,(R Z5715 u124 124),Z1047,Z1047⟩,⟨(R Z2079 u120 120),(R Z7477 u116 116),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3559⟩,⟨⟨Z387,(R (R Z5284 u107 107) u127 127),Z387,Z387⟩,⟨(R u121 Z1274 121),(R (R Z5867 u120 120) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z7752 u28 28) u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,(R Z4248 u124 124)⟩,⟨⟨Z628,Z5423,Z628,Z628⟩,⟨(R u65 Z1701 65),(R Z6909 u98 98),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2674,(R (R Z4468 u96 96) u127 127)⟩,⟨⟨(R u65 Z843 65),(R (R Z5557 u107 107) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z7200 u116 116),Z1871,Z1871⟩,(R u57 Z3033 57),(R Z4791 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4797 u76 76) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R Z5579 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1900,(R Z7225 u116 116),Z1900,Z1900⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z265,(R (R (R Z4903 u76 76) u124 124) u127 127),Z265,Z265⟩,⟨Z1056,(R Z5740 u120 120),Z1056,Z1056⟩,⟨(R u57 Z2100 57),Z7506,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3613⟩,⟨⟨(R u65 Z415 65),(R Z5308 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R Z6723 u98 98),Z1288,Z1288⟩,⟨(R u112 Z2489 112),(R Z7758 u28 28),(R u112 Z2489 112),(R u112 Z2489 112)⟩,(R Z4264 u96 96)⟩,⟨⟨Z637,(R Z5433 u96 96),Z637,Z637⟩,⟨Z1717,(R Z6922 u28 28),Z1717,Z1717⟩,(R Z2690 u20 20),(R Z4508 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4823 u76 76) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z901 84),(R (R (R Z5622 u96 96) u107 107) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7280,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z3353⟩,⟨⟨Z298,(R (R Z4990 u96 96) u127 127),Z298,Z298⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5776 u120 120),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z7595 u28 28) u116 116),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R Z3984 u76 76)⟩,⟨⟨Z459,(R Z5346 u96 96),Z459,Z459⟩,⟨(R u31 Z1358 31),(R Z6783 u28 28),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u121 Z2542 121),(R (R Z7817 u98 98) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4319 u96 96)⟩,⟨⟨Z680,(R Z5462 u124 124),Z680,Z680⟩,⟨Z1779,(R Z6995 u28 28),Z1779,Z1779⟩,Z2827,(R (R Z4614 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4848 u76 76) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,(R Z5663 u107 107),Z943,Z943⟩,⟨(R u7 Z1997 7),Z7383,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3441⟩,⟨⟨(R u71 Z329 71),(R (R Z5054 u120 120) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R (R Z5806 u107 107) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2252,Z7667,Z2252,Z2252⟩,(R (R Z4038 u76 76) u120 120)⟩,⟨⟨Z493,Z5376,Z493,Z493⟩,⟨Z1490,(R Z6845 u28 28),Z1490,Z1490⟩,(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),Z4384⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z5486 u124 124),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1822,Z7076,Z1822,Z1822⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4874 u76 76) u107 107) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1010 84),(R Z5699 u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2042,(R Z7461 u98 98),Z2042,Z2042⟩,Z3506⟩,⟨⟨(R u71 Z361 71),Z5250,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R (R Z5837 u124 124) u127 127),Z1235,Z1235⟩,⟨(R (R Z2342 u110 110) u125 125),Z7723,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R Z4116 u124 124)⟩,⟨⟨Z557,(R Z5407 u127 127),Z557,Z557⟩,⟨(R u31 Z1577 31),Z6874,(R u31 Z1577 31),(R u31 Z1577 31)⟩,(R Z2660 u116 116),(R Z4440 u96 96)⟩,⟨⟨(R Z783 u48 48),(R Z5516 u96 96),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1838,Z7152,Z1838,Z1838⟩,(R u121 Z2963 121),(R Z4772 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4801 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z881,(R (R Z5585 u120 120) u127 127),Z881,Z881⟩,⟨Z1909,(R Z7252 u28 28),Z1909,Z1909⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z270,(R Z4950 u124 124),Z270,Z270⟩,⟨Z1064,(R Z5745 u124 124),Z1064,Z1064⟩,⟨(R u121 Z2126 121),Z7518,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3645⟩,⟨⟨(R u65 Z424 65),Z5315,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6742,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u128 (R u112 Z2499 112) 128),(R (R Z7764 u28 28) u116 116),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,Z4292⟩,⟨⟨Z647,(R Z5438 u96 96),Z647,Z647⟩,⟨Z1726,Z6953,Z1726,Z1726⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4548 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4829 u76 76) u96 96) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z905 84),(R (R Z5629 u96 96) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z7288 u116 116),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,Z3378⟩,⟨⟨(R u7 Z306 7),(R Z5009 u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,(R Z5781 u124 124),Z1114,Z1114⟩,⟨Z2198,Z7618,Z2198,Z2198⟩,(R Z4002 u76 76)⟩,⟨⟨Z473,(R Z5354 u107 107),Z473,Z473⟩,⟨(R Z1388 u95 95),Z6788,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u121 Z2550 121),Z7827,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4345⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5467,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1794,Z7022,Z1794,Z1794⟩,Z2836,(R (R Z4620 u107 107) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z4859 u76 76) u107 107),Z88,Z88⟩,⟨(R u84 Z950 84),(R Z5675 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2012 71),Z7405,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3447⟩,⟨⟨(R u71 Z333 71),(R Z5209 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),(R (R Z5812 u107 107) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2262,(R Z7676 u116 116),Z2262,Z2262⟩,(R (R Z4044 u76 76) u124 124)⟩,⟨⟨Z519,(R Z5381 u127 127),Z519,Z519⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6858 u98 98),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),Z4408⟩,⟨⟨(R u71 Z742 71),(R Z5497 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1826,Z7101,Z1826,Z1826⟩,(R u57 Z2939 57),(R Z4716 u124 124)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4881 u76 76) u124 124),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5703 u124 124),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z2056 u48 48),Z7468,(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3522⟩,⟨⟨(R u71 Z365 71),(R Z5259 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1245 57),(R Z5857 u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2401,(R (R Z7742 u28 28) u98 98),Z2401,Z2401⟩,Z4216⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z5413 u124 124),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1659,(R Z6879 u116 116),Z1659,Z1659⟩,(R Z2664 u116 116),(R Z4456 u96 96)⟩,⟨⟨Z811,(R Z5531 u127 127),Z811,Z811⟩,⟨Z1853,Z7162,Z1853,Z1853⟩,(R u57 Z3020 57),(R (R Z4781 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4807 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z887 u20 20),(R (R Z5596 u96 96) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1920,(R Z7265 u98 98),Z1920,Z1920⟩,Z3321⟩,⟨⟨Z290,(R Z4963 u120 120),Z290,Z290⟩,⟨Z1074,(R Z5755 u107 107),Z1074,Z1074⟩,⟨Z2140,(R Z7566 u116 116),Z2140,Z2140⟩,Z3756⟩,⟨⟨Z436,(R Z5324 u120 120),Z436,Z436⟩,⟨Z1322,(R Z6754 u28 28),Z1322,Z1322⟩,⟨(R u57 Z2509 57),(R Z7799 u98 98),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4303 u120 120)⟩,⟨⟨Z654,(R Z5445 u107 107),Z654,Z654⟩,⟨Z1765,Z6975,Z1765,Z1765⟩,Z2761,(R Z4580 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4837 u76 76) u96 96) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z909,(R (R Z5642 u96 96) u127 127),Z909,Z909⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z7301,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,Z3386⟩,⟨⟨(R u71 Z320 71),(R Z5023 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5787 u120 120) u127 127),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2213 u171 171),Z7622,(R Z2213 u171 171),(R Z2213 u171 171)⟩,(R Z4012 u76 76)⟩,⟨⟨Z485,(R Z5362 u127 127),Z485,Z485⟩,⟨(R Z1392 u95 95),Z6812,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2563,Z7833,Z2563,Z2563⟩,(R Z4359 u120 120)⟩,⟨⟨Z705,(R Z5472 u127 127),Z705,Z705⟩,⟨Z1814,Z7049,Z1814,Z1814⟩,(R (R Z2873 u120 120) u127 127),(R Z4643 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4864 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z997 84),(R (R Z5679 u107 107) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2019 71),Z7438,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3472⟩,⟨⟨(R u7 Z337 7),(R Z5221 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1197,(R (R (R Z5816 u107 107) u124 124) u127 127),Z1197,Z1197⟩,⟨Z2306,(R Z7693 u28 28),Z2306,Z2306⟩,(R Z4072 u96 96)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5388 u107 107) u124 124),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u31 Z1556 31),Z6864,(R u31 Z1556 31),(R u31 Z1556 31)⟩,Z2623,(R Z4416 u124 124)⟩,⟨⟨Z758,(R Z5502 u127 127),Z758,Z758⟩,⟨Z1830,(R Z7130 u28 28),Z1830,Z1830⟩,(R u57 Z2946 57),(R (R Z4727 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4893 u76 76) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,(R (R Z5707 u124 124) u127 127),Z1032,Z1032⟩,⟨(R u112 Z2067 112),Z7474,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3547⟩,⟨⟨(R u71 Z369 71),(R Z5275 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1268 121),(R (R Z5862 u124 124) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2418,(R Z7748 u28 28),Z2418,Z2418⟩,(R Z4244 u120 120)⟩,⟨⟨Z621,(R Z5418 u96 96),Z621,Z621⟩,⟨(R Z1680 u161 161),(R Z6893 u98 98),(R Z1680 u161 161),(R Z1680 u161 161)⟩,Z2669,(R (R Z4463 u96 96) u124 124)⟩,⟨⟨(R u1 Z825 1),(R Z5550 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z7192 u28 28),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,(R u57 Z3030 57),(R Z4787 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4812 u76 76) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z894 84),(R (R Z5614 u96 96) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1925,Z7272,Z1925,Z1925⟩,Z3326⟩,⟨⟨Z294,(R Z4977 u124 124),Z294,Z294⟩,⟨Z1079,(R (R Z5759 u107 107) u124 124),Z1079,Z1079⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7591 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3866⟩,⟨⟨Z452,(R Z5338 u124 124),Z452,Z452⟩,⟨(R Z1338 u122 122),Z6759,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u57 Z2521 57),(R Z7808 u98 98),(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R Z4307 u124 124)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5453 u127 127),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1771,Z6986,Z1771,Z1771⟩,(R (R Z2770 u118 118) u125 125),(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4844 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z935,(R (R (R Z5650 u96 96) u120 120) u124 124),Z935,Z935⟩,⟨(R u7 Z1987 7),Z7347,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3422⟩,⟨⟨(R u71 Z325 71),(R Z5045 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R (R Z5795 u107 107) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2245,Z7639,Z2245,Z2245⟩,(R Z4026 u76 76)⟩,⟨⟨(R Z489 u76 76),(R Z5370 u120 120),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1447,(R Z6841 u28 28),Z1447,Z1447⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7846 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4366 u127 127)⟩,⟨⟨(R u7 Z716 7),(R (R Z5479 u107 107) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,(R Z7058 u28 28),Z1818,Z1818⟩,Z2884,(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4870 u76 76) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1002 84),(R Z5695 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2030,(R Z7448 u28 28),Z2030,Z2030⟩,Z3500⟩,⟨⟨(R u7 Z341 7),(R (R Z5244 u96 96) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1207 u20 20),(R Z5830 u124 124),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7717,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z4104⟩,⟨⟨Z550,(R Z5396 u127 127),Z550,Z550⟩,⟨(R u31 Z1563 31),Z6869,(R u31 Z1563 31),(R u31 Z1563 31)⟩,Z2655,(R Z4428 u96 96)⟩,⟨⟨Z775,(R (R Z5508 u124 124) u127 127),Z775,Z775⟩,⟨Z1834,(R Z7134 u28 28),Z1834,Z1834⟩,(R u121 Z2956 121),(R (R Z4731 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4897 u76 76) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1049,(R (R Z5722 u107 107) u120 120),Z1049,Z1049⟩,⟨Z2083,Z7478,Z2083,Z2083⟩,Z3608⟩,⟨⟨(R u1 Z392 1),(R Z5290 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R (R Z5868 u124 124) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 Z2485 112),(R Z7753 u28 28),(R u112 Z2485 112),(R u112 Z2485 112)⟩,(R Z4251 u127 127)⟩,⟨⟨Z629,Z5425,Z629,Z629⟩,⟨(R u65 Z1703 65),Z6911,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2677,(R Z4478 u107 107)⟩,⟨⟨(R u65 Z845 65),(R (R Z5558 u107 107) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1872,Z7209,Z1872,Z1872⟩,(R u57 Z3034 57),(R Z4793 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25669 ok25669)
