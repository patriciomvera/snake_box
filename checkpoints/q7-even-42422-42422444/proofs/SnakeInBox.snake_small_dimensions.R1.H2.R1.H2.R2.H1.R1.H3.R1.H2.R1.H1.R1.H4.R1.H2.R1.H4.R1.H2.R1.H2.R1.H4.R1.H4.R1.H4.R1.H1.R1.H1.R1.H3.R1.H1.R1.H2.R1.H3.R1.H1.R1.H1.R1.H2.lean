import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s30143 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1106006) (lf 155653) (lf 155653)) (node (lf 10805829783) (lf 15705047104) (lf 10805829783) (lf 10805829783)) (node (lf 1144019871287656622) (lf 7674566185375712411656) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 9076870067985174806694) (lf 936856486981271620) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 614411) (lf 85772107743256) (lf 614411) (lf 614411)) (node (lf 125905692565667) (lf 119859653034048) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 7453178237092054122508) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1108019663920054450)) (node (node (lf 14027202705) (lf 1080947480969527320) (lf 14027202705) (lf 14027202705)) (node (lf 103915460059277) (lf 125358956118102) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966989007) (lf 7305604289999667413014) (lf 14966989007) (lf 14966989007)) (lf 3293455)) (node (node (lf 1677910025) (lf 9150449846254446313516) (lf 1677910025) (lf 1677910025)) (node (lf 103916265447573) (lf 134702523875376) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120770585) (lf 7674737332057157451802) (lf 8120770585) (lf 8120770585)) (lf 3482023))) (node (node (node (lf 1204363) (lf 105562176667712) (lf 1204363) (lf 1204363)) (node (lf 87045020344130017658339344) (lf 131955086458956) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691323553) (lf 8191102041038283653128) (lf 106115691323553) (lf 106115691323553)) (lf 129207784521898)) (node (node (lf 112711552966797) (lf 810731500642664472) (lf 112711552966797) (lf 112711552966797)) (node (lf 10847144912193109417990) (lf 1080980466318344264) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436416009) (lf 7453250294686092181516) (lf 5436416009) (lf 5436416009)) (lf 17249018041)) (node (node (lf 29139004465171) (lf 9150359765465805717532) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449468967) (lf 17047568602) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353743) (lf 828759098526138390) (lf 132506252353743) (lf 132506252353743)) (lf 3244321)) (node (node (lf 828750302635278472) (lf 128657491591212) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015642841239) (lf 5460866824533992112136) (lf 105015642841239) (lf 105015642841239)) (node (lf 140202833862815) (lf 7674701306558673305632) (lf 140202833862815) (lf 140202833862815)) (lf 702645113813434392))) (node (node (node (lf 9463472261) (lf 116557561380948) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454621) (lf 15034171488) (lf 123708011454621) (lf 123708011454621)) (node (lf 5033730115) (lf 7231979435594699227144) (lf 5033730115) (lf 5033730115)) (lf 140203773452463)) (node (node (lf 1433745) (lf 136349643374616) (lf 1433745) (lf 1433745)) (node (lf 1450149) (lf 17047568456) (lf 1450149) (lf 1450149)) (node (lf 8634004080183119200394) (lf 5903633724897170210836) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1153061708313116862)) (node (node (lf 117108257235077) (lf 17046929436) (lf 117108257235077) (lf 117108257235077)) (node (lf 11216124826914795126800) (lf 1103472077786349576) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 981901281160872082) (lf 6125039693076896153626) (lf 981901281160872082) (lf 981901281160872082)) (lf 3424565)) (node (node (lf 18143888236557) (lf 981890283963154484) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288719513) (lf 6493920521460625080328) (lf 106115288719513) (lf 106115288719513)) (node (lf 141302345375905) (lf 7305703377987562766374) (lf 141302345375905) (lf 141302345375905)) (lf 1026906486007955484))) (node (node (node (lf 1122439) (lf 136354072559627) (lf 1122439) (lf 1122439)) (node (lf 15235063971) (lf 16108044400) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 7674512144379207122956) (lf 55531042086981) (lf 55531042086981)) (lf 132507191877809)) (node (node (lf 5435957261) (lf 139648177864728) (lf 5435957261) (lf 5435957261)) (node (lf 1053937981860438154) (lf 1080980466318360660) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912724033677) (lf 828759098391920660) (lf 114912724033677) (lf 114912724033677)) (lf 3227907)) (node (node (lf 84023517546408279848181766) (lf 1117021360918298652) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 132504104607889) (lf 134702523662358) (lf 132504104607889) (lf 132504104607889)) (node (lf 5839167513) (lf 7305676349792728727578) (lf 5839167513) (lf 5839167513)) (lf 3195211)) (node (node (lf 720662262378037388) (lf 1008905279020646452) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953559221) (lf 6051225685288554807304) (lf 12953559221) (lf 12953559221)) (node (lf 23891583044) (lf 7305766430581369323562) (lf 23891583044) (lf 23891583044)) (lf 864790088797028363)))) (node (node (node (node (lf 286739) (lf 1785995) (lf 286739) (lf 286739)) (node (lf 12819095707) (lf 704584) (lf 12819095707) (lf 12819095707)) (node (lf 1144019320927797406) (lf 6493992579054663139336) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 2040039) (lf 936857586492899398) (lf 2040039) (lf 2040039))) (node (node (lf 1663115) (lf 1053928084912439320) (lf 1663115) (lf 1663115)) (node (lf 15369347237) (lf 139650862334016) (lf 15369347237) (lf 15369347237)) (node (lf 126457193447558) (lf 7010483400919983849484) (lf 126457193447558) (lf 126457193447558)) (lf 2007221)) (node (node (lf 1812127763) (lf 1080983767537811480) (lf 1812127763) (lf 1812127763)) (node (lf 103915460010125) (lf 17047437398) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 7010483406417541988374) (lf 16040714443) (lf 16040714443)) (lf 3211543)) (node (node (lf 2214797321) (lf 139649520042028) (lf 2214797321) (lf 2214797321)) (node (lf 9002857885867424759956) (lf 12752191550) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610245001371) (lf 7674593220167616217120) (lf 122610245001371) (lf 122610245001371)) (lf 3408249))) (node (node (node (lf 1597587) (lf 128655745875979) (lf 1597587) (lf 1597587)) (node (lf 87046201075363972785569808) (lf 14631469140) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 106115557171361) (lf 7231916385199915925512) (lf 106115557171361) (lf 106115557171361)) (lf 140203907735787)) (node (node (lf 7527046286980976582794) (lf 8264952076524132401176) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282355879) (lf 123151745466440) (lf 12282355879) (lf 12282355879)) (node (lf 1486230763019452426) (lf 7305703363693911605260) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 2007229)) (node (node (lf 46732801187861) (lf 1053941279320604700) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 139653682036832) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353681) (lf 891813891356016662) (lf 132506252353681) (lf 132506252353681)) (lf 3211559)) (node (node (lf 1270031589404983306) (lf 139653681610796) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 135801968320663) (lf 6051162634893771505672) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008928926708908190) (lf 7674755349754201849888) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 864774700399067160))) (node (node (node (lf 10000375941) (lf 14630838358) (lf 10000375941) (lf 10000375941)) (node (lf 123708011454609) (lf 16644784248) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161584323) (lf 7305793433487435923464) (lf 14161584323) (lf 14161584323)) (lf 9372026984762365821102)) (node (node (lf 1695883) (lf 981890282084106264) (lf 1695883) (lf 1695883)) (node (lf 1450121) (lf 1144030867275546700) (lf 1450121) (lf 1450121)) (node (lf 1679437) (lf 828747003763834900) (lf 1679437) (lf 1679437)) (lf 17249067233)) (node (node (lf 117110136348821) (lf 139648446300188) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030849709) (lf 108860778528776) (lf 132503030849709) (lf 132503030849709)) (node (lf 117112149942421) (lf 7231844337501482516506) (lf 117112149942421) (lf 117112149942421)) (lf 3359031)) (node (node (lf 1279038238836817932) (lf 1008905279020531764) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 136901614297241) (lf 7674512142180183867400) (lf 136901614297241) (lf 136901614297241)) (node (lf 1153045214564843680) (lf 7305793449980110340134) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 11543830572))) (node (node (node (lf 1122313) (lf 139653009899531) (lf 1122313) (lf 1122313)) (node (lf 12013887651) (lf 17047683192) (lf 12013887651) (lf 12013887651)) (node (lf 125908377247941) (lf 6272568601973985820684) (lf 125908377247941) (lf 125908377247941)) (lf 141303419117745)) (node (node (lf 3288604689) (lf 9150503878454858579992) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131685) (lf 128657491918932) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713499443340) (lf 936849887495585812) (lf 112713499443340) (lf 112713499443340)) (lf 3482023)) (node (node (lf 100615985488019) (lf 8412526040109193527340) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148170899) (lf 12349292570) (lf 12148170899) (lf 12148170899)) (node (lf 8120885321) (lf 8781415875692177211418) (lf 8120885321) (lf 8120885321)) (lf 3342681)) (node (node (lf 846764701413179532) (lf 1026940573888315444) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12685058205) (lf 828747002958528520) (lf 12685058205) (lf 12685058205)) (node (lf 15369789637) (lf 909828291610361904) (lf 15369789637) (lf 15369789637)) (lf 119858847449099)))) (node (node (node (node (lf 1106053) (lf 1917067) (lf 1106053) (lf 1106053)) (node (lf 14966841503) (lf 16107044936) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028256) (lf 7453223270889304653832) (lf 175926223028256) (lf 175926223028256)) (node (lf 136355549855972) (lf 1071967774337515594) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 81000833945388945089052676) (lf 774702703623634968) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 99517413499013) (lf 1144040762075037760) (lf 99517413499013) (lf 99517413499013)) (node (lf 4899528773) (lf 7674566187574735667212) (lf 4899528773) (lf 4899528773)) (lf 17114783975)) (node (node (lf 14161191059) (lf 9150593950447406153752) (lf 14161191059) (lf 14161191059)) (node (lf 846771849111306380) (lf 139653009899606) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1712209) (lf 8781370837496880168982) (lf 1712209) (lf 1712209)) (lf 3326231)) (node (node (lf 88520954929289) (lf 981901278542725164) (lf 88520954929289) (lf 88520954929289)) (node (lf 1499191) (lf 134703731900490) (lf 1499191) (lf 1499191)) (node (lf 122060489179290) (lf 855785095008075808) (lf 122060489179290) (lf 122060489179290)) (lf 3539321))) (node (node (node (lf 872488965) (lf 139650862735424) (lf 872488965) (lf 872488965)) (node (lf 106113677910169) (lf 136353669906516) (lf 106113677910169) (lf 106113677910169)) (node (lf 7121298999747529801888) (lf 8191147077034557440008) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 140203907735759)) (node (node (lf 253963) (lf 1144013271599579160) (lf 253963) (lf 253963)) (node (lf 11879637157) (lf 136347495612488) (lf 11879637157) (lf 11879637157)) (node (lf 120410282221763) (lf 936849886958714892) (lf 120410282221763) (lf 120410282221763)) (lf 141304358953151)) (node (node (lf 117108257235091) (lf 112160655638556) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226791) (lf 139654621642872) (lf 12819226791) (lf 12819226791)) (node (lf 8855446076609906966672) (lf 1071957876451164182) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3162411)) (node (node (lf 120407194820755) (lf 116560312827956) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076626847213796245654) (lf 7231754255613330292744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1144036915530023070) (lf 828755800930730020) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 1008889888475185176))) (node (node (node (lf 13221666949) (lf 125353654517846) (lf 13221666949) (lf 13221666949)) (node (lf 8265006124671624773776) (lf 17047486560) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235342531) (lf 7674737322161552801800) (lf 15235342531) (lf 15235342531)) (lf 62129856716849)) (node (node (lf 1433759) (lf 918817891968155672) (lf 1433759) (lf 1433759)) (node (lf 10994466657705893576714) (lf 1080983771027472460) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388872717) (lf 7231844334202947633172) (lf 44535388872717) (lf 44535388872717)) (lf 17249018049)) (node (node (lf 7822230220957885309074) (lf 9150539909450900865052) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879686289) (lf 87970325725196) (lf 11879686289) (lf 11879686289)) (node (lf 134154714382484) (lf 828752501724708890) (lf 134154714382484) (lf 134154714382484)) (lf 3547567)) (node (node (lf 103914654638235) (lf 1144026467618357300) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416622745) (lf 6124994647185017716744) (lf 12416622745) (lf 12416622745)) (node (lf 15369789603) (lf 8781541983078813581350) (lf 15369789603) (lf 15369789603)) (lf 94567060389932))) (node (node (node (lf 9731907717) (lf 131957099913328) (lf 9731907717) (lf 9731907717)) (node (lf 55528894275619) (lf 139650862219328) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026937276964839618) (lf 7305586270103599759372) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 2007251)) (node (node (lf 10805715085) (lf 8412670144302153367576) (lf 10805715085) (lf 10805715085)) (node (lf 1351106279510458404) (lf 1053965472334872660) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449747535) (lf 7674728321559367811092) (lf 7449747535) (lf 7449747535)) (lf 3260681)) (node (node (lf 819742003801809030) (lf 112161729380396) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1482805) (lf 134702523777060) (lf 1482805) (lf 1482805)) (node (lf 8120967253) (lf 882806692369694746) (lf 8120967253) (lf 8120967253)) (lf 3424613)) (node (node (lf 4228128799) (lf 139653681676340) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372719) (lf 7674539163777948139528) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029808136231) (lf 7453376415266868084784) (lf 61029808136231) (lf 61029808136231)) (lf 100064618528822)))) (node (node (node (node (lf 1597573) (lf 16644137080) (lf 1597573) (lf 1597573)) (node (lf 53328528777241) (lf 14631403596) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691421857) (lf 828753600028393480) (lf 106115691421857) (lf 106115691421857)) (node (lf 129207851638955) (lf 7674737351848366751806) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112711552868493) (lf 8264916047727113371672) (lf 112711552868493) (lf 112711552868493)) (node (lf 8412526040113556504708) (lf 119860995194952) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528713) (lf 7305658327697637818380) (lf 4899528713) (lf 4899528713)) (lf 2039929)) (node (node (lf 12013756563) (lf 1144046256948903960) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 128657894621280) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192781) (lf 7305649325995941199894) (lf 62128917192781) (lf 62128917192781)) (lf 3391773)) (node (node (lf 6789122479188201341064) (lf 119858310856748) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015777091751) (lf 114362363281476) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025195727) (lf 936849888300892192) (lf 123710025195727) (lf 123710025195727)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 1026932871938015243) (lf 2483134469) (lf 2483134469)) (node (lf 106113677893785) (lf 15435874390) (lf 106113677893785) (lf 106113677893785)) (node (lf 9445602264933327044768) (lf 909828288926007304) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 131407411994799)) (node (node (lf 81605370723245044590002182) (lf 10201251864) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450151) (lf 1026943867054456904) (lf 1450151) (lf 1450151)) (node (lf 129206509461699) (lf 7674737324360576057356) (lf 129206509461699) (lf 129206509461699)) (lf 140203773386943)) (node (node (lf 86321931657349) (lf 123155772080156) (lf 86321931657349) (lf 86321931657349)) (node (lf 62126769446959) (lf 16443375696) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916739) (lf 7305793441184017317910) (lf 14295916739) (lf 14295916739)) (lf 3178801)) (node (node (lf 981870491076804746) (lf 15704948788) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12416639157) (lf 5682263782215928414216) (lf 12416639157) (lf 12416639157)) (node (lf 53332689952801) (lf 891813892295540772) (lf 53332689952801) (lf 53332689952801)) (lf 139648177471499))) (node (node (node (lf 73735) (lf 17046757462) (lf 73735) (lf 73735)) (node (lf 2885984291) (lf 136354743648356) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 828743704692031500) (lf 1613893) (lf 1613893)) (lf 202317723467824)) (node (node (lf 1187857) (lf 1026904284635660312) (lf 1187857) (lf 1187857)) (node (lf 129204227498147) (lf 119860995211348) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495239061920055308) (lf 828752501322055700) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 9482770504547611443392)) (node (node (lf 1237015) (lf 139648446414876) (lf 1237015) (lf 1237015)) (node (lf 132503030833297) (lf 114358605185036) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641372183) (lf 7305658335394219212826) (lf 52232641372183) (lf 52232641372183)) (lf 3260743)) (node (node (lf 88521223348365) (lf 8412670159695316156468) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711688377) (lf 7305586267904576503816) (lf 16711688377) (lf 16711688377)) (node (lf 15772442819) (lf 909828291207708714) (lf 15772442819) (lf 15772442819)) (lf 1026915282369413164))) (node (node (node (lf 1138699) (lf 1117024658043895920) (lf 1138699) (lf 1138699)) (node (lf 11611185315) (lf 8265096213702441074752) (lf 11611185315) (lf 11611185315)) (node (lf 8412670172895966150788) (lf 6272586616372495335436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2023603)) (node (node (lf 11879456905) (lf 1144030863785885720) (lf 11879456905) (lf 11879456905)) (node (lf 103915728511147) (lf 1117021364676395092) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989319) (lf 5903651740395191353366) (lf 6375989319) (lf 6375989319)) (lf 3244301)) (node (node (lf 13745439023113) (lf 15704883244) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916265447603) (lf 134702523793446) (lf 103916265447603) (lf 103916265447603)) (node (lf 8120868889) (lf 1071957876719599642) (lf 8120868889) (lf 8120868889)) (lf 3285391)) (node (node (lf 6375596059) (lf 116561118134336) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117023) (lf 828750301493461000) (lf 140200686117023) (lf 140200686117023)) (node (lf 16040911047) (lf 891817192172601406) (lf 16040911047) (lf 16040911047)) (lf 1138760))))) (node (node (node (node (node (lf 286725) (lf 1138774) (lf 286725) (lf 286725)) (node (lf 12819112095) (lf 136352327729216) (lf 12819112095) (lf 12819112095)) (node (lf 1144019871287656606) (lf 8191075019440519381000) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16175128805) (lf 999906881764573252) (lf 16175128805) (lf 16175128805))) (node (node (lf 1155211) (lf 7822122132363240767512) (lf 1155211) (lf 1155211)) (node (lf 125906229436579) (lf 1008911876090413120) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 7674539165976971395084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2040053)) (node (node (lf 7674638256168252833928) (lf 1116976278525362200) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103915728511141) (lf 126458467762262) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730831) (lf 7453178242589612261398) (lf 16040730831) (lf 16040730831)) (lf 3195157)) (node (node (lf 18143619751945) (lf 954857684640268332) (lf 18143619751945) (lf 18143619751945)) (node (lf 101716973625493) (lf 1103490772168654896) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900407449786155032) (lf 8191264180520473935898) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 3539313))) (node (node (node (lf 1335435) (lf 1008911876090232843) (lf 1335435) (lf 1335435)) (node (lf 87046200935750735069642768) (lf 136353133035596) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 141300197744817) (lf 6494019600652427411464) (lf 141300197744817) (lf 141300197744817)) (lf 1071985919098699946)) (node (node (lf 6346382602072256233604) (lf 7822230218754297856024) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745419427) (lf 1117009263874179144) (lf 11745419427) (lf 11745419427)) (node (lf 12101424440460528091144) (lf 8191120057635816423436) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 1153058410315284664)) (node (node (lf 29139004497941) (lf 98966515908636) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 139654084640880) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353741) (lf 7305703369191469744150) (lf 132506252353741) (lf 132506252353741)) (lf 3277089)) (node (node (lf 828750302635262088) (lf 9150593961442522431532) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 100617327796375) (lf 5534653800828964536328) (lf 100617327796375) (lf 100617327796375)) (node (lf 140202699612367) (lf 8781505950983259668512) (lf 140202699612367) (lf 140202699612367)) (lf 774702707851493400))) (node (node (node (lf 10000343173) (lf 1008922874092453972) (lf 10000343173) (lf 10000343173)) (node (lf 106113677861009) (lf 15302606948) (lf 106113677861009) (lf 106113677861009)) (node (lf 5033746499) (lf 7305766411889671651336) (lf 5033746499) (lf 5033746499)) (lf 9372026984762366017742)) (node (node (lf 1695889) (lf 17046896664) (lf 1695889) (lf 1695889)) (node (lf 1515685) (lf 139654083772488) (lf 1515685) (lf 1515685)) (node (lf 8634058124478226456714) (lf 828744804740546580) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1148553160883421374)) (node (node (lf 117110136316053) (lf 9150449837458353291292) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124835161333678096) (lf 134702523547656) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1744981) (lf 6272613645666841002010) (lf 1744981) (lf 1744981)) (lf 3473717)) (node (node (lf 15944730714125) (lf 1144019870548492340) (lf 15944730714125) (lf 15944730714125)) (node (lf 136902151184567) (lf 828743704423596040) (lf 136902151184567) (lf 136902151184567)) (node (lf 140752589668560) (lf 891813892429758502) (lf 140752589668560) (lf 140752589668560)) (lf 128653330571292))) (node (node (node (lf 1237127) (lf 17047437323) (lf 1237127) (lf 1237127)) (node (lf 11476983971) (lf 16644915320) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 5903633720499123699724) (lf 117111747289283) (lf 117111747289283)) (lf 17248952529)) (node (node (lf 2214731785) (lf 7822338305145354944536) (lf 2214731785) (lf 2214731785)) (node (lf 1053936882281627786) (lf 1117009263874195540) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114362968260804) (lf 882806691967041556) (lf 114362968260804) (lf 114362968260804)) (lf 3260675)) (node (node (lf 84023517546408279781031942) (lf 98967589650476) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8855301943827497320592) (lf 12349259798) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510272585) (lf 7453250302382673575962) (lf 6510272585) (lf 6510272585)) (lf 3391821)) (node (node (lf 846764701413228692) (lf 1026919677798563892) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953559213) (lf 6125012661583527231496) (lf 12953559213) (lf 12953559213)) (node (lf 23891583012) (lf 7674737340853250474026) (lf 23891583012) (lf 23891583012)) (lf 918833285130780683)))) (node (node (node (node (lf 548883) (lf 15301640203) (lf 548883) (lf 548883)) (node (lf 14966579355) (lf 1785928) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 7010501413119470108680) (lf 1581121) (lf 1581121)) (node (lf 1974501) (lf 999907981276201030) (lf 1974501) (lf 1974501))) (node (node (lf 1155085) (lf 9150287705672744402968) (lf 1155085) (lf 1155085)) (node (lf 12148056197) (lf 139652608032832) (lf 12148056197) (lf 12148056197)) (node (lf 126457663250566) (lf 7231844329804901122060) (lf 126457663250566) (lf 126457663250566)) (lf 17114800375)) (node (node (lf 10134659219) (lf 139652607705112) (lf 10134659219) (lf 10134659219)) (node (lf 846773498580123812) (lf 1026943867054456918) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14966972615) (lf 7305631311597431685142) (lf 14966972615) (lf 14966972615)) (lf 3227927)) (node (node (lf 88520954929301) (lf 981896880496148524) (lf 88520954929301) (lf 88520954929301)) (node (lf 9002839869819446395028) (lf 134703329247300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 120410684874907) (lf 8781397864592202580000) (lf 120410684874907) (lf 120410684874907)) (lf 3424633))) (node (node (node (lf 1597603) (lf 128655746490432) (lf 1597603) (lf 1597603)) (node (lf 88521357631641) (lf 123159530176596) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557105825) (lf 7305703361494888349704) (lf 106115557105825) (lf 106115557105825)) (lf 132507192090831)) (node (node (lf 7527046286980775231620) (lf 8412526029114077249560) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15503581351) (lf 125351037157448) (lf 15503581351) (lf 15503581351)) (node (lf 113813212455107) (lf 882806691430170636) (lf 113813212455107) (lf 113813212455107)) (lf 17181868220)) (node (node (lf 83418980732527781374738436) (lf 9150395794262824747036) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 139653682069604) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670284) (lf 909828289865531414) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3227943)) (node (node (lf 87421711769747) (lf 981884786404933684) (lf 87421711769747) (lf 87421711769747)) (node (lf 7010591510958326464662) (lf 6272523563778688778248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1144037465621479582) (lf 8781559994178788212768) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 83571943997464))) (node (node (node (lf 11074117765) (lf 123154362794070) (lf 11074117765) (lf 11074117765)) (node (lf 7084274890716363292816) (lf 2080986) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 15235326147) (lf 7674728314962298044424) (lf 15235326147) (lf 15235326147)) (lf 9372026984762097385646)) (node (node (lf 1302663) (lf 1053947876122034200) (lf 1302663) (lf 1302663)) (node (lf 1515657) (lf 1008918473160179788) (lf 1515657) (lf 1515657)) (node (lf 44535388921925) (lf 7231817312605183361044) (lf 44535388921925) (lf 44535388921925)) (lf 17249067201)) (node (node (lf 117110136283269) (lf 981901277468983324) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953460911) (lf 1103496267042521096) (lf 12953460911) (lf 12953460911)) (node (lf 134154714497220) (lf 7305631313796454940698) (lf 134154714497220) (lf 134154714497220)) (lf 3350935)) (node (node (lf 1279039888305586188) (lf 1080962874132201524) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953526453) (lf 8781316786604770230280) (lf 12953526453) (lf 12953526453)) (node (lf 140752589553824) (lf 7453376409769309945894) (lf 140752589553824) (lf 140752589553824)) (lf 11543085067))) (node (node (node (lf 9739988966106397196292) (lf 1080989262411497483) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15235113123) (lf 954868679756546112) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289221) (lf 6493929530858903093260) (lf 117111747289221) (lf 117111747289221)) (lf 1153054011731607728)) (node (node (lf 5436088337) (lf 954846689658306584) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131661) (lf 1080983771564343380) (lf 26941055131661) (lf 26941055131661)) (node (lf 114362968211596) (lf 1071957876316946452) (lf 114362968211596) (lf 114362968211596)) (lf 3178761)) (node (node (lf 6715326495144419672198) (lf 9150395803058917769260) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388643) (lf 134702523744288) (lf 12282388643) (lf 12282388643)) (node (lf 5839069209) (lf 828759098794573850) (lf 5839069209) (lf 5839069209)) (lf 3318163)) (node (node (lf 1302559) (lf 1080983769416859700) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 7010456377123196321800) (lf 12684992669) (lf 12684992669)) (node (lf 15369543845) (lf 936849889374634032) (lf 15369543845) (lf 15369543845)) (lf 119858848161844)))) (node (node (node (node (lf 1138821) (lf 16107044875) (lf 1138821) (lf 1138821)) (node (lf 8191210140627843104918) (lf 16643981384) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926222913568) (lf 7674584199774221926408) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407411962059) (lf 1071971072872398928) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 81000834017446539126980612) (lf 7822194189957278826520) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125906229502117) (lf 139653681774656) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 8781370831999322030092) (lf 40136939708425) (lf 40136939708425)) (lf 17114783927)) (node (node (lf 10403111059) (lf 1144037460855750680) (lf 10403111059) (lf 10403111059)) (node (lf 846773498580074636) (lf 136355146301526) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 62127843434569) (lf 6272631657866327261206) (lf 62127843434569) (lf 62127843434569)) (lf 3162395)) (node (node (lf 101715631349911) (lf 8265096202707324796972) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638307581975) (lf 13960151120) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410617757850) (lf 882806692772347936) (lf 120410617757850) (lf 120410617757850)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 9060401224) (lf 1409359877) (lf 1409359877)) (node (lf 123705863954585) (lf 17047388244) (lf 123705863954585) (lf 123705863954585)) (node (lf 9445602264933595545776) (lf 855785093397463048) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 140203907735727)) (node (node (lf 385035) (lf 1144014371111223320) (lf 385035) (lf 385035)) (node (lf 12416508069) (lf 17046356040) (lf 12416508069) (lf 12416508069)) (node (lf 129206375243971) (lf 7305766414088694906892) (lf 129206375243971) (lf 129206375243971)) (lf 140204310388959)) (node (node (lf 99516339626131) (lf 116558702215196) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452263) (lf 16442785800) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069898670224) (lf 7305766419586253045782) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3244331)) (node (node (lf 711654513434574986) (lf 14631206964) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 9076653869361651826838) (lf 7305541231908302716936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 7305676355290286866468) (lf 1843297) (lf 1843297)) (lf 1080947482513244184))) (node (node (node (lf 13221798021) (lf 126452897726550) (lf 13221798021) (lf 13221798021)) (node (lf 8265006124671624741008) (lf 126459138850916) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14161633475) (lf 8191246156226359771144) (lf 14161633475) (lf 14161633475)) (lf 202317723713616)) (node (node (lf 1695903) (lf 954846689523990552) (lf 1695903) (lf 1695903)) (node (lf 1342097980609806346) (lf 1117012568046501964) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1495239061920104516) (lf 7305631310497920057364) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 17248952545)) (node (node (lf 7822230218758660702340) (lf 1144030864054321180) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16174686381) (lf 134702523580428) (lf 16174686381) (lf 16174686381)) (node (lf 6376054855) (lf 7305649328194964455450) (lf 6376054855) (lf 6376054855)) (lf 3162439)) (node (node (lf 86322065875085) (lf 954862082821095476) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622837) (lf 6493929528659879837704) (lf 16711622837) (lf 16711622837)) (node (lf 15772475619) (lf 828759099868315690) (lf 15772475619) (lf 15772475619)) (lf 119858311290924))) (node (node (node (lf 10268778629) (lf 131957099724811) (lf 10268778629) (lf 10268778629)) (node (lf 55528894341157) (lf 9150503900445091135552) (lf 55528894341157) (lf 55528894341157)) (node (lf 954875284410613892) (lf 7453160222693544607756) (lf 954875284410613892) (lf 954875284410613892)) (lf 2007219)) (node (node (lf 11879456909) (lf 1053958871238475800) (lf 11879456909) (lf 11879456909)) (node (lf 1351106279510458380) (lf 9150593983432754987092) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5302214727) (lf 7674737328758622568468) (lf 5302214727) (lf 5302214727)) (lf 3293449)) (node (node (lf 819742003734659206) (lf 116559775957036) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 20669964324) (lf 1103490771363348516) (lf 20669964324) (lf 20669964324)) (node (lf 6510256153) (lf 891813891624452122) (lf 6510256153) (lf 6510256153)) (lf 3457381)) (node (node (lf 6375612447) (lf 17047142454) (lf 6375612447) (lf 6375612447)) (node (lf 106115691372703) (lf 6051252706886319079432) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040911075) (lf 7674737344151785357360) (lf 16040911075) (lf 16040911075)) (lf 12886007872)))) (node (node (node (node (lf 1204359) (lf 2080779) (lf 1204359) (lf 1204359)) (node (lf 53330676293661) (lf 123158993305676) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691389105) (lf 7231871349203642138632) (lf 106115691389105) (lf 106115691389105)) (node (lf 130857656139978) (lf 8191246185913173721150) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 95118293049477) (lf 9150359763266782461976) (lf 95118293049477) (lf 95118293049477)) (node (lf 30239724199971) (lf 1008922871206674504) (lf 30239724199971) (lf 30239724199971)) (node (lf 5436416069) (lf 7453232280287582666764) (lf 5436416069) (lf 5436416069)) (lf 3080313)) (node (node (lf 14161240211) (lf 6641602571436743295004) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 1080987070501879904) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192777) (lf 7305658333195195957270) (lf 62128917192777) (lf 62128917192777)) (lf 3440925)) (node (node (lf 720660063086346376) (lf 1008900880974135340) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015777091735) (lf 1103496271203270726) (lf 105015777091735) (lf 105015777091735)) (node (lf 140202833862875) (lf 1071957877122252832) (lf 140202833862875) (lf 140202833862875)) (lf 94567060045835))) (node (node (node (lf 4630618117) (lf 1026932874555457612) (lf 4630618117) (lf 4630618117)) (node (lf 123705863938201) (lf 1917014) (lf 123705863938201) (lf 123705863938201)) (node (lf 9445602263833815416992) (lf 936849886690279432) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 140203773485263)) (node (node (lf 1187979) (lf 14630977560) (lf 1187979) (lf 1187979)) (node (lf 1515687) (lf 1117015860944044104) (lf 1515687) (lf 1515687)) (node (lf 129207314800843) (lf 7674755338759085572108) (lf 129207314800843) (lf 129207314800843)) (lf 1153061708850118878)) (node (node (lf 99516339658901) (lf 126454307012636) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446957) (lf 1103463281693196296) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 7453376400973216923670) (lf 14295916691) (lf 14295916691)) (lf 3211569)) (node (node (lf 981871590588432522) (lf 131953475846196) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 101717107974297) (lf 5903624711100845686792) (lf 101717107974297) (lf 101717107974297)) (node (lf 141302345490641) (lf 936849888569327652) (lf 141302345490641) (lf 141302345490641)) (lf 10469212171))) (node (node (node (lf 188423) (lf 17046355979) (lf 188423) (lf 188423)) (node (lf 2886000675) (lf 17047519332) (lf 2886000675) (lf 2886000675)) (node (lf 55530236715075) (lf 7231790286609372577804) (lf 55530236715075) (lf 55530236715075)) (lf 17248952559)) (node (node (lf 1140957193) (lf 128653061586968) (lf 1140957193) (lf 1140957193)) (node (lf 129204361715875) (lf 1008922871206690900) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912724082885) (lf 7305658332095684329492) (lf 114912724082885) (lf 114912724082885)) (lf 3162371)) (node (node (lf 47832447000599) (lf 1026940572277702684) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460881) (lf 87970862596116) (lf 12953460881) (lf 12953460881)) (node (lf 6510272597) (lf 6494019610548032061466) (lf 6510272597) (lf 6510272597)) (lf 3293511)) (node (node (lf 103914654638229) (lf 1053958873117524020) (lf 103914654638229) (lf 103914654638229)) (node (lf 136902151184537) (lf 7674521149379438624776) (lf 136902151184537) (lf 136902151184537)) (node (lf 15772442787) (lf 936849888971980842) (lf 15772442787) (lf 15772442787)) (lf 1116987274648551468))) (node (node (node (lf 106507) (lf 139654083772427) (lf 106507) (lf 106507)) (node (lf 12148056227) (lf 1053958873922830400) (lf 12148056227) (lf 12148056227)) (node (lf 1026937276964839556) (lf 828747003226963980) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1859795)) (node (node (lf 14026940553) (lf 1008889885857857560) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292621) (lf 139653681938516) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 6272586621870053474326) (lf 7449731143) (lf 7449731143)) (lf 3162383)) (node (node (lf 1677910037) (lf 136350985551916) (lf 1677910037) (lf 1677910037)) (node (lf 101716973740181) (lf 12349390886) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120967241) (lf 7453340374375221149722) (lf 8120967241) (lf 8120967241)) (lf 3408241)) (node (node (lf 4228112407) (lf 12885606464) (lf 4228112407) (lf 4228112407)) (node (lf 140200551833775) (lf 7010483398720960593928) (lf 140200551833775) (lf 140200551833775)) (node (lf 16040911015) (lf 909831590682116158) (lf 16040911015) (lf 16040911015)) (lf 13690830859))))) (node (node (node (node (node (lf 548869) (lf 1785863) (lf 548869) (lf 548869)) (node (lf 14966595743) (lf 13690830920) (lf 14966595743) (lf 14966595743)) (node (lf 1144019871287591070) (lf 6125057697579801018376) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1892581) (lf 1071964475802632260) (lf 1892581) (lf 1892581))) (node (node (lf 1269899) (lf 981870490874511384) (lf 1269899) (lf 1269899)) (node (lf 12148121765) (lf 128655746056256) (lf 12148121765) (lf 12148121765)) (node (lf 113263053914246) (lf 6125039685380314759180) (lf 113263053914246) (lf 113263053914246)) (lf 2007269)) (node (node (lf 1543675923) (lf 139648177979416) (lf 1543675923) (lf 1543675923)) (node (lf 97318390243469) (lf 15705260118) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 6493974572352735019030) (lf 13893198023) (lf 13893198023)) (lf 3227925)) (node (node (lf 2214797333) (lf 94563771940908) (lf 2214797333) (lf 2214797333)) (node (lf 103915996881045) (lf 114361021104176) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610245066955) (lf 828753601639006240) (lf 122610245066955) (lf 122610245066955)) (lf 3252619))) (node (node (node (lf 1597579) (lf 1026926274868150283) (lf 1597579) (lf 1597579)) (node (lf 87046201075363972919820312) (lf 17047322700) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 141300197744801) (lf 828759097586614280) (lf 141300197744801) (lf 141300197744801)) (lf 1957999)) (node (node (lf 7526974222789667537028) (lf 810731501582188568) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282290339) (lf 139652204494920) (lf 12282290339) (lf 12282290339)) (node (lf 1663051) (lf 8781415867995595816972) (lf 1663051) (lf 1663051)) (lf 2105589)) (node (node (lf 46731190542357) (lf 981883685282676764) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 139654621511800) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556881) (lf 855785094336987158) (lf 123709085556881) (lf 123709085556881)) (lf 3195173)) (node (node (lf 10404098780955983101962) (lf 1144037462197927980) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015642742935) (lf 5682227753418909384712) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202699612319) (lf 7305793446681575456800) (lf 140202699612319) (lf 140202699612319)) (lf 10200743947))) (node (node (node (lf 11074084997) (lf 1080980467862077524) (lf 11074084997) (lf 11074084997)) (node (lf 123705863905425) (lf 1917146) (lf 123705863905425) (lf 123705863905425)) (node (lf 13356277955) (lf 7674701293364533772296) (lf 13356277955) (lf 13356277955)) (lf 9372026984762366017710)) (node (node (lf 1302667) (lf 7822284261949826400280) (lf 1302667) (lf 1302667)) (node (lf 1351817) (lf 8265096220299510841420) (lf 1351817) (lf 1351817)) (node (lf 8634058123378647646346) (lf 7305586274501646270484) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 17249067257)) (node (node (lf 99516339626117) (lf 1144019868937879580) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702701) (lf 1103489669972656136) (lf 11879702701) (lf 11879702701)) (node (lf 5704818709) (lf 828750302701420570) (lf 5704818709) (lf 5704818709)) (lf 3506485)) (node (node (lf 18143888187405) (lf 918833285130944564) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416639129) (lf 7231790284410349322248) (lf 12416639129) (lf 12416639129)) (node (lf 123709957996704) (lf 909828290939273254) (lf 123709957996704) (lf 123709957996704)) (lf 139648446849052))) (node (node (node (lf 1368199) (lf 1080987063388209163) (lf 1368199) (lf 1368199)) (node (lf 12013854883) (lf 2081002) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 6051207673089068548108) (lf 125907840311491) (lf 125907840311491)) (lf 17248952497)) (node (node (lf 3288473609) (lf 8265060162915189489688) (lf 3288473609) (lf 3288473609)) (node (lf 1053937981793255562) (lf 139652204511316) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 936861435992506508) (lf 891813891221798932) (lf 936861435992506508) (lf 936861435992506508)) (lf 3293443)) (node (node (lf 100615582834835) (lf 7822230229749414133804) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282405043) (lf 1103490770423824406) (lf 12282405043) (lf 12282405043)) (node (lf 8120967255) (lf 7674611231267590848538) (lf 8120967255) (lf 8120967255)) (lf 3490125)) (node (node (lf 846764701413228684) (lf 1080962874132316212) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953559197) (lf 6272586614173472079880) (lf 12953559197) (lf 12953559197)) (node (lf 195719848296484) (lf 882806693846089776) (lf 195719848296484) (lf 195719848296484)) (lf 918833289358835764)))) (node (node (node (node (lf 548899) (lf 15435874315) (lf 548899) (lf 548899)) (node (lf 12819095703) (lf 15033172040) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 7231862342004387381256) (lf 35738356162593) (lf 35738356162593)) (node (lf 2040037) (lf 1071965575314260038) (lf 2040037) (lf 2040037))) (node (node (lf 42334217805837) (lf 1144000077459849240) (lf 42334217805837) (lf 42334217805837)) (node (lf 15369412773) (lf 9150593972437638709312) (lf 15369412773) (lf 15369412773)) (node (lf 1035941177349128326) (lf 7305631306099873546252) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16712130791)) (node (node (lf 10403094675) (lf 8412724187497681911832) (lf 10403094675) (lf 10403094675)) (node (lf 792728653582860428) (lf 128657893621846) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 7453205264187376533526) (lf 16040714439) (lf 16040714439)) (lf 3277079)) (node (node (lf 84122774184073) (lf 9150503889449974857772) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002857884217955877012) (lf 134703463465030) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122060489244874) (lf 828755800662294560) (lf 122060489244874) (lf 122060489244874)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 1080969472745799744) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677910173) (lf 125358553464916) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197695649) (lf 7453277314084833198088) (lf 141300197695649) (lf 141300197695649)) (lf 132507192090799)) (node (node (lf 139275) (lf 1053941279052169240) (lf 139275) (lf 139275)) (node (lf 15503646887) (lf 15704178760) (lf 15503646887) (lf 15503646887)) (node (lf 120410416455883) (lf 891813890684928012) (lf 120410416455883) (lf 120410416455883)) (lf 141304358953199)) (node (node (lf 86321931657363) (lf 1144013271868014620) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 1144046262049177700) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322190992) (lf 936849887629803542) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3260711)) (node (node (lf 120407194837147) (lf 12080185396) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925158) (lf 6493884492663606050824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9371954918371161129118) (lf 8781587015776552484896) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 954846692946640920))) (node (node (node (lf 13221601413) (lf 123151745466379) (lf 13221601413) (lf 13221601413)) (node (lf 8264866511433774596240) (lf 15705309280) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 13624729795) (lf 8191237149027105013768) (lf 13624729795) (lf 13624729795)) (lf 9372022478413690945710)) (node (node (lf 1433735) (lf 9150449835259330035736) (lf 1433735) (lf 1433735)) (node (lf 828759099600830600) (lf 1117004865827684428) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921869) (lf 7305604288900155785236) (lf 44535388921869) (lf 44535388921869)) (lf 17249018097)) (node (node (lf 6641530511650192507012) (lf 8412670146501176623132) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16174686383) (lf 1103503963624030216) (lf 16174686383) (lf 16174686383)) (node (lf 134154714497172) (lf 7453205266386399789082) (lf 134154714497172) (lf 134154714497172)) (lf 3408193)) (node (node (lf 88521223397525) (lf 139650056912948) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115288703129) (lf 5903633718300100444168) (lf 106115288703129) (lf 106115288703129)) (node (lf 15772459235) (lf 7674737338654227218470) (lf 15772459235) (lf 15772459235)) (lf 864785690750451723))) (node (node (node (lf 9740205138888510980100) (lf 1080989264223535204) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8338730055520019054755) (lf 105558888218688) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311429) (lf 828744804203675660) (lf 125907840311429) (lf 125907840311429)) (lf 2023669)) (node (node (lf 5436219409) (lf 981901277200547864) (lf 5436219409) (lf 5436219409)) (node (lf 24741897609229) (lf 139652608196692) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 7305793440084505690132) (lf 1695823) (lf 1695823)) (lf 3211529)) (node (node (lf 711652314142883974) (lf 1144013272941756460) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12282388627) (lf 12349341728) (lf 12282388627) (lf 12282388627)) (node (lf 8120885273) (lf 7305703371390492999706) (lf 8120885273) (lf 8120885273)) (lf 3514795)) (node (node (lf 2214846491) (lf 8486529193584326639668) (lf 2214846491) (lf 2214846491)) (node (lf 864795044384964764) (lf 7231817306008113594376) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1099004218327990436) (lf 7305766433879904206896) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 139650056749067)))) (node (node (node (node (lf 1204357) (lf 16644104312) (lf 1204357) (lf 1204357)) (node (lf 1318945) (lf 2080840) (lf 1318945) (lf 1318945)) (node (lf 106115691421881) (lf 6272640657369000624136) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407411962027) (lf 1071978769453793374) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 95118293082253) (lf 774702704563159064) (lf 95118293082253) (lf 95118293082253)) (node (lf 125905692565637) (lf 119860458258504) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436416071) (lf 7305649320498383061004) (lf 5436416071) (lf 5436416071)) (lf 16577781943)) (node (node (lf 12013723795) (lf 1144039659879039000) (lf 12013723795) (lf 12013723795)) (node (lf 3288719403) (lf 17047568470) (lf 3288719403) (lf 3288719403)) (node (lf 53331750395977) (lf 6493992586751244533782) (lf 53331750395977) (lf 53331750395977)) (lf 3195163)) (node (node (lf 88520954912905) (lf 9150539918246993887276) (lf 88520954912905) (lf 88520954912905)) (node (lf 170428463505446) (lf 134706147819630) (lf 170428463505446) (lf 170428463505446)) (node (lf 999919527894007962) (lf 891813892027105312) (lf 999919527894007962) (lf 999919527894007962)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 123154362794056) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454623) (lf 1785942) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933595545760) (lf 882806691161735176) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 140203773485287)) (node (node (lf 385055) (lf 10201137176) (lf 385055) (lf 385055)) (node (lf 1368229) (lf 131956025983048) (lf 1368229) (lf 1368229)) (node (lf 129207314784459) (lf 7305793435686459179020) (lf 129207314784459) (lf 129207314784459)) (lf 140204310388927)) (node (node (lf 117108525670547) (lf 10469687324) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040583343) (lf 2007224) (lf 16040583343) (lf 16040583343)) (node (lf 1080987069898653840) (lf 7453340372176197894166) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3260715)) (node (node (lf 8043492070650799079562) (lf 123157382692916) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653868811560468630) (lf 7453115184498247565320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338129) (lf 7305703376888051138596) (lf 6510338129) (lf 6510338129)) (lf 1116976279532273688))) (node (node (node (lf 7231862348606289805445) (lf 131950455947350) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8265006124671490523280) (lf 15705342052) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15235375299) (lf 7674755336560062316552) (lf 15235375299) (lf 15235375299)) (lf 202317723713584)) (node (node (lf 1695919) (lf 83568655663128) (lf 1695919) (lf 1695919)) (node (lf 96218878664867) (lf 9150593979034708475980) (lf 96218878664867) (lf 96218878664867)) (node (lf 1495239061920104460) (lf 6272631656766815633428) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 17248952513)) (node (node (lf 7822230220957683957892) (lf 1008892084881113116) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751766673) (lf 1103490769752735756) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376054807) (lf 7453223280784909303834) (lf 6376054807) (lf 6376054807)) (lf 3211591)) (node (node (lf 103914386186389) (lf 981901279079596084) (lf 103914386186389) (lf 103914386186389)) (node (lf 136901614280857) (lf 828744803935240200) (lf 136901614280857) (lf 136901614280857)) (node (lf 15504007363) (lf 7305703380186586021930) (lf 15504007363) (lf 15504007363)) (lf 1008900880973791243))) (node (node (node (lf 10268844169) (lf 131957099946096) (lf 10268844169) (lf 10268844169)) (node (lf 55528894275589) (lf 954868679890862144) (lf 55528894275589) (lf 55528894275589)) (node (lf 1026932878448541828) (lf 8781325796003048243212) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2023651)) (node (node (lf 14026940557) (lf 8855392002071987912728) (lf 14026940557) (lf 14026940557)) (node (lf 1351104630041640972) (lf 1144037464882282580) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989323) (lf 8191246162823429537812) (lf 6375989323) (lf 6375989323)) (lf 3178765)) (node (node (lf 1253401) (lf 14631141420) (lf 1253401) (lf 1253401)) (node (lf 20669964308) (lf 108862657576996) (lf 20669964308) (lf 20669964308)) (node (lf 8120868937) (lf 909828290133966874) (lf 8120868937) (lf 8120868937)) (lf 3506533)) (node (node (lf 2080595991) (lf 119858981945398) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117047) (lf 6125039683181291503624) (lf 140200686117047) (lf 140200686117047)) (node (lf 15504007335) (lf 8191246178216592326704) (lf 15504007335) (lf 15504007335)) (lf 12885426187)))) (node (node (node (node (lf 1335431) (lf 2080907) (lf 1335431) (lf 1335431)) (node (lf 53330676293657) (lf 125358016593996) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691389089) (lf 7305658325498614562824) (lf 106115691389089) (lf 106115691389089)) (node (lf 130857656139946) (lf 7674737355146901635140) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 112710479093893) (lf 1144008873553002520) (lf 112710479093893) (lf 112710479093893)) (node (lf 10846928735012479320070) (lf 1026937269984591944) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 828755799320117260) (lf 44535120437257) (lf 44535120437257)) (lf 17249018103)) (node (node (lf 7748434236364146507923) (lf 94568469331996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3154468903) (lf 139653010899040) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 6494019608349008805910) (lf 123709085573325) (lf 123709085573325)) (lf 3178785)) (node (node (lf 828750302635278484) (lf 1116987273641639980) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 101717107859607) (lf 114362497499206) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195679) (lf 7305766425083811184672) (lf 123710025195679) (lf 123710025195679)) (lf 105562176487435))) (node (node (node (lf 2483200005) (lf 139651667558411) (lf 2483200005) (lf 2483200005)) (node (lf 106113677893777) (lf 16643981398) (lf 106113677893777) (lf 106113677893777)) (node (lf 1597507) (lf 999900281473581064) (lf 1597507) (lf 1597507)) (lf 140203773485231)) (node (node (lf 1187975) (lf 123155503644696) (lf 1187975) (lf 1187975)) (node (lf 1368201) (lf 139653009899592) (lf 1368201) (lf 1368201)) (node (lf 129207314768067) (lf 8191264172823892541452) (lf 129207314768067) (lf 129207314768067)) (lf 1153061708850118846)) (node (node (lf 117108525703317) (lf 15704752156) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446929) (lf 81372987424776) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698569923) (lf 7674737329858134196246) (lf 14698569923) (lf 14698569923)) (lf 3309873)) (node (node (lf 1286173) (lf 136351522422836) (lf 1286173) (lf 1286173)) (node (lf 136901614297269) (lf 6051198663690790535176) (lf 136901614297269) (lf 136901614297269)) (node (lf 123710025113761) (lf 7305766427282834440228) (lf 123710025113761) (lf 123710025113761)) (lf 10470121500))) (node (node (node (lf 319495) (lf 125358956118027) (lf 319495) (lf 319495)) (node (lf 11476967587) (lf 136354877866086) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 7305577262904345001996) (lf 55530505183301) (lf 55530505183301)) (lf 16175194321)) (node (node (lf 2214731789) (lf 1080947480969412632) (lf 2214731789) (lf 2214731789)) (node (lf 783720904639398026) (lf 1026937269984608340) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082829) (lf 6494019607249497178132) (lf 114912724082829) (lf 114912724082829)) (lf 3187075)) (node (node (lf 84022336846697872777953286) (lf 9150593952646429409308) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174817457) (lf 1103490770289606676) (lf 16174817457) (lf 16174817457)) (node (lf 5839167561) (lf 828755800259641370) (lf 5839167561) (lf 5839167561)) (lf 3457353)) (node (node (lf 103914654638221) (lf 9150539922645040398388) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622809) (lf 8191029983444245594120) (lf 16711622809) (lf 16711622809)) (node (lf 8634112179769926238370) (lf 999900283755282474) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 12080021515))) (node (node (node (lf 221195) (lf 139654620708875) (lf 221195) (lf 221195)) (node (lf 15369281699) (lf 9150539929242110165056) (lf 15369281699) (lf 15369281699)) (node (lf 56629748359235) (lf 7231817308207136849932) (lf 56629748359235) (lf 56629748359235)) (lf 1859763)) (node (node (lf 11879587985) (lf 1026904284635775000) (lf 11879587985) (lf 11879587985)) (node (lf 103915460059301) (lf 1144046260975435860) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448523) (lf 828747003898052630) (lf 14027448523) (lf 14027448523)) (lf 3244303)) (node (node (lf 18143619768329) (lf 17047060524) (lf 18143619768329) (lf 18143619768329)) (node (lf 103915996995733) (lf 134702523826218) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510157849) (lf 7305793443383040573466) (lf 6510157849) (lf 6510157849)) (lf 3441009)) (node (node (lf 6375596055) (lf 14631305280) (lf 6375596055) (lf 6375596055)) (node (lf 140200551833759) (lf 7231844327605877866504) (lf 140200551833759) (lf 140200551833759)) (node (lf 16577781959) (lf 891820490707484740) (lf 16577781959) (lf 16577781959)) (lf 14227767307))))) (node (node (node (node (node (lf 155659) (lf 1785867) (lf 155659) (lf 155659)) (node (lf 10671579287) (lf 14227767368) (lf 10671579287) (lf 10671579287)) (node (lf 9371810785588483047582) (lf 6272631650169745866760) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1974503) (lf 909835988728627270) (lf 1974503) (lf 1974503))) (node (node (lf 1400971) (lf 8412417942723020161048) (lf 1400971) (lf 1400971)) (node (lf 11611185285) (lf 1116998268757917760) (lf 11611185285) (lf 11611185285)) (node (lf 1035941177349128326) (lf 828750301761896460) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2007253)) (node (node (lf 1812111379) (lf 1008926173499752472) (lf 1812111379) (lf 1812111379)) (node (lf 103915728511117) (lf 131956025983062) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 828750302432985110) (lf 14966972619) (lf 14966972619)) (lf 3162391)) (node (node (lf 1677893641) (lf 119858310742060) (lf 1677893641) (lf 1677893641)) (node (lf 9002857885867424759972) (lf 134702926594110) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610245066907) (lf 7010510433512864399392) (lf 122610245066907) (lf 122610245066907)) (lf 3375481))) (node (node (node (lf 1335443) (lf 1026926277485690944) (lf 1335443) (lf 1335443)) (node (lf 87046201075363972919787536) (lf 14227783764) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115557171377) (lf 7010555456314998652936) (lf 106115557171377) (lf 106115557171377)) (lf 132507192090855)) (node (node (lf 7527046280383705464964) (lf 981883685014241304) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15503515811) (lf 14630436936) (lf 15503515811) (lf 15503515811)) (node (lf 12175202411205714526218) (lf 828759097855049740) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2105533)) (node (node (lf 46732801155093) (lf 8412526031313100505116) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 1144039664710877280) (lf 12819243183) (lf 12819243183)) (node (lf 132505178579089) (lf 882806692101259286) (lf 132505178579089) (lf 132505178579089)) (lf 3162407)) (node (node (lf 10404098780955983101962) (lf 9150611975841031946284) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 135802505322647) (lf 5903588682303826657288) (lf 135802505322647) (lf 135802505322647)) (node (lf 1144037465621479630) (lf 7674737335355692335136) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 10201686040))) (node (node (node (lf 13221568645) (lf 1080980466318344203) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454617) (lf 16107913328) (lf 123708011454617) (lf 123708011454617)) (node (lf 13624713411) (lf 8191210127429340741640) (lf 13624713411) (lf 13624713411)) (lf 8855513644349823500462)) (node (node (lf 1433739) (lf 864774697110732824) (lf 1433739) (lf 1433739)) (node (lf 1515697) (lf 9150539935839179931724) (lf 1515697) (lf 1515697)) (node (lf 8634058124478159274122) (lf 7674521155976508391444) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 17249067249)) (node (node (lf 117108525670533) (lf 1116978477548503068) (lf 117108525670533) (lf 117108525670533)) (node (lf 106114751783085) (lf 1103490769484300296) (lf 106114751783085) (lf 106114751783085)) (node (lf 186922681532436) (lf 7010483408616565243930) (lf 186922681532436) (lf 186922681532436)) (lf 3522869)) (node (node (lf 1279039888305635340) (lf 98961818452020) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 16711622839) (lf 7305577260705321746440) (lf 16711622839) (lf 16711622839)) (node (lf 140752589668512) (lf 936849888703545382) (lf 140752589668512) (lf 140752589668512)) (lf 810742499986800684))) (node (node (node (lf 1630343) (lf 1117015861950873696) (lf 1630343) (lf 1630343)) (node (lf 15235080355) (lf 136355548954736) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182403) (lf 6124994649384040972300) (lf 125908377182403) (lf 125908377182403)) (lf 16174948529)) (node (node (lf 5435957257) (lf 8855355973274968883224) (lf 5435957257) (lf 5435957257)) (node (lf 1417261) (lf 1026940576035799124) (lf 1417261) (lf 1417261)) (node (lf 114362968260748) (lf 909828289731313684) (lf 114362968260748) (lf 114362968260748)) (lf 3318163)) (node (node (lf 100615985504407) (lf 981883686356418604) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148170915) (lf 134702523695130) (lf 12148170915) (lf 12148170915)) (node (lf 6510272537) (lf 8191120065332397817882) (lf 6510272537) (lf 6510272537)) (lf 3490133)) (node (node (lf 846763051944411276) (lf 139650057027636) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058221) (lf 6493947543058389352456) (lf 12685058221) (lf 12685058221)) (node (lf 195719848296484) (lf 891813893100847152) (lf 195719848296484) (lf 195719848296484)) (lf 98965106901044)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1916939) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966579351) (lf 1917000) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028272) (lf 7305649318299359805448) (lf 175926223028272) (lf 175926223028272)) (node (lf 2040049) (lf 936859785516154954) (lf 2040049) (lf 2040049))) (node (node (lf 80999653353768227677749252) (lf 6641602569237720039448) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15369281669) (lf 1144037463540105280) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453701) (lf 7453205258689818394636) (lf 44535120453701) (lf 44535120453701)) (lf 16712130743)) (node (node (lf 12013707411) (lf 8855446045267516456984) (lf 12013707411) (lf 12013707411)) (node (lf 846773498580123788) (lf 1117015860944044118) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040845519) (lf 7674566193072293806102) (lf 16040845519) (lf 16040845519)) (lf 3293463)) (node (node (lf 101715094462613) (lf 954857684774584364) (lf 101715094462613) (lf 101715094462613)) (node (lf 9002857885867424645268) (lf 13289062470) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122060489244826) (lf 7305703374689027883040) (lf 122060489244826) (lf 122060489244826)) (lf 3473785))) (node (node (node (lf 1089541) (lf 1116998269764829248) (lf 1089541) (lf 1089541)) (node (lf 123705863954589) (lf 15705210964) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197630113) (lf 7674638242969750470664) (lf 141300197630113) (lf 141300197630113)) (lf 140203907735783)) (node (node (lf 253969) (lf 9150395792063801491480) (lf 253969) (lf 253969)) (node (lf 8486322024707295297670) (lf 131948912230472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509478091) (lf 909828289194442764) (lf 129206509478091) (lf 129206509478091)) (lf 141304358953183)) (node (node (lf 99516071190675) (lf 7822239228152575868956) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 1144046262183395430) (lf 16040452267) (lf 16040452267)) (node (lf 1080978823360118928) (lf 999900282413105174) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3309863)) (node (node (lf 120407060603027) (lf 112162266251316) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651925142) (lf 828739306377019400) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1144037465621381278) (lf 7305658340891777351716) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 83571944112152))) (node (node (node (lf 11074183301) (lf 123154631229526) (lf 11074183301) (lf 11074183301)) (node (lf 8265006124671624773784) (lf 136354475212896) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14161600707) (lf 8781532959386884407304) (lf 14161600707) (lf 14161600707)) (lf 1974385)) (node (node (lf 1695879) (lf 1144019868669444120) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 139651667640396) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 828750302298767380) (lf 42336231399437) (lf 42336231399437)) (lf 17249018081)) (node (node (lf 7822122132367603810436) (lf 1053958871506911260) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953460909) (lf 81373255860236) (lf 12953460909) (lf 12953460909)) (node (lf 1098995421161226388) (lf 7674566195271317061658) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3522881)) (node (node (lf 88521223397517) (lf 981896881033019444) (lf 88521223397517) (lf 88521223397517)) (node (lf 136902151184565) (lf 6051207670890045292552) (lf 136902151184565) (lf 136902151184565)) (node (lf 15369789635) (lf 8191246172719034187814) (lf 15369789635) (lf 15369789635)) (lf 954857688062918700))) (node (node (node (lf 9740205143287027277830) (lf 139653278367755) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1351717) (lf 128655745941568) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 7010438364923710062604) (lf 125908377182341) (lf 125908377182341)) (lf 2007267)) (node (node (lf 9731940489) (lf 8265096191712208519192) (lf 9731940489) (lf 9731940489)) (node (lf 26941055082509) (lf 8412724220483030745172) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 7453367392674450538516) (lf 5436465227) (lf 5436465227)) (lf 3227913)) (node (node (lf 819738705199775878) (lf 981884785868062764) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 819754100241744018) (lf 108862389141536) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6510256201) (lf 7453277323980437848090) (lf 6510256201) (lf 6510256201)) (lf 3391845)) (node (node (lf 2214846487) (lf 1144039661758087220) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 7305604282303086018568) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 7305793455477668479024) (lf 1892455) (lf 1892455)) (lf 12214951990)))) (node (node (node (node (lf 1335429) (lf 16643981323) (lf 1335429) (lf 1335429)) (node (lf 35736342732825) (lf 116561923440716) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691421873) (lf 6494001586253917896712) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407411765419) (lf 7305793463174249873470) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112710479126669) (lf 981879286967664664) (lf 112710479126669) (lf 112710479126669)) (node (lf 125906229436549) (lf 116554004594760) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 6272640659568023879692) (lf 44535120453641) (lf 44535120453641)) (lf 1144050661371723958)) (node (node (lf 14161207443) (lf 1117021360649863192) (lf 14161207443) (lf 14161207443)) (node (lf 3288719399) (lf 139654083772502) (lf 3288719399) (lf 3288719399)) (node (lf 62127843418185) (lf 828752501456273430) (lf 62127843418185) (lf 62127843418185)) (lf 3277083)) (node (node (lf 101715631349909) (lf 1144030865128063020) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015777091763) (lf 1103490773510832196) (lf 105015777091763) (lf 105015777091763)) (node (lf 1826911) (lf 909828290536620064) (lf 1826911) (lf 1826911)) (lf 3416479))) (node (node (node (lf 1409392645) (lf 17046757448) (lf 1409392645) (lf 1409392645)) (node (lf 88521223381137) (lf 15033172054) (lf 88521223381137) (lf 88521223381137)) (node (lf 9445602264933595480224) (lf 891813890416492552) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 131407411994831)) (node (node (lf 647199) (lf 116558433779736) (lf 647199) (lf 647199)) (node (lf 11879637129) (lf 17047437384) (lf 11879637129) (lf 11879637129)) (node (lf 120410416439491) (lf 7453376395475658784780) (lf 120410416439491) (lf 120410416439491)) (lf 140204310257855)) (node (node (lf 117110136283283) (lf 14631010332) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450033) (lf 16443277380) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 7674701301061115166742) (lf 14698586323) (lf 14698586323)) (lf 3391789)) (node (node (lf 981871590655615114) (lf 125356405981236) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115288719541) (lf 5534689829625983565832) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338081) (lf 882806693040783396) (lf 6510338081) (lf 6510338081)) (lf 139648178380824))) (node (node (node (lf 1105927) (lf 136348502523990) (lf 1105927) (lf 1105927)) (node (lf 2617548835) (lf 131956697071716) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 8191291192222633558024) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1657386792661942320)) (node (node (lf 7600842271574581133446) (lf 1008889885857742872) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 129204361732267) (lf 1144037464345411660) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495237412451287052) (lf 6493992585651732906004) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 17248821441)) (node (node (lf 7822230220957885309060) (lf 1116978477548617756) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132504104607917) (lf 111060070252556) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839052823) (lf 6272640667264605274138) (lf 5839052823) (lf 5839052823)) (lf 3227975)) (node (node (lf 103914386186381) (lf 8265096207105371308084) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526425) (lf 7231799291609604079624) (lf 12953526425) (lf 12953526425)) (node (lf 15504007331) (lf 891813892698193962) (lf 15504007331) (lf 15504007331)) (lf 1026915279751708683))) (node (node (node (lf 684626317392527492) (lf 17047568395) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10773348923200854310916) (lf 981901279884902464) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026937276495052932) (lf 5903651734897633214476) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2023635)) (node (node (lf 10805715081) (lf 9150539907251877609496) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292645) (lf 8855473099850629562452) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 7674755343157132083220) (lf 7449731147) (lf 7449731147)) (lf 3195149)) (node (node (lf 18143619768341) (lf 125355869110316) (lf 18143619768341) (lf 18143619768341)) (node (lf 169328347742228) (lf 114360215797796) (lf 169328347742228) (lf 169328347742228)) (node (lf 5704851481) (lf 936849887898239002) (lf 5704851481) (lf 5704851481)) (lf 3539301)) (node (node (lf 4228112411) (lf 112163071557696) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117039) (lf 6493974564656153624584) (lf 140200686117039) (lf 140200686117039)) (node (lf 16577847527) (lf 882809992917844030) (lf 16577847527) (lf 16577847527)) (lf 1105992)))) (node (node (node (node (lf 1597575) (lf 954868683179196480) (lf 1597575) (lf 1597575)) (node (lf 53330676293649) (lf 15705145420) (lf 53330676293649) (lf 53330676293649)) (node (lf 141300197744825) (lf 7674593206973476683784) (lf 141300197744825) (lf 141300197744825)) (node (lf 130857655943338) (lf 8191246189211708604484) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 112711552835717) (lf 98966247473176) (lf 112711552835717) (lf 112711552835717)) (node (lf 10847144907794593103878) (lf 128657088217160) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4899512329) (lf 7305676342096147333132) (lf 4899512329) (lf 4899512329)) (lf 16712130745)) (node (node (lf 1220629) (lf 7822194192156302082076) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 139653279334500) (lf 4228243495) (lf 4228243495)) (node (lf 132505178595533) (lf 828755799991205910) (lf 132505178595533) (lf 132505178595533)) (lf 3211553)) (node (node (lf 828746454143238280) (lf 139649520156716) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015642841255) (lf 1103503967784779846) (lf 105015642841255) (lf 105015642841255)) (node (lf 140202833862863) (lf 7453340377673756033056) (lf 140202833862863) (lf 140202833862863)) (lf 9060401163))) (node (node (node (lf 4630814725) (lf 116557292945492) (lf 4630814725) (lf 4630814725)) (node (lf 123705863938193) (lf 2080854) (lf 123705863938193) (lf 123705863938193)) (node (lf 4765294659) (lf 1071957875511640072) (lf 4765294659) (lf 4765294659)) (lf 140203773452495)) (node (node (lf 1302673) (lf 15704719384) (lf 1302673) (lf 1302673)) (node (lf 11879620745) (lf 136355146301512) (lf 11879620745) (lf 11879620745)) (node (lf 8043708269824413548682) (lf 8781559983183671934988) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1153061708849987774)) (node (node (lf 99516071190661) (lf 136349911810076) (lf 99516071190661) (lf 99516071190661)) (node (lf 11215908654132681342992) (lf 1103464381204840456) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 8191246163922941165590) (lf 14698569875) (lf 14698569875)) (lf 3391797)) (node (node (lf 18143888236565) (lf 17047126068) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526455) (lf 6124985639985762959368) (lf 12953526455) (lf 12953526455)) (node (lf 141302345490593) (lf 7674737337554715590692) (lf 141302345490593) (lf 141302345490593)) (lf 85770967367708))) (node (node (node (lf 581639) (lf 131956026204272) (lf 581639) (lf 581639)) (node (lf 12013838499) (lf 17047535718) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 7453151215494289850380) (lf 55531042054213) (lf 55531042054213)) (lf 16175194289)) (node (node (lf 3288473613) (lf 1116976278525247512) (lf 3288473613) (lf 3288473613)) (node (lf 8633859947400709554314) (lf 128657088233556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 828755799856988180) (lf 112713566560397) (lf 112713566560397)) (lf 3195139)) (node (node (lf 84023517438318590189256710) (lf 1144037461124186140) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16174686353) (lf 87970996813846) (lf 16174686353) (lf 16174686353)) (node (lf 8120885333) (lf 7010528444612839030810) (lf 8120885333) (lf 8120885333)) (lf 3162443)) (node (node (lf 103914386137229) (lf 1144030865664933940) (lf 103914386137229) (lf 103914386137229)) (node (lf 9150449853405433594008) (lf 5903651732698609958920) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1876069) (lf 1071957877793341482) (lf 1876069) (lf 1876069)) (lf 12080734260))) (node (node (node (lf 352267) (lf 6346382606463792283672) (lf 352267) (lf 352267)) (node (lf 99517413499043) (lf 1144030866470240320) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 7305604284502109274124) (lf 56630687899719) (lf 56630687899719)) (lf 1728691)) (node (node (lf 14027071633) (lf 128653061701656) (lf 14027071633) (lf 14027071633)) (node (lf 95119232770189) (lf 123159932829782) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 7010456384819777716246) (lf 14027448519) (lf 14027448519)) (lf 3260687)) (node (node (lf 2214797335) (lf 981890283426283564) (lf 2214797335) (lf 2214797335)) (node (lf 99517816152213) (lf 12349423658) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120967193) (lf 7453376403172240179226) (lf 8120967193) (lf 8120967193)) (lf 3457393)) (node (node (lf 10805829787) (lf 125357211287616) (lf 10805829787) (lf 10805829787)) (node (lf 864796144030826654) (lf 7305631303900850290696) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15503777959) (lf 909834889216999492) (lf 15503777959) (lf 15503777959)) (lf 14228217940))))))
set_option maxRecDepth 524288 in
private def p30143 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1de439146df8f2a1b7a371c7950e49003e371800e8dc31b8400746df8dbe003a36dc6db001d1cb607180590e593aae02e8eaa9d7f042402d8ebe820f07b40834e87810e3a1a740c0871d0139e60278e789cf7021c73d4e5581fe395225fc089097d02ae04180aa814f020c053438b8d120e2a1c6c6890719130604484c0898b022426242af80ca0aba172c08705c90b7604382dc85bf021c16f42e1810e0b82719c0871c650b8e04382e28a9b1a1c2a6416b80c605aa0b9c06302e5029604180a48147020c05140a9810602a20b6c06302d917b634285ec8aa31a1c2a8454b8d0e152a2a7c6870a9d0e263448388871f1a241c743878d120e1a351c6830d45389e0428e26836b02140da41b3810a06ca0dcc0850371122603384888917019c2454e69889a39a2710c0651c413b4636486aa831f063c791472d9da201aa0d2c20100c6062c396410780fa041c0df81a49e4b17640164f23821605be031816e9da703947694f2187c60c2a78fc20102e3018c0b847318e620b4a78ec6d71ce139760fb89db125208824edc1f700ba0e4c4ed47178b7a39720d4c07d03511236033848c835306a438b82d29e3708142d74f198c521cd636386c08e2f1cd438b443981fe14ba218c4390d4e10c2389c7930e251cbe28184e68dcb003c372872e9e2f04140bb815c9e2b02141058f0c9e2700a400a84769e23080406b4e35810e38d2787c0471c810a7e02e829e80ef018403b4f0d82023c2e28080d68dcf1b9c0494f098696035a783c34d01ad3c1616384349e071d4c37547838f061d443a784129e030f141d644a9888612a2755c31d1d551d863ca87609d8b021c19280d689870224261435986b2035a05cc0b91d8a057a263c089098d058e0fb807d02c53bfe28085b09dfb0e4c3b54efb8a1e16c20b1c1090726058a77cc03101253bde15c866a9deb1bbc3994ef380b205f40af46fb8df602e2778c701053d3bbe02c8eee80df01640374eef806a01aa765c17d01c60c5c3b5484d8b72213275bc40d06851dae02c8ecb0ed61cbc14e800900063ada765c0590de61c3c7654eed841a0eb2775c063041e05b2774c25d061d1b9e37380b89da33b6c1104e778dde1be24edc10902b9253e193840485a301fc16849298e161c8239ac7790e690c1604180f3060a3b42456c2470b95222644488ad13b6049449448899112048c093894e911323cc09488888dcb1dac372478b8f1a1e2a398c7311cee0cfa773c2b107593b96291866a9dc708242044ea781e23a9a770c50301ad1b7607786dc9dbf018c106839b02d53b7610880d68e571e143954edb8e421bbe3c286ee9da701747694ed982fa08820b1c05b01723b140b14ed781a6102276ac3731d433a8434d4e6d808639b2769c03300d51bde3ca86f69da3012c0514727848210ea373c6fb0f261bd236ec0830082028a002c7270e5e1b7437386eb0eb6001237ec6fd01710016002806c8eaf1e143ab4ecf8e5e1dac3ad4ecd81ae00840b64ecb80d600040ae4ec9867e1cee37b87950e753b1e04484fd01ad1bfe37f80b88e171e143854ec58e161e1437e46ff8dfe39ac0ae473d8dce1cf2002c00509013a9e04181d91d4d1c1e3c987069d87016c01a80e302fa3b060358ea981723aa43754eb39d661c9a75fc1f502b93af63c987268e2b1e5438a4ebb8a0e16c23a9c7930ea53ae621084048e3b02e4754871c836f02140db472d821605aa386c70d0ef21cb275bc15d00d63ad63838eb38f261baa381c7950e053ab60438eac9ccf02247334eb18dce1cba757c0eb04411c0639780b90dce1c02756c32d05c106ee04281ba9d57096c14e41bb822606ea39cc33f01721ce4754c7930df53a9e02480a28eff02fc374c0c10811100e374877e880302140dd426788060344200426584ca099c3404e8587ca3a12752c07503413a8e04b84ea9d431e2439fc7970e7d3a763448e9c9d3f0cdc2074e9d86ca0e2274dc211080a03542d74e998d1e1a0c36883c30d451e6612f802c8e931e643a44e97846e04f40f14e958a4e19aa749c68b0d793a4629485ca9d1f09042e54e8d9d121a02745c71b0e831e343a04e89804e00a42ee4e8784d60cbc16f4e85847a025c0f24e838cde38da740c32d05b939fe23484e28a6b12d4271452b8a56030c29a4e7d802a00a42394e7b84ba0bf416e4e7986fe043c0a64e47889a391a73bc7930e7139d605f80c30b5139ce3658e7187c61aaa737c0c301a60932242c067090939b603080f7032a01da735c7790e19098606480cf0059097e12f82610d0139a603385050909399e28384c69ccb1a2c2d34e6381ee08040c8824a9cc3143c06b4e5f8222150272ec5011cb708142d44e598216053a12ac0bd01960942127c255017e093a72bc6830d161a8a72ac5bd1ca714042994e5181a20942727c42b1c9b03f41b14e4b8d161a443084e498652192a723c0890a0a12fa722c5c10d55390e2dd86aa9c7f1b5c35545ab8112111c71f448780ce111424345a78b56034c2d34e4180c203ec03b4e3f89b613f425f4283852e0a0c0164e3d8ce238ee1f586aa9c7319c471bc3e50d5538d619782e09c67098c16e4e318d36178c717c7890edf1e5c3b74e2d8ce21aaa715c67f0cee081c10483ae9c53044408d81e29c4f046c0da4e258a7214ec0164e2386761962710c26306560aba178c33b05e1) (ReplayFast.packedGroup 6 0x91c21d507d8112021c7a08083004a004c83e4cc98b521b0262ccccf1992070462c507d88ee13a283dc74b0bc541e63a58742a0ef1e2434d507585120c32839c3e30106021c1ab830ea0d70f94041808520d5200e1eb87a710061ffc404d0671011200e2b08802a0e309cc718506f8112020c29184e6a0db0224042859b0b2141ae12081e4a0cf02240429066a0d3020c04281e4a0cf14dc2c950658d961afa2f9c5f30d01417e1f3905ea0c30f8c041808720c1418e04480871eb941861a7830ea0bf0a141884fcf8d123f3a82ec53309cd416e11c8434a0b3020c042823b03c9415e01080c502e54156365881ca00b0f8c80250538c5219aa828c04d014d413e134826b0d0141367f683eb01491b6e02e82570db513d604084f50df5412e06f80e9174d412609f838ea08f03cc17d80a6a08b08240d950438406035a820c0fd207f081406b503d99d21274671503b8a1a122a81cc25d05b940de6ca8de71bf240d6101832708420ffa819c029203638940a74045808a01da818c5e71c5f38bc34d4c5b899a132c62d502f806240b62668090a0570c5418b8c96a053013c0a941a783ea04240d35027864e0ffa812cecb0df1408e043832d01ad408608c84008173016c05c501f80a600b280ec6c90d75406e2ea86950d0110fe220843f1be11cee39d8340a033081c08981729fe314147f8501786ca0fa41c4501584120cb41ff50138d1e0ef43515011814207a2807c52f0b914026804843aa01b143c724500b87aa0e227f7c2471fdd40267a985caa00f1dbc2f15005869e10ea801c3d5200304ec1c44fff850a0e1a7fec143079a0e227fdc6d10d55055e08681b282a3055c00a81509ff314dc2a54ff7865e39ea7fac0f50a613fce36883db0d453fc6226848c9fdf172c2e3843b1ea610d223dc6cd0d5511c6238801908f53fb607a80a69fd7013426f844708e53fa63a383729fcf19f42f64fe587ba1a8a7f1c5370a99135e22c84d69fc31dbc2f04fdf88c2135a7eec5370a9d3f6e149838c9fb3197430d4fd7879a0e3a7eac28d07153f4e36b85c29fa31b4c3554fcf87c21aaa7e6c36507153f2e1f083889f9311a42f6478b8f161a6a7e3c5cd0c353f1612084349f8712d42c64fc18daa0d7421d4fbf865a10127dec6850d553eee36a86aa9f7311642f04fb7828e153a7dac5d10b9e00b27d9c5370b190d6633b858c86930d241ac4fb18c6618c406b8fad0a5217227d7c63301ad3eb611f822f01ad3eae28882150b913ea60a4838c9f4f04f42a642f386760bca0e4c12903913e9614683869f47020403d84d49f430d3c21944d58a3213520e3c07d00f6086c0e34f9f8a0214a406b4f9d8a12191a771c32d1dc513de04084f70df53e6e04180f101ad3a1674283e501ae020c0f24f57809a0292261c4c3098e111c2754f0381fe3d5a036c4811e0601b27ccc20501fe3c2a7cbc5d30c353e5624c849f1bdd32fe65f85f1196d3e4e02080a49f230ca433085030c8d3e3e10381130365389e2c38e269e8f023c7a382229f1b04640d94f8b878a05ca7c4c1fb072605727c3c5eb08e93e1608681ff039a06ca7c1c1b3036e046c2c64f818a1a115a7bfc20d02d93c962ed8f249efb14042d747338d721012169c25b063a0b4c399872b07263aaa7bdc3070d553de61938362835304240d44f778d261aea7bac451089e1a027b9c3e9070d276e1c989db0e1a0a727b8c393020a3aac386815c9edf0b1c6574f6d9d7e11ca7b5c42f08561aaa7b4c55502bd3d9e1648c389ecb18c435d4eb384ae3bbc759829c9ec70d941c34f6180c6083406b4f5f8c761aea7aec6290c3d3c460318f108cd319a43554f5b81b600c40354f5981aa14b27abc5bd04a13d5610883fe9ea70c9c1088f0c9cc308447304f51829e055c08783869e9f192c3248f4d8ba618827a5c62b01ad3d2608581729e8f1bdc38f4f459d7e11da79ec50f1e79398619a8e609e87142c2454f418b9a1882382c7050df13b6e76d82229e7f111428584849e7b1ae47974f3b89fe3cca79cc39107fd3cde1b9873f0e9a103a007c15f1cd6003a1d9cf3501e20eca79ac6630d55107e20f86aa9e6711142424f31805611d2494c5b70aaa088c494815e9e5f0cd43254f2d804e0a62795c715034d3c5e10885a89deb3c5c1ff42d19dea0b42794c20d02e13c9e12f82989e2f0cd435d4ef9841a042c0b54ef3809603c41848ef183ba028a767c33507fd3b2e377806a9d8703d427080a68e63111423b425980fe0ba412c87309d7f112c22486809d6f01ac75a8ebe8f2f1b1472b479581fe14b23c9c10b02d90ece722853287570eac33c83b28f1b0a8476784808e630c5439846e780f61b9a3c2c05d1de1001602f80048f0307bc761431986323ada254c0810951058e18f81628ef307bc78b477383de3bca3b8c1ef1d951db603d8ef880db0164036406b80b201aa14ec05d0539024e03d8092834f01f40d3448180be1202047c07b011d120e02f848285430174150415f80b6057a0b0c05b02c1057602d815c894f0204253409180f602423b4c51909a50b4e03f82d28ec71e343b8475f8f2e1d8a39bc7970e6d1c663cb87188dc31e1437047058f0a1c1237dc7930df51b6e3c986da8ea31e4c3af474f8ea21d3a3a3c7510e8d1d9e3b687668ecb1db43b2475d8f021d723a5c7810ee51c963a587688e47)) (q (ReplayFast.packedGroup 6 0xb1c61580bd003600440a680a317660bbc3e34739870201940338061183a018c5ec80cd0196006c0088f1d07d627640a68bef078a276c1ff8c428e3b16f406680cb00ca018c030801b0022124460d8bd717fa303412b855702fe0b1c61483171c860e0438e8f1d07d627640a68bed078a276c1ff8c408e3b02f403080110fa20bbc6a58bb0862b019c0308b4709222d12113c3e507ae05320b1c7f109c2136c26490e10f5a0f0c2de90d50196019c032806300c20b0c3df82271c86105421389d9184e30ac60b8bf717a630b45d68be70aae13cc06e8162844f102c19b822707c60c4a113c7f300c2412c066806700c6015c00e82dd0f361ce418a8871181e2f3c5f98c1103de089c279871c90e300e47648092844f05fc0f78226862b01940308317062a305239cc0612096019c032806300ae2ecc5d38bb5174640ac0f784f30e711fce0668061003a0b9c16e8c3117520ba45d547c78f8e0f743ed87c99d420dd23dfc7ad0fe243841e184db1c860e0406682c7003a0b0c270852300c2006c00887f30f7e11a40aa83eb05ba1f244388061184230c4033806300c22ecc2ab8ba28f7f43843d683c3019627641c080cd058e007416185bd0b76018400f801108ee1efc5a68c5305ba0fb43e4813d18623132629c381003600441f583dd02992d3606589d90f7e392c0668061003a18445a6813d07d60b746108c4d18621e8c2b687da989b019c031806117662e9c7358ba298630bac1778c0698432154410833b0fa12d361c080cd0196006c008801d029a0fb41e2830d07fe0b9431a86bc8f7f019c031806118562fdc5e98bad17ce39ac2ab81c1027a1efa3f9c0cb13b2033c3f985490b2616c23f9c0cd00c2007c00d8011003a11dc0aa83eb05ba3d043e487f310e32eb460482ed18451fce438833b0fe51fc600f80110d0e1a1423b43c3819e02f40338061187a314c3f884950922315c62682c307861a9c36b86d3058e208429788551862138419d83130fa10f0e03087f100ca30845a680cb017a171c0cb87af0b02215c1e1824b03b61aaa67ac01b00221a24343815299e7366424b8d9499db0e04355483580ce019441a8dcc967b12846df47ad967a019c0308bc70f5a2d762508cf28f5b01840338b3d178e2d7467a8063198a033c05e801121c216f40cd8181093e33b43d7855d0f5a3f8c86690df21c713848268f350a5d437e0338ccd19a6078486f8c5ca1c343543d888670ad2212a59ec4991679437e0e087a09cd705fc2ab87ae979312545e447578eb21d5c73586fd000e057a86ac5b321a9430e34490c2a1bb0c7c77e4ec180623b0286ac7b121a9436e2498e009a97077c051406d838a01b263fcc7f1a96070c6464c7f838a06fc63f50d38942434a86cc60b08e9435e25a861aa1ab15ec2b18856a1a712545a4c06100ce2d22868c0a109d51e1630882c7058617bc6148c0d04ae1e12867c443094d4336065801b080141e6163866a97731cfc1b94b3d80c22cf25d2cba517762e840e08bb8974b2e945d381c317bd2e960e281bf17491c1613985e680db0244382812a801b300c61b4003801a000c0364d2f87c60d5c21d4c478c1e2152601c497093a37f241ac06700ca018424a84a1183920ce83c85e08f6334bc1ee87ab8f561ec4425857d10651ec62b3856b10691eae3d887ab0ac61eba3f8c06700c601845ee855718a50f0e031806117ba0f6c1e187af0fe205fc623841d180534be03090cd187a433403180671c1634bc24c85571065433606780cb219a1b142d750cd819e032c351868b0b5d432e0bf8bd4a19305dc5ea4ccf999e05f40c18cc2999f333c0bc8d06a18f032c05e8253049a0f9406790c59e6a14ca623c06300c22f741c98c469c2b382c2f88e14a0230fac80850c387d21aaa860c06700c601846948c3702fa365285fc2931fce0e1a3c2c3170f090016002829ea17b19ec33f826ca177046408781e2a173095c190829ea16f152c0a950b5808203bc03b50b38a1a12327b2c6c71ec942c626f90af888e12fa856c6930d7942ae2c38400a15303c40e780a2a14f115434050a5817a02ec22380510059062e0c5816ca147045c0b950a183a6055a84fc46f009e17b24ecc1d502ad253612485250b91249e1f581e503d2043420048f18a12184c22a84c091573eb42e44887915623c44438127129923c6091812911e122ae4558927024a276284ec01f00221b4c2e5852308e9426e0318061048e066a766c0631d9942667f08788a12f1a4435d50958a7211d2849c68f078e1a8a848c3bb202d419634983f520c941ee22e85e086ef41ec3a18376a11f14dc2de858f1f0a3f8a846c20320453fde2e68f411fee186a82ac4b509d1134e2f084d30ecb1d943ba4fe98b9a0b5c30e4f4d895e139a5c4c369026e0e325bfc3eb01420c3a5b4c04d01552d8e04480871e991fbe7028c3f092638323b1c7630ef91e1e2f18fe90eed1d2639f8376872b020c043829306210b4e142838e8353423440c88030fde415c16983ef0d36021c04287870e922dfc5b18b69072a0c7412d81f503510b4e40e880320aa415c06380870046423c1578b7f16f62d8c1698b88a11f1a4435e86351021423640186d10d461a2c40e508b8112021c33a8620a1130fbc35e508787c20e1a842c2ef1939420e04480850b214206123819c9aa331ec1768d50a0ff) (ReplayFast.packedGroup 6 0x219a01cc0010016019c0318039093234a42aa871c80730004181806700160334065806500c6018424c8de71a52370c07281fd0302155418b876b1dfa1ebc1c88df90342091c1ff40018606002c06780bd00ce0194031806100720c546128c3718322f545a184f90aa6124418b81fd186a1c742dd852f10aa13845d7803b0992032c05e801b0022170472281db0002092c7e7814c80031e7c02b8175048e208419d833d0dce000405c45bb80ca018460c8067186e007c00885230cba11d43018c3e862b00e400583150f56065c2dd85530e3916ee033806300c216ea18ac00b00720c0c2cb8163062a1b4c2e3819719ea3cd218ac59702c6019c0318061062a2d1c6158bd90aaa1aac06680cb00ce018435086d70d92170442b882117fe160420687570f5d0c562cb816300ca018c03084f90aa612443cf88550cd20c5461486ab0d421b5c2e0885710422ff42ba833d107e0b0c2a58bd7183607bc3c2867b0bd919a63f886ab0d9221620b1c6a702c6171a01cc3030016165c06780bd00ce0194031806100ae2f045e38bc316762edc5df84f903fa156418b8491178a1c04410871d0cd214bc42a84c909c20cf419d8ba10dce0b0c01c8bbc8cd301840328bbf00ce2f1c00f80110a46197423a8bcb0c07180c334471d819e02f4299884b0c9e15ec62388568e03033c05e806300c216dc29987ab1e6a10a40cd45b78dae1aac21485c68607018418185b7058e2f0a2dbc3030932019c1638ce48787019c1e1849916b90f0e033806117922f1a181c00b07860c0c16380e8890716dc60043038d521a9c19b8597019e033406580bd00ce01940318483058e199c29985c7042a076c7b58e4f04960be4181830702ea3e1424c8d291b8636e46eb8cad1ae600d412b831d01b63adc4ed8391206d19a62f8885289070b1c24145bb97b22ffc2aa85b71095120e033806300c230dc5ea855910010f0e00580cf017a019c0318061058e03a41e18c3717aa2d0c33485331c8a00ea1e1c0e9019e02f4033806300c2199c29984991a522e342aa81810f5e39140d040e980ce03a41bbc499094238220efc49f172d002e005849903bd089e139837683bf1eb4870800b0786019c0ef84a11c122e6c24141dfa1c21eb400581df0b7a0f0c0318061044e068486087af0ad21ed4351868b0f6d109e86c852e844f002c24f90e10f5a077c2de82270b761c0421385bd019a032c033806500c6369469c8dc90ee20e4c1c883ff1c2d1c06033806500c6109c6d28d391b922e5c3b883931e6a105470b45bb8cce019c7ca84278c164272113c00b093e43843d681df0b7a0f0c03382271b4a109c1638f94884f019c0318d39172e01946e4877107220e4c70b8427082a1aaa213c0cd01960ffa113c0bd019e14bc26490e10f5a002c0ef85bd07861fc416184db09c21aac21382270b760fac3808c210ad61ecc3d4833b0f451c0600f8011027a11dc2df87cf07ba15d43ed45bf8e0215d430685be8e03207c19d88448b771eb4113833707020b0c00d801102aa05342a4846907ba18442dd87c7184215a42dfc879067620ba2ddc0cf019a032c00e830d13b20b942c98f970c6a16c2289c0e500ce01946d78c99006a0bbc812876c844f0e0400d8011044d109e35583810196019c03280630036004428983e5082a109c4ec814d1bda37046918d8f195235b40ba839301c600c475b451380ce018c1638d231b1e32a46da818101c600c477786ed0dee1db404882e7037a0fb20efc3c300ce382c5cf81df0b8d0f0e03383c30932144c2df85bb058e37d22dfc067058e12846f943c38932019c03285130786373c2dd88348a27382c25085bb1c110f0e18b851301ca060425083c303f63bf21e1c6c90dae033406580670786101c1e287b68a27019c0318d3f094216ec69e43c39c3216ec70d400ba1c21eb4033806300c20f0c00580e90e3a20d46288bd90586303c12b87390dae1b4c36485bf058e2ffc615817f01d61edc3cd840d0e02144c416479b80c2019c06680cb0eaf310c1e284068e7301840338b4709051c0618b81ef00ae0e4c206829d0f3a1c0238ec0e900c20f0c031849517b61c7436b86c90b7e0b1c6008c2f02fe1edc06680cb00c220c420683c5080e311238ec0611696120e2e581df8d56058e0cb801b00220e040ed814c81d3019c030803f986e125461d400b8f5a43841e1806700c601842de800b186e2f5401dcbf9034239aa005d0e10f5a0f0c86a803f0b76019c030800b02c60c540748bb309222ec2005c0bd019e14bc033806500c2007c008800b183a124486c8c1a801702f4067852f02c616f40338061062a199c32e8f3500160e0401d8c490be2313a01dc06700c2124401d8c2a80170c542de806700c2199c32e8f350702002c61484911855002e045807b00ce018c0308057062e412c01d8c4917ae2ff4627855702fe07bc27d80b90eae002c241403b80c2022c825806700c6124401d8bd917fe05fc0f781df1e8e0bbc1618c0e83bf032c0338061003600440de81c102aa2fbc713854a82c702f4067852f003e004486c40e9817a004482686aa807f43543d690e10786058c18a82c30b7a16ec033806300c21c745ec8bff181e31240bf803f0d56018403382c7185603a40328c1d062e018c5ec81ef181e095c1c087390f3606f40ef8bb30fe63d1a3cdc06100ce))) (q (q (ReplayFast.packedGroup 6 0x132426d8c3909e6110c0338533006e2fe4066870900da07d45f484831e6903363b084a680db007c030800100c62f5400e81050aae057a01bc03700f604140f784f501ba1be437a870b0dc21bec14d815c80cf019c00f801d0002047c031806100d9024e00f801d0002047c06780bd00c60184296806700db16f40cf8c3d0aa61eba033c06100c6007c5ea801d0002047c0cc8e6b17f1004606780bd0022438a00fc499003b2d24000806300ce00746948179171a01b4030811f06ee067c86385bd0882382a00ec06d1692000406780bd00ce007c00882c703be00740c384a11be6109c03383031952036c01984c901261bb4035409381b6019c0318d2300ca3704019801b0dee024416181bd038636d46b683191d6641141c98dec803b077c3f8806d00022d240198067017a007c00880e5067a05e4082801d060620d418b8ed30dd61bb43798ebd0e061b8c39e82c3167a095c14f85ef012611dc2ef827705ce028c0ee86ab085a182c2df40938126032c05e80110a8611a409581bd01460b9c19f83410816193c12583dd0c21024e05e801f0022029423981bd0685007619e817901ca00cc0338093106a3b4c37586ed0e0e1bdc37182c3167a00742508cb8803b095c00f8011003a0bbc26482770bbe11d2049c0cf017a007c0088427099204140bc80e50066019c06680cb00d61bac37687070dee0b0c28983171f1200746598c95083a3ce4759401d80ce0074049816305ce0bac12a8e811b650cf6072803300ce018c25081871a7a01ac37686f30dee1cf41818c71067a132404982ef0586346219ec06300ce019468d8317019e02f400f80110a5e11d432785eb06820bbc68c43038fe2033c05e801107661384826425580ce018c68c8dbd020a3e220efcb4900ce000403681df060507e619d841283bf09542de806703be16dc0fc425580ce077c06780bd0a6607e433184290d5507e616380671f2a077c072803300ce033c05e806500c6061c24f8d391b92041476986eb0dda1c1c37b81f90a5a14cc12a84c90cc606f4355809103ba32d20fcc06700c634e472285bd0906387c6be81f91ed10c0e250849f1c390b460ee86aa84b707ec86e406d80da019c5b7406d9692019c031806d04b60b4418181ef094234f2181cb490002060c071803300ce019403190d31b9a34f46f981051da61bac18187070b660cf43b943438a8604aa168d0d300da019c1638e0884b701b45a480010306038c05e806700ca018c00881bd038a06fc12d8dcd1a7a32e46c081ef01460b9c1a1830505f636fc6f18eef04ae0c7416843438036018c0338d3d00ca373418c8efd208a386212dc01b037a032c0008b49093a06cc12d431980ce006c18b831f208a37b212dc1bf037a060c0718067017a01940318057002231fc6ac8d731a0235f405281ef09be35fc163808109de35b476983171d51088e38981a680db2d2400080cf019a032c05e806700ca018c00d806d03de07b40f881f31a52346c6808d331a7e088c8668415080a06cc2cd81d70a5a14cc2648318844701b40f7806300ce07cc69f8b651c86018c0338b65019e02f4862406d969200040c180e30066033c05e82230a5a14cc264825b06863cd408f806700c61a143f88b65172e2d540f48105038a01b422f87c08687033c05e85330a5a019c27081df1e69096e06780bd044614b42648533169200040c1806700ca096c33383191b86370416185128633199c327818301c600cc06680cb00ce018c02b806b0dd61bb437987070dee1cf427a8c7119521de418c831706860e44659840b07fd096e06780bd044614cc2968b490002060c07180330022007427084dd04b601ac37586f10de61c8c39e8221087e0c2405183e90c160a6221fc6670c9e038c019806700ca015c32e843f09f2372c6e8831b09ed13e607180cd003a0c5c1a082e705ba13e221fc0671be2020421f44f98816060c0718067081a0c5c1a08b75062e0334065806705d23acc79c8de0887f019c03280631b82348c6f78db5020a10fc36d4223969200040c180e30066088c7658720844716cc5a480010306038c06580670036088c0de84f9036631fa27cc1bd0306019c030811f017a018c00880a509c2137412d849f172e34e47218e1f033611062aa87ae84b702f40de8011014606fc0c180e30066032c033806500c6015c00d8301061206cc6bf8d531ac235f46ac8d0108823bbc082825b0dd913d60e284f484b701fc12d86de89eb0374048449790923f8c41f44838196006c0e881b2878719ec2a7433d8aaa0c562b185690f62219a181c17d1db601aa0b1c2ef012502e61f5824a80772f0c672849719d100e60058c37093e37f2005c499092230d2000c00b000203a41e180390172165c03084950aa600ec3d5884b032e120a05cc06700c2165c0318c5117b216d42aa884b0077170c2e286a1032e215c2c087ae807303a42cb806700c612642508d3d030215543d783dd032e215c2e2857b1095000600084990016000401c803b0b2e019c03280630172336c68d849f0aaa058c3348dc88173002c1818001007200ec2cb80cf017a019c031805701722d946628d23093e058c07283171a723cd41618e450a5e346468584db006a06240f98d3b00d613d437540b98002060400580390aaa1ebc1ee83d110ae1f243f3403b8f561c742b1856907ba) (ReplayFast.packedGroup 6 0x14b26f6c0d5065e33263658cc89bc71a4435e4de181a614c26eec62507de180a47dc55d0aee23ea6e8c5630afa23aa6e7cda51b9701340f34dc1818616ba6dec50709810b7e12e82de9b5f0f5c0d14413843a104a6d2c1e303ce03c40534d8f802e00ac2394d8d88ca17b26c0c5711aff15d42bc88d69adb006404e846d168d356628084ad09c52ffe04180890176032482e4af395e61d5e3ab87791ab1015e57987571a4623dc02b8ae295e72bcc5ff8d6c95e72b6c5798569153535f607f8ea29adb2aec2ae8b0e9ab32b8c2b18aa29aa705b41d54d4b8ba209f42f64d3f827a3a5c82881e6938f15944e34d3b8a0e14245e44d398a0e16ba450cd391142159c4e34d398afa158c4524d339a6622a42b689e09a6715fc2b288a49a5f226c2b3899c9a4715fc2b2857b11a9346605d80c504a641a2680cd010ada16045544d0191ae15a447d4cf5810a020c0f34ceb8ba209b266dc1e303ce03c41294b47968e13a2662c4e901ea14ca16fc32505bd32e606a85a8996b11a422384c0996715942bd8ab2956b146428a8ab499330b042f64c5782520dd2629c6250ca9313e19d865497931b145e44c4d84de3b52623c13d0aa131066ed8d8d0b72377261ec6950bae1a0261cc09d08d613aa585c569161520ce4198374986314dc2a58fe3185f111c616c05108e930ae22c811f0a9d30a629b8053184f013c2a74bdd866e2f72610c05308ed305e2308fe0982b03c405148b1824a22c2577c3ef1d3d215e42b8aee98230d7421949d38aca274a606c695076130062b7855b15652ffe2af857515512ff6068824a97db0d7413b4be78a4617225eec21508252f5e1af8f069797157c4f04bc98d161aea3b2c2730f0d17963b285e4978b012c0554bc1848e171a5dfc27306e52ef622990a69767142406b4bb1809602925d3c2ad0c012e8e27e85c2974303d40524b9f88aa17725cdc4fd0a1219aa5bac51509a52dbe09487c896cb13f426047f182521d161ba87f10e892d76144830a969b197435d4b4b89fa14ca58cc0c3098d1eae1f187aa960b2c642b28b0496930224712854b0a9a111c09a802c968f131c27e84ea95732d1c55c858112192d1e2bd857f11b1101e0698406968b11ac7db4b3f877e0eaa3d8c3e30f612cf6086814c96773e142e34b0d8af615a45864b138d8a1daa41bc001106d2ab6013802905ca0354263483581a2034c41a49db84121012494c0290032054a45fc027080121e62af8571161521c608f837490cf1a0c36786aa90b30cdc20948578aca2b7242ac52310a71b4c2e1422b8456035a425c455098d212636490968f9f148c36987ce8eeb0d2433547678d961aea2a3c5470ece1dd2422c509065e20d241fc6910c0120d6172802b098d20c62af8575155920be2b8855f161920b62af8575155d20862ae8b12903f13ac400c0ff0a651fce28486488fe31d9c2a34785869e1e123f3cceb0ca233a23edd03d17851f46094812711191ce62b987388f9f0d4c33547798aca15ec54b45138ef215744f041cb8a26072a23dc68308f51f1e36985c88f8319b435547bf8a3e142413b47b7887e06823dac127117d1ece1aa83128f631a0c7fd47af81a2094a3d6c4850c011eae1a783128f5311b43d1c2950bd91e860ff80d68f3f0d5c13b479d8d3a1a023cdc2c906251e1614483128ef315bc2ad89c68ee7098c19582e48edb030405f82e5004e06ca3b5c68b0d7d1d5e2b785710ab62ac239cc56f0ab62352394c123116d1c761a883128e1b39cc5324709865e1922383c0531f0d1c0e107817283e707cc49444d388ba134a380c1fb1ee11bee18f89da82c7082c0b140cd8416033237cc3e92001019e07980668deb1b54697418b8402062a379c3e11ff91b9e1f490028dc703d482646e1840a3c0a36dc0db0ed9125e36584968683082c1a04669865a39ea1cac3e70729198e09d90908c8b082c71346438c2a3a1a301c6c51d2517061958e328b7f012c14c45bb8c0e1232001c5f10005165e2878557865e035a289ce8b06e913e613982f489eb09042e444ef8cee1a8a24bc3f52159120e0788ef0888319fc1d8443f82e23d240d1442781ea02a2002c509065e185c32340038006001220ec50f04221ae42d643b38d921afa1a1c04f02a90d0608d90aa82c31c340b0433d84ae0c7c14e431981de3e4a18ac043021606340a743038a6e163a14fc20b02ad0a6e2eb802c84ef1b5433542558bf242ca0efc11b0b1610020dac4051eee0ffa0b1c5070b1216b2095c3e7217d03a62ec84b30c35032e1f58fd0817b190c06a8644817308e41f286cb0869019e17d8063809a028a02bc5610ace15b4579401d808e01da008c24d1e3a092a005d0990d350006000801d0016019c24c806300c2047c06580bd167e12542488bdb17ae00441638ba317a603a4095870117ba154c02b88570d9e171c35582c3179e0bbc3e883dd017104ae0318061167e047c2de8e4303362f341618185038a2f3c3d082ef07d61e8a074c71d0aa60c5206ec1cf0149033e394829c819b16240da40938d8e1aea008c7f1002101b62a0868080cf00040bd801d0aae002c08f87af07ba215c02bc575092d00de33d854c803f19dc33f83b480170004005817b003a018c030849917a9002e0748061003a002c000806100c6007c5ea806518322d0c00e80cf017a015c0088baf0126)) (q (ReplayFast.packedGroup 6 0x233c10c894492bf45944af82171225459610e821b1119458e85a82cca2c312d42c9515f8b36163a8aec599174616328adc143071d39ae11c83e51cd545660298298a2af3ff4016812f071145560a49016a2a719ec2c7859308aa36f28a8c507097d453e8a788990ae2224a4d1c995134615cc44d514f8afe15e44c950e18d1243828a6c51708ba1d8e32987630bc1452e29984af09d145265cd862b0c353b762938edca28f08c48a2c3f3086144f61f0913ca28712f42c65141878208e4218513f876e3a7289ec3b71ec544ee02990be9feb13747fa513983fe06ca00dc1cf03fe06cc00d8f9a9d73080c75c415f83fa15540af4f0b81f601841088f0aa26f03dc2e55135810e0cac06b426b85c20b74135861a884b109420c86aa8e13185c384513381ea13f426e80a5003212fa898c5cd0c3944be314861ca25b00043fb512b87ca06ca894c3d70341449e33e86750761449660c85f1186d448e08f87c8a2431b1c85646e5878617b219ec2570dca0cf23c2c3e30f09447e05084e89ed30fa47b44ea387c23a8a27ac6d709e9211630b88448ed71b143b5418b8216062a70dc68f0d9e386a819c02b20651bfe02d86fe9fdf1b5c7f746e79ffa1b9a1a3c355068e035a54fc6c9153d44760288e7d029d1dae34586bb066a1daa88dc04300ed3ffe1f38ffe8c831a4432086bc9f231b242e3478b9f221b023bec78b0ef9395e3648e56a2330f9c355511780a211ca88ac17306d20e22889c5a10b91444607f8ee08e2b1c540d3470586761dec3824faf84922bc2318c6311f5d443e194904095e30fe41fb80d6953f166c2e4482f905e2a7c2bd8af08f6702543d9510d81a2034c324510b8c3a17043005109810602242745107810a02242c942b3875e0acc1da510582ca0ec2881c6770cf20472880c0ef014d43fe1f282411f8143f685f8592a1f7059c0d050f98cfa19d41d750f78ba209f487ac2a504d943ce38a86ec9567157c55950f187ca09040f450ef84221012876c5370a761002875ccf5027a34623d7c0c10f5d43a60ff8400a1cf07a40f2810d205143960288152a1c706bc09681e69a4704f411d85c703c20d042a64297852e348a870c3652035432625585c2958b15fc5624a6d8c5a434c3354a6b94d6157c2ba8a6c9a5f34bc4d14ccf999e2fe48648bc2a1bf04f47f150dd88ce14e42a750858d4e07a26d8cdd3210a36c245fc8bf05b942fe04490bea1b33df42c84a95835e2a5286ac5af0b21434e19283290c39433619282dc9bdf02fc6f750c7840e05b2862c207022605aa860c209080142fe223802ca157111c5cd84be8ef31de4506857514551de62b88778a14f035416e415f820a057a84ec357062522de2b888b6a1230cb4172505d88a612fa7bfc3b11efe0eb253ec5cd14f93a5e05f8e969a470fa46914cf399e62fe2825c53f035e412c826cdbd0b25412e2c6858f098206bc130503d835a163a691c2831ffa348a81bc6951f6e1a02691c133071134066918d00a0630ec4815c1170d01409606080bf0809400e310862d05b94006099802c9ffb0d9c1b4802c9f6f0dac7db4ec3809a3b0a7fdc20f0341193606080c30c9929f653e861c9f6f0db40164fb18a0214b27cacf9511a615fc54d4f958af215c446b4f9387620eb4196820d08093e1e0b283aa918b05241c744c3918a130a7bbce25005a04d42a64f718142139a7b4c13b071d3d1e33f83ac955308ec2e247398e722aa279cc6970d01107620e820f0755043e08781110d013cde06180d304a53c1e1b683ac845708dc1154f058406101253ec5cd0c4214241f582890616197c53e4efd880a0eaa571c09503c9249e7d680d7012a249a54ac53f0b1d29f61f5830b0c0a39224c3c51b156a2a5244bc999130e15ac44b48c7918e2b8c2bb855d1209231e57288f90ad62a92261c4c314f92316462855f118a15e44634ae3956615844704ac38a7a13024f2cf05086d272e4f2856913952a2658b8569158529c6538856915112a8e28882150b9523ce57188f2918b29d42b688c4950f2a8c77e85770ac22ac2261ca870ac22332255c4e7098612ac7334f03958215a458a48eb8aea160447549859e0626142c088949e0715a42b6889091ff160447f4c538042314a56fcadf0abe15e444a4adf931e15b444948f395be15b44794ae38abe15e447f4ad988b240c2553caa70aea157c4c24aa7931e15a44c1483190622a7c2b48ade94d729ac2b48a7495332a642ba855f154d2a6656c856915312a8e57188f70ad62a8a77ec8df0aba240a778c4c309cd3b6e80c81e29da71b3c8494ecb89c6029a764c2a507613ace2e185cb0b3e3eb2754c44509113a8e1e58fc09d4339ec1c34e9f88b2002a629c01302a633d25dfc33b04e62efc79b874307de100c6294e97818616c2749c6c91f621aea4f1c5250a3a035a2eac56513c50a6e2ea829a987b30f40164e8b88c6153a608c6d518213a1e2b28571131d39ee13d828b005939ae1eb8fc09c970a2c1c64e4384de178a719c6c70d55377622e800a8ef71ddc3b7874f0ef6103c6ee86549c4f02740f44dd1804e374270fc2b50761104e19d84129c370f243514e1786761e0e3c1865898a7314c3014df5829207a26f9c5070b5137c62848bbd098d37460f181e50092054a554cdd1152e159c46948fb91f62aa42b088d69a7334e42c94def81a6) (ReplayFast.packedGroup 6 0x10cc88786bc9a27141c913492980a224a423b408b8116246c68982ef1a39498e7ba8484a4c3005c013814ea4bf0cc47aa4bfd81822ff292ec0511e89496e0268f44a4b318a424b5257879a421a92ac6910d7d3bd677a86bea4a7083419883fea4a313f425f524f83ca01240f1524d809e012c0f3524b817603141284ea584863a928f9c3d10286153433f85390a7647ca61ec36521c230f2924c3e32201491e7da82930bd92e860248ba0a48b03c4568c04901492ad67ba8488930f261c55a8ad0a163188418885092161490e2ce903ca48319b478e523f80560b74171832f01d148f625a8f5ca47730946f5849d1bc948e61e88f68a46f146432952358c521af27a5c62d1e9548ce1f38ffd071948c6235854e9faf0f847eb522f86ca0eec09f838aa45b0fac0f14fdb87ce3f6a915c3e7050a468a914c30d108a139a773c3e106ca44f41db8ee70865489e22384c6929700a400c814c924b24944a5812313a92496092812712492ece044806506662eca81fc0890a0e40fa674cd2d19d205e461d4d7f841637ca661cd7f1986061c5ea4d7f830205ec5e148b7916e35fc477522591c623942b888e8a44719dc33f83aea4430ae42184fc58dae0f947e2521f86ae10ca8c0c5d30b9a1842865cfc72302186a4a8c6c923fa254406b49a3a196268a88cc6892231487636a8fcea437189489852199f4e34027d4c3e91f513b6e76d8198a42f08442d75215896a1882909c4e3242313a4907c0f50145483633e86750759410e19a9042867b04141c9833ca4170f9421b520989ba3fb400c8b64a27f0f8489f5207817a192c2848620a40b12bc7cb520389be414275ac15d1d6a3bba53ac5650ae229d2900c4db0a5d46e61e28430a29f17342f64ed982023b6214ec393053940ae309901f8b1e131a7cac6b30d013b8627883230df9120627d85f109013b661948ee09b0317bc32546618cc214ca68ad04f05c9341e30e91b899ef08340b94cf1822a40aa660cebf203d0026004829c8bef059c1d745f38bee17ca635c3eb012a07a2632c54d1f4e055a630cf951b0216042bd88ee98b30e1c74e804f029d07160e28c5893472fe40c08d0692cb06040c381891981247e0718ed89237246c17682e918d5246e63282eb1a29224e8a789a2911f1f4447c487f90fe223c48f81271235223e091812512c921fe449887f0252223a62dcc5b19e1317e62f8cf7099e318262fc4d10996317a8ffc1050dfd47f62cf8f64a3f701240aa51f980a2055266cccd9062147de12b86fa925b08cc2e248b18466171a3e8c7d1116224b22d6c5ad21aa035a8fac0fb223547ce73d838aa3e3005c0158476909f05244274f8b83463e2c0cd484f87d233d2421c13b19e92106420855f0ae2213a420c8410aca210a82fc083010e417a8f7c46922113366009802323dd09666748cd919c2337c0768258a3df0d4c14c50d581920314044808521a941a63538d1899af0bb41758cd69a4b020c043830e98ff020c04283e504720792604cf4f0c3d2eb66c8817d1a492eae1f590688fff31fc3ff4ba9975630245d482e91759302617582ed18113e8606380c503520ffa611c089010e1882603c3e31f412eae5d58c0705de308a8f6c02b00520dba8f5c2851ed147a61f08b88878711a41e18fc8a3cf00a429e91758b2645d42c651e5895a16642c651e3810e02247a047a388de1e8a8f0c31101e602928efc5d105023f228eec3e7050a0c2a090c12106e9476e2cc85c89cef142479746db9cee1b6a8ecc0f70089475e257861a8bcb179426c51d589ba03d427e852ea3a709042e351d1859210ea8e7c4e11ead473615782cca39703f418951c98422171a8e2c19b059606724a8c529238924ae4a881271255471e11c8daea38b09142e551c38d2a0ed28e0c5d30c3946fe2e986350c3946f63438e3aa3770ff40b651b988a6161426351b7821e00b28dac5850b5146ce34391b1875a0ec4106903102d9422636583e307ea3e826dfc593053e1632207c33b0caa103c31290889827304c24c8dbe9e63005c79851af809202aa8d6c26f1c6146ae31a8496a35303dc12651a788d2152a887c50f221d466e02c805b00be2f62880c6870d5501060209100a33301442a541c5838a46648cd51a5821a04442c751a387723d8a8d0c52309c5189e3138f96a33f021c1979110838b07148cd4f478d121a026a4c6771e8d000e27d8002999b02f4323850f0d7d322e19782e498fb13fc2454c5d8d962bc435f41c38b8603fc2e341bf98ba070c0df8c8a98bb31f40e28d488fff333462e47df8ffe04a43ef519d999607046684ccd99a60704666519b990e06fc63d5199838635128cbc77d0cb1432e0c490caa32b009c8bf4bd3831205fc5e95193804e05328c8c02508e946362e6918ca31f043c0a6518da1a63c328c5c3e503c9462682782dca30f08247c151858a0e42ba8c1c54d0a7605b28c0c44b08e945fe2f59158a2fb413c7404cff83e233fa8bdc44309e612028bcc0bf01a614ba8bbc20f214545b600a916ca2eb082c0d95173841e05c28b8c053005a119c8ac439d874a0e74218516f80fe01f463c516d805211d28b5c02b00520dbc75f51699b860e4c6fc516787d6219a8b2c0f70402094a863c6cf0b950c1618282fb04d9336e66d820103c5044e08990c6951f010c0a9495f802a01da4a2c95f151e)))) (q (q (q (ReplayFast.packedGroup 6 0x19fc745844708ce4bb48ba8a428bcb050c7eb805308b23a1c1e683e11d3a06a437986791fe609bc1b4867f13264bbc4bd8815005a284c74592ed144624fc28a808d0bc94bbe2bd856514111fde3fb802ca5db0f840a183cd1d3a369411c81e9133b40644ce4e8782863f8c520499386ce1bca3d0ce871336157c4c940e1810a1e8206fc0df196203b465340df81be03846f546a58d4a1aa421d476787fe1d9c2044c8180f6020464045858b0a141c82e52eb818a1012974ce250a9d4b8697085a8819b00a406645538aa634a2870c08921c20eea973c6c90c814b9634092e38a7e14f401650e188a64382970c5b10d921af296fc3cd0861479e2e582050b8543ce2e68e5f99f623ea6a3c5491cbd342636483b30b8e479c2e14343868647e42f64cff8b9a4b1a67cc075048a040a480c5810ad22402083c5290cd500ce08390f3006507de2ed82d90c3907d60fb81f503de07ec6a341f799f207b40fb8d0899f333fc67c42d387ce0b4a96ec5c11d5a0eb296dc53f023905860fd839302c20a722cbc0870b2d4b661048f8ca01f030406a900ea5af036c00151b7817e034c299406180c2010c8db52d58d8e19ac35d80fb1f614b4e1d28f62a5a3176425e862299af335c5a7510f8b3216420c1c20102e501ae35e910f0d7d00ce01980e3030601aa55dc1010a65237e6808abb0ace237a448c89113254b3e03f807b193d4b361dc9016a59719fc29c853b1cf63ea2558cd0112062ac42be8b0e80c7139c03184e2a59302845a352c7851217b2962c3eb127d4b0e16c85db21e94b06349859b07654afe03a82cca57b0b6413652bba4c6180295cd1a70cf63f2295bc2d9256b176c13652b3821e47e2958c20b036d0c2618083090bda3fac31046598a321962957d2290cd54ab631a8f96a323004c8c852ab8a1212fa5f2c2031de92ede0bf8bb692a7020c186488f87c6253c5f247d18fa2223c4a9812313bd4aa6010814ca54f00a400c8154a54b0fac35480f7002133ee31c8f9693bb26fc4a081291465249602985eb0e6123b613c82870059229e73e91f88e5324944768129114d04960928729113d049609181251361070e0e1824b0b8d24ae078824a915f22bc495812502462772457c8f7111604a44574be59f7e0c32562c57915891dc66ad8d431aae33ec3b88be4a54712d427352a18bda453c8a947298e5224cc09388808e5304a4394493d937224f40948a2ea53f1db41864f579eae0c3294ec1c1011d4a6e18c82cca533388415783332261261e4c38b92a507045467b525381a603540648fb707fd491609881410059479e07f92829d4b0f5c752429d863e0a72258c4b123cd247e0f7891ea097009c82547b387ca1eca6f6c0d11bd948d633792988cc304043304bc18dae2f028e9c6d723a548061d29252a3d71b1c91a516587a247aa844c3bf21113c861ab8f20a26b06448b24eb9864e3ae27fac4fd1fe91c26284870882bf05ec0af406580ca44d28a3c3c1228d18fe364863e83b30764922516f80f645ba0ddc2070375473e07a91cea0670094819503186da40c23d6c68d0f59412e00a904a9bdb0fdc6f6509d87c64272543c8d5150d253636b894c9f131114227854e9e7739a479d84e68aaf186c310850d0aad38760788f5681bb03c406e4d7f8b1235fa3ccc04f0f3138260a6815100a23fe2385c02902de0e8c1d48f7480131c2c39580091f11312e026844709be11d239dc4fd2401108e20b84230d5507ce0bf81f2811f037c39d808e89f70c8427d44418cee1102624cc49093212542488c4a9893312424f849b18a1312670e84a1189100360068e08a53319d433e8ab4a4db1b44936529787ba1e5a94ac3bf131f1b2c4c752938c5e125a948c25d19153d962d18f64a51f0f9436a9100a51b0fac23d528b87ba395a944c16d1c3605ca943d0a31c3605b408581170a99428e8518f490a99402636b83e520123f12324c50f0c914a161568b3ea507140c82152818d0e3f425d9cbb307552f9e3698be6a4ff0264255527d8b362f225aec3e3069e2d7290fc3e30daa487a93dc1c30a5e170a87ec67f06d606cc87e527988e211dc02684e6975b2eb46195277896211942744ec180f6016406d8ec08cc3140c330478d823244e227dc4fb0be21e321ddc3bb22ae04fc74e52758b4a16442c682090cee1b0a939c0d70b463e0e7c18590a3772b6c06b85a518b92b6e2d1863b0ecd2a6e34983ad23760ec22ebc5d30bae0b9254bc4b51b7e14fc0a780510092415248dcae50af2241247dc6210c3623be197864a91d71b5c7e748d591aa15a447548d591aa15b42bc8a9691ab234c2af88d48e731ce447d8a9b11de15ac56d408b8116246c634527181fa094a937c2cd1ec70cc415743bd877a3d8a936c3e1079e49a61c38d1d8cf21a8a676c6830cee33b4351499d808206624c7cd1d0d7d260e12192689123260c2b8898f1122156c4ce48918ae622441ee87971311260e4c789828efb1df4329498f8ade158c4c7526b84e62ee2933d2150cf6458271fd0ed03c120de79286208e6738fc352883724ce1ccc1f286b904220cd420483bf24d138fe35c873307ca143c71f9216a4d30d6c21d48378d7220da399c33504221cca933c6b904220cd4730808523161012932c94b0bba3a2400b814ca44f14dc25a8dbf0a9d18fe348859f0c7e1aea68ec6cb086a) (ReplayFast.packedGroup 6 0x18dc31c80d6a64b4c947cb5351a09e0b8a9a7c21b16a302345a853118d8e18a498891eaa4ff16a477a521b8d1618a48f58bc9042249fc314906323d6486c19687749d2b0d8474a534d8d0e38da9a5c5a1116149fe2cf927ea6234c4490d5349811606045d4534787ea125c1e08ed908614d161eb8c06955f15b45575343999a1af29a0ce250a99342668486ba96771b2429b8fe322be166c59d533fa34a382299eccf1075539461a2835101ad38060608e509bff1b0410181b49a2f030c069824a99630e7c16644d19fc6153429d90e8899f31b468b82ed1a3d01ae365842100d5132e26784d1099a132c65544d19bfe134465744cf9962383c2678e00a6770fd47d08af0a1d343a40f3533987ca4a52502cfe30a9a154429d853908ea281402690e8a66f10048c553358b3e16841fb892697bb0dcc1ba826f023e2f723bdc77b0bc14b9e1fd92e6a6671a2c6848bc8940b281423a5331896a4ab2997cfb707612f768088bdd25d90a9e15390bca6270fac989532d803a0b3266dc11319b54cae1628edaa57705249664d238cf619fc95d46e39a463e9c09e823b0aa2172c2e3804d09c20d0437152e9a4c20e32784c35b1e1144b689692e88b2f44b42cb40e1a25a03824c9d12d13254b9689692e4a5c744b49714d09a25a3422870d12d21c11e668968798a59744b4965406ba25a01aa476d12d11d949168969244a4a744b49294557a25a155a87ed12d21f90eee89683baa01344b480451bba25a46ea4c7d12d131d2f5e8968bd6906f44b441b51f3a25a47ca919d12d2465491e8969246a07f44b481f429ba25a0a6a61ed12d1879254689689509e9744b47a54ec7a25a3b1a660d12d198144ee896913a9db344b476c5043a25a410a81bd12d206d3ed68968fb48b5b44b42d64f09a25a3c2262ed12d18b94636896918ca2e344b48b8519fa25a467a1a3d12d068d2bc68968af09f5f44b47d75111a25a4442373d12d0dcd455e89691568c6344b4318422ba25a08aa85fd12d217d0a5e89682969eef44b47bb4ffda25a3ff24f1d12d13c53ede8968fb6924f44b44934e7ba25a39ea5a4d12d16914236896908c9d8b44b47625033a25a40ca820d12d2081408e89690229fdf44b47f74349a25a0d227cdd12d1f353eb68968fac9d0b44b47424f9fa25a3e7a7ccd12d1f3139868968e609ea744b47a94f15a25a3c52786d12d1e190a0e896828281af44b406b4e25a25a3892987c2c10cd54bf69878620a4eb118446852738b363f0a759d12d0d923aca561c59b22be2b0c2c8523da25a1b1c3149063096a48f497e932924ea0b5c1a48e9524e54ca631484b5247a435c1358675264f0cb48f553259cd21802990c3e526423b4297ed12d01aa030c06992fca64718a43638f190d7619dc33a86930b1e40548974e93a25a1a4c1d983fd1d254c86896906d0b3619c433692431d254c7e314859b203a4c2478c86770d2644bc80a915e915744b4069917911554a563499294a63b166c982927b0cee457298dd12d0d2218fc62e527fa25a41bc29186c70b420d24335862924fe18c298cc6790cfa0d9c98bd1eb1d0244ba76ec6c71c7619b41a992ed16fe097476e931585ca322c19686bc9dbb44b41f586c71c760d4c6928b7f0cde19b431491eb22920b5c3358edd0d75442e2e9910aa52b44b41fa929489070134241531381420c423bad12d0d8e47f47cf8774a6230cb41358f5f22f9486e7ae921b225d2aae2af8aaaa61f1a047afc67720ba16147af530d8ba618d4311509fa55a18425b4c46f213e153a055c0ab16d2012c8a7530ba1a603cc1b15279a4f214d28c3c4b5242a187c2e98f3ca28712d48c38590805b44b4971914300594c262cd867b0cea1634309901ca60f1a04792d12d1e494c16896859b20da342480e5303a2463f8a980c245153d40762cd901c9d4344b475052ffa25a09ec73d85d925c94bf625d9272a43717648a84ab18d961aaa46fc8df15610b3e167921aa5f718d484b52f98d7a19d486b52f787ae10c293ec4b51f86164471c853f03653f961fa80b89f231a243554a138b363e42505c1431fc50f561ea8796916b100c62747f9916a282c3fc8a12916b28545058a130d161b1493e8fe5116949f650685671411282e97b8a0b24f94bde2af8a089417282c50a8a070a6e28242b28a0d0b361b248af88b118c949f645a856d14111fe68968a0b142a166c3fc868b1a1249f2874d0e903d147ee896808323f600b47128eb588c6152a072c0e51d6940068968145200133c6678816c9d1f1b5c74752d786424b5a97ac3cd07c21b5c12384349f530a4c1894815902a0e22393c6d707ca1c9a114d2f3071908960a488151f5102be11480af044934163438ed097ef2fdc0c08d049a07191c35d4b5f810201f4681415b82b62d7a979c67f0a9d4bc634c85ef0c211b8e0f186e303c14bbe74f8550a5db0fac05083129bc71b246f1509b82920fa42a7867f07113a1e34686a29b9714448cb4ae3a1ae19ec7e14a11847a2b8a502c0511b95264e578898e93070f5c4c148158cfe1532379c61b0c420cbc8c445e587c2050c1e68e9d0352179484d8fee8bcb1bcc33f81430bca153a3fbc7f7140a146450847f78a2a146c51045e5879a050c16981431fae014c1e683e11d3a06a437983691326179440a8001805a00043fb481582863f5c02986f306d2)) (q (ReplayFast.packedGroup 6 0x1cfc4dc893d06e94ff69fe8b0ca8a3047ca24544f961a22a48268830a89b0f0c23491df052a44b29eec08701060c426c6c293071a4f7433e8d8ca7bb0a4c1ca838d246619f43d44fd59f1a4f7266cc23718d52b76043808319b20c3a513c3d11fa9281e5038569144d286e5708569154125c650d8a2112e21fdc7114a9d95ba2a7284ac13d2129512e5eb866aa89311647ee54478d224b643405373a3de477c9b991a69fb711a47ee4229872a0a4c1148fdb21ba11bc7fe54458286510e1e882d2a88311947fe504da09a50fe35386e2a12b08ec1f581e9013640447d390950aa1413611d813d03c640648e248ffa4620e2246dc537209a0c0a454c8a911fe236a454c56d1475228e4518571115150f62338ffca877051c09a8fb4a87319dc1d95437a1a242fc7b844d9811a1362a1ad399029d136628b84d8a8671b1c86154318d8e44628b1c35322c550be363866a9157034445552478d8e46f28b1c30b062638848b1441f9f9247bc20f83c284530f9c5c49247029608a2a16c6990c214e96244844f0a9548c633f9230a6971b249a541078da6041a508c3e31421341e2838d06864319ec19052d98cf24b62112c84f04494e5e2a493a4a507148c2754d478892351a825c029209543f63649396990301f464050b187424a0a745c5391d150cf6858861c80bb017419e502b87ba0672632c36d21f931661b28c5888ab43b4632432188aa40aa001c3210005491e1ca9246a31b478c8c64297852e4f6222dc45b0bc150ae28b8e228beb17d4166542980a23d42a13c5b103851c7604c871ca8470a141f382d31ffe0d9ca118f51013e509618994210621508e98992ed28430d14172541f9da234029c8d3830982034c0ab9390a5b319fc96c915e91c7117c22e88e2a7031a449c0541d8d023afc2a49116a83719fc29d85391cf60e2aa08d4110ff1497604e80549c971a2492e8e4b1e8950664f185c8a7030a6c9c048c587d22312975c0c725d52acea098ab2a82f1a64a0ac54d150d504e2b4857515c950462b485811209503e58693fd10612c3658687f8a81b0a2c028838e91ff15a447f540b8cfe3a2c918540994aa29147dc8fdc881f1e443a7878f0806103aa03d3671cf60e3a918c36726ce48c47fe54058b96015aa01cafb0abe2c525f2c6c90b362a7c5f283b2a7c3000406b823327c14fd61e88ffd27e950061e583e10cfe14ec9ffc5391d414ff653293fb967629129fcc24121e204348c553f7827a48b276dc3e507ae08e476d538b817e4e2a9fad157004e3a829f9c6a706154fc60f38f3701c14fbe0b78f230a7615329f6c02909814fae0d093e119ed4bd61e8824725ea1edc1069128a7d3090c0cc50978a02140c84b4fd7851604fc7eb48ad8dae22b29f3c69126092f2e4e98bcb13ad274e2b889d2a7cb091c0d14bcb8ae22f2a6d7c2471b5d1e2e3c58436a7c70f8c1a792f6a7c3068c08581a0840f081c0e9819897630f8c5d88f20a7bf16947d948798a7e16940d8859490af21e442b539d8cf64e747da53dd82ae0e229edd3d9051609ec9d153d987d23dcc1c781451ff94e8e1f490011ffa0e22974c23527450a0e1b392e8844b052486e82250a9a14ec141499d87ae2672557caaf11b94f5e9c18fe2a5b3166c96c53d59d2e17229e9c0f308124d4a96cd2d907654f461469238a79f119c1b39366933b0f9409e823903d226740f153cd841616ba9e5c6851da14f2697181b10b252b762b4857515b94f1e0608fb09973034465c53c588ce3dda4a8d1210d8e1a4c9cb8950a787345c2e253c187d63ef22fbc3fd0bed4efe8988f410c7612fa9dec10f029d4eee04c84e6868f0d1c12483e3086d4ee6025804f03d14ede11581e8a2430fec3199120a76b14e49d9c53b27554ec636b8e36a75f4b8c2c653ad851a468a9d5c28f04fa00029d4ce2526dd4e9e1f883aaa74b0444872441f8b9e17449b34415882a107a9d1c59d0b914e861198198a73f14a42908f60a73b04d42a74a839346242a53cc3c107e6059c1d54a7594ea2a0c2af8a7897632ec418745278a4e147c06b539b8186034c12853999d12043a9cbc69307fa168435f53959b82018a9c9c015014d4e46181850727054e3e0c583aaa71b49948c7538b845a0f940d69389a49e029c8c5538780560b729c2c26b0c3d4e0e29b8dbea6ef4ddc1d853819c4a1a029bfc3e503d1370605f8dc09d9b01340f4416982d23b329bec6870a6e1a029bdc0430a9d4de61fd80d68a7b14f429f84c122721642819c01920654dde1b2839b02da042c1c4536782964d9a9bad3730a9a152c2319244a6e714e4712924508d615429b8c5af0416164a9b7d2450a99496e271925b09cd4db61158139033146668cc854c9237246c2af856d11f14d7e29b935ea6d7084406b41b9821a06e29b4d0650a1e125a7f2c3c11fc94d9e09b8000a6cb0924882c3bf06b610c261ec695055a0f146848689245e30f2684c36d22092d963648d08896f16642c691e509ea12dc25d8b64a6c706bc96d5361968a04d4000535f8d0e30a4793535d82160ec29adc165000148be145922ea6b30f5c80452f787ae41fa555c24725ed2a765558a9ca6af1b4c29185caa6ab12f430d4a058292213c50252cb81420792502d2cb0a99134650280a109a14d4e36b8241241541fe36b907e95672acc5525009848241ac80491d28c73) (ReplayFast.packedGroup 6 0x23441e790090f160f8436886a30cf20e240a48738909f213c0a488fe91a309543c583cb20120aaa415ca0508e11e2e09d91c684ab0f2c12a45e595e21e2a247c8dd11a2146446b425584aa17941f0882b091e02eca00854d026e243c01583671d41243e12a85e507c220ac24780bf06b603dc21d80bb0d9610c403880c10bfe10241f082550bca20ac247835b01ee02eca00945d0a96119c2a68ea30d120d94819861090570f843448fbb105609541f08689150a50345379181121e47a489e9087071e06a433f867906ce4f3c85f86110de60d3c7cb8b0f8bf60b32487c25514de17941468c1b035250042a683e1150a503412a882b14de17941468c1b035209ec2ff844728021844344837f0be63e5a472c49517b1145628a890f0a2e2392542c255161e2a1412a85e5051a306c60e4a85950a49b2743ce6921c12a1612a828b04f62a140d48e250a953796734903b1f8d2a162f28a849a4300345604c1d835250042a54c1b8c220ad49bb4b0fa10e19fc2a54a7b98922ada46fc05308e90aae15588de91cf152c8f78e248bff3ff476b45158a2a146c47343b78da23a1a155cd01161d095612a83cb07c20aac1c78689210e19f40218679277a436c164907f15e50aae16282548507022425993f484ab0f843448fbb04aa0aac1e5882b07c20edc2ff913d050629ec918914f0c21300e29a8ab68bff0a34415828b04f60a1447585ff0ff123ae2388477088e03a42ec94610c4117fe41583b711d617fc62448eb9cd240ec91a861a8bff0f2c1db8c7d007117f660e849118350ede12a82ab079620ac1f083b7210e0e3c16686791ea217fc2fd80490f56442a1dbc82b0c0a0a2c13d82850bfa0edc3fc45fd8ba611dc22383cd8c4233ec16e43b7876e20ac6248e690bf23e5a1dbc8eb055620ac2e983b707c209541e58d2118065024218425587960aac41583e106ba0d3c160828314f6421c1c7914f0cfa43347a8801904aa0f349368610879b0d2c1ad835d0ff2312447583cc84ab39a412a8622879b46dc3308ec71f2d0aae1e583e10bfa44f492b836705561b54a2c42ab9fae17f489e81a924ae3ff41b383cb10560f846f282cd24620f34121823105564a6430852318da218249184de590563f5c2fe92570cfa0da41b3834f219a51aca33913d03523ff4a3687f90c224bd46f28c491cd217e4311546d8bfa49b2a35d14f217e3d02a34ce690019519e85f8620a43b003455b45fda43a17f2155c63905563e5c9cec4b901ad438681d86229bcb14ac33080e88bfb0a1413d828d1fae0f2c41583e1056a0b0453791810c224e748708243046237941bf818b0bfa30340d493f50c7203a42389114a1c30f8421883cd21c23a04310539d87c20f2c160907f14de0a34308828504f63f5c415852b236e4e745b1824327ea18e40745465801a1fe2a31d2070c39518619782dca8bf187430f80891e4951761f083cf0da210eaa2dce6d071d51661ae86072461515e02893bca8ab014423b511598921fe26f2ce9d2229127624e8d989b9b373460f84951839373624c84a11b9930966f38de509263092a27d03b08ad2086418882098b3503c531482b88160dc441543b7876e316288ad115033d20aea07882a8bfb1a241bf812f0bf951060148019029d50a67a8838e8dd31ba429752df81824b7aa04ce59236e1ba429952df81a209321e6c3cd27d64b7a17bcf0b0b8d0b7e17b82dea7fb1214624537787c20d9434a83ad07e60d9434a9376a73b0f8434481a303421edc96f837f074e43847a29212a4df0e3c09f868905263ea418580a5018234522fec5fd1eea09849314c5987c21a2462c5231a4de10ca86dc2c524d9425e28085c6891f011403b814b071d0036006848f21b630ea47fc46311fd2c3e587857d0ac6240a587c9110ad62c3a1bbd2311d4100fe1bb803e9f9f14ac6244ee78cfa115a76bd367071139be7a1903b1791316689f8c590d2a043a601c6cb212e2aec400843a891f300c2478c349cb3035476b449d893a364a415c82b137134c607f853095f30e1c1c4804f1cb12afe194864690432afc4108af8905720ac5378a629a4339bc4004a858d1e0d9489e86d1079e0f8477383f3056a4dda53dd429071d29be3688fce919734c469686511a4120ae53788cb10562a142ae91f314f5232e465856b15094c063499304a34311bc0a38fdca1bb47bc234939c9cff39fc1e15099a0a23fb474b85c49cff47bc23490dd168e012c89691df0146030c07a84c71cfd3aee36988550a4646848f38eba9257479c49548fd8b0215a447e48c9919215b4540501ba1fa1a4c2cd901d1f0614242608ac3005206ca7f3c69320393eae87e863f25ce278c98080d691b714dc46d84470b253a9e80d829b206d2ab69768b7f21a23dc412e913b152a2ab2530d4492131293675380a3141f14942e54a0b86661af2500d1ef07863f2409881411f6925e61468fe7144d0a4e1f38d8d072a0a4c0958387027e5102454ca0111524ff45058a650d3625e43c8874f0f1e100c3648a61148a07e4711859b1f5522a69fe869b115228043c7840312f229343058a611c46146c5074a0b8c1622a652a88a928121a6c84c8a45141628bca22c45f0ff124f649e87c8a813513ca29869b0f121dbc4dc87c9023e50229fec8a927fa51141f38689105e3b4453253fda89e4ff4a29c69b0f12))) (q (q (ReplayFast.packedGroup 6 0xb321bfc697283904ee06a80c328c60d8c13182cc80e32fe440e8d92808b299403880450712052437c88c6808b01c409d867d18464f6c00c83670cfe0114142828d06fe143466984bd0a9a34e42388f90808b01c409d867d18464f6c00c8367008a23142ca91670c1a334c69c847119963e422cac071118a3072286c37f050a0da48748cd31b4a029c05f840088af47d42e5413b80e20114228813b1ed208ec99544518c12421a203c0d5080d0116038804527b6095405e44458cee19d422b42938cfe3b9a022ca65008a1764665861a808b01c412a804527b602f64218d18808b01c402280bd00561144222850d0c1e0954454844f052514363139003050a45948b14445808a11142868609091511160388045089e02f412a844511520a4e1498b24888b011422285950bf30a348a74595808a17e430840bd811211349ed404580e2196c2ca804500e23e043308609017919863068a85281a213c23b844b805600a4225913f050a50dc33092ec950b442488f8a7ba7b620ae2ec86e7a47e2a122cac071008a165432dc65b21851656038808927b612cc05e860904aa1b64861404594f6183c02242938b1a164c28793cc808b29ec306829300e2011482486f9027619fc33e8fa708e2115c67a86e6808b29ec3068071105629ec3048fcf008a16527e7c0c10186192a56fc0bd1e4a18540638ade9f2319fc33e8f9094f709540388a7b0df219f48b2829306ce3e048018ea09f23115c61193da9f03095436c8f9094f729ec0384ed78bb2400a53dca0500ad0e561948362852701c41498f69027602249ed84470a120e54475c52d0f2a205603a81a28f370b1400645959f9e1fe21cad0db0ff10a4e038808927b6111c84d8738825712f422b407180e2412440a8fff0cfe19f43cd860b0c0a0e5409593f5088e0a4c2ca8a4a8527412414282931faa3ffc1b386790cfe508493745958b2a3f1a3cdc071209220543cd8fff06ce0a1476b88eb22ae292a3cdc815050a3b5c4758a6500e2412440a82851faa3ffc33e915b1dae417c9fa860905ae183c238852b1f02186c25e844d14f60c643cd4f818cfa19fc30b8f810c95151e52d8a33142a117c2a385e09daf09547508071102a3ffc1b3904920be3b5c5254fd5a3c20c2a60ed1cf0ff1165647d80d30a1e3f542ca4815902a30743448fd0983b01c48248689183a0a341c78387025e19fc33c867d06ce346c5324c1d983a299276bd1cd27e930760389049102a3b5c36786a30cee19e4845900b27ea04bc60e51cfa82629a276bc61104aa3b5c3048ea09daf01c48248ed704f6292c8e78b6327e93b5e0389049071e0e1c097867f1dad41261459048a46319d48014c5b871e0e1c09f867f0cf219f462d4815902a47a650a8a330ade29428e7c029004a471a8e6c029238f12f49719174a2af3344258802122ad0a0e145827b050644fc2ec8bff22ad44fe31094610c353b5e5259175011212f49fa4d1ba29e42fc3794c5b8d120a0c379481580e2050c40a4bd19496419c8199406951b296c7188a6893e7086410b8a8c922f07144a0415b849e251451f815b13e517fe06880bf1dad0f2e33d8c231c490dde7ee8a4a80e30ddc022807117a217fc1bb83cb008a03ec2e280c300e202fc05d82c5071e0e1c33f89171ffa3ad462d85b097a30b14a1447a79a3612645e8437786ee095406280bb0496415c4d187a6a10f1fe4461858114d13f5e36786a286ef231c1bb8fff05a619fc1b39367122e3ad462d8a4a91d71b3c93443cda39e45e476c831286ef20542ff8255026e052c7eb854b06ee3e9423a8f310896111c1e68bfd05ba18844338ea0879b17fc09b8fd70a96052c1bb8fa508ea111c2258f3104aa1a249f789a31fa2219c30883cd11d53e969e78fa49faf19fc9ff437788c60dda750c8a914d120762498d948bff20742ff4c5b98624e0a2ffc5ff14c9245e33f93cf0a9523ae45489168bff09542ff828505a63f5c02290b501f20c4a2ffcea10516316c66983890bfe053c088810d22c22be484386090516053c0148255049e429c47591f5150543869fe87f899a73ff491f8cd298b7421c30790870bfe3a84145852b0c12316c24488eb851a0a2c13d88eb142a436e1628c4898b700a40a78c5b0711429e24690b31fe203549c250878bfe015a24ec49d17f1400e801861a8bff3a8413d828b0bfe389452590338052188a7a8c0d1017e0d8a750cea1071e3d4402182551faf093c79189a311853b5e1b191cc9d4717041664ea1870e0e3c1b393671d0f33bc5254d398916429c74349038c761b0247bc9031222156c47b4cef897a4e0a669c67d150a3ff2668c4b121aa0002665c4bd1495317e16e946298b719fc60eca4b0c4712f48ba45058a0a188a60dd38f08612b7e2ec945f04c2192a542c4b30c4129be1608430932b34e42c7490f92160b144d1442f885e462a022c04500ee010c1c74291a7b209fc14893a291ff2ffc79248dd88e2519246bc5010a5d0f86730827683831ffc5d28493037e2d3c1f081c11995234685788fa8f17317c62d8cee87c333442498cd2879f2b7c4ca857711350f2e8ec945a84ab1e2c1e583cf04aa0f8489f838f07120afc1b488d1087610c48428cf7033a42d2468c23923b11e2e1e583cf04aa0f8409d81451cda01dc06080bf06b610ec21886cb058a44f420443cf84aa) (ReplayFast.packedGroup 6 0x4c8c2d188eaa4633ce49289230a487293494147358d8e454425f873501a606d291ad063264612ec2d28bd722af4afc06b483f8cf219f498b421d88261a2410e8365107e455ca1651f38ff215a458451e1818a4bac611816d21f1473e15a8f7ea39b419c7f18cef26cd20fe10e942d281e1a241b28699107e2aca50dc365075a09547e6894f230d20fe2e982ad0d2a18d441f8f75090a18fc579482d905a286a8dfc69307f60aa41d6462384f64b8c3118e7a9f274b941528f9304d94646349930500ad461e1d89163862a0b328adcf2500022ef430d86210c7a0b728abc695055a503c2e986812366050c5b1941aa217442c2ee80010d021524884514b9d2e196a8a1ce4d05992e7e5cf8dbea27f419c9be8fdd1d123302862d0c51489442e23190db977a484a862c69326fa4e0c54d82a5173d430e34990ab9e4a1a048d982a51c4927ce83389f2a14f0fa43448ed114f5428e28788faa0f341e47ce49f7a5c627da7ced2c121fa166c7f383fb1f3a3e0a84dc67b220d422e25a827b227e48bc1b2868925fe4b8c0b290f91f8645f48c350798d260d9434490fd0b363f9c83693091f064b94002827b21e9415e2cd906d152a4f6c01580190059402e46c895d11b238c6364931c88c31a6c3c4876f1c6217841378ffb1452118450c4ffba5b2284c982838b1f2f19dc7c2915e90931a4431a85d31092378c7cb85a10c020ffc734832d261929ee1f48255017a29ea7cbc5c1237d087612a88a911b20874a1649878a56261c5204ea38a6e05246df452d8a6e40cc83388d90d22174c9be836726ce1532209c255077222a475184130a5a0ee446c86c70c520954344931f1fa23b9c1c08f390cee19d42a7912f0c363cc486690aa8a5b09541dc88a908263a8c7c883b911b2418c363862904aa1a242969101070215442a6846b0cee14ec712945f23d61aec16d8f548a5b1b1c3148f390cea0b1c33591491bde14b42d480c1036a1cd27c8c3b911b21b1c88083811fc5104e75183b911b20f442098b3b1f0322ec2b68a34882709541e88ea308260f447fc845900162ae2464d3090a6e511c30844138d361e443a7841311913df625a93d68827291c45d89750826290210ec6910c6a08747cb4f398d8e18a498886ba9e470f445434ee78a4641e2751c3d111a925762cd9273228650e210ece692215085e10e821712b9393e22c92269c0330c49eb464d8c9a041a4f9cf2526f9233646689f31285364e92180d69a7343140f14d1d87ce0c4a665cec31c8a07a2045c08b02f22ea246cc04507a60f4484340a99e96512a022c0a90c1e011460e44519fe2429c0158ed6808b33b405488d90c1e011483791f2808b2364676814304aa011422882c50715114633e940b18463a82022c255008a02a467681430c162364665846b1d160f9c1f4868908a21a5c68e941b28160e2c340827b1cf617744fb8a4a9a3b415c92581989997442466548d9815233b40a1860b11b24644a0d854c91b3050c2a848d391a649d446c4ced99da1fe256fc2012145196e8f3824b0b95151e2ed854689df434c1b140a98ff202a433044579e8a2b7c23840a981520a34022838508a21a9c308826389de1532054c04504c602a41c586a71a3902a6054826308a2196c0228a650c1a0f9c22b8e0108e1115e30683e707d21a9c12a814308ae1a8c33a8d3917fa518c7278ea29a731a9c2e585c70a0223ec2d584db186133b651f856b1185334e7fd87b68cb7196c66986608cb7098c022865b0cc328cc2ae8a3e8cb71a9c676854a84c7095469c82631d410df6237943c84c701141f386891dce1734131838b0cfe19e41b383690cc1098e77385cd08a202a402283e70d4e09541318fc71e8223ec7e783950b82140c28782cd1cda1722131c051008a0df47738d9308a202a41f386a704aa111c23984db095e12d41318e6d0b95098e2e6865b1e46187413182db059a3d447628e4d27a93c8e3849207054609b232dc5cd2532196c62f4ee788a21842700c82b28a9364e228868923021844611846f08ce3ff41c585491e7134e612a8ea108a217e43084cfb91ae171a22bc6a7028639b422b4cd3a5e60e2a228c2550c1211447504ccba836153a228c4510c1230725a5c5d319f640e4310445196c647cc22840a994ca02a48f44adf88ee19d43734a85a41e415452540a9808a02a413d828b070a0f2c2a649f7896a3f0c9e48f7d272925c61e5854e815302a4532415ba7362002054c04507ce02a40ad838b0d1219e433f867d0de612d452548c58c1a29a20adc15b14c9213e5a584e882b7056c462804501522ffc12a83e707d227dc097813f1e4a25c436e8075109e1b9ca2a860d183925c602280a9118a09541f483e702b627dc09f812f12e22ffc79282cd1ea2434c0b98e4f034127de1278f232882498454b890b1346010c03b89f7018251542e68c5e93ef1b748fa84ea92e3388447f945f0666518a462c60902b63072427d14b09d5056e12a804507d2056a054c0a914c9210e7c78f49041e163a054c04504aa0fa41f3881d0c1a182405445479e4a2b7c043945e8153250450a8a3f14be11fc2a3838b0cfa0d9c1b48d3918be03040688e01015206cc3ff4547823e151c0adc1431e46056c461481d8ff229a42b48a3e8cc318148a792991a36317c023865ba1a60b322cac97113ed143694c8d1b00e6)) (q (ReplayFast.packedGroup 6 0x3040688bfd00ee29b2033c0510d02043c37382a5230e09b42a084ef00ce0404951426b851a0ee47e685f900a20d947b9826b028604bc6c78f6928d509ae3448365051a0ee47e685f90b9a507434980510c16478c7b98255223a3a1c233936711a2030c03b813a834b069410e828d247209ac1f488d90d32107c418c6891da2015a0d2c255115208742fc826b08da478c41884651ffa289c09786e727ea1a9c1e8828d083e173430588d90d1229ec30e861b1c420b6c26d88b719ee06940c68cd30d8122de34c88b7032a2a162e58af294f722a42e686991206136c25a806d0d66170c57949038c7618f430591e31e82388448180bf00ea05cc45b490380c6035c9a58532916f450c0d04831843a0a34135841f11a9197e233936684d709ac1e888d90d12197c1c0941e8cbf09ac1e886991e463f8c7c046238a9a3c8a2ffccd719a901b675f806c852f1b2433f86790de6111c96c84bf230a034c77a426b843a0954454828d0bf209ac2e691e30d120a5c7b98447089219e4379426b843a0a3412a88a90c1617342fc91e311b21a24135837d08ce0e2c1c381430a921a9c3408d01263a118622b927b01a6070a22bc6b322a2186a209c4bf230a240a135c21d051a095445485f911b2363c73e826b07160144a3590bf05ba18f47e3426b84aa22a410e828d0bf2363c94c8e7d0c1617348f188d90d1219fc33c86f31a36111c028940d008e1a9c2ff82cd02e63bd48698e4d1e1a333c0cc915117ca22da10ec21d0c0e09aa1e5c689029604dc8854315a1fa18c2135c31508c21a24209836504d6188c1e582b504d6104c230836508ae3f343119155026e4312311c4610826115c135868906ca050c7e6869304f644fc522445784d620c21e5c69315363a248d8431594ca09ae32f8623062a0a2c13d826b08c2104c12a8457121e04dc1e5490fa3c21b9a1e5c31508ae09ec14583cb0c46505a22bc26b0cbe188c18a828b043a11841b2841304aa1a24228845717a22a1453d8385152e2be4127890e950b104c10e868905160d9422b90171d3a1a9c5424bd18a4614d475d4a85858a2a1432e8c4918052a16542930e94db1e4c541465f862a09ec135828b14da0f2c230841322aa087432f8971070a04dc5e84a6d8c46235237ccf4b0c39197e23a916d217e3b5a095d2e30255188e1358461062a0874209865f0c5a29b45258663051609ec12a86f925c6276c7c3862294db0ad418a465f88c2104c18a828b056a197ca2f861d0cea342232fc461062a0a2c20982b50cc609ac13d80871d020eac0b2862314950c56536831508c2468c353836508263dcc7e6826b043a095484d814b026e478474386e71e4a0a941368f17108a197c32e82cd0dba139a50dc3651ee60ec47768a1a94db0c5423084131f9a09ac10e836504aa426c0a5813723c23c945368e8722b6400c0158f92a00746cc33b9003217e152a8adc5c10cba517a743cfcd026e052c79283651ee6095429b903326ce0a9413682db22b529b623084131f9a426c09b814b04aa09ac18a91e11e4a0d947b991a30d4e08745368e87054a46cc33b8a4b22b7276c6a983ab041e3e3c1814e8788c2104c7e6909b026e052c12a826b062a47841b28f731d0e000277bc6a71ded432e15489daa1370c5446a46e79e4a1b9c000431584d6104c3448255043a11841b28fcd1ee648bc0a1812f062a292a7c9d2511fb13da62e08e81219a458c1d543158df23c947c986771b7e12f425d8001054a09b416d89db07560c540b38bd70599276e4ed90ef0b1d1be684d8c228a3f517c0438f2526aa0002135c21d08c20d9420986890d26448431486c720c647ac35d83fd04d609ec145930f22b63e7c15a8d091a0109ae10e9063082611841b286891f9a3dcc135851f029604dc861451f8d2647ac1fe86c70c521aec83191210d32498416e8f5d0a0e035c5eb810700ad09ae7e6869323d6418c314912106ca0954344922f028604bca2f915b0b8245f4135802b246a1502230c2551152087446c86290d8e3da4987828b04f6118483184130d12432c9188e250a3e1be476b84470a9548c623088d4a1972364363868921960e1435550cb91b24ca412a931f263218a4363930f0516418c1c483e92646188c8b992db0b123d749e3826a9ed3118410e88d904aa22a4363862908264c641c58f7311aa052c09b945f0b823c5e78b835f0cce196c6804f178cd647d41664cef8c52418c0a581371e4a186ca2f86c704aa33bc99184bb26ce169416d8bd701ae19ac41fc0fb05991be6363862924623ce43358675219a44ba230c21d11b2095445490630d8e18a420984610286506c98c86f9071609ec145930f0a9e20fc28f85ab219520fe1459063265245b43114461843a236412a88a90d8e18a420986990d123c5c7b4925708c2005c013802b06ce176ca2f838b0c360b6c39a8af308ae490a230c413043a09544548f171ed2236483186c70c5220fc1c5813f025e517c0008e81219a0b7491f8f190cd603047d884611539495e46c8255263e2bca78bc21d04aa22a420988eb91b218a4363930f04f60954344883f0df223ac28f8f390cea44bc81c8e8101a23c6416286e10f6d147e36386290a46147c92b912f0cea47ac78b86baa4af40e474080d10b523c62475c27b265223ac25e8ed691d7095498f86290d8e4c3c8318e7b025e) (q (ReplayFast.packedGroup 6 0xe1c0a7812b025e04fc09d825506f218a483188eb28be147c7928e2105b648d430d437d947a293c2ad8a3086f30e1c0a7812b028638c4579412b825609ae09d8796825705bc09d87970256053c917837d071204ec169826b06f22bca1c4c255263e41e21bec13b029e04ac169826b1f9a48bc1b291bf20721a4c3448f39056a1fe468485f886f348bc349836506f217649be437986ca0e22095c14f02760df41ea84ef1cde11c41bc850d00e60b141c5867f0cfa0d9c1b4910702560002286c13b0a1a13bc3078e6f0a560f541be88dc86f304ec27783d50ff20df4238860f0a1a14ac737879b02760b4c277868b0a1a0f543fc860f029e0e2c1bc836706d201cc36185f9a8be18945218a47229a2862277c50d06fa2bca1bcc2d304aa0e2c1c786790cfa0d9c353888b06f213bc166450d8276053c72b850d07aa1842286c2d3263223ac1c543d586fa04ec169814f04aa1a2414685cd0c1617e45138d8f1cfa19fc33c850d09de3d4416480fd1f150df67f1813b029e0df416983892632053c1ea837d0c210e26169868907160e2413d828b0d4e232436192fd0bb319ec2ec84750a9d232633b86750a9e45b485f853d8c42186c31e903886fb17e48f1837d144d085e9c88bbd2705053e09d8797029e05be0338a62829f232410b83690a7a053c021836502de04ec033825511e24b641278797134623da464c53d042e04ec169931911e24b6446687078c1a015a311d3bf088e3d0229ec21706ce47344784379817e030c93f421782761e5c478821704aa0de429e805686f3085c4789191042e23c48058056842f23c409d8fff00ce095434485372066419c4888707235e04dc0a58e7b13e6430c792868b042e44bc7108cee842f2324127837912f6188c49f821714451c1e4788537206604ec1c587071fb92446478813b0c1a0a347fd82aa91e304ec46ac797070d23363cb8610837f06fc8ce8b4e91170abc7b18a0a842f085c5a8453da63e284c2cd8d170a7a2b0c2c693ed2271197e3598fb28c47226c474888b269e24421bcc24f06f10e3600080c71f424d0a09dc06707a604ec531437b8b420ffa114c6c7169a1f1a109ce351d5a1af20c7c3ff2685052610186be82770b1c16183b911b20f4c09d83e71a4a477468e82d905ae08a404a809b071a0dec0ec81d3029204cc800943122323c940c782130c450e361e982c7058604ec03383b911b20f9c1c6867f0452477416b8d251a3a025433e809b2466123c06b84b9149108a616382c3027634741dc88d904522e8432f88b78c5250ba32fc22907a20b1c09d83e71a4a477416c865f116d113633a86ad0c3508a609d83b911b250c4161813b07ce0e341dc88d9089a4b641e9822907a20f4c02b42298452184232fc5f90cbe447245bc3d30c210de61bc898082770ee446c83d302760f443448ed105551b0e16e8e8101a2035431e86c2844b089430846c3a5c21b0a1bcc94314e623345a8413b87a20f4c0338a4911aa04ec45b83b911b20f4c353801706f21af474091310c210de609d88b7002a0fa4344806707a629241bc88f10a6e3c8a478c68111e245d2496c019002e18f431d82dd097e188245bc3b911b20f441e98689027622dc79c88d59f222a1a45bc13b06f20f4c22688b723024df245bc37907a6188e31186108d63187430f85d9097d1abe8b986be8c471a247b685f8889b0f4c1c3c067149104ee33b838107a6188a033c06704aa48ac45488d90276174c3488635070e0ae4992438780ce0a1412a922b115204ec302905f11b2181c3fc83e70d5e0e1c1698635255a174c348831323aa312c0248ffd089a180415e800c8d5f019c12a922b1152236409d85418ba61a4431a82bb2649112e1a282d90a82051480080e90966112c88f4541a7e207a228ac4bd1b7d12e62d2903c891f12e41e6c63b0c35084e35686af0d62186c109939c843b3d5435d413b80ce48ac46c94310d3218440338255245622a482f88d907ce0a1434485f90b9a04ec6c6841f08ca11b49fa8ffd1ffe0b1c7d492ed09be08749de413b80ce0a1412a922b115217e4305905f11b20f9c09d8051091e0e1c7d2836706d24a6485f8fc70c7614549e883cd0a82394434c883195e61684496454187ce0a1494d8fa88a2b0954033922b115223642fc83e70276123c82f8fa50d3220c2247c25500ce48ac45485cd0bf2417c46c83e70d120b1c1bd8fa923ba507416c865f1fd608767e386ad1f7904ee03394430275069628a848e827708a446a4067843a181409d806714c904ee10e828d0276107c0d283b91f9a15042f68d4b2212173c46a922f025e0002425cb470092483c05184e30186212a2a0c21d0c16087414681a507723f34033813b06ca1a4c96e88b7025e1194028841f1ee61a242f486930d0215047ce8bff21ea000245bc28d07723f341b28693083e3dcc34485e928ad04ee0338a6500ce087414681a507723f349d686a706ca1a4c8df813b0c164d0c1fe89d92542291209dc1a506ca087434486931d7e0a341dc8fcd00a2019c7b984730d123afc9c88a4480cf087414681a507723f349d686a706ca3dcc12a868923c617e42e6860b00a209ac20f846500ce19dc34988b7025e1b9c152826d05b604ec0c683ab13b6292a09dc2db054a1a6409d82cd0c9613bc726810121ae3a5c2e48af2916f01449308a9718be) (ReplayFast.packedGroup 6 0x17346c78e7d071e18f449682dd28d50f2e3b49237094a0f2a1f4c65f1f8d0f4e16c8a7c87a318e428f43cb8c4a3f1a1decfd515a2030417243bb94fe2bf44cb8ac928562a92036c69700d90ee60b38fbe871f44c47e382dd01aa42ba1c5c0bf1bc10cf616c833c86d317341b4438985060c2c0798310870f1b0c17143858d2603441fe934286fb278c0958f9b0b950dee09b8d2e86cf478c14143658a06140436042d38ba64c92153c33b232d0a6e314851e852f12bc06b428b9fe20a2a146c6b70d721dd2145d0b30c3d0a169268da4850718f431d80d684f71b2c1fb864084d72b54563857311d109567ed8e7e844b19f414b914e8297284c7cb9304826f04dc2bf8565112904de44c856d133504ce3148f5d0c3619d410b412f8b361b242e140bd87f206ca033cded207101160228609008a09543448133025e0e1c03388d906ca1a541568c0d075a0834975840501aa0cd405e8d23187902f61b28c0d0d2a0eb4106816d022614fc4ca4067817a019c097838715e6011429b90671879019e09980bd06ca01141568c0d0d220eb410680670d1209ea05ec12f026609ac5028133070e419c05e8137050a0f9c7ff82d317120d9c751828b280d04de1c38fe30d120e1c29b80450d220a0c9a89067017a04dc0a58ea3044a3ff4145c4b118610a0e1c3852d008909ee1458cf0825f04cc02282550d1204bc1b28695055a0eb41418387051a198c9178d090536286c975827b25c63a9a14dd06d1fce3eac31a901a851b0114097869506ca04cc15680670d1246c4145c5d314c50a0e099812f06ca01141568c0d00ce4aec7c783870a6e457c5344225808a0a6c348868927021a0413d82a6825f095402288d900ce04bc53181458d9218d48e092fb1bc60b5c1bd412f80ce0954022812f11b104ce033813314c5050e0269424826701141dc854111b104be4248a62817b1814022c0bd07a601141f4814506ca1a3c33192cd077a04cc8e74045844a051414682830516050c1c4812f017a1a3c91783d324560d9496e860f0c1a01143448385054a0ad46688bff06f90e1605e868f245e0d9491583d30c1a011412a868914360eb413d838525d60eec72590da871308940a2828b02860a0c1c480bc828702f4347836524560f4c3068045026e050c7bf82a507950a2e1c78144844b0a2c1468283008a051491580bd0d1e183c1e9838f071248bc112812f070a23fc0a78a1a87131a3c1e9838920260ad41c5438f817a0f4c2ad428b808a0a3405e81450d1e183c1b283d30d122ffc14581370296050c855428b817a05143078045051a2ffc915882b05060f4c7e6827b051639ec4fb8a4a851b051476980bc850702f41e98796844b0a0c62d4145817a0f4c3cb88d88257278c27340bd808a04ac1f4806704aa02f446c922b0772198c96691a3028a04cc13d890f166102f60338a6302560fa402286891da2089412a83e9017a0a148b2871d01424bb42259312844b011409583e90d123b4485383d100ae04ac95d88d928660892095c4ef02561b1c88c828c871b1b1c31490630a4e512a1c0c6930bed0df67a2837d00022ef4908925a86fb00ac152884b04d90a36033812b008a0e041c3413b86be041a095c12b0276011482f83e700ce0df4824828d27e90df61698fff06ce0114033837d28462a5c524437d80ce011482f9367051b12c4524413b82760a349178067070e41e41c6814306f90e3609d828d070e011425886930256019c40c8fcd04f60d94513922f008a1a249728e7b21163a221b4c06d0bd90a36308813b04aa04ac0228067051a0da4097838714c6173425a890321ad0da6146838f0d4e01141468689144e25e433f86790cfa0d9c1b4846508da346c1c6413b8c220114146813a883f11b42f6412b858604aa10bc6c704264c9c09f412b842e09541e880670256015a1c0d32914c504ae0958a48842f019c10b86c722020e047f18a48842f085c30843d59ef21b0210bc04507a204ee20f8a8682571b24982859b142619dc0e181ff0b1d011609583e90276143402283650cc64b348d1813307aa085a286c12b07d21a2410b84458d8a1aaa10ec0bb00ed085e0338a63025604ec10e8217088a01143318738888b085c10e813b04d71e5c5794217843a04ac1f4813b04aa1a24135804506ca4eb433192cd23460514099827b23c24f6c525802d25fe12f410b43d58d1e473a135c12b0276415c46a421d940a04aa10bc4711e861112095c13b02560114286868f0c1a08741b2868904d60f5410b851504f60a2ca1a8e1b21aa4b8c5cf92e48a2b04ec09580450a2a14321eac0450d1e0d9412a8fcd04f60a2c15a83d507623d1c7c7915284d704ec09580450a1a087491582550bf21e6c464827b05160e1413548c9808a145628a91a28f37011429b9067028640cc09b8e7b1d0d17e609d812b008a14342adce9d0a2b1a9c849450d825613be0338a6887ab4b8c9758d4887171a9c8d14389808a0d9450d83b1070a2be21bcd14b0b8509ae13582b5025e1a3c1b28689075a4bac74083bb1e4a2ef4310426b8d1e0d9457c8e1e843b04ac525416f98be0354468414f854a0aa462f412b82761e5c0b7813b0f2e04aa09fc6c70c5208748f5412b829e04ac135813b1ffe0d9c097813f20be000433f8515070d09ae135814f025604fc1c383790712050c033837c86f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b6425c837f071244c21bfc5cd23c60b641bf43bb86c614dc0f08115229e119c34c83eb0b9a1e8c8f1806d0d0a39cc3028b5d0d2e0b649be8001023242ec116899486df182c22c806d148e1c0c34d41e186de0784522436f86c60784022930313710786036914f08b20784305836f0d361e3c2018a470b2a0f2c520436f80da04541b783638d3201b457941e1822a1a141f28ab1022a182c1f2914f0b9a0d8c30285f711a20eec0b780d50186034c6758d8f117e41449a68d3f231610bc00e81e086c70454305806d07ca1a1435586050bee0d8c1b7c53724310d8e30283e50b9a453c73e8d8f18be030406a834b21e6480c22390bf222e011c0f481e1885a0b32036c68503c220bc0f08685022a0fac76880450d32478c8a785cd07a60d8c302837f1cfa0dbc036437f8f464f121b1c1e1022a1a141f58ed107a617348a791e3008a1a6430283631cfa246c1b7823b06fe1e6a1b1d1a12789078608a81e10db622a20f0c1e1022a0d8c1c7904d1f010d8e08a8685276217348a781e10c16011434c86050bee23440b780d50186363c1b1904d07be4cb20f0c11503c222a41208a1326b21df4891876911e507863058e31008a045430586990d361e2439f873506ea047c7f181e0905f3c74454479b87d648b40f481af01361a5c8b580008efb01144dc47698a6e4e2c2a790f120a203049e941e18d0a453c9d885cd0c0a17dc73e8d8f18be030406a90d321e6414485f8047059a0f7c11d908503c216248074735808a26fa372c5ed28761b92381ca410796286236dc68527610f2e3c784030f121d7c1e546898a421792331c6292261197e36b85c7086208442d8464184923d2a0fcc6851ce504560fc81150f560c641a7860516ba38842fc82cd07ae34022fcc6851e39045630581150bf220bc08a85f903f2500c36b931d0ff215d457445f9808a07e408a85f90cbe1904582465f96421b5c29b8fe322ba3fe465a93828bf304542fc8b05008a19067f1912307d117e608a93fa8ae7146c2b945f78b9a388494c82a328c515ce55e851715ad14b629687f8822b182c30285730d32045434b85f715e61734342853726fa17e4068918928c517e67c689948bef045452545738c0a1a6408a86970c16453c2e691e303f201142b985f7114e2a1c24780471b5d17de342846f1fc614dc9eb8843021e05344568ea50e7515ce30285cd11a215cc06988a71cfa2a1c0b98247238915ce23385cd11a213647e385ab22a23f4a26cc5030a1e3f4a08ac60b03f21a64365811515e6115e98e838e87d313642bd89c6822b07e41f48d0107ae453c36586050c16011408a8fc7226238844c391010a6e3f8c25d83690c82197a08acd0107ae04544c343e9a29e119c36586050c161734342931d1da2188c710857307ae16dc20a842908ae172c35e85110c4a1df44808aae86d310ac1668e6d0a9904561f484bb0a6e11bc2e686850bf20454118c2310bed0456320865f03320da47c781151f2a0c0a32fc53710860682320c2c900ea4cec21845f99fc6053408786b3234917de12183668ae7453c23784670d96182c8f186850ada0fdc2118425059a172c7208f0b178115b631186cb08263f1c31d856d08620d6c762852f222515b611a824906cd07e645486050c16453c0fc84690b9a1a64579856d12ba156a2b6c8a9229e07e42348a988ab712d486b88fb0a1e034c7c14515896a435c90a82d900024b8c2c98fc302323e52286c4e70b9212bc2d080d684d31b6c7ad41f983f209a4559448f9cfa363c8e3847288c328fc50a847f14bd0da60cc8f8f0e060c0a0fcc3691152453c2e681f90d32011413486850c16181434b937d08c2043c7f144618a6e0dbc8ba82d903ee12ec7e78e491ead0da6525826988c222a434c826915e64c7c71842699152453c0fc84611b1e011473e836f114e1a648a7862305ae09a473e868506d22bcc3648a87229e188c16b8e7d0b9a123c00c804708ae14348bc83ff1f160d9421c450d95e61b2454388310b8a09141b38dfe891f2bcc364914f1cfa363c2e68473217e123c7e386b324f509a63148269088e3f1a230c1f91152453c22c85cd23c60114233846107d23f8c59d84a5023e340492282d90d3644bc3c4873f0ebe0dd44e584d90af61da44e244d993c215a44e4446188ce22a42e687a323c61a149df82d705b209a4712800108c228d42b28a4088c31b242a6936f08c2043a1f4c5370b9a4f7c1f485931f1a4df2134c6290e6a3f1a0fcc60503f1089611982451e9507e630581f88307068c0c1819e83f308940fc8ab2844b07e4022868507da3b443bc41f983f219e402288a9229e17348f186851f92119c237822507763f8c08f810f000209a489886250d361f243c7896d138622d44e543bb91a205bc06a826928c5089634288a903f217348a78fc908b2011411284d883f322a42e681f90a2a0eec286854115d90eee28a81f90d361e3c20183bb0a8315d43fc4515915217340fc85148a5b15ec58e45158d321a5c9be91f283f3145434c8af30d9229ac416869b0f1e1e44201874f154e07e45518e228a2b0114454914f08b217347e484ef09b31a6c3c4873f09b2272c1ba811f1fc61fe42b48b0689b31a6c3c4875f0ff215a42bd8acb12aa13644cd450d896a435c47d8fcf0a06018a277c3ed2795112e57b8ae1154211fc5c7438fa29e) (ReplayFast.packedGroup 6 0x1aac338866f0b1a164c86b820b0c5a3d2c29393ba9223240c4dc89bf11ce002c22c89b3121f1b2c1f184b50d564154830866d0cde026431082d72375240e4818911121e41c43e4811f001651244d0490fa0e2239c4ba8e2f121d244648189b911ce1a6c3c4876f1202243e7dc92269207240c83887c9123a04a44b949039796240c8388aa69207239c4dc89bf12ba26ca480d007136623fe13989748c8308d4320462ba0e61e7c90f86f50c56092482148f7809e3cb40a648f39e624562478c04504da239c52188f10f92047c7f1826d11ce2a72478c26d11ce26da2fbc67b0bed23a636488e8877b0ef4a1248e9a1fa1a4c14186bb215a167c9bc48e7808a239c47489af1432002ca2887c88eeb1b4c34990fd0c52418c3ba48eb8ba640da3bad1210eea1aea474c8e711d21f2450b8129126123a602289ae91cf37743fc46f981a20cb437c48e38ff215ec585479b8ff215a43cd4137826e41c469948dda0e2266a46cc3f511ae4192469c8e311a50e761fa869320ca235c24b83bf0c7a0aa41ce933c91af0efc15692851e0e3baa46ad07112f9234634d8a611641232607d852e917f0d6c1a581a901ad18ee31d8a4a916b15348cc854b22da053213bc10704ee148499d48a78d92444a44cc5372065225623488e68d870054361400987260022425c6d725d1212636a8e94908719ec68343218a120c82418c5391d690d1e05d8346905f33d49db44d187d6134240ac01326d91ca60228f268e1b01248fd43098b9a0c2202ec03d00b9081e0e782068dc70d5c5d846c3818a4f22016d08300591a2606a90f2824b06f40924663837a1ca2004c31f001118ee99f8fe28abf090c218451781ea3fb42968015218113be8338c52896f41ac12083e50d9613d4294868888af41ac25b8d92877311743fc438fa3da2ef21c0c541140d09b6302806c820342fc9d7406d89de115c080806d04da20443728693148a119c23790671f6e412c7da937c820301b413686930d0a478c8a785cd0202115c23784671f6e1a044178e24820313bc1c7826d229e173403683b90202478c349868508ae11bc2338fb726fa1a04a0e86230d86170416d8d010a761a4c9be83c51e020e043be90c11a7e1a9c0da863b050608ac40a4457871e1de21dcc5cd0d261a1436391210cc618a430d86bb0b0a4f048c4426d94ca0e3c6808457229e11bc8f1806d08ce3edc0808699071e13bc30586d9237a17340a783c51f4e3ddc6a48441077209b222bc699071e015c53281010d320e3c277860b0db24f048a785cd0c16157c036438f88ae1b241c7860b263a291222bc38f14c90ed609c8ecc871f13bc036868523c6453c2e6838f0dc61a4c76890fd07d6182c22b851708de119c15d8cf11f6e0ed4340877d16c9115e36484568dc70e3ca0843d3a12e172a1c7d14f23c613bc080806d0d0a08ec1e98ed10d9243f41f586e3071e363c73e8fe72582166c54f863d0c760a0c01680fb1db20f149b6920105990f4e277860b229e0f4c559455f9b1e39f41e2814f18be035486988fb059a01cc85f43d3847617348f1846f08ce437c09e8fa7275223441e980d3213238fa28bc6930d0a453c2e6846f08ce3edc861853b0d0113be2778b0d09de145c386806c89df01b428b86930abe0404022868523c6453c2e6846f08ce3edc340937d1c4a188c16c8f3909de34041e28986877b01241de45179e0601b42e6855f23c6453c233846f1f6e0404305869b0f1e100c5389411275220bc54487f90ad22b3c2b485171c46267a417c2a525791e6e51b857b1411157e2af806d15661de49808a288abf01b4559855f146a4c043bc477d9e7a1da62c2861a8bef3d7c30d445587ca0f041c4c239087505be33d943b0a9d0406036845507ea05bc7f28d0126a6182c080416f80da115424b869307ea1b2c0b785f70d3201b40b7845507ea4da41c48af320ca34041e084310e06396a386d01b14890406747810123a51c0e9eb8fe31ff2111c9c846db8a9a466459e43cb87820f2a1ddccb307762af22fbc32906ba18146664595802a051c874456da726105a296c24107ca4e22080c10111ad123e15c920c88ab05bc53243cb87960b32216cf071dd60eaa20bc24127f24cda1cec3bf0cea19f41fa91bf26850e260b78a4502de01b480d8a6486ff0efc166839d03310da612391b882df05bc342806d0b9a0da48a7846708de478c7db8d01082e0b241bf83c107123dac87d441782de01b42e68369229e119c23791e31f6e34048a3838906ff0f041bf852c87970f042188191167d0eee2b48b10871314dc9be869308aa26521bfc3f50d26125c83293bf075e39d4107859686df083c181436982de1de21b1c22d228905be2e6806d0d0a1b5c1b18f1d0d56182c30283bf02de14dc980915d029e49ec1b4859d0b96463441f852e82df0efc302860b229e119c34286d70d563c742e6837f029e23440b7836f01a6009c20b8d53115a46345e0437f877e0fd42b6436f877e053c46882cd01860074456850117810d8e34293b10dae453c0368363069e0efc1f183131c3a10ea1b1c685276217348a791e300da182c302836307ea4b041c743639b1e0efc0a7816f18be123c1a58047059907861fa8693131d0456365934c80db078403688a90d0a1c32036d14f06de078408a83630d3201b41dd8537229e0fac30591bd23c6)) (q (ReplayFast.packedGroup 6 0x4f466c44f5856a1dcc790443793c6035c728809919f1105e0b383ab1e0a06821bdc16727410a9e0b391c504060eaa149c09f028211ac02a40e988c603a4259944e851b38943438001260e118c07484b320760a4a117c6c70c52414c8f586bb0422149a10bd10723ca035a09bc08712a5032e013836b054a3dfa047c347026e02841f582e7019600d40de835325da3b7413382170c9e197479a82c3058a2e545c08b4316a62e1c1918031011d085e09b80cb068e0d4c976826f15b2434209bc0351152032c09b869b0f121dbc1a38217096a197486b867b0cde164c79a81d71f72415210bc0450519077633b867b042d04de0658137006a22a41a3869903ba0a9c84340a9845e08fc054433d859230ca153c04507be41bc36990530ff20d341af82c909ea04cc25784df1f5a14320eec13701960d1c11d9356826f1de40228137068e04f497740a98d4e07742738089095e02a2065c37b006a22a41a382a707d6032c1c0431d81420fac808831d03c90a9e02282a70ff216042b4898520e22292146c28d0d350a9e1bd8347067a0a9c343813d0aa250fc66542a7867a144401a8a6b105a0a9c553433d868e0dec11d85cb0d4e105c01a88a920b21b2455484371495032e3438831019639148688f711872022425a8f7704f2176c19e40cb90620fac5d59011019604d47bb88ed0a5b0b6498944f5a8d2138a268c4b524f110de25a85990b3a139c04b80d71cbe19ec79281af22c1106e851861a87d31b6471d437b808a0dea1ddc4b300010dee68083470bbe0dec1dd813d09a10eee1a380350d361e443a787890e7e29d45ee8bca86f71fe41f485690af623721bbc6870a6e12d45a291611f8606bc79290d70d661bca146c9010f1100d60228034845b2a54016406b8a06138a01ac03500d60d1c08ac6d72699032e0a38e2680d71a6c3c4876f1f72032c03583770069032e01a8347027a3402035c035022a0d1a01ac3470196177c27a803500d608b483083e50d963a0c71e80a12022462c086828d0ae210da146d0c121ae1ae47e1406b87ca1b2c3e09061051a01ac1bd428d96fe0a34976437b87ca1b2c050901123160434296834f071100d61a3803504720dec1dd431d821a439201ac4f50a6a0d1c065857907f222fc276835b08363e8436583e5081606f43558e830f822dac2b2821305720b241608b7d16f22d0c5b8807f063a00d43c08b610afe05d439681ed20322d9a2bfcef91a7115e627a86cb068e0e241bd8c608a6b13d429a834681d703ac72e45718f821afc35e820b06523c34200858909cd14d61f286cb13c913d62ef8347019614d427a822d047202843d5826f0d361e244dc87490f6a28ba116c3e50472314c11e822d01420d3c3d58b7f05ae035c257911f1ee244440748c2089eb0d1c06585350142462c27a8ee3069e2dfa27ac347019614d405084f48adb443476c87f31ee114b68738153002e509227ac3e5069e1eac21883d721cd105e09c8e2687771a644499071114615e42bf89d686f7032c1bd8347077613d42cd841689eb41ac12086d707ca13d44a6931b0a3a17921ddc6d707ca1aac71c866d24e60eec20bc59f0b4222fc9a9933b012e105a1ddd06b09ea253428e8c5c86f70d1c065837b014209041f293e321ce1eaa1bdc7f90aea277c83889968197032c1dd837a88131a64562922487770d1c08a83470d960d3c1c483bb18c10dee204834701960eec34c90710a5a26741bd452d8f420eee1dd8517869e145a204c0cb0d960d1c204834f071234cc28bc24120d6474c9a98a13266910261a380cb07d20eee12091d31d1e284c2cf85a1117e4d4c28b841687130f941eb83888197032c1dd43578bbe50b2065c3470a5a0d3c9a980cb068e39641ab8211081203042978e8e8a5b0d1c36b934d068e41ac36b80cb23a615c41ad834b0a5a15b41a08457096d15c61a383e525ee246a2b6c20b115512de296856d08010d5e72c906b0dae13d445586e8851b097498a40cb81960d1c08a835681971a641a380cb1cd6015a065c34706ae0f9406586871c65032e1ae935307f20fdc83585710c0e032c14684b68ae34c841fc841707ee41ac28b8eb286af0d1c9478570819739ac1ab86d507ca09049a980cb0cde452431687b3012a439a316c6f92392035a2b8c3471cd6246a10bc217225d159614191d6868f01142b2862d0ae20d1c45488e70d861f24094811f001611642a88a288d8725740058459244e1de22b2c571068e22a4473893712ba24e42b289348c5b0d1c2b888a911ce26cc4ae800b08b226d491389d28ae30d1c45488e7137e1f242b889dc8a6b23544df41b1a0de148c36984b50c5a14d4273804d01320c1c180866b24ce20dc0d88f4a868f01141a345e7929a31721a3c903068e1a1c73985e713721f2408f88d08bcf240c1a3868711ce39cc2b8c00b1c9e292a1a3c903122224f4361834711ce1a6c2f38a290ae229022f3c7890ede1b2c1f184b5121e1aac22c86710cde179c8ba8fc321ae485413788790e3a165a361c8e7068e257478e87c9166a24dc1eb8662868f0f8c47383471496435425a8ed504de0d3c3d5830b0e3a027c16b82d919a24b8c3618fc301ae3a7c6ac4347923a239c83e8a4b1e3a19bc1f186d71c5a12d48ba916123ca156c86b9215004e1b0c77183470c71247647383e30daa41cc525862d896a) (ReplayFast.packedGroup 6 0xa340f091b70f260e740248fb7080a0eba1cec79325da0c4c44789d9244626541ce41e1814a0a9415682bd05720ad49768055051a252c24481510c221a3c34184eb001a0124712814d03c2228c55b428d82a2093c308868f0d0611ac9cb814d03c2228c14640558e720ad415e82a50846165402a4423854a11ac9a043e1956e093c4a28cf2834b18641864115999e2382072c0e5022a1ce2072c2ad119900ee295803b072233cc66781a5187637ac6dd8d2d020a07bc0724115855a184434782b5057a1a1c15281150cfe389455a83e1028e108c29b852b0d1e213c90e8dcf0d4e1a8a211c1470ee50f8605283e0884301f477043e1849e25145b6428d88d60a340858a82873b2adc127894500e10966281864a822b045412c839d14c90f0e754803e873b0ab42a68147026a3c940a742599c02261a08ac0a5022a29920f0c36d1d19045615686110d1e228c52540a58116183454383bf0116078408a8685014a18141ce82f700da09648fa8469216a13aa1cec5eb0a95096634283bf059a01b47e48423241907861df808b022a231434983f5085a419208ac08b0c1a2a1c0458115055a263c12c411581160f0c08a808b03c20efc1e185f90c1a0e74156860b05720ad429a83e108de17a44e28b3087c3453c59843c38c1a0aaa0f0c08b0c1a078454343a9869e0a2497641e1855a022c0f082b505ef0f0c036405580aa44b20f0c3bf011607842fc85c1055a0e74154860d0c1626d459841e1855a18344c78fe303c22c9412cc2b500d907861df870281bf23c452440a58cee22aa045c3bf014a1a4c1fa9065085a0ae41df80a50d2642241fa9065085a170415488d726d2122c0f086a901961fe44ce839d081610c472d82051f323e6c8d480df001a45fc17b83af0f1a3194017805104b2022c7f1887e81170e445d48db1099e022c75b8d5085ef044c1d4816d24ce45b2052c0a509b2282436b83e107e20bdc2e540a5877e029450486d707c2401415684d907e60fc434a80cb1d0210841ad850514c910861df86d7200a1a5406582ad08761c9c16682990b7e0054027816d2256333c0e2888087c3029415684d907e6282474c83bf049218ac26c8a09084209041df80a5055a3a6416683e1181a110473c941487c30fcc0c5816d022e5052052c4d914123a6405283f307e2282c36b86111d220f82052c4d907e6282474c83bf049213d4052862b9cda01dc023801502da11042a78a86814b282426c83f307e2092406b8e99077e108427a86110a42106412082cd0f6a18ac3cf8287125a143c42a80a48f6b10841df82cd07e60fc4124861104821ed44798a870aa222d43c9844089eb13641f983f11412092406b8e99077e1844290891d0c5613d248ec4d907e60fc450486d70842092474c8611123a299226cca090dae3a641df84d908620d741a585cb0b8e3c3410792850c21136650483bf046a136434a82ad250a3c1c0b644d9941208d49b283bf09b201dc00a816d057a0eaa26cca09046a3a6450586d7077e301c9b284d907560b340b68a15804e005414c44d98552035c26c86110a422fb2505c35d0c210ea61d4893894133a641554a0580ee00749bd4a01a29e50924fbc54b08ce49124f9c5d1050217b23d1c67b0f4638924f2c1ff24e12786476830c93bb1a142e687a90a29275e34189d68dcb11a437249db8a0e17224ebc6c51c751f1e09e84690aa10f8606b852107c21f1a4e9c073000211944e5c2c50bd9113e7a18ff10912113c2c649c99fe231f475484e2938f1a3c7eb49c5829a1e4c01389c3829e4e9c62f49b58b9a518a4d7c4b522e9012e0258c14933b0f940f0499b940209b2381c41d0d264ce438140e98b9a11a45008d4b051e389489680e924891c0e4c08703132f11a47fc498f90624ae49d991a685db0bb46ea49858b9a435a0b7c5e902dd260629b85cd26fa22645b48fb692f319ec1b790f92196449a4b9c29922b2309a4b6c4bb27092556232846d1f6d254e2918ef0929b12f420d822c909f38ac87647bf87c60782293c84f0a55139629387bf09c918065a78cd705de3372282c5d30c72035c28286009287252c7c4493da1f21882490c79319b5226e49081231135244624b83f512224414141493999e23a240b6441da0ca4da41fa84971cb610742d44935999e242a498c94b1d1524b6187831304ba424248ec0d71e962e6c9c2491ba6d216a483249118b4a4192487c41b1f651ece1b587b2920716642568f8291f31b5c21091db1e1123760898994883b488420e4063818612bc28e806291ab0dac152825f209e4ad2469c90511c2157447c48d18d1e1a0c455c67b0cfe46c21b7c11306de1e02452c8d31731228e29b87a11f86458433e81131d360eba449c4b3223d21e64188f7708d6051c2a8482b802a466433f8f7e89a320ac26848378aba2c42416ce691e7613a23f9c56f0ff11f065fd8c891b0e367496b8da28f6b149c06b87bf00c504c60988141248a23b47db92c28f6709e496147a19f86435c90a91611b82082c2cb47818a6e26523b9c46b24b91d260b29362873b078435483158dae125c1fa936921fa4d9418a839d01ad1cb61fa936921fa3c2455546f9809e0a62374c24322091b0e2948097095518b616c822c8b2b027c896457f8a4a02641a88cf88af30ff4293457181361652149c073052514d611a91448a1b))) (q (q (ReplayFast.packedGroup 6 0x16437686f704720f5c0348199029e01541ad808503a63c24730850b1a5600c463a8c7100060ae46334031806202442668d2c80b305d403786f10e461bb437b83d700d208e40cc814f00aa06f41ad834b08163f1405c85ad0a16143c02c81f503a603ac48f81f118de34d48178d3681d703ac0fd8d0d03d7343c8178c6281d701a415c87c080b30f5c05c834b029e0d6c7e282390b5a143c28584ed02ea01bc37887230dda1bdc375875100d2066402a81bd0816088407581d3023a01646cf8d9d1b42322422184cd094d04766d58c93006240b46d6405980b20c8c76084f7191d03ae0ba81bd08160f5c05c834b029e0d6c7e282390b5a143c2858055023a0ae4075414f80d2015411c83d702ea0f940de834f06b60d2c20580d303d60844105820f017210d440a842f014e138c79f813100de1bc439182211b22102c03786f10e46088437587530dde01641a5835d029e34345af8d0f1a163b848bd8d811a21053e205806f0de21c8c11086eb0e26069c6a2411d823a04c607180e71b31047603786f10dde1c8c1108d91063e096c686805f1a15015611c83d70112141c784820f00aa01a40d040eb81d6038c0738d8881d7016403786f10dde1c8c1108d871b1235042108d8a81d3038c0738d0e80ab0b24205835d037a0f5c11c80890a0e3c240f582110416083c7e283e5086a10bc7fa82b902ea03a40758bd500aa2f7c5f58be31d5e0024390405580aa3abc5fd91f717e903ae60f8c4517b647dc5f840e984720f5c04485071e12083c205835d0422082c7e283e5086a10bc7fa82b902ea30ec0de82c1181630145e78be101d62fca02ac0550e3d01b604280c91d0a14c2026c04523c602940a78cff0f0a01343d9860d23c6059c036800108ce2bca036c6050c1a478c0b380e902ca0db4014814f19fe1e140268605069e0a243d990890c1a478c73e87a3026201b408e874901ba0c641bf414fa3c60114052860d0b9a478c0b383bf0c1618141d0814f06d229e413e836b21ee0b6c1f8836b21ee09f42e691e3079601b4074c0e915e501b60368b2487970b6c1e5896c87e33c248ab43cb8e12243c57943a1a3c6059c1df8497083a08c44884369877e059c306860b0c0a17344e1814f18be05941f8868921a60f2c60d913b093905b60008fb71d91059e022816d014a05b40b380450046004c010906b23c605341d0845505320fcc307836888ab0f8c69243f382ce0fc41fa80c90112021c7a793848743020c04283f5077e3ae40e287c482db059c1f883f5008a386c9f1816d23c6008c009829920d603240448087270a3d3c1b4d06f11e220620b6c24727c6059c1f983f107ea1b5c1df816d06d2172c9c2850301ae01d42948fcf16962c3a1b4c16d1c36059c1f9835d1e120da476c84ff1f8e184434a85d3174d0da60b383f307ea23e4525416d848e1b5c2e5836902ce0e9c1f9816d048e0efc35283a1177a05941d28e1b07e20fd49cf84fd13c62324166826f27562a321b4c16707e605b412383bf0dae11549f183f107ea0da47528ec686d3172428385b101ae12d403a8103235e06620b6c16707e60fd478484bb1495059e36b83bf26ca301c0b6824706d20d741a5848f0e5a1c0c0b38f090e164e1476389da8e173b6428785c8891f021c044848f0c4105b61df8045014a021c0108089018a05b449e4703877e2cfc87c9285029d192e20d858c8c7f051c712462b87ca1a1455845f988da453c6b645c19826128424a8c0e8b7f12545e3817b17b116de24a8bee8b2b18fc87e92e701ad0876009821c8ae7076c1f64535a30a16ac2e14505811212f49228fdc852b1e542de85b700710a0614a82810001017e02f808109e61bf227ac1e903ca0434547414380a6050a26cc0830112139a267c687168a23aa24ec55115e511be01c87f8889f3d04344903888770f5c802442d814249dc29b944d23be4d82211ccff08ca18142e6921521ae12d44ee855b05ae09647b84405827a50fc11d81e887c3030405f83fe8787080c1028b12830b25941e1817b030a2f321e1c965176e2eea1d1c2d706210e7e62184951889061e0c384a10302331a1cece751f610dbe7a1848b18fa4f0a146c1e913ca079a0f0c0c11eb1076606b8f110406488a08accc3040205b400a8029022e153423b4109995a2ebc2498caa820333945e1849319c5032e3f38ce080ab0424795400d801a1e5c155400d801a1824155400d801a0154155800d014a2344307868f01961ce434786a30d4e20ac2a580e510f204d47bf8101022a42d47368a0503ca02fc810410186de040474d83aa822b14ac1e18ab681cb252c0a68fb726b9015615588d10a9a1ce2006c00d0077183c155400d855a184407287970e7202941568055057a0ae415a803b022a0fac29582a5028e04d4000800d089e25e4189894d03a6236c690400d854a0294156861100aa0af415c82b50076045409a8147000214ac3478683121607640f08ab7001a127491d8f750e160e7c5d6840d1515078634786831d7e0e8c4d141d987d6076418941158e720fac66d8fe30a56242c6748ab70ae62c8a01dc2b505720af4156803b129612244a58c2d0a56519201dc739049e1844341803b1fe23d0c244870b1f6624d201dc24f03c20dbc01d811483c314ac1f04055855a184434782a9054a029415e82b9056a4bb402a894b0912) (ReplayFast.packedGroup 6 0x3a47e3808510223942042c2891f921834579808501ce03a47e382b9058e0d3c306811d041e16841d58ea0823b0a247e4860d11622a1a042c2891f92183404282110406171c5794085823a039c0748fc7058e0d141a782891f92036c0228e51010a0084041834309ce06d437081c50f85047607382b9058e0d3c14485ed08ca3f243d4860d0d0a034c929811d029e0ec4349894e829f034c0648345069e053c203411d81a6032407480e706a20ae416382c9068a0d3c06d86850342101c08e8251087d06863d482890bda11941a7925301a603241a883451f92011406d8685074e40c41a18261060a04ac0da825103463baa074c3450c161814074920705f23ef2074c28901ce0d441a28fc90c1a182c302868501d20d9c55f80c9029f2bcc08eced1060e04aa074c0e7068a182c302868501a6191c7a082f90d55039e1a882b9058e0a242f682c9068a3f24306860b0c0a1a1404484db0d560be407394630c3a0a0c8f38af281cf182c30280e70a122afa073c685051217b435582f90c0a137c0448345069e11947e487a901ce19e4675800101d21a5c54381650756105c44740e981120d141a780e90d82344c28385a51ca103a633b86b7036a034c104901e81cf1a1414486ab01120d141a7860b0c0a039c9a186bb0a0e084472840e78bda137c04484650f52039c4478267041a4cba073c5ed0112039c4aa8ea081cf0eb475040db81b60474073901107d64b2c086814f010a028434280e90502119493b911f177a20d481040e981ce0fac965808525da1b940d082c901d10686976832507d6039c965808520220434372811d029e028434281ad1a2a162c09581318c1a2bca08ec0e707d64b2c042867701b60a249768325023a06b409684ad1ca104b67b88f150b1904761f580e72596021414492ed05921b94074c1bb008a0b1c0d080e881cf039c098811d029e04b409a8706829f053c2e687a923c60a042968000829f1194449411d8262182c08e83eb0142079c0ff80e723c65134098860b0b9a1ea434286ab0752183436c851521d2408408d86810d5a11347f484af0456015a098c0e723c61a141f580a11da2391453e8f4d05ae3eb2073c60d01ce08ec3058bff0262053c3728af2829f02841f585eb0502438c964413188ca173c96340eb9152298a073c0e707d61a1472280e721a211a48b38a8681cf182c1d48bff1e6e039c07589d7023a131c2168056823b0284015802900321194a1b8d7d0a4d03ae30583a90d0a18341f440e79ee203fc07340e987d6028418e89f31401039e2998f7081c70fac04a91cb18d5036e1449312817314dc4d740b7824608640e540b589b616ac39d8f3108e245b48528fe2815f29a40478a5a814f2d8c31c403f807e1fe202cc059073d02464ae859b0d9219c4354866d0b1e407435f8209066a085c4f180990eda2a7c07e830e80df16248a8406d8a024daa02ac6010bfd00c600b919280070b241ae834b06b60f5c11c803100aa0f5c1ae834b06b608e40018031007d016625084991c31000e11c83d706b60d2c1ae8003006300c47e28e52806308447a9906b00d9000e018800304720f5c1648bf88063000c1eb8031059230dc02acc7f00b100c6018800300aa0f5c0ba81bd06b60d2c1ae840b00de029c8bd80910eb21d6c3918eb1015e3abc0f8833c814f0b2461f85f105723062048c21106ba0d2c1ad83d700aa00c40378443000605d40de840b22f61d643ad87231d62029c0578eaf03de0b240488bd4815f30ec70982b7057e371c85c8dba814f05d41c880a71d5e30ec70982b709f6371a053c391016a07bc15082c917aa0e9460c406f847201bc2f7917b0eaa1d840538e6101061cca053c06f0a1e13cc221823907ca02e421a864916c618e47a784a704161324217924f208d01be8068f3d0171016602a823907ae0f941a7835b0696142c78482110416083c21a8815085e3cfc7654031800601541eb8f668007015411c83d702ea06f41ad834b081601a40a78031026201bc378872300b208840f881ed014e35d46fd80851ec239842858e111c0e000c04883a51b89029e0ba83d70472053c098806f0de21c8c20581bd00b202bc11080b703da07c437587511d7a00c41a784a90b6601a41eb809107223f942d7850b1bf235cc5c683a5074e0d048be8dc31d56375a02cc3d7047201546cb817507ae08e40a7813100de1bb437b81bd00b240bc05380db0a1e3c240418c8681b708e41eb8d9a814f06f40ba83d70472053c098806f0dda1bdc02c902f014e3654643850b01063c22053c23907ae000c15c8d8481233d2476d405987ae08e46cc4031829e01a402a823907ae06f40cc803101c6036c07380e91b52324404181d31e12353c285850f1b4e36b422180590e2a1d5202cc48105723622018c23907ae01a40cc814f00aa05d40de835b00de1bb437b80590062024404281d31e12398408e850b1b2e029c8178d98814f323400182b919090246018817500de1bb437b86eb00aa08e40de8091014e03ac11181ea81d7353c8178c76814f08e41eb8d96812300c40ba806f0dd61c4c11c814f00aa06f40418f0909da142c0488d4d034e3432048c34f07ae01a411c819902720d6c053817500de1bac3a88d950992433a018c17500de1bc439183d7037a102c110891f03da33f40ba806f0de21c8c0de840b123e)) (q (ReplayFast.packedGroup 6 0x229a1bec63101ae1af4193866a86f7049c3a2436d804e00849ba8f1286d7011427a4369878e183400641d58d061b3c3558fe30a6e07547be435591860d161a288b90697158c3fc4349808a0f7a19ac8c3066a3404460434591760cf600280bc822304442a84335800a22ea195c2c30b8104be028894b029a04bc616432597fa345c29182050b62410432d837d096a1932191c50f03450c761f585708633001490d4309a3de263a183c63724090c160ba805685ef012452642f18cf61df216ac41309890b3e2e685d884d7102413542bf8da63b9a15bc5d30a8d069e1ed81a6855330a423a42a784de047c30282f685430a24030826c85030ff41a44279a3d62bbc11742518d361e243c787370806092e17882cf189d074629b8fdd20aa489c0e99160834f1b4482d414b81aa12fa05eca0d017a293c2b48a3681d71ecc9ba40bd817a283445e856b146d02f61ee879714a100169f3800481232f9c30840059426052c98080910b361b24002868b07863bd2002c091000a4c7c0754005817a166c5898004819b22bc1a38886817b080c0488ecf0b362f24002c6110122166c364860b000a03f405e90350d820ca406693c11a2e069a066c3290c16166c11d82331f0614240668646817b0e541ea40058122166c36480050b2216340ff86771de90016048859b0d92001480e86c10cee457c80a9131017a37fc11d80450d92035489c8029098209449e540bd8b36001404886c90d82407433b915f040602f407b824b03a23ef205ec0910b361b2400286c1203a19dc8af8bc9008a0f7c80a91311152406466188c0800b182c8368509000a02f47d681a701e2011404886850d921aac83a83ec834f41b42cd80e1208650e48af40cd848a08cc1b340bd8a121b240d3863d0cee457c05e93c1227200a403084c0817b069c33b915f008a02449e581d107d902462cd86c90b8602442cd8a1320da3ebc5898247211e2a1a048c0910b36419436480d50186034c05e8a9f09fa14741b28503019a3e0a05ec6c901a6166c1208ba31f0502462cd86c904f2145c05e915d0b361b2413c8517017a1634836809107c60a04355866d0d7e069c80e91bb1f5e185c1aa8a9f01ea0c3a048c0911ce50a062cd86c904f202f42c683e3098200a40d99139017e212c98d85e4817b19dc29f80bd0d7d09e6364915f0ce239c2130cfc904d9096e8b58c2c84a301841f641d583aa4582115c7df0f79088e77d8eff0cd508862d091211f3d08664a3856b12ad07d679486ae819b1d9c25b867708ad01be066806e81d3036c07441f182ce26e2051cb4701462c6490941ef809204340e9814c83db4484363866b0af242b20f5c02b00320a620f3ccf70339072e8928c3e836b05d439c41a78b36407419a83b283474dc42d341a189421fe20cdc49f0ff1053e24d87f8826312543fc412f8bd2043a096c4990ff1045e24887f8822305440a681110a95042e050905501ce12d486b81f70c3e19ec33e866f0cea0b5c8b0812d19820c4a074c28904d9039e0d7853f22c1021613c822c80d70fac189830b013618b2032c065065215b2032d2ed25222dfa030c60d00c2173453182892572183460e860500c2173c24485e90ba2173433a867d0c1a0a2430581f900ca22a4035934305523c04543406b870a0fec04281b50c8e14240354085826e08441fd9091061a026403680d70a0e138a032c2c9058e11ba030c2890c16181434287a91f9217b42328085026e1aac1f180e700c20c24180809900ca22a47db90f70002500c1c2869301ae1a0415483fb022e007a032c28900c21a143558fc906121834531406181ce021430680e900ca018416580450d0a0a242f686ab07c60f7c2bf830d026e11943d480db021608cc0cb8193211a035c16b82d5000204bc0db8ef122061c5c0a7412f915208cc09884db025e2cc2098c4e70b7a3e0a085c57f05120c3434285ed0d560f8c09b8fc901b6182c30280450b8e172c26d813107c61a1408586970d663f1c075410b823a083c959819a80c318141448085061a019471080e90bda0b34030801d1e1e44da030c60505120214186806501d2039c34286ab07c604dc306860b021601840d082d7116210da0d0c14f065a340c133414f91521afc59840618c0a0a241868e21059a0f8c09b85ed08ca183406d868500c204c6211859b1d4101862bf8061023b408c2cb92e080c34ac410285a100c2351c48b4061a09e018448b410b81d215fc3028289010a01940738fc90c1a1a5c18681372696035c16b882080cb03a41448085061a039c34285ed0d560f8c09b84651f921ea430680db008a2a1c1e2857f00ca47e4085810f004e1a4c08e82cd06564f8208ec3c5057a06541d585c7065a43ba032c3c5026e019415e82a72046035c1d582d526b501961e282cd06f60192074c2890239039e1448085026e3f2430680db01ce03a457980d301aa278c48190c881d312bc3978fc681cf034c06182890bda1a143558fc90c1a036c18484e101ce03a41e28011280903a61f180ea81cf0a242f684e10d0a021435583011f920c2406980c307c604dc23287a90c1a036c073801d057a03a454282510b86167c75040e981a603543428fb721ee274c81881650d263bf2073c2890bda1814754803e810b0a241a280e7010a032406980e9023b3f2409840e98d0a3dec095408581ce) (ReplayFast.packedGroup 6 0x6245ec401b87b2183c022801b00b2227c00d879713ce273402f85630179017e00d879713ce018c2ae89de80b3006c3cb803f93ce15ac4e6401b8c1e00fc3cb8b170036041c30787970ff215742b18af500b2018457d401b8c1e006c01f879700bd041e307801b007e1e5c02f8797118d017e7fc8b228037183c00d803f0f2e1834596401b88b2006c419403f8ff200fc00d8797020e1ec44d2860d00bd041e2b18797147d037e30e8a64815f0db48b6405f844e2c9a01fd009015e0dc436886a30cee1e5c01f8053058a0164463854d029a49048ca40599d3201641238cd2807f4024057864f06e23a64306803f00b2091c0318cd31e260b240238155155633dc815403f8da21a8c33b8371015e183480483b71d521e5c74c88c700be15348cc88b524820bdc01f85cb1e1e268c1aa403fa0120dc40a680211cda00fc71082b906aa4d244cf856b131100fe11a82cd1e12147401f40af8ff202bc2b186d10d4619dc3cb856f0a962b9206cc5fd093e12646e440af876e02bc06c87f9007240ec61f849f1c09036605783710c4a1fe400d86d10d4619d433b83b70f2e00e47a18ff1091231f401480190fb642dc02c861b165102be36886a30cee1e5c2a580af162a2b042ae8afa815f1fe43278797118e018441b8af480c3018445680590a022322031c05f0da21a8c33b854b20121e5c12388ad225218341e980b505924f5c32f406180b21b4474c824719a640243518675076e1e5c920855b00c60b2432f405f8da21a8c33b854d1d324fbc7a4820f00b3091c36885c68037016400d811f0f2e2b947f18b0880b3016400d879700be28ac2b18aa480bf047c368826280b31b443518679023e3f2c33b87972012153402f80590fa1017e08f86d10d4619dc2a69009003619e47e587970fa21b4435186770a9a1e5c74c824721024f941e990190592197c2c984b515f50166368860f048e4f9403a8cfb1159006e02c8129024e017c3cb89590036241202fc54300b2049c094879700be006c469405f8aba252202cc6d10d4619e408f8fcb0f2e279c00fc55d0ff1006e1f286d11d32069c11c91d127d5004600d80591cda0f8c35391bd049e446468b8061003e2ff43438ced07861a2c58980111f3616f405d812b025e312200dc6a7223246f41f18d1700c2007c00d8205078618ea00dc05907c61a9c8de824f2232345c030801f00362ff434380111f3603fc07e805f015e064a02fc6a7237a0f8c343805f06f202be0ea860d1c01017e35391191296001434584bf09d601440a6810f0586069202cc3e30d4e46f412791191a2e018400f801b0d0e15347f185510cee19fc35180af0786004405d80590a6a11ac71282c305764ada02cc3e30d4e44648de8d1700c2007c127854d015e0f0c3048687002203fc06c86770d46006c18c81c3254a062c29d91390cf6186c3108f3d05b21fe484980590656222c6e6805f018a2f6c24c8d3c818b1284472405f84ae0c7c0fd829d0e563af437580c500be16fc37d85b680bf314402f8c54818b061c77740af87c61a9c8de824f0a9a19ec2a88fe300362ff41bc85ab0c36182432e825880c3250c242401f80361a9c8de83e3049e007c0308627015e03148378523064a214a062c3e30d4e46f4057801f049e031400f80610cba1a9c8de860b0036446430d867b116902be00d801f00c20f8c35391bd049e18a43e7810680c31a9c06f80610036007c84f80ae81bf006c00f80af255a037c7fb861081bf02bc35391bd07c6093c00280de820f0f8c35391bd049e001400d91191f8e17dc45a40af803e0f8c35391bd049e02bc062d3d706f102be1f186a7237a2ff4782801f0036345c12791190b7a423c21c94271262031410080af020e11ac3088395055a0e12083c111013e13a2057cff72571007e00d86a7237a0f8c00f8cff054201841278d17215e0014534401f87c61a9c8de824f0036007c30b82f905b20b9404482bf0576041c1568145015e23c453441078d4e46f41f18bfd1a2e093c88c8611055e041c3e781d911690afe1f186a7237a093c68b801b0c2e0c041d082f9059a0d241698611057e30c41d242d38d2a0b4a1d2c01b0c2e1a9c8de83e31a2e093c88c82bf20ba22d21d0c0f7140a0af400e86770a6e417416992830c21007e172801f216a0b24186401f803e0b941f1839f061a1a9c8de80f10cb6093a1cfc2c7007d080e1a38a5a803f0b9404486a7237a0f8c5fe8d17049e16f407f908f226616ac0e18f11061a152c10183530572007c1ca905c85cb0f8c35391bd049e44648ec8287058600fc84785ab0221006e00d86a7237a0f8c12782e50a9a14e429d839f0cb602ec476439f87c6093c35385bd0386031447642e585ca006c77986a7237a0f8c68b824f073e16f40e182030d4e46f41f181c32232013c0a6802102220a248b6895319da4ccc87e8394873f1a9c88c91bd0036013c08883e31a2e0b9477986a7223246f44a584c709ce0a2461642e58d4e46f41f1824f000a33b200dc6a7237a0f8c5fe8d17049e446400d8a4520ce0c0c2ce90411f360c347f182e5004e38221cac61124aa02ba1c2c3ab1f6e470c1e3861083271e5c1bc401b81c2006c07e929e831708040c9818b2305028e9b987c7014509561228a0e8283001452240a39062095423481411ff2028a1bfc2c3229d052636485a10292)))) (q (q (q (ReplayFast.packedGroup 6 0x3284640809520290066040801900f602145ab40198086029c00c808501c600b44eb83eb22de01e404d847b26262dfc0328e510356042a04dc07f00f645bc0dd8c691946391c04d92ce821712cc47640e380322114016c0a7179200b2053c019010a01f403d807f014e082c1088c8118f2211430185a6814f00640428df31cca1a0c640902106821a042d4807b010201fc65080d50a1e142c2eb880d197e326c15d8cae8137156442d4095878e32ba021cd3b005b218c00cc01913ae021401681ad10ee275c1f58079010201ec03f84b50216139c650832f0a06467c76c82d901ae3704021402d990212d443b401987d61a0c222928d010a0fac434801903ca21ec41e8c8100fa01ec4078519097634c46414019901e00646e080c3018206bc04a808500f200b42c684bd014e026c16c80e31f0a0d4402140e3897a01e447680e281370fac188830f01360a32053c58d097a4a341f58683105e04e411681c305b207dc7248119062100b61f58085035a01e4040807b00fe19dc33f858b194232f416c92e310b600b44908139105d00b6341808100f631cc2ac9263196d006604281ad251a01e4040807b00fe006433d85870b16328465e85570c360b5c65b80a704b232ec016811304a631cc6478559109900b603d808107ba32ba00cc079010a4a3408a8019035a0fac01681390246051c30e861b05ae12ec417414787d601ec03f85d3101a051c188830f05164b3c65282b10be2325a0a3c6831c76020403d86190d4232ba091c08100f601fc053812319421854325412389761c24724830e822b06bc0d683eb056e041c00081c305b207dc86980a728c5041e0d782b7035a00ac1e8894c805b06bc0d68095010a0fac03c88dd04a607a41b5810720524ee404d827f005a147c25e8322820f01e4040807b0746035c25d8c73191e2ed40be87b8813740a41c18290812b4a3404283eb00f214dc7d38095013606b40d7880f020e163425e84bb0246094c6fa8114824714dc7d381070b1a0fac04d81af0182048c2a7828d01c6070c89d41238a6e163425e928d07d61a0c0a3802d056e0b64188946302331a343cc411587d6094c06b81e9028e053415b90d2820f0fac04d81af035a14dc6e08d7f0346143c12981f703d2051c28f409b83ca0c0c1028780812b1a0c222408587d61a0c22283eb08f6218c04280a110d2025443d80a10136146441e409b87d61a0c03e86ab0d4235da04acff507164362042c1070d8a1b340428119035a06bc407809501360adc30d862105b2165c1164085901e045408386c502c6026c0428119820e1b14431411580f2041c40781230136045434e8045097a06ec0148401218201e42298683260e47b41e3800d07560af4103411580f2041c407812318961b140b186cd039e074c04d811927e6069411681bb12e204520d2c095014206940fb81ad0976029c7244119839e026c1f5868305b218640008e2902321e72091c6c50136028453e914f05b2111c7bb8472822b40ac39c410787d61a0c35540b78c1a2092052c807000a206a02bc01b10fa015c002886080af206c05e881700ae01ae02287dc80af015c3dd868b00f602dc7f987a480af1a0c3658e3680ab41cc06440478a7614dc29c81a7063a0002021c3eb00d64ee4116404188b2074201dc35d0082010c01d816700aa183c29085230a52011c90f86f5211a1b8a02ac1a90daa22dc3358641086217243bf8e60808f00ec3fc81750a52011c787911b0aa22a1a023c35d0082181c01d860b08a219742908523008e0b344798038808f059c15e8e210c3a1ac433785db1ec610c414a908f08e100ee0ba803a8087183c36a934d21fe0c12020c05502ea183c0208043008e182c0ba81150aa101560ba860f150d011e02387f900aa106402b90ff014a1a1c57940a58ff2109402a40578daa44040a840558c0e182c1ae86d51822487c35483e50062252c37c82cd055e035419992df0b763bdc7728c2d0529011e36a80471c6e029400992a8808f1a1c0a890ff15e5010e02086070c160d7436a81750d4a3f04802843107ca010c01886f9059a4b4c4d1404382ea333c1068f29074e24e2020c6070c16183c1ae86d502ea0b1485a909d0402015c02086a51f8210c41f28ead008e23c44b0804300aa25ea021d265223647d4021918f0efe1ad4335404787ca011c932911b0086463c3bf86b51091011e85a81071e1e011c2738ef1088e3f8c23b4107a16a041a020c175216a183c07b801d0082041e94182aa80830b140ba90b5213a03dc03b801705c6006400e8e6d00ae183c30587f9057a0d74260804111e2258402a896b131a269c44d845d19c5015602a81231379010685a909d043a43fc3ca81070081015e0ba860f058a42d484e821d057a0d7406a80c301a60b8400e80772236139400a81c503b243fc083805683b3030c03b801501aa034c85a821d06ba139436a91a9227214845cd910f099607620e2c0d31f824dfc89588f1038a0862100c21d014907664788ad28193021c04480c7019230220eac0a10a4e43420a6c147026a07bc0a681c39dd20c4a0d3c02b034b176c16c8186832742449f9418b81120eea0c3c61d255618820a6c0011a320532094cde71bf210346ca40418082132c13541078aa2152c85e863e80c7191436d40619e3e45cc2e3405f8ace158451540599a16) (ReplayFast.packedGroup 6 0x256a03eced513d501ee36482a080f30304061892680d748a44784065808a26ca02bc26d0bf24374130404985d60bbc6d94043808a022a016c3610abd006602286770cf614fc29b86bf068645dc0ce4007803241dc035802d000e203c5dc826f0086202c234914e8087001c016876f1f72203c0e88806805b006476a80070ff600b43e580190ebe203c03c808100f609bc478804709ae152a016c737101e006403d807f09f20214405826f0b9a0982003c7fd0086001c03287fb100e203c040807b096a01143ee804901423dbc9764007805a015c39b880f000e006403d807f0f961e6c27c82f3008a1f8c3f489bb0a461342016c7cb0e6e001c03d807f05e600b42a0801880af1cdc407800700f601fc3eb883905e62174435932910dd010e02184c900ae0196137806480af015c00c40658e7e01141b987dc80871d7c03287fc800f006434d87f5000e010c409880b003200d4407925910350196040807b1fbd012638c807d00f60252003c7f50032001c01a804900ca07e44054065803200d443780450fda026c02487890ebe01943c4873f0e32006403e807b0f760dcc0e4826f04c21ff204dc5cd10ed02560e487ba810b01ec03f82f48093203c02487ca80af09b440540498f121cdc03f807b05ea09bc00c8035101600642e682610a821ff2003c0190fea015c003879b20e201140f840078fea1f2c003878900ae203c3af808100f6201c05280bd09aa1fec7f080a1096a116427440078fea0efc3fa878900ae1f2c03c87bf00921dbc042801900fa001c04a80a7016202b404f82fb05fe02cc04d88f0816701f40408d751f1e34aa04fc07d00fe35747c78d1e8137025405384dd09be026404f80b10c9e01e404d8709225a232c44482d7095e05a40c540b18c9e0064040807f19be339c17d82ff0e1223c426e80ca815b05640bc80b1015a42d45f440b1a16a333a056c1ff01e21e3489c81b7049a005408d80dd2482085c1d88331075d029e03e807b169e31ec7c78c6d02f205dc5d78c8701ee257c89c409580321a6419a40078fea1f2c03c87bf07221e3c20180ad000e02c4059807b02ea02547c780a718da0574387873d069e0cfc65340a7869e01e43df809507c6020403f914720fe06dc0d9853f01b6038c05b86511bd2374c0b180a681c7193c040807f1fea03d46ec880f0b1a0b5c28085ac81b706cc01381b70a7e3e3400c864f010201fc06d8b911bb2384417f85f3191623c430a855a81b706cc0db853f1f1a3e3c327807f02c6029c5be8ddf0be63f3c73b8bb2814f006432782ff0e12029a05bc019010201fc3298ddb1c1e189417f8163014f23c4571880e812b0f8c327807d010201ec03f8d751aba31ec38482fb1af235ac83f86511fea35da024c78900ae025402780490f5502563b780850bbe193c04a80a7077e02dc03c808a816f01e43df864f016e1c241f1801900fa01ec06d810d18f60bec17f914711e221dc38e82d7052d036e1f1864f00f201f403d8001217e05547f780db18f635e417d8ff51ad619446bb40db87c641140dc91390a0a12c421882df077902de03e807b00fe32746ae90a103de0d3c8a340a787c601e403e807b00fe009c01883c11fde026c64e8d5d017a3fd46bf91391881026e16c880e812b021400c80950bc609bc47883bf00fa020403d8d75195e0434386409580fa020403d807f00620f046ba8caf1bb20bec8a38156810b390c89e405780ae202a032c68501b64ec43fd8fa30179015e026880e8033201c03580570fea006403281c70e361d041ba8c57023e3f8c3fe4065867a206a00cc0190f75010e30588128033205c02b80a5003100b630588468033206c00c807900fa01fc34586c5005a34ec021806516262f243b58321012a45bc6b3808507c2410c6a1809b241235942dc80bc813745bc03e807f0c523fd49858d651ab616e441187d506762192042c3fd0109025630b8212810b01e406b839100fa01fc8b78d5d1f3603bc079839b07321dc2032c043005a34ec00c86c50d161a0c03e807f00ca02143018d5f014e025404d40a780fe01f46af916f23d6184c168930b1a86356c20687f4813701141c7807d00fe45bc03c809b0b4a36f416880971a86035c1948d5b081a20a204dcdf123da399a04ac3c71ab9021603e807f00860064016806522de02149048d650d7235a41088d3b0d8a1a2c02280790b5202548a9809701ae0df41938d5b0ca221ca04ac8430d0601f403f8681012a0e5c6ae409580fe01f46b491ed24be355c3d6880d1fe217c46b04085805a006402180650d7201fc03e8d690c3a01f403f85d3101a3fc46b085f11aae0aec6ae40659a761b1434586830426185c3018211236a45f2021c02d0d8a1a2c00c86830086084c30b8bc90c060d048be4043805a01946bf807b00fe2c4c3b5820907fe0f1c64e402d8d8a0064341802d0086021400c86c50d1601f4040807f1ac6084c1969385010201f403f8d630032021474080270d8a00b434181bd015a001c35c8d8305a235346ba81f316be0f7476f4085803200b4362868b008a1a0c03e808100fe180c0428d631af6084ca30864323d60974168930b1aaa35346b7840d0f9a1f8413980b6810b006401680658d8a1a0c021c1d70d5500b6362868b0d06020403d807f19423204109802d1626180c1a086430de500b603d808100fe)) (q (ReplayFast.packedGroup 6 0x1a4c11a81710482000c0228151035206dc88180008077004c01686930cea000c36580450c563ef40d4803b046a09241238419085610a40db8171009611a4232846d0906054403b91030002020c13e82a30599020e124823513c604ac81f8fd2809717b402584eb0b7a278c360863d148900ee349802d002606a433a803b010617b4042c2c314dd020e365802d010616842e34083802600b434c86930d9606a401d846901060d9445f8aab150d020e36585ca80771b2c1fb83f90d6e5062016c67500261a6400c802d07ee1ad4898903904c22bca016c0130032000c01d802d04da019c89882311a0100b601d802d002600643058675010617b429e804b095e207a041c0130d3211a4579403b803219d401d8013000609b4033862319320b0c218403b802619dc8d38778805b18ac009401980062912009c00300321a6c3c78403092e189400983f507ca000c36583bf252a304421983370caa217a012c1672685004e0098691005a2364012402d804a004c34880030d360fd48328497252646ac3c786250bf6100c7808a790ce6246c55580d9066e0b0404188f10956144432b88748027000c34c861106ba00b40098025228e246a016c7f9005a0efc01a88fc805b011434c861100760d12012c003003300d4521401386ba091c55582770d6a0212001c045000a006408985a50006004c012868720ce022431486b3014a18bc318802d1fc64e64704402d87ae00b2044c019000a125c01a88e2804b000c0098045004a18a4a2940258032001424b80ac8027000c0228013004a419c11540258026000c08985a300321a64365804501124224012924901990226009811f0006044c00c8699008a022404580b70962042c04585a30b4a3c2436583d7130601d412181190d5210c408a81988117011404583f50dd102de0228019000623c450a8013023e044c2d2817302360f5c05b4089808a000c009811f00321a64044808b02173f8c0664089822616942d180d7024601140018013023e006400288f103d6022405684970c7a514a056c03510ad02261548fdc8027000c08985a50b46006400286cb008a04e447880131e12042c0128bc503d62854a0780ad01122bc406b8283092e1af401a86770cea187416d897310ad02261eb86cb130601d412186a9020610c49a386b719ee0bc43cc8198804b0f5c36583e3268a260c35b89928027000c09c88f10226168c00c8005008a008c0098021004a020c04480bb20ce0a640aa853108f242243c58035107504e6002813920ce210209cc1130216048ea07811987ae168c2d28f090d9612d408c824315e20a0c97c41198d96401421883f70d724e1208ac6b7008a45dc0b990b1004e285434085f50bb9042e00c8005008a022c0914003822a01141f2800309de4a54085400382261b2c0018388822b044c00285a3022a0f942d280190d96011499d8119047213bc94a8123806a2ae208cc3e5241610d44018f08822b044c365823d008a0d6c90586b907ca00149a68e370cde186c30e8d7f14223a044c18dd082271b2c08a811302320f944c19065023700d400c80051571046608c90830d962bc462e86c10cee12e4141411989760d6456d4115a0ca00d400c86cb0226001402281190d7e0fe493e88f1022a4d7c42b41158d9600640029065006a0f8c08a41198d9600648328035000a0464091811b180d048e0898119003219dc7e188f1000a419401a811b02460c0c42b4123808a285489c8a6e82370f5c55c4119822619d435a861d0d96044c00c86771f8623c40029065006a19a408ad10110ad044e832810b803200d452a401980321b2c3428e3702160436022945280331b2c3428e370226042c02285cd022a09b40678e73242a2614026832f04625184086802707ae00640aa81e6822b042c13780451daa26c42ba89ac8227042c0028c60821b0b741708027135d042e085899704d9042e2f58ff881e7199c32e81ec81c7225457940dd8d8e42b4140866a801b0f1c4e3800c81b705bc13040d98e5a0c52068c0d101aa0fdc3198cc8819f107c13640cb989a09b2062d40f0c52418c09d88e8816f01d49f440ad84f618d481c91c0801f02b40674007800e003a059c00723fd0176003805c8163001c37f40ad800e1b7a053c0070df9029628786b9242d02863fb80bc813f35cc6b8849317d1026e5e98bf6812b1e8c4fb854c810b1ae411440818c1e01660408a4b010a2c6c3fc805915d615dc9458908810b020402c87f315d5020602c8a29010202543fc845f00b20214022809b06f615bc04f89070cc6459c442409f8ff2117c3a2409b94964a2c3f980bc812b292c3fc8045012a4a2c28940958ff201142bb889e810b292c0228085012a259c19d8a4b0ff2117c3bd40959496021404a87f90aba266204ac7f908be1c145254085808a27545df89908103016400d87f914ee1574540405980b222ec94b8a4a80b30194525879707b201643fc856b0afa2bfa02cc3c702ea292c0408069148e1fe434593ef0c120b0c1638e6f012a021409b8b65094212640c080591caa34f204ac56b150102160ba84a1112e062470b4081878e0b2c1ec8a470ff20aec2b58a4b02ea1824362868b0ff207d47378b0313ea2a0404087a717b203142f884910ec502060bf817b06ea1d0c39f874b0e9a178420884590726036203fcae716de) (ReplayFast.packedGroup 6 0x49e063825a824b031c0974123818e2352090c0c711d504760638fba8237031c7194119818e3ce208ac0c70829044e0638728821f031c379410d818e1e62085c0c71fa1038e0638ed081b3031c8c440cf818e38ea062c0c71e89028e063810e812b031c1324093818e413a042c0c70d550206063868080ff049449981271245006623391e322e204d414281af0031012e02c807f0bd6016402591e300fe4ed42a5407f80fe012e0258a6480ff01642e68261070101661c080590f360d1c040813d00fd0206a08800f0f3501fe7d384050476311ca1f90951d86078c1a085c480b30164471407d8c52024a02cca5b001f0014005c00f00160204521400f8c1a002e02c860b1486292400780591496014c9238045019e002c4bf90711381002e3fc8a490016003c02c8a4b0d8e011434d87890ede41ec03e879b139e26ac3f590fd1d2608842cf807f0d260df203ec7f914921a6c3c4876f20f61e443a7800b001e01645258053248e41c43e9896f1342262c890869304f1002e52483910ff201f4047800b08ba286203ec0590c16290a032c3eb008a2b743d9887880b329140328a4900b241c40078a4b12ea031c1f58ed10f35019e7dc854a80b3290c02280cf149201644e08c4d1492003c02b8a9880b3292400780e9008a292c029805704de01641288ed512cd01660078a4900ae09bc03e40198b9a061c30590390296113a007ca4b01c6003c051928b1491003e54c806711ce01641aa80670d361e2400c926b12ea042c03385df01b20d1c34d8789003249ac04a8ed504de03149ba827504e21cfc3b78085126e27f4402812106720f1415287f916f6116c007410b80ce1a6c3c4801924d6025476a826f018a4dd43c784030caa18940fb8a44818b1f4c09b83371b96136204ac0e3012a028c9ba906f10bd028e02c8354812b008c033834701b21a6c3c8874f01c60164523835513fa1b4c4a885230b9621548f3821510b2088a00cc04500b2227c3f580e3149600644dc4067808a036402c80c5138227a444f860b133627ac137869b0f121e3c39b840300ce028c9b9824b12cd019e02280d9018a27a430589eb00b2227c4cd826f0fd626e403381a7012903160628a4280b31fe402c858114910166307860d00b215ac58040e381c6183c08540e381c602f2085c0bd02161fe42bd8a490c1a290a085c05901c71fe42bd8a48819f033c52440d9819e006c52440cf8006292a042c391068e02144ff4019a6ea176c01380170d924d2c12a85650506006406b4085818e036404283911152033c1a38e3301c6148c47140e3808a22dc1a983ec819f4bc40674085872223c41378045068e0212067c391068e033c529839111523b5413788f1068e03649988a4281b30e4410140cf87221a6c022834713de27b406785d50179033e34888a9028a1b243038969081e26ea063cb3505961fe459980c709422ce2063cb33019e031c27f8f330ff2127c59b40c78ff203643fc80c70d0a1aa43418687093e12645cb8b8308e21384264831316aa0bbc1348175079d03665a0849916e5033e16180cf17162d0c34389250ff212645c640cf83362d0a066c4930ff1031e1638b34818b3b5415387c8816f1b1c31491eb027e1aec193832d116e3d740f084b5197102b614780ce814b3b544dc408b812e35f40f240859daa26da03cca1d14ae196403bc97714ae0cec4ff40538f36022c0298077008a0fac052800521fa01e42ca808500a61b2403b93c12859029682c8c52813343f4002807911d1022e00180530d9201dc9e080850d32012c0a2861080ef1504001800501161a6c3648076811702140028a46810b00ec06291fd0d920014001804b0c5247ac83180850d761ac42d083e1023901fe89090fd000a0e3436140538d92000c029804500fe0fb47de407f808a0014045807f13d1022e029869b0f1201140028900811301ec4d988ff1485021636486290a463b940a4835f06f901de01d89f9081e2642035c04500f5014e0228005010a050483e807711d2014c29286c90b95014e00286c900ee000c0a0907d11d2149404c803b0d361e443a784eb21fa0304095844701120fbc35e86bf0c2e184c0619041048a0c3c03586a900a633c47db82b281131a645078215048a1044261408591e209bc03dced5136501de03d8347008a00144f48347000a01fa033c9c104a2259a01dc0670a8200ea033c0250d160014524404b800622a201dc025000a28a2016c51b0ff100963458af280330b6ca2f401394b209cc4de400380261b2c1508019002618ac00183090219000e02280031366004c012862b0b9a098400189370d361e2439f800318ae28a2012c01304fa006400985cd0a7a12bc8f1802d004a179c0098003005a0e1c89886b90b420d9c1248084804b0064009828f0d32038a00cc02d00261a1400186cb008a09b401280190b9a14f47af838f04be0e1c9df4025802600ec30283f50c1600b434286cb004a031c06c403b8032000c009826d00ce00b434280450b9a14f49df804d071d00b600c803b002609b4016808504fa1ad47409130805b00b41238693046a05c41248241002600ec1368045051e01dc025894b0586020e66183548097004c01d826d005a091c12080030d96012c682841901060b547fb940e810709b414780450221012e009803b04da0a3c13e802d048e))) (q (q (ReplayFast.packedGroup 6 0x409a032c00f05ba3a0465c8f18808f003c5f680d1270e494201dc04118b2418c314800f00760d745f680d1270a08bc2d586770a96009201dc04118b218a400786c7008a077401d866b069a04fc012910107da153409e82aa8077010462c81330b56010462c81dd001e152c01d813f197201f2020cc59001e01941a988b70082022405b86770cea0094023854a8113003c6f781e107fe0e7478c404198b20d4c3fc88b70a22019430580010c52003c04481e1027e19d430d84a5011e134c020408f98b218a40328353116e003c04481e1027e19d430d84a50ff2182c000834b16ea010a044c6c7019e48f2043cc590c0e3884363912f0cea176c445407b9b6632541758db480d7078478540678976002a02cc1bd00b1019636a83e3010900060008a5880b3000409a40138002004a02bc00114b90156000858280a7000451e404d8002280a025c001158d010e0008acc8083000456a4039800226f201bc00114450066000897a800b00045334003927e0006002860b0032000c02088f1000a00049ab88e280070e0400c804111e2012c02183c5000a000c01c846308d600dc7368191015e153433b816d20de492a01bc381003201040218005006e012c1e28003008a0134166866507da0212026c38100320104478804b00860a9402640398032010447880050072014c30389c880a70e0402583c508dd00e600c804111e200dc36e8073105a00e2021c04300022ae2021c38100320114002803700060fb494040418702012c020860b0009010634d87890e7e09bc01b8381008a0004005837300ce4d7a002c38100960e04002830900aa000400280370702014c0838a54800b0004020804300aa001452d4055806e015a021c041003223c4137804500ca010a020c01911e209bc01b8381008a02f402a806b008620240528693130100de1c08037003223c41448287008201640008037003223c41448a4280cb001403d4041803200dc47882890081016644c84751ff100de01b828904de1a6c3c4873f06e6000402289b6809b0e043fc80010ad221449ba40378ff2000401b88fd009a0e04418803700961fe40008569281e21443d993a880730e0441887f90096006402291090a96154408886770a760f140b6818d007101361c080370ff2000414988fc804306141aa4019809a000452a83810096008433b86750d26016400c404789b63f6200cc0190f42011a02cc3810096008434a804d0d320164085861080b3008433b838100b201940ed854c80cb1a9c1c0804b0d2a021c1c0804b0d2a1a4c33a801900ca172c26d841a810f006402686990121019600c838125024d5c29180a8808f01340234021870200d400c838100b2118c026804b00061a64091802107d6021c87584cf00ca1842043c3eb0216038c064887880430e04025801900b211ac01080e70111008600c804d0d361e3c20180030002021c01088270fb21364a2f85111c461974436408982461b9a03cc0350a95019e34989ee80b3002c7fc8380809b006401bc309070100661c0804b009a0064349805901d200dc8f185cd015a09f471280810a7a3edc25e800a80b30064007800111c5015634d878f0806000c0008078803301341c087f9008a015402980e9006e1734302827d003237941bf89cb007101560298381009a00dc2e680ad04fa2d247fb404d80820e0401b804504de0292001c0550006000402c804d14b501660018a6480af0114044405580960e02029c00114b5011e0008b1e8087032c4df40418002295201bc05720ce036a01ac537001500063fc869b0f121dbc83d813b0bbe016401a869b0f121dbc0478001006e390c1a78137008608e48a08193087500de02c80350082023c09d85df006e19dc29b802b004e008c00b8043077e05b411c81bb27ed00de02080370bbe3cc42a5400180b204ec01a87b30082023c09d803700b2000c02a8047006a0f8c029864f0bbe0d3c02183bf06c608e42a593f70a1a0ed48b680010801016601b88e70bbe016434d87890ede010409d83eb006e02648758a1f008e019a04cc037143e04ec01b83eb008a02e476a826f27ba026451240b993721f9404c89d0811f00dc47340538f36014c01b80410276288492383470eea287a029c0371449010650380370d361e240298c17144900de0208037147501062b487f8806f46b40208381011e04ec06b869b0f121cfc34c80b910e20a4c3d985df1d1600dc7128120806f00dc61140b981ae177c34c80b916c6184205cc04106e20e0408e8931011e035c2ef86990172005429d81218242184205cc381023a02e4005411d870204ec1f5931327ba0b6443c40eb896a002a06bc13b06a604dc06b80eb0a461b4c3e782250b9503ae047813b01ae1de41a9813701d5035e06b813b06a64bb40a485230da606c4095811c829304ec1a992ed18c23df4005411d86261a9c95740d782760f8c08e80030276015404785df008604ec1f1834f06160b5c047871d000601548a380d7060e0d5a020c045137201144df869b0f121dbc02985e10082002a073c0e70015051e1f28084828b163400541418606002a09dc13b0f36003c39a413ba0e2011434d87890ede1cfc4be805312c6002c29b85e118560dd2083d06706ee3df2000c1af020e000209cc3e5023904d69628084825f1524a2a412b9256172a063c0c72719) (ReplayFast.packedGroup 6 0x6cc0aa809f1282045405c816b0041000607f80f7018602fc060802b004e008c00b80450076121401b91150122004c23a800b01b603a400781490002034401ac0cf027a00d479280eb021d002e061803b0092039c78d8071006a3e140054049805600ec01b804501fa03c40138023020e01244f0805701020914045c03100e10206022809100263f3c06880b9019619d430e80811655015e01d80c3020e012411f82371e36022c065867700ad022e16182bb217a015e2a680570281012601b80f701fa388412e82cd01ca00d4049403b81fe03dc061802b012247c4870401b801e0092008c01101b60092008c091003614cc07d91f1006e46dc0608011020e034c4008017008a032c05c815302d60614461803b01d60232008c53301ea46dc55d86a701e6038c04681c30116012400881df0129012600b80490225006e281850102160092008c533157620fa006c01b00210006006800080ef006c03b4149a52e00020a3c01b0f5d050e1b48000827f006c2b9413d8036063a09dc01b06dd04e64e38000826f006c32d41359cde0002099c01b273504be00d8f0482574a1c0004123a5120002090c01b17f9047600d90688237006c89a4119a18e000208ac7970001044670d8000821b006c812410b97920002084c8670001041e84980008203006c73140f38d420002074c6c50001039e367800081cb1a7c00040e38d3a000206ec68f0001036e345800081b3006c4fd40d7803627e2069c01b07fd034600d824e819b006c46740cb8d460002064c01b1525031600d8a9081730f74000405f80be24ba05bc05f1105015e00d8056815b006c1334087806a021c03840ab839a012a047c0d301860354280808e81433aa49d2403f8142227c01f80a10153003c45080bc8143000494b89be80f73f5c000405f803600045198015008a27e40528a2b0436028403d805f11ea0f743048e6f089502960078a3281430284515800f15c9028e1e380008143011400d80a113f2086c03dc01b014605442d9824f00f62d6a051c0010036193c2d983dd005a2db40ad8b9281432b8400a8ae4813f06fc3ff80cd174902666e0803881231834000408f9d8e00e2046ccc50a55006e00d800080fb09cc44e406796f638542aa855280c730cc096819b1bf23aa46fb4057839a093a01bc60900010016000800f00361b3c00283e70022431c2e38063006e4d5c026c0350096469c05a854a806f000400283e7006a183445a401180222ff478240138c1e0002002c0010d9e4402000c001000a004c026803723de477c3d191a6809b13240264005809a00040098469000a3162000c81d0002316402b80eb2559015e00a861080a700d407581a301d600e2026c001103900e601a81448033003c05e4013903a003c579400581d63f1c2e68621065e40e42f6400381d623ea000c003009a003c05e8015000a000400c80370a320cec0098b85058e2e4a009c00f002a14aa001c6cb028e00540028037001e02f428c8001003231640228003084e02ac5e2801316ed000e000800300fa00540028037001e02f428c852b16b1000662c8015001e00042e6860519fe019c050852b090e015c5ce805b00a500060008037008a003c05e80390eae00d41dc85e10eee1d1c1ba811f0a99019e03383cc80830104062408981d6012a043cc2d0a9502064f887651351011e02385c280fb01f400c407f97aa04b4694407d811a00da03dc07f06a901c601a854c80df128c3fc406d88fa1fe2035c5770ff101962b587f880b711fc3fc400b8b1e002a02cc5910015012e2c9800a8093162c00540478b32002a021c59d0015004600887f88083005c0a1403b802a4d0a019c449025d001e02d8006805f01ec0178c9f05d232a2017c04905d9009633087f8802b183c02280150c16000401c801900261e1a00ac0150d8e016200ac02500760054022925907da046a00ac6070d8e00ec0128085008631f401d8629008201f483180250d8e021402180f3002a19ec3b4401580760094020807d002a0a7c36380850066010c83180f3001e47ac1ce87f9224201b407a85010f2a01ac333862903ee182c173864f1b7e30bc30c80a301020a6c1cb802f013e1fbc0388109184a0c6c94e40158d8e021401982fd007601048f59063004a010c03e80f3001e01ac3338629002a186c2c28081072e32c200ac6c7010a00cc01d80250086418c079800f008201f41ce867b0c3245d400a82cf001e183c57940338076009436380850086418c079800f008201f48f5839d0ff2448403680f50a021e5403586670c52182c3038045225e0c347ae92d10cf60ad446f806f008e153c0e0803315e5011e33d82c3009e0434893816501c9010e020807d20c618a445b80dd05f2141c7ae4033927611c43fc803307921ce2019c09f039601c4019810080831a4c012403b8c1e3162012c60f001e01140438c590c1618a48318001008200ec99480250cf619d42ed807d23d63d942d28e810ff22f5c7ae88b725aa12942888fb107c2045416684d312e6010c2ae804a804b4ca4007912f004a433416e81e1116d0096314861b2652182c007804723d630c40124047a25e0b6c01386290c364ca402386b70b0a0362023c00f00fa009418193230272411201dc04118b218a4363803b023219d4897861b008e0194015925122a212fc3358f1901a6)) (q (ReplayFast.packedGroup 6 0x5c00e92ed000204d400d911501b6003400281f500e2047c00483750e861d2c1aa809b0bc201da00dc011002a003c8db801a803b005c0088015001e01c400e91b702ae013200ec011002e01c40008005026a011406d911508d600cc0638b3d0111005e008800301b6011403c812700e1004651f800500ca230a000c2cb00010036079800080170b0c000400980a20114005800908d200340ed800101e60212006c001008a065c0728124801700040cb81cd16790026000803701e6039400480450a9201440cb804b01d644040ed80c6801300040228549032e30bc05588b4800f0b1c000400581720002001c0a30003000c0008139022a300405e4003800204e40098005172614ac5ff80450286000c0008139022a28ac1a58ae480074dd4005808f0a650006000800701b20d2c05e40018002000c02180088007001c06c80030256007c06b40038006001c01b81150189000e00682bd000a2e4c07d80e7019619d400380d9006e31f400981150192000c281850100cd000e001852e801b001c00081150f6e268c0664007822a02b40028b93006e31f4000800702520454230400981ce171a003c2c9066e00145c980130572003455d84ed000200145c98013236e1edc21f89a3006e31f48cd8007022a018c03f8b7b122607ec004831f014e087c3c1400d800a2e4c01b8c7d0002045407385c719a601844d1806300fe2dec1c988b2800f001c08a8013017a0d2c58b4007806e004c08a8b2f0026001c08a8b17003e2bf2003c013022a001c02d8b16800f039c06586770a9600145c9803718fa00046ca800702ea06247878c36800f011401f80e7019619dc2a6811f0a96116400085c7000a004c08a83750e861d7448c806f00d2334a002c037000a14440008037029e04c46fe848b1e86171400b40059d5204c45c74001806e004c08a800101aa003409c800500420074003813103420042003c091000e004c000800d0272041c08a80d5000a008400e86a701ba2e4c72a850309fa008c0a2867b0cfe186c02040238002045406a8b9309fa140c9c28a64803b04cc061801d03aa2e4c72a84fd0a4e027485480588043045400080d5001a04e400280070122004c2958471172600760a781a11869001615e811b000900360068115000e47a200bc1311bfa142c70185b5017900467548c36801b003408a8007118d0036008800d0002045c0a78b9309fe00a2008c23b000e024401b8191002e0092006c00d047605d408a80011cb2001c0cf82c5057a2dec0088d271b6e37dc1c9825702c2007c02f40118002001c04884710a3a0042006c0450122001c0068e6d01ce032c33b8001006e004c11d8017222a3954013400d9e2624a411d91f8800f0454003803708c1001e00680070342053c01b80a1000213b406181151bfa30dc00e8e6d05920af40ba819119ca15346f38b7b088234a408280ed062e396405881fb1bf1003600381a1006e028400081150722396456f8d29186e0af48b440078002023c5c940018002024401b8013008a00344008e550476122c0128029000e067c0108022800f00a4048802500f619dc0098e5502ea00dc1628195057a2dec00380b50289001e08b8ce31b6e349c701810504ae00f42aa81fd000e01b451c40298122009403d8677047616cc0098e5502ea34a4705855503fa00a41628073032a0af46dc854d19ca2dec12b803d020a057c0038711087a1c9423b80550a8a37f2014c091002601140cf8c37033600846fe4025846608ec0808123015e11ba011c117025a30d2010c0af016a00e48fc400d972604c401b800d057a2dec0008195032205d4009811500463cbc47780250042375c694870119c9009601b848a804704c40a78037001a0af45bd82c5059200040ca819100e600940ba8091022a02b401180a10e6212346718df71a4e36dc21e805c8047008418f80211a5238346728de7072607ec2788022804b000401b8013022a04444008b93001a03dc08d82bd0756449c8468f2f01bd00360a781a1026230d42438c36800b04bc1d54001804a003401b8091008a00a4068812101ce04e409b800101fa03dc0388005055e23dc16640298052039c03881db010900a60228029020e04740a14029822a3c6c0a3800d006e122c0488f1f0052000407e80f7055e0b3488a8083009e15240a280bb10f245b485f40299e36051c0708140801b004c022880101ce032c33b800d004a153409f8108801b004c40080e7022a033c084800d004b0454012402789fa0512011c0ed016500860988df8802f04e4022813b091200a495381828023039c023400b8016005c01280018016011403880170002004200bc2cb0229000600580fb0002046401580c3090a00dc05f80ef01f203042d78091010e014c55682e1058a1184017897c802301d4018400b8016005c01580231f6e037408380a3054a03a408683ac801700ac04880130016021c05f80010122004c0058021008a009c008808a804f149408c40118122004c00580bf018200dc0138023002e004406d80e90069004604b80010122004c00580c3005600dc246809900220e7c08140118026024405a8010804302e43db401b81d2440403889d900990046048801300f2002e061802b006e123401391f1222a002c00d80110a55002e061802b006e123488a80f5017e01140008027002e) (q (ReplayFast.packedGroup 2 0x1f4067888c80070244002890d001e2452000c0010026001400188f5036a003c57e400380020244516876500020244516800b000e004c0028009145606d4448802d00064bb4238852b1149002600080a4800702dc000c0910022011400280a9006e004409a8001002e006c88a84590022005400180070016) (ReplayFast.packedGroup 0 0x22800d000a00fc000806b0fe6000ca2285e10eee1d1c00c87f106e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30143 : (runProg 6 (evenMask 217) (s30143,get4 s30143 0) p30143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h61 h64 h84 h93 h100 h107 h108 h110 h116 h118
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s30143 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4386 u29 29) u93 93) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z736 71),(R (R (R Z5517 u29 29) u53 53) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1601 u93 93),Z6788,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2665,(R Z7743 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4737 u29 29) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z897,(R (R Z5617 u45 45) u107 107),Z897,Z897⟩,⟨Z1788,Z6926,Z1788,Z1788⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z370 71),(R Z4873 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1110,(R (R Z5790 u45 45) u107 107),Z1110,Z1110⟩,⟨(R u71 Z2012 71),Z7181,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3388⟩,⟨⟨(R u44 Z555 44),Z5245,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1326,(R Z6494 u28 28),Z1326,Z1326⟩,⟨(R u44 Z2262 44),Z7378,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4434 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z779,(R (R Z5539 u29 29) u93 93),Z779,Z779⟩,⟨Z1640,Z6815,Z1640,Z1640⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z293,(R Z4787 u100 100),Z293,Z293⟩,⟨(R Z942 u20 20),(R Z5669 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u44 Z1836 44),Z6976,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u116 Z3115 116)⟩,⟨⟨Z446,Z4935,Z446,Z446⟩,⟨(R u7 Z1148 7),(R (R (R Z5834 u45 45) u53 53) u63 63),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2064,(R Z7238 u28 28),Z2064,Z2064⟩,Z3471⟩,⟨⟨(R Z597 u108 108),(R (R Z5288 u45 45) u53 53),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1379,Z6713,Z1379,Z1379⟩,⟨Z2437,Z7456,Z2437,Z2437⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4556 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z800,(R (R (R Z5559 u29 29) u45 45) u93 93),Z800,Z800⟩,⟨(R u1 Z1666 1),Z6848,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2869⟩,⟨⟨(R u71 Z321 71),(R (R Z4824 u29 29) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z5704 u53 53) u63 63) u100 100),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1920,Z7038,Z1920,Z1920⟩,(R Z3261 u125 125)⟩,⟨⟨Z481,(R (R (R Z4978 u29 29) u63 63) u93 93),Z481,Z481⟩,⟨(R Z1205 u20 20),Z5974,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2131 u107 107),Z7294,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3566⟩,⟨⟨Z654,(R Z5344 u45 45),Z654,Z654⟩,⟨Z1426,Z6737,Z1426,Z1426⟩,⟨Z2500,Z7581,Z2500,Z2500⟩,Z4098⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4643 u45 45),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z847 65),(R (R (R Z5581 u29 29) u53 53) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,Z6896,Z1729,Z1729⟩,Z2914⟩,⟨⟨(R u7 Z338 7),(R (R Z4848 u63 63) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1073 u93 93),(R Z5758 u107 107),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1963,(R Z7118 u28 28),Z1963,Z1963⟩,Z3321⟩,⟨⟨Z518,(R Z5052 u53 53),Z518,Z518⟩,⟨Z1228,(R Z6194 u28 28),Z1228,Z1228⟩,⟨(R u44 Z2246 44),Z7336,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3663⟩,⟨⟨(R Z700 u110 110),(R Z5383 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1539 126),Z6765,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),Z7653,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4392 u29 29) u45 45) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z745 71),(R (R (R (R Z5523 u29 29) u93 93) u100 100) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1605 u93 93),Z6795,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7749 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4747 u53 53),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z903 84),(R (R Z5624 u63 63) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6937,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u1 Z398 1),(R Z4880 u45 45),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1119,(R (R (R Z5795 u45 45) u63 63) u107 107),Z1119,Z1119⟩,⟨(R u71 Z2019 71),Z7193,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3424⟩,⟨⟨(R u44 Z564 44),(R (R Z5257 u63 63) u100 100),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1337,(R u61 (R Z6535 u28 28) 61),Z1337,Z1337⟩,⟨Z2336,Z7418,Z2336,Z2336⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4455 u53 53),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z784,(R (R (R Z5543 u29 29) u45 45) u93 93),Z784,Z784⟩,⟨Z1644,Z6831,Z1644,Z1644⟩,Z2853⟩,⟨⟨Z297,Z4792,Z297,Z297⟩,⟨(R u84 Z948 84),(R (R Z5673 u100 100) u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1897 u45 45) u53 53),Z6985,(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,(R u126 Z3206 126)⟩,⟨⟨Z459,(R Z4948 u53 53),Z459,Z459⟩,⟨(R u71 Z1165 71),(R (R Z5849 u53 53) u63 63),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2076,(R Z7250 u28 28),Z2076,Z2076⟩,Z3500⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z5309 u53 53) u63 63),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1387,Z6717,Z1387,Z1387⟩,⟨(R Z2449 u107 107),Z7474,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4590 u45 45) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z804,(R (R (R Z5564 u29 29) u45 45) u93 93),Z804,Z804⟩,⟨(R u65 Z1694 65),Z6856,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2875⟩,⟨⟨(R u71 Z326 71),(R Z4830 u45 45),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5716 u63 63),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1924,(R Z7058 u28 28),Z1924,Z1924⟩,(R u126 Z3293 126)⟩,⟨⟨Z485,(R (R Z5001 u63 63) u100 100),Z485,Z485⟩,⟨Z1212,(R u61 Z6003 61),Z1212,Z1212⟩,⟨Z2171,Z7299,Z2171,Z2171⟩,Z3572⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5356 u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1430,Z6743,Z1430,Z1430⟩,⟨(R Z2504 u110 110),Z7605,(R Z2504 u110 110),(R Z2504 u110 110)⟩,(R (R Z4198 u29 29) u93 93)⟩⟩,⟨⟨⟨Z141,(R Z4671 u63 63),Z141,Z141⟩,⟨(R u65 Z854 65),(R (R (R Z5586 u29 29) u63 63) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1755,Z6905,Z1755,Z1755⟩,Z2924⟩,⟨⟨(R u7 Z342 7),Z4857,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1077,(R (R Z5764 u45 45) u53 53),Z1077,Z1077⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7132 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3335⟩,⟨⟨Z531,Z5202,Z531,Z531⟩,⟨(R u121 Z1271 121),(R u61 (R Z6255 u28 28) 61),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u44 Z2250 44),Z7342,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3732⟩,⟨⟨(R Z704 u110 110),(R Z5391 u45 45),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1545 126),(R Z6769 u28 28),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 Z2589 116),(R Z7691 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4283 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4408 u29 29) u53 53) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z751 71),(R (R (R Z5529 u29 29) u93 93) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6800,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z7758 u28 28),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨Z269,(R Z4772 u100 100),Z269,Z269⟩,⟨Z907,(R Z5646 u63 63),Z907,Z907⟩,⟨(R u44 Z1820 44),Z6941,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u65 Z422 65),Z4887,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1127 u118 118),(R (R Z5801 u63 63) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2030,Z7201,Z2030,Z2030⟩,Z3430⟩,⟨⟨Z577,(R Z5269 u45 45),Z577,Z577⟩,⟨Z1341,(R Z6546 u28 28),Z1341,Z1341⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7444 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4466 u63 63),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z790,(R (R Z5549 u29 29) u93 93),Z790,Z790⟩,⟨Z1653,Z6836,Z1653,Z1653⟩,Z2859⟩,⟨⟨(R u7 Z308 7),(R Z4798 u63 63),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z997 84),(R (R Z5678 u100 100) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1902,(R Z6996 u28 28),Z1902,Z1902⟩,Z3244⟩,⟨⟨Z470,(R (R Z4968 u29 29) u93 93),Z470,Z470⟩,⟨(R u71 Z1172 71),(R (R Z5871 u53 53) u63 63),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2080,(R Z7256 u28 28),Z2080,Z2080⟩,Z3517⟩,⟨⟨Z638,(R (R Z5330 u29 29) u93 93),Z638,Z638⟩,⟨Z1391,Z6723,Z1391,Z1391⟩,⟨(R Z2453 u107 107),(R Z7502 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4600 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z808,(R (R (R Z5571 u29 29) u63 63) u93 93),Z808,Z808⟩,⟨(R u65 Z1701 65),Z6864,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2888⟩,⟨⟨(R u71 Z330 71),(R Z4838 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1044 u29 29),(R Z5729 u45 45),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1937,Z7074,Z1937,Z1937⟩,(R u126 Z3303 126)⟩,⟨⟨Z489,Z5019,Z489,Z489⟩,⟨(R u84 Z1220 84),(R u61 Z6043 61),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z7310 u28 28),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3620⟩,⟨⟨Z681,(R Z5372 u63 63),Z681,Z681⟩,⟨(R u84 Z1434 84),Z6751,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2542 121),Z7617,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4710 u53 53),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z873,(R (R Z5597 u63 63) u100 100),Z873,Z873⟩,⟨(R Z1759 u100 100),Z6910,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z362 71),Z4862,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5770 u53 53),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z7147,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3355⟩,⟨⟨(R Z544 u107 107),(R (R Z5224 u29 29) u93 93),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1288,(R Z6362 u28 28),Z1288,Z1288⟩,⟨(R u44 Z2254 44),(R Z7354 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3778⟩,⟨⟨(R u7 Z713 7),(R (R Z5414 u53 53) u63 63),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1584,Z6774,Z1584,Z1584⟩,⟨Z2632,Z7712,Z2632,Z2632⟩,(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4416 u29 29) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z771,(R (R (R Z5534 u29 29) u45 45) u93 93),Z771,Z771⟩,⟨Z1635,(R Z6808 u28 28),Z1635,Z1635⟩,⟨Z2764,Z7777,Z2764,Z2764⟩⟩,⟨⟨Z289,Z4777,Z289,Z289⟩,⟨Z915,(R (R Z5664 u45 45) u100 100),Z915,Z915⟩,⟨(R u44 Z1827 44),Z6964,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z3071⟩,⟨⟨(R u65 Z430 65),(R Z4902 u63 63),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1137 7),(R (R Z5819 u45 45) u53 53),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2044,Z7208,Z2044,Z2044⟩,Z3452⟩,⟨⟨Z593,(R (R Z5277 u45 45) u107 107),Z593,Z593⟩,⟨Z1372,(R u61 Z6611 61),Z1372,Z1372⟩,⟨Z2429,(R Z7448 u28 28),Z2429,Z2429⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4531,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z796,(R (R (R Z5554 u29 29) u93 93) u107 107),Z796,Z796⟩,⟨Z1657,(R Z6842 u28 28),Z1657,Z1657⟩,Z2864⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4817 u29 29) u93 93) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5687 u100 100),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1909,Z7017,Z1909,Z1909⟩,Z3257⟩,⟨⟨Z477,(R (R Z4972 u29 29) u93 93),Z477,Z477⟩,⟨Z1191,(R u61 Z5935 61),Z1191,Z1191⟩,⟨(R u121 Z2117 121),Z7265,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3545⟩,⟨⟨(R Z650 u93 93),(R (R (R Z5336 u29 29) u53 53) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u84 Z1422 84),Z6732,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2463,(R Z7524 u28 28),Z2463,Z2463⟩,(R Z4047 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4618 u63 63) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z817 1),(R (R Z5575 u29 29) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,(R Z6891 u28 28),Z1712,Z1712⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨Z334,(R Z4843 u100 100),Z334,Z334⟩,⟨Z1056,(R (R Z5753 u45 45) u107 107),Z1056,Z1056⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7085 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3315⟩,⟨⟨Z493,(R (R Z5028 u63 63) u107 107),Z493,Z493⟩,⟨Z1224,(R u61 Z6083 61),Z1224,Z1224⟩,⟨Z2207,Z7325,Z2207,Z2207⟩,Z3647⟩,⟨⟨Z689,Z5376,Z689,Z689⟩,⟨(R u84 Z1438 84),Z6757,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2550 121),(R Z7646 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4232⟩⟩,⟨⟨⟨Z194,Z4722,Z194,Z194⟩,⟨(R u84 Z891 84),Z5610,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1763,Z6920,Z1763,Z1763⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z366 71),(R Z4867 u63 63),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1104,(R Z5784 u53 53),Z1104,Z1104⟩,⟨(R u7 Z1995 7),Z7173,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3375⟩,⟨⟨Z548,(R (R (R Z5231 u29 29) u53 53) u93 93),Z548,Z548⟩,⟨Z1315,(R Z6410 u28 28),Z1315,Z1315⟩,⟨(R u44 Z2258 44),(R Z7361 u28 28),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3823⟩,⟨⟨(R u7 Z720 7),(R (R Z5511 u29 29) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1589,(R Z6783 u28 28),Z1589,Z1589⟩,⟨(R u116 Z2645 116),(R Z7734 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R (R (R Z4376 u29 29) u93 93) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4388 u29 29) u93 93) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z739 71),(R (R Z5519 u29 29) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1602 u93 93),Z6790,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u116 Z2693 116),(R Z7745 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4741,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z899,(R Z5618 u107 107),Z899,Z899⟩,⟨Z1791,Z6927,Z1791,Z1791⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z386,(R Z4874 u107 107),Z386,Z386⟩,⟨Z1113,(R (R Z5791 u45 45) u107 107),Z1113,Z1113⟩,⟨(R u71 Z2013 71),Z7182,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3413⟩,⟨⟨Z557,(R Z5248 u100 100),Z557,Z557⟩,⟨Z1328,Z6506,Z1328,Z1328⟩,⟨(R u44 Z2265 44),Z7385,(R u44 Z2265 44),(R u44 Z2265 44)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4443,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z780,(R (R Z5540 u29 29) u93 93),Z780,Z780⟩,⟨Z1641,Z6818,Z1641,Z1641⟩,(R Z2771 u125 125)⟩,⟨⟨Z294,Z4789,Z294,Z294⟩,⟨(R u84 Z944 84),(R Z5670 u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1841 u52 52),Z6979,(R Z1841 u52 52),(R Z1841 u52 52)⟩,(R Z3120 u108 108)⟩,⟨⟨Z452,(R (R Z4938 u29 29) u93 93),Z452,Z452⟩,⟨(R u7 Z1149 7),(R (R Z5836 u45 45) u63 63),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2070,Z7241,Z2070,Z2070⟩,Z3472⟩,⟨⟨(R Z598 u108 108),Z5296,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1381,Z6714,Z1381,Z1381⟩,⟨Z2441,Z7460,Z2441,Z2441⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4564,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z801,(R (R (R Z5560 u29 29) u45 45) u93 93),Z801,Z801⟩,⟨(R u1 Z1672 1),Z6849,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2872⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4825 u29 29) u63 63) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5706 u63 63) u100 100),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1921,(R Z7043 u28 28),Z1921,Z1921⟩,(R Z3263 u125 125)⟩,⟨⟨Z482,Z4989,Z482,Z482⟩,⟨(R Z1207 u20 20),(R Z5990 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2136,Z7295,Z2136,Z2136⟩,Z3568⟩,⟨⟨Z657,(R Z5351 u63 63),Z657,Z657⟩,⟨Z1427,(R Z6738 u28 28),Z1427,Z1427⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7590 u28 28),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,(R Z4108 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4647 u45 45) u63 63),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z849 65),(R (R (R Z5582 u29 29) u53 53) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,Z6902,Z1743,Z1743⟩,(R u116 Z2921 116)⟩,⟨⟨(R u7 Z339 7),Z4849,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1074 u93 93),(R Z5759 u107 107),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7129 u28 28),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3323⟩,⟨⟨Z519,(R (R Z5194 u29 29) u93 93),Z519,Z519⟩,⟨Z1232,(R u61 (R Z6195 u28 28) 61),Z1232,Z1232⟩,⟨(R u44 Z2247 44),Z7337,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3672⟩,⟨⟨(R Z701 u110 110),(R Z5384 u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1541 126),Z6766,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z7668,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,Z4271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4399 u29 29) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z746 71),(R (R (R (R Z5524 u29 29) u45 45) u93 93) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,Z6797,Z1606,Z1606⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7751 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z247,Z4749,Z247,Z247⟩,⟨(R u84 Z904 84),(R (R Z5631 u45 45) u63 63),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6938,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4882 u45 45) u63 63),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1124 u118 118),(R Z5796 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2021 71),Z7195,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3425⟩,⟨⟨Z573,(R Z5260 u45 45),Z573,Z573⟩,⟨Z1338,(R Z6538 u28 28),Z1338,Z1338⟩,⟨Z2339,Z7422,Z2339,Z2339⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4456 u53 53),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z785,(R (R Z5544 u29 29) u93 93),Z785,Z785⟩,⟨Z1646,Z6832,Z1646,Z1646⟩,Z2854⟩,⟨⟨Z298,Z4793,Z298,Z298⟩,⟨(R u84 Z950 84),(R (R Z5674 u100 100) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1898,(R Z6993 u28 28),Z1898,Z1898⟩,(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩,⟨⟨Z462,Z4950,Z462,Z462⟩,⟨(R u71 Z1167 71),(R (R Z5859 u53 53) u63 63),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2077 u100 100),(R Z7251 u28 28),(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3501⟩,⟨⟨Z626,(R Z5319 u45 45),Z626,Z626⟩,⟨Z1388,Z6719,Z1388,Z1388⟩,⟨(R Z2450 u107 107),Z7478,(R Z2450 u107 107),(R Z2450 u107 107)⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4594 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z805,(R (R (R (R Z5565 u29 29) u45 45) u63 63) u93 93),Z805,Z805⟩,⟨(R u65 Z1695 65),Z6858,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2876⟩,⟨⟨(R u71 Z327 71),(R Z4834 u53 53),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5718 u107 107),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1925,Z7060,Z1925,Z1925⟩,(R u126 Z3294 126)⟩,⟨⟨Z486,(R Z5013 u45 45),Z486,Z486⟩,⟨(R u84 Z1213 84),Z6010,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2183 u108 108) u110 110),Z7300,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3613⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5360 u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1431 84),Z6747,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2506 u108 108) u110 110),Z7612,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,(R (R Z4199 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4683,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u65 Z856 65),(R Z5588 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1756,Z6906,Z1756,Z1756⟩,(R Z2928 u118 118)⟩,⟨⟨(R u7 Z343 7),(R Z4859 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1079,(R Z5765 u45 45),Z1079,Z1079⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7136 u28 28),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3351⟩,⟨⟨Z540,Z5206,Z540,Z540⟩,⟨(R u121 Z1276 121),(R Z6310 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2251 44),(R Z7343 u28 28),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3756⟩,⟨⟨Z705,(R Z5394 u45 45),Z705,Z705⟩,⟨(R u126 Z1546 126),Z6770,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 Z2602 116),(R Z7692 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4284 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4411 u29 29) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z754,(R (R (R Z5530 u29 29) u93 93) u100 100),Z754,Z754⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6801,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2757,(R Z7762 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z270,Z4774,Z270,Z270⟩,⟨Z908,(R (R Z5649 u53 53) u63 63),Z908,Z908⟩,⟨Z1822,Z6945,Z1822,Z1822⟩,(R u121 Z3057 121)⟩,⟨⟨(R u65 Z424 65),(R Z4888 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1128 u118 118),(R (R Z5812 u53 53) u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2036,Z7203,Z2036,Z2036⟩,Z3441⟩,⟨⟨Z578,Z5270,Z578,Z578⟩,⟨Z1358,(R u61 (R Z6551 u28 28) 61),Z1358,Z1358⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7445 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4478 u100 100) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z791,(R (R (R Z5550 u29 29) u63 63) u93 93),Z791,Z791⟩,⟨Z1654,(R Z6839 u28 28),Z1654,Z1654⟩,Z2860⟩,⟨⟨(R u7 Z309 7),(R Z4812 u63 63),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z998 84),(R (R (R Z5679 u63 63) u100 100) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1903,Z7002,Z1903,Z1903⟩,Z3254⟩,⟨⟨Z472,(R (R Z4969 u29 29) u93 93),Z472,Z472⟩,⟨(R u71 Z1174 71),(R u61 Z5875 61),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2081 u100 100),Z7258,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3521⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5332 u29 29) u45 45) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1392,Z6724,Z1392,Z1392⟩,⟨Z2454,Z7505,Z2454,Z2454⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4602 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z809,(R (R Z5572 u29 29) u93 93),Z809,Z809⟩,⟨(R u65 Z1703 65),Z6866,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z331 71),(R Z4839 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z5730 u45 45),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7075,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u126 Z3304 126)⟩,⟨⟨Z490,(R Z5020 u63 63),Z490,Z490⟩,⟨(R u84 Z1221 84),(R Z6062 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u44 Z2194 44),Z7313,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3642⟩,⟨⟨Z683,(R Z5373 u107 107),Z683,Z683⟩,⟨(R u84 Z1435 84),Z6753,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2544 121),(R Z7633 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z4224 u45 45)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4711 u53 53),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z882,Z5606,Z882,Z882⟩,⟨(R Z1760 u100 100),Z6911,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z363 71),(R Z4864 u53 53),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5772,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z7153,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3357⟩,⟨⟨(R Z545 u107 107),(R (R Z5225 u29 29) u93 93),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z6374,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2255 44),(R Z7355 u28 28),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3780⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5430 u29 29) u63 63) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1585,Z6779,Z1585,Z1585⟩,⟨(R u116 Z2640 116),Z7713,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R (R Z4370 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4419 u29 29) u63 63) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z774,(R (R Z5535 u29 29) u93 93),Z774,Z774⟩,⟨Z1637,Z6810,Z1637,Z1637⟩,⟨(R (R Z2766 u118 118) u125 125),Z7779,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z290,Z4782,Z290,Z290⟩,⟨Z928,(R Z5665 u100 100),Z928,Z928⟩,⟨(R u44 Z1829 44),Z6965,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z431 65),Z4921,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1139 7),(R Z5820 u45 45),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2047,Z7220,Z2047,Z2047⟩,Z3454⟩,⟨⟨(R Z594 u108 108),(R Z5278 u107 107),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1373,Z6634,Z1373,Z1373⟩,⟨Z2430,(R Z7452 u28 28),Z2430,Z2430⟩,Z3907⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4532,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z797,(R (R (R (R Z5555 u29 29) u53 53) u93 93) u107 107),Z797,Z797⟩,⟨Z1658,(R Z6843 u28 28),Z1658,Z1658⟩,Z2865⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4818 u29 29) u45 45) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5691 u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1911,Z7022,Z1911,Z1911⟩,(R Z3258 u125 125)⟩,⟨⟨Z478,(R (R Z4974 u29 29) u93 93),Z478,Z478⟩,⟨Z1197,Z5958,Z1197,Z1197⟩,⟨(R u121 Z2119 121),Z7272,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3546⟩,⟨⟨(R Z651 u93 93),(R (R Z5337 u29 29) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1423,Z6733,Z1423,Z1423⟩,⟨Z2488,(R Z7526 u28 28),Z2488,Z2488⟩,(R (R Z4067 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4619 u63 63) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z823 1),(R (R (R Z5576 u29 29) u63 63) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1715,Z6893,Z1715,Z1715⟩,(R u116 Z2909 116)⟩,⟨⟨(R u7 Z335 7),(R (R Z4845 u53 53) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1062,(R Z5754 u107 107),Z1062,Z1062⟩,⟨Z1951,Z7100,Z1951,Z1951⟩,Z3317⟩,⟨⟨Z503,(R Z5030 u45 45),Z503,Z503⟩,⟨(R u84 Z1225 84),(R u61 Z6111 61),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u44 Z2243 44),Z7332,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3649⟩,⟨⟨Z690,(R Z5378 u53 53),Z690,Z690⟩,⟨Z1439,Z6759,Z1439,Z1439⟩,⟨(R u121 Z2551 121),(R Z7647 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4246⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4727 u63 63),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z892 84),(R Z5613 u53 53),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1764 u100 100),(R Z6922 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z367 71),(R Z4869 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1105,(R (R Z5785 u53 53) u63 63),Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z7176,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3382⟩,⟨⟨(R u44 Z550 44),(R (R Z5233 u29 29) u93 93),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1317,(R u61 (R Z6411 u28 28) 61),Z1317,Z1317⟩,⟨(R u44 Z2259 44),Z7364,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3827⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5512 u29 29) u93 93) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1597,Z6784,Z1597,Z1597⟩,⟨(R u116 Z2646 116),(R Z7735 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R (R Z4379 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4389 u29 29) u45 45) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z740 71),(R (R (R Z5521 u29 29) u93 93) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1603 u93 93),Z6793,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7747 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4743 u45 45),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z901 84),(R (R Z5621 u53 53) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6933,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z4875 u63 63) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1114,(R (R (R Z5792 u45 45) u53 53) u107 107),Z1114,Z1114⟩,⟨(R u71 Z2016 71),Z7191,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3415⟩,⟨⟨(R u44 Z559 44),(R (R Z5249 u100 100) u107 107),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1331,(R u61 Z6515 61),Z1331,Z1331⟩,⟨Z2332,(R Z7413 u28 28),Z2332,Z2332⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4447,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z781,(R (R (R Z5541 u29 29) u63 63) u93 93),Z781,Z781⟩,⟨Z1642,(R Z6829 u28 28),Z1642,Z1642⟩,Z2825⟩,⟨⟨Z295,(R Z4790 u107 107),Z295,Z295⟩,⟨(R u84 Z945 84),(R (R Z5671 u63 63) u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1871,Z6981,Z1871,Z1871⟩,(R u126 Z3200 126)⟩,⟨⟨Z453,(R Z4944 u45 45),Z453,Z453⟩,⟨(R u71 Z1158 71),(R (R Z5837 u45 45) u63 63),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2071,(R Z7248 u28 28),Z2071,Z2071⟩,Z3489⟩,⟨⟨(R Z620 u29 29),(R Z5297 u63 63),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1384,Z6715,Z1384,Z1384⟩,⟨Z2443,Z7461,Z2443,Z2443⟩,(R (R Z3995 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4578,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z802,(R (R (R (R Z5562 u29 29) u45 45) u53 53) u93 93),Z802,Z802⟩,⟨(R u65 Z1689 65),Z6851,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2873⟩,⟨⟨(R u71 Z324 71),Z4828,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5710,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1922,Z7046,Z1922,Z1922⟩,(R u126 Z3291 126)⟩,⟨⟨Z483,(R Z4990 u63 63),Z483,Z483⟩,⟨(R u84 Z1209 84),Z5998,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u44 Z2151 44),(R Z7297 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3569⟩,⟨⟨Z663,(R Z5352 u100 100),Z663,Z663⟩,⟨(R u84 Z1428 84),Z6740,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7591 u28 28),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,(R Z4120 u63 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4663,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z851 65),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,Z6903,Z1744,Z1744⟩,(R u116 Z2922 116)⟩,⟨⟨(R u7 Z340 7),Z4852,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1075 u93 93),(R (R Z5760 u63 63) u107 107),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z1972 u110 110),(R Z7130 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3325⟩,⟨⟨Z522,Z5198,Z522,Z522⟩,⟨(R u121 Z1265 121),Z6206,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 Z2248 44),Z7338,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3677⟩,⟨⟨(R Z702 u110 110),(R Z5387 u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1542 126),Z6767,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z7689 u28 28),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4403 u29 29) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z748 71),(R (R (R Z5525 u29 29) u93 93) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,Z6798,Z1614,Z1614⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7753 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z267,(R Z4750 u63 63),Z267,Z267⟩,⟨(R u84 Z905 84),Z5636,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1817 u107 107),Z6939,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z418 65),Z4883,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1125 u118 118),(R (R Z5798 u53 53) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2022 71),Z7196,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3427⟩,⟨⟨Z574,Z5266,Z574,Z574⟩,⟨Z1339,(R Z6542 u28 28),Z1339,Z1339⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7424 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4458,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z787,(R (R Z5545 u29 29) u93 93),Z787,Z787⟩,⟨Z1651,Z6833,Z1651,Z1651⟩,Z2855⟩,⟨⟨(R u7 Z302 7),(R Z4795 u53 53),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z952 84),(R (R (R Z5676 u53 53) u100 100) u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1899,(R Z6994 u28 28),Z1899,Z1899⟩,Z3242⟩,⟨⟨Z467,(R Z4951 u63 63),Z467,Z467⟩,⟨(R u71 Z1169 71),(R Z5861 u63 63),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2078 u100 100),(R Z7252 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3503⟩,⟨⟨Z629,(R (R (R Z5328 u29 29) u93 93) u100 100),Z629,Z629⟩,⟨Z1389,Z6720,Z1389,Z1389⟩,⟨Z2451,Z7482,Z2451,Z2451⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4595 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z806,(R (R (R Z5568 u29 29) u53 53) u93 93),Z806,Z806⟩,⟨(R u65 Z1698 65),Z6860,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2877⟩,⟨⟨(R u71 Z328 71),Z4836,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1017 84),(R Z5723 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1928,Z7061,Z1928,Z1928⟩,(R u126 Z3301 126)⟩,⟨⟨Z487,Z5015,Z487,Z487⟩,⟨(R u84 Z1215 84),Z6018,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2185 u108 108) u110 110),Z7301,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3615⟩,⟨⟨Z679,(R (R Z5362 u63 63) u100 100),Z679,Z679⟩,⟨Z1432,Z6749,Z1432,Z1432⟩,⟨(R u121 Z2538 121),Z7613,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4203⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4684,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z859,(R (R Z5589 u100 100) u107 107),Z859,Z859⟩,⟨Z1757,(R Z6907 u28 28),Z1757,Z1757⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z344 7),(R Z4860 u45 45),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1082,(R (R Z5767 u45 45) u63 63),Z1082,Z1082⟩,⟨Z1977,Z7145,Z1977,Z1977⟩,Z3352⟩,⟨⟨(R Z541 u107 107),(R Z5207 u63 63),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u121 Z1277 121),(R u61 (R Z6311 u28 28) 61),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2252 44),Z7346,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3763⟩,⟨⟨(R u7 Z707 7),Z5403,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1547 u93 93),Z6771,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2611 u118 118),Z7698,(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z4311 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4414 u29 29) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z758,(R (R (R (R Z5531 u29 29) u63 63) u93 93) u100 100),Z758,Z758⟩,⟨Z1633,Z6806,Z1633,Z1633⟩,⟨Z2758,(R Z7767 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z287,(R Z4775 u107 107),Z287,Z287⟩,⟨Z909,(R (R Z5655 u45 45) u100 100),Z909,Z909⟩,⟨(R u44 Z1823 44),Z6952,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z427 65),(R Z4893 u63 63),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5813 u53 53) u63 63) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2041,Z7204,Z2041,Z2041⟩,Z3443⟩,⟨⟨Z583,Z5275,Z583,Z583⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z6566 u28 28),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R Z2347 u125 125),(R Z7446 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4486 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z794,(R (R (R (R Z5551 u29 29) u45 45) u93 93) u107 107),Z794,Z794⟩,⟨Z1655,(R Z6840 u28 28),Z1655,Z1655⟩,Z2862⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4814 u29 29) u93 93) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5684 u45 45) u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1905,Z7009,Z1905,Z1905⟩,Z3255⟩,⟨⟨Z473,(R (R (R Z4970 u29 29) u93 93) u107 107),Z473,Z473⟩,⟨(R u71 Z1175 71),(R u61 (R Z5915 u28 28) 61),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2082 u100 100),Z7259,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3522⟩,⟨⟨Z647,(R (R Z5333 u29 29) u93 93),Z647,Z647⟩,⟨Z1393,Z6725,Z1393,Z1393⟩,⟨(R u44 Z2459 44),Z7515,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z4042⟩⟩,⟨⟨⟨Z87,(R Z4610 u107 107),Z87,Z87⟩,⟨Z810,(R (R (R Z5573 u29 29) u53 53) u93 93),Z810,Z810⟩,⟨(R u65 Z1704 65),Z6869,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z332 71),(R (R Z4840 u100 100) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1050,Z5736,Z1050,Z1050⟩,⟨(R (R Z1948 u46 46) u54 54),Z7083,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u126 Z3305 126)⟩,⟨⟨Z491,(R Z5022 u107 107),Z491,Z491⟩,⟨Z1222,Z6074,Z1222,Z1222⟩,⟨(R u44 Z2196 44),Z7314,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3644⟩,⟨⟨Z684,(R Z5374 u45 45),Z684,Z684⟩,⟨Z1436,(R Z6754 u28 28),Z1436,Z1436⟩,⟨(R u121 Z2547 121),Z7636,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4227⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4712 u53 53),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z884,(R Z5608 u107 107),Z884,Z884⟩,⟨(R Z1761 u100 100),Z6916,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z364 71),Z4865,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5773 u63 63),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z7155,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3372⟩,⟨⟨Z546,(R (R (R Z5227 u29 29) u45 45) u93 93),Z546,Z546⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R u61 Z6375 61),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2256 44),(R Z7356 u28 28),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3782⟩,⟨⟨(R u7 Z716 7),(R (R Z5473 u45 45) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1586,Z6780,Z1586,Z1586⟩,⟨(R u116 Z2643 116),Z7715,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R (R Z4371 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4420 u29 29) u63 63) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z777,(R (R Z5536 u29 29) u93 93),Z777,Z777⟩,⟨Z1638,Z6811,Z1638,Z1638⟩,⟨(R (R Z2767 u118 118) u125 125),Z7798,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z291,(R Z4783 u63 63),Z291,Z291⟩,⟨(R Z938 u20 20),(R Z5666 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1831,(R Z6972 u28 28),Z1831,Z1831⟩,(R u116 Z3102 116)⟩,⟨⟨Z436,(R (R Z4923 u29 29) u93 93),Z436,Z436⟩,⟨(R u7 Z1141 7),(R (R Z5822 u45 45) u63 63),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,Z7227,Z2058,Z2058⟩,Z3469⟩,⟨⟨(R Z595 u108 108),(R Z5283 u107 107),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1375,(R u61 Z6635 61),Z1375,Z1375⟩,⟨Z2431,Z7454,Z2431,Z2431⟩,Z3923⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4551 u63 63),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z798,(R (R (R Z5557 u29 29) u93 93) u107 107),Z798,Z798⟩,⟨Z1659,(R Z6845 u28 28),Z1659,Z1659⟩,Z2866⟩,⟨⟨(R u71 Z319 71),(R (R Z4819 u29 29) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5692 u63 63) u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1914,Z7024,Z1914,Z1914⟩,(R Z3259 u125 125)⟩,⟨⟨Z479,(R (R (R Z4975 u29 29) u53 53) u93 93),Z479,Z479⟩,⟨Z1202,(R u61 Z5959 61),Z1202,Z1202⟩,⟨(R u121 Z2126 121),Z7273,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3550⟩,⟨⟨Z652,(R (R Z5338 u29 29) u93 93),Z652,Z652⟩,⟨Z1424,Z6734,Z1424,Z1424⟩,⟨Z2489,Z7532,Z2489,Z2489⟩,(R (R Z4068 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4627 u45 45),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z843 65),(R (R Z5579 u29 29) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,Z6894,Z1724,Z1724⟩,(R u116 Z2910 116)⟩,⟨⟨(R u7 Z336 7),(R Z4846 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1070 u93 93),(R Z5755 u107 107),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1954,Z7107,Z1954,Z1954⟩,Z3318⟩,⟨⟨Z514,Z5040,Z514,Z514⟩,⟨(R u84 Z1226 84),Z6142,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u44 Z2244 44),(R Z7333 u28 28),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3656⟩,⟨⟨Z692,Z5380,Z692,Z692⟩,⟨(R u84 Z1440 84),Z6761,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2556,(R Z7649 u28 28),Z2556,Z2556⟩,(R (R Z4259 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4731 u63 63),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z894 84),Z5615,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1768,Z6924,Z1768,Z1768⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z368 71),(R Z4870 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1107,(R Z5787 u63 63),Z1107,Z1107⟩,⟨(R u71 Z2007 71),(R Z7178 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3385⟩,⟨⟨Z551,(R (R (R Z5234 u29 29) u63 63) u93 93),Z551,Z551⟩,⟨Z1320,(R Z6454 u28 28),Z1320,Z1320⟩,⟨(R u44 Z2260 44),Z7370,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3828⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5513 u29 29) u45 45) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1598,Z6785,Z1598,Z1598⟩,⟨(R u116 Z2647 116),(R Z7741 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R (R Z4383 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4391 u29 29) u45 45) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z742 71),(R (R (R Z5522 u29 29) u93 93) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1604,Z6794,Z1604,Z1604⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7748 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4745,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z902 84),(R Z5623 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1814 u100 100),(R Z6936 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u1 Z392 1),(R Z4876 u45 45),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1116,(R (R Z5793 u45 45) u107 107),Z1116,Z1116⟩,⟨(R u71 Z2018 71),(R Z7192 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3422⟩,⟨⟨(R u44 Z561 44),(R (R Z5250 u45 45) u100 100),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1336,(R Z6534 u28 28),Z1336,Z1336⟩,⟨Z2334,Z7414,Z2334,Z2334⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4448,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z783,(R (R (R Z5542 u29 29) u93 93) u107 107),Z783,Z783⟩,⟨Z1643,Z6830,Z1643,Z1643⟩,Z2852⟩,⟨⟨Z296,(R Z4791 u45 45),Z296,Z296⟩,⟨(R u84 Z947 84),(R (R (R Z5672 u45 45) u100 100) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1893 u45 45),(R Z6982 u28 28),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u126 Z3203 126)⟩,⟨⟨Z456,Z4946,Z456,Z456⟩,⟨(R u71 Z1163 71),(R Z5842 u63 63),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2072,(R Z7249 u28 28),Z2072,Z2072⟩,Z3498⟩,⟨⟨(R Z621 u45 45),Z5301,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1386,Z6716,Z1386,Z1386⟩,⟨(R Z2448 u107 107),Z7469,(R Z2448 u107 107),(R Z2448 u107 107)⟩,(R (R Z3996 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4579,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z803,(R (R (R Z5563 u29 29) u45 45) u93 93),Z803,Z803⟩,⟨(R u65 Z1692 65),Z6853,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2874⟩,⟨⟨(R u71 Z325 71),(R Z4829 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5715,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1923,Z7048,Z1923,Z1923⟩,(R u126 Z3292 126)⟩,⟨⟨Z484,(R Z5000 u100 100),Z484,Z484⟩,⟨Z1210,Z6002,Z1210,Z1210⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z7298,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,Z3570⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5354 u100 100) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 Z1429 84),Z6741,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7592 u28 28),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z4190⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4666,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z853 65),(R (R Z5584 u29 29) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1746,Z6904,Z1746,Z1746⟩,(R u116 Z2923 116)⟩,⟨⟨(R u7 Z341 7),Z4856,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1076,(R Z5762 u45 45),Z1076,Z1076⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7131 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3326⟩,⟨⟨Z525,(R Z5200 u45 45),Z525,Z525⟩,⟨(R u121 Z1270 121),(R Z6254 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u44 Z2249 44),Z7340,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3713⟩,⟨⟨(R Z703 u110 110),(R (R Z5389 u63 63) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1544 126),Z6768,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7690 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z4278 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4407 u29 29) u53 53) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z749 71),(R (R (R (R Z5528 u29 29) u53 53) u93 93) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6799,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7754 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z268,Z4768,Z268,Z268⟩,⟨(R u84 Z906 84),(R Z5637 u63 63),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1819,Z6940,Z1819,Z1819⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z421 65),Z4886,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1126 u118 118),(R Z5800 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2023 71),Z7197,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3428⟩,⟨⟨Z575,(R Z5268 u107 107),Z575,Z575⟩,⟨Z1340,(R u61 (R Z6543 u28 28) 61),Z1340,Z1340⟩,⟨(R (R Z2344 u110 110) u125 125),Z7437,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3862⟩⟩,⟨⟨⟨Z35,Z4462,Z35,Z35⟩,⟨Z788,(R (R (R Z5547 u29 29) u53 53) u93 93),Z788,Z788⟩,⟨Z1652,Z6834,Z1652,Z1652⟩,Z2856⟩,⟨⟨(R u7 Z304 7),Z4797,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z969,(R (R Z5677 u100 100) u107 107),Z969,Z969⟩,⟨Z1900,(R Z6995 u28 28),Z1900,Z1900⟩,Z3243⟩,⟨⟨Z469,Z4956,Z469,Z469⟩,⟨(R u71 Z1171 71),(R Z5867 u63 63),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2079 u100 100),(R Z7254 u28 28),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3505⟩,⟨⟨Z632,(R (R Z5329 u29 29) u93 93),Z632,Z632⟩,⟨Z1390,(R Z6721 u28 28),Z1390,Z1390⟩,⟨(R Z2452 u107 107),Z7494,(R Z2452 u107 107),(R Z2452 u107 107)⟩,(R Z4014 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4596 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z807,(R (R Z5570 u29 29) u93 93),Z807,Z807⟩,⟨(R u65 Z1700 65),Z6862,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2878⟩,⟨⟨(R u71 Z329 71),(R Z4837 u63 63),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1023,(R (R Z5724 u63 63) u107 107),Z1023,Z1023⟩,⟨Z1931,(R Z7072 u28 28),Z1931,Z1931⟩,(R u126 Z3302 126)⟩,⟨⟨Z488,(R Z5017 u53 53),Z488,Z488⟩,⟨(R u84 Z1219 84),(R u61 Z6031 61),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2187 u110 110),Z7302,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3619⟩,⟨⟨Z680,(R Z5365 u45 45),Z680,Z680⟩,⟨Z1433,Z6750,Z1433,Z1433⟩,⟨(R u121 Z2541 121),Z7615,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4214⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4691 u63 63),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z864,(R (R Z5594 u53 53) u100 100),Z864,Z864⟩,⟨Z1758,Z6908,Z1758,Z1758⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z361 71),Z4861,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1088,Z5768,Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z7146,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3353⟩,⟨⟨(R Z543 u107 107),(R Z5214 u45 45),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1282 u93 93),(R u61 Z6323 61),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u44 Z2253 44),Z7347,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3776⟩,⟨⟨(R u7 Z710 7),(R Z5407 u63 63),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,Z6772,Z1553,Z1553⟩,⟨Z2613,Z7705,Z2613,Z2613⟩,(R (R Z4316 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4415 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z770,(R (R Z5532 u29 29) u93 93),Z770,Z770⟩,⟨Z1634,Z6807,Z1634,Z1634⟩,⟨Z2761,Z7769,Z2761,Z2761⟩⟩,⟨⟨Z288,(R Z4776 u45 45),Z288,Z288⟩,⟨Z910,(R (R Z5663 u100 100) u107 107),Z910,Z910⟩,⟨Z1825,Z6959,Z1825,Z1825⟩,(R Z3069 u107 107)⟩,⟨⟨(R u65 Z428 65),(R Z4899 u53 53),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1135 7),(R (R Z5815 u63 63) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2042,(R Z7205 u28 28),Z2042,Z2042⟩,Z3446⟩,⟨⟨Z584,(R Z5276 u63 63),Z584,Z584⟩,⟨Z1368,Z6602,Z1368,Z1368⟩,⟨Z2401,(R Z7447 u28 28),Z2401,Z2401⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4510 u63 63) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z795,(R (R (R Z5552 u29 29) u93 93) u107 107),Z795,Z795⟩,⟨Z1656,(R Z6841 u28 28),Z1656,Z1656⟩,Z2863⟩,⟨⟨(R u7 Z315 7),(R (R Z4816 u29 29) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1002 84),(R (R (R Z5686 u45 45) u63 63) u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1908,Z7016,Z1908,Z1908⟩,Z3256⟩,⟨⟨Z476,(R (R (R Z4971 u29 29) u45 45) u93 93),Z476,Z476⟩,⟨Z1182,(R u61 Z5923 61),Z1182,Z1182⟩,⟨(R u121 Z2115 121),Z7260,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3528⟩,⟨⟨(R Z649 u93 93),(R (R Z5334 u29 29) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1421,Z6731,Z1421,Z1421⟩,⟨(R u44 Z2461 44),(R Z7523 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,(R Z4046 u63 63)⟩⟩,⟨⟨⟨Z88,(R Z4614 u107 107),Z88,Z88⟩,⟨(R u1 Z814 1),(R (R Z5574 u29 29) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,Z6875,Z1706,Z1706⟩,(R (R Z2903 u52 52) u64 64)⟩,⟨⟨(R u71 Z333 71),(R Z4842 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1053,(R Z5737 u63 63),Z1053,Z1053⟩,⟨(R (R Z1949 u46 46) u54 54),Z7084,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 Z3306 126)⟩,⟨⟨Z492,(R Z5027 u107 107),Z492,Z492⟩,⟨Z1223,(R u61 Z6079 61),Z1223,Z1223⟩,⟨(R u44 Z2198 44),Z7320,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3645⟩,⟨⟨Z686,Z5375,Z686,Z686⟩,⟨(R u84 Z1437 84),Z6756,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2548 121),(R Z7645 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4231⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4719 u53 53) u63 63),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z887 u20 20),(R Z5609 u45 45),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1762 u100 100),Z6917,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z365 71),Z4866,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1103,Z5780,Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z7158,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3373⟩,⟨⟨Z547,(R (R Z5229 u29 29) u93 93),Z547,Z547⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R u61 Z6383 61),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u44 Z2257 44),(R Z7357 u28 28),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3783⟩,⟨⟨(R u7 Z719 7),(R (R Z5510 u29 29) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1588,Z6782,Z1588,Z1588⟩,⟨(R u116 Z2644 116),(R Z7733 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R (R (R Z4374 u29 29) u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4430,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z778,(R (R (R Z5538 u29 29) u53 53) u93 93),Z778,Z778⟩,⟨Z1639,Z6813,Z1639,Z1639⟩,⟨(R (R Z2769 u118 118) u125 125),Z7800,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z292,(R (R Z4785 u29 29) u93 93),Z292,Z292⟩,⟨(R Z940 u20 20),(R (R Z5668 u53 53) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u44 Z1833 44),Z6975,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u116 Z3106 116)⟩,⟨⟨Z440,Z4927,Z440,Z440⟩,⟨(R u7 Z1146 7),(R (R Z5827 u45 45) u63 63),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2059,(R Z7228 u28 28),Z2059,Z2059⟩,Z3470⟩,⟨⟨(R Z596 u108 108),(R (R Z5284 u63 63) u107 107),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1378,Z6642,Z1378,Z1378⟩,⟨Z2435,Z7455,Z2435,Z2435⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4554 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z799,(R (R (R (R Z5558 u29 29) u63 63) u93 93) u107 107),Z799,Z799⟩,⟨(R u1 Z1663 1),(R Z6847 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2868⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4822 u29 29) u53 53) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1008 84),(R (R Z5703 u53 53) u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1919,Z7026,Z1919,Z1919⟩,(R Z3260 u125 125)⟩,⟨⟨Z480,(R (R Z4977 u29 29) u93 93),Z480,Z480⟩,⟨(R Z1203 u20 20),Z5962,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2128 121),Z7275,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3564⟩,⟨⟨Z653,(R (R (R Z5339 u29 29) u63 63) u93 93),Z653,Z653⟩,⟨(R u84 Z1425 84),Z6735,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2490,Z7547,Z2490,Z2490⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4640 u45 45),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z845 65),(R (R (R Z5580 u29 29) u63 63) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,Z6895,Z1726,Z1726⟩,(R u116 Z2911 116)⟩,⟨⟨(R u7 Z337 7),(R Z4847 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1072,(R (R Z5757 u53 53) u107 107),Z1072,Z1072⟩,⟨Z1957,(R Z7108 u28 28),Z1957,Z1957⟩,Z3319⟩,⟨⟨Z515,(R Z5041 u63 63),Z515,Z515⟩,⟨(R u84 Z1227 84),(R u61 Z6175 61),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u44 Z2245 44),Z7334,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3661⟩,⟨⟨Z695,(R Z5381 u63 63),Z695,Z695⟩,⟨Z1443,Z6764,Z1443,Z1443⟩,⟨Z2560,(R Z7651 u28 28),Z2560,Z2560⟩,(R (R Z4260 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4734,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z895,(R Z5616 u63 63),Z895,Z895⟩,⟨Z1773,Z6925,Z1773,Z1773⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z369 71),(R (R Z4872 u53 53) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1108,(R (R Z5789 u45 45) u107 107),Z1108,Z1108⟩,⟨(R u71 Z2010 71),Z7179,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3386⟩,⟨⟨(R u44 Z553 44),(R Z5239 u45 45),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1322,(R u61 (R Z6455 u28 28) 61),Z1322,Z1322⟩,⟨(R u44 Z2261 44),Z7377,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3829⟩,⟨⟨(R u71 Z733 71),(R (R Z5515 u29 29) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1600 u93 93),Z6786,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 Z2649 116),(R Z7742 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z4384 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30143 ok30143)
