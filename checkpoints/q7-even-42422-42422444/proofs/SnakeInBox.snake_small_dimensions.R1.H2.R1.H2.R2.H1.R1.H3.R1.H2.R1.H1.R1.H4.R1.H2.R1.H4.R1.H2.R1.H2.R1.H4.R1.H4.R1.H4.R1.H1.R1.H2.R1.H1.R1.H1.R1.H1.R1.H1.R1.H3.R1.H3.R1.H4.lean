import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s36786 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408201) (lf 7674611236765148987428) (lf 90117)) (node (lf 12013838499) (lf 15435874358) (lf 12013838499) (lf 12013838499)) (node (lf 35738356162593) (lf 9150548929844295155764) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018337) (lf 6272568599774962565128) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 614411) (lf 3424633) (lf 7674728336952530599984) (lf 614411)) (node (lf 92919941079177) (lf 136355146301546) (lf 92919941079177) (lf 92919941079177)) (node (lf 7047159879) (lf 131948912345142) (lf 7047159879) (lf 7047159879)) (node (lf 7584161833) (lf 8560199052099731406856) (lf 7584161833) (lf 7584161833))) (node (node (lf 11879587985) (lf 963864887586111532) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 981877083783741480) (lf 12819226795) (lf 12819226795)) (node (lf 6510223439) (lf 8265123235300205346880) (lf 6510223439) (lf 6510223439)) (node (lf 958549) (lf 7674737324360576057356) (lf 958549) (lf 958549))) (node (node (lf 8043618172539877081226) (lf 92369446043676) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638307680295) (lf 8855301941074556616748) (lf 34638307680295) (lf 34638307680295)) (node (lf 999917878962176150) (lf 9150666047623862812768) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3244315) (lf 7674728322658879438870) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597575) (lf 3539285) (lf 7674755351953225105444) (lf 1597575)) (node (lf 99517413499043) (lf 116561118134336) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 981886979388424246) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 6125039683181291503624) (lf 1859683) (lf 1859683))) (node (node (lf 6346382602072256233604) (lf 11275395112) (lf 7674728344649111994430) (lf 6346382602072256233604)) (node (lf 32438747504683) (lf 7527082315773431414812) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979623499) (lf 9150449853951027707962) (lf 58829979623499) (lf 58829979623499)) (node (lf 15772442827) (lf 7305577262904345001996) (lf 15772442827) (lf 15772442827))) (node (node (lf 12013756563) (lf 116557292929078) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783085) (lf 9150566937645734903848) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080987069898653840) (lf 954875277900152908) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1007707) (lf 6272613642368306118676) (lf 1007707) (lf 1007707))) (node (node (lf 720662262378037388) (lf 98967321215016) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1405189058732671016) (lf 9150548925446248644652) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 136904298930391) (lf 765688910319009804) (lf 136904298930391) (lf 136904298930391)) (node (lf 3309861) (lf 7231844337501482516506) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3490145) (lf 7674728331454972461094) (lf 2483200005)) (node (lf 88859811120685952419553286) (lf 136353133035596) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 55531042021381) (lf 1008918473160097846) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892455) (lf 7231871349203642138632) (lf 1892455) (lf 1892455))) (node (node (lf 1187975) (lf 14362435670) (lf 8560226106682844512324) (lf 1187975)) (node (lf 26941055131685) (lf 8264979100320919928860) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 8855419042361449857082) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925295) (lf 7453178237092054122508) (lf 1925295) (lf 1925295))) (node (node (lf 954862087049461892) (lf 1117004867103031372) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8855234388183685070992) (lf 8633886968994110799916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1744981) (lf 9150666036628746534988) (lf 1744981) (lf 1744981)) (node (lf 3482023) (lf 7453376399873705295892) (lf 3482023) (lf 3482023))) (node (node (lf 10671579287) (lf 102266124582956) (lf 10671579287) (lf 10671579287)) (node (lf 104466155389082) (lf 98962757828660) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610245066907) (lf 909820591069544490) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211569) (lf 7969885237237047148570) (lf 3211569) (lf 3211569)))) (node (node (node (lf 581639) (lf 3506539) (lf 8560081977201117233194) (lf 581639)) (node (lf 57727649128487) (lf 14630551642) (lf 57727649128487) (lf 57727649128487)) (node (lf 98531217821735768159698950) (lf 1035945568885194806) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 7305766411889671651336) (lf 1908841) (lf 1908841))) (node (node (lf 2214731789) (lf 954848892238331932) (lf 2214731789) (lf 2214731789)) (node (lf 96768634470564) (lf 9150539909450900865052) (lf 96768634470564) (lf 96768634470564)) (node (lf 6375989323) (lf 918839883811356736) (lf 6375989323) (lf 6375989323)) (node (lf 958547) (lf 7231889365801174908940) (lf 958547) (lf 958547))) (node (node (lf 50031738724379) (lf 1035947770391609434) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187605) (lf 7822257251347178405932) (lf 3557187605) (lf 3557187605)) (node (lf 1761367) (lf 8634085150467459645526) (lf 1761367) (lf 1761367)) (node (lf 3260687) (lf 7453205264187376533526) (lf 3260687) (lf 3260687))) (node (node (lf 123708011454621) (lf 117659824472116) (lf 123708011454621) (lf 123708011454621)) (node (lf 96111964126363120197550110) (lf 8486367063997741006900) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034767) (lf 7674476113383164837896) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522875) (lf 7453367399271520305184) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286731) (lf 3342667) (lf 7674638258362913259556) (lf 286731)) (node (lf 15235080355) (lf 105565599039546) (lf 15235080355) (lf 15235080355)) (node (lf 11806208975238779502624) (lf 9150566944242804670516) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1585320401457315872) (lf 7674521149379438624776) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1663115) (lf 3187075) (lf 7674737344151785357360) (lf 1663115)) (node (lf 128104447402121) (lf 774704901438930972) (lf 128104447402121) (lf 128104447402121)) (node (lf 7047094341) (lf 1080992560946430006) (lf 7047094341) (lf 7047094341)) (node (lf 136904835915945) (lf 8191327221019652587528) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1204243) (lf 1035922481624170540) (lf 1204243) (lf 1204243)) (node (lf 1564847) (lf 9150422822457658785832) (lf 1564847) (lf 1564847)) (node (lf 62128917192781) (lf 1008911876358930496) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 8560199054298754662412) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944730714125) (lf 102265050841116) (lf 15944730714125) (lf 15944730714125)) (node (lf 3691421737) (lf 8486421102795223040044) (lf 3691421737) (lf 3691421737)) (node (lf 53332287348821) (lf 1117021358502264932) (lf 53332287348821) (lf 53332287348821)) (node (lf 3375389) (lf 7674737329858134196246) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3391835) (lf 8560262117887677497380) (lf 1335443)) (node (lf 99517413499013) (lf 12885721152) (lf 99517413499013) (lf 99517413499013)) (node (lf 13624729795) (lf 1080966172666970166) (lf 13624729795) (lf 13624729795)) (node (lf 6913024067) (lf 7674566185375712411656) (lf 6913024067) (lf 6913024067))) (node (node (lf 7527046286980775231620) (lf 12080701492) (lf 7674755366246876266558) (lf 7527046286980775231620)) (node (lf 90068884532267570048622602) (lf 9150395794262824747036) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129206509478091) (lf 918836585276473402) (lf 129206509478091) (lf 129206509478091)) (node (lf 129207784521898) (lf 8191020978444014092300) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 46732801187861) (lf 123154362794038) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766697) (lf 1116985074618499112) (lf 106114751766697) (lf 106114751766697)) (node (lf 5704933443) (lf 8634040108973627719756) (lf 5704933443) (lf 5704933443)) (node (lf 1827007) (lf 7674566191972782178324) (lf 1827007) (lf 1827007))) (node (node (lf 4228128799) (lf 112161460944936) (lf 4228128799) (lf 4228128799)) (node (lf 34638710399003) (lf 8634085127377715462188) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454570708) (lf 765696606900404250) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260711) (lf 7969714100451206758426) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3391845) (lf 7674737338654227218470) (lf 10000343173)) (node (lf 783718705347707014) (lf 14227898452) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 112163408068740) (lf 1080976068271767606) (lf 112163408068740) (lf 112163408068740)) (node (lf 13208400238713586335782) (lf 7969741112153366380552) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 1302667) (lf 15033524320) (lf 8191264204709729747014) (lf 1302667)) (node (lf 24741897609229) (lf 9150422815860589019164) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920055308) (lf 1053944574500438074) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1974385) (lf 6272613637970259607564) (lf 1974385) (lf 1974385))) (node (node (lf 10256632915856606773254) (lf 116557293060180) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1466419) (lf 864785690750533676) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 8634058127770183745620) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3211529) (lf 8191264177221939052564) (lf 3211529) (lf 3211529))) (node (node (lf 14966579351) (lf 119858310889516) (lf 14966579351) (lf 14966579351)) (node (lf 4094124085) (lf 1116991671687888948) (lf 4094124085) (lf 4094124085)) (node (lf 1794261) (lf 936853183950094398) (lf 1794261) (lf 1794261)) (node (lf 3375413) (lf 8560199061995336056858) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1630343) (lf 3457393) (lf 8560172049193664806954) (lf 1630343)) (node (lf 3288670245) (lf 136354072559706) (lf 3288670245) (lf 3288670245)) (node (lf 963883583311200390) (lf 1008926169741606966) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 57731273498665) (lf 7453367386077380771848) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3288473609) (lf 1053928084040663068) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 9150593952646429409308) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 8043735284817523802176) (lf 14966989007) (lf 14966989007)) (node (lf 1007715) (lf 8560054939110678544396) (lf 1007715) (lf 1007715))) (node (node (lf 85232590957989897477251082) (lf 123154631262304) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 93091568025196665124454420) (lf 8486340038001930223660) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65427317907527) (lf 8634085152666482901082) (lf 65427317907527) (lf 65427317907527)) (node (lf 3195157) (lf 7674593214670058078230) (lf 3195157) (lf 3195157))) (node (node (lf 1008911880453079196) (lf 126455917625396) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 11732412989545260630046) (lf 7822338320538517733428) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913153249393756454942) (lf 5903624711100845686792) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277119) (lf 7674737335355692335136) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 7305793448880598712356) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 119859250413626) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953567392) (lf 1053941275965554740) (lf 12953567392) (lf 12953567392)) (node (lf 123710025179345) (lf 5903651732698609958920) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 8191264192615101841456) (lf 81000833945388945089052676)) (node (lf 128104984289417) (lf 774704904525938716) (lf 128104984289417) (lf 128104984289417)) (node (lf 7046995977) (lf 7822284280641524072506) (lf 7046995977) (lf 7046995977)) (node (lf 136355080093864) (lf 5682263784414951669772) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 5570256915) (lf 954862086109429812) (lf 5570256915) (lf 5570256915)) (node (lf 62126769446957) (lf 8043699242826365239336) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353743) (lf 9150593972437638709312) (lf 132506252353743) (lf 132506252353743)) (node (lf 2039929) (lf 7453160227091591118868) (lf 2039929) (lf 2039929))) (node (node (lf 10478020865789331144716) (lf 119857237147676) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8120623145) (lf 8043735273822407524396) (lf 8120623145) (lf 8120623145)) (node (lf 66526963769431) (lf 9150666053121420951658) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178785) (lf 8191264178321450680342) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1089541) (lf 3162463) (lf 7453277330577507614758) (lf 1089541)) (node (lf 810740302977712260) (lf 136352327729216) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1613893) (lf 981890277923356726) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 7231862342004387381256) (lf 15772442819) (lf 15772442819))) (node (node (lf 647185) (lf 12886007872) (lf 7674737355146901635140) (lf 647185)) (node (lf 129205167038635) (lf 954848888547098652) (lf 129205167038635) (lf 129205167038635)) (node (lf 8043708269824413548682) (lf 8486457139288823463994) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175161519) (lf 6272568601973985820684) (lf 16175161519) (lf 16175161519))) (node (node (lf 99516339626131) (lf 954875280248963148) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607917) (lf 810742494550982700) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916739) (lf 1008918473428697164) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 7453250299084138692628) (lf 3195139) (lf 3195139))) (node (node (lf 6375596059) (lf 123156577386536) (lf 6375596059) (lf 6375596059)) (node (lf 94905178124558541550665770) (lf 9150638997438796218412) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 909815093511405600) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 7674593216869081333786) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074117765) (lf 3539301) (lf 8191264187117543702566) (lf 11074117765)) (node (lf 1035923583015338118) (lf 119861129461846) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630279) (lf 1008922871206674486) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 7674611221371986198536) (lf 15638257863) (lf 15638257863))) (node (node (lf 1433735) (lf 15704612970) (lf 8191327255104513048646) (lf 1433735)) (node (lf 33538393350157) (lf 864776897073512476) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027432077) (lf 9150620990736868098106) (lf 14027432077) (lf 14027432077)) (node (lf 202317723467824) (lf 7674566187574735667212) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 84023517546408279781031942) (lf 1053958870366240852) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691405347) (lf 1008900880973873196) (lf 3691405347) (lf 3691405347)) (node (lf 119311307530437) (lf 9150593983432754987092) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178765) (lf 6051225692985136201750) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293661) (lf 128654404042796) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362575917) (lf 8486340042399976734772) (lf 4362575917) (lf 4362575917)) (node (lf 1843405) (lf 5460866824533992112136) (lf 1843405) (lf 1843405)) (node (lf 3178809) (lf 7453223284083444187168) (lf 3178809) (lf 3178809)))) (node (node (node (lf 79174032212100) (lf 3391859) (lf 7969903260431649685546) (lf 79174032212100)) (node (lf 7046766629) (lf 131956428636256) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489704943750) (lf 1117012562409111606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274537) (lf 8560172030501967134728) (lf 7047274537) (lf 7047274537))) (node (node (lf 5436219409) (lf 981877087072370728) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 9150666010240467468316) (lf 3154468903) (lf 3154468903)) (node (lf 1695947) (lf 8634031095177303195712) (lf 1695947) (lf 1695947)) (node (lf 679987) (lf 8560081960708442816524) (lf 679987) (lf 679987))) (node (node (lf 102814874558611) (lf 126453166162020) (lf 102814874558611) (lf 102814874558611)) (node (lf 99517749035156) (lf 7527136367765052981292) (lf 99517749035156) (lf 99517749035156)) (node (lf 103367511432038939215151126) (lf 1117012562409193562) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162391) (lf 7231916392896497319958) (lf 3162391) (lf 3162391))) (node (node (lf 1335331) (lf 12482723894) (lf 1335331) (lf 1335331)) (node (lf 12953575599) (lf 9150503893848021368884) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 7453151213295266594824) (lf 15101321431) (lf 15101321431)) (node (lf 3408193) (lf 8560199065293870940192) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 8560172045895129923620) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 128655343566906) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294659) (lf 864793387331960886) (lf 4765294659) (lf 4765294659)) (node (lf 15101272225) (lf 7453178234893030866952) (lf 15101272225) (lf 15101272225))) (node (node (lf 95118293082253) (lf 3539325) (lf 8191327243009885143088) (lf 95118293082253)) (node (lf 1044928033423917192) (lf 9150359765465805717532) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7047159817) (lf 864793389747929146) (lf 7047159817) (lf 7047159817)) (node (lf 58830516477995) (lf 6272559594774731063308) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14161191059) (lf 1008905281906409524) (lf 14161191059) (lf 14161191059)) (node (lf 91882494582086001678942224) (lf 9150503887250951602216) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1008921229322190992) (lf 1116998268758032448) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2040040) (lf 7305604288900155785236) (lf 2040040) (lf 2040040))) (node (node (lf 88521223348365) (lf 128653330300956) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120705065) (lf 8634031084182186917932) (lf 8120705065) (lf 8120705065)) (node (lf 8120901717) (lf 666609718516678668) (lf 8120901717) (lf 8120901717)) (node (lf 3293473) (lf 8560226081394077073430) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 7453340380972290916390) (lf 4630585349)) (node (lf 56628540203047) (lf 13691027532) (lf 56628540203047) (lf 56628540203047)) (node (lf 5704884293) (lf 1080969471201902646) (lf 5704884293) (lf 5704884293)) (node (lf 13134604255219359170628) (lf 8191093033839028895752) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 647199) (lf 13691347020) (lf 7674755369545411149892) (lf 647199)) (node (lf 8633913991695816810634) (lf 1116978477548355612) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634058124478159274122) (lf 963872581550260282) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925351) (lf 6125012663782550487052) (lf 1925351) (lf 1925351))) (node (node (lf 117110136283269) (lf 1008918476045942860) (lf 117110136283269) (lf 117110136283269)) (node (lf 132503030800529) (lf 7822230229749414133804) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430134419) (lf 1080976068271964236) (lf 14430134419) (lf 14430134419)) (node (lf 3260675) (lf 7453367392674450538516) (lf 3260675) (lf 3260675))) (node (node (lf 10805829787) (lf 131952670539816) (lf 10805829787) (lf 10805829787)) (node (lf 105015911276699) (lf 954862082686631988) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696389844703002698) (lf 1044923082332766240) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3375405) (lf 7453340374375221149722) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221798021) (lf 3359083) (lf 8560226090190170095654) (lf 13221798021)) (node (lf 22542605918217) (lf 128657222615126) (lf 22542605918217) (lf 22542605918217)) (node (lf 6912925767) (lf 1080980466318344246) (lf 6912925767) (lf 6912925767)) (node (lf 15504007335) (lf 7674638242969750470664) (lf 15504007335) (lf 15504007335))) (node (node (lf 1695919) (lf 16644137080) (lf 8560262142076933308496) (lf 1695919)) (node (lf 11068316686594672459788) (lf 9150449837458353291292) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436465227) (lf 7822338327135587500096) (lf 5436465227) (lf 5436465227)) (node (lf 16174948529) (lf 7969732107153134878732) (lf 16174948529) (lf 16174948529))) (node (node (lf 117658348609670) (lf 117657073123414) (lf 117658348609670) (lf 117658348609670)) (node (lf 12550824099) (lf 1080958476085542956) (lf 12550824099) (lf 12550824099)) (node (lf 14564368533) (lf 9150639019429028773972) (lf 14564368533) (lf 14564368533)) (node (lf 3293453) (lf 7674539171474529533974) (lf 3293453) (lf 3293453))) (node (node (lf 10625756967207516225552) (lf 102266661453876) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4094009373) (lf 7896071253637961613364) (lf 4094009373) (lf 4094009373)) (node (lf 1679517) (lf 6124949611188743929864) (lf 1679517) (lf 1679517)) (node (lf 3309881) (lf 7453277327278972731424) (lf 3309881) (lf 3309881)))) (node (node (node (lf 92368641532036) (lf 3539315) (lf 8560262121186212380714) (lf 92368641532036)) (node (lf 57727649128457) (lf 16107044964) (lf 57727649128457) (lf 57727649128457)) (node (lf 4765294601) (lf 1080987063388209206) (lf 4765294601) (lf 4765294601)) (node (lf 8121032805) (lf 8191246156226359771144) (lf 8121032805) (lf 8121032805))) (node (node (lf 14026940557) (lf 1116985075893731368) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 8264952085320225423400) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 8265105220901695832128) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 7674728317161321299980) (lf 1728691) (lf 1728691))) (node (node (lf 6862900449933387776138) (lf 1080990363735162982) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228309031) (lf 8265006130714777223212) (lf 4228309031) (lf 4228309031)) (node (lf 122610110881943) (lf 1080987063388242016) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293463) (lf 7453340372176197894166) (lf 3293463) (lf 3293463))) (node (node (lf 3422871587) (lf 14362001462) (lf 3422871587) (lf 3422871587)) (node (lf 864796144299262110) (lf 8855392017465150701620) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14967038159) (lf 5682272789415183171592) (lf 14967038159) (lf 14967038159)) (node (lf 3162439) (lf 7674593222366639472676) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3424585) (lf 7969759141945038684196) (lf 155653)) (node (lf 15235063971) (lf 15704342582) (lf 15235063971) (lf 15235063971)) (node (lf 4362575905) (lf 981883681524891700) (lf 4362575905) (lf 4362575905)) (node (lf 53332689952801) (lf 7231799291609604079624) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1155211) (lf 3449251) (lf 7969876242132420296752) (lf 1155211)) (node (lf 128104447402149) (lf 136355548954736) (lf 128104447402149) (lf 128104447402149)) (node (lf 5973270537) (lf 136347495727158) (lf 5973270537) (lf 5973270537)) (node (lf 8121032745) (lf 7969930263337716285448) (lf 8121032745) (lf 8121032745))) (node (node (lf 14027071633) (lf 981879286095626284) (lf 14027071633) (lf 14027071633)) (node (lf 1433771) (lf 1008898681950617640) (lf 1433771) (lf 1433771)) (node (lf 62128917192783) (lf 981890278594658368) (lf 62128917192783) (lf 62128917192783)) (node (lf 958517) (lf 7674755338759085572108) (lf 958517) (lf 958517))) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (node (lf 34638307581975) (lf 9150449846254446313516) (lf 34638307581975) (lf 34638307581975)) (node (lf 972895731106496662) (lf 1080990361923141732) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3277083) (lf 8191237156723686408214) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204363) (lf 3359063) (lf 8191264186018032074788) (lf 1204363)) (node (lf 99517413531813) (lf 117660629778496) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624713411) (lf 1008908577555300406) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 7231844327605877866504) (lf 6913040483) (lf 6913040483))) (node (node (lf 7526974222789667537028) (lf 11275427880) (lf 8560172060188781084734) (lf 7526974222789667537028)) (node (lf 58827831877675) (lf 7822230220953321111580) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291179273090748661770) (lf 7822338323837052616762) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772442795) (lf 7453151215494289850380) (lf 15772442795) (lf 15772442795))) (node (node (lf 14161240211) (lf 117656804573238) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 8855446054063609479208) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 8486457149184428113996) (lf 1728595) (lf 1728595)) (node (lf 1007675) (lf 7231844334202947633172) (lf 1007675) (lf 1007675))) (node (node (lf 1302559) (lf 11274731560) (lf 1302559) (lf 1302559)) (node (lf 1405189058732654632) (lf 8265123224305089069100) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 136904298930389) (lf 909804098395127820) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162407) (lf 7305631313796454940698) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 8191237165519779430438) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 117661971955796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289283) (lf 112156897542198) (lf 117111747289283) (lf 117111747289283)) (node (lf 65427989127207) (lf 7305658325498614562824) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1302673) (lf 14630838362) (lf 8560262135479863541828) (lf 1302673)) (node (lf 33538393350187) (lf 837755299309240348) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535388872717) (lf 9150566947541339553850) (lf 44535388872717) (lf 44535388872717)) (node (lf 1892559) (lf 7969687071156861091852) (lf 1892559) (lf 1892559))) (node (node (lf 7822230220957683957892) (lf 963886877818667092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8855301943827497320592) (lf 8855247897879028072492) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48933972369477) (lf 8265105231896812109908) (lf 48933972369477) (lf 48933972369477)) (node (lf 3514795) (lf 7674737328758622568468) (lf 3514795) (lf 3514795))) (node (node (lf 12819095707) (lf 105564659515436) (lf 12819095707) (lf 12819095707)) (node (lf 102816283967642) (lf 1035926877187260468) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245001371) (lf 909820591472197674) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244337) (lf 7674755346455666966554) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122439) (lf 3285391) (lf 7453340383171314171946) (lf 1122439)) (node (lf 2751782921) (lf 126458467762266) (lf 2751782921) (lf 2751782921)) (node (lf 118211393151171) (lf 1053959967663112246) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454243941) (lf 7453340364479616499720) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473613) (lf 963856091493089308) (lf 3288473613) (lf 3288473613)) (node (lf 96768634470540) (lf 9150548916650155622428) (lf 96768634470540) (lf 96768634470540)) (node (lf 6375989319) (lf 8633995066380284166208) (lf 6375989319) (lf 6375989319)) (node (lf 1007735) (lf 7453250294686092181516) (lf 1007735) (lf 1007735))) (node (node (lf 32437673615379) (lf 1053962168901124186) (lf 32437673615379) (lf 32437673615379)) (node (lf 4094074917) (lf 7896044227642150830124) (lf 4094074917) (lf 4094074917)) (node (lf 48934106488855) (lf 9150593984532266614870) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293455) (lf 7231862349700968775702) (lf 3293455) (lf 3293455))) (node (node (lf 123708011454609) (lf 119858847760436) (lf 123708011454609) (lf 123708011454609)) (node (lf 11732417495893935570974) (lf 8633941016587685855284) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 53332690001999) (lf 7969624018563054534664) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162431) (lf 7674728328156437577760) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548875) (lf 3375437) (lf 7969786163542802956324) (lf 548875)) (node (lf 12013887651) (lf 112162668904506) (lf 12013887651) (lf 12013887651)) (node (lf 106115691323553) (lf 8634085131775761973300) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401054597152) (lf 7969669054559328321544) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1155085) (lf 3219847) (lf 7969885249331675054128) (lf 1155085)) (node (lf 97318121808009) (lf 6862963500321660567580) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436383241) (lf 1117021358502264886) (lf 5436383241) (lf 5436383241)) (node (lf 136905372803241) (lf 8560262102494514708488) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1543675923) (lf 1080958477897957420) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 8043645199630836695080) (lf 1450033) (lf 1450033)) (node (lf 7584096337) (lf 8486511185782886891584) (lf 7584096337) (lf 7584096337)) (node (lf 7986798679) (lf 8560226075896518934540) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888187405) (lf 105563585773596) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120623157) (lf 8855355984270085161004) (lf 8120623157) (lf 8120623157)) (node (lf 5973401685) (lf 1117024657037197412) (lf 5973401685) (lf 5973401685)) (node (lf 3391773) (lf 7969885235038023893014) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3440987) (lf 7453250308979743342630) (lf 1597587)) (node (lf 6641602578041397330052) (lf 126456722931776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161600707) (lf 918839882200645686) (lf 14161600707) (lf 14161600707)) (node (lf 15772475619) (lf 8560009900915381501960) (lf 15772475619) (lf 15772475619))) (node (node (lf 139275) (lf 1105974) (lf 7969903271426765963326) (lf 139275)) (node (lf 90068884532266470469812234) (lf 837755296490635292) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129206375243971) (lf 9150503897146556252218) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175161575) (lf 8559955859918876213260) (lf 16175161575) (lf 16175161575))) (node (node (lf 10182836931262867980292) (lf 9060515894) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 97318390276241) (lf 9150620980841263448104) (lf 97318390276241) (lf 97318390276241)) (node (lf 6107619411) (lf 9150548943038434689100) (lf 6107619411) (lf 6107619411)) (node (lf 1818814) (lf 7969714097152671875092) (lf 1818814) (lf 1818814))) (node (node (lf 6375612447) (lf 116559507521576) (lf 6375612447) (lf 6375612447)) (node (lf 33539064422427) (lf 9150593961442522431532) (lf 33539064422427) (lf 33539064422427)) (node (lf 136354006221012) (lf 909811794976522266) (lf 136354006221012) (lf 136354006221012)) (node (lf 3309863) (lf 8560009910810986151962) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3424613) (lf 7969885243834116915238) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 128657088397396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 116561454579844) (lf 1117004865827602486) (lf 116561454579844) (lf 116561454579844)) (node (lf 108203214755541699262988326) (lf 8191102041038283653128) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1433739) (lf 1106020) (lf 7969930297422576746566) (lf 1433739)) (node (lf 33538124898317) (lf 7527136358968959959068) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912724082885) (lf 1080966172667314234) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454063665) (lf 7231844329804901122060) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10256777031044682629126) (lf 116557561495636) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3691421747) (lf 954857684640120876) (lf 3691421747) (lf 3691421747)) (node (lf 12544308434414017740820) (lf 9150566961834990714964) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227913) (lf 8560226080294565445652) (lf 3227913) (lf 3227913))) (node (node (lf 14966841503) (lf 123156845821996) (lf 14966841503) (lf 14966841503)) (node (lf 4094124077) (lf 7822257255745224917044) (lf 4094124077) (lf 4094124077)) (node (lf 1794253) (lf 1044942873944719428) (lf 1794253) (lf 1794253)) (node (lf 3424565) (lf 7969930273233320935450) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3482023) (lf 7453376411968333201450) (lf 1122313)) (node (lf 26940786647049) (lf 15033204832) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035941177349128326) (lf 119853479051318) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642343) (lf 7674728314962298044424) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5435957257) (lf 1116978478823964700) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 1116978477548732444) (lf 3288719403) (lf 3288719403)) (node (lf 1712335) (lf 8265096213702441074752) (lf 1712335) (lf 1712335)) (node (lf 1007699) (lf 7453277316283856453644) (lf 1007699) (lf 1007699))) (node (node (lf 85232590957988797898440714) (lf 1053965467436007520) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 99517816152213) (lf 8633913990591875072044) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 8855446081551400173658) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227925) (lf 7231889371298733047830) (lf 3227925) (lf 3227925))) (node (node (lf 8265006124671624773776) (lf 128654940913716) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691405487) (lf 8043699249423435006004) (lf 106115691405487) (lf 106115691405487)) (node (lf 12913153249393488019486) (lf 6124985639985762959368) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3309887) (lf 7674755349754201849888) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1106053) (lf 3490125) (lf 7453367401470543560740) (lf 1106053)) (node (lf 55528894308389) (lf 123157785346106) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115624206496) (lf 1116991671688265780) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025179297) (lf 6051225685288554807304) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 8560199074089963962416) (lf 81000834017446539126980612)) (node (lf 792726454291169416) (lf 8486276978811053899804) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7047159889) (lf 7896071256936496496698) (lf 7047159889) (lf 7047159889)) (node (lf 1117024664621465768) (lf 5903624713299868942348) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 10134659219) (lf 981883683873701940) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446953) (lf 8265060171711282511912) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353741) (lf 1035933474257403968) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147481) (lf 6125012668180596998164) (lf 8121147481) (lf 8121147481))) (node (node (lf 10478020867438799912972) (lf 123155772080156) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4362510377) (lf 8265096202707324796972) (lf 4362510377) (lf 4362510377)) (node (lf 8120901719) (lf 909801899371872264) (lf 8120901719) (lf 8120901719)) (node (lf 3211553) (lf 8560199059796312801302) (lf 3211553) (lf 3211553)))) (node (node (node (lf 872488965) (lf 3277151) (lf 7674638259462424887334) (lf 872488965)) (node (lf 810742502000967812) (lf 116561923440716) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6778560579) (lf 105559827677238) (lf 6778560579) (lf 6778560579)) (node (lf 15772442787) (lf 7305649318299359805448) (lf 15772442787) (lf 15772442787))) (node (node (lf 385035) (lf 12885426187) (lf 7969885260326791331908) (lf 385035)) (node (lf 129205167022243) (lf 85768618295324) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634004080183119200394) (lf 8634031091878768312378) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974503) (lf 7231799293808627335180) (lf 1974503) (lf 1974503))) (node (node (lf 117110136283283) (lf 954875280517398604) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030833297) (lf 6862999537914772619308) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 9150593979034708475980) (lf 14295916691) (lf 14295916691)) (node (lf 3219847) (lf 7453277320681902964756) (lf 3219847) (lf 3219847))) (node (node (lf 4228112407) (lf 11275108392) (lf 4228112407) (lf 4228112407)) (node (lf 94905178124558541550665754) (lf 837768490630168628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909905995) (lf 909815093914058784) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244331) (lf 8191102050933888303130) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3359079) (lf 8560199068592405823526) (lf 13221601413)) (node (lf 1384489) (lf 123159664394326) (lf 1384489) (lf 1384489)) (node (lf 6912794691) (lf 116554944118838) (lf 6912794691) (lf 6912794691)) (node (lf 15638257831) (lf 7231916385199915925512) (lf 15638257831) (lf 15638257831))) (node (node (lf 1695879) (lf 16107233392) (lf 8560262136579375169606) (lf 1695879)) (node (lf 33538124849165) (lf 8486367050803601473564) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758931085) (lf 8855491099955487916090) (lf 13758931085) (lf 13758931085)) (node (lf 1657386792259289136) (lf 7969714092754625363980) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 86871553228934) (lf 1117009264881107028) (lf 86871553228934) (lf 86871553228934)) (node (lf 12550840499) (lf 94564711317548) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530389) (lf 1080980466318475348) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195149) (lf 6125012669280108625942) (lf 3195149) (lf 3195149))) (node (node (lf 10625612834976808796176) (lf 131952938975276) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362575901) (lf 8855274923874838855732) (lf 4362575901) (lf 4362575901)) (node (lf 1843357) (lf 5534653800828964536328) (lf 1843357) (lf 1843357)) (node (lf 3211577) (lf 7305658338692754096160) (lf 3211577) (lf 3211577)))) (node (node (node (lf 756683911430455428) (lf 3424627) (lf 8191264189316566958122) (lf 756683911430455428)) (node (lf 57727112224777) (lf 136354475212896) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436399685) (lf 123152013983798) (lf 5436399685) (lf 5436399685)) (node (lf 66528037642341) (lf 7453376393276635529224) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9731940489) (lf 92368305684520) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 7527046293573482151976) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 8855392024062220468288) (lf 14966972615) (lf 14966972615)) (node (lf 111830139851395718072385586) (lf 7453340366678639755276) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120409073885339) (lf 128652189450340) (lf 120409073885339) (lf 120409073885339)) (node (lf 12148048020) (lf 7822284272944942678060) (lf 12148048020) (lf 12148048020)) (node (lf 119311441748167) (lf 9150621008329054142554) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211543) (lf 7453277321781414592534) (lf 3211543) (lf 3211543))) (node (node (lf 2617548835) (lf 12885426230) (lf 2617548835) (lf 2617548835)) (node (lf 12953575583) (lf 8043735278220454035508) (lf 12953575583) (lf 12953575583)) (node (lf 15101321423) (lf 7674512142180183867400) (lf 15101321423) (lf 15101321423)) (node (lf 3522881) (lf 6494001601647080685604) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 7453376408669798318116) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 131953878499386) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5033730115) (lf 918836583665713206) (lf 5033730115) (lf 5033730115)) (node (lf 15101206689) (lf 7674539163777948139528) (lf 15101206689) (lf 15101206689))) (node (node (lf 112711552868493) (lf 3383707) (lf 8560262124484747264048) (lf 112711552868493)) (node (lf 1044931881915957384) (lf 810733698457960476) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12101532535098593296452) (lf 8486367067296275890234) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 1630370142498865226) (lf 6493920523659648335884) (lf 1630370142498865226) (lf 1630370142498865226))) (node (node (lf 10403111059) (lf 1116991671687872519) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645491159056) (lf 954855486690852904) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1080978823360118928) (lf 9150620994035402981440) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2040024) (lf 7453178241490100633620) (lf 2040024) (lf 2040024))) (node (node (lf 10805813397) (lf 131951865233436) (lf 10805813397) (lf 10805813397)) (node (lf 1405158271735988264) (lf 9150539918246993887276) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 8120967257) (lf 666609718919331852) (lf 8120967257) (lf 8120967257)) (node (lf 3178789) (lf 8560262110191096102934) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 7674701309857208188966) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 126457528238156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6778626117) (lf 1116998268757737526) (lf 6778626117) (lf 6778626117)) (node (lf 13134604255219359170596) (lf 8560027915313891016712) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 647215) (lf 14228185172) (lf 7969903274725300846660) (lf 647215)) (node (lf 8633913990596238000266) (lf 7084387479601361141788) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1679437) (lf 8265123232001670463546) (lf 1679437) (lf 1679437)) (node (lf 15772475599) (lf 6272586616372495335436) (lf 15772475599) (lf 15772475599))) (node (node (lf 810733704834072708) (lf 112159246549068) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132504104607889) (lf 7896017206044386557996) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698569923) (lf 1117004865827799116) (lf 14698569923) (lf 14698569923)) (node (lf 3293443) (lf 7674728321559367811092) (lf 3293443) (lf 3293443))) (node (node (lf 10805829783) (lf 136350717116456) (lf 10805829783) (lf 10805829783)) (node (lf 105015911211163) (lf 963869282075590708) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696389844703002650) (lf 909818392046288934) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3457325) (lf 7453367395972985421850) (lf 3457325) (lf 3457325)))) (node (node (node (lf 73735) (lf 3391851) (lf 8560262118987189125158) (lf 73735)) (node (lf 57727112241189) (lf 131955757547606) (lf 57727112241189) (lf 57727112241189)) (node (lf 47834057990211) (lf 1117009263874179126) (lf 47834057990211) (lf 47834057990211)) (node (lf 127008828350631) (lf 7969786148149640167432) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7600842271574581133446) (lf 756690508633669660) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390292645) (lf 9150503880653881835548) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 7896125303430559924288) (lf 5436465223) (lf 5436465223)) (node (lf 132506789224625) (lf 8560027917512914272268) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269787) (lf 1035945571368353878) (lf 1269787) (lf 1269787)) (node (lf 12550824083) (lf 1116987273641377836) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 9150666041026793046100) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162383) (lf 8191048005539336503318) (lf 3162383) (lf 3162383))) (node (node (lf 106113677910173) (lf 105565196386356) (lf 106113677910173) (lf 106113677910173)) (node (lf 1564735) (lf 8043645206227906461748) (lf 1564735) (lf 1564735)) (node (lf 1008926177527169180) (lf 7231754255613330292744) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3359035) (lf 7453340377673756033056) (lf 3359035) (lf 3359035)))) (node (node (node (lf 106507) (lf 3252619) (lf 7453340386469849055280) (lf 106507)) (node (lf 7046766601) (lf 16643981412) (lf 7046766601) (lf 7046766601)) (node (lf 5973352519) (lf 1117015860944044086) (lf 5973352519) (lf 5973352519)) (node (lf 7047258153) (lf 8560181037701221892104) (lf 7047258153) (lf 7047258153))) (node (node (lf 10805715081) (lf 810742499986800684) (lf 10805715081) (lf 10805715081)) (node (lf 12819243183) (lf 864783491727278120) (lf 12819243183) (lf 12819243183)) (node (lf 5436465229) (lf 963875880085143616) (lf 5436465229) (lf 5436465229)) (node (lf 15168323762) (lf 7969876222341210996748) (lf 15168323762) (lf 15168323762))) (node (node (lf 8043492070650799079562) (lf 1080992562758418538) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228309015) (lf 864785693166534700) (lf 4228309015) (lf 4228309015)) (node (lf 119311441649815) (lf 1117015860944076896) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326231) (lf 7674701301061115166742) (lf 3326231) (lf 3326231))) (node (node (lf 6644097059) (lf 14630469686) (lf 6644097059) (lf 6644097059)) (node (lf 1581121) (lf 9150539922645040398388) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 5903633718300100444168) (lf 14967038111) (lf 14967038111)) (node (lf 3211591) (lf 8191102056431446442020) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286725) (lf 3490121) (lf 8560054952304818077732) (lf 286725)) (node (lf 11476983971) (lf 16107044918) (lf 11476983971) (lf 11476983971)) (node (lf 35738221944865) (lf 8634058110177997701172) (lf 35738221944865) (lf 35738221944865)) (node (lf 53332287299617) (lf 7305586267904576503816) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1269899) (lf 3473785) (lf 8560172052492199690288) (lf 1269899)) (node (lf 97318121824393) (lf 9150341751067296202780) (lf 97318121824393) (lf 97318121824393)) (node (lf 7047012361) (lf 1080990361923141686) (lf 7047012361) (lf 7047012361)) (node (lf 136905372803303) (lf 8191291192222633558024) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14027202705) (lf 1008900883859898412) (lf 14027202705) (lf 14027202705)) (node (lf 12819226791) (lf 92365688061992) (lf 12819226791) (lf 12819226791)) (node (lf 6510223437) (lf 8634058116775067467840) (lf 6510223437) (lf 6510223437)) (node (lf 8121147495) (lf 7969903243938975268876) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236565) (lf 98966515908636) (lf 18143888236565) (lf 18143888236565)) (node (lf 65425170161703) (lf 7822338316140471222316) (lf 65425170161703) (lf 65425170161703)) (node (lf 999917328870719638) (lf 1117019159478976612) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293467) (lf 8560172038198548529174) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335435) (lf 3424599) (lf 8560199067492894195748) (lf 1335435)) (node (lf 95119098552453) (lf 119859653066816) (lf 95119098552453) (lf 95119098552453)) (node (lf 14161584323) (lf 102261292744758) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 7305631303900850290696) (lf 7181475939) (lf 7181475939))) (node (node (lf 7527046280383705464964) (lf 11543830572) (lf 7453376422963449479230) (lf 7527046280383705464964)) (node (lf 90067113590792198824411146) (lf 8264952078723155656732) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385788735498) (lf 8043699252721969889338) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 7674512144379207122956) (lf 15772246187) (lf 15772246187))) (node (node (lf 7748434236364146507923) (lf 119855827861558) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783081) (lf 1035920280117870632) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839167571) (lf 8634031101774372962380) (lf 5839167571) (lf 5839167571)) (node (lf 1007677) (lf 7305631310497920057364) (lf 1007677) (lf 1007677))) (node (node (lf 2214846491) (lf 102265856147496) (lf 2214846491) (lf 2214846491)) (node (lf 1531963) (lf 981879283478380588) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570708) (lf 936825696159399948) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211559) (lf 7453205266386399789082) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3539297) (lf 8560172046994641551398) (lf 4630814725)) (node (lf 127004935774371) (lf 119860995244116) (lf 127004935774371) (lf 127004935774371)) (node (lf 116561924366530) (lf 1035940071326974006) (lf 116561924366530) (lf 116561924366530)) (node (lf 57731273252903) (lf 7453232278088559411208) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433745) (lf 14630871130) (lf 7674755370644922777670) (lf 1433745)) (node (lf 26941055131661) (lf 8633913981795782049820) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920104516) (lf 1008908577824047162) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1892527) (lf 6051252709085342334988) (lf 1892527) (lf 1892527))) (node (node (lf 954862087519248516) (lf 981901276328181844) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8855301943827497287824) (lf 9150395803058917769260) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 46734814781461) (lf 8634040113371674230868) (lf 46734814781461) (lf 46734814781461)) (node (lf 3383707) (lf 7674755343157132083220) (lf 3383707) (lf 3383707))) (node (node (lf 14966579355) (lf 112161729380396) (lf 14966579355) (lf 14966579355)) (node (lf 855786745484361882) (lf 1053941275965177908) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999919527894007962) (lf 909831586185822270) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260721) (lf 7969903251635556663322) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1237127) (lf 3408241) (lf 7453367404769078444074) (lf 1237127)) (node (lf 7046766631) (lf 128657491050586) (lf 7046766631) (lf 7046766631)) (node (lf 127008023044291) (lf 1080981565829988406) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 7674701293364533772296) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957261) (lf 981870490002604060) (lf 5435957261) (lf 5435957261)) (node (lf 95119165653132) (lf 8634058096983858167836) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027448523) (lf 9150503900445091135552) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 7674611223571009454092) (lf 974947) (lf 974947))) (node (node (lf 85231410240267290920763402) (lf 1080983766665396314) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094074901) (lf 8264979109117012951084) (lf 4094074901) (lf 4094074901)) (node (lf 52232641470535) (lf 9150639020528540401750) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326223) (lf 7453223278585886048278) (lf 3326223) (lf 3326223))) (node (node (lf 864779649745649808) (lf 123157382692916) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 11732417495893935505438) (lf 8855301945472603127860) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 52232909938767) (lf 5534689829625983565832) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211583) (lf 8560172043696106668064) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 286739) (lf 3391821) (lf 8560081973902582349860) (lf 286739)) (node (lf 15235113123) (lf 116560715481146) (lf 15235113123) (lf 15235113123)) (node (lf 106115624206496) (lf 8855446060660679245876) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101321433) (lf 8191029983444245594120) (lf 15101321433) (lf 15101321433))) (node (node (lf 42334217805837) (lf 3375485) (lf 7674755358550294872112) (lf 42334217805837)) (node (lf 128104984289445) (lf 7084324429206577840156) (lf 128104984289445) (lf 128104984289445)) (node (lf 7047159877) (lf 1117024657037197366) (lf 7047159877) (lf 7047159877)) (node (lf 136355549880550) (lf 8560289124092278980616) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1812111379) (lf 1116987274916986924) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605737) (lf 7822338313941447966760) (lf 35737416605737) (lf 35737416605737)) (node (lf 101553901350691461298487312) (lf 8634085138372831739968) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986798647) (lf 8560262104693537964044) (lf 7986798647) (lf 7986798647))) (node (node (lf 10478020867438799962132) (lf 116558702215196) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362526761) (lf 9150503889449974857772) (lf 4362526761) (lf 4362526761)) (node (lf 66526426882133) (lf 9150639029324633423974) (lf 66526426882133) (lf 66526426882133)) (node (lf 3490077) (lf 7674755344256643710998) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597603) (lf 3473755) (lf 7674611237864660615206) (lf 1597603)) (node (lf 810742502202319010) (lf 128655746220096) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 15235342531) (lf 954868679756480566) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 6125057697579801018376) (lf 15504007363) (lf 15504007363))) (node (node (lf 253969) (lf 1138742) (lf 8191264200311683235902) (lf 253969)) (node (lf 90068884532267569981440010) (lf 864776894657511452) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206509461699) (lf 8043735281518988918842) (lf 129206509461699) (lf 129206509461699)) (node (lf 1974507) (lf 5682272791614206427148) (lf 1974507) (lf 1974507))) (node (node (lf 10182981046450943836164) (lf 131950724382774) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 132503030833321) (lf 9150638995239772962856) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107586627) (lf 8634058123372137234508) (lf 6107586627) (lf 6107586627)) (node (lf 3162371) (lf 7453223277486374420500) (lf 3162371) (lf 3162371))) (node (node (lf 2080595991) (lf 117659019165736) (lf 2080595991) (lf 2080595991)) (node (lf 34638576050203) (lf 1116987273641754668) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354476007638) (lf 909811795379175450) (lf 136354476007638) (lf 136354476007638)) (node (lf 3522857) (lf 7453223280784909303834) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221568645) (lf 3457381) (lf 7674755353052736733222) (lf 13221568645)) (node (lf 1035920284480454790) (lf 131955623329876) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 954875284410613892) (lf 963886874261880886) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638257891) (lf 8560036922513145774088) (lf 15638257891) (lf 15638257891))) (node (node (lf 1695883) (lf 1138788) (lf 8191291226307494019142) (lf 1695883)) (node (lf 33538393350181) (lf 7822284264148849655836) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027432133) (lf 1116994970223149114) (lf 14027432133) (lf 14027432133)) (node (lf 202317723664464) (lf 7305631306099873546252) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 10256777044238822162438) (lf 1035944471588290644) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3959857203) (lf 963864884029079596) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486509076) (lf 1008922871475208276) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3260681) (lf 8560262109091584475156) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 11543543852) (lf 1318945) (lf 1318945)) (node (lf 4094124061) (lf 8043618184630142189620) (lf 4094124061) (lf 4094124061)) (node (lf 1794205) (lf 936857582399258694) (lf 1794205) (lf 1794205)) (node (lf 3506485) (lf 8560226083593100328986) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740061023700435124228) (lf 3506545) (lf 7674737340853250474026) (lf 9740061023700435124228)) (node (lf 57727649128485) (lf 126458870415456) (lf 57727649128485) (lf 57727649128485)) (node (lf 1035945575395639430) (lf 1053962166686400566) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161895) (lf 7969876220142187741192) (lf 7584161895) (lf 7584161895))) (node (node (lf 3288604689) (lf 774711504212951080) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 9150620974244193681436) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 954868680830386240) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 7674638245168773726220) (lf 811091) (lf 811091))) (node (node (lf 85232590957989897410068490) (lf 1080987065200279648) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12148162724) (lf 8855274919476792344620) (lf 12148162724) (lf 12148162724)) (node (lf 65426780905495) (lf 9150593986731289870426) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277077) (lf 7453250300183650320406) (lf 3277077) (lf 3277077))) (node (node (lf 1008911880453079184) (lf 131953475846196) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691405471) (lf 918833286741590068) (lf 106115691405471) (lf 106115691405471)) (node (lf 12913148743045081579550) (lf 7231790284410349322248) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3350935) (lf 7969903254934091546656) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 7674728330355460833316) (lf 1138821)) (node (lf 55528894341157) (lf 12483067962) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953452704) (lf 9150620987438333214772) (lf 12953452704) (lf 12953452704)) (node (lf 123710025113761) (lf 6125012661583527231496) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81000834017453136196747268) (lf 3473789) (lf 7969930285327948841008) (lf 81000834017453136196747268)) (node (lf 1044931881915957412) (lf 8633850931400998748188) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5973352457) (lf 8043645209526441345082) (lf 5973352457) (lf 5973352457)) (node (lf 136355549880488) (lf 6051198665889813790732) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 10403094675) (lf 981883684142137396) (lf 10403094675) (lf 10403094675)) (node (lf 91880723694654925561987088) (lf 918826689671823400) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 132505178579089) (lf 1053947873035321408) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121032793) (lf 6272586620770541846548) (lf 8121032793) (lf 8121032793))) (node (node (lf 88521223397525) (lf 10469802012) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120705077) (lf 954857685714108460) (lf 8120705077) (lf 8120705077)) (node (lf 6510288981) (lf 909801899774525448) (lf 6510288981) (lf 6510288981)) (node (lf 3244321) (lf 7969930271034297679894) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 7969786164642314584102) (lf 1409359877)) (node (lf 810742502202318980) (lf 119860458373196) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 46734412128323) (lf 1035933474257109046) (lf 46734412128323) (lf 46734412128323)) (node (lf 1053968771877191842) (lf 7453223270889304653832) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 385031) (lf 12886040640) (lf 8191246189211708604484) (lf 385031)) (node (lf 6862972516324592599178) (lf 1053928081825644572) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058124478226456714) (lf 8855392020763685584954) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1974479) (lf 7453160222693544607756) (lf 1974479) (lf 1974479))) (node (node (lf 99516339626117) (lf 963882479772155980) (lf 99516339626117) (lf 99516339626117)) (node (lf 106114751733905) (lf 7084360466799689891884) (lf 106114751733905) (lf 106114751733905)) (node (lf 14698602707) (lf 1035940071327170636) (lf 14698602707) (lf 14698602707)) (node (lf 3227907) (lf 7453340371076686266388) (lf 3227907) (lf 3227907))) (node (node (lf 6375596055) (lf 126455112319016) (lf 6375596055) (lf 6375596055)) (node (lf 94905178115550791936065562) (lf 864790088797044788) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909840411) (lf 936836691275677728) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260715) (lf 7453250302382673575962) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074183301) (lf 3408231) (lf 7969930279830390702118) (lf 11074183301)) (node (lf 26940786663461) (lf 14362116182) (lf 26940786663461) (lf 26940786663461)) (node (lf 5839118407) (lf 1035944469373550646) (lf 5839118407) (lf 5839118407)) (node (lf 128108608413863) (lf 7305703361494888349704) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433759) (lf 16107266160) (lf 8191327257303536304202) (lf 1433759)) (node (lf 11068316686594672508964) (lf 8633941003393546321948) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 936861435992506508) (lf 9150639005135377612858) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175145169) (lf 7453223273088327909388) (lf 16175145169) (lf 16175145169))) (node (node (lf 963857191810515078) (lf 981902375839809622) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12148170915) (lf 1035922479140749356) (lf 12148170915) (lf 12148170915)) (node (lf 14295916693) (lf 1117009263874310228) (lf 14295916693) (lf 14295916693)) (node (lf 3244301) (lf 7231817313704694988822) (lf 3244301) (lf 3244301))) (node (node (lf 10625756950164884652048) (lf 136350985551916) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4094074925) (lf 7527136372163099492404) (lf 4094074925) (lf 4094074925)) (node (lf 1745101) (lf 5682227753418909384712) (lf 1745101) (lf 1745101)) (node (lf 3227961) (lf 7453232291282698944544) (lf 3227961) (lf 3227961)))) (node (node (node (lf 92368171745412) (lf 3473779) (lf 8560199070791429079082) (lf 92368171745412)) (node (lf 3288670217) (lf 15435874404) (lf 3288670217) (lf 3288670217)) (node (lf 5973270597) (lf 1035951066443415606) (lf 5973270597) (lf 5973270597)) (node (lf 7584161893) (lf 7674737322161552801800) (lf 7584161893) (lf 7584161893))) (node (node (lf 10805715085) (lf 1035920282600914984) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 6862999535715749363752) (lf 4228243495) (lf 4228243495)) (node (lf 1695943) (lf 9150539929242110165056) (lf 1695943) (lf 1695943)) (node (lf 1859795) (lf 7305793435686459179020) (lf 1859795) (lf 1859795))) (node (node (lf 120409073901723) (lf 136348502524004) (lf 120409073901723) (lf 120409073901723)) (node (lf 3691405351) (lf 7896071249239915102252) (lf 3691405351) (lf 3691405351)) (node (lf 119311441748119) (lf 9150639022727563657306) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227927) (lf 7674638250666331865110) (lf 3227927) (lf 3227927))) (node (node (lf 2885984291) (lf 13690830902) (lf 2885984291) (lf 2885984291)) (node (lf 12819325103) (lf 8265096207105371308084) (lf 12819325103) (lf 12819325103)) (node (lf 14967070935) (lf 8191020976244990836744) (lf 14967070935) (lf 14967070935)) (node (lf 3547567) (lf 7231871364596804927524) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 7674737337554715590692) (lf 1204359)) (node (lf 95119098552483) (lf 136351925076026) (lf 95119098552483) (lf 95119098552483)) (node (lf 5033746499) (lf 954865381221548086) (lf 5033746499) (lf 5033746499)) (node (lf 123709622460577) (lf 7969687068957837836296) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 112711552835717) (lf 10470088732) (lf 7305793463174249873470) (lf 112711552835717)) (node (lf 1044931881915941000) (lf 6862999529118679597084) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12101532535098593280008) (lf 8633941019886220738618) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1630370142498865194) (lf 7010429357724455305228) (lf 1630370142498865194) (lf 1630370142498865194))) (node (node (lf 12013723795) (lf 1116991671687872523) (lf 12013723795) (lf 12013723795)) (node (lf 91882494649641645356941328) (lf 8634031081983163662376) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8855446076609906966672) (lf 9150639008433912496192) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16712007896) (lf 7969687075554907602964) (lf 16712007896) (lf 16712007896))) (node (node (lf 10805813389) (lf 136349911810076) (lf 10805813389) (lf 10805813389)) (node (lf 11511308769138041061416) (lf 8043744281021662281772) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 123709622509781) (lf 720652914045222924) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195173) (lf 6125039693076896153626) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 7305793449980110340134) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 128656551526476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6778691653) (lf 954875276826345526) (lf 6778691653) (lf 6778691653)) (node (lf 13134604253569890156580) (lf 6272640657369000624136) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 81605370723245044590002182) (lf 14228217940) (lf 7969930296323065118788) (lf 81605370723245044590002182)) (node (lf 8633913991695749628042) (lf 7527109337371195686940) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921925) (lf 981886980059775034) (lf 44535388921925) (lf 44535388921925)) (node (lf 15772475567) (lf 7231817308207136849932) (lf 15772475567) (lf 15772475567))) (node (node (lf 954848892909928580) (lf 1035940073810214988) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7084346957107568115856) (lf 8043591158634331406380) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14698569875) (lf 9150621000632472748108) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 7969876226739257507860) (lf 3318163) (lf 3318163))) (node (node (lf 12819112095) (lf 98967589650476) (lf 12819112095) (lf 12819112095)) (node (lf 104466155454634) (lf 981883680853508148) (lf 104466155454634) (lf 104466155454634)) (node (lf 12765696388194831515674) (lf 909818392448942118) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3522861) (lf 8560172040397571784730) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3441003) (lf 7453277332776530870314) (lf 188423)) (node (lf 3288670247) (lf 136353804124246) (lf 3288670247) (lf 3288670247)) (node (lf 56630151012419) (lf 1008923970718318646) (lf 56630151012419) (lf 56630151012419)) (node (lf 15503777959) (lf 8560081958509419560968) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187857) (lf 774704907143184412) (lf 1187857) (lf 1187857)) (node (lf 97318390243469) (lf 8265096193911231774748) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 8043699256020504772672) (lf 6376005711) (lf 6376005711)) (node (lf 132506722107568) (lf 7231871351402665394188) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 32437673631771) (lf 1008926172627337306) (lf 32437673631771) (lf 32437673631771)) (node (lf 837768498751226002) (lf 7084387488397454164012) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14295802005) (lf 8265123247394833252438) (lf 14295802005) (lf 14295802005)) (node (lf 3211535) (lf 6272613643467817746454) (lf 3211535) (lf 3211535))) (node (node (lf 123708011454623) (lf 112162266251316) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356244535) (lf 8265006135112823734324) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 7305541231908302716936) (lf 1826911) (lf 1826911)) (node (lf 3440955) (lf 7674701306558673305632) (lf 3440955) (lf 3440955)))) (node (node (node (lf 221195) (lf 3375481) (lf 7305793455477668479024) (lf 221195)) (node (lf 89464347790445215167578120) (lf 131956831289446) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 7047094343) (lf 126450683117622) (lf 7047094343) (lf 7047094343)) (node (lf 8121098345) (lf 7674755336560062316552) (lf 8121098345) (lf 8121098345))) (node (node (lf 11879456905) (lf 918828891312324652) (lf 11879456905) (lf 11879456905)) (node (lf 1450159) (lf 918826688061030440) (lf 1450159) (lf 1450159)) (node (lf 53331750412365) (lf 8634040102376557953088) (lf 53331750412365) (lf 53331750412365)) (node (lf 991349) (lf 8560172032700990390284) (lf 991349) (lf 991349))) (node (node (lf 8043618172539944263818) (lf 1117021359777448042) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3691307031) (lf 8486367059599694495788) (lf 3691307031) (lf 3691307031)) (node (lf 122609976533143) (lf 9150621011627589025888) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162395) (lf 7305793441184017317910) (lf 3162395) (lf 3162395))) (node (node (lf 11208532131) (lf 15033172022) (lf 11208532131) (lf 11208532131)) (node (lf 4362592305) (lf 8043744285419708792884) (lf 4362592305) (lf 4362592305)) (node (lf 8265145767599913156766) (lf 6051207670890045292552) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260743) (lf 8560036937906308562980) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155659) (lf 3195211) (lf 7453277329477995986980) (lf 155659)) (node (lf 12013854883) (lf 16643981366) (lf 12013854883) (lf 12013854883)) (node (lf 4362477601) (lf 8855419039062914973748) (lf 4362477601) (lf 4362477601)) (node (lf 1585320401457315920) (lf 7453160220494521352200) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1400971) (lf 3506553) (lf 7453376415266868084784) (lf 1400971)) (node (lf 128104984289447) (lf 6641602571436743295004) (lf 128104984289447) (lf 128104984289447)) (node (lf 5973352517) (lf 1117019159478976566) (lf 5973352517) (lf 5973352517)) (node (lf 132506789404841) (lf 8560226073697495678984) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7674638256168252833928) (lf 94567328940076) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1433767) (lf 1080956277062287400) (lf 1433767) (lf 1433767)) (node (lf 7583965261) (lf 9150566950839874437184) (lf 7583965261) (lf 7583965261)) (node (lf 8121147479) (lf 8191264172823892541452) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888236557) (lf 10469425180) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362526773) (lf 8043699245025388494892) (lf 4362526773) (lf 4362526773)) (node (lf 1777753) (lf 1080992560946430052) (lf 1777753) (lf 1777753)) (node (lf 3326235) (lf 7453376400973216923670) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597579) (lf 3359067) (lf 8560226089090658467876) (lf 1597579)) (node (lf 99517145063557) (lf 123158187999296) (lf 99517145063557) (lf 99517145063557)) (node (lf 15235326147) (lf 1053944574500094006) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 7453205256490795139080) (lf 7181492323) (lf 7181492323))) (node (node (lf 7527046286980976582794) (lf 11543863340) (lf 7674737351848366751806) (lf 7527046286980976582794)) (node (lf 90068884478223274941366282) (lf 8855247889082935050268) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813212455107) (lf 8265060181606887161914) (lf 113813212455107) (lf 113813212455107)) (node (lf 129207851638955) (lf 7969660049559096819724) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1220629) (lf 119856096297014) (lf 1220629) (lf 1220629)) (node (lf 132504104607919) (lf 1080956277062664232) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107603027) (lf 9150539935839179931724) (lf 6107603027) (lf 6107603027)) (node (lf 208915397509180) (lf 7453205263087864905748) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 2214846487) (lf 105564391079976) (lf 2214846487) (lf 2214846487)) (node (lf 34638710399019) (lf 9150566939844758159404) (lf 34638710399019) (lf 34638710399019)) (node (lf 123159866687700) (lf 936831193717538838) (lf 123159866687700) (lf 123159866687700)) (node (lf 3227943) (lf 7674566195271317061658) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3375461) (lf 7453376409769309945894) (lf 9463472261)) (node (lf 127005338443943) (lf 123159530176596) (lf 127005338443943) (lf 127005338443943)) (node (lf 954875284410613892) (lf 1053954470104891446) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13208400238713586335814) (lf 7674593206973476683784) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 1695889) (lf 15033491552) (lf 7969903275824812474438) (lf 1695889)) (node (lf 33538124898341) (lf 8855274910680699322396) (lf 33538124898341) (lf 33538124898341)) (node (lf 1495237412451287052) (lf 1035930175722520634) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1080992568866095278) (lf 6125039685380314759180) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 47832446984211) (lf 1008922874092453972) (lf 47832446984211) (lf 47832446984211)) (node (lf 8855301943827363070096) (lf 837764092583657516) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12544308436063486623812) (lf 981901273710936148) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3178761) (lf 7969903248337021779988) (lf 3178761) (lf 3178761))) (node (node (lf 12819095703) (lf 116559775957036) (lf 12819095703) (lf 12819095703)) (node (lf 4362575931) (lf 1080962874132054068) (lf 4362575931) (lf 4362575931)) (node (lf 1843419) (lf 909831586588475454) (lf 1843419) (lf 1843419)) (node (lf 3309873) (lf 8191264180520473935898) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3441009) (lf 7674728333653995716650) (lf 1368199)) (node (lf 57727112241161) (lf 131956025983066) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023109831) (lf 1117010363385823286) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274597) (lf 7305793433487435923464) (lf 7047274597) (lf 7047274597))) (node (node (lf 2214731785) (lf 1008892087766876188) (lf 2214731785) (lf 2214731785)) (node (lf 96768634421388) (lf 9150566931048665137180) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027448519) (lf 7896161332227578953792) (lf 14027448519) (lf 14027448519)) (node (lf 974931) (lf 7969759128750899150860) (lf 974931) (lf 974931))) (node (node (lf 85232590831888008332066826) (lf 1117012563684425818) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3557072917) (lf 837764095402262572) (lf 3557072917) (lf 3557072917)) (node (lf 47834326425623) (lf 9150666042126304673878) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178773) (lf 7453232285785140805654) (lf 3178773) (lf 3178773))) (node (node (lf 1008894837821505680) (lf 12080414772) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 11732417495893667069982) (lf 9150449850652492824628) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 105784551419033653416149022) (lf 5682263782215928414216) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244351) (lf 7453376406470775062560) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548883) (lf 3440973) (lf 7453340379872779288612) (lf 548883)) (node (lf 1351717) (lf 117660227125306) (lf 1351717) (lf 1351717)) (node (lf 12953567408) (lf 9150593965840568942644) (lf 12953567408) (lf 12953567408)) (node (lf 15101321377) (lf 8559964864919107715080) (lf 15101321377) (lf 15101321377))) (node (node (lf 80999653353768227677749252) (lf 3391869) (lf 7969903263730184568880) (lf 80999653353768227677749252)) (node (lf 128104447385737) (lf 8264916049926136627228) (lf 128104447385737) (lf 128104447385737)) (node (lf 5973254153) (lf 7527136375461634375738) (lf 5973254153) (lf 5973254153)) (node (lf 131957033582760) (lf 5534689831825006821388) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1812127763) (lf 918833289358835764) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672361) (lf 7896125290236420390952) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178595533) (lf 8855446067257749012544) (lf 132505178595533) (lf 132505178595533)) (node (lf 7986667575) (lf 5682272796012252938260) (lf 7986667575) (lf 7986667575))) (node (node (lf 10478020867438799962124) (lf 117658213859356) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8120705079) (lf 7896161321232462676012) (lf 8120705079) (lf 8120705079)) (node (lf 6510288983) (lf 9150666050922397696102) (lf 6510288983) (lf 6510288983)) (node (lf 3522845) (lf 7969903249436533407766) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7231916401692590342182) (lf 7158066364012550996100)) (node (lf 774711505958748292) (lf 131954281152576) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8338874188302428700867) (lf 963875879145439286) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 6493992579054663139336) (lf 15504007331) (lf 15504007331))) (node (node (lf 385041) (lf 12483387450) (lf 8560199081786545356862) (lf 385041)) (node (lf 129204227498147) (lf 918820090991263772) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314768067) (lf 954865382295502906) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175161551) (lf 5903633720499123699724) (lf 16175161551) (lf 16175161551))) (node (node (lf 10182981059645083369476) (lf 981890281211904064) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106114751766673) (lf 9150666016837537234984) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 9150566957436944203852) (lf 14430150867) (lf 14430150867)) (node (lf 3187075) (lf 7453232284685629177876) (lf 3187075) (lf 3187075))) (node (node (lf 4228112411) (lf 119858042454056) (lf 4228112411) (lf 4228112411)) (node (lf 32439015923739) (lf 9150620983040286703660) (lf 32439015923739) (lf 32439015923739)) (node (lf 136354476007636) (lf 936833392740794394) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162411) (lf 7453232287984164061210) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3506533) (lf 7969903258232626429990) (lf 10000375941)) (node (lf 1035923583082487942) (lf 136353669906516) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 116561924366468) (lf 981901273039798326) (lf 116561924366468) (lf 116561924366468)) (node (lf 128108608643271) (lf 7453250292487068925960) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1302663) (lf 15436144742) (lf 8560226107782356140102) (lf 1302663)) (node (lf 26941055082509) (lf 8265006121918684200988) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 8855473085556978401338) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317723664432) (lf 7453205258689818394636) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 10256777044239291965446) (lf 1035944471856726100) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3959873587) (lf 981879282806997036) (lf 3959873587) (lf 3959873587)) (node (lf 14564368595) (lf 8634085149367948017748) (lf 14564368595) (lf 14564368595)) (node (lf 3293449) (lf 5903651740395191353366) (lf 3293449) (lf 3293449))) (node (node (lf 35736342732817) (lf 126455380754476) (lf 35736342732817) (lf 35736342732817)) (node (lf 4362575925) (lf 8264979113515059462196) (lf 4362575925) (lf 4362575925)) (node (lf 1843413) (lf 1044953869060997208) (lf 1843413) (lf 1843413)) (node (lf 3522869) (lf 8560262112390119358490) (lf 3522869) (lf 3522869)))) (node (node (node (lf 756683911430455428) (lf 3359091) (lf 7674755355251759988778) (lf 756683911430455428)) (node (lf 2751766537) (lf 128657893703776) (lf 2751766537) (lf 2751766537)) (node (lf 1035945575865442438) (lf 1080983764853276726) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8121032807) (lf 8191237149027105013768) (lf 8121032807) (lf 8121032807))) (node (node (lf 5436088337) (lf 918826692289069096) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 9150638988642703196188) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 8486457142587358347328) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 7969786150348663422988) (lf 811059) (lf 811059))) (node (node (lf 102815008792731) (lf 126452897726564) (lf 102815008792731) (lf 102815008792731)) (node (lf 12148162708) (lf 9150422824656682041388) (lf 12148162708) (lf 12148162708)) (node (lf 103367511432038939215151174) (lf 1080983764853358682) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293461) (lf 7674611229068567592982) (lf 3293461) (lf 3293461))) (node (node (lf 1008911880453062800) (lf 136351522422836) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12953575611) (lf 8855355988668131672116) (lf 12953575611) (lf 12953575611)) (node (lf 15101321435) (lf 7305577260705321746440) (lf 15101321435) (lf 15101321435)) (node (lf 3375425) (lf 8191264183819008819232) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 7969876235535350530084) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 126456320278586) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 9150639001836842729524) (lf 1597507) (lf 1597507)) (node (lf 15101272273) (lf 6272586614173472079880) (lf 15101272273) (lf 15101272273))) (node (node (lf 95117487743109) (lf 3506557) (lf 8560226095687728234544) (lf 95117487743109)) (node (lf 8560081976655523119240) (lf 8855211860285916020764) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7047094281) (lf 8265006138411358617658) (lf 7047094281) (lf 7047094281)) (node (lf 1925227) (lf 6124985642184786214924) (lf 1925227) (lf 1925227))) (node (node (lf 12013707411) (lf 1008905281637974068) (lf 12013707411) (lf 12013707411)) (node (lf 91882494649641645491191848) (lf 8855355982071061905448) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1080987069898670284) (lf 1080969471202197568) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 13872496543863466164312) (lf 7231817312605183361044) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10537361557) (lf 126454307012636) (lf 10537361557) (lf 10537361557)) (node (lf 8120606761) (lf 8486457131592242069548) (lf 8120606761) (lf 8120606761)) (node (lf 66526963769429) (lf 972852294155173896) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277089) (lf 8191291199919214952470) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483101701) (lf 3342687) (lf 8560081975002093977638) (lf 2483101701)) (node (lf 56628540153895) (lf 123158993305676) (lf 56628540153895) (lf 56628540153895)) (node (lf 55531042021443) (lf 1053947873035026486) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139018789) (lf 7674584199774221926408) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385055) (lf 13691314252) (lf 8560181070686570725444) (lf 385055)) (node (lf 8633859947400709554314) (lf 1080949679992520732) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058123378647646346) (lf 9150539925943575281722) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974447) (lf 7674521151578461880332) (lf 1974447) (lf 1974447))) (node (node (lf 117110136348821) (lf 981896878281670732) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607913) (lf 7527082324569524437036) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430134467) (lf 1053954470105088076) (lf 14430134467) (lf 14430134467)) (node (lf 3252619) (lf 7305793440084505690132) (lf 3252619) (lf 3252619))) (node (node (lf 6375858207) (lf 128654135607336) (lf 6375858207) (lf 6375858207)) (node (lf 105015911276715) (lf 918833285130797108) (lf 105015911276715) (lf 105015911276715)) (node (lf 50033349713947) (lf 972865488697360416) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309867) (lf 7453277323980437848090) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3457383) (lf 8191291208715307974694) (lf 13221666949)) (node (lf 2751782949) (lf 126458199326806) (lf 2751782949) (lf 2751782949)) (node (lf 6912860231) (lf 1053958868151468086) (lf 6912860231) (lf 6912860231)) (node (lf 15504007367) (lf 7453277314084833198088) (lf 15504007367) (lf 15504007367))) (node (node (lf 1695903) (lf 16644104312) (lf 8191327260602071187536) (lf 1695903)) (node (lf 11068316686594672508940) (lf 8855301932278463594524) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1695823) (lf 9150666026733141884986) (lf 1695823) (lf 1695823)) (node (lf 16175145137) (lf 7674584201973245181964) (lf 16175145137) (lf 16175145137))) (node (node (lf 117657878806662) (lf 1008923973604081750) (lf 117657878806662) (lf 117657878806662)) (node (lf 12148170899) (lf 1053936877918666796) (lf 12148170899) (lf 12148170899)) (node (lf 14564368581) (lf 9150621005030519259220) (lf 14564368581) (lf 14564368581)) (node (lf 3260685) (lf 7453178242589612261398) (lf 3260685) (lf 3260685))) (node (node (lf 87046201075363972919820304) (lf 12080037940) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4094074909) (lf 7822284277342989189172) (lf 4094074909) (lf 4094074909)) (node (lf 1745053) (lf 5903588682303826657288) (lf 1745053) (lf 1745053)) (node (lf 3277113) (lf 7453250305681208459296) (lf 3277113) (lf 3277113)))) (node (node (node (lf 92368641532038) (lf 3506547) (lf 8560226092389193351210) (lf 92368641532038)) (node (lf 7046832169) (lf 15704342628) (lf 7046832169) (lf 7046832169)) (node (lf 7047012421) (lf 1053965465221333046) (lf 7047012421) (lf 7047012421)) (node (lf 62129454227497) (lf 7969885227341442498568) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11879456909) (lf 1080956278874701864) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 8043591156435308150824) (lf 11879702699) (lf 11879702699)) (node (lf 1827023) (lf 8043744292016778559552) (lf 1827023) (lf 1827023)) (node (lf 1859763) (lf 7453367388276404027404) (lf 1859763) (lf 1859763))) (node (node (lf 120409073868947) (lf 136348770959460) (lf 120409073868947) (lf 120409073868947)) (node (lf 3691405335) (lf 8043645201829859950636) (lf 3691405335) (lf 3691405335)) (node (lf 122610110881991) (lf 9150666044325327929434) (lf 122610110881991) (lf 122610110881991)) (node (lf 3277079) (lf 7969786155846221561878) (lf 3277079) (lf 3277079))) (node (node (lf 2886000675) (lf 14227767350) (lf 2886000675) (lf 2886000675)) (node (lf 12819325087) (lf 954862083760619572) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 8559955857719852957704) (lf 14967070879) (lf 14967070879)) (node (lf 3457347) (lf 7453232293481722200100) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 8191246171619522560036) (lf 1335431)) (node (lf 99517145063587) (lf 112163071557696) (lf 99517145063587) (lf 99517145063587)) (node (lf 97322144410151951708749891) (lf 963872580610506806) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1013431976446263456) (lf 8559982879317617229832) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 112711552966797) (lf 10470121500) (lf 7453367415764194721854) (lf 112711552966797)) (node (lf 1400875) (lf 7084360458003596869660) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 8855301948771138011194) (lf 1663051) (lf 1663051)) (node (lf 13355992207350703931434) (lf 7231790286609372577804) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 14161207443) (lf 105557411676171) (lf 14161207443) (lf 14161207443)) (node (lf 97318524526761) (lf 9150548923247225389096) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080987069898670224) (lf 9150666030031676768320) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1007723) (lf 6125039689778361270292) (lf 1007723) (lf 1007723))) (node (node (lf 10537312397) (lf 94569274638376) (lf 10537312397) (lf 10537312397)) (node (lf 1405189058061565992) (lf 8265105209906579554348) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 136903762043093) (lf 720652914447876108) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227941) (lf 6272613645666841002010) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3473761) (lf 7453367402570055188518) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 131955086458956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55531042086981) (lf 981896874993221686) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134604255219358924836) (lf 6494001586253917896712) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 1187979) (lf 14362402902) (lf 8191291225207982391364) (lf 1187979)) (node (lf 1417261) (lf 7822257242551085383708) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 8634058113476532584506) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925327) (lf 7305604284502109274124) (lf 1925327) (lf 1925327))) (node (node (lf 954862087519248530) (lf 1053954472319729740) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8855301943827497320616) (lf 8264952087519248678956) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8043744303020015894674) (lf 9150639015030982262860) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3416479) (lf 8560172037099036901396) (lf 3416479) (lf 3416479))) (node (node (lf 14966595743) (lf 11543167020) (lf 14966595743) (lf 14966595743)) (node (lf 104466155454618) (lf 1008905279020384308) (lf 104466155454618) (lf 104466155454618)) (node (lf 14698504347) (lf 936839989810561062) (lf 14698504347) (lf 14698504347)) (node (lf 3178801) (lf 7453376403172240179226) (lf 3178801) (lf 3178801)))) (node (node (node (lf 319495) (lf 3457387) (lf 7969786166841337839658) (lf 319495)) (node (lf 26940786663433) (lf 123159932829786) (lf 26940786663433) (lf 26940786663433)) (node (lf 56630687948871) (lf 117654455762998) (lf 56630687948871) (lf 56630687948871)) (node (lf 1044962122311188646) (lf 7231979435594699227144) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1140957193) (lf 918820095219302428) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 954848889621086236) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 8265060184905422045248) (lf 5302214727) (lf 5302214727)) (node (lf 958563) (lf 7453232280287582666764) (lf 958563) (lf 958563))) (node (node (lf 32437539397651) (lf 119856096378970) (lf 32437539397651) (lf 32437539397651)) (node (lf 1482805) (lf 7527109346167288709164) (lf 1482805) (lf 1482805)) (node (lf 972894631594852500) (lf 9150566962934502342742) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3244303) (lf 7305631311597431685142) (lf 3244303) (lf 3244303))) (node (node (lf 106113677893777) (lf 116560312827956) (lf 106113677893777) (lf 106113677893777)) (node (lf 34638576148511) (lf 864790091213045812) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690034775) (lf 7453115184498247565320) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506491) (lf 7305793446681575456800) (lf 3506491) (lf 3506491)))) (node (node (node (lf 352267) (lf 3408249) (lf 7453367408067613327408) (lf 352267)) (node (lf 97318121824421) (lf 136354877866086) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436399625) (lf 128649974808630) (lf 5436399625) (lf 5436399625)) (node (lf 66528037642281) (lf 8191264170624869285896) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14026940553) (lf 954857688331354156) (lf 14026940553) (lf 14026940553)) (node (lf 11745452199) (lf 954855485616865320) (lf 11745452199) (lf 11745452199)) (node (lf 62127843434573) (lf 9150548936441364922432) (lf 62127843434573) (lf 62127843434573)) (node (lf 958565) (lf 7453376395475658784780) (lf 958565) (lf 958565))) (node (node (lf 8043618171440365453450) (lf 1117024658312331376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7986405415) (lf 8633941012189639344172) (lf 7986405415) (lf 7986405415)) (node (lf 999917878962176198) (lf 9150639026026098540640) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3195163) (lf 7453367393773962166294) (lf 3195163) (lf 3195163))) (node (node (lf 11476967587) (lf 819254) (lf 11476967587) (lf 11476967587)) (node (lf 4362592289) (lf 8265105214304626065460) (lf 4362592289) (lf 4362592289)) (node (lf 1843297) (lf 6124994647185017716744) (lf 1843297) (lf 1843297)) (node (lf 3342663) (lf 7453250307880231714852) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p36786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d963b280bca4d7180c2f4526980b6052a933c3ff07c949961608314a4c71d6c05e4569817a1d6c44487bf080e0c6a2b2c5690aca43da11ac235047921c644888710de54986074919ca4bf1b6c1a2525d80b6096401b806ca4b70eb41f05259a4061f0a92bc42108d14956073825f05da4672929c401063549461ff83e6a49f0fec1a2519d80b6476441a87ab04760034002919ca3b3016c3a7877923b11f1e3e3918aa393472412047e990c61fa2926c2dd24971b6c1a047338c0602f439981d8a493043c0d6807f075a0e0c0b28149248f47343c05245906a1eda921c0d90a3d490603281c90af2055291fc1ff05c51ffe3f687fea47b20d43c2523b8eba02f28d5c3ad017a46ac0b25205a40a074a91cc0c3067905260878148854b0eb415252378a56177c2dd517f80ce45fa91ac07f054948ce8e68794a463218c3da522f854e48b6047922b8f6e20d43ac522981ee0b7419e5227810603dc16e91f4a44b073420852238f6e004441a873aa4430be412447438e86207a8bfc2f922fd1486290860890532244414521fa39a1eca440c8831101451e3b180bc9033224440c47ef8f5e451c18a47db8fde1f6a90ec047243703cc88b51c581ea471290cc3b30e8b1d143ed52178ed2222c3a45215809601d2909c4eb01b548461b38216a41f012403a51e981e647a28c1c0c30192460a906c2a7235302f48d487b0a41722243d7515180964542904c3fb0635481e43d87a6a40b1e54901c87b0e9546de02f825f236d480602e80bd239605428ffc89b0fb547f6081861d03d947ee3d891d3063147e64458752a30f461c18c50f78de61c9c87b886ea32b1bcc8ca8846a3ef44c431d489391261c9a8fac051014147ae032804723d547ce03f805f03ee479c15387a523e3222c3d851c9a3921e9a0f0c1e1082947be02f91e6a3db06940c380bd01221d6c4448750a3d703cc03851e98106011c050475f8ebe02f28f3c1f70479479602391e380ca01c23e3c7c70f51478606e919380c6464a8efc41d0ad611828eec05d0066037c8c251db809244628e3c05d238d476603680030291475e025910ea3ab023c18a875323a7222c3e0406f809201ba8e8c04901f601e28e7c08909ca036a8e3d1c70179473643d8774a3971dd48e4c87b0ebd471e3b087c7a27a052239ec73d0f8d471604181992305470e3e891c191121dc2397c05d0e5d46fe02e803701ce461603680bd230a1d1a8dec8630f0546ee1fd81d2a33346643d151b9835a05228dbc03500d946d62038314a36722243d151b180c601ba8d7c88b0efd1fe644487f8a35b02f48d5c77f2353222c3ae51a78f2207528d2c07f05d6101c0768736a31f463c3b151a380be0974203823b03a61e8c44487908e6f074c05e8733a30a1e420bec08502f91cbe08780bd0eb61d743af872f0e661cdc3c8877f0eea07540b385df029546860898152a33f1ddc43187a8a33b0524036919b8ee246664448746a32f222c3b45195913621ba8c9c04700e144a60449128a32301740a4518f8476463639e87aa90b7224442d42358f5602f439e8762845b08b400c8234a31707dc11d5189862a461e05e87bf230b22243ad5183809e02828c0c067060a45fe0fe824880eb018c03a48698d9e1d063a08868a20b01348824181810a06028bec59b0a1619f48ab48878b3e1c6a104c20704121bea3a1c743110d45ee382866f0e2d45e60b0818ca2ef1c5c37e91758e7e21fa3a2c745111b22343935173911e181a2b7c70b08b215ba8b8c609111f20ec39fc73f111e1c9a8b7d12d005d1fbe3a287eea25f181c40c889110751f2e393912f0f9521ce43986f29037220c40d516d82421bea8b5c6850e3145a640b88279136209a8b3c5bb22cb1bcc415888310e5208e44d8822a2c70efc1e08359056d45868ae86faa2bf0cec19380daa2bb00a40158634a2b7083418182b6a2b30c0415a51578e2e181c290c881110620f228bc517018e14828aac7010b1614942a350839df60b3c8414201840207fc1e15153877e0f0c04381ff06020ada8a6c5cf22994546031828f00e9453e2e8914d83d2079c0de840ea21b10a4886514b811213b421484b8a2934524741847d1ced45268a08e87090239d28a3c8890f7d451627981c90afa17f23f1c8890fc5450e06380d703cd4506249847b1cf544fe07d8070a27b218c3bb513b88d644e632786faa26f0d4c1b65135819a034c01751338dfe18fc898c727109644be4418892a25b080410186faa25701a42768468a25313bc25c512781f644960dd81e4a24713dc06d5121823214fa88fc6f50b014476274911b837e17f288cc0fb222f018c0384831911220c20f7c113027907a60f780c303d1445630a911389d2147a888c06301fa0a2c039510f80c60a3c039510d811213b4258510b89ce4426034842108d5441e273851ea20b018c07f8072a207018c273846aa203018c07f8070a1ff139c23450fd8e42128487dc5b921f31c9c41390f79136223215cc303057143d643f884991222122879c72121e30b5439387bb10d62252877c721094216f2876c65d21c92b5e1e983d917012a5e56b83d1152d43ae2988533005d43a618886d2a1cf1c8c1a783dd078e0ec2872c20505fe0942871c7210bbe14ac2dc50e18b1e141486d50df8b26166c62e47178dfa1c5a86ec5070a1634ca86dc4590935) (ReplayFast.packedGroup 6 0x41bc26790648f4f21ac3dd43e58ec6024c88e83e48eff0ab43d9887b25b50f963bf83e525b23e921f2c1f700be01fc1778065035e0eb415687b30f6221ec44587a70eba1f9497092df0226054c0ab81c9253e03a412f80bd23ce19041f284011fde4a942718feb1fce15ec8858fed091e3f821f2c1af05de0f9294fc1af05de4a7c71352e185de01fc0fb83ad055a1ec4445875d0f6621ec3d38735035e017c08691f5030a389c074825f006a02f48f3801109ae190420b845308d63f9a96fc2ef00fe07dc1d682ad0f62222c3f281af1e4e4a7e20083e48eff01fc17780651c8a3ebc7ea80e9035e0eb420092df1e5e044c0a980c325c2222c3bf87b1055a1ddc006929ea5c31f941f252df830a496e3d581d2a23b1d8c049911d24b54b7617792db8f4e017c1bc92c123154afe07491b6a23b07dc0dd807f05de01940a981590052005c0158109023a044c88e8e191e3603a412f803525b64afc153836f057e0b041198faca5b706dc7e3857d0af23efc2418fc4a57f07dc02f807f0f661ec443d888b0e6a1e9c3ae801123ce02f4229864109ae11ac7df511d81ea020c8fa81832239496e3b180931c8a3ebc0dd806502a6044c7978275006a042400b83ad035e03a402d807f23a6060c0b2878110f61d2c03651d381ea020c88ec0a30ba2079a3b1c0930ec63edc88e9030a27f01940dd8152a23b417417a807d03ee0eb415687b111161f940d7911d06f24afc92d511d80ca06ec8e98153030604248fa4763812644fc88e87631fae4b66200840d06f227ca88ec2ef00fe07dc3b191eb223a3b047d282c5054e1ec444587c104ba49ca96bc0e3058a061c3db52d18212044c8fa92cba596061c0c28ea2a5973b3c0c48f268f6f01fc1d682ad0f6e20d43ac91f50006023a939c2ef24e54b1601e8216a23b07dc03f805f05de0eb415687b310f61e9c1bc911ca4f71ecc43d87a700be0bbc93d527381da100418a5257854e1ec43db888b106a1f043ac8315011e48ce1fd9292a4630de4962522d858a0b0476a51f580fe06bc1d6923102c9474e2079126a27f0bbc8158faf00fe06bc1d687631faa03b48f58edf058a061c15487b7106a1d643c292d08f8f180c82847ab80fe1e5c3c9886311161ed43bf92728eeb474c3d8476380ca06ec0a980170ec51dc691682a88ec7019489f40938ee2024c81c907b20c63de47dc810f035a0bb402f837d04ba1f1a049c0931f6e40c482e8f7300fa0eb417a81f7055a1ecc43d87750291024e177921d259647d47da8f6d1dc601f40d7810f0706038c0498fff06323f5c2008187035e052422dd23303a50c6602591188127038c02f806303e60954167803d04761eac3d1883511121d8c39d87590ef21efc05e80110126054418c841708b613fc2b0906b21fe41ba8fac2ef00fe07dc92b91f51ead4b46047800302c9495e0fb807f00be0bbc1c192d1070607dc03f805f05de0eb492b82aca5a33b0416282a724af495c3d952cb85de40ac7d78f671dbe01fc0d783ad021e0b1415487b7106a1e140b2818703123f5495dd1db1e5d4a3618a831b057e19ac83a828f0455495e43d87a7223947d61d682ad0f6621ec3d3805f05de4af488ec25d231505260d7805f0706052230ac61522391dc63b892cb1f7120560748815054e1ec4445875d0f261f0405e81d50632135c2ff85010d92147c854481581d201b401c909f01060afc05284bb099e42a4286847f092a42b485290ab00d213cc2bb806d0072495c84f450da54a1374301875b11121e4440a81d9062214323b8d2bb206240ac7228faf1ece4af43b8477780fe020c15682a903ea0afc8fa8ff68ee306bc074805b075a01fc17781490ee21ddc3ba888910c621ec3a3928d0f6a1f9c154830d24b54a3602d807f23b220d43db928d05594aee95e92baa587187428f52bb85ea4b0c70c8fb71eae03a412f92baa5870bd402f807d035e4b441d681f7055a1ecc3d8887b11161e9c3f2918b2586496a968d2d120b94b560df861303cd4b4e30981e888e301a423852d185ea06bc7b68e4f24c3097c93052cfa39a1f9a918c2ad0f0748c43c152cd8206146a3f5c8350fd54b1617a805f035e496c962918aa47b48f43d552c184ba4b02965d03920f6398c7bc82ed01d2097c964c1ad233b0df48ce52c787fa4172962c7a710f61f9a961c3fd2583098c72b52bf87fa0ffc7ec52bd86f20dec7b352bb83664672404c7ed10114ae695882e4a56f1d4495ac8890ef94ace015801708954ac60259110a55f06ec06d52ad89ee49f2955c1fd045d46a68d482ac8573021c15c52a9809a4402953c5b721ed4a9607884dd01794a8e0259100a5431d8405e529f83060592924c05f24914a7608284e701b54a6e082929989d2036a039c29100e54a5e023911880f30134148807880e3036c00a80708edb218c3b652958c26160a3fdd1af0ff54a4e0c181e4a5230afc18a528fa4660762946c00500d947268e480bca5170bc48c55289820a4a12943c7fb100f222c4035285810e0bdc06d44b5811212d2941c33301b54a0608081e6a4ff058444f51cb817a472c0a544b9811212e293ec06705f2036a93bc1af00fa49da93dc379231549e61c1919ca4ef043c1c19200a4eb0afc1175273855a00340b25271818e0d12937c033012549b690187b2a31f463c05e522380b600dc0fa92230559)) (q (ReplayFast.packedGroup 6 0x477e0818518a3bb012c88b51d5a40e441a8e4c2bf04550f9602783e4a37f03a412f92bf00da3cc401883e4a3730d7c94651b7821a22628d1c7b50fd20f828c5d20300d91436078850ca2b703b48d1472f83621cba3a5c2eb0e951ede17987b6a29f01ec8ea423580be08d28a6c05f2391452607091eca27701a489d51418092445a56bc07f24452a5e0d391be913701ec8ee489985e647d2152c07f0549225e1779252912b0bd493b489189c2477a445c661229122262ec914e9107175c8a6407380d201ca43dc069253921e60d3926890e7069c92a486b80f649ba431c2f123e5217e24a914080db016c036469f8e3e1a7a34ec71f0d391a6e38f869a8b731c842dc463d8dfe18f20b2c07d02c908ee02f823a812b01ec04a42ab80fe0aaa153c07f054d059e03e816682db01f40b6408f80f6023a251c08109451186030846082d301f40b4423f80be08fa121c05f048508f602f823c8483017c120415180ba05420a5c05d0295053602e814c829f01740a7409180f602421b4c70306d11536380854c8a971c042a545498e021522156c07f0559129604084a487631c8c1d845bd8e4216f22ddc7210b750ed639183b487671c8c1d945478e02151a154c07f055105ae03e816a90b32b5c54b463f8dfe18fa31cc6ff0c7118ee37f863a80df0194037484b910621ca412c8831049200e44188029087220c425480d912220323c5c8910f151cd643d87348fab21ec3ea479f90f61e7a3b5c87b0ed51fd644492628e5b222439647f38fea1fca3f0c7f50fc11f3e3fa87ce8f7b1fd43de47ad8fea1eb23c7c7f50f1d21064218840905f210c417481f9086207a409c8431025201642188048f1b210c3c6441f90d6107a42bc86b10bd214e4358856902321ac408484d90d6213239dc89b0e7520de44d8858906b226c42947ed8fda20da3ecc8350fb11e8641a87a09067218c41947d790c61f5a3cbc8630f2d1cc644587308f3b222c3ce472791321c9a43bc8970e4d21d644a87268de721e4379486f90ee1bca3fbc8750de51cee43786f2883f1fdc20f40118e76004239cc73900211cd639a80108e631cc4008472d8e5a00428acc0e700b64812895c3ad035e0bcc1f0511580b60694074825f006a0614902510f86021ab41f782bca20f017c94550ff821e01748dc4761834a1d82876c0f321cb011c8d8507b80ce488240ac721246d1fbe043915a8f63021c8ac47af80b2443a3d1c06921fd1dfe07f91068efb040c88a44b1811212c2054c0830151029604180a48eeb019c876424980ce0922259c089096512de04484b684a3019c128424d80ce0932125c0670495093e033824e857b021c15e42b5810e0ad215bc087056d0aee04382ba88d701a4235415380ca054a0acc06502b101de03180768147020c05140a181060282053c083014d055e032815682ab01940aa417b810a05ea0bcc08502f105fe042817e88db01a4236446f80d211ba234c06908d11da6214912a8ec703fc8eb475d809a44623adc06721c9101602383e58332474a05ec3092425024e04983e5207241ec7dc906305da01f40fb87691fb603b405e8ef3058a0974203874a817b41ec3b48fdb1f720694831807d1b8e37148f58e63080a02f479a474b8fde0a9a05ec113009e097c07681f705da017c032815302ae030c0e490ad0eba0afc8c1818301da20543a3874b111221ec3ad8795017a075427186010ee91d7612f81f705da017c15391f30f621904445875d017a4a9427190a9214a442c2bd909f091e42aa202c25f01da06940fb807d05da017c0868185253e00d48db84050e8e2224396877d0f4600443b0816723ce462c314852d075e1d8a3bad0ab0af642923b4d06303ee3ee403e907b05da468479a87691de6038c162803b031248ba3b8c12d0a5243da3b4d1a11e6a3ee43a98e63006a41ec074810d0376418c0fb807d05da01940a98029002e474c0c191b70e8e1d24444888b0f5e1da4153812b057e0b041af8233201d1d8e38690f68ea703d48f243e581261d8c1f2877f05de1d4c3b88faf1c323b047da8fa504be01ec16281f7054e1dd49394771835e1dc402f927b1c9e3b8c7eb80e904be00cc2008187240b4814036527b80fa0bbc1d681f7055a4b1c12f927aa59b3c142bd8efea58f0bbc71392d71bbd1dc603e82ef205639147ea8edf075a03a40c38033058a1dc23a9d2db1f6a3b8c8d08f31031240ac727825f01d2017c0d7807d006a0bbc8db87470e921d2c444888b10f61d6c3a987c3017a024496692c706354b3625d84d70d9213fc966906ea5b74684177807f25b63c6c7d78e191d8207dc16282a70f6621ec3a592bea5b701fc8d082ef035e0eb496d81f7055a1ecc43d92dca5bf37c40c48ddea5b701fc76f8f2f058a04340c482a90f0605928d0c1bb231301948d043e58ec60f943bfcfb72062417403e83ad05ea07dc3bf476180fa04340c2816487cb1d8c04983e51f6a40ac727807d035e017c12f91891fae100494f87611e611eee318802e8ec3044c027806502a6055c0e4907301ae030c20080e905de1d840ec86010f7641c23b0c0e905de1e543cb887b10c61d2c3b087c500da4a94929803920de1b2483292d9899e146a94fc0e9030a48148db5189837644760328153002e3fb60ce91d28f7703a4041857b0af241ac83984e323120afc052847f08f2) (q (ReplayFast.packedGroup 6 0x31c96c847f1e824c4e210857708d14c4621084469fc300b422444ff81ba017c175807f0f223f8427f87f4a61f137497881cb21214c362b58150a6171f8437953098bc61784923c14b248e059a936c4d71e8a13747a481cb2445482626e87291cfd3f8606180c505d61e643c8873d24124c1a39cc76d0e7100460f7825d002136ce76a87631e111dc615f80a4802307bc0fb82eb002203a43b88db324da3b3a6d9c771002207bc0498fe1018a040c0de80e903ee0bac6d992cd0e8e482c15382c525c94b36036803325e63c0c089849508fe4b340aa4db3837a0bac8a287471b664c1e0fb920b26070ab4974c3a507f1451607492bf00da00cc7514fe18ee200440f78093228a3f82936c2c5006649b28a2c1f7037a4514972d1a125e5495e320841709ae117426e8eff1e0e15f42384fe180221dc47f0514581d20bac03f82c50066495a7f0c093037a07bc97e8db3837a03a40fb807f07f61d2c97482bf058a4bcc0a9801725c91dc67f081ef012645143b84db1838e054a3c1c1650f060ab23b8cfe100224c047e880511b6636c407481ef03ee017c175807f01263c9c08692bf006a1d1c3a491b324161cb48cb823b23de0a9c15686290e1a0afc16183af26061dc2982c153005208ca981c18302ba02843fa80f925ff3fac26e92eb8e523fba7f0c01103de3f84049511d89ea44227f0c0f5037a3f8402892eb22394b6607492bf00da00e479c511d81d24b641fd92fe9fc306f41f2911d1fc14c0607482eb05824a2a97fc0f525fb48b40f252fba3aa1eca8fad2e502a53fb632284db046900460f7801101ba038c7f68ecf1bbe47d402591e325e547d60718ed525e647d48d08ea29fdb004406e8fed2326389a7f6c09303de478497d8051037a3fb297dd2fb1be247ee8d091faa5f747d471a52f9a5c63e327f0d2e31eca47d4788445f81ba445a008c1ef03ee0bac0498fe100223b3c16282a7248a1d6422f9145a5c63d84739c1c72311117e76792cb24363c9a008c1f700be0bac03f91451bbe0b1443182a70c821ecc92291cd0eb24be48d08e07035a043c0a591470ac2117c26b8e7308e2105c2108011007e39a297ccddf25be486c6f852f78fe61c9a97ac7a90fae0e6a8a2c0fb23ba4512979d2e31d694bbe18492c589ea036a8a2c0fb03ee4ba41fd9145037a48b62e981eca28b07dc916914525d20fec89381f725d20bac18882a70f661e7c903823b25c60e1c7b292c51d694ba603f85e50e960b1476a521b8076023a7f0c1ef01263f8402792e92436389a974c1f700fe06f407a91c503320afc3a583fb03c947ee9718e069fc307bc04992e91fc2389a8a2c2eb23f60a9a7f0c04701e6498c79391f51fa207dc086804701e6018c041805f05d601fc15f8863054e1d2c3d992450ed6481c11d92ef25e24bcc8a380a3036206b40c18fef1ec2174c2e691451fce0e1c322812b1fe2010c3d78fe0a5e70434079806301064bc48a381b1035a3fbc7b085d10b96134c8a28fe11fce010c20c8734a5e3135c91152ef838e4bb69718f60a5d307bc04980f5252e37c48fa8e3500a24ba4975c2bf033a0282974d1f51c6a07dc03f874b07f6067402880f5037a07ac2e880a2a5cf440c7c352e5805204741b78232a5c70df494ed107233e43fa911c30901b507be0f7929d24454b6e8e090fea53b09dc134905322a23fda93dc3a507f60fe28a7c8270bc216e20f7c1ef1faa03b493d8e45229e03b40d284070bca3fdc02892d71e5e4b6415f92db007240fc94e8183014203e4963904ca5c31d1c3a6874f0fea1e5c39e92dd83b2140c18d529d880e016c07682eb234a074c26b87990e7a0c6c3648051258e4a7296dc05b01da0bac03f806d22b21d1c3a6874f03061fd43cb873d0142076418d80f90a06413296cc2eb00fe0c543a587c3000a462a96bc1a5030a00d48ac52c7892a11fc8279047254b156c94fc42108954a7682680f925b14a3692282a6a51707d401b926d854e49b4036527b83de3f54076921d229f3b7c0c38407058a0bac03f914f000a1d2a93bc03d03ea48ae047922b054d49a615f9263a3d2494e2ec80a4a45f0afc0c191e88bcb01fc16081f50e9507be17580930bca3b7c16280e303de488c12980fb23a23cbc0c4803b011e1d4490582a703ea3fdc44dc04b236107be76f80e3058a48bc7fb81ef1e5e062401d808f0eaa480c18c806d1c8907be76f91db1c8a00cc9178ff701c60b140de82eb24a60fec9348103209a226c7b3926300aa07a42e781ee913706b444d926f89ba1ca4828526980660794931c18324ab023c8c58754a4a700cc07182c505d60c548c587c2a46f040c0f3522f81c60b14175807f007a07d4153874b0f6649141fd9203239a1e7c3ac8217011e060c1c390ff00da3d9c8938e44a44709d47224427884e109437d522180da466c87f45e5a43a391413a921d1c8a024c0de922324423fdc01a80e900da1d3c39e8749232e043402881bd05d6474c0c1812b06be17947b38153005204741e1920500a20fec18a90fb857e08ca2f2c03501d201b43a49197021a04ac1b2812d0e8e4ad48e0805b1b7a36ec175807f035a052c3fa81670a4a179487d5223a3ea48861f28f2ea40b0c241fc51f585d60b0402091f383ea0d9c153821723db1e7c3d951eb831246da8f3c2ed04aa038c01e82cf229d47968c6874f00d9) (ReplayFast.packedGroup 6 0x3baa399d0311f6e4b8c7b981c71fb206940fb807d05e2017c90e8eeb030e1d4c93b9007222e031c07f908d00ea0a3c84987331fda421a399d06b0e6615f42bd87f52122423c3c8860103a941ae0aa802b08d11dc68fc879289ff004481880fb09fe094c12b889b200d13fe07d801120ba40c4178877109fe3bac072908d255241fc01f91db222e3ccc02590071e830b248f94771802241748188fb701f60bc427f8eeb222e1d4e024804b1e66401c0c492768e67136c26e90870afa424227fc01120ba40c47db92e30ea63dca1f2c04106eb0d9c09542d1884e112a0f7c017222d00460f7801104ba3ed404983e51fae069420382d11c9e0dd477184058066061c8ac437580be0bb403e825d01da069420392c91eda4454798840520de474c1ba440582261254838924120e61374399437581da03e41ba818303a645643cc80390e7a419418a84cf0ee10dd607c80a101460afc267831520ca1f0c01c918a85a33f5c2038fb5034a03b412e82ed07b6101498e8f6d038e13fc8d2818703a6479c3ca87991ffe481c3ea873d05a2456c12083a1073607c48dc42d19f6a3f5c07682ed04ba101c202931d1eda06940c381d30f2646bc3cc873d062a0b441ba8fb51fae061c0d28dc11b86054c08481650c2b1d141d844ffa43a3b8a202c1a501da1de48e0873d0f220c540e982bf0306061c8f48ee287cb07bc008825d1f6a0bb404981bd080a037407880e301d241bc7718e4f0106011c27f83e500c643fc7a08779231a08ec0f98fff0ec641d432292ef20d5101604981bd03de00447da8405237e3b8c30a81b121f641ca8f1c42108d143ee12e8e4f05da4b247b691f504ba393c019806d0e92465c8fc874723660bb49648f6d23c608ec0f8800d03e63ffc87d8f3102260554920857d20e2120c83550fb9c9e00cc0c4812b011e0d7c87d461584ba393c17692c91eda06f430a91f5802e054a30ac05f05da01f412e8e4f006601b43a387f509ae46cc95a92c91eda06f48f1823b0482003432091f502aa00ac08984711e6241ac0c484db09c6059c83790730b6218528fac6411c9e1ca483984dd09c641bc835910b0af641942479070a3c7393c019806d0e9e1cf43a4919702a646840848f31031204ac1b391e31ffd46fe00881ef1f6a10148df8092883f107c3fb51bf837a0bb412e8e4f25923db4032808301ea46fc0d8907322470c24891450d89e614328f1c35f070e4a4498251d380fa017c018804f00a2014c0368f311ffe41943a4810d03e60d9c8cb879d0e6204bc21b821aa37f03d404182ed04ba4b247b68065037a01f402f91bf0e8e4bc43fa440580223ed42028ee322324696018804900963cc47ff810d03120b3c8a2c3670eab023c095876b0ea93d061be90ff0e97467c120440581f6024c0f7801104ba3ed4176804709fe10140d683e4880b06f42028f31021a011c04180fb00fa37046e1805f07b61d2c11d8241000a07ec0fc81f31ffe3d0491d9197235e01d48e9828f030641d40b38165025604b432183c90762149c9854f4180c64bc23a5c0fb0f5244f48c883e489ff011c07d837d07cb478c7b6401183de07dc17683e5058a0a9c3d992072406038c045807f002209743a5910707f6101c1be8fa51eae468478d9145007638649158183224d00460f781f705da0f9416282a70f6a1e5c0718011034a061c20381d287cb07bc27f8ec101260f947a090d58356431e3948fc69e8303b412e84070bca3eb402881f700fe1d2c15f90c71c32435478d8f49018a030c07c8fc31e8212540368fc5007211fc7dd92a51f7d435607682ed00be00d495f91590e8e1d343a781830fea1e5c39e80a103b20c6c07c85031f85431e12e81f701da01fc203874b057e020c176805f00c603cc8f48183234a456c26b837d1eae071c91143e589fe3b040498fa5037a0f9486350c98f660df48ea50c789fe3b047d281ef04ba024c94b8e1926023eb402881bd03ee0bb478d92bf0e8e46cc9059107054e0df415f91f51ead14362be846e89ff07bc049801109fe097497981c7034a07342868f47a3124b2a286c0ed080e073417681d30f220c2420a930689ff00440f78093243a4c8412f81a501da07dc03f850d009e3d1c203874b057e3d2406280c3018e03e493684951e8213fc036803908fe3e3c08990c702aa49042bd90c8a18f42ec86a90c708424c3a7c7cf7f1f0e4a947c7526da3123e327a4c04f033e02827a3c25f25c53d06076807f05da017c96e450d84be4c040d280ed03ee01fc176805f080e4b8c88a874b1e223cb415f806500a249b407c8f45092a3d1c27f8f4925c23d0227fc1f701da01fc3a582ed00be143430184ff03b149b62038083014202940c191a522b249b401c84cf1e714c8612e81a525c6381c03281c7264206148c48df0a5eb4bd488353218106017c8d284d70612036c39480f91cfe137473e531fa39a4c761be90fea4ef0b2493b531b869a0ec298cc4c3012148ae162922a83df3ebc0f7902aa61f15f4234486381f20bc40fb805f006200e483f84cf014a0afc153886323e2190491d910b08ae421a068c03501ce069403e82f125ae01b41fd874701a2031498340d181d60bc402f806d0e8e4c1c3fa80d1261d4c5e07c819f09a2028a946c2bf25194b763a3874d0e9e1fd498387970e7a0fec96e531587f64b6698387469e83)))) (q (q (ReplayFast.packedGroup 6 0x413430185b88f2700447d7902b012639141558edf05523bac7ea81a510d6037c93b8ff70f26041482680df0066016c245847f207e411c02c84211fb211243a884bb01211e4e81580111f5e024c72282ab1dbe0aa443580df1dd63f540d2803300b601f43c987470e921d343fa91f90f2e135c04881d5097617fc27e851920991e4e27d82fb01be00cc3e344fb834a21ac17d80df0066016c03e83fb22b2074c12987930f2e09ec13791f9235e414c7fb808f01220afc27d92a105421d8436b8f2f06821f94082904c89f712ec26b84fb209a041436d851a9dd700440498eeb05511f1e0368253068a1b5c3e34eeb9dd639127ecc07d24de1fd2775c1bd081604040f6861b209a186424a904e90d7060c0c38fd50fc7040456b42a9812639141558edf01be00cc8158faf002240e417983ad035e0aa493b84ff10621eac7fb875104a6023c04882bf09761f8c79787e5209a21ac0828fd51dd607541fd85ff067a036428c486b81263914815903905e60aac76f80df055249dc7fb80331f5e13fc41882530ea2024404782bf0fc63cbc3f2904d097606bc02d807d0022040443580d909ae0cf495087e906e921ae0808fd88fcb015424592c7207d1f8e27f8767021a47ac095812d03e20d7c21c822b00b240fa154cfaf207206bc81583ad05e6024c72282ab1dbe037c019805b00fa00440c38fd502021f8c036825304de3fdc17e87e5067a0afc15491f1248a48ec3ac84d710d612ec27d904d1fb3186c28c47e59f5e3b7c0c48f2f00aa094c0c38fd5205640e41d682f306ea1f948f882ad055207c493a4f6786ea07923f1c1871faa04040c48f2f20720eb4179874724161f8c15682a903ea0afc7fb82fd06ea0cf41a1828d0f8f414c24b86d920990dd61fd912b23424af2155c0931c8a004407b82ab04de3fdc91380511fb10aae00880f70106024c7228faf20560dd47ea80e7055620c481c82fb0f8e00dc01a8ff71e5e067c91347c781ce06948ac806d07f61d1c3a691c1256a1e5c0ea87c71ece043c43c816502ce177c1d2905103960fe23e3c065038e02f489187c7209920c627f874700da000c002889889ff0eb417992b52416423c00682ac8557039c0d280f7030606149138f2f1fee013c0fa80370142028c03682bf0e8e4a2c905883101760bcc155903902c21ca4268905124d641321bac01101ee020c0498e4520563ebc83584ff20720bec20581bd0eee3fdc01b8375015e03ac826887b208e42440cc8f2f23e60afc19e83430db60a62848c1eb0c3a120c8274777833a489a1bac06d0e92465c3bb81991e5e04341ba44ff81ee391427f81991e5e043401a8899211e07c40fa87811fee480c3b5805105ba01b409580a501d60d7c826822b099e0a3481f849120a5423e1d681af02c941ae00880f7012640ac7d7818309fe40e456bc40b0eef06f40f244ff9c8a489c7fb803701ee0bcc1d687770f66480c03680eb209a13fc7978863809e4c5a27fc7770f661e7c01b81f5021a0d9c8f98ad704360afc21980a100a640fa049c011205603f4049906b1dbe3ebc4318fd5034a061c070908d20720bec27f80e104a600f41648271011e414c3ab87970dae493c0e9508d85e60eb41ff8eea90c73b7c12980fd20564744797810d0312423481c82fb08160d1443192151fed218e138886320a6039436d904ca11b062401d810d05e60eb40d791eb02ca07c40fa87810f0a3fdc3b59245009604ac154835f239141ae0498253002203f487243ed87da036a049d02b012642340088fd51dbe03847d7818701fa4ac47fb927720d64504797508d81a20042843c04124d247ca83fc2fb03964a6a835c1f5021a01041b383e50ece1dbc95a87a10ec20a8410b505d808e03f4818d2271fb30b749294fb78396448a7b9c1f5054e47b410c4f41827a051408b836c9e6718ac3544eeb834a496a3a9c0fd222d024e008902b012603443a98ede9caf00ec7a046af8d5e036a431c03b059245123a9c1bd08160bec07e92b103ca3fdc0c181f5007a0b243a980af01ca47cc153904d1e5e1ecc95491d10f3e40fc14882190c6e414a3a9c2c9007a07d4047875124164ba415540d181fa464a049d02b1f5e004481c80931dbe034427fd2b11fed03460fa91eb2575024e8158faf20720eb400892b121da3fdc0498f2f238a0664194912707824af44f8409383ea0bcc0868041113248bc8f9401180223edc03e905d20620bc402f809309fe395c96092e31ee6071c3a98fd9034a039c0688eeb0066061c03691590e8e1d243a683fb0fea47e43cb930709ae02440ea80c5097617fc27e8519211903460e3808310c603e484680d123123cca431c08301ce06940e3806500fa0bc402f906b210e4bc43fa874700da218c23f908ca0d7020c83580bd211941ae0e380d11e66044c24a81550af6423a803c11302a91d4e82e92e31ee61d4c06e80eb01be4234775808301791d4e0fb807d05e2017c3a98eeb006601b43a38749241647e48cb82a7059246848038f33021a0624396812d0122105c2a084bb086a41fc7f6c059088d1d4e0e3806503ee0bc402f808301ea1d4c89190908ea703d4041807d03624bc491d87f523e21d1c153806d057e00d48e28f328e6700d403640bd838e019405e44ff802240c427f825304ae485480344ff802213fc7ec905d01261ccc06e80e12326) (ReplayFast.packedGroup 6 0xafc86482a6807f0bec01f80c301fa03dc08081051bbe389c73e8187034a05a41fd920920a105a60d282f100fe017c0e9879124121fd201fc03f0f56389c0d2872f1c0e071c03282fb02d2377c0c390e482d3069417881f700fe017c041873701b605a415447ab807e1cbc70387738816071c97e47518816071c949472f85f60bc40fb931d25c609943b982531d0247c477582a689f71eac19e403f85e213ec3a8803f0e5e49dc3d74eeb857e3baa3d7d2b11fa206940e3806305f643947e8472f838e022c7a3403f8ea20bc403f805f20d640e493b908d2126072c3978f611eca3e441328f930f5e1d8c7bf8f8d007e130c26e91488e5f4ac408782f100fe3f44811931d0e5e4c248e091a6a1271d44178903924ee42341298063212643ee00a91b0a12741ac17d82f103ee01fc02f80db09ae1fd491d879123e20a9c15f90fb067a46ec7b0508da562413e9718f64a073022c0c392cb1ec2012481c475185e2102c0de8751224e07b40c192772562018c17d908d01b6135c2f990510362408a3bfd31d1e211d460de840b05f60bc49838751252649dc76f8f650516474419e8f11057e486a27dd04f0efe413c8498ecf034a071c03182fb09f6439639b80231b61424e03181c70106424c0d281b122463fba849c063038e0bec04180db09ae011c17881f700fe017c27f9147248a0a9c15f92528eff1dfc979825725623b523bfd06b0efe439489f905d212544fe89f808300c60bec178807f21f6072c8a2872f021e4c240ea931f0f29451612b905d204544fe82e911584ae3f4287dc2f100fe017c06d84d7263e1d7a872c2f103ee060c1549227057e0a9c3d991cd263a424e12b8f648eff020c835806305f60bc40fb807f00be424c9718f610e6e072c7c8877f228e4a849228797054e074c0ea82bf07f6180c1a18f878db24be23bfc1cb1f22035c27184dd1f0e4be436c877f0ba2146a39bc2f100fe017c06d84d720a20fec39b5093808e41ac17d82f103ee01fc02f81830552028c27f82bf03960a9c8f8923b25c63e4426e909189a24be2835c1a5035a3d82827d06b209d423600a9116a0d7102c17d9053837a0fe489f811d0785414617881f700fe017c8a392452605413e0de840b05f60bc456b81831dbe3ad40cc87771e223d9408683e5260e1d9a76fc1bd08160bec17881f7035a043c6cad2e90f051eae15f82a689ff018c03f808323d2036c0b4c2bf09ae4832088c09305e207dc03f805f0022044407e80f70202041470c8e631c4e377c1558e7d075a061c3d58783055a13fc0ea800323e21d4491d84fd01210446049801102223ee40b48e189b2701242f087b785e207dc16482a70f66481c7fb910682d30bc40b4818323263b0493b85e1a5623eb20b4c2f103ee178476092b11f5a0b240b4473185e207dc03f805f0076042c8c887730ef244f4398918d2542105c12184d708ba19042358fbe8bc30bc40fb922723d23eb415f816984ae0a9c1bc92fa8223024c17881f700fe017c00885e11dbe0aac3cf904f1b2636547318e27075a22643db87ab055a044416581d50f6a47c48de923b111a453c0b4504f85e249dc82782f124ee4ac48468fd08f3f022c17881f70306061c9658e271fb601241d682ad0f6647343cf81491ec24b4403792b10276094c7e8835f007a0b2410b4edf83ee0dd476f8e6323d649246f891a11c0d3b7e17892771dbe413e958900e9ecf0bf4775c6d706813b7e17881f7075a22648f59249055a04243d99207227e36ea1bac08b05e207dc0c181891cfe398c96f83ad055a1ecc3da91cd0fd205241ba91251c0d39fe73f8f3523a2094c97191a11ef139fe17881f7075a06bc15687b30f6a473490387e9029236ec89383fb1dd536ee78891d104a64af488345e181260bc40fb807f00be004476f8dbb05563d9c7318ddf1c4e0eb492480830f560ab470381d50f6a47c403291bd247605a426b85e11cfe0724823c2fd01b53d9e8c98ef3211a3b3a6ddcedf01260bc40fb8dbb1cc6377c1d6889924920ab40868e070f6a37c40dd87e903323d9a6ddcedf012607dc6dd8ef311324924084913f1d6936ee0318edf01260bc403f805f0022020c02387931b7606647d78f351fb2411c7bc81bb01b6135c3af81b109ee42b2823d2e3207f094c8765039a5c63fde12991b09fb304343b583e52222403a7d7c2f103ee0eb415687b3240e3ebc03a4edf81260bc40fb8edf05563f647318e27075a0ab43da87e924cd3f668c984fa9fab07dc17882a70f66481c7d7c2531e5f0de48834eeb86f20f8276fc7930306024c17881f700fe017c6dd8e631bbe0eb40d78083055a1ecc8f891cd2476052426b8e071b7b01949574dbb81260bc40fb807f00be00440318dbb1de60eb40d782ad0f6647c48e6923b0292135c75a81bb01b60f044574dbb85e207dc91391e9057e0a9c3d991cd240e1f94893886b02924af47b28257220d21ae98e8f788fcb0ca4876479385fa004227dd14125950aae0d781a51fb50aa60c191e90142389c02781851be10a861d681af06f2468c156409380223ebc81580931c8a0aac76f82a905f621ac7758fd509f61e4c15080c7020a413424b848b08fe414c81f90470f8f1084328846a8543069406f80331b7a36ec3e387470e921d3495a91f90f2e023c0ea82bf05960a841a1816502d2223436c8111104e)) (q (ReplayFast.packedGroup 6 0x3f0c1fd849724520a347e4415f85e201fc02f91b30fea441c26b837d0bc63d5a0aec26302be06c40d292eb09fe057c0d681b103460bec178808302ba058c20593070e8e01b40188039006a107c032845d20fe115c1ef445d8eee408a22bc0f701060bec23f849508ae178c3bb902309e6406a22bcf8f1e210f7e3bb902082c703dc04181b1034a068c8358fef00ca448a0aec0f7010606c40d281a305f60bc40fb925d0e8e1d249059307232e0ab4205815d02c641ac7f783e50bc617e48038f2682bf098c1ef82fb05e201fc02f852908ba030c08284fd02be00cc01a8f031d4612540898f0524824b34783874709ba1fd20afc1f705e2115c156807f00be01b43a3874d23661fd4983879723de0fec97f840503a63c0c0af92570e5913f617892f30e5e00cc202931500d911760fb82f108ae0a9c15f82fb00fe017c22e87470fea135c27e81c70bc6008c0a944fd85e20afc22e87470e9a1e5c3a491f900be01fc3fa92f30e5e00cc202818707f60754048834309fa3e1a22ec06d08ba00c401c8033006a3bdc9798ea30e623c24146822f005a15742254731890a126424b8eff1e0a3c0c210857b0f4514a61ef84ff85f60bc4080840b037a4c1c3a3806d00661dcc979445da4ba01b40198ed487bf0f7c13182fb010603dc178805f00fe11743a387f509ae178c0fb920b054e0afc15683a50e9a1e5c8e0872f0a5213fc3bf452985f603dc02780a10306074c1fd852907f11cbe9648f608bc701940e380da8a53067c8c1445d84c6497407b82fb00da00c4818808305e207dc03f805f209e3f4403281c701b61cdc26b8183228e4a3405043df85f60bc420581bd25b206f420580f701060bec92e83df20a2135c06d8065083f1ddc82743df81ee094c1339229068a1b5c8124111807e0444008809307be3ee41318ec1006601b43a391b31e5d0f7e7dc841f04c606a47d283df0e8e49740368fad006a489c0cc8f1a87bf0bc40fb91b32416441c1ef82ac883f3ee420f8fa504c603dc17881f707fe0de488387a50f5246348f887970e9e0a9c0e9806d057e060c01880a0883f3ee417881f704c60de488387a5231a47c43a782a700da0afc01a91c51e350aae2f8872a822300fc04982f100fe017c008811101ee040408282ab083e3bcc7ed90a90066098c97184ff092a01b47bc8f3521561d1c08992410fea1374856441f85560bc40fb83ad055a098c22b4111807e024c131811085533b548f58f2c82d307240a94111807e024c17881f700fe017c0088169055206bc15581111de600cc03687470e92482c8fc9197055a0a9c0ae816305924684048872d201e3cd425d8417025a150421a8fed213d04460d78dc71b8a0aac17881f700fe017c185808b0222471479a810d006a01b43a387492366482c3969197220e47bc15682a70c521c341d783ab02ba04b4294873b0f720f9416c42a98022024c01f816905e207dc03f805f083e115c1568723075a0ebc6e28ef3006601b43a387490e9a46cc3fa91f9232e1e5c88391ef09ae1c341548f3523423f6c0c3809103aa12ec2ff84fd21521b6428e42a9a56a0aa222bc2f100fe017c3d991f12406481c91d806d23de135c01c803308ae190477b91091dfd107e0088093007e05a4178841f022211747ed84ff1e923cd227fc10d25ae00d40c2806d0e8e1d248d99197220e0e1c095445d81060194178807f00be06ec8e28f35006a01b43a387f509ae411a20fc2f103ee01fc02f83ad10620ab40c187b323e2489c90192072476497403691ef09ae00e422b86412026442480d42a9821a06243968167012204b4314845d0a5a10d420f416985e207dc1548f79075a20c415681830f66480c92e806d1eca00cc0b442a985e24b220b4d2271d69044615f82dd2516403a01fc0930022044401f8e19055205a47ab81c701fa018c17d84ff0e5e1cc4037834520a61ad42f1473182d23d5c27f872f01fa0bec178828b0e6243547d247319f5a071c0319127030649dc76080830332036c78d837306ce1afc4f5472f838e03f4031840b1f4a06ac7e3872f00de1eac891472f81fa071c031828b06523eb4397912289ff03f40e3806305f60bc40fb84ff20a24c1c26b879b01b6005401180831d821cc48888fac8e63395c164803d24ee3c6c10b818306be04ea27fc1c701fa018c17d82f103ee017c2058fa50e6201bc78d87ab0e6e060c0c584ff1d811eae78d8fa501063b040d0818b11b51cc62058fa501fa071c03182fb05e207dc03f805f05160ca47d6872f01b61cdc26b8183247613fc8f88ec105920a9a397c0831d820b244534169855205a22f1cf1b1f4a036c1fc808307863b040d086f703161aa447444fb86fa4642154c2570bc105a60b481b5218d05a607e806305f60bc40fb807f00be05a415484fb1f4a0df488387a50f5246348f8913d0f2e451c153814f03aa0afc2f1833d1f8e0a2c0e58fad0e6e0b240418ec089f70aa407e806305f60bc40de905109ae036c0418ec124ee0df47d687310516474478d42a987f6102c7d281d306fa47543ca416981fa0bec17881f7030605a476082a90e5e06f47d2818b1e36012427d472f8552060c0b48ec101fa018c17d82f103ee414426b80db002a13ee1be91070f6e1e947d691f1051613ea154c18302d23b0407e840b1f4a062c1be8d931e3505a617881f723d2) (q (ReplayFast.packedGroup 6 0x4b8c05e8e0682d7094c12b82651c6a4934740416385f6102c0de87771c6a095c98392e30ece381c3a88110812303740238ff701ba02bc048808302c605ac07780bd039d07560239262839f011c05780dd1e8a4174843902082d7011c793905d210e3f420b1c04703ee02ac05780dd00be4bb407792f92562413c0b191b105224b8c7888f9302220434020876723661cb48f784170c8219149734163a5c60752048d03f15ae060c76f840b037a0bec983876720a6107c0888f1080df00fc0498091039e058c0b584fd00de377c0708e2682d7058c048809303ee00fc05783751cc6389c1d682ad0c861ed2037c1f7015e03741d69249055a1ecc3da92070fd23cbc129806f1ec24af41ff912a82c7073c0488011012600fc057816b054246840b142a1815e4744958825305220a84779900f215e039401e82c91ee642a431b92a9213d0a8609381f7075a492415687b3240e46846dd416b824e066473f816a839f0244093809303ee00fc05780dd00220aa43cf82dd1d9e3bcc0e782a085bb0044049803f015e02440c1922706ea38d412b82dc86eb037402791168553060c1ba8e7f1bbe05ae0b582dc8123024c0fb803f015602bc06e801101220aa41d485290de63cd47ed810d01de42a4958900f04ae011c0fb805f008247cc1f282bf0ece02948d9872d099e47bc20b909f0c82440c20c90a48de707dc1d68899055a04343da8f270c871fa41ff8379225514a6201810d113213f677980e11fb5100e79380e11d450ea604981f7002200fc06e80af01220aa420192b109fa0ea4086889904ae403a27ec45d1e6a3bcc72b900e88bb07dc0fd440383ee011c7d78f351fb21ecc15382bf033a47a2154ce63236e37c2048c18301220aa496592270752061488a43a984ae3cb2154c09104a6060c0fb837502d6377c779807504ae012c154416b84a6489c87682571c69058e0fb8e631c0e0eb40a4921f0559024616e8163256202420b1c1f703f605aa048c2dd03060dd40488163224e0fec1d492311de50ea63f291e885bb07dc73181fb875a0de497d82ac82c7413c0b192f3008247a40fcc2bf23e507567b081851e2105ae79a81851fb5058e7318e0707064a72048ce7f1be100fe0498011061600fc6e18dc11f6a02440b1826303f607e4771803300da1d1c3a491c123f24c740478f6d02d6083c0ea8fd7034a101420190f083ab04043b9416b807e0044049809102c605ac7988fb504c607e4771803300da1d1c8e0931d1eda044c0fd874923f2023c15f874d0f2e01ac16e8fd7034a10140ea83fb0752041483784950c0641c4920907287530bec14542dd85f60404205828b86860cf436b829883f305ac798819f03f107ee7da818303f23b8c0c387e31fad07e60b58f3104c63ed407b91d3244e02840518fff057e07cc01b925d0e8e1d248e0879d263a085c7b6835f022617540a1416b84c60f6c7da830b021a00d403687470e924ad48fc919703f20444095812d06ca0d840fd8ee3011e0b543dc91ff104e0ec40b2816b0362149c2dc41fb9f6a098c01a806d0e92465c0fc81111ffe1d1c8e0931d1eda0bec04180f705ba1ddc2f18fd725ae0fec35a834283f3098c01a806d0e921e740c181891dc603dc8e9922701423ffc15f81f32421058e048803f1f6a370404980110616418c17a81af04c60de496480d11eda3ffc0b19075051a07e417a826306f203447ff81af1b820c2c086803500da1d1c3a492b5236647e411d81f103f63b8c0c4828a83f7098c01a806d0e92465c08691d305ba489c115818306be04aa0b1d06305ea098c1bc80d125923db40d78dc10616058c0fccf3103f23b8c019806d0e8e1d2495a91b323f208ec00681fb0517023c0b28167075243ca0fdc18723423f5a0fcc2f504c60de40688fff05ba489c8e281831fae0ffc8ac81d3000a1e54903823a82c70bd4131837901a23ffc9648f6d035e01f46e08dc300be0c2c086803500da1d1c3a492b523661fd48fc91970476090426b81fb03f2190c17e81631dc606240b28167011e04b41d4852705aa1ef4379416380ca020c07b922701b6060c0dd8fd707fe4562068c1f324ba466411d4091807e024c0088e4f08ba13f417d8e4f01fa3ed40688ee30122058c95c833c82c73ed4771809101fa0fec2058fd7034a061c0e987950ed6473498e8f6d00de4ac479881111ffd024607e828b05223ffc83a8163007a07cc03e805f021a0d9c0c481110ece1dbc3b6872d0f421d5c20b821b012218dc25d9065009a112227fc4f508d51176008803f1c9e024c22e84fd84ae057222ec03f20c600447278fb501261e4c0ae8379035e0bd407e806300fa017c0f9823b0f52463489e91470292135c7b6845d07fe3f5c0dd807088bb0de417a81f304761ea43eb80fd07360d9c0b1d1411e61057e1bc82f503e608ec3d4913d0fae05241cd8f6d06ce01bc79840d181a2393a0aed2b11ffd044608683e4807f024c008803f022205740af8ec104c6058a22bc10524bd058e0198dad1b560f6c17881f700da1d1c8d9920b220e0ab415383cb069e48620afc26302ba057c0b1874724ba01b47d68035244e067c78d4163834603dc04182fb05e246cc983910708160df47d28f570356178c27b8fc682bf03dc04182fb02be1d1c3c8925d00da3eb401880390eee489c16e80a51f763e940c184cf03a6) (ReplayFast.packedGroup 6 0x83c1b9464386a60f0a31ac819109218e437685468c530d4c1b845eb86a60dba2f0c52f0abd14b643a88570d3d14a641d860689fb206c2a444d1866e105222fc78f0e4d1176191928288af1adc06d44538ce61c5a21ac331082910ce1988412885747fc3c4441f85620ef220cc3530779100e1a683b487d304dc1b943e58652103a0c7c1d1031d0f7e2ef8815075320a441d92250c110dfe312869e86eb149c2de433d810603d406d42dd8c920aa642987f6811f074c3b8808e80a7014c05142a7875a0fa2150c0eb01be03a4776421b85de10041f041fb85de10048a387eb07c1011e02380a283f3070408d817883d70a3492541e586f6464203cc0fd00f1075608a81b9032a05e20e7c22d045e0d541b7416b86fa3e320b1c34101b2146a0afc07d00be0bd40d7918e82bb18cc3dd41118cae1bea055c6350df5024e17d8342812310b421586fa80d701fc17991aa808301fc17983ad235100fe07e914080230044049803f01ba02bc056806b0082393c07380eb01be3f5c8378ee310c63ed404887771ffd0246798809105f6102c0de81630c36060c0f5409184b207cc798906300de3db40dd836706f208ec3d287a9232e1f5c0889233073501be1c18149233e08ea020c06b007e02ac05680af012600440378fd7008203bc83780e11dc6011c98b40419fae3ed46e08dc300be3cc4958810d030a3ffc0f9804102220d9c3b3876f256a46cc39687a10ec2059c296825703e608ec11e8629042e0d3c1e5837906fe4c2c1d8406fa3b6024c01f806b00de3b8c072906f02be3ed405680111e62062404882fb081606f40ae8163821a04443b392b525d205920afc25704ca3ffc3b19074812301ac7da806f1dc63cc401f80af01260044831818906f2058a037d1db0022024c01f80dd00d640fc7da80af1e6201bc17d905d08163ffc02083670122060c088876723824c748298f6c812307cc89391e91eda0afc048931c80df418c1bc8f3100de057c0c18163a5623ffc0f98111047646cc3b3415fa24e489c8f48f6d1ffe0afc0a481f300820d9c048c2170f421de2037c19d07f6489c8f48fff0652057a035c03f015a0374049801100de039c07580df00d63e947e18ec10122218c78d409184c6020c04882fb037a21ec7df848508f2120c7e48fbb1f8a1b6c267861d0a2d02467dc80911eae0de40b1819d2249058e1fd92f506ce1ddc7d640918706042c883919f232101ae01f806f01be039c05680af01ba024c008806b1d9e024413192e4825b20cc2f540a584c6441a048cea3021a024477981bd08160bec0fb8ad703063652048c26308b901ae01f806f01d6039c06e8093002201ac02782630122029498b8fea814b013c0cc81cf2122028a048c06b007e01bc073809303ee02bc04881fb1fb502460fb91c5057e0a9c3d991cd240e441c8d092bd10d501ae01f806f012600440358263010603ac07380dd01223fac05e92ec81230bec04180eb03ee02bc06e840b037a4c1c3b3879b012200d4052812d017a107a096c2fb037a02bc2059307021a1d9c096818307c904b60de840b01ba0792052c10d07be04441b391f3030604bc10d82bf087a028402990b88123020c7a292e3017a3c42035c03f00de03ac073809303ee02ac05680af00be00440358fdb1e4e3fac1d6810d006a0ab43c187b30306481c39a9227082e3f4412c91ef08a6190404a8fe680d701bc0498263007e01bc07580ab015e03740498011012204b4086803508ba01ac0528051201e0d9c1b989a0814b02bc06e819d244e02840fc900e80d700d40fb805f00d60144029900f213e0d9c8f982bf014a060c0b183e4814b1344053406b806a07dc02f806b051a403c1b391f3057e02840528183099e0f9484f81638ece1dbc39687a10866086a035c06b0eee0a62096c1f703f63cd204ac4e708d502460fb81fb215101be01f80af012600440378e19025a3ee417d80951d8203940708fc31f4a102c0b1809123b63c6a0b1c25304ca115c7e44095825a3ee406e804702c602547d280ef262e3f0a0b1c04702c641747d68f1b008202bc06e91f3057e0752096c12d23c23b040708fa523a24ac47d682c91fa904b60578f1b23c23b040728fc30122095c1328fad0ec63f22048ce570bc101be01f8093002201bc17d809102d60a846ef80e501c239f4713840b025a02440b582a11bbe03848fd8e268543012422f416b81220bec06e8375054205ac12b8e7d1c6a03bc3bb8e268543013c06e92e31c0e073c71380ef262e39f20e7c1c7081606640f2416381ba3fda04ac19915ad024617d81f7015a02bc04880951be24b7c6ef810d01c21e0c71383a5081606f41fc412d84a6099422b8e80812b07dc05580ad015e017c04a92cb080604343c18723075e0eac09692b102c603846d18ed5008204443b392b523661cb40b3910723de14b4386862921ed058e7678e571fa104b6096816301c2095c1328db282c7095c1328fd10ec63fc2096c12d01c203bc781412d9d9e03947f5409581ba102c0de8095245a449a04ac40b05f607dc05580af01ba017c0b18253067a0afc15387b3248a1dac8e687590efe04340e780e5031200ec76f812d0e6a02547c68435220a3dfa0e7d31d1d69058e0de840b015e037497992931dbe3c4472b92b11ec9024617d80af01ba020c0488df102c6389c0778e7d02d6))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec216ec5b30bb2175c38c86610e3617744568df1019a009c345868508d6169c2c2852311a2009c00a844d069e1c8c47888ed129e252c37f82dc91db0224043870105ba242449e8f0712e10b761a787230e1a189c16e884b046e217447788ed1e0a23ca478c94512be258447887010c4a1c3411b82dc8b670b6446488ad1be2022404380850d2e1aa400887190c9a177406685b30dea10b42c249598a0e1b322d9c34f0e4624044aa895b12b20f2c2d9870d0c461bfc87b4907920e3adc25e8eb2920f12fc2608f8085b30b6438d85d7120d10160d28404920f15842d348c9920e1c6216cc561019a032416c85fd115a37c438c890712da23142ef88c892db02144b6927f118925e60b0896d9eb60df47d9490f8daa147a483c0cb004a092434482508f4f14248b942d98e36161c2e488ad0e1e0d3c3918083004e005404385cb088e0b6448288e7128e24e421c808d0e0214947a78ee1054625aa3a2c34108290b662e5871b0b0e1724456872305b2237447f88fd079a1c042928877103e241c2a342d98b961c6c2c385c90e1e0d3c3918df1019202fc0448083010e0f2c3d382d90dea1be4354890f11c2254404682a31b421d12487c7010e5a25b23d3c5cb079617243918089010e24cc380852510ee43dc40f86210ec21aa448742d9810a02242e285dd07961c6c2e4872305b21e9c37f894a8f4f161c43b88410a0a181a16cc71b0b0e008c01287010a4a43dc43b8621103e1bec3b0854706ba049c43b884110ea1e9c044808506de0dcc37c820f0b8a17748b88607039a130c20a830b05b1243e39183cb0e02172c43b884111be24fc09482a3121e3cc46d4496d8a4a16243b08547024e0dbc4b681290872237a4b6c439121d24662d3871a91d3168438d42d7915a229c4bc8df11eae0b5c44f85c90dfa23141a783cb0e46020c00a808502c21c9c6d487e111d20ecc16483db06f20dec2078f531b5a3d42474c34f1d5a0dec1d948e58dda0dcc093854a85af0d3c6f888a712f23d5c37e8089010e24642e385d111d20a8c16b88e511be12844b68f6c85af0d3c37e82a307961c8c30a87271b520f6c3de82d71e3523a645389791be23d5c48c85d10b8e0d3c38483cb0dfa1c8c041808511d23b043568e1891d3022404388e111ca23a42938eb09d830d3c1e586fd0e46020c0428f151c3324fc760808d1d5a1c9c1bd8e189e2b1c2437e80cb0112020c0438025010a1aa4310862b04a2004478a808d112643dc4b488430b6e25144b2895f0ce63d7621f86389e2b24cc87b8527126d25a6756837d1d7124661a7870907961bf43918089010e239c4a389190b962574293816112d225ac758c6a90c4243da4b4c34f07963c5248cc94711ce0d3c1e586fd0e4637c40418087127202341c5891912d225ac1518eb112db0dec30a49698112021c35486ad12d21bdc4b6843f06da19cc10791329eaf174c4644f4f8112021c35489690c4210fc437c86f1e8f207c2a34979915a229c7a386fd07961c8c466873f10fe166c38489790e2d3d260b088c492f319cc33289789e8f1bf446688d107963cd6391888d106e0a8c34ec6250d390b5e207808d06160b5a3a2c3cb0e461d1479a49798d5a1ae44bc4f35869e060c1e582a30c2a0ed41bd8eb1030e079c7ae4907887e241a798c089010a049c0c2836f0c121be42ee85c49e5b020c043833105c53c9e393878f03213c860c58f4e9e37237c0b089369e2b0a8c6d44ed38c4a18ea764c0871da63b240c381891e413b267698083010e3a640c28ec89d833b044744f1189421a6a784c5270a913c1e21f82a309424192782c6250546128434f4f038f9e208277fc03300d93bde32686fa9de7020c0428f9d1e26062c75c4eed89f23bae43a87410d9936a63918087010a0ed46d4874490d321a443a4ee390ea3b7e42686389dab08443b34ed38106021c0428ebb1f3e062c78a4ecf90ae1a7230ac72307961852727ce4f07351b4643a87410da13b060b089629cff02240428e638a6a17d42e24e5d8e46185272bc22305c9393e3ec874e9c4f4ac420a4e198fc20eca6f8c0230192054a3a1c7430a91371e29384fd89fa224a6e2c72d0a8d370e37e871710fe3706424873f0dd218ea6ddc1891da536ce17f8205049536b613f92aa9b570be40fe827f04952c3658d843b1619185615186148417082c10686fa9b471bec10683c29b2b07f4141824a9b27137c20e8461250e129256bc10f0f0524ee25985cb0971236e04084e10fe9226617a81b70ebd21ee0e183bb02f121ae0808863837a036a41ac101037e036a418c4f508dd20a617b82db0fef07fc15a47e5837a0bec20583f88f771eec72e8263206d1f8e07d889a8f7709dc12e82751c991ee6312863c8f6f016416847b5887210f449d47b3897e12f474f47af8d9e1d0444247ab820603d4752442d885a195c23547a18cba09423cfc0870602036a3c9c10b021e3a423c1c05d23951dfe31686fa8eef0cbc04d82e28ee7092c00c91b08ee3046c0aa476f8aee13cc237475189da1d421a3c1c307760c041fc433f868e031419f476d833610423b5cabf07a632423b3c6230c751d8629285890a911d6641a8846828b04540bc413f828a005c09f47578dfe21d23a8c42908d51cde31c873190862172227c20f06d91116222801b089d1cbe43a87410da51cb640f88768de7) (ReplayFast.packedGroup 6 0x3f44a34f0f879e3c1e1a590f69de711cc7424edd8a4e151a764c83b0c1509560f98254911f223c3054ec38b8605ea481c5b512053b060c581851d8538a60da8e258ad6052a0b3c167091612448674167a162125c85b40438086059a711ce231c5211cc7124ebf88e638226dfc47d1b7d3aee1c188729d630a8c8734ead81d2097c17687f50f061d1c001806c890312042468e669cff39fc8598499216d39fe247849121a539f623c84850906430a70cc48308fe121486c4def83ee08d26f4c2f123dd034612c80d08f831e743e049499cf611d4738425584aa250a498ce7d098237823dac7b5126210ec4a44de79fbe11fc7f14dd79bae125424b90d29baf432c24c90ce9b7f11dc7354dad8bb204f26d4c2f524f136866d08fa303123b326d0c18b030a3afa56bd1c1232125fe0d68ad692fb1be42c2497992f237a46e881871bcd25e64bc8dd7031238424bcc18b030a37524bbc2150c7d25c67be837d207925861c688a08a5314a44b088c70a0a175445b496192c21c624b6c6230c7125864b6852912c22284131897092c31a2c4b049718a5201a40338021002611fc245844b207925b6294806700c6008400988bb12c21a2c450844b119610f4720825d0dae394a4b3c06912ce25a623f848b1e6d259e034806312cb37bc2398dec92c70084009844a92c3231c28588d292bf14942a3495d80d20194297858292ab22844aa88aa8a5314a438d495b8486467c0a84957a42e01b24aac237119d14a606980c10a5225542ea851892ab1c6445589550e52255a4a7c8cf08b222fa411c331045d14a62c385290e32253c411492b915622841c488a890470084009844b00ce208c45088cb1176098c21e904090470084009844b00ce019403188228a531c643458528904738247238e6b06fa248421e892a8a53234c46388cb1176237c294456f8a4a15bc30388231071255e033895706f60df481d495780ce01947b483791ef525560338065129e415c1be8f96929f034c060890e929716fc2584947852201da4a2c28523620064124421b8352086a32cc6590df5250e1768234927f15ec0aa416781ca06c40c485b526324adc0b3493d809a01d249cd13508d524de06b80c703d924d621184b082cf04340c481668b8317040c0493384120922496c3fd04ee0c6a486c5b502d9242e0d6810f02a1242602e81b5228d04ee08b801906aa04ea482c2f10485240e0d6810f030a491a480c7070e12319247fc87510ae1a6a416c857105923f644e88bb025222a247cc0670496009406d48f7937e02344c348f390fe212431c46278c4a189c69a48f18e0a1c5a477c52f0df523b621e88eb8c4a18e2473c7510b09238e21d86790c7123860de879e91bf165433a88c9887a18d22a2c6ed0a8a18f2460c8650da522be33386230c721314453c813109d227e43a881109911cde31287370d35205e1ab813306e119fe04f82e28cef02240438f328a3b05ac28e8f2d0b671a3c38c451d82d63cb42d9851d02d63cb40448083010e236433b867f0d5223cc17182e50c420c2c10786cf0b7218ea33fc0cd01961b1a33bc391115916e642188668a3b19840b58f2d0e3214742d9c97f125a0e4447b451d8a3a19cc33f88f28a3b198438c88f90cee25da226c083010e0ca416cc22305bd0b5e39f86eb0a9105ae45788ad02d60b5c2e9889f1192174c6f882d902c21c6c01180150b4604f430c851c85b3171c46242d782d6174c45682d7121a23ac2e88df10196020c01280851282023416c82a312fa171c4b3816112d20b7635c825085b3020c04380851d7605842e3896682d70b5c46c88ad1be2033405f8083004e005446482d902d616cc22688c10e3639fc2c385d90a32111c453894712ba24e429384390a8e0b7440b88270b7212fc483837d2081229e6f888ad11920b642d9844d004e00542ec8447019a02fc28c88a7079623fc47088fc914f23046f888ad11920b640b585b3089a009c00a871b0bb2111c06680bf0a32161c73f872311be238449b8527114d2386282843920820df47c048df92661414303883b0e7e369c1be8dbe91bb3d8c1be8ff491830b6446048a78e02020c042917110ee073440f81a1024e15222d9c16b05b223244568df10b66172444388a711c516ce0b58723019a032405f85b311ba239c1e5871b0e32079c2c388df0a3e1b6c20a48df91c21c048b980890106009c00a850511be112c26a45b385b223244568df1019202fc01180150b66079c09e8f490a39229e06680c9010a25542fe89788b6723246f88083004e005473f89011286172c49a808d0872111c16eceb306fa3b720b5c2d9019a02fc0418027002a05ac2e48e7f0b9a24044ab88e31286172c2238519126a023421c85051df105ae16c88ad1be205ac16e88c51192022404280870022032405f8023002a16d422681e7027a227c28ec085010625a4779837d1e423c3a16ec2dd089b221c46042dd914e0d3c15185dd019202fc011801503ce04f476488e10e021cac1ed861482d723244568df1019a02fc04385d90b660b7428e844d02d6240c4ae8965126e0a8c2848f6f06fa40b20b5c0cd017e147404488ed120a242c47e8509094205ac82648ed869e022404382a311da3db41be902a91db0a8c1e585b51b51113606680bf0a3a0224043808512d6258c008897b127e16d42848f5906fa)) (q (ReplayFast.packedGroup 6 0x17f25d0cba7102a2e8293bc35906b600ba937c9f30712269a617c7090e0e30ba8b1c3c1010e458a936d26f24d943968a584b521ca161293ac3ef082149be1fd922d070e281a936d22d146143f6390871f1ae9322e6388c671896322c2ef90fc9a0b1c8438f8d04a4d71c8438f8c6ca4d327f41c38a26a2c70fbc8b183030781499e383870918b9498e27b85fca4c30ef43f786faa4bf0f548b9525b871627f292bc1df08254956275851ea4a7197c927c4f508d1482639092089ec740442b58f62904b20944154d878cfa19e46c34195832a05ea866c72121f2438a85fd0bf219a11e4742524d879e0f545bf524b87aa2a62924c3cf07aa2e0a923c62f0df548ce02780f70141449e8938d0697c31c149154bc397862f82917c3c3077e0c0415b522d872a0e2c4f9522b8cf2166c31d9229a1ea1c5a912c6f70779063e046818ea44714ac5c7521f8e06314c8f68b4aa4370cb417343778b220dda8cbc43d11db23b47a3cf47109d357e29385251abd2a7e8cb8a8707a22a7a90cc3cf07ae0f5454643778bbe438c415882510960ddc2b85217887e41b2908c43f1b8948362ca843d0a8d48262938dc4a3f70e2c5a751f9887e18d28f6c3d523d947ce1e88876a3df165c63951ed842a44928f5c38f16e5479e2b58ea8a3cb0e548e951e1853e0dfa8eac2551d2d45fe09486f10f7121868bf884e898f10fc42e88611086204c7bd82d3098d474e1c58b48a3a30e2c62851cb866e103a8e4c70122b631726e2c7011b8946fe1c58a02a377022c0c951b9a2be10528dbc66711d946d633c88eca357131c453863c966b2cc41c78b34a353210c7d6863aa34f014405451a58716314a7f6c43f0e0221dc4498fed1026210c26382c91ef5468e3458718a33b0e3c5985199811a131a8cbc3d907a62cd28c9c3cf07aa2dca8c7c8431ef540fe81f8bf4a317014405150c7a18e2fec89f8cf4a18f431c5de46f1909e21443e7881f0de20da28c1c66511e11bc6378854aa2ff207c2a6517997aa0e3c5db5169865a1b72396c72d0a99456e29284fca29f10fc4af514d885213b4259514983a235328a2c39518b544fe1c38c5aa24f0e1c63851258e3e18948fb48ff8e3e189447f50ad818a031c8564b258d0619bc592512383a229aa88ac38f18ed44461c78c6ca1e707444cc50e581ae054a86ac85706fd434e00d8230a19300a40c050c7872a42e61c58c2ca16f0e2c61850af86520b9a7e3c537005d2ef65eb838f17711b861c78bbc8dbf152c2dec81f109d14b629686df0dc21a7c41685bc8a5b223429688271f8d42b615e802d097142ae33588f0a15319f438b50a58206147a5e1c38f1785427e1c78bbe978f0e3c5e3509387ae0f3c56c509195520f4c5f3508d88be064a843c6230cc63b8a83fc50b111d41d643286cc9e0f149c783507383ce1052838c105068941be1c38a02911714e437d485f9116217a836c52706ea45a42a3506b887a18d443f506780b2112a832c38718a5418e14786dc9073209c41c4af595ea0e445d944038792100a82ed2f70811414e18182bca0a310f48aa504f8b0e1c6a826c703025213f281fcd51072a33aa560c3c907ae2b0281dc38b18ed40e62c58a528a5b1c7c296503783a2223a5e9caa7079a2f4a398c7310c7540c61c889d6a05b21fc38b502b87160e5c4d150258dfe3fb2811c67511d935162c78d44a0370e2c61950138662103a807c20505fe0af27ffc38f17893fde527859114853fd61e483d7157d3fc64f78fef93b60e3c4eb4fed8e3e18942964feb871630da7f3c5970b123002035c1af00d501060d780409fbf098c9644f5189e23d427edc263233924b6177892c915f10ec457489980be22627ecc0ed23690a9e17982a680df0bd40374fd785da49827b2c4f91ec939fe1e69178928b0be44a24dbf890a36fa73ece7d1cfd24360d8890c90d70bec43541eb820a07aa0f2c1b303c90a9617982a4912f03b444b489180c222427acc0591eb13b0e0e28ec29fab198c3b347a1860e1e82039c0fd00e517060e285c092bb167c4ae47ef8d461fba7e8c05908913f26836906708f239427e3c6ed0b793f1627b8fc38606036a7dfc303056d3eee27993129f731c0c39183c910e93ed61f7872a9f671b4c0e6830b08293ec62d1871a9f5f1a2438c4fad8cc21c6276ac6691da93ea617c824e9f4b00a400b82309f4707f41264f9f86fa3e1a056c37d04c6042c01a8f9f232202dc05691e504813e7e01a82630ef244f48c6874d048202bc0364f9786a60efa7c9c27f22fd3e4616092729f1f13c418186a50d8d3e1e0f98257047524160fb89048ed71dac1e383cd1599331e339866b198d3dee21f87b89ef30f5c1ec8b449d8326342cc899c9b773b046dd8fa89ee70414080861e9edb19d43404f698cea19b433e8d849ecb11fc0b3488b9bae222a70cc3c305b6454a42fcdd71d0e217c7454dd79c32375a340c6810cfa2ca27a4c0331e913d8631f85b90d9d170609185c09eb7467c0a7445b821e061c070845a81e707cc17a823a808f03cc0234f59851a0b6c0ff822e9eaf18bc017408f88421e8a01ec0b7015e061c164803d011d3d4e32884fe9ea31a9449d4f4f85ea0de48a64f4981be4952799c0fb00ed3cc6073806c88b7069c1ff845b03c93c867908ceb0b1a3442790c5890b2233d278dc1fd04a13c560269116928f) (q (ReplayFast.packedGroup 6 0x4bcc1bb458985a6293a1bbc58906ee0b4c81f880f17760e54169858906ee40fc407909f17770b4c6bf8d63181e31ec29286250e3e1bfc3878f0e901f34445bc8d0d19f22f7410a8f210e0e1cc433286731a161acc68743778b12203c1bb8bd9072a165c7ff871f233a0f441c78bbb0a4a37142ec843f22f12f661bb880f0b1217341698bd90dfe49248938527070e17646454bd9968a302460b83d11fda2ef62ec8bf086ef17344078bbd0b120ddc7f591d3176b1bfc33c91ec86ef341437f8be3176a4a345ec8bdb0c4a14941bb84a10bb22f52634c6ff0e3e463a5dec80f0b121bfc1698cff1a3a2e0c5f385250e3e18941ea889321f230ea407c2d30b12203c6348395177931a689f8bfa901f33d46738bd716e633c47908707042a1cc4332867319de1acc67947318e2e43d47694589a5f216241a982d3101e17643988d011ad20d4c37f859918d2149c9749193112534066868cf91e423402398cd7f1ada2eac68887311a6531a61c78c6899fb212440c8ed320ca152266dc2d314e5203e5238589a5f20b4c2ec8589101d1cc61e88fec8b130d4c39885890b2e4b9c0ad838f25ad16265348a41150229742c4906c8e630d4c398859725ce056c51292ed19b641b467e480fa5f21bfc1698a21149e4b9c0ad838f101d1cc66838d1d0e62339296bc9fb25da27e2407cc4f189a315c4078b4aa4df0e3c5274d2d82e60d4c6964f7b8d6e457c92b80da901b16f47bd45718ae216ea169c80d05a629aa406c80d05a629ba406c2d3261220327f6c71f1fd90b2e16591aa901b272c93789e5042a189438f86ff101949be1ea89e4a4bf498c395524da1f2224a680cd0120da337a8d4c8431fa9464e1e889caa1f30d2c387884aa1c7201442750758b12453a837c70114913fb62508feca0cb049c10783708e63165483642cd8a12223a161c6250d9e0b0c16687310d393d8633a8f609f7f0f5487c88149d9f1bfc6814da3a4de0e1c1c989a29a5b368c9174d038e3e44c447542d38bb20b4a671c21113412fb62dc86d297d7142c33a88df20e92f965f18bdb17be2f5c5f28595087a19d429388ec974b21d43128ece970f0e1c4fc4825846e1922407c815105e47ca405c4f70e5515c641285708a7f340c1e88ba486eb0dd4416869a898b00b429f43f587ea0c0c20c42d3901e458c7da815b02e6177497985d705a6292c51e912f14c90b4e38f82d3098a29243818595147214148978ce2898b2fdc5f6912f18050b4e31286ff0e3e0b4c4ef8b870a0a10ec2628beb1721131625092d7101613125c3c6ff17d62e12169c6250dfe1c7c2ca843d16760b4c5c3850519c7497c4e44b878dfe2e1c5f5c3d5042a20368d4889285a710f42ca86ff167a2fac2828607107621244068d2d1ef60b4c2644b3ba5ba4b1a59cc4191f7e07fc1b6480f901e4c3c98489e71672175c8324b398bae33b2408c6670ecd203e9879309101e204459c906f0b9a301259cc5d719e12046390881120de27aa408cbe319c62dfc926843b042a3eb4899480f8dfe4c3c984871f101e2044982843b16720f3c44988430f7208542e689c8967317344f148118e3e1bfc98988111126210c981843b0f7208542eb8b729023175c8c9480f8e3e1bfc98a93050a0a10ec25084c5101e202c40888131086209c43a91f311d6438c1e78b3b0cc22ce42cf871ca62b4c4c38f86ff262a21dc4098a1f0a0a10ec25084c4a62b0f544e153138bae2f5a987d309261d4c0e7d69302a61f17349878a6114724b2c53b530f9682289453287010e3e28d44f189c9079e08548c7d18f11252d063908527261e4c1421f92cb0b2a37141e78b40a61f4c3c5f18595087a4934904530fa596287a985c84f100a12728f0c20f226d41b6250843f1dba41b440e815b10ae47841e1530986a60db41b7819722a54c1e2138448982316548cb4b4198222d0421f9208a60b27741c389f4a60733845b891ed17a94c0637f9124a5af209c41b92d6a5ff10fc76e90bb8b7a18fa77dc439217a42ec25f8efaa5fb141c26252fb860e24ca97cc17325cd47ce38f91f2a5db149c9768814a5ef035c28c4fbf87de3efc20c52f387de106418182b703fe44da978c39113e54b6696c8606a5df177c52d52eda5d220aa96fc81f25bd13be27784b4a5d714dc37d52e990364b7e96f854890d30c4443452e786a6454c89b52e5a1f24b1a971c8270b754b862c78a42a5bf049c1b7512f887214142ca912f1db94b76415881b1db94b66420886ca5af128487786ed0d35458e1f7916285af181c41d881905ad4b4627784b2978f0e2c6264739887245521a8cbc717c904ae1a8873902554b361c589faa597149c2508595087214142a384c52593204440e52c78a4e16ea696c8190e7e1c84375871f1a5a151a6b4c7210e3e35a2696c4391a593526390871f1a914b06384870518a94afe2ca8c7aa57b166c67552bb9ada149c6a852b9a572303c2ca8bfaa573166c2cc8bf4a56f166462852b5872a0e5c4d3526d94e616545274ff7872626ea7f8d26d1fe1350e6a185951fed350e6a185992569350e6a185931aa14ad62c58d6292530e2c49452af871626fa952ca43102a291294bc06300ce0a6a949c4f109694a46390871f18094a36384870717754a2e3849176a50f0d4c09b836e96832d041e88be2a507021404383c0a4ff164c5294ba7818e) (ReplayFast.packedGroup 6 0x2e660f681a0808307dc02043ed8a0a10e42ca90bc87d70fac1f64b7796ee16345114b5396a6292a5c8c9f7070e277a5c7c599138d2e2e2cc8a4a948716645214b898b32164c5c74b778b26339a5adc52310e12d5e21e8d0296a7162c52c4b4f949e162c52e4b419f02380c23f8f7c967b281c1c489ba8aff160c0b4857e967318944714b35a45a3fba598cb8d042a2fc2585c42108d924a6312869a924b0a6c8ee82949243199c6c7491d8e0e45da48dc2d306d9245e293852519ed244e4fb871124dd244633a86d291ff0fbc15548fb887a3d82476c43b17d1212e971888c905b10f433a88ec905749bc62d480f87ee05bc1df477f8a4e488a370c5d302551a7e41690ee8b13164452a44c793fe0e2c4f344538716300a21bc4ef21c90f7e37d83a98c5a3d5a1bac39113f90d8602c844906a300b4117412b8bae04aa169c21f044e00ba163cb0b071e2c020b9c5370efd04ae0958a6b058e04ac169916302b605cc1a88fb50bba165c1f783a914c10d4609582c706a246945fb4351a5e60b4e163812b05a62dec1c78b5285a70b1c09582d306a20d841c7839517810d8680d8bde86a30d4468a838f18fd0d462cb8a290dfa1c7c1e88893071e0d4c1a8858918d50d461a98d2d0a464ba2169c37718a50b1e09582d314f504ae37f812b0b9a0b1c6b4835106c20dd48b183ef1f6a02140ad816f0bba17e497983df17522cfc5d18b510c4a149c384843687bf35a41ef8452886f0d2c8b343df886e0f7c7bd8929122d114e81d8c0a87bf31e41c58c0c86eb0b1c1ba8b5106a20b1c1ba838f16f10dd61b08351058e1734513911507a2176452f8fed146d0d861a882c707be4bcc8e88bf486a3336c163c12b0b9a0d8416383750b2e0d4434f84c722c63ed4042815b02de17742fc8453075247ea229c597167a23ec59892c71ef61c244158b431102114a34fc3ef098f479459a435186c20dd4163869f098e0e542e692910b2e0f4437f873f10fe460c1c78bc517861acc21b83508d3f1a7c1b0837502560b1c2e686ff22c63ed4042815b02de17742fc86e107aa0e2c93592e50dfe31b449291ed1ef619cc63746e1a2c605bc0ad80850b2e1b841d4c3a9258d1b869488913180a3dec21b8c06898f0b1c2e684c70bb22d0234fc36106ea0b1c2e683ef0ae21a7c2cb83d1087a482234fc37507de1a7c1c58bb5186d1a7e1b085cd058e0dd41f785710a4e1a7c1a883ef17c6304433286b317851a7e3648be48ae3131c1ca86e0898f42dc5ed437585a6275416985cd21fa0d8416386ff0ae20dd426383d11126210c5408fed177a085421e87b886eb0d842b8852705a6173487e82c722c63ed40ad85dd0b7620bc37f887707aa305c312837509422ef2263c2d30b9a43f416384c68ae30b4c2e682c718120f5410a85cd1aea31a42ec8d2e898f2f9c68e83d5042a189437f8893108610f431e4441a24e3022163d2f3058d106637f871f17490b1e20c82c6886f19cc16144198b9a110434f85710b9a106434f859706a6131c332843720da17645c586b3171110de2e684368d3f165c1a98a2d16ee17648368b70883317343398419098e15c61c78b56898f165c1a984370a4e44dc1078ed325be213a21bc38f169d10663398597086e10645a444418b2e17342208a2d07a24444904838f087e176462344418b2e0d4c2e686ff0e3e11041e891f3071e224c40f84c70ae2162629392e88ae3176461f44c7887e31a4832854c8883165c1a985cd0cf211048369137041e1cc438485d91855110661887090bb21c5c66e91f910fd10de3398597186e1c2438b88df10fd106638482cba3c21cc2163c2d313aa0b4c1638a8085871bfc161873f111a449443288370d9e0b0434e42c78b9a0b1c1e8835306da083c63485d914810b1e3128d070bb23394250843f1fda131c34f82c705950d8609582d306c2106421b916307de3ed4042816f0bba17e42b88bb91242315c90f8f7b088115c6384838b22fa15c2161c2c310ca212442d8ed3058e1a722b8c9111ef62fe2220c67318b110de21b838f228a2ee221bd0b917ad10661a983df07de2ce21efc36113ee0dde1c78a2086c3173437f82d3173635646a5836117f60f5447f84a10bb2349a1b0c5cd1a9635640a3835322c60fbc7da815b08321774930829f0a461a7441685ba828f316c9378cf48257051c1bb916302e604ac6b486ff101e0f7c93383611ac22e7c5ff8c5d1aba18941ea8f0686c30ddc095916302e6051c40783df24ce35a437f858d0a4a10dc1c58c7716a218941ea90f706c2472221bc12b101e27921efcd690dfe0b4c6bf8bab1ac6303c95d8c7b0c4a0f54926414782560b4c6a88c51101e0e2c5fa412b86ee162409592f3028e0f7c21b838b18c510de37f838b169a47b4332867318c21acc63243df8b2e458c0b9815b07de0f7c9664147a2c605cc0ad89e10b2e0fbc1ef89e2825716241bb916302e6056c1698183101e04ac52e852521fa1bfc0a3862517623efc6ba4147828e0f545d08bbb16b5051e449887721f220bc40a8c70825743f437f8c011812247448d8c1717923f9c29285df102a18943878b3b0ae220ac21b8441028e206c425812b0ec116261bb916302e6056c407858913be352437f8bc717222f645cc4b918c4a1bfc5c88bd987aa21dc41792a497232e445a5852b102a2eee87c882a901f)))) (q (q (ReplayFast.packedGroup 6 0x465431c526787ae2b8292cc251052547b63118ee29a2b27bc10a8a7a94df13fc2c242b385620acc11748258e1a20924e5c1bf1f69202e1f7880b0e56345493a492986560b9a2dbc09905cd1556185869c8a87150c53987190d1226c42aa926b13c9155635c85b714de15542ea85c9146e128452f455594d61acc538854314e61c6c2c387190c9a1ae4537855506a61be43288929148e169c416852714be17d42e685c503f216122aac6fb06de148c2aa882d148d24a624f85b68423084476948eb8aee1da23abc305126516de2a18a730e3219843598a7114d61ae453786251252217442190231f42291c2ea8a368a87496492485b7249227f42a189cb142623ac53586250e3e1a5c3598a710ce61bfc3ab884d0c76083c1b6837306aa049c1c78a2719ee022c0cf804f0e4e264c7a0878f0322058493747578eae29aa475ca6b0c4a1c7c3598a710ce61bfc8f68a13079a264c2ec89fd0bae173451b8709069e291c52f843f0a4e465447551eda3da27942dbc3530b6d47b62a189cb079e0e5c51389b1224b0ca4681c3ef081d16de2a189cb1b260dd22a1c697057e150c1ec83cb132604ac509454394d6189438f86b314e219cc37f8d0323da449444689e5041e44dc50982a3204a499c8bb854306920db22a1d1ff0e760ed42a185b7148e49be2e48a5e9a0729ac3598a710dfe340a16ac3cb05a949ae1c489fca4cf1c244fe52618c6a40b292cc6b914dd3f8600c8fe0a49b013c054437586ea26c2924d25b13c948e6208840f1a1b13dc6864bed84de09d45f6863ea45b17ec3954c7f838a31fa914c1ad034a37ea3e0c0e905d607d401b82c104d60c543e08216a44745bc1359178a2af1c1c2ef9156a43f46d42cc9228a4330ac41e083bd0dee048476186a8a4131c0438189de9f1f1b5c7c751fb810e0c0c6ba51f3931626741c789869d73062c0c28eb884830bd412051e5857e0e9415a51d3860a09228e8c80b0d8d4726273846ea34b3404395452d8e3e14b27d0c43b0c713cae380873e9d97168c38e4d038ce6340a75ecebd031206147654ebd9d7a062c7d04f199e323a82789cf131d2d3c767538f1d030e3caa78fcf17030e3c8a78ccf25030e3c62789cf13030e3c7a7d5c18b03123eaa8cec67b1b1545be01b916ea327097c790518f804e11228c1c20b056945ee329824aa2f3496418a516f84d601b28b3c79703b14516082851aa27f030c06b851aa24f02344ea5115869e0eca888c38b13d905660e481588bcb3a6c74a85e51d3143e6016802b21f143f607e8414a1f30d7421350f7834e4a3c8c850f585d60c6a877c20505fe0922872c0fd05f20d120f7c15902ae030c0f750db89da10a423850c9a43a0a4a85cc11302ad30ae183824e97ab071c0ac439597aa30ac1ca8bb697ab0e3c1c58bd4a16f18b4232865ea15319cc6e1c6ff1b861b9437191f6a13f1be42c0509397122752848c507087616e636685b90c714226339843d0b3218fc87a90a885530aa43234fd787b63f5a34ec625109a215c34e863a845708ac2f587b0814b0df4052506d81fe018c0e59298a0cb06d49864233865a08ca7ffc8bf1152231c7ff88d70a521c6c2ef88c320bf17242d3503f871e22aa81dc1611029406e1a683c90765402e23c90c08a43166c290917aa00704a42a64fff871622aa7fbc5351fdf17d42c24fed8eb2192a7f5c3490e753d8e21e8f628e871d0c38b485b9092216c3b3869d8d3a083c14f82e09fcf028c1734fd78616103a7dfc65d04993df68499090854f06bc1534f7b86fa3f5a54fd219153d3d8639092a683f706a40fd428b85fa0a2a7abc37901e524b617791470e7a24b2790c7a90e9a01b4002823c8a2701f44bf44b38a261aac2594f0f809645ba783c6ff0e7d370637f8dc09dcf0cbc19080da9db30c243954ead8b421c726c9c22306d9363e02b84469aff0d5c1b74d758206484a6b6c1e31a0135a61e883110811358e39183cd0e7d115e35a84569abb088c89b4d338cd645da696cd010e56104468ac40f1a1b0bf441a4d0187e60fc406d460983a2182267bc2e705ca0c8415e4be99cfa39b45f48e8a9733020c05f80c917311d268d7874899bb149c2a54c0583be10525e2cc0517892f6619b8bd903be134228cc0c101a61462601c537085d2ee68148e8b04b2416a191c2e505ce0c8c15e4bb59772300c95a8bb499b74bc44d342d585460b5257cc59b15f1322e86482b498ff072c1df4c7998f2417c77782c9201531e663c82c1059e3b9a63cced9058a400a638c5350df50bde17b82b498df030c97b4c6d81aa48e2632c1ff0575311e0e0811b02a530fe0e1818098630cc41734c1787924c6a608c33105c2104c607c3010579302e37c836e980b166c95b4c03a56a276a600c4f308d52ffe2b5897e97ef0eb44d24bf59cb2420423c908897d311dc73b4bd997b21b725f3c42117b92f962cd927e97c7047c37d4bdf826200ba5eec35506ae00ba5edc5750df52f66275851897af017c7564bc9860e09425bbcb7714612f1e2c989f8978b4afc62d4bc3978633d42ca8d109787166495e4bc19986439c6384bbd8a0e436a5ddc59525c12ee64f78ff714612ed61cc89a0976328c45d5ca07071a26ea5d4c38f0732268a3ddc5b51b2509de3dd827b04ee099471f4ba59b4626825d0c11702321bea16bc70105ad2e7e1a6834b1845) (q (ReplayFast.packedGroup 6 0x30cc33a8679112e0e843eb87c488ef03fc1bd80711d260ffc1ed8071128a3a6c206826915f60a2423b407180e23aac3cf93211d4135d61bd8e8e928f1fa41f3489b91363a523cfc0fb00e23aac95d83170f3e0c1c937479f9d1e1e7c79947e7a3fa440a3cfc3171aea3a741428e9b06f61f9a18bc0711d5603ec74b8f3304a60c5c753875d1e2a3a843cf911923ba3a6400d80311d2a18dc0fb84ff249e19042bd8de91d1e1e943ce821905823a6c1be89469e2b1d7474f807108ef11dc755431780e23aac3ae848d1d3d01c678a8ea100e20c5c74e51fd803646c278ac0fb1ea61dce00d9116862f1dcc74b83171e6501c603884eb1e2a3a92856cf871d2935d607d8d7523620c140de80fb00c60a2475592bb215a036c75084eb263e3a926bac305037a018c00a91fd05123aac8568ea1263e35d475251fd80320c1412591fd258b194c75551fd809a3a7c85684771d4142b603180fb037a4aec18292c48e971d2c0a7494780c6251c75592bb215a3a740de886b081647f4752931f264f13d475050ad8eba4ac44a38eab0c6e3a7c9938ea1215a44642b0801b0ed21e8c26a8f4518854c9e4a38eab26431d7491ac4771d3d42b64a38eab25623a5413880fd215a01dc3bc8285231a03cc74b51d98ea23a8a6dec09108d51f9e0d982ef07fa1f9c6e880e904ea47643f583e68fcf06cc07d875d23ba445c03b8e9f1d2a006c91a87e71b7948d612991cd240e42b407985611d2e1e8c1448ea523f7122475550ad8366053a6dec2ef264d1e7e27a80fb00c6021c47083031d3a036c6de82f5034606e47478e9107061e7c3bc87eb231a3e1c74a92b1264e3a6a3cfc90b0ac244641d3c01b249d0c5e07d91d71d2a094c7ab92070f861ea489e87a523e20a4474d83fd06f20bd40f983171d32021c18183a701ae06e40dd93210f3e3a421d3c303010e03ec03191fb1d4a3c5406d431781f6475c74a86611b32366c1609235062e0c541d380f11dd501c607d8063037a0c24038495b875a05b2136c1b300ba0e0c004875f2402481c00682428013001c004895a8357147c75241a580fe197475080610ca63aac06e80c70186031405f90ad1ba203fc07d92891d4a3a4c74d84db0d960bac160826d230e06ac75481a508f63a9a856c65d21594cf626d933b8cba3a8299cc56b26612f8e0aa811d17c509660fa82f104b208f293dc0dd01fa37440808e9324f63a5c062933b1d424ce4128533b81fa3744082847f1d494ce601680c708d549ee0d382f11fb545b617582c1244649ec91a50ad9d42194c3d9c4851d551e7e4858e8e8d4f15f4754441b80d2106a302cfdb1d2d170632d86fa88370eec2e084f303961e7c20d8ea30b8642b40c086a722d9106e1dd84f303961e7c06e830100ba020426c8765101218147538fbb0aee3a7c3d984690836128c01693378d2e0af2302c0dd00ba136404092a10f2e18140ec83fb068d4cd6006823ca513018c07e80daa3ab06a417787f485e701fc179875e8ee30bb41788e9b25123a6203cc06109b20204077847308f604b474f8ea71d5201e474d932d034a1d7c90391d4834b068c0d381a51d1e3a442bc8770a6631ca475451d589b202048a88e9523aa4cc475051d58ede190432a91d4a663454474a9331266724f42398e9ea663094c1448e971eae4cbe3948e9ca65b0ba417582ed1d323a5c102828922f504b698f8e930c0606ac04084731d3e11f475580791d36013407784db00c201d48a8825305123a5474b81f305da250c950845902593c5606384731e2a3a7a995c40703b14ca61608e98a3cf3edc8f3506d89c641b4754532787fa0f9a3b9c0fb060e194c1448772a64b251c74d53238bae169a990c0fb00c636f406d8e8f037e479a98fc47f08e637443ae8e9ea63743fc7484def80fe37ba836c4df09b63a8c752808920d949e693c8e8ea63309ac74a53178636101c7495315a202374294ad2950b094c4e9898e6d08fe42f2989c47308f23a0a65fc71f197d49b6936930f8b32166c523530d80aa04f2537c52f14dd4c2619692a6a60b34242cb8ceca60715cc37d52f7a5ee093a97cc0e703a54bde78d829ca5e72dcc5bc859717054bb632e8830997f1c843918cbe872b0e5452052e98f663cea7a2d2e91e8a130475252e9898612f475152e7803611aa0bac1751f2d40de1e990369c9b39347fe827b1c59393613782711c994b961e181c307794b8e4f992e193fa07444c352df9362269c0e8898082f304840bc52dd81fa3c5295fc47f08e639c272ec3c7069e0f7472e4233a5ae08cc95f51718dfa45c278ec5250b1a152272bc083010e395a6ddcdbb1e394aee95d867911994b5e041808705c908ce00a8025046608c282ec3c720b9117e22f8e7e889b190c226816aa59b47fc87352bf8106021c17141678cc212140b345bb8a5616ea78cc1891d8d36866d08f18a1f702fc88b4891819603240b583f88c6f3a5431b8e9e8ffb02fc87d459d8a5e16742c1410f835a043c2b588910ffa44f40a552bda50640c280dd1ff2035190e04380850c851fee44887fb12194aee7d688d8a56f14d42e252b5805a00ac1ae52a784460b82848c67521214a961ec873ea53319e468b52918e0a27a2947c3fb1fe14a3630181ab03b149fe35689eaa4df13d46de50319e5a05aa453d0311341132626488a70c7d49ae2a18a6ca32b) (ReplayFast.packedGroup 6 0x3ce0378eab02963a5c0d180d701860bd40798e8f038207240dd8e911d523a4c03e80e703563a6c36d83ff0cae1e440ec85ff0a3d195e0a58e9700be068c46d87f51d46138c75084b388523d4a0d5c0f31d1e06ec74980e700de3aac0a58e970346035c061825f080206ac0ec85ff121d06ae0798e8f03763a4c07381c11d2201f40e48ea902963a5c17a805f03461e443cb87f51e42138c32081ab1d4103ce0a58e9707060bd40d180f31f7e3a4c0738fda81e7052c74b8779231a098c0a58e97070601bc75581a301aa36a4079910701d23a54122ce991d36081e16d81ea80df052c74b8267040e039c74981bb037206f47478e911d3a0e0c7df806f0ef244f4002918d0e9a479c3208240846b1b6428f4207a1fe12cc751808102963a5c13382071d5209140d180d7019e032424c8ea70f3e124492e806d1d3e3a54018800523c6108488585730c82195c37d8235128649dc1788e9b10523a623cfc08102963a5c3a392032382226474e81c703863a3c98e8e90896712cc2488e9e8997082c15e44b3899631bc2e78444848b052c74b826701ae030c05882071d52138c2708ea11d4610a424887511d3e132c63784b30a35081e0a58e97034607240e58e8f1b523a720d5c4e123b1052e10381a3035647041228e9b050e0a147558dd102962fdc8fe8e9d1d521d343cb87bb1d26039c1ff81d90f3e17fc75286d90fb3035c061851e8f7706ec6ba8fbe848b09143d0c0ed01d20c7674980711ba1052e0d591c10346071c0e1831d1d1e1e4c750814b12fe1e82122c245080e0ff474981bd1d3909160d591c1040e068c12287c30f8a480c3cb91fd1ba201c41448e931d5607643ec87bb1d411f662ff80711d260c2c0d180d701860c7474e840d11663aa430187d91d4a24b6364851e916707240e28e8f0f2607923ecc06109c622cc49647bb8cba035c06a8251005a11aa122c30b040e1f6412287bb1d42389474a829d0caa1d6c74c82eb24c938960fe87a08f7709146e881ab2382081c3ec831d1d3a0bbc18a87bb05061eca3ddc30b040e3a5414e82c11d32194c3ad42458356470410387d901aa01c41408e931d2a091474c82050eea3a84030831d1d3a49cc15f82b70d4a3a8c04084df23a90c760d181c70386072c74787931c4a3aa20d5c2070fb2068c3a387910f7e47f46e88071050a0a047498e9b1d2a101c07681d90bfe06ac3ad8e99048b0bac1608fd883571f6410382891d560a1474d80711d26101c07680d50c82091432e8ea10356225c18e90f51d3a0afc74c81c70386072c15b86a51d1e3a4475486971d4615ac3dd41ab81ae030c36486cb035547f610391fd1d560a1c1418e9b1d2a03a48b751fd840e1f648fe8e9b04fe3a5401b91e7090a4cea8fec0d501d245bc2428e951d42197478d51e780da03ac24884851d4a3a7c8858ea09f7f06ec0dc931b1d1d24f62378ea0840f081c1e2cfbf1ba1081e1e2820703763a4c073805b03923aa40e08e91038e3a743ec81a30186035403687470e9e480c905873d049243bc0f881fd1d323a547c882f3054a3a6c26e82bf06821b6475243c581aa00dc74a81fd0491081e3ec893d018600648d8820723ce3a3a103c7d9127a3a4c0de8e9d03723a443ec8207040a0f1474c51e79ba21f64073893d03fa081474a8e99006e01b43a3874f23821cf49568e9d23ce3e448fe52ad8346070c4bf879302954a769928eaa8fb31f641298fbf818601da3ecc0d51ba23efc755929d1b2a1f6294ed2c51f7f09ec6e8493d81aa092c3298eab1f7e3a84061893d251b12146e84bf78392072c0df8e8f23ce3a4a49eceab236224f4025863713650f161e28bf6a3fb3aac8fe8e9a91d73aa44758ea2a4f71d1c8e081e4a4df0dec74e51fd8186194c7b38db305c9479e6e8827b1d3a0dec6e880e703463e3c74a8037244201b47488747038a4704754814f0ac215ac9768ea0a2f7374474e840105de039c7c78e9524460b0474c877521ff12147504f8f839a3a747c98e9b081a10041bd89f29e2b478c74f4afba36237424bfc2051d3207f474a8025003e25fc32e81a523ce3a824bfc561005a11b499c8ea0928f0bac74d81a524f525160e3815484e303f414291b11d56013402586371d2a0a1413889b28fb309bc74a479f81d64a32201c47f1d410f8e27a83a1a2120d8e2458e9e810b0c1c27a86c680f301c474980ef00c6021432086451d5601e4751836301fa3a6c17684071f0e1e7c3d4436389e202241848fb701b63aa40e1856b1d2201f494e897f1d320bb47c78e9a810b07cc0388e93034e018c11f87a9227a1e7c0a79191080e15ac3c98e9b1d52021407e8fb683a701c474981a700c20e8475284db01de11dc74b81d304a609c41348eab1d3603f417c91b1003245ea0e9c06100e23a4c0d384db01de11dc74b837b07fe1e7c4a28779239a1fac3ec879505e60e6c0e98e9906c608141f1807d25420bbc74d828520f50f8e0c8878923fe100c1f1494580e23a4c0d38061029e46442b580070f263aa49508085038a0bbc74d80fd25591e7e0388e9301de069c6cc8d9b227a1e5c3eb90ff03a60e6c1eb8f2688ef0dec0f9825705ea08ec3d49207227a1d7c003919087430dec0388e9307fe069c1d08e9703e6095c17a823b128e1ea21d0c0711d260f6c23b8e9f220a0a141448e9b081a3aac129837b07fe))) (q (ReplayFast.packedGroup 6 0x92a05ac02305d20074059802b002e00a493b82410056008c00e801724ee0e9405982e9021200a408f853d02463a3c25c8e911d460944320865d1d420efc3fd9330816702bc17481090056005c00e80230052013474b82f505da0bc474e8e9b1d320c7475280b32512374405a83a524ee0eec74881ab056e386422e8e950e521b1c75483c50a7a12e4751925d0e9224321e2c111080506ae74b82f51d3a4cc474b82f11d321a94751869705ea3a7405a83bb1d220e941768e9b004602cc00e886b1d260c7475280bb016e042401586030b6a24343c388090fda12942f3841d0ac2493c75040b59d2e0bb474d804d00460ba405982f51d3a007406d82f11d3200a43d8832f07f102ce74b84f11d4613d4750841d09ee3aa400e831d1d4a0bc474c82ed1d360bd474e80bb016e02d405982e9021200a435f82b7057a0b6c1d283bb1d2a3a440f985b5121a1e043c387350fda00dc2f48dd10c0606aa18ec04d09d61dc218bc6a30df509c6278826d8d4224ea12dc28704ab125c75542458052047408f82418cb209420f2c04d03ca3a741fc85eb0e323fc210cc1b32406017407782f31d321d1c00387f505ea0bbc74b8e9b0482374410c875a84830a146d9865304e108fe01b8e951b56086623f933a82bf017c0fb807f01de098c1bc815f220e3a44903889905e63aa40d98e8f02364904103c4951d4d01ce27a804d05fa4a2400a92bb00e63aaa0e4d2bb1d5503b617680ed034e07cc11e87a9231a20cc0e48ea909ba24243018def01023a6475186a50ed2452c2b085b10bcd07263b78fbb0ca247ec74f41c185fa484a03cc4e901fe01e475386110a3e1b54755806309d203fc02692bb00f23a9c30884570a3d01e607f84e900de3a840388e9300c601340e08eab2576036c0e48e9b01da1ca418383031d3a3a5c74c81a9080201e43228de90f52481c3cb87c303b243d42ff892c83a74a8c14a41c980c613a407f804d1d564aec82341c181fe13a4031804d03823a6c14887fd208d07063b18e9501fe13a40388e9301da0704882825305123a5c20387290daa3a7428f81a91eae17fc8b387a8838301bc75084751d3d01be037801b03823aac88084211d3e3a940e484871d4d0726328876e838301bc2108e9f0382122475241c180de03fc3b9406f980201bc0d1c65d1d2d01be600806f0ca23aaa037c1a300de3a9427980711d26013495d807903820ba417692891d350706600864109e611a42b0857d1d1e069c0a58e9d01de37bc2898e9908363a420d1c0711d2613cc234857d1d1e069c2b08c010c8202ec7a98eab00f20df43a5414b87063d6c120407984b6098474a92b11d3501be0388e9309e611a42be8e8f034e1584600864100c6013407f8f530e523aac74e92bb0706036c0a783030ef23a648c68904809b068c0a58e9700de3a9407782071ba201c4749804d1d5207240e581c51d1e3a74748879305ea0e0c03e91c70a02074a026c2071ba201bc75280ef00f23a840a58e970346035c06184dd23ba445c74a801b009a11ac74f86410912070412a929c840f01bc75280791d42035c24584971d3e1f1c75541d387fe43da0e0c06f1d4a03bc03c8ea102963a5c06b808100fa02cc7518e91085207040e18e8f1d3a09b42b0846881df03ac077831c835701c4749407980f23a3c073c1c703921caa03cc06f1d4a136c0a58e970346039c74980ef00f215ac75481cb038a3a74748879305ea0e0c03e91c680f301bc75280e71d2603bc26d81ab1d3a070c748851302963a5c1768e9b03563a740378ea509b611fc6e8814b1d2e4ac474a825706fa01e20d5c06f1d4a039c74984db01de11fc6e8814b1d2e030c17a826d0c8a3aac8eb814983a63a52073c06f1d4a136c0a58e97062e06e40df81bd1ba23a447548e9d01d615ac44a406f82963a5c0738eab04ca081c0a48e9b01ce3aac0378dd102963a5c06192b11d2a3d5c0f98e9d038e3a3c1be81ab047d081e0378dd100e23a4c0a58e9703461ea489e87e9040e3a3c98e837d1d22070c74e82f524a106ae3b981aa840f052c74b81c71d3a0bd40e08e9100de37440a48e9b25623a540f987a90fd21e943ce80e71d5601c474981a301860354954911706f20ffc9188637003200c41f08e9923ca08620d5c6410c8a440c7504149829601bc6e880e70356052418582948357030c8ee414980de0f12073c06f1ba201c4749814b1d2e052474d82ed01da039a0a4c0d701861b6c28f80f38ba244fa073c14b1d2e0524754820701e601f40038e910382070c7478e9d01ce0e0c0d54149829207247474149838a3a440e58e9d02963a5c1c181490357467c0d5420789c6091475041ab82963a5c0378dd10ec642b2079c06f1ba21d8c74a814b1d2e017c0d192a1228e44f48c681ab01e63a3a0d5c14b1d2e071c74e83791f0d03ce0378dd10ec63a540a58e9700be068c0738793038611dc74e40e782963a5c0d184fa80df052c74b80f31d3a071c0e18e8f1d2201bc89e931c80df01bc75580f31d3a072c75481c3037a3a4c07381ab1d420914748807d02963a5c02f81a30e9a497474a82072541091627084b31d45081e0a58e9701aa0bc41768244835703cc74e81c31d2201f40de8e9301ce072c75481c71d1e1e4c0378eab02963a5c0d180d509c615ac7148bd717fe44f474d82f10e9a3a6492e82071d29) (q (ReplayFast.packedGroup 6 0x1f40048ea10166042499c920080d702ac3d0811f1d2e010474781ad00fa0024750805d016600a4026816d2476451c44a81a302ca46bc40387eb0ac215ac2b18e99074a3aa4753806b057a1a5c3528ea3083a12942d885fd0c260f9c2008e9282db002475080411d1e0074011804d09ae136c06d8ea501fe1eac6e88ebb1d2502ae3d0811f1d2e010474781ad00123a8405981090056036418483031d3a3a641c183ad0156068c0b684df0b623a8c36084b88383037407787a11d4a070474d423b89d2069630885fc823f047c0148bc8823f08ec752811f060a0024750801d0046013432984eb1d56069406d423b80123a8432981fb88fa3aaa08fc11f258905960048ea100823a3c03e81ad021202cc90085631d4e15ac754805d228e1fac91d91af03f60f840b28e9307f6060c96941a380123a840208e8f00fa06b408480b32402158c753856b1d5201748a387eb247646bc84783ad2256060c0fd83fb25a63a4a08fce9d00123a840208e8f003a008c0268307023e135c26d80db1d4a1eac08280ff1d2645ec74d411f80820c1c0d58e8f035a01f402e80b302124a8489e811b2321002608f81a300823a3c1be800882a3098c74b411f805611ac00480411d1e00a406c825106fa3a5a004c00909e63aa40208e8f09ae06d42738ea501de042405984ed1d4602048e34009802e0024752931504763a6c01584690ac211ac0208e8f0212047c2bb8ea9036a054489e87a10c8202cc8c981a2823f08ec74d87a1005611ac320846901663a9c08f913d23263a5c32a84991d5508ee0048ea5003a008c026814d820a0702004c02b08d2002475485771d4e01bc24a8dd0801303bc015846b0c8211a429c856100823a3c0598109036a1374900807d00123a4474b81210b81047e0208e8f021215840a6411b808235d2055c7850fd649143c0920703ee0e0c152823b061a44aa020c0b3021200ac08d811d023e3a4403e804101560bf41848303060e3a6c74e8e991d2e1e841d6805f054e09b475085011d5209c4751890d09c246b2136c04105fa3a6c1838e9704ba0c2474e83031d323cbc02083071d2e017c08d8e9106123a741818e99075a07dc17e8e9b0f4202ac06c807d0166042401587a5240e47c48d7875f055a05b426f869704d90a9e02083071d2e0c0c74c81f705fa3a6c3d083091d3a036408d8e91023e0474059864102223bdc7508eab04c20b7491e823c84db16c425c8ea2848b094c12f8afa835f4a8c75240ab8082031408d8e91003a008c0d881af1d523edc74e40418156008c00e804d0702036c06e80411d3a091474b805f02363a4403e811f023a02cc084802b00521ca437d8ea9036209b475184e111b616d495087650f7e46f44198809121a17b41d28561054e0af474c8def0c821b1c1fc86c907f6457c18d8e9a854f1a5c31584a508da107475040ab80460e041228e97023e047401582a71d5602ac89d8ea08157008c1228e9707020a9c75583851d32047408f8ef7005600a418b80aa870b00ac08d811d023e0e04011801d009a036c1228e97054e3aac77b847701ba010474e805f1d2201f405981090df61ca475481b125421d948de883310120e141368ea2870b06c46cc8d9b083a16d448684a507560ebc34c85650bd90e060208e9d0046031c27a8ea1017a13dc278812d9d4a3aa40968ea2816b098c6e8406b89ae042401484f509ee13c47508ea91d4616d4486841d016901061228e9700be046c748807d023a02cc084802907b606bc0d5841b237a010426b84f509ee13c43b28ea11d523a8c40485b5121a10741d683c50949010620d91bd0356046c74883db048a3a5c08f811d004600a4020864102223bdc7508eab054e0b740358e9885bb06bc0598109005607dc1d68def1bd205b426f87a50b623a8c8f884b90d2e0ab2153c04d04c2099c74d92891ba101ae35c82dc8083008c00e804d01b6106c8de81ab02363a440d783db048a3a5c08f811d021200ac01484770a26010475184fb05ba44a474c85b112b5010601581ab02363a4403e80b3035e091474b805f023a047c011801d009a036c23b9147248a106c3f491bd07b604240148d9900820b7474c81f7075a01ac15382a50df605b41ec8385070218847b0404180be1a5c37d86a30081144e0d5811b1d22091474b802b023a047c011801d009a036c23b841b237a0f6c08480291d52144c751890d075a3a6418b82dc8a273a4449d84fb80be1a5c352804180823a6223bc4fb08ee3aa2138c2710df513ee2808ea109b63a9427d84df1d4513ee27d85150d5a4b42280c57d08d9106e0d5811b1d2206bc1228e9700be01f408f811d016600ac95084771d52106c26d84d91d423a8c2be811121b5106e015811d023e046c74881af00fa02cc1228e9700be06ac9508023003a013426b80db08ee3aa43e287a907b600a475287ab253603fc7498e9b1ba2100412f831b0d92106c75084df1d4613ec3208de91d321a9416e44fb8d8e12ce35086fa88ef138c750841b822213fa0d5c01d004601340d543c58d2e3a6416ec3bf057906ae06e80ef01b613ac75240b5894a0e9499b40b385d202d401482dd0165069675280ff251902d605982e9005202d4128412d88fe04b46e840b58d8602cc174801d004600a402680db016a0af474c82eb1d3606ac0d283399f263a520d5c6c70672) (ReplayFast.packedGroup 6 0x3a6c0388eab00ba37440a5cf5906c503be07f8ea51d3602f4034805f00ba374402680ee829303fc7528e9b017a01a402f80711d5601746e8804d051a0a1c74a8e9701df03bc3a391b304b23a6427a928481df01746e880ef24b903fe07f8e9a817b02f475040b580ba02d207fc071016501e627a8078817b01c405980fe80bf01746e88071017a02cc02f8ea4817b02f4752805d1ba219040a483a11d41052605e80ff9d4a03b602e847f1ba102f60388eab0db602aa03cc06901b6009c235407180e201a402e90ff1ba101d6104824a80e34aec02682fd01b6013495d814d1d4a018602e8dd100bf13d4201405d80be3a84030805d1d5601c403a8ea480e303b402fc07100ba3aac02f80ff1d4a13d403c846a80e71a9c747407180ba3aac0398e9b00be03fc75292bb00c60024320865d1d2e0bb413080710f86481c11e81f103e63a54025802f00f310842448e9e80e301cc74d805d1d56197474b826105da017c07f8ea50d96070202fc0731d3613d4030805d1d564aec0388e9300c6013406d82e9060e0c0c1848e971d323a7413081f700be190411e92070f863e4444d405f80e23a4c1848e9d03520c0c74c807f00e63a6c02e8eab060e3a5c130805f05d21e8403080791d4a1b2c44b87c30f7e481c3fa910709b213741c18ea31d523a3c214850080f303fc3f34075a20a48d2037c5cd0301018602e8eab257601340308e9b00c6053403981ab1d49018602e8eab2576018c0378ea501fe013403084e701b60c2c1838079052901860378ea501fe1e84129805d1d564aec0388e9300c600240268ea100ea018427580db060e0c0c1848e971d323a7403f81f71bd210040d489430f52137c27187971d463aa40eb81831d8648c4748407980de06ba030c5ff00c101d607f805d1d564aec031804d0c8a3a5c183921280c33a8403a8e8f00de3a9407f825300ba3aac95d8063009a01e4030807f01023a6475184e51f8501e6271807880c301c474980bd1d3a0bbc03080ff0f4247543df81c10d92495205ec0ff00ba3aac95d80bc80eb1e8418580711d26101c03a8e9d081a052c140814882973a741bd80711d26069c129805d1d563a5c322891f1e9e11540a5407580de3a94185805d03a6013403180ff00ba3aac95d8305242501be12980711d2601d474b8407025a3a3c0d3806f01db03b4750406f80ba3aac36587a100e23a4c03781d90f321cf487a87751d3101be0388e930c0601ba076c05d03f501d602e8eab0012013403a8e8f08fa3a8449f80ec83831e84038931680eb01747558075035711f4750407580e23a4c0d382ed00be017475586cb0f42094c03a81ab1d4e15a426c84dd11d506ae02e84931d5501be0378ea880eb0174755807501db124c753407581023a8c21480711d26017475592bb00c600243b487510ae6190478780ed1d2901760388e93025a3a3c02e81a703823a94077807504a60a44144828f1d363a5c74a932d080e0df47c387a9240e463489e87970f8646440d5831b000e140c8a3407583923a847a9801b00e907260e093331d49070633080b283571e84995407980f23aa2020c4f5035601340e080410391086e3b78206838301340d5927c835b09ec1378eab1d2a194c6d541ab820a3a9412d8fa883473a3c0d9927882db442c74f41658ca21a32091ce9910f63a4208dc1030daa13ac96140b381663a6c27c8eab02361eac74980ff1ba213ac36a81231d2e05940968e8e82cb0df4439412d801201340a941239d3609d47498407018a1e843298d950d8e1a5c3ad85e4823f10847a9411b8daa13ac05540b39d5602c636a84eb020a02ae28d85d10a3d010614388f88017374405880b901760104035804d00160bf494d406b8012009400a802701124aec7518eab09be3a8432889388083019c302400b9d26374474d800b1d2e1ca474e84011ba202c405d917b1f1e3aac74a865324461d6c994400b816202e405d8fda801300ac0048ea100d63a4409081230016135c27184df1d523a8c2e184b30971002e0058ea900821e8405582fd1d3501060208e8f00163aa408d80411d1e04b474b837d00823a3c059810902ca047c8e3416582ca01fc1818e9882cb0bf474d80c5025a3a5c0208e8f00ba02cc00b875f240e0c0c74c8245220d04b6183806b1d22048c09080290481046e0d9932e81570074011804d01ba03bc06d84e91d49002e0358e91001600a40558e97060a094409181210cb1002e00e8023009a070474e80091d4204240208e8f023641943bd87ff239a02ac74b81b50ad60174059802924020bcc0058e9908c20bfc3208250815702ac74d82fd025a047e0358e91005600a403f80811d32047c751412d81563a6c17e81ab00823a3c0da80091d4215ac05981090f0502ae0208e8f036a0024750856b016604243d080ab1ba201c47498783005201fc0408e991d4604b43529052825b01ac74880091d4201047478109074a0eec74e838320ca4b3c10d40ab8f4202aa08fc4f10d4a0af40bb84b88157010474780b3036a3f6a035c06b023e3a5c0208e8f035a02cc011804d05fa06ac05592891fb63742055c0091d4213c427b84eb025901ae0208e8f023e3a5c1be8e9b0156047c74b80091d420104747801d004601340358e9d02ca135c26d906d01b61eac6e888731d25059674d806b1d3a1e840208e8f035a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4232038c07b05d60b148c3406f8cc6188c2dc406b820a444a030c2a320f101761948414809b0f44783404185621aa2006c22902720dc2005c1b9191617ac08a819480130db41b98117009e067c05185d50279001e1848862800b001483082c92019001616782c52009000e26a85cb229500060968e8f00c249bc0058e97000e04b4747805d1ba2000402080dd018a002402680031f263a5401b894700da3a643a390ef2382003414383350f260792001c05d1ba20014001804080c301746e8800500820184001ce9b020e000c0388ea080c3002c74b8001025a3a3c02080611d32251c19c406180c23a740058e97000e04b4747805d1ba2010406e8009009a08140068e91244200c401b8e9504fe0b6c115406180820414752800b1d2e001c0968e8f00ba374400080bb016e037411f806d0e8e086456b400b8002002402682f505e23a7474c800b1d2200361dd806f10f5002e0968e8f06fa00041788e990082030418e8ea505da3a6c003805d1ba203749108039006e3a7c74a8f5904a9001e02e8dd102a2000402e8dd100c23a7417781ad1d35001602087ab00ba37440808e9b0806000e00082eb1d320bb43ba8e96800304b4747804101ba01746e8800101720014001806b0f55001603c8e9b00ba374412f80051d2d000e000805d00f2010408380071d463a4c0058ea1025a3a3c6e8800d1d2e000c3a391c123661da43a885610c824cd443c4007825a3a3c02e84e1000d000e749800d1d2e04b4747805d1ba201e402081071d3600040058ea101ba01b403980031d3e442c04786410ac2464c89e8878801b00040058ea1001a389474a400d80ba374403c8e9b00820374062804d22de1d1c3a7920b0e7a01fc74c8f91001a3a7203fc00100161dd4750400580f23a6c000805d1ba2001498c4079800202e40968e8f0082037402e8dd1020a3a94035c60500163a8402e8dd109ba3aa432e821a801704b4747804100ba136c2718ea50f56001e0058ea8800b07f402080c500ba3744129824b000a3a6c13c92c4800b0104082933d1d49000600380011d2e0014030c2530082031402e8dd1049e460474a826b04e63a6c75581050caa100c752400581660012006c1f522d9001600380011d2e001402080dd00ba374402d9185006200e401b80bd1d3d0016004804d00fe020403e8e991d463a441dd85bf0301000605a8007025a3a3c02080dd00ba374402d8d991b36003474d806107f600043a3874d0e9e01ac3cb873d1d260c540d392f90fea0f6403e8f26800302d402080dd00ba3744036807900020012035d1b3238204b4747804100ba374400481df014a4c740914061800e04b4747806b00c20012059c12d1d1e06d47548729000d01e6020812d1d1e069c74987ab036a3aa402e8dd109163a7c98f84951d423eec7534005801a3a6c05a812d1d1e010406e80c700ba374402d875f230a2f5c90380050ac208f422c8641127901ae03f807d1d320d1c748400d825a3a3c02080dd00ba37440808e93034e3f6a003c12d1d1e010406e80c700ba374402d8e9d036601ac74d81051d4a001c74b83831b52099c0688eab001a3a52003c12d1d1e01746e8804100d63a6c0808e931d3a03747c98e95006e01e454b806d000e49ea03cc05d035a3742035c05d1ba201ac135825f00f23a540fe8e9680d7010406e805d1ba204b47478e9d036601ac6d48e9680d704b47478e9d036601746e8805b0082037403587f50e8e01cc74f80b3006200dc05ece9503fa010406280c1017e01746e88009049200bc21082830f663a82059c12d1d1e3a740d9805d1ba2016c02080dd00d64612039c05d1ba200e4039406b9d3a04b4747807f0002001c74c806b1d2a07fc03c927b00e501e602080c500ba3744129825f04923a5a039c04101ba01740368dd080d73a7402e8dd1000e04b474781b3008203741bd9191233645ba006c06b0ebe471c903800d0916090c74f847f0c824424750406b80820414752805d1ba201fc0a58e9880bf16442cb8ce68083002402680791d42010403584f31d5206d4747805f02a901ae02f80b31d4a01e4750805d1ba2122c78a405f80be3a74020806b00c23a3a035c0b31d4a01e4750805d1ba215ec103405f808201e475081b3036e01ca020c0411d32021c03c8ea100d201347e18079264d01060598ea500d601e4750804100be3a5c176805d1ba2097c3d08def0c820f8a059c06b00f23a84034804100be3a5c176805d1ba2097c3d0804d09ce02cc95d80db06063a6405e8def0c8212440b640bd80f23a8403484e7009a02cc95d80db06123a740d981b703523a3c7548e930a1a1acc3be406b817a3aa4020805f1d2e0bb43d0805d1ba2097c09681a31d3a01e4750806900d63eda05ec04100be3a5c17687a100ba374412f812d03463a7403c8ea100d2013426e84e11d4a3a8c18491ce80f303b4752805d1ba201c624280b280c306d4998405f860e017c75280670166013495d921280bf019c026805f1d564aec03080da80bf017c0768ea080bf19540268078808301746e88e9b00e23aac05e805f1d2e0be432a804080bf01746e882631d3602f4034804d035e017c7518089208d017e0778e9503563a6474d805f035e052407f8ea5017a01a40388eab00ba374402684d902be3a7417d80db0ca223d20d7ce9b09ea02f20d5c0ff1d4a) (ReplayFast.packedGroup 6 0x164c45f40cf83c2173c0f0869b019e03042eb90728e9f1754224474b91560e2c45441e18e9e1a6c00e80130e96078409e474f8e9601a4031874f0eab258c03f474f8d3607843a788fd12c61d1a3a7c69b00d201941b784150df24a542d5474b80d2018c4b187498b5e01fa3a3c06900c6259c7a18f3b08f237ca396c72d11ad081629282048caf195c38b473d84de098c7fd473580d201944be472d872222aa34cc2750d311ac623c8fe88d0b468c495401f80d2019c010801311d21ac42e884491142232c45b843b003e1a14396401f8d36019c0318013003e09dc41180ec8e5b253c4aa903c8d9714944164265887a188c13246b18d36030403383370d1624921dec353077910261e384088d5f188c76f46a786a605b2352c70122b51a6e34d88b1207e235a351ce7f02c2406c3c4469b91561c6434d868b11a6232c38d87190d361a24034806700ca008400986a311d2168c4a7844b117610f44b846a391621c6434d8689070e198406788c70a52142c2ee816d0d9a219442488cf11524784408469b91622584455469984ba391a341c25d1c5d1a0631186630c7119c637f90868cbf0fbc941880a8caf1c1c38489228c8f10ec26446458876023428284c88c6f18dc338867b1b0918de594866716550dee1bd8e872016433a308c059039d181637b86f925f6197a301c6a90606460a180c3010789180633080b30b8117b61ed820686f73d941bd8e7a8bd307cc5ea872a87c30f5c1f0418982a6239a0c2c1850312061c79441858002061476845e7a01e0b822f2cd871b1219d46c845c381f6105216ac7bd05a917062e086790d021a0c59345c19eda467459745bfa5621f8c20a43e1a00604a41f0428185024852260cf01218a130485845bd8942485a18ec6ff0e02355203ec07d063916e62958ce88a7b1bec29dc53d0a7600ba2dacc8d1a3e0f7466b441b8dea106a0dbc907036e3ad42618f8c8b6341c406c84e28afb1c848f6405389a6014a2b8c4f1008115ae21d92fc8ad31d6c1494565a45238440d38df88ac70ac4171451384460dca286c1770a7a0492281c0871f8914060e183b902f113f6691843d1a6913ee8008ed7058a40221dec3ef077913de1e48a8a89e70e2c4ef44ed933604a44f6410d93ee281c2c689f8807700ec07182c5021906ee0e381bb082231b2086c10d03121d52274cd0d0e5513960d085cd187d138e082851e89c3103c6b6841489bf10fc4308f5c843714ac0b0821a89bb199c3118fa089b710f419c44d79e063c2225cc7210e462f32259c1610811053e3ee87df10361e344178f09029e180496344a58a4e1d0a242d2c710721822241c1bd24590ba633c82e888fb00548c744778a1640da23acacf0b2e2b32230c4f10961117e0de816c828700ac00d814288ab0874112802e8883037c77f441d949e267409489ee883704941d4440987ba44520c5cf2b10761c0421c85050b2a0704305818b113d100e6518597194d100638d839487cf0a1c80782de87c729c451781d113350f867818368878b1be426543bb97a60f241eb8ac6875b166c5df43ab823a25121d2c6f90417082c82943a195822a9456083cd179d0e16090817e8707438c24d425b8206096a0a7c3d7029d0e061c481fa86f711f495f43638c86202a03dc10500f5021632e8084850b0a14872419986620b82096c19902590d1e3828d3286731c04437431d89c62ffa161c71f0585063e1e8818e862b0f5c8bf425584aa2d3a186cba917550c1e33c8b2485ff15c4220407f80fe4c4c241847b08ea39aa03fc07f05fe123c2438e7485ff42c424a8e6680ff01fc85942f5860a093a179d0f314590bbe391905c85d710fc2cb926085d31bf4449917710861b9447142dda1c64382164c81d055b1d0405b42a78c4641d433185bd1eb90a962858eea85130cd460242798e0a19948bb42739f4210ec9854271a2ee1c5c37488f284db1c0427e42678e02371a132c23920a109860b0884a84bf188c412425b89d6001a12cc6ff0cce188c8988fa0847316f431c423587b2224a0dac6230cce191a03fc07f2195053e094818c80f713ac11a400f81be00cc036874723821fe403d805b036a138c714856b230a003c0a7823908c109562c98a4284972eec81c8a46848b4ad404842438b06044c2bf4241869a0f241b4423f8e364904395423d852608ae18282508437128434f869a8433058488a4207a4721caa102c723069e21c20fec22d247e08c2077c15d0d5103b607780ec83f70e344ed41f7834e45620f9c57902b107c62c785df22e50796680922d08ad075e3298c2a83a7074c54683c71515074e1e883cb157507260348be683831c0439641b99cd612fc73441b7920e3dfa0d6c1a3035a2c520d9c09108d106be00c8029027906b621c8b0c835704d409883a88353015c16841a3887a2c320cac5cb097213520b6d2050e55057e44986e90c71054608c8fc682970f3422f4149822a05ea096c0f50247013c0514117812211b207fc3dd21ce1f6c20440ef84ca3932068cf6901a219e43378d8281a33da40688d8a81db393413182571c7503467b48920817b00b418182b48177165c8bb40b98052005c11740b78a121b3205ac225243502ce19886dc814b1ac4357408f9dda187a040c70913f500160028ef11db60b04774407fa626122c73b40798c624baa039cd9d1b3e)) (q (ReplayFast.packedGroup 6 0xf645bd489d913a0f1c1e88b6c913b2e041e58c9e8f7f1c443df8bc491371c8c38f8cd2913304fc000489787b20f5454e4895871e28a2447c3c707a22d9a43dd21d053921e62cc8a4890e72e8409e48718842494a437c0f905c521ae391871f1939218e2cc8a4c90972fbc4f584a1180d017e02f8cf90b1a33aa41ec99703a229b241cd18b05c502ce059825b2025143e28a850f01b520de8ae8ba0906b0f441e98a9090672dec1e58c98905f2df41e58c9a90530f5c82648258b22295a242c161090920262cd8a6a83a7074c40483cd07b22d723fec02d003608ba337c7fd0cf219bc53a43df8e460f7a411c52f0b0907e62e681f9256d202e1e88b648fd704e43f547bd85c21ef4171480987a6074a3ffc13307511ff635987ec8ff70c6426847ed8cf21fb23fcc11502fd1fd6538859114b51fb633e8a788fd704cc01743df8e3e33220d5c5eb06a60db410f82271aba05443f583df035618ac09987da8fd7054437d47c78f8e454a3f4c2d30fcf14dc1ef47df83c61f7619a84148fb70d4c1b6822722a617ac3e3c11502791f1609385128f7f0e3c5e146bb8d761af406d450387de1ab47da85032236071421991628f7b0144118407383a2023403947bb8dfe3b8a3dac09122751ece2fe816c8d3f20dc78243bd82c214ac1de418f82c2063a1dec69f1e0905d619e82de801705d41de800a8f5f14bc1ef4785863e0cac06d416f82de1e12274c5f901b5130e20584e8803b007425ec931097a130c6ef47ab87920b323d4c8910f05060661f922d03011e9636181b8889343e422447999db21e640b647a1838e16123a9c2990ea60a523cfc29925ba0a523ced2b503651e6606b86c68f2f06bc1b841e58d6a07922f7c3ef2506104c92b81db08ad140e9318fb482eb0fbc0058d0324ea05d419a81e6877b17bc7da400b87de3e5c1de83531a0649d46c98325001503de07b80a68027004c2814793802634b229ec0130a7914ee009853a8837004c20d44e9802613a222ac01308a9096e009825a840f004c10347918026202a077c01301dd054600981508753004c1d443df80260f7a0d5c0130355029600980a483cb004c0f247898026473a0a6c0130299001e00980068f0f004c8d2436380260d8a3c2c0131dcd1e0e0098d008f03004c6b644578026115a1f5c01307d51df60098bdc8ef7004c8dc42d380260b4a3bcc01311c11dd6009883488bb004c22e433d80260cf23b9c01322bd036e00980da805f004c0174771802643aa3b2c85510491d8e1a983f718fe1caa3afc09d05c91d562e389188bdb004c1a485ed0c291d2e8a685c4855b1c5c15688848e8f223c39ec4070e5d1cde13a8e408e6b10fc31a872d90ca02da34dc43f05d61b943738f470c711a168fc902c8b7b1acc34842d585aa3b4a04fc09f05c915563a085550d9d0b5616a8850875f18942508527087e16f48a78339103a0ebc86a465f8026081c1f98d2d1dce3012294cfad0989148e111832906e60a748ed8414898b128421f8736805300a426244e1838e05b20f0c1df0bb506e60098d2d066a13820aec3c70ce1010615892250081034e0948742819f083c093862881831bec034c01302b9019e009891a80cb004c10f82d30c6214f2031c0130cbd00862fa8580803f004c09a8bde803b06e46ed40138026033c00f8021003a0dcc38d85a30ba63d0200ec021019e23a4010801d0c1a1d2a00ec021019e007c0338063003a004c38d85a3028222a445f88bb12c6019403488a10e7a37d41b38e3880d3033c00f869b00d2019c03182931f5e0ca44a788cb114a085480f40659152007c34d806900ce0194031892b05260ca446588a5042a3d8a010c0cf0042007c1b685290bba1cd438d85a70b92033c29488c7117e177c4614021819e1c64067801f01a60304033806500420074009892b0d16147c7ff895d0282112c3a388bb115222ac465843d06ce237200fc0cf003e078447488be83c31a1400f81e1041e033c03480650a5217743af86610eaa1cb42c287350a460dbc09387630f6a22ec2a4881d109a18fc46547638d0a007400f87550026033c29485dd0e5a1cd46d6836e8eab1d54067475f8e32033a3aac95d117d1a1600f88bf00d2033c03288e90a5217742c2853512ba1c643308013003a05044b180d3018224ac3428faf0a3e1d1c47e85d91152482446188cf11961ed41b2857c803f007c067874b0b46231c29485df0b92230a3a5c71b019d007e00f85610e5b2464067401f819e007c067869b0e36083c30c84150616234c45d88fb1195195e23c904083c3413c067c1e10bae195c2d780cf01a61a6c396833709c601a403187548caf174c0f0c8d70e5a1a6c4558709019e0ca4452889d07b20cdc46981e1041e232c84488bb0b3a173c463459d8b3642a20f0c72d0d36195c0f088ab0e12033c19b88d300d2019400e801306e60db409e87350b3a17748be88c68caf1d2c46b41e191ae07843af80cf0d361cb419b88d306161ebc32b475f819e1a6c396833711a619cc46545198dc61bac3a140cf819e1a6c28c861b08291466067875f0baa14623afc8c70e5a4a5c330869b019e13e406980c10ebe25d44a9851f0b2a134446481cd1d911d7e94b88c70cc21a6c27c80d30182147c2688687039a166c305883d110220ec40c88f10e2e25bc4a686e724191cb639688a083c3) (q (ReplayFast.packedGroup 6 0x233c39286fd07a20f1c8f58b63102f14947f58cfc901320245bf83cb193920261e883c716d50b2e161800d0596173c495479f87a20f4c4c142cb85861b84161800d0cde1e4441a879b185e0b2a3cdc3d107a60e3c54447918f222dfc1ec8ad48f230f441e98a94858700346ae875f0ba20b0a3afc7110b9e2ddc1e38a0d0b1a283a383c70714120f344c5470787a60f1c4c442c3801a35742e782c30ba6247a161c2c30bdb1c1c3848c2f078e307a161c66f0ba60b0c342876a8bcf32cc1e38cf085870b0c64783cd1595178e11183e885870f4c1e38abc848f091c18f8292801b0b0c111913700190f9e04d892887bf16bc88f4285809e01241f38292801b0b0c0068285013f088c04f42d985ce0b9418f82bc842f088c170900f042d0a162ea800d858600346c9828505b2179c32888d685b30a14388866f04aa0f7c49e42858586364c289800d04460fa409c8653042e0cac18f8123078a0b9210bcd9304460a4c90e911705b203141e2400d8586243c0064045825a1052006c00d0586088c022809f9cae144c6c983a5042e027c00d8f40842f0e943af877c808b0b0c11182850e22003415f835f04a6190433784451b2621ac37c83a50cb20cac18f85ed0bce235c233804524da166415588bd0bc507d621e843b14650116861902920f201140fa82170f3646cc6f4808520b5179e388866f0b0e16bc2e38cbf128d003616185230baa0032142c32d0bce4874173400d8586088c33786b3001a144c6c98139074a1d4c32c832b050a1b0c28d808506f50036161800d074a3f8423e86b30446205c289879f11e6156c21086c30cb20cac142851b10bd1966111887b05b1003600693068a671b0c3c945318df214cc29882d306e103ee34381e701f6196414d462f887a30f22f6c93d0b271c4447e4549887a10ec65142f38c5e2282161c6b30586152422680630b26218c44d866f0dfa45dc1798709024e32245ac8c290bda0dba2c9c549089a018c161889b0f4a19bc2c989010fea45da2c9c9430a930b0c45842f38dfa224c8bb881b0dce1c242a48c5885870bcc22687a507f620244ae8593121a19bc8bb8707169a317c1618c628b270bcc22687a512ba1e443378709129a45da179c80910f20bcc33785930b8e24f448d838f1a090bce5f2812b0cde1c442d6893d03d20bca43cc8090cde164c435893c8b27164c4fc838f14450f7e33787230dc61c7c1ef871720d632ca404c879089a1e443d2895d101221e44a1c44d040e0fcc36187910f520cd420a81cd0f4a25743ff85c906aa0d5c65f815311e6119441185dd0cde1bf48bb870922e2308c5a885ed18ed23ce3f582d306e521e6479894306a621e44a2496386a60b440d482270c512516337894f0e3e254c48d42f38e3e36dc1798542928723cc4a185c7197e19bc43c85d1128d21e63378b8f10f20b0c5c549438cde1c4493685af128a25344b191770dce1c244a188e112c3119446b49458cde1bf44a6889322ee210c384894513ee46d44b348f38a5e2584321835311de491c31688f292c3175c2e7895d0cde1bf44a689612516259a4b1d1770e1222b24b0c66f129a173c4ae86fd0e7e45dc432870912c625824b3cc77156a11dc61b49638d9a0b0c2858b5092c331cc5598477186525762cd854292b741e497a905a92ab00ec84d4953871e28b2404c66f0dfa253439f887f101245dc85486e70e12083c4a18373024e09b462b8b4b0bda307249ec93d22ed253e8bb86e70e12250a2dcc5b919cd117e22f872a929b1c8c38f8a1891fb2ddc1c7810c90d71c8c38f886b071e309a02fc05f071e23f2404c809128a1c5a4a3c6fd1126210c39f887f0e2e1b94384894513ee3d744fa49458e1227fa4a1c36d06de083c09390a904da314a3ffc93f06da0dbc37d82270ffd24fe37c85330a62019a49ec7070e1227e2498c329053924b62fc87828673149c19c492b8e222e241e88b76924b333c3328cca9247248c56183d916cd248e1e583cd1521247e48f8ac307a63262490c9cd0796285248fc3c7079a2b4248dc71f140516262c48a6a921f088c1948d5d1b260e9417048c391862a1c1e58a9c91fb243c47e8c50921f165c2c88c4c921b1c8c38f8c270f2230da484c673098d1bd61a58c2881cf1bd437b80e70249241e0e3872a920b1c243828c7c91fb163462e45e78bce0a5a10ec019043a3f9a47dd2f70535178e06d85e30bf61602447c6b5111d23e693a8d0313964a02417c82f07a20f1c5b448f79e263ae478c8f9c911f079406181df0ef520ce4478832917f1b9c3848705258222fc62248f5840e1ad41f987810ef522fe9088c7c913f1c1445f4835906a227c56848f38fd617aa475c8eb15260f4456948eb87a60f645be450d98ea165c62a435b86b61432473cd0b071e31d2182c337053a0a6c78d8305081d051628081c3028a0dba471c3cb192d23864698227043e007a46ec1bb0822072c2c248db887e0ce246bc6f906ae15fa469c36d06e604d43be401f8efa007c1b748cf919e0f441e38b46919f30641e58b48919723dc4fa48c786da0dbc05c930c85df0744177479786aa1e5a461c3d9079a2cca45fc7070e12318245dc38f145522de19885ee907320e417048b381ea0b8a458ca05071e28ba455d1111409059e0b38dbf1cce122473a48a9934e0e3c4d148a58efa22863f5836e913f) (ReplayFast.packedGroup 6 0x2a2c8a083fb04a60d7c5438faf151606bc5468055047a0c940ec91d081d70e8c3eb874d00da11040758f0108f23be20ecc3fb1f5e246454581af151a015411e828700362024236804f00620a143ed825306be0514205856503b125fe24584791f1115961d187d70e9a3cc4220899683b31e542ff83fb01c315941d187d1238225fc4e080e103b108f611e840e951b04f41ab811922c12a2e48c8373051a2a2630c841494af295c4ba4a878faa0e8a52bc74d0fae0e8a521c05700b20dca4edc5d1088900ee72c8e1b1ca200ec6f949cb9396122c24b8efc93973c2c2488ef89383374c6ec931d1ba9265e768847f1d9925fe6fd8e21263a38424bac2a108821ccc00049499cfa25220b1c10502c525c68ee911702720dca4b7ca730b1e29724b3c5d50a2d2576907921506e51d1606c80c722861d1209dcf9320f60db409d83729203190c1a985eb05e624024a9c4110e56103c08092d4928f1bdc21742f38dee18b4179415997aa056439546cb94ba1b2c53d494585462e6a4a1c4eb1255136e38f862509b524ae27190a5082924a6178807c92434b64369491f8dfe2d5a48dc2fd0d8d245e48b85950b16358248bcd451a9d244e21e90bb20a1243e015813c921b450c85249018aa61bea40bc81706e518e63808875109a10f431c86ed1b8921864308680850b0ca42898d5d04460a147a048fd8cc6188c26f437799be10fc675432386ee028c19148bf917e45da478cc1d1846309431b8c1a91c747bc62948d78a1243a2440c87f110221240af48cf810e020c05f80cb068a0b8a010c5350041202e42488190c721bb42a5414b82960f1c40545b7a5ae11742db80da8b73245c2dc48a18e3e18948ca487d8e3e4a922f1c3c325ca05220a5c8e316f1027e04f85e31405027e04f85e3029616644fb414b8bc627cc04f85870cde27fc43e85d7166a173c4c383d30dfa27f40e88ecf260210c410785c90bc244dc4fd8127029627c243ec5e3178e027a2f1c38f10fa178c04f487d871e173c43e809e91370f4c1e88a8e90fb166c513417187a60f3c4c2409f813e05c45d489f282e3027c0b847e98222161234ec4650bdb16bc2bf45558b5e235a186cd210a1235320b8c711061a05c21bbc0c506660f1417041718722269a04fc37714060ddc2aa809f0e3e19bc59a81710bd915561bb869d166a05c404f866f0e3e226c6198c35187242ac2aa88848bdb1bf42f6887d0fd245d22f6cc330bda09e461a489b91360f4c3d4469d966a05c41bb866f0d3a21f64788a008d3b0ddc04f8b3510fa19bc43f871f0dfa1cfc1e9869d156521f60b8866f186a30cc43e88f0813f174c59a817106ee19bc04f812b119e1c7c44dd1770e0a280204fc5d706ee2cd43378d5d13ee027c4ff89fd0c6e27d21bbc37712a520de41b813c89db13b45264377912a19bc384871710fe0ddc42491b4912f0f1c1e88b5e90f702ec66f465996e20f2c647437786ee2cd41c786590e3e1c2433785d70ebe45da32cc1710e22088c6c9851306aa04e443d87530eb6094418f865890fb19bc34ec885065a1a7243dc86b0d1921e62858d3089d317ec274486b865a1f12431c2f904a11fa61e983d115111f1617082e70eb643223d4c71123e51e464ca9123145110b627a842c8d370fbc3d446378b2e1a6a183c3070c6d16462c89156876f0f2c44b43018e3e27aa161c6fd063909ee1db830084c3066c2ac813e83e31c8c130415f8dfe057a0a5c723029506ae39081f080e3038c03840ff84f62fb2006c3c701fd002e161879102e20034226800b03561fa45c7930f07b20f2c2e98599157d002e1618791001a002c3e285d317c90b0e00587910fd20034337886310d60b0c490486b938e0f2c506486393a20f2c50c47e98bae1fa240bc0571e81202685c8d7f02ad1fa6006879100161f123cdc79b07b20f2c56247c58f8a0f641e589888f8b260c1e689c08f372dac1e68a9480171e44370800b02e11e464878170842f144c09c8d5d0652085a161d21f0dce465a0b8c00d058605c43c8812b119e1c2400682c302e21e44095866f1012175c102921f10651e46161879a82e3174c0b845e38b3228820b8c171058600342e78b8f0b320f641e88acc82e3003416181710ba6074a102c20516e60f2c648420587a20f1c5b041718586081432183530bc644dc113915302e21fa22f3cb9507a233b22f1c00d05861e442e7866f226e083c41a87310dce1c248cb89f685871c4440b85e324da1f1451487c50bc60b0c6ae800d0cde179c43f87170e1227ca2f3c66f109223242f38b390bb233622f1c5e30585205e2e982c28f8b00346ae83c705970e3c4f842c3801a35743834205801a19bc16582c303a6202410285d712550b0e16182cb02561e6e006879b0ebf262c1ec89c28bdb2ab41ec8b4885970b0c5f2875f14521d7c0068d5d059619bc2f6871710fe21f439286fd0f8a28b440b8a208f8b19bc00685ed0e2e21fc4648ce68ebf00346ae82cb0cde17b438b887f10320f1c3af8caf19721f1478e475f8cde17b438b887d10fe1c9437e875f10c6244c40bc625102d218e1e38a188ebf0f1c50742cb8bae1c1a161c00d0cde0b0c16588090ebe081641985ed0e2e21f443f88cf03a61c9437e86250bae218c10283cb1922205c64942058dfa47ac5ba820516b9218e0e985ed0bae189438b887d10fe)))) (q (q (ReplayFast.packedGroup 6 0x1c2484440b1801e00f635c868e801f00f400780b104b613441d3d1db06e5096e4ae80b1801e1e5c01e80b1066e0a74081c687047902c60079137016200f41d386dd074e00f4081903104b6103a1d3c03d001e1e5c28883a70d660932288d0530331040e0079137007a003c058871904aa16ac08144d3835a125a1d3c00f01621c6401e833b04aa16ac20986d910be0e9c210924e874f217c3b48497035a13541d380a0892f430c85e84971cd9104e5dc867b0cde29ea081c79718220aec209871907f60d7c40480ed12b619bc4dd40b1801e44dc00784d30e36095408187970576179401e8373238a144463c840f23a602c44cf4511a062130a269c7950bc9104e83d91d308250e6e02b88728637015c2254103801e00f4030c199202609ec1b6400f807a003c3fd9214801f0184007831b073600f426991cb066e0a6c08192ed10bd040e0de810303ce144434d44d389a6003c18d839b118e0d54117801b0b7b493c42f44d380c200f448b81bd0db2103a1cdc7190b550c6e0078061016600f2007c7db007a1c6c3c08061081e06f448b85bd0d0e089c141803d081e094c0de880904aa1b241fd835f106220dc226807f00da1ca422b844509a6037400782ed06361f0c90187d512ea0e6c1be8e0a8b7b00f43ed871b0b79245e30d92368fb71e5403047818dae00f22dfc65100fd01862df803d086a105420885eb06de489c13d85010bca1c642d582551b7626744cc8989130619bc03045e5807a1b5c20a45bf807a13441b58435118d086e3378b29163e2a145968b0916322c84312821a880b3f947de8efd080a39c2059cf2d01651646048924e89fb0db41aa823c85030df4544416784c64bd41cd87d70e9a1104770848b1dc902c6058825d04c6396a058ce4904ea40d2007ce5b1eee422c84c8eef04c6003a036ce49209611fc82a403d80da00f45a981670162202438c85ab0bca0a020b3c03d02ce02c601e87810b7e00f6036803d01622d4c29187db0f3613f42d585e51b9e296448e8a8089fb1c64058c03d122e02c422687a50d1902c601e89170fbe16441b98f41009e006c036881710120db41aa844d0cc21c6c7d7846d047a0a1c50187930c2e13c42e8803506fa2d040db84fd1a6e34941328d28806b00d405849178b2201b489b85a70e36245c4cb8d8915de35946ac8cd5087a149439183cd1b89164603689970b2200f414687950829164638d8a8084d73a2c8148bb904d641ec84d403d80da00f42c8871d150226dc1c88a028b231a5438d803d8b561c6434789530b2216ac38c8711007916462d587190cc2083c2d3858700da171c2e88a4b14ee299497f8a3c86a30d4422544cf92d625cc4a88beb12f504167c99181081d01b603687110cde16ac12a8105099e2024140c0e104a60fec1af8281051e087c11187db0576256a267c95d020b01b438882550b5619bc1fd835f151a0414129800b101216445858a43102e087c111844508961f6c2e5802b0576217c09e817f20f2256c2678f4d1f9e36ac4aa8f0c8b231c4412a85ab0367430c7458be90916472486c4105951a01b438885ab04aa19bc0d9810513b601b438882550cde16ac5468e8b21862fa424590d923921e8c316801b10e60dca082c9db1d16430c5f4848b21b21e8c27380270ba202ac10381ad020a460413b41b380da1c4412a866f0b562a3454988170e2209542d58e8b21862fa424590d90a2e24348e487a309ce18b400d851f036621cc07c83530b961642549ca9100b211142258421099a217a548ce8b2186122c4a190d8932300ac00d813c931f3d041b945918fb213e40be85431b76263c2c88990951f031406a81e6951b265c0364a8987364bd43e88e0125b6385a29ec64306a614f24cbc7110d1a002c34a495b9f36416c1be895a8d970c64713406d80da0954365493b9d1611047864929845e00b41019252918b139c27146cb95061b2c527478186e601248ed90fd2361159608081e701aa0d02072c091226a06ca036c06d12ba1c6403680e50d1d07ae13a826f04c63fca087ce331c6e11cc71840e583d61c6c036803d12a502c64948e46807b44dc1b6835520a6194432983731e82013c02b803100360054404871b0b4e19041fd835f0a021ca436187810ba224ec20a80b101ca007408789a904ae00f2072c3ab0ac900f60728e151c7a376401e8e20821f37f47098e331c6a043c71c48bd88fe3fe20f5c71b0b4e2a241fd806d132e0bf43288653244e0c2c38d85a7041e19841af88bd068207ac46380c70ba20d4c1aa836b0c22171c25a822f00620b5432b801c85ab282c51c82d5138922f6330832f0ba2171c29984c5919a22f445c84c5118924a672084731c850bc67e48929006a0eac17883a30fae3c82494ce471c12386c73a89291d092a2e26982e2950f0334299499780da1a3a3cac6190b4d195e07583ab84c600d601a848b08fe40f201ac657209100ce01a803300010a166ed8de108e63772072cdd91c8e0394142437b9ca611cc72a42859bfe3854721807d1c95076614d822b081d059e14780e186e601247a0406d80da1c62057c16706f501b638d891907f60a143ed85ff04a60d7c0ec861d082210540a2828d05220a1c1b683731e820eac018804f01c20e8c3e887d723661d34798806d088202bc7628eaf1f3e3b1a070ca870f2a03820ecc9190fbe) (ReplayFast.packedGroup 6 0xd5415d880907f60d7c07d871b0b9209cc0818be9042e1b7419b907b01da086c4ad421798de139c48b877a8207002c1b68355010a03ec38d800f0baa058c10b83370205085e03f86510d2103ee036800e810b003c00583730aba002c00780fb0e361754139851700fe085c13d8085053109ee07d871b001e175428b816582ca01fa10bc6950b82125c745848b21b103ee007800b00db15641b940619d7e3812005c00f001601842d685d5042e089c10f84d12396450c0de91df03ce02fc45280fb0842217c0078217044e002c26891cb01f601842d682730baa450c8ef804501520cdc141821f044e06f40f380bf114a108401581552286172488d817b00d903ee0078217001613448e581bd03ce02fc49f80610b5a17548a191df066e03cc1b580fb08de01fa10bc00f0baa01141b08217001e01842d6804501e60c0c09c827a85ab16f43d18be8842f018434886b30015018600591a300c21c6a0b1c6db18de245c20a40618e32002c8b580450ffa11b4005804502c6018400741b391061052030c061003244b42a981ce80c317243fe80610baa12dc8b58711041e0fec1af822f027201444048fa30bd6319401c801d036610540bf91432236085a0d9c01d0cc20c2c16a8a3c807300d41d5803882c7003c36d8415228617548ef400b801e002c0b184b504e6259c068868d03663a2c5858dd6896b1c6c0b1c00b0b5a058c1f682f1882a2a3c8a186c68493190c28e41638b5a16cc005c00f02c60bc4113821f12ce13ac005844d04922292005c4eb001e0bc410f8227089a2294210804502c6175405488090cc210c438d827312ce12d4005825307f60d7c2b2836f14ae0d2452e8a7b1502365c7058e770ada159c4504565801e0bc4226836b0ffd13ae007816305e2259c10f822701e604cc1b580e581ca01fa25ac335089a14ca178c1630e36011425a805905e1032e05f80cb068112d60b1800f008a1c6c079813905e31a5413dd2ab1251058e022800f07f60d7c2d687111f5e1c642e4806102c6105420781bd151e450c48685fd067a04142ea8651096a15640bf8a57003a085e275862e82ff00d412e83ab1caa2fd42398e5282c7003c02285ad1f5e01842e480b90baa15642f5810518ca05fc0b185650821058e40485ad1f5e01140b187190e2219041fd835f05f61ca41a086510a86037413f82f080c301642ad81ce808b003c10b804500c209ec2e7865786da0d541b98139226e147445286570e361a4c1818b0b0886145c42f46578b6616b213dc00f0b9e011413d44eb96262c3c2ef8b1088470eac087427b86da0d5437c913719ee108c170827b09961106547840c8847020c190c32f0a65011600785cf04420114184c331086a404c0de8a8f22860cf488782e2808b011400782170d1e03841818b0b12ce217a181c71d060e06ce13981b281c31c642d64045808a038400740eba2861052070c5c90baa4a4a022c2290442003c07080451e5a10d480987710166173c0de8a8f22860cf4171827b1ded011607080eb008909fe282850b147d03ae00785cf04520884007821701d61c6c34a855d0bd60dbc1d2860505c6020c0e442498842217a022c00f0b9e0384110800f01d603cc12485d500890926079836b0452088417180870fd60bcc3b88111085d03ae0078415081e2a3c8a181bd067a0b8c4808c0e81c308a4110800f042e0cc419080e10b9e03ac2ae836f04921bdc438860481d7003c38c85ad0baa03ac079427397ca25ba075c5170b5a03ac42f40f39816157a075c13306d60392070c331001e085c34a871b0aae003c198832f244e085c34a871b0b46259c2c386610642088426a82490a8614cc32888d51146234446688b90a160eac31282728163392c2459042801f003c07086cb001f003c35680f3016209fc0758797053a09d434640eb8162003c113821f044603ac0a6c44b084600ac31886a9060613aa075c27f1062053403f80f3082a02c4207800f0b4e06f422687df0612187201cc3a30fae1d340b380eb088200e230ec6bf01b5053613f80f32392053420a861d0cae09543468be88caf053407984150c3a1c6a13fc0f3016209fc329c29d0ca60a4a13fc0b1001e089c10f822304fe18ac22584230d5200ac35e84eb856a04f42f5427f84fe02c47d785ab01e601fc328829b0cba01fa13fc0b1001e11340a685d10fbe44fc35d414d81e6243420a40f38162003c19b833506520c9413f8797102e0dcc7a0801b249e03cc12882990d1a1c6c4a986bf0d3503ce22683371f5e16ac03f807b01e6053213fc0b1066e202412983fb06be489c13f828d09d616ac12a865701a23e6c82d893b06fa393a32bc6b9001d13ae05883ed851a1c6213acfaf047901f6275851a80db01b413a83ed1c3a39dc6f18e5b1c163a2407182ed00f90fb623f8fc11f16434484581b11ef509d684a8e831f2a432c7e590d705da0a8403e40b192ba02c2135d0dd1a82356c1f68d80816302c4356800e816302c413a87970cae09542d585c104d6205c86189ab087a26ca32bc0b10e310ace01a8657021e007412b89a884eb09d400783530bd6015409e811505660f0a317ce6f1de639e22f2c62f188500e601c837d1d6509d6058871904aa16ac10785c11d16144413a826321363e4c82d4511937626944c089b913660f34854425b933626544ce8987131a)) (q (ReplayFast.packedGroup 6 0x58c1b5835506a600cc28b800b0fd606c4349824d01da09cc21085c90ff217041428319212e41647438fcd0af60bb40748fdf092109ce099852f0afe156c20941b188ca1a543024163826604e4019851700160db40b1860104421a540b387af0fd63e8c13b828504e643642ad80910825059e05f80c920e5058e1b681330272002c01980fb0f5e0396072812f8ffa11aa072c361082500ce005803300870cc419d80428067002c01988870e3211140b191a322d610542079143151e06f412784cd01ca0dcc1b78355025e11ac18487fc825f00d4030837d02fe268a072c03322d6002c8d18415151e093c20781bd22860cf438c8163110e1c4409786f701ca4b9c439412f835e0c2446340e5881e06f4266844500160fec1af86f90dee0dac2c288730d5a17d42778031056503760e585af213d02c601a806106fa059c14040719486072202dc1bb11ba1dd42c2403380660cec0058331008703ec0f2403389a216bc2ab800b09a216bc297840f00660824359822a8067002c20788f9028a13442d78415037a2a3c2e484cd0a5e15042c381e701ba02fc8a191df067a073436483fb06be09ec12986b3060a0a4c330820f044e44b411188a5056a1ab421b8cbf05aa15dc048836b0086016c0198a57147227d451d870901ca09e2019c03308da042c4ab812e80b7016c0db80b1058a122c26c8f6b1d663d547b88f83036201c2162c2c5138902c67c6848b1efd010e00e80b100860df45018a0718863104622862717c1010e6f28e071c1a380c6e98df90086382216ac585006a01842ee837d02ce281c00e8c410a42311213dc00b081e23e426885af082a06f454785c9099a14bc8a191df067a09ec886842d0d661bec35684ff06aa0f1418487fd05a902c60588e471bd638547228dd90086390216ac3fb06be1a44183827705aa00141d184bd15e51346005840f082a06f426680210bb614bc3948580899b46846bf8152897f175c25bc5af063112d634a8442886f10dc01584b6895b06b420242f985f224ca251c0d9018e0d0224cc13d02a221cc089864f0b09125e89c824280b301641a843ab9d1a37dc1d58e2a891b217c98883198632086c24c848d092639aa240cbe91cfa12044a4400f892e003c23c848b214d125e8508e5f08fe4272248c06d1c1d123e31584888887145c24741879b4225e423c8ebd0002110c0c38f16891f111410d448991161f9c01742c59d6e3dbc1628f74890f25a479d84791e8511ce245847f20f911be4b28df288db3d149748f3888873c8c23c8f2488271a4428b80ae8757387c74089031c1d0e9e39485848747122c81390970f8241da18cc21b06070c0c24784871d0d0c0e738849521810b567389019210a1f0483442bb81ae462208fc4cd023e1b72142c2850a0a142c58b42859646141c589427f88ca09ee394882284e726ec2cd89b081e70c641d3400b801603cc3658372801703cc005813523b6483c3ee911681e7002c2e9800b26461c6c079424b8a1629ca079c00b037203ca0b2c4e7125503ce00585d90016174c00585d704aa03cc28b821b01e6145c07981648437125c10d848909163a2a10dce8309224362079c0f3001606e62eb85d9088903ce00585d70ba6169c00585d30bb206e45ec81b9016603cc00585d70ba6092c3fe82d48373002c0dc84d103b6077c226845683731c6c34886d50b7d03ce00585d70ba6092c2ec871b01e60db41b986f903361db420a84d10eae1b6420984d281e71c6c005913706e640c40cd841509a20cec299869081cb1e6c398892280db3e642458f84807b2c1421d8afc801f39842398e648017003c005897112ba0cd42e1400b80161ab401e800f00da03cc52180e506da0dcc14e844d03921df42ad8335088601f442f40e5807a01b410f827b007a0394007800b00da03cc19a844d043e290c4528421088601f442f85ad0d7e06e2079c03d00da002c00780f306da0dcc14e8299089a1be41aa8139064a0cd4452825104e61da410d40f380da00f410f80f304f7076435c800a84e718ac976842e81e700f410f822700da002c007833501e602243b488a5043712b4255851b015d03ce01e821f044e01b4079800b001e113449f88a50c6210bc354859106a60bda079c2231261039638c806d801601b435c868c80db01b400780e18aae1c6a01dc27f14e2141c51b40118022295c1d187d30fa2201c8e089c10076136425f84a280db003c07080e50d1a01b42ea85cf0a2e16fa072c0e1007a003c113821f0d1a1134452802b043603cc2ea85cf06d6145c072421b807a11343d285ac81c3003c070800f0016175401e8faf07f6088c113821f05060a3407d80a90ee210542078809114a18c438d871106be168c28b91430df611bc1a987b104f500f6005800f007a0dcc10d85cf0ab2157438d86ab0d220c0a10dc03d0016003c2e786b90cad03861b985590e3502ce0598434807b002c356800f007a0a1438c80590436173c07085c10baa0dbc139847d0a2e07246eb8e8a850b00f400782850b82173c070827315210a1601e871884f7018401a803906fa232c142403d807a002a10dc55d001d002e00785cf0015085e09d8757081d040e1be8061968225fc03040b18162415a07dc64302d502161be9058808b2a0c33a8a7a8017003c00583730aba002c1b6800f010a1754022913702d6) (q (ReplayFast.packedGroup 6 0xd8c4a983f107e6022420a84fd01d6243419e828309aa1d4401c4089889a1c6419a828d01b60dcc1b685f909ea46244be405b8016000c38c88870e36004404485cb012a0dbc1b681a9035e08a401e848900b6126431691290196105448680dd25a902560088003001602241a98355012a00541148a43013a33dc173832f00f613542548792812b002c0448887012a009c225803c812b0d541a986b920a61ddc29940898e323ebc443871b118e1be41ab895307e6054c32883a6807b020c01e405b8cee123a01ec089017e033405584d48007000c01e84150022016c08f80950ea2222409dc51501bb03d426a40958d66000a01ec00300b6004419b833101f603743a8803d06e60dbc9138071012a135201ec0dd00060cc419b801100b600f4919813b00aa058c04ac7fd0129058e3a8835109a904ee06e805b001600f40ec40dd80060cc407d8327066e016c01e800b08ce1dcc0dd813b06de037437c84110b5e1dd42c0413b80060cdc198805b007a0044919813b00161194233833101f60db403886ab00f60652001c05b007a00440058003050209fc3a8816502c60dcc1b7807109aa01443be846304f6073c04d879282c7058c349822b00aa4a7c25b416382c613f213fc0030502016c01e800b08ca09fc1b9836f06ae01c41698695128612da140c0870106190c171816a84ff002c02d8467000600f4142828100aa4a7c495828504fd0a064a18280850b0a1402a836b043e1224327865b05350a1614e86550525000e02d803d00222314159800306e60dbc913835700e2135421482d304fd000e008803d00b6231415980030ea208ac913805505090ace00a808301120a1694f84d48457002c0ecc36d0df208aa001c05b007a0044005846709c60764140922700aa0dac09d8221091e0b44001428186da01c413fc695096d076601e81d906da06a414684b683b3016c01e80710b5e194418c413b86d6231a088c4a309c5032e913806b09a9016e01e805b002a009c05f80cd089a190c81880ab0d2a112c057405b801600f4065836f06da01540d7805a81971554005405b82a216bc121403d8baa0042019c46502750046019803d0e32016c008868f0ca21c62008c033007a016c065800b0e3615ec38c88870e22145c1fd835f04a63ebc1468223044e0a0c3a88415081e469c8a18a8f08d600ac20b8091027a0d4c28087f70d8e1a5c00840cb80161c6444383731e82006c7a940ad815a09bc1318ff881730df44d1405b801600f4019811104fe016c20a840f037a133408288870a2e111401a806102fe0df45838b03160a2fac57f405b80161c64443805b065e1a3c2ed85351fde37c4299405b80161d140658719110e02e446386f905fa3d9c02d810102a6076213fc111007a002c38c88870e2200cc28b8253051a088c1418445082a103c8d38363007306f42668a8f001615841fd835f0fee051401a806100720df41ce87d1238246cc48591071c2d044601e800b0e3200cc088868f06da1be41b9827f082a103c8d083a684ff0dcc4438f41002a0db437c832104f30bf438c84a31ece016c080918903b30e9c2084111910e0dcc7a0801506da1be43cb871b04ea0cd44a980858f260fcc2fc91890b0900f60198517010a00f4192811103b20724113828d0b5e1232139c18b1b0108ae2d78f410036300423582bb0b010766042803d089a0cd40ec800b0456087c11388a5049b118c3c9422b8222021401e83250066072634681c883b300cc28b81d9025e0444019868c83b300f40428325022200cc34681c9043e113411388a50056002c115820683930db414c835504a104ee17988ef06ae0d54479412f888a02ba088c03d089a021419a853281cb25e413188f6815b38dc12b8e46807b00f40ec406d86da03b41aa907a807b0214019800b015a00f41b985eb06de1474036811100e20cbc11485e10efa15dc231878680db00f4056803306de0d5c005852f0826155c2bf403d806602b434980850276145c00585c101ca0d4c1aa836b0a3a1fac076827308420a1418c90591d0e43042bd806d06fa00f2072c033010a04e409980ad06da03940888221012224e2088c4a3025d039601980ad0aba104a056c085027600cc005864101ca0dbc34a860506de145c2e080ad148611f40e440ad8bc215ec248803b1e9641640568e8681cb0214005852f0066145c09c813301ca0dac3d7847d0d2a044405740e58276002c1b683550d2a039407688a30fd502160198085049a09e213dc16306e509e628b84450d1a12da126c24d089a02140198517001609e41b9836f044e11143be84650e9109e6226800b04f201541b5821f02a216bc9368497088509e6005836d053a0a4c37c8655082a16bc8d08582849b02140ecc03302cf16bc93684b4810b00cc005808502ce0dcc10f80e906e6089c22681d884571ca46d8882283b30dbc207877d06ae36c413f4167810a00cc0b3835506d60a4c0ec822b088209420ecc033010a059c1b58652836311e480e4167826604e4226800b06da1ebc0b1c21f01d31a340ec408581d600cc28b800b07f6058c1b9836f06aa021415f86010452059c34a88a501ca3e8c13b8285212e41647438f4b05da03a48bc873281cb1194302408586e603ec072836f06e6002c28b86950c0a01c42f085c1020a15ec13b849113460a14042416382ce) (ReplayFast.packedGroup 6 0xd54346827f839e1d4c08f800484f70f2c1e88ca084f328c41e38a1c84ef12242d3427596de0f1c5c1426d99ca312c5c68eb11a7d099e4178ecf1b19096e6ac8945196d093637c8946849304440e740bd90ea07046e2884d0a89010e31880bd008508be17e83428457067c172421b912e196210bc3d31531040e081803483ff35446ad85091a4d06ee33a8d66835b06b40dd8d5483b7011c2b441d98c4633ba0eac4091a96058457041cf853a218c14c41cb835a072640887b91b1906ee21c843d1a7506b621d843d1a4d06a62bb874a832b3f746e484070da105960b280ec83131bfc837416787b20f4456c41658ce622c2072c0d5018603920b1ca7303a228c2022c7ed008904ee06a80eb0d1a23ea097c639149d04b604f80de823f03141284111800a487407e82e6820b468c2d7409d86a61df405e809c81f71bfc8fb40f38f3e1d7a076ca7b112a27fa075c0d501860d0a074c28b052503961a1925881bf2a044ce8a5d14d2287453d8a41077a275206ecd5f04d9032e2fa853b256e12bc350877d0df502e63908723198502ae4a790a90e4214646a3409d8dee010c3be40958e421c8c65e40898e421c8c660407d887e15f2038c6f903961e82021c4ab0d5100fe4248fd480731bfc3808d5280573f5453d40238e42099a00fc66b0ce629d2005c89f138e1d0c292877f173900168ee911700920dca001c00500064ac40798414800b000c1b991db082a000c01f83728007000c2e980030016001400f8f2d111d007e00f844d0c86147433b8003007217642e685d70e32198426284ce803f000c00580390bae00142ec84450e32007c011802b00361a3c1d48465180613c432f4039800600e400a8027017e033422685d701561a5422584be803f234c1108229003d00e60028023000617642eb81668047000c00588e104460ca4291802d005614dc1f48022802300ac34e400581f6000c005888f000600441b7800503361052008c3570df203ec001800b0072004438c85ed00e2059425f4011800a000c008868f082a103c0ef8a870d35004637c800501f6000c00588e1082a103c0ed81df099a010c038801080871bdc37c879309e213d4217402384ea0a4c2f686550d190016002800301f6223c0054005804600e47c98003001600141b78135008608bc1a88111040601f438d8bdb26060216030803506fa27f450289ff17d627da03ec695097d010e001828d0e3249b42d785d908850016011836b01f600e400281110c22000c0218719097d010e011835706a60dac07d8039000a04443088355045e014402187fd1ea501b601d849a8087000c0578f6703be1394208400586ae000c00588e1051a1c6400240398bae000a011c0fb0006002c447800306da1be41b9813101f6234c1f4800b000a1c64011868f08ca09e2011c003001603ec4698335049a0db400580fb06e60cd437c84c3010a1042008c92d0b09001637c926d0b5e17b4462807108ca1a3410d40038006002c0028011050210540f181e48023002c02180058006002c47480050022174411181050d2a1704011841504ee077426685cf088a06b482280b91f09008e005800311d2001400882230b821a5408282290ba2083c913832f0b9e111401c8411004617ac0a2807d0606027201cc61b0c321232011c039004604f201cc0030822002c474869500fa04bc27a878280230014001800b01f600e4207841503ba1334008836f0df20d5c1aa929500da13d43fe846b03c62a1c003406d801623a4169846501d10046001803901f600141b5808900aa10540ee84cd001623a410f8151002203a201cc0fb00da02541b780050bd6000c00585cf244e3e4c10788e900720bec280840b068217c47b98587013b1444072825a807303ec0368039012b002c001836f0fbe0c94002835705a602542058501051a3e4c85b8253244e083c1fd809d0ba201f204ec8e90b9e276c0688561063202bc2bb857b0ea20eac202825b1396122c7d58f4a812b1be420881dd01b61334231929480db0014001836b00da02262e788c680db001402a80030b9e01b4487844a80db000c00580050b9e0dac14687df0ba201f418c812f001310b4981400580060dcc00285d10012105409682e68013000c00285d100120dcc89b800b11d20cbc0918089028a102c2e783fb0d2a1704222806d09590226001836d08221be40058373234244dc0ea80050ba20cbc091800905f21bdc47486950b8201b42e78873073606b40188efd1f7a3e1473890a3208a0de406f9220800b00241b683550df20dcc89b8003001623a4044840f082a085c3d891c50d2a17040768005133d0226004836d0dee1be41b991370006002c47483fb2466022417d814508160d0406185cf0be217448c488730736161400d8f5300da17042564089801200e6208810105fa0d02004c00300160024226836d0df20dcc20a84fd23420046142929480130c94001800b089a23a43d281c88007000c008800900720cc421a9013111203d43bb8c3100b707fc88740398016468c44380390016221c8d188c706ae1be48b5805b082a103c444813b037a1ca40c4405b8016468c8b582490676079201cca4306a2205a004c0030016221c02d871900221a3c00480391486205c10f828d029a0bc2004c223215e0f9c00440398016000c38c805b0d1e094c38d87110022))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6438d88310b4e0a5c5e4836d044e0a3c09e81090c2e01841788103034e46448e1839e82bb18e48488cd8812b1c8439186eb012a32941768cac819302e45418a7b02ba027a034c36f027204cc6c982a70e36154c2d186fb00d20324448925e854f000c00580b9054d0c26107800303a6002c35680b905860c1e4498843005505765208a7f149e287421f815c841b08344778305835e0522181c53922c100ae541802b14fd06a62fa8535004205b43958585038606a2092c0d10435039e073812505f307cc0b642f79d7a3c7c00042f395722bb45648ae115ce2bbc5758ec10e1a0d3c29384da81db1c840768d730cc635c2165ca07143a0d3c16542eba6121ab435b83c48597281c5208a7f14ba293c38686230a4a236a160ca83148229fc52788fd14f50a9e5208a7f14f61c1c12c429b8b5603442228255035a430a039c073146106160c28fa6852f184c22f409f813e347a039c9d5148226740398a7284f718a41ad82d284a329ec3318a7e848707a437f87911b7102a68d380f723d2029c0548297018a0064128421b8dfe1c9c43a87e1109a09b47d084dd0c4a36320c8c7230e3e33520c7c3f923a105f613d819281e70f4c1e38ac88027004c0b640ed8e421ba43758d2f1ae20bb46a540ab8dfe29ea04fcd1916ee346c67288fd19e9023e0be81c3038a1caa03eca1d07ba281a005c003013e1ae4005404d8b5e0082005c00b04460db41aa851300fa176402681cf009217547a0404d809a023a03ec00b044621ac005807d04460db4289813506aa023c13f407d801601f419680aa8177263c024829a80bf12bc02f40ab8016088c03e832b06da0d540478005039d023e388868c80fb002c11182e703b64a9a02fc5f70e5605142e2400b8016013600186ad013d007e41a88591faa23aa005c003013e007c321835300be4a1c47080790b26000c04f801f06a6190c02f88e100f244dc35c889f250e002c2e385eb024e083c07980bb11621c5c43f80ab0e4a01f442487670c7e22ec622843f009901f62f384a50a7d017e00585cf003e0d4c89b8003013e002c11385c70bd6178c09e8119062d007e00585d30016173c001809f0016017c2c386b90176074c37e801f1162164c2f8816d0906023a02fc00b0b9e000c04f86b90176074c00f805f120a45da02fc003013e1ae400f80bb03a645dc31c92c0803f000c05d87110e460bcc2e5868d088a372c2a48caf087232a2005c003013e1c44005801f00be176407686b90f7e02ec12188be80bf000c04f86b90006027c388800b003e017c03e818f00061efa0c7c1d301761bf48bb87050e122d5464282d5186902ee10d80bb071e32043358c7c8177086c3398665071e321203ec5cb05e5017e001809f0e22002c0e9801f0dfa017c153819111261c9c421878f05961c5438980bb08ea4c14979807d031e0bac2cb82c1069e30b2175cd0f11ce0ddc33842c18dfa1c9c3f088931086165c6748cef19e605843b38509076a0b04397418f90f6336203ec6fd192a100c64d807d192102ee3898715071e238c28688f10c4602ec7ae8c4f18a22ac40c78b4a817730f405d8c40859719bc45f41918e421c8c3718095195a064465282eb19750a9e38880210b0e090c06888be84871c8c371819111e20e3c6488c8f0d0a3262010c5f50042085e483816c80bf074c44f86fd042e1c8c39f887f00be19bc38b421ba53219cc3358d12842f0644478838f1936327c6488c93191e32641538c96803f175c2ea801e8323331c492401f8006027c388800b0b92064435c801f0b0e14bc0e9809f0dfa22c43d4866f042e1c8c6b1887510ca213410d8a2905ee1a0421885e10486443416542f7917630d2165c6030c421bdc22780fa84370e3c4fe89bf11ae27d200fc1d3116219bc00f872322ee1c143848a00803f0b2c64a801f19350646001809f0d72000c04f87110016074c2e486fd05ee161c3fa858902ca1ea410b821b0e4e10c43c782f9144a287c0c881270abe22d4298419182c2064404689c285f30e3c86f42f783a619bc49e82f38e421c8c1658c9485a3331456186091931086e10b87230ce220944734217859628220b2c7210e462842079c003013e1c442e8800a81db0b440a58833040a18dc10d401f8e420d1a005c6ad06a6190c00180f3250e17ac47081270b9a01e46a180ed0d7222c40b2801f07a2002a0b2c2f3185e16e43398743144103b69439137041e22c41a980791a8642a407640f381e60d4c321816507b60efc2f5811500ce000c1a98079116244dc10780ed17ca42a20b2c16501e7000c0794165800644dc107821701da22c41c787a902ca27f44df81d11b821fc46b442178006085a179cc2f1a2e33ec67685250cfa1d0a10bc8b1226e083c513859d1451059e0b38217170508362f1820d02910ade37f91ec829348bc15b8148842f059c10b42f19c46379c24586b0856f035415b92e485db10fc36f8f5c809b2e5c0268cee807f216441a803f11d50b561e8886885a3227433988328577156c15d42c58c4a424213dc1d114e509ae13581ad217909d613d8274857f199c4b642bb93220c6a133c8750d5e099a15aca5508b229d2138c6e304e10ace66682a3175904be33a926d025d0a6e34681ce84db09b46554299945228845178a1f11fa28aa145c3ff146108be1178bc905290a1617b82928503) (ReplayFast.packedGroup 6 0x62c35f871b0b0e019438c85170cc204d4093806106da1be437b8355179204040cf8603016a12c421480e90bba1ca402f40b5913a20cc1028beb0295017e04a805f0c72032405a8a4c80bf04cc02f81091dd61c0467641339af234e46a9912f1add042602f8eeb032a36d46d78da508b6369a080c48303da040488c82928183002c03280610181037e002806100e60194001836f06e61be437b835506ae17343018bc901be1c6435f84b1126a10a4147851701d205a404240e98e5601c40b640df800a0dcc2e6820f00c2002c00182c304ea032e05c83068183111428b926d0b5e09aa039c6ad00e5029e1758d9280e70194030800b00d3246403440658ba60012030c5d70009017e2838878800b001489b822700be17ac0308073106e089c10f83530c8601940bb80ca80e7018402f875500c200141a98d93226e089c2f587c70d5a017c2e380df00c3172402fc0050bd644dc10f822706a6364c0a4805f0bc61fbc439405f86a6190c09987710181004e37f8266800b000c00980051b2601840d485f50df21afc395816d00be11ac0384061800a364c1aa806100e6414c984407380c200146c983550446000c5e4811105260c7c8e883f901ae246a01cc5131b26088c01c4061800a364c289822300261ab401c80730d1a0182039c8e90bb501860028d9306aa088c1244039910e0182002c0130006001435680390bea14d43958145256e45342708584809b44c40e5403980720134002800b0d5a468c00181ab0212199c6c68d571ae634f49658d7c809b001401c80130d5a01341558003240a20dc0d780c3044e01245e480e8809b004c002800b0d5a468c01c81ad088a17c4155808f0006481422f82f30186029c17b40398006002c01c924d000a468c2e781d3024e01ca01cc00500161ab48d180030b9e06ac379803917062b6468d8ce51a22199c32240398dfe06440ab843b171a32ac6258d3f054602aa002c04d0026221c01c80050006176c0d4c5f5042e06a2092c02f222e10bc061857702d9013609280050006074c005804c830b2f24072829302da17e448d41258b92002c01c81910006074c09281aa809b111428b80d10d1a06b46e590c121ba07fc57882731a8100e60098285000a002c001804d0e321c6c2c386bf00722644235818b1fee264423581270cc2000c04a8185053102563748094831739cc089823e830b198422280050a2e000c0e9818500920a3c4c7418583d20bc43c8883d04b218e451940398006004c01c85f50e5648140a2836f00e21d4495b403982ca000c00281e9050a145c0e981850dfe1c0401c818b061a36d20c2c0130006002c0028285009a023c38c86610a2e074c1b991a700763bac0c2404d809a086a142c0050026002c00185c9110e086e0e980b901a21a341218a7b0436346c12c8ce4843702e444691ff03920964520400580260aac0019205018623a4002813a83171bfc380818a83b306b416181a50322086c0e086671aad062e0c5914915bd073e3ad8284839333445768d730966321a0d5c1d31a7636246668aeb1ae205740b084a10a59062e5688ced1a12062c67041a59a3236246668c831cba2eb20aec2b31b11055e08481c90cce211c6688d8d1ae634f434f8bae821332fc0e9821a81bf002c03440c98c7233cc0ae863903b102d637f863905aa3bac5c28505172501a62228d430b4a145c135401380d2004c38d85c720bd004e03480130016064405a85c9019102d62e3806980d2004c05a8919197e002c064cd43059629ea05ac0b5000601a40f48013197e04e4064871923461c6c41886610a2e156c153911705e21c1c01d879107c61bfc39e8a27144606ac5124093880e0ffc5fa8093001d032609c800b01be088c6c9835506460a0205ac0690026032448c80b48193144c001806903d2004c05a871923461c6c41885e90a2e023c15380a706e60a0c1478557034d02d6289800b01bd01a6034871b0b0e173c22280130e3219844188cbf000617a430b80b5035e20dc5e4804902061c1c4fb863913fd02d600180690e360a5c30b85e9011e173c22288310e32144c1b991a705060a3c0d340698016173c009800300d2049c06f8223131e013c05a80c880d3002c009851301bd018609c82808027018414d836b06aa0d5c034813d0092073c027810905ce0a1c19582e5016a19844c886f70736055c001801301ae11c428d82b4821301a400586ad0212018414d800306d60d541ab8069027a012435680e5039e198437b839b024e055c00580c90e3620c42d38bc902da17cc0d282b5820627dc4fc8a0104ca27fa14dc06900161ab414d81098b8e2464084429b8a2601a414d837312320c2214dc061070a144c034835702ae0d540018bc906e6469c18487190e3620c41478445052e185c0d340698b9201a438d855905350a9e06180c70f650a6e00180690e36168c0f4806106aa2f242c391a30e32145c3308831070a0d5c0ab851306e6083c8d3828f0076069c218829b0d9a06160f483e3030a266a14dc86510ce2124401863f056a126a0d3c1870206261a055c0f3259a2232034c06900c20dac09c86ad050101a600580b90006144c0e986ad06e6083c055830680c30184034875500d21ab400581098d1a0a6a039c1e900e501a62e4806186de01a44c88d8f035e1ab4093800b0006094c1af90b90192)) (q (ReplayFast.packedGroup 6 0x10f48aa81bb0c7100365758d8b175a05746bd8d19199a320c0e88311001900e62e4802b8006002c00480050d662a0c01580231502051c6af8d43105a29ea015c5d70006002c004802314f61bfc01e80b9111a209c015803f15b233fc01c8ca0807f144c0938d9306aa088c001800b001200f405c8a7b0dfe1c9c3c782d9011605f44ce402b81722a0401e8a7b0dfe223441387270fc2275450e802b15b233fc01ccd112076341a015c2a314d23ac40498c7b102a319a011c6b9000900262e88003000a002c01182231b26144c1a481270d7200e42e383e9058629ec00482790322223443b881f150218944158d5f01ba00ac39d810d087e1c3c69540398046000c28981270016171c2e78039007b03cc56c83cd194100e616180b90e4e1f8401c8091196d00e61618877103e06b401540238b8e174c00180050d7204b2004c1911876339467f8ca11a0e34745bb8cf50e1e0eba002c0050bb2002200fc05f0085002601e8009014e0d4c3219137043e17ac11381510df618840328127041e364c8d188e9000a000c38c871b0ec61984146828f12c6161c21691890b0a172c01c85dd07b6007c51380230c0e012401f883a8093181c16b883b1b8233b2021c10313e5008e2858a2e803f07a402f84f90046181c41d884510921fcc00f863b05ae1e4405a8d691729008e0f4805f09f2226c01180fb1b821c844328d6b21d22e8a011ca610046353201ec009014e221c38d803d132206bc15d81270e32468c47480050006062c5e48043041e088c113828f027a21cc2e584ff0a7218842c2871b0b0e1c64330804880bf02ac20382f0809317740e9808509f2012404480fb14f101260e986cd10ca21b43c588191b8221043c88a610c0e0b447848e7f15b9010e00480a70e36221c01e81af1792062c4c882bb11d21c648d180430f8a0a4403d8f530109010e00480a70e36221c01e81af00be2f240c589910576000c47481e923460014129835f0b9613fc047898f0092073c072829302da01ac08182f125c202c201ec0090a26000c05388e90e3607a42c387190cc2221c8d18373041e089c141828f007a1e642fa85fb0af21dbc047818f018a444c05081a70862062465f81d3008629e405e8a4c808744cc3c8907f14d500f61b98227043e002428980a70e36221c8d180050006010c2e5814d011e00f4169809d0a72039c37d40b59aa60b5c6bc40ab97ea11cc1bd40a780121c6c00285d10baa169a004c00906a6364c00280090b9617542ec8353014e0c142f540a78d5a00142ec80091aba002c00285cb014e1c8453440a780ca029c107800b00060b0c0b38306814f44dc00440398b963e5c08a922d02f5004e38f8a80801300242ec8004801300240538009000600142e586ad00ca002c16181a5012a02e40e9843d0072199c00940398072346a04fcf35143902561618191196e316c67a825b015500e605c86ff10ea1c9c42687e1057e0722004c009000a174404a80391b260d542898223017502560018513024e001400580651a86172c05c870714ba1a94527409381722f0405581611571024662d81d519e901ce5708ae30ec22ba2034caf119ae16d464682191aed00ae6af854a8013001400580030056002410785cb0586074c065404da352224a004c02b0012002c00181d3009a034434685af24da373c030ca7b025e2a0a026c2ab240a030c09d868d222e0064117402b8012002c00181d30b9e172429780d10d1a02e4121889310860134107802a809b0dcc09c8753041209fa004c00b0006074c0268a8314f6094403085a91a860022032c5d5000901862e4804d0006002c53d89d503a602e4783886515060944518824b21d10136005800303a6173c068868d04aa16ac6e7804c80bf47a4919804f0526047c050404d94f628c431c882a80131a346e7812e800b0134002800906a6364c32188e1250e002c8d1805f11d201e4095405f8ba601a2026c005001217ac0989137044e087c1a98d930c8623844078153009a054403c8091025617c42c2404d80120d4c6c980050dc2001400483531b2617ac0058127250e000c2e686ad013e0b0416185eb024e44dc107909315060f4407683068013017c00280090446364c289835520a608aa004c04d000a017c8d181b90e321c6c2e985170572000c129835f00c20194141828d051e01cc1b5819f0336065c0c5810700120bc4058803b012501ce026800500be468c0dc85cd2526174c38d800306de0d5c0c0807317322382039c24d0ede118c036ced90d8d01960268061000a017c8d181b90b9a4a4c38d800306e60db409a81310df21bdc1aa818521f60492030c04d000a175c2e98918809b000c005805f00ca083c03082c3034a064413a804c80cb019402f80050016000c1b983e9024e09d493681d880bf1ab40398065000a000c02f82231b26144c1f486f90692049c09a8e570d7e0a0438c871b031619843e2858704561734185831f06561e1414f809509d248b42c283db08a202d4060806d078e0a62036c5490192200403640c9909223244b68cb081830a641e38a14816b198405a86ff0c721cfc446886523fe1b3c1d88cb4816b29240e084391471017e00280c100c2111403287190a2e037c098813500e6062c02f821f06d60a0c147807911c224e408188ac80bf01cc060800501be04c400185cd0302) (q (ReplayFast.packedGroup 6 0x174c0064065805a434a006c679001a1c440098b34801b000c032838b00d600342e78084801b01ac032838b001a1c442e892b880d7018c00685d500ca0e2c38486ff0e2e01ac43f406580c60192039c09f0765019603d89fd0b3600342ea806500e602048bb86e70092275c414898680f7174400640738b960032035c8c900f901a61f7809480cf0ac420f85710eee0faa032c073012100363888013001901860ee8060801b0194006804e80cb2774006c679166a02f40068001041e0e2c032806313e101961eb872301a1003600683cd00ca018c57a4065801a0f340328001041e019c03483291a060e841dd8bb30e12166c156406980c60222033c3371a060e840448bb301821c245e8862324550036032800d00ca00041078067065201a2033c0650002083c03d8dc300ce141c047806a80f70194000820f066e01a6681843b00d244cc3918bce80cb01ec05c8065065202ea03dc5cf0002083c6e1807b01a310ec89940c9869a1bd2060c687016502f64c2838b130d02de21f854a8003000401180010e2202d60028ff0813b2a8c1e68bca80d3166c05a400d80d202d2000c001001a02e2000c001019102465d983cd153501c6048809c800301c419480011a0602dc1c58072816f001404e4071817a0002021c84d1f710006021859b0002010c2cd80d0808719bc02180b5009d010e002804300e21c440608071065206640ed8c3080e319e40388dc3042a4aba000c00124b501c6002800100e202dc021c043000a0ba44ee40b793ca4a4438b88850e82277405b89ec81a7277431b89de80e31acc0029291000a1c5c43f8881087601c459b40d18002032e00289e48193001426340c18d1a0ca414e8295008e1d6c16f40bd800a019205ac2e9087609c2052c52b014902a651c8439149100060018001016a242445540018002000c05c40438d720c02000c00100860ca41f287df082a077436186c50ef205d2021c0630085000600180b900021f7c05440bb9a060272054c329215e0874023823c8003173c000404f871627d2000c001000a1664024c4f313ed000605a8005088a1c4434684c7027e000481490c31e9a0d9c21e88ec800302d4388868d015216ac15588ff0b8e0fcc0b580050fbe00840278001009102d600680b5017340ac45340b5866e340c81888f48017188c00540b18cd2097a053c00512b902961e681f0814319d4132409f8252053a04ec985079a276204ad2190e55024e1eb83c9158502461eb83c9131101061588041078213c40b7408f811a191a044c8c3076e0f5c27b40858b362792040c7210e46308203ecaa31ac62f2a03dc5c70e4212e45f988ff0b1a2ff2039c3d707922aaa034c073072e0e2c034407395f20e441d640718dfa2a8443e927e80d7166c59f40698b362c0a030c1e301490006030800107162adc0468b58800304fc276800080932fe45538bef0872171c5f78c0700924b2476e404f80ca01a4035838b22ee013c3738c3d10522aba035c7210dc61bac38f8d4901a62b92027c6fd22ee21d402786e50102215c78840698dfa0c048bb873f0e1221944ac8bb680cf166c606406580ca0f5c1ea898280cb26f41ec898480c30e2c624404fa37e27aa024cb4310964662021c16b0f490036001800c807f120436a807e807b00a4104403381862e9a015ca6909422902011cba919b50086360861c8027000c007401193fe0e444d9400f800a2ec4006c00d07324bc2006c0051151002e38682370cd23fb476a40098cd2189442d8764800b00147d7800500120d4c00581730c8600344708010801b00140048353001605cc2fa800d07863d4495b400d801600241a985350df617d40028643188e05dc0078013001a0f7a008c00906a6002c0088d9300120d4c00281730c8608343158ba100cd004e2f887e8801700241a9800b1b26008c3708008801700ac001800b02ce004401085c90b8e0c740d7812700120d4c0118013245e056c39388770f1e207c039816303190086008800500120d4c0108991035e448437d862b1b260522015cd5d0011008600280090c860d4c3ff40118bd60022007c0090c52089c10f8643000a14f4316827a801300147d78008801b04e43d740098012000c00685c7004217242d7400d800a0024005802b001a364c37c800f006600f446c801111c100f6015800d1b2600cc0078003000a1acc00580b9007a0182019c003000a0d54111800905561ae482992050ba2030c2e9812305c9003e0018005001a364c37b86b306ae0d54111802b001602e400485cf026e044401e81e911b22a0c53d824711e600cc37f896110ee156c4098c03093e15ac52083e7094e036c28f807105e20a2c007400d807e00340058042807f001400580030b9e1ae44ea827514f60b0c04f8a80805700fc005802b0a26010e00180050d6602e413a80608057144c004800500061acc15592051122071c07581c300560d5c03884650ca219741698294805700141b8821f044e00aa01fc513001b001400580030b9e1acc01185d704ea02e400686ff0e4e224c3f0884300d219d454086251f42175413640398cea18e2015c41b091100260028faf0056173401c80090016000c01f82230a260b0c7a0804f05ce26745188a1d14e601f418582ee807f0014359800b0072008c0c88003001200f416181a5012a0b0c449881b1a86) (ReplayFast.packedGroup 6 0x1444d589b90cea237c396414580160f5c2e9898082870b144dc40e981d2221c4d640e9897619042b086670b9e03a2086c425021904860908144817b199c05e40b18e2202c209ad215026904f63a08958808b1984022413994de01e695a8078822304e48a240f78f6e0dc207ac6970e0629a401590cc81670da41a58a06816301ac007400b93ce01fc00589ee80ff1c44059400b801627a47d7807f134219ec05885d513b9002e333800b01ea277421d84dd0e36213c4248587100a1cb45de89e511d2278207ac667001617444f28beb0baa277a005c9ed0016468c4ee80b19342279c4eb843b016227a435986b913da0b144f540b181621d644b640b38166003a015c02b150103be007800300c1032e52091271339000630c860f00010116022871914e60dd492d80ca816701ac26340858e32003c503806b13fd011604280450e32281a046c43d13fd011604285d3008a1c644ce40458e32021402285d11481011604687190089028e37f913310ee1eec107881f11c90116042800f016612ec2e9800314f6011421d85cf083a04fc2228f3e811b0214046871913a9023625d80850ba60234077800501ee1c642e780a281df021406083890e32004c4f740c18e3226ea05bc9bb1d5a3b2c4d6873913550216388800f00060212051c41d113102162e9800d098d018605c8b3d13dd003e0078ff080b70544502404982a60474181400b93da002c7f889d70702468c4d0400b93ae01248b589e913ce016c185832706620cdc12789bd010a08b44d08ed5001619a411b885100c21eb436d88bd04f9016e02491a30ba201244f3916b13d2199c31189d70e1a268411b80a30c9221544248ed5137a404c3bb809b00b60b9a051d16b01460bd420740a380ee039c11685d9202610d40de81e6809327bc02489e680ff277c03f85d10d72171c4ee89eb13c614a44f3407f93ca279c4ef8beb0d6627b2008c005002101f66d1814880cf1d3c833406198563ff202bc13f027a015489b403f80ae36b2013c5730f69001e4fc89ad02220e340018a22800317442e784450c3e0184388800103c63fc2000c61f0ba2174c030800100ce173c0138319007e171c886807d09ea1b5c3888007081e431a03ec319007e13d436b800101ea1c442cc8efb00fa001c207840080fb078c1ca4027802a009c24684471ea600fa030c71b00c1019e95890630fc5018603e820f0ba6173c2e8861f00fe06b4060806712822b6c69383151a7e01841ca40678182173c2e8807f035a01f410785c70ba6107403380a319ba02dc57386ed07ae1bc431e40a3814603bc42887cf06d20d2c62d40ef8f7213746ac86ab1aad019e40e8821109a1f3c31e863f0dde19841b486dd1efa0cc403340c180fe01f410785c70b9e17446048bf117f603bc29380b7018220744f5884d0d56137460a407f80fe304a077c5cf0ba6107203fc5cf00fa083c2e385d30ba206b45758d711aaa0f5c29381290a9620843e783690696320a03ec5d10b9e01f438d81ad088a2ed42e985cf0c3e078c09f841d00ee3cec79e84951bd901f603e86d70e3a174c2e8807d0dae173c22281ad027e107479f8f3d09263cea03ec5d10b9e11142e9861f0dba1a2c0d6815500fa405c0a1807f008e476c173908301de3cf20a1c5cf0ba206b422285d30dba3d4c0a1841d1e79055636e868b035a11140aa803f1ea6050c20e8f3a82ab420480a804723b60b9c77c81551e7501f62e885cf0ba61b7434581ad088a187c24a847b00fa41f403f9011008e476c1738ef51e6e05561678367168901f636e85d30ba2187c7a9801b00fa1b747a9801b0b8e174488685cf035a11141738155003a38c45988d3a82ab446430f415193da0e1c5174111935a0e244f0410d8aa2112a077c10d1689019e0888f791551014615883310332158c3de8fa500ca01441018359040203bc2b88067129505264eb81fb134103d607a918a812b07cc0a4872a80830fbc0208094816b02d45d8414f8f3a11a20a6c9d5054628720a5c0c501860fe20a4c1c705f1051e3288830828b0ee41ae413b837a06fc39540d581aa030c1a2413981b249c209bc9c9138a12844e84135a1da01dc19982e682671f6411d816c826324dc852412f9a2a2752096c0050d1d049e285856e824b049485f4035806a108a092c62f08fe122c85a4123916620e208fc45505bd03de8f480f7234e0a7208ac7210bbe1e9a01ac257006904467bc924a821b2e6c0948a98821307348dd4101935e278c1c98a2481ff084c98040fb9b8a1bb43dd40f3900203fc24e40ed8136041a075c8651f66182a074c9b1135a26d405e89a881cf03940f586831c590396134825704de38fa042c085133e084c4de40df8c320172045c0df0482083c17382e101160a7c0c9842b182d037e3e487cd23fe1e3460b8193053e022c17140dd890e11ba069cbe322ba0552068c039087a0242060c80d016d029633380a4813f10f404f40bd88760b7426e40bb88763b3a052c5250b16465a051d26717f502767fa809c813f1164385895f103a214c0da40918dd21bac90686750471023e808901508fe043a044c5df0149021610a8ce281031a34057407d81ea028a035c003009319e4035807d001a175c024404f8d7e1e4a024d2490102013c31b80488103034c924407d8bb2003203dc6b50f050106020856280d7)))) (q (q (ReplayFast.packedGroup 6 0x1dbc353802680b3004c8b580051856004c38c80750e361b5c2ab86ad00261c6403a8067086201cc3308003000a1dac02c80e716363b3c58e4075802645ac38c871b00ea0d4c03b84f5004d01de03a80130e321adc8b591371b2a1d8c2f58073007e13e438d8003011a401c081807700263ec44fb4075807e13e4009916b0e321c6c001800500ea30ac36b8095003e0a5c38d809503d2007a046c0130e36168407f407580e6004c8b5871b00060014418859f001a28841c689f680e7004c38c871b22d6000c0028073106244743b784f508d615cc76c80750dae1ab400680e70ffa0024078838d011901ce2a080130e3245ac002809f0dae016461580e700e50166009871900ce1b5c3568445000a01643db83a51515027e002801322d600fc27c8c2b0e36161c07f88e902b2040c0038a01013e27fa01ac005006a008a07fc005002645ac01f84f918561c6400181e905e24b7c36b817e81ef179421d843918a503c60788e5304c640ba078c25d0e6d00fe01f801300a31b5438c403f80261c6c8b580510ede00fc0f980051856029c08180f70b3e000c07840f7814e004c38d803f22d601443b781f3000a30ac001810300ee3ec4078c9f713fe27cc21e80f080ef169c2eb81e925c60bc2028c0130e321b5c35a803f22d61c6c0018005185601441a985eb0ec6009c8c480a7003e066c30c81e8804f009c4184051800a004c8b58c2b0e321b5c395803f0006052c0b6813b038e014444380771062007a028c013000645ac01f87190dae0014615872b029605b409d81c700ee007c7a98005002645ac61587190dae1ab401f8003004602b43fe8009071a014404689f6801328a44f98a2d001228aa070c17f004500fe009800301fe1cac033816d038e00fc7d889da80cf0d4c89b8a43084e019a01fc01301fe45ac88e871b01c2111495985a7007e25f407b40ff81fe177421880130e36161c001811501c2111495985a70bb217d401f85eb017628844c58a2502c22cea08ac0ff0bba004c38d8587000a038422292b30b4e17642fa803f0bd6008c05d838d13ee27f44c3848513f50386070801281ff004c306871a81e303c4028c01322d61c6438d8003000a1cac36b9081080e3f8c79981bd02da0d4c2f58051033607a2078c0130e321ca436b90a107fa4202074c68b22d1038e81982630045034615080f101c63782067c50b11be230205dc0c10176284c06880cf0e0203a2068c0bb142603442e9807081a302ec50980030ba61c1a067c0bb142603040678a1b01a203a67d88a0c81a32854068891f0d5a2862067c0bb1426171c0b280d110ea1d0406789591415033e05d85d1142502ee06780e9142a02ec50d86ff01a203fc50582a50b96059207fc0bb14361bfc068843b027a21d40b280910b92283205dc0cf01d21ab405d40e980e2000c38340bb943203a450580d101762852074c0cf01d21c1c3598a170d5a28644a68a150dfe224c42185d5236e2832074c0c10d5a286406780d10006468c0058071004603fc50a40cf819e28643568a1b01a217642e685d7141628445068527087216541648546819f033c08a8a16819f285406780e8822f3b4c1088023000a085400540cf819e0b1450d4115822e045450741178b9a28440608a150bb2282c29488871419045650a80bd01d3176450540d1942a034433a8a1a81a3033c3338a16819f45ac060ca1d13e202de1c58391001601ce002802280bf288c4898a2080a3168430b8619022e017a021c0e700470034030904f019e1c440288023135200340058ba506ce0304031807300862692028c00d00c2008c4d980b7034626ac2a6881d109a206c02887110286057a05bc0d1016e26b2068c00d110e018205bc023001a02dc030916b1f62008c4d489b91366014437f89b1022a17244d740b7801a01844d489b3136a188c33384df01d226aa039c9b30cc210ec31f4023801a2e94006800b0bb226042e585d50ba2268c4d789ab13620d2c006800b00a2228c0318207134a0f6c0b08072801b00342ec80230b8e26bc39080b6804726a44d880cf0e22008c4dc800d1366030438d86610b0e1cd42eb89aa816f26cc37f8051135221dc40f80cf0e22003405b85d70cc205244d54023819e034400685d9004645ac4da40d1801a1c842e689ae804726cc4d4805104b10036068802322d60032011c9b501a2008c0a289aa82a3162c04f41459366199c21e80511d9e1ab44db40d1804626ac02889b3137205144d8859501a105260d180a2828b008c4dc89b3135619d44d980510b8e26bc390843d123e0adc4db86b91369008e00180231376000c4d38981028a030434781490e3e1ae44db4149936626e437f8887135a05247d889b08293163c23b41459346000c443916b135a26d422c8fb11856056441881e925be3d7c1be8fd2801b26ec00689b28287198406040cf937602c44d9405180a226cc00189a707a60f441e38981133e269494389ab087a050c06788010ec60fd42ec89a9028a174c4d84145887a16542828735093a26e47a486b50992083c2db414380a2000c4d383c7134a0f4c4c09287135626cc3338675136a26e42ec85d30b9a1aac4d489b1135e4b2c4db40cf9092202c067863e80a3002c1e783d707aa0f244d38981133e26940a289b10bb226a402889b7116e050c4d94051936617644d488a30bae) (q (ReplayFast.packedGroup 6 0x1dea01ac69b257a115a007c0412346003c0048001045a30ac0318f330a3a130c07389ae801f45ac02040018082002400085d90ba201348d183311e5a1ab435a86b70096003c22b833d0eee30c402180630069012e09d83f30865003e22e850f01b603b404d82e7009607f2000c04d001e01040048000801f0104007813b086a0132007c0410012003c48a8f2d124e0e1c497400f801e010492f8051018e01ec0264051801e0104026850300ad003e028800f0bb6010400482330d6a016406181e50099016602080e9026a0024119845708ba026408381df0099014602880408053132c01482bc80af010438d8f2d0d6e115c06388f50cbe015c2ed854f0d5a132a026c041001201168d18100808301045338009008a002c1c489fa808b29145f58a5f004623a47d78a510142298a020c041001e00945288fb114be17544fd8a35071202f44d78faf14c501060128a6713920114512831100823ec452f4045842a0f5437f871b0b46297c020830f135e3ebc0318a6302ca0132020c50b042a19d448888651092045c4088a650d72298a017c39707162c02016c085016e0082015c00900fa0024011800b071222b41034021805a172402f8021150201145398041005e002c01580f500b2297202fc02d005e002c1eb85d7133901660108a8114f618940208a41005a00bc02c812f00d2010401685d7019501062ea802d80422a04020802f001600b44ce83d7083a1c7c38187270f9e0182020c02f001600b44ce83d7083a0084540871f0e06010402f8a31005e002c016899d07ae10740108a810e3e1c0c53d87270f9e02cc10989bb06520b8414f84188083083c020402d8bb200b401085cd005500b6033829f00422a04017800b005a26741eb8074805b00b402f8a3100e62a0c1988067053e0084540802f001629ec81283c90bde0302039c0211502019c14f8a4f00e62174421902314f501ce0108a8106fe29ea033c05f146200b4017800b00ce083c53d821313760ca4170406780be28c4016802f001629ec033832900ee0f2403980c080ef00845408a4f0e3e00bc00587030e4e31a43e78a41016619fc20e407380be28c4016912500cd00b6017812f005e002c03980bb069a008454089d50e3e017c51887030c2a3f5c0164075a04a29ea039c02115022754017800b07aa011438f8703025610740204069887646aa022c5cf14f6171c5348a4f0a4e174c017841d0ba229042ff80211502189402282ec80c304bc05940418f9602ca010ca7b00be28c401080630181008635c802f00c229fc356872300822a0c010802f025e3f5442189d5133a002c3818234804301044ce805f14620ca41f2805d07b60734010800f00d22972010c041133a0084017800b083a022a034c02f00161c0c2e785c914e602245344041805e002c02f8a3111b2281c1c489bb0512013a010c05f146200bc00588d907aa0f5c1e489d5133a03041f7804105621cac04c83c1038a0082033c02f00c1017e947802f800602d2016c9d5017605341e590f0804b00240054015852608f400c810d0411003e2eb800f00ce221c0048015009e0cbc012809705ce0894077402580ce01a401686bf0baa1ae42358009002a013c19788870b9e009402f82e30d5a011c2248080805b002403c4025804a019c00480150baa17240168069005e1ae4004852f0e520c5c08e8138804b00241038015802a0092034c067001e175c034400f910e003a033c88700b3175c02c405f8a2e0cc4796886f03c9016600785cf0a5e018c105805909064a0445981e680b3017407740578662048c21a4043a47e0b9a01ac2db181e110415e402d805a00d2012c025008500d631982af00690156047810f091606c2021c083010e0b8c96b8329046100d623086a8804f17d40fc8ff6802703149214001886a186c0004011871226e2006c0b1002201fa004c0270ba6003401a8055004e004c0028fb10e320024439864d0d1d00d60138013000a0034907800300ea23a47d88719001217440218111028e111401a4043800a00349078075008500361b98013004e23a400185eb0e32171c0b280bb1f62083c33085d100ae0f1c002800d071a27fc4fb80f70145015e02f8a28804f0014011807300261c6403380050012000c046850b00ea016404a86610b0e009c18585b1067e035405682210452233c49085dd02da19341a9890104ed009e0138013000601d402c8719012a01cc0028009011a142c330858700ae28a403b8a21087a2324079407780e6004c38c850b00ea0254004807712ce1a6203bc01300b2167c03987190a16000c03a80950012001403b85c90265015e2858661000a0c4c1c6807713fe145c06785d513ed009e0098067000601d402c8719012a03940738073000a0024046850b004e19842c38353120217ac2d387b700aa19440bf85170bb2015c43981190c4216142ee8607107620fc42487410da618ec1898a2880eb01d40094095800a45449078372811b26e4502838d145d01de0718e5880eb00140eb871880e7150c033c0130e32002409640598e36004a01fc4f51b790026053801322d6001461580130e32000c01386d70011009e009871b012a062c2f5400980b217640098003007e13e435686b50bae11148b58005004e007c235802301ce1ff400480f1071a03da013c0130e321c6c002813b01c2) (ReplayFast.packedGroup 6 0x8541f04007809a007401080070976003401a4007809a00740108025000e00140068c4900ba0042003c04d00360074012802100c60324013801f07ae1c6c2c38f09001e2084107878f000e26e4857810900b9006e013801d003e000c0318021196a00c400d4027803a000c0108027001213b201ac05d00350076026801d0e32142c012801f07ae198401a80630e4602ea00fc04d003a009c03187190cc2013c2858037007e007c56187230069013e010899a807f000c0318027157e1c8c026801d0e3219842858035006f013400e87190cc2000c0318027004a0024049801f013900d601287031dd500760268025002a000c0318a130e46009c5608a47006a007421e8a6a803b01340128003003a291a01ac04d002a264a018c05d07ca0f6c0268025039a00343518004805310f44304027809a009c2ec800c804f009c20a804d07da010a013c415004e0ca40214027809a104420a82fb004e00a407e8035068100a60218031004e1764015851703060024001844500520504089803b009e00fc7358037202900c601385d9005610440c18003006211140148e73007f000c222802b0a2e094c1fd803b009e39ac7f181f71f0100a628b8025000600ec0278f3b06ce4052013c043009a000c38d802b0209007e026850b0e36161c21e8635107603aa00cc0270099000e026802d00861a2c0148721003e19842eb80031f620144031800b017601c4381834d007e29e44cd8a5b14fa014c0b086230031014e9778a70807f0a945368a5308b214ac5358623007d0146443804c809f07d4054404b8b420132000c5c50001012629a8000801f0f5c00740478e360132022d1a3009900fe38582a880430084026403d84122f22019c5f5000100ae00a804c805317240004023848a13fa00cc7210a5616ec3859164802b1c6c306871b0b4600544ed871b0b46002401485d3027e16847da803d00861c6430c8415051a0a4401540158e32005400485d3153e17442e380010e360064021868b0d1219842d192090e42016c01182d5006610f4514403d89ea053a019c7190cc2002438d800b0b0e171c00080191dba20744268977005f27fc1c38a288053185c38d40158e3600a400a91510e31005630b80290b42005441886c3001211a47d78064802b18642d1801513b602bc00fc6890085005601485c70b42168c4ed80af0086017400a828d0bd2007a014c02f00520cac02140298e36010c017860d0b8e168c2d085d10ba6185c395802909ea1afc36180d70652034c0194029801204fc96b82fd0f0e036c1fb814f007a0b9401486ad01aa111401a802a807b4874029802a806700cc01ac2910e3100ce2d184450b4202bc14381030032280c4ff8a01014a27e2017c02f05cd00662d18019144100be38d80430c2e16842e985d1008e173c2e38445005e02bc3448015052500be7d788308057015406e83670015008e4e689cf04b22712002c5cb0003298400080048043468c02140058042008c002806b18d50016015800500d6114a015c007005e000c57b4023800e008417f8005058d007638d85870252070200dc007137100660048b90802f177c0934015807a2f22006c0630086003400a872907c9005638d800d0c2605ac2618015002e167c0d985c90065005e30985a709d217d40f04015818a03643c9400d804e003400a872b0e321c6c7998ed9049e046c3f2868f0d6a008c01f817e802b1c6c2ab8444801b1c6c39587e5004e002400b800d21f23f4400a400d804e1cac3f2871b0e32046c00691a300da13d400b84f1018e04ec09282530156161c0e68009110618641308045033a169c01d803501ba034402484c1036e0074399810b0055005e013800d234601b427880c7019a1cac38c871b02361f942c3813b039a0024147875d222e476c90e800b0032005c00d9053023e220c30c80450b9a00ec01a846d06ce13ec09b9020806b015c51b40279f5e010a006c6b9008607340068009005a19840318051004e008400580bb0d161c6c2cf87030e460f242c3907f00ae235453e8a79149a013c31184df03be13b2013c0510906018c004802d00860034010800b01761a2c38d804b0b3e2e7c391803b0b0e29ac53689fd146e291c0fa8623115e00d424f802680a3010c016804d00961a2c38d858700c600240e6805100b2017c00580bb0e061c8c1e482cd14b602f453c405f808600b4004804d0d16012c02880630e3601642c381cd001602ec53e87030e461eaa02cc71b0b0e00240e68057801602ec51f87030e460f2483f405194da28dc529845900761c6c2c3866114d610ec1c184dc809b0034010403f801200fc95a846a8097018c38d81e301be184c0b586bf0f0d00b638c802c808b176c2d380278b9a398c0138179085a31c2021c007004501062ca8038806b49ac52f870d067100ae8cd8e28801f04a426b8368800f002412980b90016003c1c489ff04a6368c109871b04a60e2401a916b1402001c2d1888713fa27e405e85d513e9001e01583ef13e20d348b58a0120621c6c2c389f7087a05441f08007111e261a01ac25300560fbc10987190cc21c6c2c383890e0627c45028723079200d44fb85a3054a27f201ac3ef13e20d345f5843d07c227f42e98986801f0e245034001801201040228041000204ec1f9840d0dae1c62000c00f0082000435a8035017e))) (q (ReplayFast.packedGroup 4 0x482401686610042003428b85d9008205c47754019803200ac02385a7008e002402480330e5616143a8842d2606008c00083590241005e004803c801f00840158009009a00ac01085170baa00ac2b085a7008d001600c80430056001401b8045003a014401a801f004a00a4285800e800b006400e8021005600142ea803a800b00b43308021008e161c01a8265005e00c400b850b001a00840028516809f0024026c03d001900ee28b803b001901060048002807b000c005850b0079000e001805a807f000c098403d800649a201bc003144500d60018a208063000c68b402f80063422014c0031451009e001898a804b000c517401f8006289a00ec0031455006e344804c802b000c4f9401180060144510843d0cda00a41b280fa801b0084026871b000601340048043005a1a24005800d070e280402d8007002201444fc8459079e198438185870b4649a44188dcd0e8d00464fb800f887a01ba006c04d00060024021802d0d12016c005800714560034510843d002a1c6c9348587005202441b28040801b013438d8003009a0024021802d0d1228ac0288a2308b227cc386800b000e188c1a586610e0620c42f48dcd1f120df4325904910aa2d6c01e4007805e000e0268007003a007c00180630042009438d85870192274c53c8a4d087a) (q (ReplayFast.packedGroup 2 0x144007804f002600b400d8c470aea15e42c3878900021c84006838700220072007c047001e00660ac8004802f261c1c38026802b0014023800903de012c02687d923ea4402007c04b0fb2013a006c01513fe27dc50283cf007100160068009000a003c0288b870015003601080050056006439080170012) (ReplayFast.packedGroup 1 0x8402180470032012c00a80050af6014400781532566013c01f9189188e0024005800101f206840c380168003002402380190006012c0058007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36786 : (runProg 6 (evenMask 217) (s36786,get4 s36786 0) p36786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h64 h76 h91 h94 h100 h110 h114 h119 h123 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s36786 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3653,Z7507,(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1614,Z5388,Z1614,Z1614⟩,⟨Z2461,Z6752,Z2461,Z2461⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3860,Z7707,(R u7 (R u1 Z207 1) 7)⟩,⟨Z999,(R (R Z4899 u12 12) u76 76),Z999,Z999⟩,⟨(R u36 Z1826 36),(R (R Z5496 u91 91) u114 114),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2685 36),Z6872,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨(R u71 Z368 71),Z4220,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),(R Z5094 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2035 36),Z5625,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7017,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z651,(R (R Z4733 u12 12) u76 76),Z651,Z651⟩,⟨Z1352,Z5244,Z1352,Z1352⟩,⟨(R Z2238 u123 123),Z5850,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3445,Z7267,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3715,Z7552,(R u65 Z27 65)⟩,⟨Z895,(R (R Z4828 u12 12) u76 76),Z895,Z895⟩,⟨(R u65 Z1689 65),(R Z5423 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z6780,Z2507,Z2507⟩⟩,⟨⟨Z294,(R (R Z3978 u12 12) u76 76),Z7771,Z294⟩,⟨Z1025,Z4941,Z1025,Z1025⟩,⟨Z1879,Z5519,Z1879,Z1879⟩,⟨(R u119 Z2757 119),Z6894,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4330 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1210,Z5170,Z1210,Z1210⟩,⟨(R Z2082 u100 100),(R Z5711 u114 114),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7070,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4752 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5283,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2274,Z6053,Z2274,Z2274⟩,⟨Z3495,Z7299,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,Z7607,(R u1 Z43 1)⟩,⟨Z942,(R (R Z4857 u12 12) u76 76),Z942,Z942⟩,⟨Z1732,(R Z5457 u91 91),Z1732,Z1732⟩,⟨Z2613,Z6810,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4016 u12 12) u76 76),Z7810,(R u71 Z319 71)⟩,⟨Z1077,Z4972,Z1077,Z1077⟩,⟨Z1931,Z5563,Z1931,Z1931⟩,⟨(R u127 (R u119 Z2866 119) 127),Z6926,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨(R Z490 u76 76),Z4548,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1231,Z5204,Z1231,Z1231⟩,⟨Z2136,Z5750,Z2136,Z2136⟩,⟨Z3335,Z7152,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4770 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5321 u91 91) u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2334,Z6469,Z2334,Z2334⟩,⟨Z3546,Z7379,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3808,Z7641,(R u7 (R u1 Z101 1) 7)⟩,⟨Z977,(R (R (R Z4877 u12 12) u76 76) u114 114),Z977,Z977⟩,⟨Z1791,(R Z5476 u91 91),Z1791,Z1791⟩,⟨Z2666,Z6849,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z336 7),Z4084,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5019,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1992 7),(R Z5602 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2936 57),Z6974,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z609,Z4632,Z609,Z609⟩,⟨(R u28 Z1291 28),Z5225,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2189,Z5798,Z2189,Z2189⟩,⟨Z3386,Z7196,Z3386,Z3386⟩⟩,⟨⟨Z800,(R (R Z4790 u12 12) u76 76),Z800,Z800⟩,⟨Z1574,Z5347,Z1574,Z1574⟩,⟨Z2403,Z6726,Z2403,Z2403⟩,⟨Z3596,Z7462,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3670,Z7517,(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R (R Z4813 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1630 u64 64),Z5395,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6759,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3866,Z7713,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1006,(R Z4922 u91 91),Z1006,Z1006⟩,⟨(R u36 Z1830 36),(R Z5503 u91 91),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2701,Z6878,Z2701,Z2701⟩⟩,⟨⟨Z387,Z4236,Z387,Z387⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5113,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2044,(R Z5632 u114 114),Z2044,Z2044⟩,⟨(R u57 Z3022 57),Z7025,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z657,(R (R Z4737 u12 12) u76 76),Z657,Z657⟩,⟨(R u28 Z1396 28),Z5263,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2243,(R Z5858 u114 114),Z2243,Z2243⟩,⟨Z3451,Z7273,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,Z7562,(R u65 Z31 65)⟩,⟨Z907,(R (R (R Z4832 u12 12) u76 76) u114 114),Z907,Z907⟩,⟨(R u65 Z1698 65),(R Z5428 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2521 57),Z6788,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z298,(R (R Z3986 u12 12) u76 76),Z7782,Z298⟩,⟨Z1047,Z4950,Z1047,Z1047⟩,⟨Z1900,(R Z5536 u114 114),Z1900,Z1900⟩,⟨(R (R Z2770 u118 118) u125 125),Z6898,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z459,(R Z4342 u91 91),Z459,Z459⟩,⟨Z1219,(R Z5181 u114 114),Z1219,Z1219⟩,⟨(R u57 Z2091 57),Z5721,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 (R u119 Z3257 119) 127),Z7077,(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4757 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1450,Z5294,Z1450,Z1450⟩,⟨(R Z2291 u76 76),Z6245,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3503,Z7303,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,Z7613,(R u65 Z63 65)⟩,⟨(R Z964 u91 91),(R (R (R Z4862 u12 12) u76 76) u114 114),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5461 u91 91),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2635 u55 55),Z6814,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4024 u12 12) u76 76),Z7820,(R u71 Z324 71)⟩,⟨Z1082,Z4977,Z1082,Z1082⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5573 u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2878,Z6934,Z2878,Z2878⟩⟩,⟨⟨(R Z514 u12 12),(R Z4566 u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1235,(R Z5209 u91 91),Z1235,Z1235⟩,⟨(R Z2159 u46 46),Z5764,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3352,Z7160,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4776 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u62 Z1507 62),(R Z5325 u91 91),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z6581,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3563,Z7386,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3829,Z7665,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z981 28),(R (R Z4881 u12 12) u76 76),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1813 u100 100),(R Z5481 u91 91),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2670,Z6857,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z340 7),Z4108,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,Z5040,Z1129,Z1129⟩,⟨(R u71 Z2012 71),Z5609,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2942 57),Z6980,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z623,(R Z4652 u114 114),Z623,Z623⟩,⟨Z1313,Z5230,Z1313,Z1313⟩,⟨Z2206,Z5819,Z2206,Z2206⟩,⟨Z3413,Z7222,Z3413,Z3413⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4794 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1579 u63 63),Z5363,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2425 u63 63),Z6733,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3610,Z7469,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,Z7539,(R u1 Z18 1)⟩,⟨Z877,(R (R Z4818 u12 12) u76 76),Z877,Z877⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5404 u114 114),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2485,Z6764,Z2485,Z2485⟩⟩,⟨⟨Z269,Z3875,Z7720,Z269⟩,⟨Z1015,(R Z4931 u114 114),Z1015,Z1015⟩,⟨(R u36 Z1834 36),Z5511,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6885,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨(R u1 Z405 1),Z4274,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1197,Z5140,Z1197,Z1197⟩,⟨Z2064,Z5636,Z2064,Z2064⟩,⟨Z3071,Z7047,Z3071,Z3071⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4743 u12 12) u76 76),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u28 Z1403 28),Z5269,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2248,Z5869,Z2248,Z2248⟩,⟨Z3469,Z7280,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z35,Z3750,Z7582,Z35⟩,⟨(R Z914 u114 114),(R (R Z4836 u12 12) u76 76),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1712,(R Z5435 u91 91),Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z6798,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3998 u12 12) u76 76),Z7798,(R u7 Z306 7)⟩,⟨Z1058,(R Z4956 u91 91),Z1058,Z1058⟩,⟨Z1919,Z5546,Z1919,Z1919⟩,⟨(R u119 Z2855 119),Z6905,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨Z472,Z4514,Z472,Z472⟩,⟨Z1223,(R Z5193 u91 91),Z1223,Z1223⟩,⟨(R u121 Z2117 121),(R Z5732 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,Z7112,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4761 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1469,Z5308,Z1469,Z1469⟩,⟨Z2295,Z6325,Z2295,Z2295⟩,⟨Z3519,Z7327,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,Z7620,(R u65 Z67 65)⟩,⟨(R Z969 u91 91),(R (R Z4868 u12 12) u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1765,(R Z5466 u91 91),Z1765,Z1765⟩,⟨(R u119 Z2645 119),Z6824,(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4036 u12 12) u76 76),Z7827,(R u71 Z328 71)⟩,⟨Z1090,(R Z4985 u114 114),Z1090,Z1090⟩,⟨(R u110 Z1965 110),Z5579,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),Z6941,(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z519,Z4576,Z519,Z519⟩,⟨(R u57 Z1250 57),(R Z5215 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2164,Z5772,Z2164,Z2164⟩,⟨Z3372,Z7174,Z3372,Z3372⟩⟩,⟨⟨Z774,(R (R Z4780 u12 12) u76 76),Z774,Z774⟩,⟨(R u62 Z1515 62),Z5335,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z6713,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3581,Z7405,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3835,Z7674,(R (R Z189 u76 76) u100 100)⟩,⟨(R u28 Z985 28),(R (R Z4886 u12 12) u76 76),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1817,(R Z5486 u91 91),Z1817,Z1817⟩,⟨(R u36 Z2676 36),Z6861,(R u36 Z2676 36),(R u36 Z2676 36)⟩⟩,⟨⟨(R u7 Z344 7),Z4160,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),Z5054,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z5613,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u57 Z2947 57),Z6990,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z631,(R Z4676 u114 114),Z631,Z631⟩,⟨(R (R Z1339 u94 94) u122 122),Z5236,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2212,(R Z5826 u114 114),Z2212,Z2212⟩,⟨Z3422,Z7240,Z3422,Z3422⟩⟩,⟨⟨Z811,(R (R (R Z4799 u12 12) u76 76) u91 91),Z811,Z811⟩,⟨(R u127 Z1588 127),Z5371,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2433 127),Z6742,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3615,Z7477,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,Z7544,(R u65 Z22 65)⟩,⟨Z887,(R (R Z4822 u12 12) u76 76),Z887,Z887⟩,⟨(R u1 Z1663 1),(R Z5418 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u110 Z2493 110),Z6773,(R u110 Z2493 110),(R u110 Z2493 110)⟩⟩,⟨⟨Z287,Z3879,Z7727,Z287⟩,⟨(R Z1020 u92 92),Z4935,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u36 Z1838 36),(R Z5515 u114 114),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2738,Z6889,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z422 65),Z4288,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1205,Z5146,Z1205,Z1205⟩,⟨(R Z2078 u100 100),(R Z5641 u114 114),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),Z7061,(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z689,(R (R Z4747 u12 12) u76 76),Z689,Z689⟩,⟨(R u28 Z1412 28),Z5273,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u36 Z2256 36),Z6029,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3473,Z7285,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,Z7599,(R u1 Z39 1)⟩,⟨Z935,(R (R (R Z4853 u12 12) u76 76) u114 114),Z935,Z935⟩,⟨(R u36 Z1723 36),(R Z5440 u91 91),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2581 u54 54),Z6803,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4008 u12 12) u76 76),Z7803,(R u7 Z315 7)⟩,⟨Z1073,(R Z4964 u91 91),Z1073,Z1073⟩,⟨Z1923,(R Z5553 u114 114),Z1923,Z1923⟩,⟨(R u127 (R u119 Z2862 119) 127),Z6919,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨Z486,Z4528,Z486,Z486⟩,⟨Z1227,Z5198,Z1227,Z1227⟩,⟨(R u121 Z2125 121),(R Z5740 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3323,Z7146,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4765 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1485,(R Z5317 u91 91),Z1485,Z1485⟩,⟨(R Z2316 u46 46),Z6341,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3527,Z7364,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3801,Z7625,(R u65 Z71 65)⟩,⟨Z973,(R (R Z4872 u12 12) u76 76),Z973,Z973⟩,⟨(R u36 Z1773 36),(R Z5470 u91 91),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u119 Z2652 119),Z6834,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4044 u12 12) u76 76),Z7844,(R u71 Z332 71)⟩,⟨(R Z1102 u54 54),Z4989,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u7 Z1981 7),Z5598,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u119 Z2914 119),Z6955,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4600 u114 114),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u121 Z1279 121),(R Z5219 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 Z2175 110),Z5784,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3378,Z7183,Z3378,Z3378⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4785 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u62 Z1520 62),Z5343,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z6718,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3586,Z7438,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3841,Z7683,(R (R Z193 u76 76) u100 100)⟩,⟨Z989,(R (R (R Z4891 u12 12) u76 76) u114 114),Z989,Z989⟩,⟨(R u36 Z1822 36),(R Z5491 u91 91),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2680 36),Z6866,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u71 Z364 71),Z4184,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),Z5081,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z5618,Z2030,Z2030⟩,⟨(R u121 Z2963 121),Z7011,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z646,Z4700,Z646,Z646⟩,⟨(R u28 Z1346 28),Z5240,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2222,(R Z5840 u114 114),Z2222,Z2222⟩,⟨Z3428,Z7259,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4804 u12 12) u76 76) u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1600 u91 91),Z5379,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u127 Z2444 127),Z6748,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3642,Z7496,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3654,Z7508,(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4809 u12 12) u76 76) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u28 Z1618 28),(R Z5391 u114 114),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2463,Z6756,Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3861,Z7708,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1000,(R (R Z4901 u12 12) u76 76),Z1000,Z1000⟩,⟨(R u36 Z1827 36),(R (R Z5497 u91 91) u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2686 36),Z6874,(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨(R u71 Z369 71),Z4224,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5095 u91 91),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2038,(R Z5626 u114 114),Z2038,Z2038⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7022,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z652,(R (R Z4734 u12 12) u76 76),Z652,Z652⟩,⟨Z1358,Z5245,Z1358,Z1358⟩,⟨(R Z2239 u123 123),(R Z5854 u114 114),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3446,Z7269,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,Z7554,(R u65 Z28 65)⟩,⟨Z901,(R (R Z4829 u12 12) u76 76),Z901,Z901⟩,⟨(R u65 Z1692 65),(R Z5424 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z6785,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z295,(R (R Z3980 u12 12) u76 76),Z7774,Z295⟩,⟨Z1032,Z4942,Z1032,Z1032⟩,⟨Z1894,Z5532,Z1894,Z1894⟩,⟨(R u119 Z2758 119),Z6895,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4334 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1212,Z5175,Z1212,Z1212⟩,⟨Z2083,Z5712,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7074,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z705,(R (R (R Z4753 u12 12) u76 76) u91 91),Z705,Z705⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5285,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2280,Z6077,Z2280,Z2280⟩,⟨Z3498,Z7300,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,Z7609,(R u1 Z44 1)⟩,⟨Z943,(R (R Z4859 u12 12) u76 76),Z943,Z943⟩,⟨Z1743,(R (R Z5458 u91 91) u114 114),Z1743,Z1743⟩,⟨Z2622,Z6811,Z2622,Z2622⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4018 u12 12) u76 76),Z7813,(R u71 Z320 71)⟩,⟨Z1078,(R Z4973 u114 114),Z1078,Z1078⟩,⟨Z1937,Z5564,Z1937,Z1937⟩,⟨(R u127 (R u119 Z2868 119) 127),Z6928,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨Z491,Z4556,Z491,Z491⟩,⟨Z1232,Z5205,Z1232,Z1232⟩,⟨Z2138,Z5754,Z2138,Z2138⟩,⟨Z3337,Z7153,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4771 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5322 u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2336,Z6471,Z2336,Z2336⟩,⟨Z3547,Z7383,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,Z7654,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z978 28),(R (R Z4878 u12 12) u76 76),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1802,(R Z5477 u91 91),Z1802,Z1802⟩,⟨Z2667,Z6850,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z337 7),Z4088,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5027,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1995 7),Z5604,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2938 57),Z6976,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z611,Z4636,Z611,Z611⟩,⟨(R u28 Z1299 28),Z5226,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2198,Z5800,Z2198,Z2198⟩,⟨Z3388,Z7207,Z3388,Z3388⟩⟩,⟨⟨Z804,(R (R Z4791 u12 12) u76 76),Z804,Z804⟩,⟨(R Z1576 u63 63),Z5348,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2406,Z6727,Z2406,Z2406⟩,⟨Z3606,Z7463,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3671,Z7518,(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R Z4815 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1640,Z5399,Z1640,Z1640⟩,⟨(R (R Z2480 u46 46) u64 64),Z6760,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z247,Z3868,Z7714,Z247⟩,⟨Z1008,Z4923,Z1008,Z1008⟩,⟨(R u36 Z1831 36),(R Z5504 u91 91),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2710,Z6879,Z2710,Z2710⟩⟩,⟨⟨(R u1 Z389 1),Z4244,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z5119,Z1182,Z1182⟩,⟨(R u36 Z2047 36),Z5633,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z3032 57),Z7029,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z663,(R (R Z4738 u12 12) u76 76),Z663,Z663⟩,⟨(R u28 Z1398 28),Z5265,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u36 Z2244 36),(R Z5860 u114 114),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3452,Z7274,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,Z7572,(R u65 Z32 65)⟩,⟨Z911,(R (R Z4833 u12 12) u76 76),Z911,Z911⟩,⟨(R u65 Z1700 65),(R Z5432 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2544 121),Z6791,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z3990 u12 12) u76 76) u91 91),Z7783,(R u7 Z302 7)⟩,⟨Z1048,(R Z4952 u91 91),Z1048,Z1048⟩,⟨Z1903,Z5540,Z1903,Z1903⟩,⟨(R u119 Z2852 119),Z6899,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4346 u91 91) u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1220,Z5185,Z1220,Z1220⟩,⟨(R u57 Z2095 57),Z5723,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7078,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4758 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1455,Z5296,Z1455,Z1455⟩,⟨(R (R Z2292 u76 76) u100 100),Z6269,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3505,Z7305,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,Z7614,(R u65 Z64 65)⟩,⟨Z966,(R (R Z4864 u12 12) u76 76),Z966,Z966⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5462 u91 91),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2637,Z6815,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4026 u12 12) u76 76) u114 114),Z7823,(R u71 Z325 71)⟩,⟨Z1084,Z4980,Z1084,Z1084⟩,⟨Z1951,(R Z5574 u114 114),Z1951,Z1951⟩,⟨Z2897,Z6938,Z2897,Z2897⟩⟩,⟨⟨(R Z515 u12 12),(R Z4568 u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u57 Z1239 57),(R Z5212 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2161 u46 46),Z5766,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3353,Z7165,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4777 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u62 Z1509 62),Z5330,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z6623,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3566,Z7388,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3830,Z7667,Z141⟩,⟨Z982,(R (R (R Z4883 u12 12) u76 76) u114 114),Z982,Z982⟩,⟨(R Z1814 u100 100),(R (R Z5482 u91 91) u114 114),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2671,Z6858,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z341 7),Z4116,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R Z5045 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u119 (R u71 Z2013 71) 119),Z5610,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u57 Z2943 57),Z6986,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z624,Z4660,Z624,Z624⟩,⟨Z1322,Z5231,Z1322,Z1322⟩,⟨Z2207,Z5820,Z2207,Z2207⟩,⟨Z3415,Z7230,Z3415,Z3415⟩⟩,⟨⟨Z808,(R (R Z4795 u12 12) u76 76),Z808,Z808⟩,⟨Z1581,Z5365,Z1581,Z1581⟩,⟨(R Z2426 u63 63),Z6735,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3611,Z7474,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3677,Z7540,(R u65 Z19 65)⟩,⟨Z879,(R (R Z4819 u12 12) u76 76),Z879,Z879⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5406 u114 114),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2487,Z6765,Z2487,Z2487⟩⟩,⟨⟨Z270,Z3876,Z7721,Z270⟩,⟨(R Z1017 u92 92),Z4932,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u36 Z1835 36),Z5512,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R Z2717 u100 100),Z6886,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u65 Z415 65),Z4282,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1200,Z5141,Z1200,Z1200⟩,⟨Z2070,(R Z5638 u114 114),Z2070,Z2070⟩,⟨(R u28 Z3081 28),Z7055,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4744 u12 12) u76 76),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 Z1405 28),Z5270,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u36 Z2250 36),Z6005,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3470,Z7281,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3754,Z7583,(R u1 Z36 1)⟩,⟨(R Z915 u114 114),(R (R Z4849 u12 12) u76 76),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z1715 36),(R (R Z5437 u91 91) u114 114),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u121 Z2551 121),Z6799,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z3999 u12 12) u76 76),Z7799,(R u7 Z309 7)⟩,⟨Z1067,(R (R Z4960 u91 91) u114 114),Z1067,Z1067⟩,⟨Z1920,Z5547,Z1920,Z1920⟩,⟨(R u127 (R u119 Z2856 119) 127),Z6909,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨Z476,Z4516,Z476,Z476⟩,⟨Z1224,Z5194,Z1224,Z1224⟩,⟨(R u121 Z2119 121),Z5736,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3320,Z7122,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4762 u12 12) u76 76) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1470,(R Z5313 u91 91),Z1470,Z1470⟩,⟨Z2306,Z6327,Z2306,Z2306⟩,⟨Z3521,Z7329,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,Z7621,(R u65 Z68 65)⟩,⟨Z970,(R (R Z4869 u12 12) u76 76),Z970,Z970⟩,⟨(R u36 Z1768 36),(R (R Z5467 u91 91) u114 114),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u119 Z2646 119),Z6831,(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4038 u12 12) u76 76),Z7828,(R u71 Z329 71)⟩,⟨Z1093,Z4986,Z1093,Z1093⟩,⟨(R u110 Z1968 110),Z5581,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6942,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4582,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u121 Z1268 121),(R (R Z5216 u91 91) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2166,(R Z5776 u114 114),Z2166,Z2166⟩,⟨Z3373,Z7175,Z3373,Z3373⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4781 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u62 Z1516 62),Z5337,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z6714,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3582,Z7416,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3837,Z7675,(R Z190 u100 100)⟩,⟨Z986,(R (R Z4887 u12 12) u76 76),Z986,Z986⟩,⟨(R u36 Z1819 36),(R (R Z5488 u91 91) u114 114),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2677,Z6863,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z361 71),(R Z4168 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),Z5062,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),Z5614,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2948 57),Z7003,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z635,(R Z4680 u114 114),Z635,Z635⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5237,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2217,Z5830,Z2217,Z2217⟩,⟨Z3424,Z7242,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4800 u12 12) u76 76) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1589 127),Z5374,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2435 127),Z6743,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3619,Z7490,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,Z7546,(R u65 Z23 65)⟩,⟨Z888,(R (R Z4823 u12 12) u76 76),Z888,Z888⟩,⟨(R u1 Z1666 1),(R Z5420 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u110 Z2495 110),Z6774,(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨Z289,Z3881,Z7728,Z289⟩,⟨(R Z1021 u92 92),(R Z4937 u91 91),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u36 Z1839 36),Z5516,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R (R Z2740 u54 54) u55 55),Z6890,(R (R Z2740 u54 54) u55 55),(R (R Z2740 u54 54) u55 55)⟩⟩,⟨⟨(R u65 Z424 65),Z4305,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1207,(R Z5151 u114 114),Z1207,Z1207⟩,⟨(R Z2079 u100 100),Z5645,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),Z7062,(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u110 Z691 110),(R (R Z4748 u12 12) u76 76),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5275,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u36 Z2259 36),Z6031,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3488,Z7288,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,Z7600,(R u1 Z40 1)⟩,⟨Z938,(R (R Z4854 u12 12) u76 76),Z938,Z938⟩,⟨(R u36 Z1724 36),(R Z5441 u91 91),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2582 u54 54),Z6804,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4010 u12 12) u76 76),Z7804,(R u7 Z316 7)⟩,⟨Z1074,Z4966,Z1074,Z1074⟩,⟨Z1924,Z5559,Z1924,Z1924⟩,⟨(R u119 Z2863 119),Z6920,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4530 u114 114),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1228,Z5199,Z1228,Z1228⟩,⟨(R u121 Z2126 121),(R Z5741 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3325,Z7147,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4766 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1487,(R Z5318 u91 91),Z1487,Z1487⟩,⟨(R Z2318 u46 46),Z6425,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3531,Z7371,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3803,Z7628,(R u7 (R u1 Z89 1) 7)⟩,⟨Z974,(R (R Z4873 u12 12) u76 76),Z974,Z974⟩,⟨Z1776,(R Z5471 u91 91),Z1776,Z1776⟩,⟨Z2655,Z6835,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z333 71),Z4052,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1103,Z5010,Z1103,Z1103⟩,⟨(R u7 Z1984 7),Z5599,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2923,Z6957,Z2923,Z2923⟩⟩,⟨⟨Z599,Z4604,Z599,Z599⟩,⟨(R u121 Z1280 121),(R Z5220 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,Z5786,Z2177,Z2177⟩,⟨Z3382,Z7185,Z3382,Z3382⟩⟩,⟨⟨Z787,(R (R Z4786 u12 12) u76 76),Z787,Z787⟩,⟨Z1553,Z5344,Z1553,Z1553⟩,⟨(R u110 Z2396 110),Z6723,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3589,Z7455,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3854,Z7699,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z990 28),(R (R (R Z4892 u12 12) u76 76) u114 114),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u36 Z1823 36),(R Z5492 u91 91),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u36 Z2682 36),Z6867,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨(R u71 Z365 71),Z4190,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),(R Z5089 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2031 36),(R Z5619 u114 114),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7012,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z647,Z4712,Z647,Z647⟩,⟨(R u28 Z1347 28),(R Z5241 u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2224,(R Z5841 u114 114),Z2224,Z2224⟩,⟨Z3430,Z7260,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4805 u12 12) u76 76) u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1606,Z5380,Z1606,Z1606⟩,⟨(R u127 Z2446 127),Z6749,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3644,Z7498,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3658,Z7510,(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1620,Z5393,Z1620,Z1620⟩,⟨Z2472,Z6757,Z2472,Z2472⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3862,Z7710,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1002,Z4919,Z1002,Z1002⟩,⟨(R u36 Z1828 36),(R Z5500 u91 91),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2697,Z6875,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z370 71),Z4228,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),(R (R Z5096 u91 91) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2041 36),Z5628,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3020 57),Z7023,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z653,(R (R Z4735 u12 12) u76 76),Z653,Z653⟩,⟨Z1359,Z5258,Z1359,Z1359⟩,⟨(R Z2241 u123 123),(R Z5855 u114 114),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3447,Z7270,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,Z7555,(R u65 Z29 65)⟩,⟨Z902,(R (R Z4830 u12 12) u76 76),Z902,Z902⟩,⟨(R u65 Z1694 65),(R (R Z5425 u91 91) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z6786,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z296,(R (R Z3982 u12 12) u76 76),Z7776,Z296⟩,⟨Z1044,Z4945,Z1044,Z1044⟩,⟨Z1897,Z5534,Z1897,Z1897⟩,⟨(R u119 Z2761 119),Z6896,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨Z436,(R Z4338 u91 91),Z436,Z436⟩,⟨Z1213,(R Z5178 u114 114),Z1213,Z1213⟩,⟨(R u57 Z2086 57),Z5713,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z3183 62),Z7075,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4754 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1447,(R Z5286 u114 114),Z1447,Z1447⟩,⟨(R Z2289 u100 100),Z6081,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3500,Z7301,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,Z7610,(R u1 Z45 1)⟩,⟨Z947,(R (R Z4860 u12 12) u76 76),Z947,Z947⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5459 u91 91),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2623,Z6812,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4020 u12 12) u76 76),Z7818,(R u71 Z321 71)⟩,⟨Z1079,Z4975,Z1079,Z1079⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5566 u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 (R u119 Z2869 119) 127),Z6932,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨(R Z492 u76 76),Z4560,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1233,Z5206,Z1233,Z1233⟩,⟨Z2145,Z5757,Z2145,Z2145⟩,⟨Z3341,Z7158,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4773 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1499 u125 125),(R Z5323 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2347 u125 125),Z6577,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3548,Z7384,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3827,Z7661,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z979 28),(R (R Z4879 u12 12) u76 76),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1805,(R Z5478 u91 91),Z1805,Z1805⟩,⟨Z2668,Z6851,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z338 7),Z4092,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5032,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2007 71),Z5606,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2939 57),Z6977,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z620,Z4640,Z620,Z620⟩,⟨(R u28 Z1300 28),Z5228,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2200,Z5812,Z2200,Z2200⟩,⟨Z3390,Z7209,Z3390,Z3390⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4792 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1577 u63 63),Z5349,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2412,Z6731,Z2412,Z2412⟩,⟨Z3608,Z7466,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3672,Z7520,(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R Z4816 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5400,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u110 Z2481 110),Z6761,(R u110 Z2481 110),(R u110 Z2481 110)⟩⟩,⟨⟨Z267,Z3873,Z7718,Z267⟩,⟨Z1009,Z4924,Z1009,Z1009⟩,⟨(R u36 Z1832 36),(R Z5506 u91 91),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6881,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u1 Z392 1),Z4248,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1193,Z5138,Z1193,Z1193⟩,⟨Z2054,Z5634,Z2054,Z2054⟩,⟨(R u57 Z3033 57),Z7032,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4741 u12 12) u76 76),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 Z1399 28),Z5266,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2245,Z5864,Z2245,Z2245⟩,⟨Z3456,Z7278,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,Z7573,(R u65 Z33 65)⟩,⟨(R Z912 u114 114),(R (R Z4834 u12 12) u76 76),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u65 Z1701 65),(R Z5433 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),Z6793,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z3992 u12 12) u76 76) u91 91),Z7784,(R u7 Z304 7)⟩,⟨Z1049,(R Z4953 u91 91),Z1049,Z1049⟩,⟨Z1909,Z5543,Z1909,Z1909⟩,⟨(R u127 (R u119 Z2853 119) 127),Z6901,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4360 u91 91),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1221,Z5188,Z1221,Z1221⟩,⟨(R u57 Z2100 57),Z5728,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3317,Z7089,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4759 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1461,(R Z5301 u114 114),Z1461,Z1461⟩,⟨(R (R Z2293 u76 76) u100 100),Z6271,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3515,Z7314,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,Z7618,(R u65 Z65 65)⟩,⟨(R Z967 u91 91),(R (R Z4865 u12 12) u76 76),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1763 u114 114),(R Z5464 u91 91),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u119 Z2640 119),Z6816,(R u119 Z2640 119),(R u119 Z2640 119)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4028 u12 12) u76 76) u114 114),Z7824,(R u71 Z326 71)⟩,⟨Z1087,Z4981,Z1087,Z1087⟩,⟨(R u110 Z1961 110),(R Z5575 u114 114),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R (R (R Z2899 u54 54) u55 55) u64 64),Z6939,(R (R (R Z2899 u54 54) u55 55) u64 64),(R (R (R Z2899 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),Z4570,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5213 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2162 u46 46),(R Z5768 u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3355,Z7168,Z3355,Z3355⟩⟩,⟨⟨Z758,(R (R (R Z4778 u12 12) u76 76) u114 114),Z758,Z758⟩,⟨(R u62 Z1510 62),Z5332,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z6635,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3569,Z7390,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3831,Z7668,(R Z162 u12 12)⟩,⟨Z983,(R (R Z4884 u12 12) u76 76),Z983,Z983⟩,⟨(R Z1815 u100 100),(R Z5484 u91 91),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2672 36),Z6859,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u7 Z342 7),Z4124,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z5049,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),(R Z5611 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),Z6987,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z625,Z4664,Z625,Z625⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5232,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2209,Z5821,Z2209,Z2209⟩,⟨Z3417,Z7232,Z3417,Z3417⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4796 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1582,(R Z5367 u114 114),Z1582,Z1582⟩,⟨(R Z2427 u63 63),Z6740,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3613,Z7475,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,Z7541,(R u65 Z20 65)⟩,⟨Z882,(R (R (R Z4820 u12 12) u76 76) u114 114),Z882,Z882⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5410,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2489,Z6766,Z2489,Z2489⟩⟩,⟨⟨Z272,Z3877,Z7723,Z272⟩,⟨(R Z1018 u92 92),Z4933,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u36 Z1836 36),Z5513,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6887,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R u65 Z418 65),Z4284,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1203,(R Z5142 u114 114),Z1203,Z1203⟩,⟨Z2072,(R Z5639 u114 114),Z2072,Z2072⟩,⟨(R u28 Z3091 28),Z7056,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z679,(R (R (R Z4745 u12 12) u76 76) u114 114),Z679,Z679⟩,⟨(R u28 Z1407 28),(R Z5271 u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u36 Z2253 36),Z6007,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3471,Z7283,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,Z7584,(R u1 Z37 1)⟩,⟨(R Z916 u114 114),(R (R Z4851 u12 12) u76 76),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1717,(R Z5438 u91 91),Z1717,Z1717⟩,⟨(R Z2556 u114 114),Z6800,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4000 u12 12) u76 76),Z7800,(R u7 Z312 7)⟩,⟨Z1070,(R Z4962 u91 91),Z1070,Z1070⟩,⟨Z1921,Z5548,Z1921,Z1921⟩,⟨(R u127 (R u119 Z2859 119) 127),Z6911,(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨Z483,Z4520,Z483,Z483⟩,⟨Z1225,Z5195,Z1225,Z1225⟩,⟨(R u121 Z2121 121),(R Z5738 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3321,Z7139,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4763 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1472,(R Z5314 u91 91),Z1472,Z1472⟩,⟨Z2310,Z6329,Z2310,Z2310⟩,⟨Z3522,Z7337,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,Z7623,(R u65 Z69 65)⟩,⟨Z971,(R (R (R Z4870 u12 12) u76 76) u114 114),Z971,Z971⟩,⟨(R u36 Z1770 36),(R Z5468 u91 91),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2649,Z6832,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4040 u12 12) u76 76),Z7837,(R u71 Z330 71)⟩,⟨(R Z1098 u54 54),Z4987,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R Z1973 u118 118),Z5582,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u119 Z2910 119),Z6953,(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨(R Z541 u76 76),Z4592,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u121 Z1270 121),(R Z5217 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u110 Z2169 110),(R Z5777 u114 114),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3375,Z7180,Z3375,Z3375⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4782 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u62 Z1518 62),Z5341,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z6715,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3583,Z7417,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3839,Z7676,(R (R Z191 u76 76) u100 100)⟩,⟨(R u28 Z987 28),(R (R (R Z4889 u12 12) u76 76) u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z1820 36),(R Z5489 u91 91),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u36 Z2678 36),Z6864,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u71 Z362 71),Z4172,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),Z5074,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5615,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u121 Z2961 121),Z7009,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z641,(R Z4686 u114 114),Z641,Z641⟩,⟨(R u28 Z1343 28),Z5238,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2219,Z5833,Z2219,Z2219⟩,⟨Z3425,Z7243,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4802 u12 12) u76 76) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1594 127),Z5375,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2439 127),Z6745,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3620,Z7493,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,Z7547,(R u65 Z25 65)⟩,⟨Z891,(R (R Z4824 u12 12) u76 76),Z891,Z891⟩,⟨(R u1 Z1672 1),(R Z5421 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2498,Z6775,Z2498,Z2498⟩⟩,⟨⟨Z292,(R (R Z3974 u12 12) u76 76),Z7769,Z292⟩,⟨(R Z1022 u92 92),Z4938,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u36 Z1844 36),Z5517,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R (R Z2741 u54 54) u55 55),Z6892,(R (R Z2741 u54 54) u55 55),(R (R Z2741 u54 54) u55 55)⟩⟩,⟨⟨(R u65 Z427 65),Z4307,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1208,Z5153,Z1208,Z1208⟩,⟨Z2080,Z5648,Z2080,Z2080⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7064,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u110 Z693 110),(R (R Z4749 u12 12) u76 76),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u28 Z1416 28),Z5277,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2269,Z6041,Z2269,Z2269⟩,⟨Z3489,Z7294,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,Z7605,(R u1 Z41 1)⟩,⟨Z940,(R (R Z4855 u12 12) u76 76),Z940,Z940⟩,⟨(R u36 Z1726 36),(R Z5454 u91 91),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2585 u54 54),Z6806,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4012 u12 12) u76 76),Z7808,(R u7 Z317 7)⟩,⟨Z1075,Z4968,Z1075,Z1075⟩,⟨Z1925,(R Z5560 u114 114),Z1925,Z1925⟩,⟨(R u119 Z2864 119),Z6924,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R Z488 u76 76),Z4536,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1229,Z5200,Z1229,Z1229⟩,⟨(R u121 Z2128 121),Z5745,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,Z7148,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4768 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5319 u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2320 u46 46),Z6427,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3534,Z7375,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3805,Z7637,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z975 28),(R (R Z4874 u12 12) u76 76),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1777,(R Z5474 u91 91),Z1777,Z1777⟩,⟨(R u119 Z2658 119),Z6837,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨Z334,Z4056,Z334,Z334⟩,⟨Z1114,Z5014,Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z5600,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6963,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨Z602,Z4624,Z602,Z602⟩,⟨(R Z1282 u91 91),Z5222,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u110 Z2180 110),Z5789,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3384,Z7190,Z3384,Z3384⟩⟩,⟨⟨Z794,(R (R Z4788 u12 12) u76 76),Z794,Z794⟩,⟨Z1554,Z5345,Z1554,Z1554⟩,⟨Z2401,Z6724,Z2401,Z2401⟩,⟨Z3593,Z7456,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3858,Z7705,(R u7 (R u1 Z205 1) 7)⟩,⟨Z993,(R (R Z4895 u12 12) u76 76),Z993,Z993⟩,⟨(R u36 Z1824 36),(R (R Z5494 u91 91) u114 114),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2683 36),Z6869,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u71 Z366 71),Z4212,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5091 u91 91),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2032,Z5621,Z2032,Z2032⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7014,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z649,Z4716,Z649,Z649⟩,⟨(R u28 Z1349 28),Z5242,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2233,Z5845,Z2233,Z2233⟩,⟨Z3441,Z7265,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u28 Z1611 28),Z5382,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2449,Z6750,Z2449,Z2449⟩,⟨Z3647,Z7499,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3663,Z7516,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4811 u12 12) u76 76) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u28 Z1623 28),Z5394,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6758,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3863,Z7712,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1003,Z4921,Z1003,Z1003⟩,⟨(R u36 Z1829 36),(R Z5501 u91 91),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2699,Z6876,Z2699,Z2699⟩⟩,⟨⟨Z386,(R Z4232 u114 114),Z386,Z386⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5099 u91 91),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u36 Z2042 36),Z5630,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3021 57),Z7024,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z654,(R (R (R Z4736 u12 12) u76 76) u91 91),Z654,Z654⟩,⟨(R u28 Z1395 28),Z5260,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2242,(R Z5857 u114 114),Z2242,Z2242⟩,⟨Z3449,Z7272,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,Z7559,(R u65 Z30 65)⟩,⟨Z904,(R (R Z4831 u12 12) u76 76),Z904,Z904⟩,⟨(R u65 Z1695 65),(R Z5427 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z6787,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z297,(R (R Z3984 u12 12) u76 76),Z7777,Z297⟩,⟨Z1046,Z4949,Z1046,Z1046⟩,⟨Z1898,Z5535,Z1898,Z1898⟩,⟨Z2764,Z6897,Z2764,Z2764⟩⟩,⟨⟨Z440,(R Z4340 u91 91),Z440,Z440⟩,⟨Z1217,(R Z5180 u114 114),Z1217,Z1217⟩,⟨(R u57 Z2089 57),Z5715,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z7076,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4755 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1449,Z5290,Z1449,Z1449⟩,⟨(R (R Z2290 u76 76) u100 100),Z6213,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3501,Z7302,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3775,Z7612,(R u65 Z62 65)⟩,⟨Z950,(R (R Z4861 u12 12) u76 76),Z950,Z950⟩,⟨(R Z1760 u100 100),(R Z5460 u91 91),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2634 u55 55),Z6813,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4022 u12 12) u76 76),Z7819,(R u71 Z322 71)⟩,⟨Z1081,Z4976,Z1081,Z1081⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5572 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u119 Z2874 119),Z6933,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨Z509,Z4564,Z509,Z509⟩,⟨Z1234,(R Z5208 u91 91),Z1234,Z1234⟩,⟨(R Z2157 u46 46),(R Z5762 u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3351,Z7159,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4774 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u62 Z1504 62),(R Z5324 u91 91),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z6579,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3550,Z7385,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3828,Z7662,(R u71 (R u65 Z126 65) 71)⟩,⟨Z980,(R (R Z4880 u12 12) u76 76),Z980,Z980⟩,⟨Z1808,(R Z5479 u91 91),Z1808,Z1808⟩,⟨(R u36 Z2669 36),Z6856,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u7 Z339 7),Z4096,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5034,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2010 71),Z5608,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2940 57),Z6978,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z621,Z4644,Z621,Z621⟩,⟨(R u28 Z1302 28),(R Z5229 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2204,Z5814,Z2204,Z2204⟩,⟨Z3412,Z7221,Z3412,Z3412⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4793 u12 12) u76 76) u114 114),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1578 u63 63),Z5350,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2423,Z6732,Z2423,Z2423⟩,⟨Z3609,Z7468,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3674,Z7533,(R u1 Z16 1)⟩,⟨Z864,(R (R Z4817 u12 12) u76 76),Z864,Z864⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5401,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u110 Z2484 110),Z6762,(R u110 Z2484 110),(R u110 Z2484 110)⟩⟩,⟨⟨Z268,Z3874,Z7719,Z268⟩,⟨Z1012,Z4930,Z1012,Z1012⟩,⟨(R u36 Z1833 36),Z5510,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6884,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u1 Z398 1),Z4272,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1195,Z5139,Z1195,Z1195⟩,⟨Z2059,Z5635,Z2059,Z2059⟩,⟨(R u57 Z3034 57),Z7037,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4742 u12 12) u76 76),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 Z1401 28),Z5268,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u36 Z2247 36),Z5866,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3458,Z7279,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,Z7580,(R u65 Z34 65)⟩,⟨(R Z913 u114 114),(R (R Z4835 u12 12) u76 76),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1706,(R Z5434 u91 91),Z1706,Z1706⟩,⟨(R u121 Z2548 121),Z6795,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z3996 u12 12) u76 76),Z7785,(R u7 Z305 7)⟩,⟨Z1056,(R Z4955 u91 91),Z1056,Z1056⟩,⟨Z1914,(R Z5545 u114 114),Z1914,Z1914⟩,⟨(R u119 Z2854 119),Z6902,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R Z464 u12 12),Z4440,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1222,Z5190,Z1222,Z1222⟩,⟨(R u121 Z2112 121),Z5730,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3318,Z7101,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4760 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1464,Z5305,Z1464,Z1464⟩,⟨(R (R Z2294 u76 76) u100 100),Z6273,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3517,Z7326,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,Z7619,(R u65 Z66 65)⟩,⟨(R Z968 u91 91),(R (R Z4866 u12 12) u76 76),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5465 u91 91),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2642,Z6823,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4030 u12 12) u76 76),Z7825,(R u71 Z327 71)⟩,⟨Z1088,Z4984,Z1088,Z1088⟩,⟨Z1963,Z5578,Z1963,Z1963⟩,⟨(R (R (R Z2900 u54 54) u55 55) u64 64),Z6940,(R (R (R Z2900 u54 54) u55 55) u64 64),(R (R (R Z2900 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),Z4572,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u57 Z1248 57),(R Z5214 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u110 Z2163 110),Z5770,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3357,Z7173,Z3357,Z3357⟩⟩,⟨⟨Z772,(R (R Z4779 u12 12) u76 76),Z772,Z772⟩,⟨(R u62 Z1513 62),Z5333,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z6695,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3570,Z7393,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3833,Z7673,(R Z188 u76 76)⟩,⟨(R u28 Z984 28),(R (R Z4885 u12 12) u76 76),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1816 u100 100),(R Z5485 u91 91),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u36 Z2674 36),Z6860,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u7 Z343 7),Z4148,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),Z5052,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),Z5612,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),Z6988,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z628,(R Z4674 u114 114),Z628,Z628⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5233,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2210,(R Z5825 u114 114),Z2210,Z2210⟩,⟨Z3418,Z7233,Z3418,Z3418⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4797 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u127 Z1583 127),Z5370,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 Z2430 127),Z6741,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3614,Z7476,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,Z7542,(R u65 Z21 65)⟩,⟨Z885,(R (R Z4821 u12 12) u76 76),Z885,Z885⟩,⟨Z1659,Z5413,Z1659,Z1659⟩,⟨(R u110 Z2491 110),Z6767,(R u110 Z2491 110),(R u110 Z2491 110)⟩⟩,⟨⟨Z285,Z3878,Z7725,Z285⟩,⟨Z1019,Z4934,Z1019,Z1019⟩,⟨(R u36 Z1837 36),Z5514,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2719,Z6888,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z421 65),Z4286,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1204,Z5145,Z1204,Z1204⟩,⟨(R Z2077 u100 100),(R Z5640 u114 114),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R Z3092 u64 64),Z7060,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u110 Z685 110),(R (R Z4746 u12 12) u76 76),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u28 Z1409 28),Z5272,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2254,Z6013,Z2254,Z2254⟩,⟨Z3472,Z7284,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3757,Z7586,(R u1 Z38 1)⟩,⟨Z926,(R (R Z4852 u12 12) u76 76),Z926,Z926⟩,⟨Z1720,(R Z5439 u91 91),Z1720,Z1720⟩,⟨Z2576,Z6801,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4006 u12 12) u76 76),Z7801,(R u7 Z314 7)⟩,⟨Z1072,(R Z4963 u91 91),Z1072,Z1072⟩,⟨Z1922,Z5549,Z1922,Z1922⟩,⟨(R u127 (R u119 Z2860 119) 127),Z6912,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨Z485,Z4524,Z485,Z485⟩,⟨Z1226,Z5197,Z1226,Z1226⟩,⟨(R u121 Z2123 121),(R Z5739 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3322,Z7145,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4764 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1484,(R Z5316 u91 91),Z1484,Z1484⟩,⟨Z2313,Z6335,Z2313,Z2313⟩,⟨Z3524,Z7347,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,Z7624,(R u65 Z70 65)⟩,⟨(R u28 Z972 28),(R (R Z4871 u12 12) u76 76),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1771 36),(R Z5469 u91 91),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u119 Z2651 119),Z6833,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4042 u12 12) u76 76),Z7843,(R u71 Z331 71)⟩,⟨(R Z1100 u54 54),Z4988,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1977,Z5584,Z1977,Z1977⟩,⟨(R u119 Z2911 119),Z6954,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4596,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u121 Z1271 121),(R Z5218 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u110 Z2173 110),Z5781,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3376,Z7182,Z3376,Z3376⟩⟩,⟨⟨Z782,(R (R (R Z4784 u12 12) u76 76) u91 91),Z782,Z782⟩,⟨(R u62 Z1519 62),Z5342,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6716,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3585,Z7428,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3840,Z7680,(R (R Z192 u76 76) u100 100)⟩,⟨(R u28 Z988 28),(R (R (R Z4890 u12 12) u76 76) u114 114),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u36 Z1821 36),(R Z5490 u91 91),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2679,Z6865,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z363 71),Z4180,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),Z5080,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z5617,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u121 Z2962 121),Z7010,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z644,(R Z4688 u114 114),Z644,Z644⟩,⟨(R u28 Z1344 28),Z5239,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2220,Z5835,Z2220,Z2220⟩,⟨Z3427,Z7244,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4803 u12 12) u76 76) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1595 127),(R Z5376 u114 114),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2443 127),Z6746,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3627,Z7495,Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,Z7549,(R u65 Z26 65)⟩,⟨Z892,(R (R Z4827 u12 12) u76 76),Z892,Z892⟩,⟨Z1680,(R Z5422 u91 91),Z1680,Z1680⟩,⟨(R Z2505 u128 128),Z6777,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z293,(R (R Z3976 u12 12) u76 76),Z7770,Z293⟩,⟨Z1023,Z4939,Z1023,Z1023⟩,⟨Z1871,Z5518,Z1871,Z1871⟩,⟨(R Z2744 u54 54),Z6893,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4319 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1209,Z5163,Z1209,Z1209⟩,⟨(R Z2081 u100 100),Z5650,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7069,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u110 Z696 110),(R (R Z4751 u12 12) u76 76),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5278,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨Z2271,Z6043,Z2271,Z2271⟩,⟨Z3491,Z7295,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,Z7606,(R u1 Z42 1)⟩,⟨Z941,(R (R Z4856 u12 12) u76 76),Z941,Z941⟩,⟨Z1729,(R Z5456 u91 91),Z1729,Z1729⟩,⟨(R Z2586 u54 54),Z6807,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4014 u12 12) u76 76),Z7809,(R u71 Z318 71)⟩,⟨Z1076,Z4969,Z1076,Z1076⟩,⟨Z1928,Z5562,Z1928,Z1928⟩,⟨(R u127 (R u119 Z2865 119) 127),Z6925,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨(R Z489 u76 76),Z4540,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1230,Z5201,Z1230,Z1230⟩,⟨Z2131,Z5748,Z2131,Z2131⟩,⟨Z3331,Z7150,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4769 u12 12) u76 76) u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5320 u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u110 Z2330 110),Z6429,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3545,Z7377,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3806,Z7639,(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,(R (R Z4876 u12 12) u76 76),Z976,Z976⟩,⟨Z1782,(R (R Z5475 u91 91) u114 114),Z1782,Z1782⟩,⟨(R Z2663 u123 123),Z6848,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u7 Z335 7),Z4080,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1123 u94 94),(R Z5015 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1990 7),Z5601,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2935 57),Z6965,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z605,(R Z4628 u114 114),Z605,Z605⟩,⟨Z1288,Z5224,Z1288,Z1288⟩,⟨(R Z2186 u122 122),Z5794,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3385,Z7195,Z3385,Z3385⟩⟩,⟨⟨Z798,(R (R Z4789 u12 12) u76 76),Z798,Z798⟩,⟨Z1565,(R Z5346 u114 114),Z1565,Z1565⟩,⟨Z2402,Z6725,Z2402,Z2402⟩,⟨Z3595,Z7461,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3859,Z7706,(R u7 (R u1 Z206 1) 7)⟩,⟨Z997,(R (R Z4896 u12 12) u76 76),Z997,Z997⟩,⟨(R u36 Z1825 36),(R (R Z5495 u91 91) u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2684,Z6871,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z367 71),Z4216,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1167 71),(R Z5092 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2033,Z5623,Z2033,Z2033⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7016,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z650,Z4724,Z650,Z650⟩,⟨(R u28 Z1350 28),Z5243,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R Z2236 u123 123),Z5848,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3443,Z7266,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z4807 u12 12) u76 76) u91 91) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u28 Z1612 28),Z5383,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2454,Z6751,Z2454,Z2454⟩,⟨Z3651,Z7506,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36786 ok36786)
