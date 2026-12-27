import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s24491 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13422362664) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 8486466144289054965814) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430134467) (lf 666607514862911496) (lf 14430134467) (lf 14430134467)) (lf 3293449)) (node (node (lf 1155211) (lf 125357211287616) (lf 1155211) (lf 1155211)) (node (lf 11215908654132681342992) (lf 9150593976835685220424) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1558297154224275530) (lf 765688905285763084) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260743)) (node (node (lf 7748434236364146507923) (lf 864776894657544220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 137998104920076) (lf 136352328261814) (lf 136352328261814)) (node (lf 13208400238163494748198) (lf 107762072190996) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 12214951990)) (node (node (lf 4228112407) (lf 819749694074175532) (lf 4228112407) (lf 4228112407)) (node (lf 8412634141899923931268) (lf 1130496976098770982) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056439) (lf 972867685371658276) (lf 2056439) (lf 2056439)) (lf 1053942377691824182))) (node (node (node (lf 1335435) (lf 117659287601196) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 963880277192015930) (lf 58827831877675) (lf 58827831877675)) (node (lf 9002984002601856041108) (lf 738665110377365512) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195163)) (node (node (lf 7526974222789667537028) (lf 136353133035596) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1387137825643986964) (lf 1053958869493825620) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123710025195735) (lf 7453250294686092181516) (lf 123710025195735) (lf 123710025195735)) (lf 3391835)) (node (node (lf 954862087519248530) (lf 94561892663336) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106115691372719) (lf 16845537300) (lf 106115691372719) (lf 106115691372719)) (node (lf 2040009) (lf 882790193923620890) (lf 2040009) (lf 2040009)) (lf 15033524320)) (node (node (lf 2617548835) (lf 1008900882987483180) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 16845717546) (lf 14564270277) (lf 14564270277)) (node (lf 8523817079) (lf 118758396592166) (lf 8523817079) (lf 8523817079)) (lf 109960223506504))) (node (node (node (lf 10000343173) (lf 125356405981236) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 119855223881786) (lf 26941055082509) (lf 26941055082509)) (node (lf 999917878962176150) (lf 972852292208689160) (lf 999917878962176150) (lf 999917878962176150)) (lf 3375405)) (node (node (lf 1302667) (lf 14362329174) (lf 1302667) (lf 1302667)) (node (lf 93696104730989123407757334) (lf 9150639026026098540640) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1859683) (lf 6125012668180596998164) (lf 1859683) (lf 1859683)) (lf 3539303)) (node (node (lf 50031738724379) (lf 128649974464552) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953567416) (lf 1130493676758532122) (lf 12953567416) (lf 12953567416)) (node (lf 15906726093) (lf 909820588183601184) (lf 15906726093) (lf 15906726093)) (lf 1116978477548142603)) (node (node (lf 29139809902627) (lf 7822338320538517733428) (lf 29139809902627) (lf 29139809902627)) (node (lf 8634058123378647646346) (lf 16845881406) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2039929) (lf 1071975465952673840) (lf 2039929) (lf 2039929)) (lf 1117015862219309152))) (node (node (node (lf 1368199) (lf 12885426234) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 9150593972437638709312) (lf 3154468903) (lf 3154468903)) (node (lf 123709622509781) (lf 6272559594774731063308) (lf 123709622509781) (lf 123709622509781)) (lf 3359031)) (node (node (lf 3288604689) (lf 15436071014) (lf 3288604689) (lf 3288604689)) (node (lf 35737953558581) (lf 1130504670667014152) (lf 35737953558581) (lf 35737953558581)) (node (lf 195719848542276) (lf 6272631656766815633428) (lf 195719848542276) (lf 195719848542276)) (lf 3408249)) (node (node (lf 15944730714125) (lf 981902372551442472) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 138002265882656) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407411994831) (lf 7453250307880231714852) (lf 131407411994831) (lf 131407411994831)) (lf 9060728872)) (node (node (lf 1026915284114751620) (lf 900819985864540214) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 1130534361910591562) (lf 7449731147) (lf 7449731147)) (node (lf 1040449) (lf 14496235590) (lf 1040449) (lf 1040449)) (lf 109961632350236)))) (node (node (node (node (lf 548883) (lf 14630469672) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 9150566945342316298294) (lf 26940786663461) (lf 26940786663461)) (node (lf 1744981) (lf 675614713043927048) (lf 1744981) (lf 1744981)) (lf 3260685)) (node (node (lf 1155085) (lf 12885934144) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 8486466156383682871372) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066907) (lf 76970511826956) (lf 122610245066907) (lf 122610245066907)) (lf 3195211)) (node (node (lf 10182836931262867980292) (lf 8265006121918684200988) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1414164371814629402) (lf 16845471756) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16040911015) (lf 693636808134836246) (lf 16040911015) (lf 16040911015)) (lf 12885426187)) (node (node (lf 12819095707) (lf 864785690750566444) (lf 12819095707) (lf 12819095707)) (node (lf 47834058006599) (lf 137999849930790) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056419) (lf 91264163119142) (lf 2056419) (lf 2056419)) (lf 136347495383051))) (node (node (node (lf 1597603) (lf 128654404042796) (lf 1597603) (lf 1597603)) (node (lf 96218878664867) (lf 954875276826345530) (lf 96218878664867) (lf 96218878664867)) (node (lf 52232775720983) (lf 747672308155727880) (lf 52232775720983) (lf 52232775720983)) (lf 3211553)) (node (node (lf 139275) (lf 123159530176596) (lf 139275) (lf 139275)) (node (lf 101716973625493) (lf 1026938371241181270) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008928926708973774) (lf 76970511958028) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3539291)) (node (node (lf 1237015) (lf 1053936877918584872) (lf 1237015) (lf 1237015)) (node (lf 105565935550622) (lf 1130494776001740822) (lf 105565935550622) (lf 105565935550622)) (node (lf 1630363545429098570) (lf 6272631660065350516762) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 15704342539)) (node (node (lf 6644097059) (lf 1053936879261270060) (lf 6644097059) (lf 6644097059)) (node (lf 118760746287240) (lf 16844898352) (lf 118760746287240) (lf 118760746287240)) (node (lf 8523800679) (lf 101166478721066) (lf 8523800679) (lf 8523800679)) (lf 1026932871938015243))) (node (node (node (lf 11074117765) (lf 12080627764) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 128651317035066) (lf 130303739125901) (lf 130303739125901)) (node (lf 1108007568553951382) (lf 7969822176946659196936) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3522861)) (node (node (lf 1433735) (lf 136354072559706) (lf 1433735) (lf 1433735)) (node (lf 105015777091735) (lf 1117019159881777254) (lf 105015777091735) (lf 105015777091735)) (node (lf 7181492323) (lf 7231817312605183361044) (lf 7181492323) (lf 7181492323)) (lf 3457387)) (node (node (lf 85232590957989897477251082) (lf 105561572507688) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4765294659) (lf 1130504671874973722) (lf 4765294659) (lf 4765294659)) (node (lf 1941677) (lf 13153894432) (lf 1941677) (lf 1941677)) (lf 98959536488459)) (node (node (lf 55528894308389) (lf 954862085505450036) (lf 55528894308389) (lf 55528894308389)) (node (lf 1495237412451287052) (lf 16845930564) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16711884985) (lf 111063023042616) (lf 16711884985) (lf 16711884985)) (lf 125352782102539))) (node (node (node (lf 9740205138888510980100) (lf 15033172026) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 1035933475868033088) (lf 7449468967) (lf 7449468967)) (node (lf 136904298930391) (lf 81373255860236) (lf 136904298930391) (lf 136904298930391)) (lf 3391803)) (node (node (lf 1543675923) (lf 954848888546983964) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023607) (lf 1130514566271811592) (lf 66524816023607) (lf 66524816023607)) (node (lf 195719848296484) (lf 7453223277486374420500) (lf 195719848296484) (lf 195719848296484)) (lf 3187075)) (node (node (lf 10537353364) (lf 1053962166686400552) (lf 10537353364) (lf 10537353364)) (node (lf 125907840311491) (lf 138004682096672) (lf 125907840311491) (lf 125907840311491)) (node (lf 974947) (lf 855774093315014692) (lf 974947) (lf 974947)) (lf 918828887084204043)) (node (node (lf 1368103) (lf 1035927976698921014) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 16846274670) (lf 14966972619) (lf 14966972619)) (lf 3162371) (lf 119857237147676)))) (node (node (node (node (lf 1138821) (lf 15704342568) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 900825483422728250) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531272257522515988) (lf 82472499068936) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3260687)) (node (node (lf 95118293082253) (lf 125357748158536) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148170899) (lf 1053954471447314508) (lf 12148170899) (lf 12148170899)) (node (lf 1126020317460381850) (lf 7010501415318493364236) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3375445)) (node (node (lf 117108525670547) (lf 954848891365916700) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 1130488178797658132) (lf 1564735) (lf 1564735)) (node (lf 16711999717) (lf 101165136543766) (lf 16711999717) (lf 16711999717)) (lf 13691314252)) (node (node (lf 14966841503) (lf 9150449846254446313516) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821732469624815622) (lf 1130525563401519142) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859763) (lf 101166210285606) (lf 1859763) (lf 1859763)) (lf 1008911876090232843))) (node (node (node (lf 1409359877) (lf 12080070708) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 963886874261880890) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103367511432038939215151174) (lf 91268592222216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162407)) (node (node (lf 385055) (lf 136353669906516) (lf 385055) (lf 385055)) (node (lf 1098977826827436180) (lf 9150593986731289870426) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1004422578034032798) (lf 101164465455116) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3375461)) (node (node (lf 84023517546408279781031942) (lf 98964502642728) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581121) (lf 1130511268676403222) (lf 1581121) (lf 1581121)) (node (lf 130307900137643) (lf 7453250302382673575962) (lf 130307900137643) (lf 130307900137643)) (lf 1106046)) (node (node (lf 15235063971) (lf 9150404814656219037748) (lf 15235063971) (lf 15235063971)) (node (lf 58829979607107) (lf 138003608223792) (lf 58829979607107) (lf 58829979607107)) (node (lf 7986798647) (lf 855785088431358000) (lf 7986798647) (lf 7986798647)) (lf 1117004865827602443))) (node (node (node (lf 13221798021) (lf 116560447045686) (lf 13221798021) (lf 13221798021)) (node (lf 129753983303820) (lf 918839885556187200) (lf 129753983303820) (lf 129753983303820)) (node (lf 66526426882133) (lf 7969849198544423469064) (lf 66526426882133) (lf 66526426882133)) (lf 3260721)) (node (node (lf 1695919) (lf 128657893703776) (lf 1695919) (lf 1695919)) (node (lf 135802505322647) (lf 1130484879457419272) (lf 135802505322647) (lf 135802505322647)) (node (lf 15369789603) (lf 765693303332274196) (lf 15369789603) (lf 15369789603)) (lf 3359091)) (node (node (lf 711654513434574986) (lf 1008916274136809512) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235326147) (lf 1130514567479771162) (lf 15235326147) (lf 15235326147)) (node (lf 1957999) (lf 6272640672762163413028) (lf 1957999) (lf 1957999)) (lf 109960491499560)) (node (node (lf 125905692565667) (lf 9150566944242804670516) (lf 125905692565667) (lf 125905692565667)) (node (lf 130305886822541) (lf 138002265882694) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056429) (lf 7969876249829001691198) (lf 2056429) (lf 2056429)) (lf 136347898544139))) (node (node (node (lf 900799099506311300) (lf 16643981370) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452267) (lf 9150503904843137646664) (lf 16040452267) (lf 16040452267)) (node (lf 136903762026697) (lf 6125012663782550487052) (lf 136903762026697) (lf 136903762026697)) (lf 3522875)) (node (node (lf 10403094675) (lf 85770363011100) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119913) (lf 1130525561388253192) (lf 66524279119913) (lf 66524279119913)) (node (lf 15906676933) (lf 7453232284685629177876) (lf 15906676933) (lf 15906676933)) (lf 1105931)) (node (node (lf 1302559) (lf 123153758814248) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 137999715532836) (lf 125908377215173) (lf 125908377215173)) (node (lf 811059) (lf 7010591500505180471332) (lf 811059) (lf 811059)) (lf 981883684142137396)) (node (node (lf 88858040197222780681601030) (lf 7896071254737473241142) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5839167571) (lf 630578716770140168) (lf 5839167571) (lf 5839167571)) (lf 3252619) (lf 128653330300956)))) (node (node (node (node (lf 1204359) (lf 100067101294636) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 1035933474257109050) (lf 31338833158153) (lf 31338833158153)) (node (lf 117112149942421) (lf 6125057697579801018376) (lf 117112149942421) (lf 117112149942421)) (lf 3211543)) (node (node (lf 112710479093893) (lf 116561923440716) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482805) (lf 9150593983432754987092) (lf 1482805) (lf 1482805)) (node (lf 69825498701911) (lf 7969732107153134878732) (lf 69825498701911) (lf 69825498701911)) (lf 3490133)) (node (node (lf 117110136348821) (lf 1053928083168247836) (lf 117110136348821) (lf 117110136348821)) (node (lf 69823216705591) (lf 1130496974890811412) (lf 69823216705591) (lf 69823216705591)) (node (lf 16711999689) (lf 747682203089240090) (lf 16711999689) (lf 16711999689)) (lf 14362402902)) (node (node (lf 10625756950164884652048) (lf 954857687458938924) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 40136939708425) (lf 1130511270018580522) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007269) (lf 107763280150566) (lf 2007269) (lf 2007269)) (lf 918844284206678088))) (node (node (node (lf 2483134469) (lf 116560312827956) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 116556688949306) (lf 1417261) (lf 1417261)) (node (lf 122610110881943) (lf 828737101985349640) (lf 122610110881943) (lf 122610110881943)) (lf 3309863)) (node (node (lf 1187975) (lf 125358687682646) (lf 1187975) (lf 1187975)) (node (lf 31339772698647) (lf 1053962168028708954) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101313240) (lf 972854491232124940) (lf 15101313240) (lf 15101313240)) (lf 3506533)) (node (node (lf 963857191810515078) (lf 963870381587218472) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592305) (lf 1130525562327777302) (lf 4362592305) (lf 4362592305)) (node (lf 9224435015574619766954) (lf 7969876230037792391194) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 810733704162213916)) (node (node (lf 12013887651) (lf 9150449850652492824628) (lf 12013887651) (lf 12013887651)) (node (lf 129207314784459) (lf 16845832248) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712130743) (lf 13153894448) (lf 16712130743) (lf 16712130743)) (lf 981902375571374166))) (node (node (node (lf 319495) (lf 125356540198966) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 963875881829974080) (lf 3288719403) (lf 3288719403)) (node (lf 53332287332425) (lf 111059801817096) (lf 53332287332425) (lf 53332287332425)) (lf 3391797)) (node (node (lf 2214731789) (lf 136354743648356) (lf 2214731789) (lf 2214731789)) (node (lf 9076626847213796245654) (lf 1130493675550572552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772442819) (lf 81368558338068) (lf 15772442819) (lf 15772442819)) (lf 3506547)) (node (node (lf 981871590588432522) (lf 1026932871938015272) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 46734412128323) (lf 137999849668640) (lf 46734412128323) (lf 46734412128323)) (node (lf 16040943847) (lf 7453232293481722200100) (lf 16040943847) (lf 16040943847)) (lf 125351036780555)) (node (node (lf 125905692565637) (lf 1026919679543509044) (lf 125905692565637) (lf 125905692565637)) (node (lf 129756131000460) (lf 138004682096710) (lf 129756131000460) (lf 129756131000460)) (node (lf 8523604031) (lf 122058542137406) (lf 8523604031) (lf 8523604031)) (lf 98966515908636))) (node (node (node (lf 106507) (lf 116561118134336) (lf 106507) (lf 106507)) (node (lf 35737416622121) (lf 8486466154184659615816) (lf 35737416622121) (lf 35737416622121)) (node (lf 1117015867454570696) (lf 7231817308207136849932) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3350935)) (node (node (lf 12013723795) (lf 810733703289798684) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 1130488178260787212) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892455) (lf 7453250299084138692628) (lf 1892455) (lf 1892455)) (lf 1105960)) (node (node (lf 6375612447) (lf 6715425585324827770924) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311429) (lf 16443015204) (lf 125907840311429) (lf 125907840311429)) (node (lf 2056437) (lf 7969849213937586257956) (lf 2056437) (lf 2056437)) (lf 98964502642699)) (node (node (lf 88859811120685952352403462) (lf 8265042165009354391606) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698586323) (lf 5682263782215928414216) (lf 14698586323) (lf 14698586323)) (lf 3178761) (lf 12080021544))))) (node (node (node (node (node (lf 155653) (lf 13690830888) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 9150548930943806783542) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430134419) (lf 81372987424776) (lf 14430134419) (lf 14430134419)) (lf 3178765)) (node (node (lf 1269899) (lf 126456722931776) (lf 1269899) (lf 1269899)) (node (lf 11215908654132681310224) (lf 1008916276150272072) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1558297154224275482) (lf 828739301008474124) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3342663)) (node (node (lf 1220629) (lf 981870486714007580) (lf 1220629) (lf 1220629)) (node (lf 136352328261812) (lf 1130507969470382092) (lf 136352328261812) (lf 136352328261812)) (node (lf 16040911075) (lf 7969876226739257507860) (lf 16040911075) (lf 16040911075)) (lf 1105978)) (node (node (lf 6375596055) (lf 7084369473998944649260) (lf 6375596055) (lf 6375596055)) (node (lf 8412670170696942895236) (lf 137999849750566) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2023651) (lf 118758262374436) (lf 2023651) (lf 2023651)) (lf 1116992771199516683))) (node (node (node (lf 1597579) (lf 119858310889516) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 1008916274136809530) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1098995421161226388) (lf 7453223270889304653832) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244315)) (node (node (lf 7527046280383705464964) (lf 13691240524) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1387139475112755220) (lf 1117009264277127252) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 123710025195727) (lf 7969759128750899150860) (lf 123710025195727) (lf 123710025195727)) (lf 3440987)) (node (node (lf 954862087049461892) (lf 864785690750451752) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115691372703) (lf 1130525562193559572) (lf 106115691372703) (lf 106115691372703)) (node (lf 136354878750920) (lf 84667093221402) (lf 136354878750920) (lf 136354878750920)) (lf 15301927012)) (node (node (lf 2885984291) (lf 9150611975841031946284) (lf 2885984291) (lf 2885984291)) (node (lf 119310502109321) (lf 1130525563669954602) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121147495) (lf 855777391849898026) (lf 8121147495) (lf 8121147495)) (lf 109959619084299))) (node (node (node (lf 11074084997) (lf 126455917625396) (lf 11074084997) (lf 11074084997)) (node (lf 1351106279510458404) (lf 123153758814266) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 9076798002144061571222) (lf 7010591485112017682440) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391789)) (node (node (lf 1433739) (lf 123159932829786) (lf 1433739) (lf 1433739)) (node (lf 101717107957927) (lf 1053965466563592288) (lf 101717107957927) (lf 101717107957927)) (node (lf 6913040483) (lf 6272586620770541846548) (lf 6913040483) (lf 6913040483)) (lf 3359083)) (node (node (lf 50031738707987) (lf 8456192040) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581246) (lf 1130494776270176282) (lf 1581246) (lf 1581246)) (node (lf 15906726061) (lf 118753161773088) (lf 15906726061) (lf 15906726061)) (lf 85771236130844)) (node (node (lf 29140078370853) (lf 7896125296833490157620) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058124478159274122) (lf 1130525565012131902) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1693419988264353848) (lf 104465953177656) (lf 1693419988264353848) (lf 1693419988264353848)) (lf 123153758814219))) (node (node (node (lf 1122313) (lf 13422362682) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 1008911878103760960) (lf 4228243499) (lf 4228243499)) (node (lf 119311441764553) (lf 6789068428839538032652) (lf 119311441764553) (lf 119311441764553)) (lf 3408183)) (node (node (lf 9731940489) (lf 136355146301546) (lf 9731940489) (lf 9731940489)) (node (lf 31339772813353) (lf 1130507969201946632) (lf 31339772813353) (lf 31339772813353)) (node (lf 195719848542244) (lf 738671705970737172) (lf 195719848542244) (lf 195719848542244)) (lf 3449251)) (node (node (lf 18143888187405) (lf 1035945568885194792) (lf 18143888187405) (lf 18143888187405)) (node (lf 112713432342723) (lf 2007072) (lf 112713432342723) (lf 112713432342723)) (node (lf 1076488969238724782) (lf 93469494558756) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 8456044555)) (node (node (lf 1026919682161262724) (lf 918834384642457654) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6375989319) (lf 16443441240) (lf 6375989319) (lf 6375989319)) (node (lf 991329) (lf 14898937926) (lf 991329) (lf 991329)) (lf 112160655638556)))) (node (node (node (node (lf 548899) (lf 15033172008) (lf 548899) (lf 548899)) (node (lf 31338833174565) (lf 981884782781349942) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933972369477) (lf 6051207670890045292552) (lf 48933972369477) (lf 48933972369477)) (lf 3162383)) (node (node (lf 42334217805837) (lf 116561655005256) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959873587) (lf 9150566957436944203852) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 9395503116) (lf 122610245001371) (lf 122610245001371)) (lf 3375437)) (node (node (lf 10182981046450943836164) (lf 864776898818342940) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1414164371814563866) (lf 1130525561656688652) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16577781927) (lf 6125057705276382412822) (lf 16577781927) (lf 16577781927)) (lf 12886040640)) (node (node (lf 14966579355) (lf 981879282807029804) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 1130514568285077542) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056403) (lf 909818389160394790) (lf 2056403) (lf 2056403)) (lf 8456192011))) (node (node (node (lf 7158066364012550996100) (lf 136350985551916) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 981896874993221690) (lf 129204361732267) (lf 129204361732267)) (node (lf 48934106488855) (lf 6789149491433807593480) (lf 48934106488855) (lf 48934106488855)) (lf 3244321)) (node (node (lf 253969) (lf 125358553464916) (lf 253969) (lf 253969)) (node (lf 1098979476296319140) (lf 1035945570495938646) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1008928926708973726) (lf 909804095509233676) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3318163)) (node (node (lf 10256632915856606773254) (lf 94566456066088) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565935485086) (lf 1130496975025029142) (lf 105565935485086) (lf 105565935485086)) (node (lf 1630363545429098538) (lf 738675004505620506) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 16644104312)) (node (node (lf 11208532131) (lf 1116987274044571692) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 138002265882672) (lf 1663051) (lf 1663051)) (node (lf 8523800663) (lf 7969849217236121141290) (lf 8523800663) (lf 8523800663)) (lf 1053954470104891403))) (node (node (node (lf 13221601413) (lf 12214288438) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 136347898544186) (lf 130303739076749) (lf 130303739076749)) (node (lf 1777753) (lf 7231979435594699227144) (lf 1777753) (lf 1777753)) (lf 3178801)) (node (node (lf 1695879) (lf 14630764634) (lf 1695879) (lf 1695879)) (node (lf 101717107859607) (lf 1117021358905032810) (lf 101717107859607) (lf 101717107859607)) (node (lf 106993846205060452603936802) (lf 693635711173345300) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3539307)) (node (node (lf 85232590957989897410068490) (lf 918844280247222312) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 1130507970409906202) (lf 5033746499) (lf 5033746499)) (node (lf 15906676941) (lf 972885277557686304) (lf 15906676941) (lf 15906676941)) (lf 100064886702120)) (node (node (lf 55528894341157) (lf 8412679166894570913844) (lf 55528894341157) (lf 55528894341157)) (node (lf 182524098150412) (lf 1130522266879852612) (lf 182524098150412) (lf 182524098150412)) (node (lf 1121531563521802424) (lf 118759604551736) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1117021358502264843))) (node (node (node (lf 79791760605864921497911300) (lf 15301640250) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449600047) (lf 9150639008433912496192) (lf 7449600047) (lf 7449600047)) (node (lf 136903762043081) (lf 7969660049559096819724) (lf 136903762043081) (lf 136903762043081)) (lf 3440955)) (node (node (lf 1812111379) (lf 981870486713860124) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136297) (lf 16442785800) (lf 66524279136297) (lf 66524279136297)) (node (lf 15906676963) (lf 7969732111551181389844) (lf 15906676963) (lf 15906676963)) (lf 3219847)) (node (node (lf 10537353356) (lf 1117012562409111592) (lf 10537353356) (lf 10537353356)) (node (lf 125908377182403) (lf 1130494776941264932) (lf 125908377182403) (lf 125908377182403)) (node (lf 974931) (lf 90164651491364) (lf 974931) (lf 974931)) (lf 1026915279751708683)) (node (node (lf 30239321546787) (lf 1053942375476838454) (lf 30239321546787) (lf 30239321546787)) (node (lf 16040714443) (lf 1130534363252768862) (lf 16040714443) (lf 16040714443)) (lf 3187075) (lf 123155772080156)))) (node (node (node (node (lf 1204357) (lf 16643981352) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 963875879145439290) (lf 31338833174537) (lf 31338833174537)) (node (lf 1531270608053633044) (lf 693629111553441800) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293455)) (node (node (lf 112710479126669) (lf 128656283091016) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282388643) (lf 9150548947436481200212) (lf 12282388643) (lf 12282388643)) (node (lf 1826911) (lf 7231862344203410636812) (lf 1826911) (lf 1826911)) (lf 3391829)) (node (node (lf 117110136283283) (lf 9150566931048665137180) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738356244535) (lf 137998641659924) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023753) (lf 107762206408726) (lf 15504023753) (lf 15504023753)) (lf 14227767303)) (node (node (lf 999903581552459926) (lf 864785694911365164) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98531217821735768159698950) (lf 1130534359494672422) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1728691) (lf 7969822193439333613606) (lf 1728691) (lf 1728691)) (lf 1026926274868150283))) (node (node (node (lf 2483101701) (lf 105565196386356) (lf 2483101701) (lf 2483101701)) (node (lf 1053937981860438154) (lf 981901273039798330) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 122610110882003) (lf 7969741112153366380552) (lf 122610110882003) (lf 122610110882003)) (lf 3211559)) (node (node (lf 647199) (lf 14228111444) (lf 647199) (lf 647199)) (node (lf 1098979476296204436) (lf 1008926171754922074) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1843297) (lf 882782497476739084) (lf 1843297) (lf 1843297)) (lf 3391845)) (node (node (lf 118209782145171) (lf 100059450884136) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356228145) (lf 137998776188950) (lf 35738356228145) (lf 35738356228145)) (node (lf 9224444023324234498250) (lf 93468823470106) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 1032203)) (node (node (lf 11476983971) (lf 819754096684089396) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 138004682096688) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986667575) (lf 12348489776) (lf 7986667575) (lf 7986667575)) (lf 112159246762060))) (node (node (node (lf 1105927) (lf 117659958689846) (lf 1105927) (lf 1105927)) (node (lf 1062944631225090188) (lf 9150539929242110165056) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287348809) (lf 107761266884616) (lf 53332287348809) (lf 53332287348809)) (lf 3309873)) (node (node (lf 7600842271574581133446) (lf 136354475212896) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7010591510958326464662) (lf 1130485978969063432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15772475619) (lf 828743699054985236) (lf 15772475619) (lf 15772475619)) (lf 3391859)) (node (node (lf 8043492070650799079562) (lf 1026930672914726952) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161633475) (lf 16845586458) (lf 14161633475) (lf 14161633475)) (node (lf 69826438324327) (lf 747687701318516772) (lf 69826438324327) (lf 69826438324327)) (lf 112159514787880)) (node (node (lf 125906229436579) (lf 981883683269722164) (lf 125906229436579) (lf 125906229436579)) (node (lf 129756131049668) (lf 2007110) (lf 129756131049668) (lf 129756131049668)) (node (lf 2007277) (lf 12751257662) (lf 2007277) (lf 2007277)) (lf 136348771008632))) (node (node (node (lf 109960357789828) (lf 1032250) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819226791) (lf 918844283602698312) (lf 12819226791) (lf 12819226791)) (node (lf 136904298930377) (lf 6272586616372495335436) (lf 136904298930377) (lf 136904298930377)) (lf 3211583)) (node (node (lf 12013707411) (lf 6715389547731715719196) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023593) (lf 1130534357481406472) (lf 66524816023593) (lf 66524816023593)) (node (lf 15906676901) (lf 91269397528596) (lf 15906676901) (lf 15906676901)) (lf 117656804573195)) (node (node (lf 2214846491) (lf 125352782102568) (lf 2214846491) (lf 2214846491)) (node (lf 117111478853765) (lf 1130507971080994852) (lf 117111478853765) (lf 117111478853765)) (node (lf 679987) (lf 828752496087728164) (lf 679987) (lf 679987)) (lf 1026919677798285323)) (node (node (lf 88859811084653856798556166) (lf 8043645207327418089526) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107603027) (lf 630578717843881992) (lf 6107603027) (lf 6107603027)) (lf 3318163) (lf 136349911810076)))) (node (node (node (node (lf 1335431) (lf 11543199788) (lf 1335431) (lf 1335431)) (node (lf 31339370061833) (lf 1053947873035026490) (lf 31339370061833) (lf 31339370061833)) (node (lf 119311307415701) (lf 6272631650169745866760) (lf 119311307415701) (lf 119311307415701)) (lf 3227927)) (node (node (lf 112711552835717) (lf 117661435084876) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638579237) (lf 1008922873220038740) (lf 31339638579237) (lf 31339638579237)) (node (lf 69825498701903) (lf 7231871351402665394188) (lf 69825498701903) (lf 69825498701903)) (lf 3539285)) (node (node (lf 117110136283269) (lf 1116978477951549468) (lf 117110136283269) (lf 117110136283269)) (node (lf 96111964126363120197550110) (lf 137998641790996) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2040037) (lf 765696601867157530) (lf 2040037) (lf 2040037)) (lf 14630469643)) (node (node (lf 10625756967207516225552) (lf 8412679162496524402732) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933166964745) (lf 138000118366250) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007253) (lf 7969876236634862157862) (lf 2007253) (lf 2007253)) (lf 1026930675263766600))) (node (node (node (lf 4630683653) (lf 117659824472116) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 981902372551442490) (lf 26941055131685) (lf 26941055131685)) (node (lf 135804250415255) (lf 74771488702472) (lf 135804250415255) (lf 135804250415255)) (lf 3522857)) (node (node (lf 1302673) (lf 126458199326806) (lf 1302673) (lf 1302673)) (node (lf 34638307581975) (lf 1117012562812010586) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843422) (lf 118756651761676) (lf 1843422) (lf 1843422)) (lf 3539301)) (node (node (lf 963870385950048390) (lf 100064014286888) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953509409) (lf 1130534358420930582) (lf 35737953509409) (lf 35737953509409)) (node (lf 9224444022773874507946) (lf 10335338522) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 819740903416971292)) (node (node (lf 15235113123) (lf 864790092957876276) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 138001460543550) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577781975) (lf 972885277557686320) (lf 16577781975) (lf 16577781975)) (lf 1026940571136852058))) (node (node (node (lf 581639) (lf 128655075131446) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 981890280339488832) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769429) (lf 118756383326216) (lf 66526963769429) (lf 66526963769429)) (lf 3473717)) (node (node (lf 3288473613) (lf 15301853284) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651826838) (lf 1130494775062216712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15772442787) (lf 9932374036) (lf 15772442787) (lf 15772442787)) (lf 3539315)) (node (node (lf 1286173) (lf 112158642372648) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 138000118136864) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943823) (lf 7969741127546529169444) (lf 16040943823) (lf 16040943823)) (lf 126450682626059)) (node (node (lf 125906229436549) (lf 1035926878798266420) (lf 125906229436549) (lf 125906229436549)) (node (lf 1695823) (lf 16443326538) (lf 1695823) (lf 1695823)) (node (lf 69826438225983) (lf 13153910852) (lf 69826438225983) (lf 69826438225983)) (lf 100066027552796))) (node (node (node (lf 221195) (lf 117660629778496) (lf 221195) (lf 221195)) (node (lf 35737416605737) (lf 9150548940839411433544) (lf 35737416605737) (lf 35737416605737)) (node (lf 1117015867454554312) (lf 693631313126834188) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3547567)) (node (node (lf 14161207443) (lf 819740897981153308) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184565) (lf 137998104789004) (lf 136902151184565) (lf 136902151184565)) (node (lf 61029808136231) (lf 909808493555744788) (lf 61029808136231) (lf 61029808136231)) (lf 11543085067)) (node (node (lf 2080595991) (lf 810742494819418156) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 16845668388) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007267) (lf 107763145932836) (lf 2007267) (lf 2007267)) (lf 864791188308672523)) (node (node (lf 127005875298467) (lf 900819989488533558) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295916739) (lf 666607513789169672) (lf 14295916739) (lf 14295916739)) (lf 3211529) (lf 12214255656))))) (node (node (node (node (node (lf 286725) (lf 14227767336) (lf 286725) (lf 286725)) (node (lf 1035927981531652230) (lf 963870384271835190) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698569923) (lf 7969660047360073564168) (lf 14698569923) (lf 14698569923)) (lf 3195149)) (node (node (lf 1400971) (lf 128655746220096) (lf 1400971) (lf 1400971)) (node (lf 1466419) (lf 1117002667207360584) (lf 1466419) (lf 1466419)) (node (lf 1558297154224209946) (lf 855760899175350284) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3490121)) (node (node (lf 46732801122323) (lf 85770363158556) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638576050203) (lf 1130514566540247052) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007335) (lf 9932685332) (lf 15504007335) (lf 15504007335)) (lf 1138746)) (node (node (lf 6375858207) (lf 8412535047308448284716) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 1130507971215212582) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2023635) (lf 122056797306916) (lf 2023635) (lf 2023635)) (lf 105557411708939))) (node (node (node (lf 1335443) (lf 125355869110316) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 1117002666804314170) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1098997070629994644) (lf 90169080578056) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3490077)) (node (node (lf 7527046286980976582794) (lf 117661971955796) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716973740197) (lf 9150566962934502342742) (lf 101716973740197) (lf 101716973740197)) (node (lf 123710025162959) (lf 855760899175481356) (lf 123710025162959) (lf 123710025162959)) (lf 3473755)) (node (node (lf 7822230220957683957892) (lf 981879282806915112) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 864796144030826654) (lf 1130488178931875862) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925227) (lf 10335027226) (lf 1925227) (lf 1925227)) (lf 15436144742)) (node (node (lf 2886000675) (lf 1026915281496997932) (lf 2886000675) (lf 2886000675)) (node (lf 13490495625) (lf 1130534359763107882) (lf 13490495625) (lf 13490495625)) (node (lf 8121147479) (lf 909820588183650346) (lf 8121147479) (lf 8121147479)) (lf 954875280248963148))) (node (node (node (lf 13221568645) (lf 128654940913716) (lf 13221568645) (lf 13221568645)) (node (lf 1351104630041640972) (lf 125352782102586) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1108004270019068054) (lf 828737102924939272) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3457325)) (node (node (lf 1695883) (lf 125358956118106) (lf 1695883) (lf 1695883)) (node (lf 101717107957911) (lf 1117015861346893920) (lf 101717107957911) (lf 101717107957911)) (node (lf 7181475939) (lf 6789095454835348815892) (lf 7181475939) (lf 7181475939)) (lf 3391851)) (node (node (lf 85231410240267290920763402) (lf 1008911876090232872) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581240) (lf 1130496975293464602) (lf 1581240) (lf 1581240)) (node (lf 1941733) (lf 12348489760) (lf 1941733) (lf 1941733)) (lf 94560953106443)) (node (node (lf 55528357437477) (lf 8486421107193269551156) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679437) (lf 1130534361105285182) (lf 1679437) (lf 1679437)) (node (lf 16712130777) (lf 107764488110136) (lf 16712130777) (lf 16712130777)) (lf 1117018059967332363))) (node (node (node (lf 40134926016521) (lf 14227767354) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449468971) (lf 1026926276613275712) (lf 7449468971) (lf 7449468971)) (node (lf 136903762043093) (lf 7010429357724455305228) (lf 136903762043093) (lf 136903762043093)) (lf 3522871)) (node (node (lf 9731932296) (lf 15704506474) (lf 9731932296) (lf 9731932296)) (node (lf 66524279136309) (lf 1130511267736879112) (lf 66524279136309) (lf 66524279136309)) (node (lf 1603336999258325028) (lf 6789140490831622602772) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473785)) (node (node (lf 1279038238836817932) (lf 117656200593448) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111478853827) (lf 2056224) (lf 117111478853827) (lf 117111478853827)) (node (lf 1958125) (lf 7969759141945038684196) (lf 1958125) (lf 1958125)) (lf 810742494416699403)) (node (node (lf 8412526040113556504708) (lf 963870381587251254) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449731143) (lf 16443490398) (lf 7449731143) (lf 7449731143)) (node (lf 991297) (lf 15972810822) (lf 991297) (lf 991297)) (lf 116558702215196)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301640232) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 1008906380545622070) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933972369429) (lf 6124994647185017716744) (lf 48933972369429) (lf 48933972369429)) (lf 3211535)) (node (node (lf 80999653353768227677749252) (lf 117661166649416) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282405043) (lf 1026932873683042380) (lf 12282405043) (lf 12282405043)) (node (lf 1126021967331868874) (lf 972854491231813644) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3457357)) (node (node (lf 10182981059645083369476) (lf 9150485866255372320796) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1414162721943142426) (lf 1130485979774369812) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1108016365720846502) (lf 738672805482364950) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 13422878792)) (node (node (lf 12819095703) (lf 1026915279751823404) (lf 12819095703) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 16443031590) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056371) (lf 972868784883105830) (lf 2056371) (lf 2056371)) (lf 9329164346))) (node (node (node (lf 1089541) (lf 11543756844) (lf 1089541) (lf 1089541)) (node (lf 129204227498147) (lf 1035940071326974010) (lf 129204227498147) (lf 129204227498147)) (node (lf 47834326425623) (lf 747672309632122888) (lf 47834326425623) (lf 47834326425623)) (lf 3277089)) (node (node (lf 253963) (lf 126458065109076) (lf 253963) (lf 253963)) (node (lf 1098979476296319124) (lf 1117010363788755030) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1008928926708908190) (lf 9395634188) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3514795)) (node (node (lf 10256777031044682629126) (lf 918833285130780712) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 864796144030826654) (lf 137998776008726) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1630361895557480490) (lf 7969732114849716273178) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 16644137080)) (node (node (lf 11476967587) (lf 7527091336166825705524) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 2007088) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523800631) (lf 111062083518506) (lf 8523800631) (lf 8523800631)) (lf 1053954472319729740))) (node (node (node (lf 11074183301) (lf 105565330604086) (lf 11074183301) (lf 11074183301)) (node (lf 95119165653132) (lf 7896107289032050409536) (lf 95119165653132) (lf 95119165653132)) (node (lf 53332287348821) (lf 855758700689211400) (lf 53332287348821) (lf 53332287348821)) (lf 3211569)) (node (node (lf 1433759) (lf 125359358771296) (lf 1433759) (lf 1433759)) (node (lf 105015642841239) (lf 1130480481410842632) (lf 105015642841239) (lf 105015642841239)) (node (lf 15504023779) (lf 84672327663636) (lf 15504023779) (lf 15504023779)) (lf 3285391)) (node (node (lf 87421711769747) (lf 954873077803057192) (lf 87421711769747) (lf 87421711769747)) (node (lf 13624713411) (lf 1130511268944838682) (lf 13624713411) (lf 13624713411)) (node (lf 15906676909) (lf 573472) (lf 15906676909) (lf 15906676909)) (lf 105557411561483)) (node (node (lf 88253503491431971867082756) (lf 8486466143189543338036) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130305886871749) (lf 1130525565414785092) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056427) (lf 882809985267433534) (lf 2056427) (lf 2056427)) (lf 128651317035019))) (node (node (node (lf 79174032212100) (lf 15435874362) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452199) (lf 1053947874377547840) (lf 11745452199) (lf 11745452199)) (node (lf 123709622493385) (lf 5682272791614206427148) (lf 123709622493385) (lf 123709622493385)) (lf 3473723)) (node (node (lf 1812127763) (lf 1026906483658653724) (lf 1812127763) (lf 1812127763)) (node (lf 35737953542185) (lf 16845438984) (lf 35737953542185) (lf 35737953542185)) (node (lf 15369789637) (lf 747678905225494548) (lf 15369789637) (lf 15369789637)) (lf 3416479)) (node (node (lf 86321998758028) (lf 119855223881768) (lf 86321998758028) (lf 86321998758028)) (node (lf 117111747322053) (lf 1103475378200330276) (lf 117111747322053) (lf 117111747322053)) (node (lf 974899) (lf 909817289648767012) (lf 974899) (lf 974899)) (lf 1116987273641295883)) (node (node (lf 30239724216359) (lf 100064014319670) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040845519) (lf 5460866824533992112136) (lf 16040845519) (lf 16040845519)) (lf 3195139) (lf 125354795368476)))) (node (node (node (node (lf 1335429) (lf 1032232) (lf 1335429) (lf 1335429)) (node (lf 31339370061861) (lf 981890277923356730) (lf 31339370061861) (lf 31339370061861)) (node (lf 1531272257522401300) (lf 84671522357256) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195157)) (node (node (lf 112711552868493) (lf 136352864600136) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388627) (lf 9150566961834990714964) (lf 12282388627) (lf 12282388627)) (node (lf 53332690034775) (lf 7453223273088327909388) (lf 53332690034775) (lf 53332690034775)) (lf 3424597)) (node (node (lf 99516339626117) (lf 9150593952646429409308) (lf 99516339626117) (lf 99516339626117)) (node (lf 69823350956091) (lf 1103472078591655956) (lf 69823350956091) (lf 69823350956091)) (node (lf 2040039) (lf 10066903062) (lf 2040039) (lf 2040039)) (lf 14228185172)) (node (node (lf 53330676293661) (lf 9150503889449974857772) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646665) (lf 138000118186026) (lf 1646665) (lf 1646665)) (node (lf 9224480056518695862450) (lf 7453340380972290916390) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1116998268757737483))) (node (node (node (lf 4630585349) (lf 109963242962996) (lf 4630585349) (lf 4630585349)) (node (lf 1053936882281627786) (lf 1035944469373550650) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119311441748119) (lf 7453250292487068925960) (lf 119311441748119) (lf 119311441748119)) (lf 3227943)) (node (node (lf 81605370723245044590002182) (lf 119861129461846) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 9150612001129799385178) (lf 1499191) (lf 1499191)) (node (lf 6510338081) (lf 7969876222341210996748) (lf 6510338081) (lf 6510338081)) (lf 3424613)) (node (node (lf 118209782210711) (lf 864791188308672552) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738356228129) (lf 1130514567211335702) (lf 35738356228129) (lf 35738356228129)) (node (lf 9224444023324234498218) (lf 7010591495007622332442) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 1138814)) (node (node (lf 12013854883) (lf 98964502691892) (lf 12013854883) (lf 12013854883)) (node (lf 113813212455107) (lf 1130514569493037112) (lf 113813212455107) (lf 113813212455107)) (node (lf 16712130791) (lf 972878680487821360) (lf 16712130791) (lf 16712130791)) (lf 1026937272333533268))) (node (node (node (lf 73735) (lf 119858981978166) (lf 73735) (lf 73735)) (node (lf 129753983254668) (lf 954868682575216704) (lf 129753983254668) (lf 129753983254668)) (node (lf 66526963769431) (lf 7969876220142187741192) (lf 66526963769431) (lf 66526963769431)) (lf 3326257)) (node (node (lf 1187857) (lf 15033417824) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 1130488177992351752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504007363) (lf 855765297221861396) (lf 15504007363) (lf 15504007363)) (lf 3424627)) (node (node (lf 981871590655615114) (lf 109959619084328) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 15235375299) (lf 1130525562596212762) (lf 15235375299) (lf 15235375299)) (node (lf 61030076833871) (lf 6789149506826970382372) (lf 61030076833871) (lf 61030076833871)) (lf 117656804573224)) (node (node (lf 99517413499013) (lf 9150593965840568942644) (lf 99517413499013) (lf 99517413499013)) (node (lf 129756131049612) (lf 2056262) (lf 129756131049612) (lf 129756131049612)) (node (lf 16779215084) (lf 972881979022819390) (lf 16779215084) (lf 16779215084)) (lf 10469310492))) (node (node (node (lf 109960827576454) (lf 109964048269376) (lf 109960827576454) (lf 109960827576454)) (node (lf 16040452263) (lf 954873080621727816) (lf 16040452263) (lf 16040452263)) (node (lf 1117015867454570708) (lf 6789095450437302304780) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3244351)) (node (node (lf 14161191059) (lf 8043555121041219354652) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719541) (lf 1130484879725854732) (lf 106115288719541) (lf 106115288719541)) (node (lf 15369543845) (lf 7969741118750436147220) (lf 15369543845) (lf 15369543845)) (lf 10469212171)) (node (node (lf 2214846487) (lf 128651317035048) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 1130511269615927332) (lf 125908377247941) (lf 125908377247941)) (node (lf 1666396739890462770) (lf 101166076067876) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1053941275965161483)) (node (node (lf 88859811120682653817520134) (lf 8486367065097252634678) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107619411) (lf 7231754255613330292744) (lf 6107619411) (lf 6107619411)) (lf 3326211) (lf 10470015004)))) (node (node (node (node (lf 1597575) (lf 105564659515436) (lf 1597575) (lf 1597575)) (node (lf 10920724719606218145828) (lf 1116998268757737530) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1098997070630109380) (lf 738665108900970504) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3277079)) (node (node (lf 112711552966797) (lf 119860458373196) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387139475112869924) (lf 1026937271729553492) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 52232909938767) (lf 7453232280287582666764) (lf 52232909938767) (lf 52232909938767)) (lf 3359063)) (node (node (lf 810733704834072708) (lf 810742494416699432) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 96114251527134608588390430) (lf 1130507970007253012) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1876169) (lf 828746997589868570) (lf 1876169) (lf 1876169)) (lf 15033491552)) (node (node (lf 10625756967207516209168) (lf 9150566939844758159404) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 48933166948361) (lf 1130514568553513002) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007221) (lf 11140644902) (lf 2007221) (lf 2007221)) (lf 1035937874518523976))) (node (node (node (lf 4630814725) (lf 119858847760436) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 117656200593466) (lf 26941055131661) (lf 26941055131661)) (node (lf 122609976631447) (lf 909801896485978120) (lf 122609976631447) (lf 122609976631447)) (lf 3195179)) (node (node (lf 1433745) (lf 128657222615126) (lf 1433745) (lf 1433745)) (node (lf 93694038668630720082395158) (lf 1026943868799320160) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101313240) (lf 5682272796012252938260) (lf 15101313240) (lf 15101313240)) (lf 3359079)) (node (node (lf 963870386419851398) (lf 105557411708968) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362477601) (lf 134700509429786) (lf 4362477601) (lf 4362477601)) (node (lf 1941739) (lf 909817289648668704) (lf 1941739) (lf 1941739)) (lf 1026906486276390940)) (node (node (lf 8338730055520019054755) (lf 7896107282434980642868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634004080183119200394) (lf 1130514569895690302) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781943) (lf 573488) (lf 16577781943) (lf 16577781943)) (lf 1053962168901124186))) (node (node (node (lf 1122439) (lf 136351656640566) (lf 1122439) (lf 1122439)) (node (lf 4228259887) (lf 8412724209487914467392) (lf 4228259887) (lf 4228259887)) (node (lf 66526426865737) (lf 122054918258696) (lf 66526426865737) (lf 66526426865737)) (lf 3506485)) (node (node (lf 2214731785) (lf 128658296356966) (lf 2214731785) (lf 2214731785)) (node (lf 9076653868811560468630) (lf 1130496974085505032) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8634112179769926238370) (lf 972858889278324756) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3252619)) (node (node (lf 18143888236565) (lf 1026937269984591912) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530505183301) (lf 16844718112) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040943791) (lf 765702099828031524) (lf 16040943791) (lf 16040943791)) (lf 128652189450280)) (node (node (lf 810742502000967812) (lf 1116991672091082804) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5302214727) (lf 16845979722) (lf 5302214727) (lf 5302214727)) (node (lf 1040505) (lf 118760409858116) (lf 1040505) (lf 1040505)) (lf 10469457948))) (node (node (node (lf 352267) (lf 119859653066816) (lf 352267) (lf 352267)) (node (lf 91880723694654925561987088) (lf 963880279876485192) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1794139) (lf 84671790792716) (lf 1794139) (lf 1794139)) (lf 3162439)) (node (node (lf 12013756563) (lf 7084369465202851627036) (lf 12013756563) (lf 12013756563)) (node (lf 105565532897460) (lf 1130494775330652172) (lf 105565532897460) (lf 105565532897460)) (node (lf 13208400242012121219142) (lf 972858889278455828) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 12080701492)) (node (node (lf 4228112411) (lf 7896017206044386557996) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172896167502018) (lf 1103500666968145956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2007251) (lf 7969876235535350530084) (lf 2007251) (lf 2007251)) (lf 918834388870463542)) (node (node (lf 127005875364007) (lf 918834387998048310) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295916691) (lf 6051198663690790535176) (lf 14295916691) (lf 14295916691)) (lf 3227913) (lf 475176))))) (node (node (node (node (node (lf 286739) (lf 14362001448) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 8265123229802647207990) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569875) (lf 5682272789415183171592) (lf 14698569875) (lf 14698569875)) (lf 3244301)) (node (node (lf 1663115) (lf 136352327729216) (lf 1663115) (lf 1663115)) (node (lf 3691421747) (lf 954875279644983372) (lf 3691421747) (lf 3691421747)) (node (lf 1558295504352788506) (lf 882782497342226444) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162443)) (node (node (lf 46732801187861) (lf 8043645193033766928412) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629418) (lf 16442818572) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16577847527) (lf 118757188632596) (lf 16577847527) (lf 16577847527)) (lf 12886007872)) (node (node (lf 10671579287) (lf 819749698637578284) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172896167501956) (lf 1130511269750145062) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2023603) (lf 828753594659766310) (lf 2023603) (lf 2023603)) (lf 119856096297018))) (node (node (node (lf 1597587) (lf 126455380754476) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 109959619084346) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1761367) (lf 7969732104954111623176) (lf 1761367) (lf 1761367)) (lf 3178785)) (node (node (lf 7527046286980775231620) (lf 119860995244116) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716973740181) (lf 8486529212276024311894) (lf 101716973740181) (lf 101716973740181)) (node (lf 123710025162911) (lf 882782497342357516) (lf 123710025162911) (lf 123710025162911)) (lf 3490139)) (node (node (lf 954862087519248516) (lf 1008900880973791272) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105565935550638) (lf 137998775877654) (lf 105565935550638) (lf 105565935550638)) (node (lf 61030076604459) (lf 972862187813208090) (lf 61030076604459) (lf 61030076604459)) (lf 15435874315)) (node (node (lf 3422871587) (lf 1035922480751755308) (lf 3422871587) (lf 3422871587)) (node (lf 14564270217) (lf 138001460478000) (lf 14564270217) (lf 14564270217)) (node (lf 8121147447) (lf 972870983906361386) (lf 8121147447) (lf 8121147447)) (lf 1026932874287022156))) (node (node (node (lf 10000375941) (lf 136351522422836) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 126452293746746) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108007568621101206) (lf 101164197019656) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3506477)) (node (node (lf 1302663) (lf 128657491050586) (lf 1302663) (lf 1302663)) (node (lf 105015777091751) (lf 1053968765098475622) (lf 105015777091751) (lf 105015777091751)) (node (lf 6778806339) (lf 7010456383720266088468) (lf 6778806339) (lf 6778806339)) (lf 3441003)) (node (node (lf 85232590831888008332066826) (lf 1116998268757737512) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 137999044444186) (lf 1597507) (lf 1597507)) (node (lf 1941709) (lf 972881979022753824) (lf 1941709) (lf 1941709)) (lf 94567328481320)) (node (node (lf 29139809902597) (lf 918833288486420532) (lf 29139809902597) (lf 29139809902597)) (node (lf 42336231399437) (lf 16443277380) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130745) (lf 12348604472) (lf 16712130745) (lf 16712130745)) (lf 125352782102535))) (node (node (node (lf 9740061023700435124228) (lf 14362001466) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4228243495) (lf 9150620994035402981440) (lf 4228243495) (lf 4228243495)) (node (lf 123709622509769) (lf 666609715362562060) (lf 123709622509769) (lf 123709622509769)) (lf 3359035)) (node (node (lf 1204243) (lf 16644030584) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 137997836664840) (lf 35737953558569) (lf 35737953558569)) (node (lf 1603336999258325028) (lf 738671707447132180) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539321)) (node (node (lf 86322065875085) (lf 1008926169741606952) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289283) (lf 138003608223776) (lf 117111747289283) (lf 117111747289283)) (node (lf 1949932) (lf 828752495148138532) (lf 1949932) (lf 1949932)) (lf 864785690750451723)) (node (node (lf 1026919682631049348) (lf 981884780365168694) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7449862223) (lf 16846143582) (lf 7449862223) (lf 7449862223)) (node (lf 794689) (lf 122060286967896) (lf 794689) (lf 794689)) (lf 117658213859356)))) (node (node (node (node (lf 1106053) (lf 15435874344) (lf 1106053) (lf 1106053)) (node (lf 31339370061863) (lf 1035927978309894198) (lf 31339370061863) (lf 31339370061863)) (node (lf 1531272257522516036) (lf 675614714117668872) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3244303)) (node (node (lf 81000833945388945089052676) (lf 123158724870216) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170915) (lf 1035940072937799756) (lf 12148170915) (lf 12148170915)) (node (lf 1126021967331868826) (lf 6272631652368769122316) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3490125)) (node (node (lf 99516339626131) (lf 918820094346887196) (lf 99516339626131) (lf 99516339626131)) (node (lf 11584834533905444192282) (lf 1103466581033435156) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1892581) (lf 747680004737122326) (lf 1892581) (lf 1892581)) (lf 13422911560)) (node (node (lf 14966579351) (lf 94566456180780) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 16845684774) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859795) (lf 7010591501604692099110) (lf 1859795) (lf 1859795)) (lf 900825483422728203))) (node (node (node (lf 872488965) (lf 100067638165556) (lf 872488965) (lf 872488965)) (node (lf 783720904639398026) (lf 112158642372666) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 52232641372183) (lf 7453232278088559411208) (lf 52232641372183) (lf 52232641372183)) (lf 3195173)) (node (node (lf 253959) (lf 128657088397396) (lf 253959) (lf 253959)) (node (lf 9002839869819446395028) (lf 8412724223781565628506) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008928926440472734) (lf 972854491231944716) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3342691)) (node (node (lf 10256777044239291965446) (lf 963869282075574312) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015575691422) (lf 1130507970141470742) (lf 105015575691422) (lf 105015575691422)) (node (lf 131407546245323) (lf 765696602269892634) (lf 131407546245323) (lf 131407546245323)) (lf 1032199)) (node (node (lf 12013838499) (lf 8412535051706494795828) (lf 12013838499) (lf 12013838499)) (node (lf 58829979639883) (lf 2056240) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798679) (lf 8191264189316566958122) (lf 7986798679) (lf 7986798679)) (lf 1117004866834595916))) (node (node (node (lf 13221666949) (lf 109963377180726) (lf 13221666949) (lf 13221666949)) (node (lf 129753983303844) (lf 900825487046672448) (lf 129753983303844) (lf 129753983303844)) (node (lf 48934106603593) (lf 104462731952136) (lf 48934106603593) (lf 48934106603593)) (lf 3244337)) (node (node (lf 1695903) (lf 126458870415456) (lf 1695903) (lf 1695903)) (node (lf 105015642742935) (lf 1103463281693196296) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789635) (lf 7969687075554907602964) (lf 15369789635) (lf 15369789635)) (lf 3482023)) (node (node (lf 120407060603027) (lf 963880277192015912) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161584323) (lf 137999044624410) (lf 14161584323) (lf 14161584323)) (node (lf 15906480301) (lf 14496235552) (lf 15906480301) (lf 15906480301)) (lf 109960223064104)) (node (node (lf 99517413499043) (lf 963869284760207412) (lf 99517413499043) (lf 99517413499043)) (node (lf 112713566560397) (lf 1130534361507938372) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056411) (lf 107764890763326) (lf 2056411) (lf 2056411)) (lf 128652189614186))) (node (node (node (lf 900799099506311300) (lf 15704342586) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226795) (lf 1116998269160849472) (lf 12819226795) (lf 12819226795)) (node (lf 136904298930389) (lf 6051225687487578062860) (lf 136904298930389) (lf 136904298930389)) (lf 3506491)) (node (node (lf 10134659219) (lf 1053928081825529884) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023605) (lf 1130522262853320712) (lf 66524816023605) (lf 66524816023605)) (node (lf 15369789605) (lf 747678906701889556) (lf 15369789605) (lf 15369789605)) (lf 3383707)) (node (node (lf 10537304204) (lf 1026943867054456872) (lf 10537304204) (lf 10537304204)) (node (lf 125907840344261) (lf 1130496975964553252) (lf 125907840344261) (lf 125907840344261)) (node (lf 811091) (lf 972867685371478052) (lf 811091) (lf 811091)) (lf 94567329153068)) (node (node (lf 56628540153895) (lf 7379562420672666271798) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728595) (lf 5682227753418909384712) (lf 1728595) (lf 1728595)) (lf 3227907) (lf 126454307012636)))) (node (node (node (node (lf 1597573) (lf 98967589650476) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 1008911876090232890) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311307530389) (lf 9127067656) (lf 119311307530389) (lf 119311307530389)) (lf 3162391)) (node (node (lf 95118293049477) (lf 13422805064) (lf 95118293049477) (lf 95118293049477)) (node (lf 819754100241744018) (lf 981901275455766612) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 69825498701915) (lf 90169349013516) (lf 69825498701915) (lf 69825498701915)) (lf 3473749)) (node (node (lf 117108525670533) (lf 1008892086894460956) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956087) (lf 1130494775867523092) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892553) (lf 118757322850326) (lf 1892553) (lf 1892553)) (lf 14227767307)) (node (node (lf 10625612834976808796176) (lf 8412670155297269645356) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933166964805) (lf 1130507971483648042) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040053) (lf 882796791127900198) (lf 2040053) (lf 2040053)) (lf 105561572507659))) (node (node (node (lf 1409392645) (lf 112162266251316) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981793255562) (lf 1117009263874179130) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 135804653084887) (lf 93467615510536) (lf 135804653084887) (lf 135804653084887)) (lf 3260711)) (node (node (lf 1187979) (lf 123159664394326) (lf 1187979) (lf 1187979)) (node (lf 34638441930775) (lf 9150639022727563657306) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101313240) (lf 9395814412) (lf 15101313240) (lf 15101313240)) (lf 3457381)) (node (node (lf 819742003734659206) (lf 918834384642424872) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356162593) (lf 16845553686) (lf 35738356162593) (lf 35738356162593)) (node (lf 9224444023324234301610) (lf 101165404979226) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 85771235426332)) (node (node (lf 15235080355) (lf 8265006135112823734324) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 16443179064) (lf 129206375243971) (lf 129206375243971)) (node (lf 16712130775) (lf 972881979022753840) (lf 16712130775) (lf 16712130775)) (lf 1117009263874179083))) (node (node (node (lf 188423) (lf 123157516910646) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 9150548936441364922432) (lf 1433647) (lf 1433647)) (node (lf 66526426882121) (lf 9127378952) (lf 66526426882121) (lf 66526426882121)) (lf 3375413)) (node (node (lf 1140957193) (lf 128658162139236) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 137997836353544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007331) (lf 882786895388737556) (lf 15504007331) (lf 15504007331)) (lf 3473779)) (node (node (lf 981870491076804746) (lf 954875276826345512) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1613893) (lf 1130534358689366042) (lf 1613893) (lf 1613893)) (node (lf 69826438324303) (lf 747687702794911780) (lf 69826438324303) (lf 69826438324303)) (lf 119856096297000)) (node (node (lf 125906229502117) (lf 1008905281033994292) (lf 125906229502117) (lf 125906229502117)) (node (lf 1062962225558880396) (lf 138003608223814) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735103) (lf 118760007204926) (lf 8523735103) (lf 8523735103)) (lf 94568469331996))) (node (node (node (lf 1138699) (lf 112163071557696) (lf 1138699) (lf 1138699)) (node (lf 16040583343) (lf 8412679177889687191624) (lf 16040583343) (lf 16040583343)) (node (lf 1117012018962530504) (lf 7010456379322219577356) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3277119)) (node (node (lf 10403111059) (lf 7527082315773431414812) (lf 10403111059) (lf 10403111059)) (node (lf 136901614297269) (lf 1103466580496564236) (lf 136901614297269) (lf 136901614297269)) (node (lf 9003074083391570215076) (lf 765693303735009300) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 10470121500)) (node (node (lf 4228128799) (lf 136347898544168) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289221) (lf 137999715713060) (lf 117111747289221) (lf 117111747289221)) (node (lf 2023669) (lf 7453340379872779288612) (lf 2023669) (lf 2023669)) (lf 1116991671687872523)) (node (node (lf 88859811120685952419553286) (lf 7896107283534492270646) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430150867) (lf 76974940848136) (lf 14430150867) (lf 14430150867)) (lf 3547567) (lf 11543085096)))) (node (node (node (node (lf 1204363) (lf 116559775957036) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 105561572507706) (lf 1400875) (lf 1400875)) (node (lf 1098997070630109332) (lf 6789140484234552836104) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3293463)) (node (node (lf 6346382602072256233604) (lf 128656551526476) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1387139475112869908) (lf 1035944470984310868) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 69825364451415) (lf 7010528436916257636364) (lf 69825364451415) (lf 69825364451415)) (lf 3359067)) (node (node (lf 954848892909928580) (lf 819749693805658152) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96114251522628260181950494) (lf 16442884116) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16711983305) (lf 855768595756744730) (lf 16711983305) (lf 16711983305)) (lf 15033171979)) (node (node (lf 1335331) (lf 8412724198492798189612) (lf 1335331) (lf 1335331)) (node (lf 1477229061188665412) (lf 16443064362) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 2023543) (lf 972868784883286054) (lf 2023543) (lf 2023543)) (lf 1117002668079775816))) (node (node (node (lf 9463472261) (lf 123157382692916) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 1008926169741606970) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108007568621101266) (lf 9127198728) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3244331)) (node (node (lf 1695889) (lf 136353804124246) (lf 1695889) (lf 1695889)) (node (lf 93696104730989123407855654) (lf 1035951068054077536) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843416) (lf 6051207677487115059220) (lf 1843416) (lf 1843416)) (lf 3408231)) (node (node (lf 1269787) (lf 119852807700520) (lf 1269787) (lf 1269787)) (node (lf 12953567416) (lf 137999044313114) (lf 12953567416) (lf 12953567416)) (node (lf 15906726117) (lf 909818389160312864) (lf 15906726117) (lf 15906726117)) (lf 1053928084040663068)) (node (node (lf 1351717) (lf 900818889976905780) (lf 1351717) (lf 1351717)) (node (lf 8634058124478226456714) (lf 16443228222) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16577650871) (lf 14496235568) (lf 16577650871) (lf 16577650871)) (lf 1117012562409111563))) (node (node (node (lf 1237127) (lf 12214845494) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 8634085138372831739968) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769417) (lf 130851011411976) (lf 66526963769417) (lf 66526963769417)) (lf 3522869)) (node (node (lf 3288473609) (lf 136354877866086) (lf 3288473609) (lf 3288473609)) (node (lf 1515577) (lf 137997836484616) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 6125057704176870785044) (lf 1876069) (lf 1876069)) (lf 3375481)) (node (node (lf 18143888236557) (lf 116556688949288) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042054213) (lf 138001460477984) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911055) (lf 7010528450110397169700) (lf 16040911055) (lf 16040911055)) (lf 136347495235595)) (node (node (lf 1026919682631049378) (lf 864791188308705334) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 6375989323) (lf 1130525565817438282) (lf 6375989323) (lf 6375989323)) (node (lf 1040481) (lf 130855037943876) (lf 1040481) (lf 1040481)) (lf 105563585773596))) (node (node (node (lf 614411) (lf 123158187999296) (lf 614411) (lf 614411)) (node (lf 11215841098488869093392) (lf 9150566955237920948296) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232909840411) (lf 7969687071156861091852) (lf 52232909840411) (lf 52232909840411)) (lf 3227975)) (node (node (lf 14161240211) (lf 819740902544556060) (lf 14161240211) (lf 14161240211)) (node (lf 136351858475188) (lf 1130496974353940492) (lf 136351858475188) (lf 136351858475188)) (node (lf 13208400242012121219110) (lf 101165002326036) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 12214919222)) (node (node (lf 6375596059) (lf 810742499382820908) (lf 6375596059) (lf 6375596059)) (node (lf 7822338331541218279556) (lf 1130525563267301412) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2007219) (lf 11006427172) (lf 2007219) (lf 2007219)) (lf 981884783653765174)) (node (node (lf 819750800901554310) (lf 954863185017077814) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698602707) (lf 6124985639985762959368) (lf 14698602707) (lf 14698602707)) (lf 3260681) (lf 12885426216))))))
set_option maxRecDepth 524288 in
private def p24491 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bc74b87f715ea09dc57c8b251cda3a842e68327065e0cc406781910ac614245948b811db22e4402b82590502395e1f18b8882ab09dc0b48e5700c20b1c729832f03fe030400a809f02aa1f5a72bc16916b22d0c58b815d0fad2be60c682c9065d2bd674b8277031239dc197832b004a004c16382f500e62b6c0ee821716d524960788e76903702ec0608e5682ab055440d8af502ba2be240dc16302be2c420aacb13167e058457d40af815e3a5c13b8073002639dc3fb820902a901ce02e85cd00da01cc05f85170ac5055640d85cf1046010c7628b4102821f5a057c0af1d2e39b474f8155002639dc750892511ea08447718ad7009201340b58acd15a2058c3eb4e6780be063473341559cda055473b8ea11d2e3a7c057892511ea084477181e715a93a3e2e68ea90ac5079e2bc85cf0b1620b4411881b0bba050441587d70b9205a4154812303ce13d420e492595ba08443fb48f584ee096c02c85cd034a3a3c1ed856309f2383c75c41559d2e09dc74f80af04b607a402c8e6d0b9e16342e6858b004a007c0138edd0176033c0c681910ac60f0c27c81550312027c75081011dd63b8c49288f49dd70aa40ee49258b9e173449289291cb20ebc7654155803e009c2e785cd019e0f0c012825b03d201642c6858b029a3a84080810f03ba3b8c49289291cb20ebc0aa4edd804e007c0128e9704ee3a7c057825b03d2016473685cf0b9a0cbc195833105ea0774771892512521d1472d83db075e158c1e184f902ab3b2c5ce40af9d2e09dc12d8e6d0b9e05c40558e13065e0cac15a82c906620bd459280831c8205540128019002603c40b781dd1cf23b8c74980ae9dab2d840ba8b349da30a2476a4b259da22c940b98b269c2705c45ad817302ea2d147568b2a8be3010c70945eb80b2097c05a860f0be218d430585eb0c963b72774c08504de173411982370472067c7474edd9dba397a773c6dd0c693b960958b2a9dc708241088ad89dc318ac76fc6dd0bf93a2602c82111d113b6606a80df15b6017476c4edd856a0c9c19882829db7015c05a865302613b6606f80db15b639a457e4ed78b9e109c21784b117213b5614e8e310611199e37786669da70d341ec4a6d819e0cba535ca6b0bba29b2768c17502f62cfa767cb8b09f62f42766c6eb0c09396672c827e9cdf15d473786b09d972e2c5748eb901be383a301c0b5011e182c37486029d93020401f809e9d8f017c0378ec5807e01040b64ec387c20f945e84ec18c1e02d275fc6dd0cfd3af602c805b17113aee0cf82369d7306940f94eb78b1a160416c8e7a9d6b0d2c21783929d67009411b4eb184de08da72ec08116ba05cc0ba8b471cba2cb2757c3e517513ab60418e5c9d57019c001812a9d530f6c140464d811a09f430286eb0c993a9e020806c96df015c09548f582d6173c57f8b6f168a2d6c5ce8ba30482057c23f88f49d4b194c05a4ea38dba186a329c61b0dba183a140c0b50c260a042f9c5f30ca53a8603d807d16893a7e06f8aec9d3b1ba430b4e9b84e6018416381fe9d3302ec7234e978ba2159a5bacb7515b20e645bb4e95856a0cc47434e939c1a09f2748c43f02713a3e12d8059016a396c30783310be20c9c31a82b503e13a360ff82b502553a2e13982d89d1300c40334e8784fa38340f84e858ba217341288255010a09bc741c1ad046d19f6374867c9d03189c0cc4e7f8b9e39f604181549cf70d141934e73834a39ca73cc0e300d939de0c48e409ceb03bc09b4e7380b2084409581f10c3a1b3431b4e718256019c30b86e90bf104260cb81090c52185637586149cdf1bbc3684e6d8b9a398e0428e629c0b021c7024e6b8be618e2734c03f00d91b1637686c49ccf0b2409b4e658c7202d42f986129cbb173c72e4e6384de08ca0efc1df002a079a730c3a31c9902be05880af1cbf06940f84e5d81ee056272dc27d1cb302d432586e90c15395e023809e9cab0f8c5ec4e53817602f41974e5180c209cc0d581fe9c9f063409b4e4d80ba01ca725c06104e606ac1004e49817a391e1a2832a9c8b17744164e43802e00a40ee4e418b9e0ca60418158864f0ca406683269c7f173413b8563019e0caa332c59b06da10722fbc5f70cc938c671886669c7b166c23285ca9c7706d40db85948cb31bb432c4e398b3a38e2218c5af071610c271cc28d055938de0c8832b01a212ba71ac5b90b2e0be42e54e33835e00aa330c6ef0cc138c637786569c5f0fcc20846d58daa15d234ac6e30d2938b635386ad0cdd38ae348869f8dde1a7a714c5770ba9389e0a0830c9c4b120c2ba86a30dc61b5234ec6ef0d39388e1fa84829c4315942ea4e1f804a009c26e4e1d84da08c270dc54b06ea0f4a70cc44f1c2f0fc42074e158026009c1bf4cb5996a09046dd4e1380ba0e9c0394e11823a00940f14e0f84fe383631886e90c95382e05d80bf0959382634086cd0c39381e06280cb005506be0d781b10b2938161f483c29c070aa408e4e0187da034a6ffc05d00d937f6077811e888f17345244441888e161422044ab95d211fc57844a98956033c2544dfb83b6074c0154df98b1615f42ea4df7836608ba359c6ed0d6537d62c5857d1be7153c2ea4df18b2616140c3818905ad37be1d6848681ff03fc0a94ded87f60ff40154deb836609b41034de988a60e7a10ec1ef05ce08721cfc38b073d) (q (ReplayFast.packedGroup 6 0x1824724808d15f90c7e7878beb0c0e2cb418f460780fa2e8218fc31f0c0b3c3c5d0431f9e562c0c103818902e2015418f80031d5204ac1318ea4863f3cac5f58b03040e06240b880cf019a031c06080550b9e173418f8157004a009c07383c30256187436686110d0202d41318201177a13e475a8bba863f018c79a81891626056c5f58b03040e04fc776817100aa02d4305860f0c22181c37486dd0d9a1814313861b0cee08f4110812f16ba2e9c0cc8499063d2c4e1318259174d181e581820702e20154305860f0dd21b74313861b025603a43038f270bce0662303cafb1c922c4a302c0d717d62c0c103818902e2015404686070c0a1b74375861b0c1a04bc05a842f04c62eea5f5c18b17cd2c0e581818b056a1dec5c88f0f174604fc77680cf019a031c06085cf0b9a07fc0148f1f07862fac2938bde96071dec0c48171019e033406080550b9e17345818f15170a2d6472b8b2f17023b6411b8239005206b41e18b6b171601fc5c1833704ba085c72d4b2f8ef6395c1038189170a3c5409f8eed02e2033c06680550b9a01f413180b50c1e1b7433f8b2f1716149c5c9856309f23ad45c44e55805e00c457e8e49162d2cbe3bd8e57040e033c06080550b9e17341e18b89068e0d34217838d07322e1a581cb03165b0f9c78f8e5496073c3c1038189165a19fc34086dd0d9a183c30e8b2f172e2c0c1328f1f17892cbe596867f0dba183c787817100aa3cb45ad80dd165e01fc78f80b5174b09ac5d24f2d965a19fc36e860f02e2015403e82631e5602d259dc33705052cc65de82b717692cb65968b2f9e1e0ad4103818b03123ab40b880cf019a031c06080550b9e16042e6858b03fe009401481570786056c5b08bbd173a037403e8263016a182c3748627032e2f442248317062610bc51e4b2d9e1e0ad4103813f1dda03340638055165a149c10284f91d6a2e6a596c2b5040e03340638055040a13e475a8f1f17b1081e3bd813f1dda062c0c48ead02e201545948b27165e2ce478780dd1e5a2cac03e8263016a183c36e867f165a0ad41038b350a4e2cea103c0cf019a031c06080550b9e17341e18b3300520d1c1a68207166213e41c7c399071d2cb6756818b16723cb40c48b2f0ef62ca47878b2b04c62c9c06e817100aa01f405a86110d9a19dc5968337063a176c59dcb3b1e3f033c06685cd0f0b14242b1477b9d5a062478f8b2f04ce2c9c06e87850b1a16040f482dd00aa0d0c5968211066e1dec7994f1f80c63c7c79ac0dd1d3e2d7278fc7851d5a06242c6858103d20b7409f8eed031605c406780cd00aa3cd4108820d174e2ec45ae8b711e3e1b3430e862d1e6e3ce47934f358f0a05c479a82671ce13aee06680c10b9a397c0f88eab9d762d6a738c0551d561aac31c81f1000e00147384eab80aa180430f8eaa9e6b1e1475681890b1a16040f482dd031605c406080550b9e3aa45af8bc301ba019c2fc85fd0bfe1ba436e86cd0c2e18ac79b812b025e282c07384991e693ce62e78a0b062a279a79bc62d0c3a05c406080550b9e04ac09780e7092a3cd60ab815b03313cae06e8b649e4f05c406080550b9e04ac0cb80e71e4d1e160c4878505763cac790c211174d1e160c48ead00aa2c9c59780dd04ce0d0c7908211066e3ccc3c283190f2d3cce7568b2703122cbc19b818b16723cb40b88f31816a3cbe30586e90c960a0a796c3e316653cae0c4805505763aa45af80dd00ce17e4374860b0c2e2c0c794c25b174d3c9e0ad8156960706240c58bc302e201545818b1d01d204b42178bba9e4b0f7c05a4b0383122d7c06e818b178605c402a8e49160601e405a8f2387c62f52790cba705762cb278fc261034a01f42e686110c6e02d40fc84f90aaa158c72a8bea9d4705147838ea30c452dc62e68b71172a3a0e0428e829e3b017c0c7843902713c6e1e18baa9e3306b41284f1781de399a78ac0dd16b13c4e07580e916863ab45944b2582e239fc5924f11972a0c145d34f0f810a3c0a786cee1032d3a6e0d58e9a9c9f03bc02f8e4e9e0f03b40954f058ba20952781c5cd1e0523962ee88e49ddb3bec7828eed1e0d19a637686689e17015406e8175032e04ac784cea30c553c1e1a28f058b9a23942f088849da30c547684f03836609b411b4eed85f23bb23f8c845115e041c3f84ac395862b2a780c013007e05bc0ab4efd8176031c7534ef18af2162c778486f8b9a21ba77dcefd1df617344424efb868a0d0c77d832f1dff09dc74b4efb86863bfc0c4818d03222d5477d82fe9dff0bec776ceff0b9a3bb2350c6ed0d413bfe2e688e49df7124c2e785810b9a162c47288c7092e127c4688efb11793bf62e685e111c93bee23484428c27184c05a4ef996963ab459746938dda1a4a77bc289053d3bd614483089de708dc5cb4ef188c2107a777c28905393b6604185cd1db13bb62ee88e29dbb06241974ed9846a08cc01280cd1c812b0e2f18ac29d8b17945654ead830e3ab2724c0830b9e3922754c0830b9e00bc0188b03163a3926078816702ad2bd61458319061112ae5a2852716a102be0578e96850302ec7244073808601ca0f3c4ab15a902be13b81e7015e391a0f3c277015e1734067818d0ac6142475b415584b2096c5c040af815e3a5c13b87f715ea055414082c716863aa456d821716d60134775802503cd3aa602080728503) (ReplayFast.packedGroup 6 0x2d3a2fecb6501ba01ec304802f0c460e3c0b880550bfa2ebc05a83371e5d17f606685cd01820f8c5d483370c3e067c0d28237173500be31180cf019a17341c7856309f217f40c681eb005e05c402a8ef916be1dec5e1807b01ba3c8c79081ec8c4717f40c6862304ce3ca2311c5fd031a2e1412e8b82871f17f40c6838f07cf0f9c134826b17090f9e5c9826717890e3e5f48f2b0bfa06340f5820707ce2e445e18b550c462e8c182838f07ca2f5a1c7c623174606941038b5500f605c406780c100aa173c2e680b50c1a183c37586dd0c7a19fc113852717be0f0c5eb8347069a13ec1c78bcc8c47081c5aa807b02e2033c06680c100aa173c2e682370052067c0d683c316fe2f7c10683e103da13ec5eb43e79e5617f40c6817100aa173c1f383430c721a0403d80b50c1e1b7433f86750c462d645c28b8b1706176c3554623819a1b4c3118211041a2dc2369c18d0686033406085cf0b9a067c0d0877b046e2dc42ed8b5b173a1aae19b847f14b5188e1f3817100aa01ec05a860f0dba18d430586e90c9606341a181f1056a1b4c2ed86ab0c462d8423f812e8da7033406085cd172e2e9c119823904fd1aae2ed8623066e1aac097462380f60f9c2e78a5b0c461aae23f8baa8d0317f40c6834307ce081c0b88b4316962cfc5a385db04220cdc3cb86228c7317f40c683e7040e05c403e863916862d2c59f8b4704220cdc3114675819e033406080550b9e17341e18029068e0d3411b8b99170219d45cd46398b12160428686388ceb13ec1c746398bfa06345e085db060a291c5ea84fb171d17f60178b3683db39940f941eb805e063c59b402f805e07ac0f685fd0c71194618d81f68c73081c59f41ed805e07b45af462384d2015406f8f308c3f096c06780cd0b9a158c27c81f30637383414141ed805e187c5b381ed03d60c6c3118207167e01ec0b880cf019a030402a85cd16ba037c31c8b690ac613e4141864f0dba18d40f98eb91d5518e65ae83e71dd217ac5ad41ed805e081c0f68b3e8c3f06445af41ed83d600bc18d81ed0662187c5e046378dda1b4c2ba461f83d600bc19382b50c3e188e12d8b5c8c3f01540b88ebb0c721aac30f8f0683db07ac094858d0b020c4416e81ec8c3b0c5449945fd8576099c0b880551e0e187436686371d760c6e1088b5c83db0aec425831510bd07ae0178b58825f173c79c8313062e2902034c5cf13e6296c18c8a14805f00bc0348b8f032203741038171019e030402a85cf0b9a04bc18d862b0c5a1b7436685ef0bfa186c30886510c46019c10881ed03d62d1c5d8807b01da02d400683df068e3c6a311c17100aa000c0968623042219d2311c6230ceb2ec42178ba88c470374311431b81ba0c6c30b86e90c9618245d7862384b60a0a304c211175d0c6e0b880dd0336064410380550b9e0c6c1088b47176203b409684950932232a18dc17101ba065c0ad819b0c1204bc15a8327068a064410380550c4603b4096831b17cd188e5a08b55063604b407380e916220134701460981ba081c0b880cd018201542e6820d032617e42fe86e90dba185c315864f0336065c3048b4704b609f411c823b04662d12304c15b032205c4076815d02be04b418d8bb116162c8c12d827d0472206a18dc5cf092a12644b6419380aa08340198066805f00bc311812e805f188c0948207032601a406e817100aa2d0c5c280ed1e0e00bc785861b15fa056c0ae86dd162e19d440d86091702098c182831a8c471a045c74609847201541238b8316d6097410b803304fa019c13ccedf0c9d00be1038b4300f601a406e8171019a030402a85cd02be065c13c862d060a1b345c08609046608e4017808c84f303b403d8623028901a61988069056a0c9c34082788ef7033406085cd033e0694779468185762f02311c5cf0c46188436e86eb0c3618a40968199084e12cc2544279866201a415a8327170a0c4c18b887280d30374103817100aa01a40978b4300f63c1c30b861d0dd21b342fc86110d0202d413c8b6b0066019c10b8b8284f3037405d80c100aa09e4033802d005e2bf404f8b83048e055213cc27917051a0672b8b9103221a045c2467781ba084412d8e70828f13e42b1412f81ba05c402a812f00f63c1c30b861d0dd21b342fc86110c6e19dc108820d02e2033c06685cd16e2069413080b503f23abc27c8563176501a65c7812f00f601540b8812f1e0e185c37485f90cee0834108861b0dba188c076815b019a01a40a3814508fe2dc45d8821f03223c4233bc0dd02e2033402a8e7100ce096c130803316e104be06e820702e204bc73881f584b62d1a097c20704222d1a034c15b01ba081c0b880550b9e01a4366861d0c5a3c1c0978199084e12cc2548b4f085e2d52034c20702b60374094817100aa17fc0fa806704222d1c03480ed1d4507d631b820702d6033c06085cf0b9a00d40fa83bf079e2f220fac00503ea08445d541f581ba05c406780cd00aa173473881f504d20c7e27c856317d101a6103816b02d20154031806700d208441068bab008e033c06680c10b9e17341df83c3079e2dd404e802904663bac75b8f10840f05c406780cd0182173c2e6818903161dec1038b03063e2e145c88b59165e2e0476c82370472009401481570786056c5c5807f0cee1a0619b8b828cef395478a81971e1618b478986cd162e))) (q (ReplayFast.packedGroup 6 0x2ebc0a58259005e001c2f5c277065e0ad4195833102ff01540bf414b800e09dc5d780eb805e0cbc15a832b066201542e68ba1010a3c0c7368237171e08e40cf821104b63a1a003ce970c6201ec02a8baf0bd63c3c0f580b50c1a1bac31e86210c0a2f04004807b0b9e0c143c3814b0292001c075815b044608e411e823b16422c245bd8147009a02fc04f45eb8bd63a5a318c17d178117ae3188baf0012173c5c785eb178118c65d785cd171e2e845e08267010a09c411b823302fa067c11c86308bd708442f5463180f6015405a860f0dba18d400482111cb607c415a812e84c318dc35f400b80162fa20aac15504c22e0a2f5c305127d0f9e1f68be6877f3c240cd43938dd61a220fbc087077d002679581f7050617440048566828702d4329812c8013050c0048ba904b62e22004c00903ee050c5dd8391805e01542e6827706560cbc2b18331056a13e45d48b89042219420a1c1f702860a0e0a38e9682873a5c2e781f70b9a17ac1c983dd02860e645ee808707860d345e4414383ee050c2e7802f0962109c00489330bd600bc02a85cd0ac613e45e08b8f175e0f9c195821107220cc414145eb971e096c5d743938286173c01781f70962109c00480550b9a2f0413b832b0ac60cc427c83e7171e2ebc1c9821105071a0c14186790ca90f9e1a3834b17ba0ce62e785cd04bf021c1e141f7828617441f685668017097c1348b8280133cac5ea81f7028600241f4800b0b9a0f945f48785044f021c2e785cd07d20f0c1a68347004e0074113431f87360e645e5422784c601ec0178055171e2ebc5e481a5042200d41cc806b0bf21ba42f48631001a397c07682b5026e2cda0fbc5cf028600bc00483e90962109c04385cd07860d341a3800b04c605f403d8055016a183c36e867f17aa015457e838c801300243698bd10016002418283af10dd05c619b8a1a801300245ea41478b9a1e12004c0090aa23a5a004c1430b9a051c0048be107da1e12004c00904ea2fa20a3c00b04c601ec0be8055016a182c374864b171e2ebc1088b3b16c90026005826300f605f402a80b50c1e1b7433f860d0dd618f43108143001200bc02a85cf0b9a051c2588427063e0e4a0a3c3ed17d1002e0be814300f6002c0a38ba10ef6089c5ea41478b9e00bc1f484b1084e021c2e683c3069a0d1c00e831100aa2e84781877b07ce02d4305860f0dd21b742fc867f0c72051c0fb8b88828f01541c68393073213ec5c3400b828e3b0c302814702862e84005817d00f62e241358055016a05c406481f7810a183c36e86350c161ba4325826b005e01542e68ba9042207dc11c8235004a067c0f882b5057604dc59941f784d609fa0b8c0850b9a08cc11c860b0dd2192c1358ba904220ce413e400b810a09ac03d817d00aa02d430786dd0c6a19fc01785cd02e22e2c7678bab042207cc0fb819f00160ad415d823707262cd406485ea82e301ec5c7834b010a015405a860f0dba19fc01785cf0b9a13ec1c984270962034411b8baf033e05c20a3c14317d217341f681470f0b09d43c241478d5626240a34a2384220aec738498997aa1b4e1ee8bdc8d5709741338b82828f0fb40be807b00aa173405a860f0dba19fc31a86ab17361b4c13881468da701542e68b8917362ea40428271046e08440cf81f28d57173c01783ed0962109c02a85cd17ba0d2c1c984f90d56158a0a1c1431d2d18e602a8b9317b22ecc5e78211006a0e6403545eb884e04f218dc2110bd5050e0a18be682ff084418d8e5e8287050c13a825701a2030c23f817f00f601542e785cd17ba0f0c1a68b8f175e2f545e4821101be0f8c01a83990c7202d2340c1a502e308440f6414382e2050c01785cf0ba217343408a410ac61b4c04383bf078600a400e8017069a034c1ec80950976143c28b81e11312288c57ec3991791288e51384971445296e017832f056a2eac28482591ce62e2a520c47f07d62f720b8c311005e173c2e885cd0d02087c13186d3010e0fac1df83c30ac600a400e8017069a05c406949f3960a0944103c23d040d05c606a83d9012a142428781e117aa05fc03d805507c62dec5c78b65175e08340b846d388fe2f720a1cbe70da624cc2e885cd0286021c2e783eb077e0f0c1a683d9002e0074014877b0da600bc2b180d3012a143c0f08ba116f62f0440d8bae93132eec5bb8ba9103708ec05741438da611fc40d8143028200bc3118bbd04ee0cbc19582b506623c2c5b0481b97ce1b4c40d893384ee2f0240dc47f17ba021c1f5805f005e034c5e08af91d311dee04285cd04e208dc01485cf07d60f0a369c3050d011aae1388ba08d0311fc2e785cd17ba021c1f583c300522e8413882368c73183c76f806a8c472ce423f8b3487630ec45cb82651789187e217812c8c13106c23d44ab9dda12ac5ab43b184c62e92113c3e517d1002613183050012002c0a583b1044d17f62178eda871f182c05a4207866e0c144c4402f9d2e3c7c01741eb962609745cb4171816a396430586e90c962cec5cb823b16e500be5c780cd0b9a0e3c0f580c100aa00bc0b88b6701ba17f45d883370c3e067c0d282068bfb05c40f582111761081e11b8ba282e3188c06780cd0b9a0e3c2b184f9040e05c406080550b9e18242fe8b3f01ba18e433a82370052067c1e181ed00fe2d4233acea1168a06940f6463987c6) (q (ReplayFast.packedGroup 6 0x2d206ac343015602cc058c5d104a205ac058830501aa039c23f8b67040e2c2a073c5cf142a262c19b823d15f503562e78b5d16022ec40af847f120502c62e78b9515fe2d6c5d1815f066e11fc48340ab800e173c56e8adf15ae079c182822680d702ac5c083051706002402e85cf068601ac5ac80e3007e0cdc50a847f01622e42059c03f00ba39e2055c00900ba1aac2e7806b01c600fc05580b187da12b425884bf00df119c03740ab81c601640be807b17420c140d280b10c1a1bac310863d044608e476480ab02b605240a280ed0c4502c65d78b6517ce038479240ab807e038c040805d0b0217442c58ec9014605a476383d301de0e8c748406b8686173c2c685810ba20f540b5806b07da12b425884bf087200be16e802e80d7174412885cf09762e841828be708fe240c5158a3f142a262c045819515f500d605d80c7000e39a456e402f8ba20f545d08305005e2cdc15d8b8e805f173c2e689eb13ce0eb44f1400b91f60c5c480400995da001e00480d5001200bc2e785cd000e021c31c8159004e0f0c06883e906560cbc19882b500d5001e004802f0b9e173401a808302b2009475880351d5a02ac5f4800b000e3bb470985271da902ae0048925005e39fc00580ab016209dc195832f06620ad4709816f1cba05fc5c7406b8b9e020c017815901ce39fc0ad8ead001601ac785818316cd01ae5938179167100d600580ab01620024003802f00aa17345a18b47042200d40428e6d04de08dc11c832b065e067c74a4035800e002c05580b1001200bc30285eb1689002e0598f2b006a02cc043802f0b9e17340758159004e0f0c06883db07d6002c03540eb8166002400380550b1216045a18b4f168e084412d83e717d214341f284fb0cea1d6c77440b3801202cc06ac02f04e60cbc1638e4681673cac004802f0b9e1734059825706560cbc19882b501aa020c7568e7f02b2056c01280e7046e05542fe40d5800e07d45a140b3801200bc2e785cd0c72020c0ac80251d6202cc0038eed00aa018c06a8be9025e0f941f08b8f0aaa155c5cd82111286088476540d581660f6c2e78639010600bc0ac80e71cfe056c0048ead0b9a09dc2b1832b065e0cc415a85fd07220f7452d8b34816718e4004806b04de02cc03e807f173902ce0038eed001218e4035826f04ee04bc5f48055016a182c37485f90c62149c18d8b8a80d7173c041802f02b2039c0128e7f02b63ab400480550b9a0cac197823706620ad42fe807d016a182c30786e90dba189c30d819702562c9a004c007005e01542e785cd00122d2c77c80831d5a05647958025004e039c0598bbd07862eec06883db07d60fa4075823707622f0c03e818300d602d2059c00700123be45a585cf010600bc0ac80e7003200947958eed00fe02cc5c28f0f172e07ac2938be904ea0b3c06a818317860c7e1f6814681ab015406a80b4859f0f745dd40d580aa183c36e861b1d1902ce00380091df202cc0ba8b5e816700245d380071df22d2c2e78083005e05640788b1d1e563a242fc86e90c2e182c12d807f01ce015405a812d07b60f7c21384b11785002606a8009006b00d474b406b80aa183c36e861b166e187c5f3403587d6051a004c5cf01aa001c01780550bb602ac059800907d212c419c8653084e0d1c1a68ead08722d345a38b4f16860c7c01a8211059e01aa2edc6ab000e176c5d48b4f1712037c75686348bb703541f385cd0b9e021c017858d0b02162c31c8ead02b20b7401383c307d22cdc5c78be917ce112415d85db085e28121f3c007005e0fac19c80271c822d4a097cbab172a149c5d940d59d2e04bc0a380d507ce3ab479586ab17522e24329863594462cca06ac12f028e04bc31c8ead0ca63cac2c685810d560b7406a82710c6a2eac5c58a231669194e0c08177164d18d61a583dd00fe1aac2e78083005e05640738ead00aa02d4305860d0c1e1ba437586dd0bf217b430d86350c62194c5948ed70259194e2e78083005e056407880e71d5a01540d2800d00622c6c58682110576397a318c5cf010600bc0ac80f1172a2c647448b8081ab173c041802f02b203c401380130032009475685cd0ac6034c11b84f90a2e143c06a8653096212b4778838315fa18c2329c6ab000e16042c580090892194c5d58b8b166a2f7c108842f057624e2329c05500fe0f745d08b8f0d022eba097c0d1018a173c017863902b20094065812f0ca3142410041eb962607ac5ca412f81a2173406285cf005e18e40ac8025046e03c40738ead000e0fb40048f2b07b60154355812f00fa02d430586e90bf23cac5c78b211d122eba31cc00716a518c642788970632218a302c007095517f65958f0b16b504be1ed80d1018a01540978b81165601fc15d80b50ca63b921f3c007169d0b3e1c6867d0bf103ae003802f0b9e17345a58b97010603aa097c007005e173c2e68b51173a03ae7598158801306040c28b391d5a2d52003cf2b1d2e001c09780eb0b9a0f6c059800900f6173c5d78147171e084447a893f044225a2075c0eb175d04be0978e96844f0cdc50a412f859e2f045ea800707b6051c1ee83e317ba089c5f34069825e01a2167ce97000e2e840a5c77b1311001e0038e9681d72e8413780ea800f001c5d7802f04ee0cbc0a582590c0a0ad403d8b8f059e051c59b8bd507ce03b40bd85fc8c0b) (ReplayFast.packedGroup 6 0x1a0e26e85948d03166c2ea467f810205b233ec28d055501ce03982428cf7009408e4679831e04da33bc54107c919d629e85d48ce33a747404661802237fa32fc54904a519260c886488cab134c1f2465388c60fdc332405b8692016a328c55b01a519362a385d48c533b3431442d1869e0e0a166c2d1059a1652324c2771c01191629e83e48c873b840cc44ef89de165231ec289060d18ee05e80bb065518e628d81de8c6b00a41c04631835e0782317c5970ba918b615a8eda8c5713d41c1433d867a04aa1a7c351069e1652313c6610cad092e12585d48c4b01046ff462184b6082406d80390482188216dc2db0271188e0218dfe85b716fc16a42d385a6161c16d462180f219320f6c05903d9187e12e8b3a8c370f7c75a4617809a3842308c1750ced079e00381e687670134775406780aa019a0f8c05903e1089603e8224811b01e4046438d80fe0eca02dc05b071907e602c81f883e701640f9413180ae04c2096c0570259023e03c808e8c1f017c753460d8dc61b52305c6e30d691816376864289231b74248438f8dd20e3a246c6e9091917f637486868beb19ec33845ef8cf6197a2f6c67b0c9117ae33d863a8bd31ab435345db8d5a1a622ecc6ad0d1d172e35686848af31ab431245758d9e1b222abc6cf0d19155636786b689971bbc265453b8dde1b0a29cc6ef0d7912ae33c84aa8a6f1b34316448f8dd6123a29ac6eb0c5d14ce36d85748a4f1b642ba44f78dae15d2265c6d10ae912ae35784ca801b17d400644918bde0032247c5ed001912362f4800c8257037402a812a88ff01540b980df042200c40ae812a884b16dc71e4423810a38721ddc0870775029e04080a68147020405142af8b3a0aba158c59d056107fe03081fe877b021c1de43c1810e0f02210c5cd0a69080e030820284030184100420580c2081211bc085046d08be042822e846302141184233810a08ca20fc0851bed08d60428234883b166c20f43e78b9e123a1f2c5cd0a710f0e2e784908763173c246413780be04da09ec05f027901d602e807481430204050409f8102027a052c081014904ee02f813a8273017c09c43af8b3213da1d1c59b08490e462cd8420863f166c20e431b8b36108a167c5cd0a6d0ae62e6853a856f1734299407180ba01c2156c59d05590ace2ce82b28557167415542578b2e172a07fc08301fd054e041815282a3020c0a841578106055a113c0611bd5088e0038af0840f001c57741f5800e2ba20f5c00715cd065e0038ae48303001c570417f800e2b7a0bcc00715b905c60038ada82b3001c56c4155800e2b5a0a5c00715a505260038ad0828f001c5664145800e2b52097c00715c504ae786806681d7017c73a40b589b200aa058c5410ba901ce32d806d8d9e1912035c0df1d1101a62a7824e805f001c2bc858d0b021744017813f1d5a01ac19f82d71df601a45748bbd17562ed459a8b3100ba0ccc4ef806d1e1e2e74110807304a2093c724803f01c606ac156820300e2144c0f1406d8b1a16040178ead00d60b5c19f8069166a2eac5de8bb5066601b45c540739306260418a898680db0ae4107893480d300bc035806d0b1a160475682d7067e020c0038ae315be2b4c570825d06660adc03489351e06083c56d406b805e001c058802f000e01cc0358f0f03d60d0c017806d00d301fc756800715be3a7c5698ad700ae060419b80eb15a203a4097818b15e20f7c05a860b0c1e1ba436e86270c36066c095812d056a1254034412f800e3ab4569805700fe173c73f815b032e18ac31686dd0d9a186c308812d016a109c1ed83df09622bc2075c00715ba2b7c2e88e4901e22b341288e41047a062c4c985d915e101ae017800700d602c60368ae280d700bc003806b00e701b4574406b805e3ab42c6858105ba0d0c035806d81d602c402e806d1cf202ec03940eb81e23bf4720406b80d204fc77d83af00fe1aac756806b000e2b6c56f8e9f15a62b5c15d8181066e02d449a860f1dc61b7430d80eb15a20aa417e40eb81d204aa058c0410106173c780407382de39fa035c05700b22ca2017c02f1e1e01ac2558f0f16962cfc0bb8b4504c62d1c070833704ea001c56a8073168e2d3c02d82751e1e2d147508b4104761424747406f835609d4030865080d72f041a1802f1e1e018400385cd00d62ba45d58b61173a04bc19b8305007e038c50f8a1b028a0c7c5f0855300de2862055c1ab03c101ae74b802f04ea0d0c0358f0f00c217440a380c5017e0fb4058803f0a1201c410083a503560f4c075406b9e1e001c56f80ab063e01aa017cb53005e2f0206ac05d008601c2017c02f1d2d01ae00385cd15e62b7456b8527060a05c2017c02f0ba217340428271046608dc0d682550036005411c814b0d5605f403d8baf1cf2001c56d8ad71d3e3b8c02c8035866e396a017c06b005e001c57485cd019e03342b180bb018e0d0c5b08149025d00be2e6806b019e03342b180bb018e16342c0834301aa063c16e802f006a0c140a4800715b62b7c56b8ad3066e0aec4ef4149807e01ba017c58d0b0201ac06a818f005d01be28b807080d701ac5ce8305000e2ba45d585cf06862d8419b812f01c600fc0a283ed095a12c425f805d00dd05162e78a15143e001c574805d17be127c24b8a13142e01bc25c412f973a2eac2e889f281d7093c05140e78c22)))) (q (q (ReplayFast.packedGroup 6 0x160c2224b618032003c566812296bf083437c4b5d89ea1a9a5adc72b16b317743984b558cb20a8a5a9cdc7169b0e646e2462b803a003c3154b4b9696348c0b08c889697058c0ae8c7a968f166439a4b4189e2175259fc3b9056d2cf62a7809d07b12cee0e48eee96732cdc5fd8bed02be2fe259bcb3717e205846094b3782c605745f74b358baa0074007854709e20e02599c2e70df12cc626184e0965f007400784f107052cb62a685d4961316e417b8b08965710ac6854b299aae085c6c44b2784120834620478d8f1a24e2591c2870392130c49c85b11cdd2c8638e870d08a61c6258bc6f9162e1bfa58ec71d1637177c3984b19801e006c2a5854f03c92c5e0f7872496272ba477b4b0f8e4a1c341c58718961b08441068d669613018402f828d05b107b612d81ec837b163c2c981bc8c7f068413481f2892300fc5844265808a3982112c0bf017a158a01cc03904ca068c11f84910c7e0892585ce3b03fd04c60bd80ed02612c2607180709607119c25b4b0182d605bc07883288d4b15d43524afd8a76195a57dc5ef0dce170a57bc8410fda041c4554aef99ce33ac2158cbe95db0184100802101a52b8e14581411c492b861fb8adb8b7e1652568c0411c991996238866494831314270456b8ad615b45764a2386ba1382437c16b02d2011c05145d98bb21ae23e9c5bf087d1f3e148811305611ef62a7809d04a11eee02580a68cab021c04286548f5b1314271878d90de1aea3c0c59b0c991dfe0e284e884c307bc130446b88d629023b7c4691481149e29385db081d1cde2ed85268e6b15142ea472d99a633140af8c62824b1cd439681250eae17743b746258a8e1cda15dc62514460c1415d477d88da0c7a3b8c4e30ebb155432d47578102021456d474b850e0a7a092c7350e5a04943a547538b7611123a5c5dd0f191d0e23086dc8cc302dc33042bb8102020c15d8a228e7f0cbc1a1473d847e08ec652473b8cb23bba39ccc91047a35a239bc08701020f520b2c1c515a5049639a872d15ce0ecc09281650e721d0c31282210e6d1ce61d98ae70a7a049239bc0c301820cbc3c08a228c4b02143e7862502be058466846258f9e02040428c6102ba3202092c0870022021401080830baa15f42ce857b024a1a641e183e50e6e18943b887bd0e761d5a39bc01100421a642ce80850e721cdc39f873b838608845b646258102020c0a08af7161e058c59e43b381860304043832f005d05965778add016e189401082390766030c0ff80810106059439d874b0efe05042a3877d01161cf4637416595de2b7405b8625004208e41d9854702ca14f4043808501062bec39b87570ea61d740a087d282cb008411c83b3016e18945778add0206151c1a183110a7a0204041816504421cfc3ae87ad15a2022c570873d98e208345f7416585160c1c33785790a8a1cf43dd8085010605040b28ae315c12bee04281c515c22b441108d5d183608446a84ad195a21cfa390c5e30e411cd6573873495e71314110852a95e311941fb85b708892b76043808315b91cd638086f70e0a007c00882fb023a030c060832f0e6a0c645114aef803e004408f4aed88220a7c574c5ef0d352b9e0408ae5810605aa571c2411a5d2b860408085010631bc694823d1a552b761fc83c28fa708841d68d3085772b7415d8cbd1a12058c63647c18f82177c3e94adf8a06165256ec08101063464660816318e12b6e2a4825095b315d43364ad78aaa138256ac1c512711f3e0408085010631cc68d816319851e063c083190f9d2b4e26284e295a305043de4a238102020c4aeca2312ba33540b08c848e8717743a14a239446347a566c59d0ba9049600f80110b3a166c0924a5b810e020c1ff83c2948316dc12b4a3f82c6057463e4a23998e058c63b495d82ba057c632495782c232324a6c26d036608020ddc95d12ae0d744a641b9837206ec2ca4a1b83560802246c0590342123250bc267030a3b0250ac0db01c22fc20e6c20d034207324f9c027131637b408f49eb8bba179453449e780be11023d3c4c509cd1e6e02882d08f331e6c3cc835f0f4d1e6e1b0835b0f350b062f0884c85730ae42a083ba857b0af42b682c093c7013409140fd81fa0ca20a1c0570285277e028802a931713544c4c5bd0b29260e0c4826f064926062dc82f704ad25a604e816e927f07bc1738d8e9273130c271493387e2113420849078a721ac2093c0f102a1048609380130241240e1fc866492030fe418f48fb8a92175247ac60b0d8d0e1e2e785d486fb0df400b838690df17bc14e47878d4a155c1e4478587f210723adc6930d6613842b7840e8ddf0fe418d46ed83ae0ac2375c5bf08911ba62df82d68dc70fdc1c846dd87ee107236dc28d055d190629d86408db30dd41d746d79c623bda34ac07b00fe1ad41f986a30d2a104236ac11706351b4e26884cf00551b4608c82b08d9f041c0b246cd8bda0912364c5570d491b0e144830c8d7b01fc03e84c50a591ade2e685d48d6b0fcc24346af84de3b72356c01303b9098613084fe8d5707dc769825e8d4f0aa402681e281af035c06f8cac8c37015c217861b1c1204c234cc59d0b32078a347c4d3056d1a3601f80a08c53153c1eb4489891203fa046c08d0c520662344c0fd02a104ae19b817702551a1e1ff84a107611a160ef81e1051e0ab205ac4db0169) (q (ReplayFast.packedGroup 6 0x1a3437983c50e9202fc1de8029002e1524071868d0a8a07943a247498de60f142a480a3002a005c02483bd01a208c43a2c07d0a8a358c394c765091707240e1876a867b01ec03e86c281c702f405f823100520ef2035c7290d1a15242a2848b00d6077c03e807f1ac201e465085450de615241e28da5067a038c61a82170ec90cf603c807d00fe328400080ad014a028c0ad803f1a8230d410b833c80d715240358641817a08ca035c68d0a92077424585450c82077c03c807f192a01ac2a28cab04121d92320c1dd0a8a1bcc1e280a50146005401f8049008e08c4137815b00fe01e403e87490eaa1d643a286410ecb1d640e587448eab1d5461182111ad91d56104820d18791d266ac8d9519e2362c69f8c2f042e00c2245c68d0de615241e2807b00fa0fa41de81f70052122c11a8d3289f713ec28687268e3b072c12246f38a8a1bcc2a387a88de7151c37946cd8d7a072c36686ca8de7152403c807d0ed214f40e587ab0c83091432086bc8de3118c18f468d8a921d942a287730a7a1dd435e86c70c16131427181c50e9118ae012801303c5185636e838285870b0c10146138356080a15cc2b9084117ee2c982d8806300c4095453187da126e0c884ac891b0d843d3406580ca255c693442f8b5e16942d58ac8885b0d841af894a8847038c3464409835a07821a5c3f907cd0d2626b802a83f3217c42482e511cd07760d9842283532ca41088348834b03dc733419b8a8213641db82b6821b03bc16281368217012c04f40538afa15dc224400380a606a400140b987e6103a047c1dd075d01ae03c807f193901960b1815d18fd014e58d84bf0e3900e60c085d4800714c400180650df1000e0018061007236440358db2807317ec21680530006017c68880e9072a18547668031018e007400c800f011e0dfc05c84091962042c01c815b0219023e0638019078a0f3c658808f02b60584086c1511a6d014e00181f900be344407480611b2217ec30a85f900620e54029801d001e372403f834b091a066c6ba8da90c5613d42048381021604340ad8299034a2c641ea442d969a07e205cc0b9003a003c050837f02b6126a0d3c1a70e5507e66a6842d03f2000c030805f1b3a34546de842f00d5126e204810a885f05d406e85ff0a6e2c6c0cc442d8006031c00c815b02ba054469d4349841a35aa0d2c0b9001e091c04f419b80fa069424740e78b7e0b7201cc03702c2042a003c58f0635000e001805d188e000c02e8c570006066c01c80e70b920e54003849300be0d2423c847b082e11242c085bb085a018402e8c3118be13ec392442d8196032433a8562869310b400341e78926032c063805f00ba007400c858b0b02173c0a583391c82112421781e70f71039e02e8019001e16742cd8123159d000e03083491b3a000c0738b52800700e41a48007072a1724249805f00a634546de84bb030611e4378871d084e000c24d8730885b124c25d43498732039c01c81a91b89050e27a82b081cf050c01c800709260e5402f83490836172423b80e70b16160422440e7872a00e40738349872a01740a4834883e306840f84349885a2cd20a1c395085a01740c08b348073001c0a180390926279c1ca84b7164107e602e8c568287124c4f3805f0286184c6f08d151b7a10a40fc41438926279c030805f0736368468b8dbf07c6014c0c1842f0de6000e06f821104b60e3c0a185f90006019a0fcc2110ea900e602e8c5a800f0d240fc8039000d1e660e58643854614be3ae84e8800f0e6c1cc8007072a2f8c59a8ddc83f307e401c83490036184c6f0839d1bb6371c5ae8b5f1afd0d2601c805d18ae017462d805d069214bc1ca839718a601745758b348a63017462341ed841207b2297c0cb018e017c2c585810b9e111425844eb80ba05fa216c01d001e166c2cc83828693017462e40e788360d2201cc0e700ba00e462e434986922d821c4c81b02f10d2620d8b2e83270064007859d0b36048a01cc0e700ba002457585d50a8e064c073805d03f2311c1c4841b18a60d2420b85c900be304406580b900a60074007842d09d6046415480a1184a2fdc03c864318b2122c1de8c150a4a14bc29880ed18be00e461b4643878e1c42275c05d0032003c08e84eb0c86122c0b38c59078e2fda321c0cb017200741e1886f0a860ef2275c7af0bba1eca216c0e700ba07e458e8c470712118406580c709610e2602e85c915d600241ca8019001e048c23b85d5054e10dc2198b2f0b2a314c27585470f321e941ae87b48327017407381a91889039e58e81f91636039c0c9846f16b5064e1cc835700c2017c00c800f16a6367468a8123023e3534154815b01ba05d40c98d7e81cf07e40038395003a003c07386431b89039e0fc8b1d16362d9c003844b16d6166c230846f08361c6407385d4834f179438340e78e56169437880dd00c2017c0298ddb1a2636641c58389085a170c36f81a701ce09a42b28dde96d7001c1ca8019001e048c08f859d0552056c2ea8b2f01ba018402f8d131b3235ec0ba819296cf001c1ca801d001e3524321c41b16cd064e321819296d316642a585d496cf0e0c1bf854b16c11cd62cd87348c2701846ce41f99a0a066c1cd8cff1a0e06a62e48b5a8337017460140e782ea039c30985371cd605d40fc82b506020cc40cd41a78352069c2654b658b1e) (ReplayFast.packedGroup 6 0x2aae2d18aaa98f7150c35b4c7781220942227c87910ea113c43d4c7198e222c2355c3d50d560ed47024c7388ba2292638c895089e22fa637c461097d31b6297829c98cb177442f4679888a19e421f4c63898a288a1d5c21f075614b2630c0bd01760cb2294c4c50a51317e2ee8c598bca22224b0c3f112c1311637085c294e30d845384c3d88d212fa5efcbdf017130de23384be986b32d46be4a038b5616b45014c2f88e612fa538c35f14e1308e1ae877e95270fcc1fa8a928bd717ac14e489b9762226a26ac5bb0b2a0d2626a83489837177446a4c1596fe00aa5fdc36706352fe6028838117e300a40f04ae195c229ba5f7c4630db92fb62ef88e697d7151c1ec4be98802262a363c6c717a12f9e22888b697c323342ef88da97572eac32b4b4383962d0a3d3c775091917ae3ae87a6843b1aec2f5821c97bf1dd43d347378e6e104a5eec35f0a4d2f662e586b897af119436e4b43968625fa5eac4c30c6d126624b8499116922f645e82e105da1fea5e8c4c50a552f3e2f686ba979b07143fc4bcb83961eb25e4c1ef09fd1a963528528978b104c3ba8a4097870d8405c8bc18eea13a25decab30bba2ac25ddc16902d62ed60238122974f2e9c4454ba99752223a5d9c4011bf52ec61f481f6975f0eac1ab83d297571a7c2414ba9889e22da5d3c45311492e9608a81db05612d4614381c316a12e8e1f483bc97430d6c70c45578aae1a5a5cdc3f31bdd26262cc84cd13112a6e10f8089048902662a5809906f20f6222fca9b08be29d25ccc8d3112a11644584b9785da204a257c3e9095d2e56001870c9727225c2ee8894972316842d385a3141d2e3e4dd82f312612d062cc8b409717115422f888c936f223c22b88b68cff020c33f48bd909a0b8c3ff489b83ee26dc22447af917a0eb444d457387de15cc3d7831a971315143174b8787ee119418f4b85869a0f025c1c5c112352aee1c58d80924f072c4934ab19562177c55d4b81804e005c08e4b7f8b7a135c2ca4b7b8b1e16140fd850c96ef013c1c04b7594a2022c4c94b738b7616525b8c77105452db61fc8b6b80a2013418d408f8a8a023a5b3c5470c5d2d863a481f696bf15242b34b5d8aaa2b525a7c361169d2a961f88aa496af17744234b5387e60fc445a4b5185c60a72540ca850bbe2a024eac48b13a92b0e02883828eb70d843ad491b9586177448d4b4f820e29943d34b4586c229025a1c1c912552cd61b084e0965f196c2aa893896530a1c2d884ca89fb13242a984fc96430a1c14e4b1b8b7a0b6248ac35512292c662f088e695c30bb44bb4acf879217642734ac9879217645204ac18aa2159a55ec049014d249e0e48926811f00a400b808e8917178c2454a998bba2762258c5dd15410d562f184b0811f0d541a6808e94d7012405049098bc617944844627857e189c3a54a658d721aec2f785db0542298e2b98412896b12d42ef85e31545246e2ef8ac08d1b178c34649159236177c48a49d593ba177c4ea4a61839224e252fc3611c2d297628d891694a709dc2b34a178bce177c3cb4695820e1a5201fc0870056047401f46d586ee1b52363c6c713cf182c52049b981e2047230fc9b90bc2187a4dcca550bca2a8a4dbc0cf026d255e53585e11d89245e48b894b8bc617942ee8a62922f245c2f085e71589245e53785df14c1206e2ef888883cf206c2f281e6903727742f089b88fd70094013823701a2097a3b9c0cd019e1dca3dcc18906551ed6013801702451ece00b81e28f5f040c14f47ab86de2cf23d4c40100551e961aa825e8eeb176c35c4773846e00a412f476b8dc21964349829f0ae610423b4c1070fe91d9620185948eb3100c09986ea8eab041c3ef474987d6159a3a2c7450bc2179c55e474594ca177c52e473d8d8638c477744fd871613f22ffc5ff13ae17844db473986be3862306c66b05161832394c3790de707641d7468d8bca297a320c1070fd518b643d838b1105187e2ee8a528c37177453245ff8bce177c4dd4537836609b411b44fb88b2113444644eb88aa229225aca990bba2a6a258c5dd122d122e2ee89d6891315cc14f441f908e0b0e2ee8848846716842d389b283cf17744dd41e580321752046c0d90119077639e873880b3016450b41838306186a0e6c213161906d62cd8ae0833300cc0e640e381c2187a065c1b50585017603d807f16a22d3c03e8b451e1e2d0c3bd8b570b12160427d401b8b9e055c01385cd1cfa033c12f8189005d006600d85cd019208dc00c80c71c823a8402f805d0296051407681eb003a173c065825f03ea0f74275806102e2096c0f382230962109c0bd802f1d3e18b419740ad83161222054c26d083d000629e8000806301240f24001800200c403c807f0a92151434680a903be3252054c5450a921ca2035c1f7077a0fe401fc34d063500c6018800100f201f434685490a8a077c3948c8e80631a342a486f3078a00c400a8017046203441de40318d1a152437983c5006200a41de80d1046500c634685490a8a000403c81e50e52325a000c68d00d6038c000854900fe01f43208dac800315243798545078a028c024803f014a056c0548001015a01fc03e80311b5e358461a848b1a82019c2ff8537096a0662018c3c50146011c024803f002a02940ee823104de1ca40ad807f1ada308c6748d591aee08440188d3c81c7))) (q (q (ReplayFast.packedGroup 6 0xafa551caa3060530262e8824f132505ee0bd8173181126360d586a684f3354410b827892f7166c1c34921931a25ec0e489209a3b32fc1a6802e99bb1d0c2308ccf809e0c7a5b0c31905160c1a50cc4d316c1261650c898502c23472665c24101b6383a641c0f101ea0f9a378c3f70de131e62ac868e9433058c4c249f594d2286418c89f483ff09cc0ff4a3784e208da182c305146d319e633816102ba321a633cc7902c634824d7c9af18cd31ae6358ccf02be337263accc902be335a4d7ccd902be332a4c2cc8302ba31d24bcc979135e070c4c24979839207144bc4d6385520d126a8c0331aa1358615486169abf1ab408e4d5d80460e026acc5dd11b5355e0dc822e9aab11bc25f427984f209f2033cee100cd354610b80669a97006c0a24d47811620aa6a1c15116df004c5b7430985160c226a0c18b02a12dbe0138380852f00a40138297069d0efe0ba83bf16dd09b62a1862e836706cc13681fe830f02f46ff40f781ee061a020c041024534fe14682f5009a0ab25d1c34d174534f62a4824e9a7703bc09d427584ea081269cc18d0279128e25184b69a6f041c3a54d33823238e20f3c59d03cd34c62e685410c5d156e6f6831e856f1d242ad82b69a5f100c2224d2b85ea38e2694c2f50cf930e626285550aea30e42714d278b9e2b32691ce05087d347e0288cae890738b42414747810a0204126874692673bdc574893283cb15940f24d198512132a65ec9070a01327e35986c5127230e65e881bf043e093a5d2c59b0b2a105c1584b618a7a327a314c09d0c511ca62a787288db3152c36c49f3805227ca096c17502590016033800503e52bf60278e15023d2b2e020807095571acc2744a6f87ea05042414a67820e3bda1bfc04f06fd292e0488254943b1084054850c87af020404383d693bb04cc222433b82660b62199c3331b6e0cec6a349ab87e6104a217c315109501ce0c8832a8073151465e80730072075c12a41d99c9a060201ccd1905de34641818073197a15142cc842f03b2393401c4991809e048a4a3cd8f041a310a217c54504a902be2178aaa80e732f403982df128e15142cc85d50b9a16342e78019174a0ab41558e4d021e074c0a380af005e2d8465783d892ef1ffc175884c928f346417780738a1e01ca0f3c28d131501ce0f3844b1a3232f42a2859900e6245c2ea85cd0b9e168e35584b680e701cc65e85450b3217542e6858d0b9e2e945b08e4d126a00ba057c0af02fd01ce2d18d19128e2e5c03945a39a32317a121c2210485079e28785451a3232f45cb897707b20f541b4874906722b340f385a292ef2e5c2cc85451a3217542e78b611871168e2d1807394de26ac4bb89dd14962b2c13d81c300e632824a3cd19172e079e2ee899112ae079c2f08a67143a251c57dc4c90aa608846508afd0a5524d60bf80af028d168e2f28a69126a168c57d41c7838e3bba684c36b07f60c6a64fc55908411d962dd876483bb07746d18c9f0482357a657c0871a11328e6518da7195e08fc6b74ca39a3e08ec1208ca29a3f326411e8d64932705fc017838902b124d64dd89491326070c49a4adb87fe2b6a047c08f0779346e1108306808b01147264187830e04e268cccbd0a8a16642ea816b02de24941a140af9cda02bc11e817899a317746684d039a0623542f188e69a2f062419446ad804a1ab2685c01902d605bc0418cc101e22494027802f1a130d340154d038bba33c62ef88d299a333444244ce78782133c1a683ae825b03a4096447f9a96366c62a8dbb1a0611fc69c4cd58bba334e2f188d499a30bc440a4cc785be0d12662c24f0686330e137823697330cd42ee8b98871317347318388998300a401285cf065239dc0678cbf867200ba64ec353077530fe16c82d5031a04e25d9c599187e166464e8bb2989331246da82111b2532f624885450b3232d600485d4995b09cc10044af895e0f0a655c2770ac505360a6816895972b2c4d54c3f851a2b6a60fc2f310290b6e16d82d2971730fc6dc83991b792a4e203814f15262a965d183c295270ec41f383bd029e381a4f0ca93154a2a524a8c5df12a124f62de8b8f0b2924ee18a89e0926b26ec7778a1e8c3b24ec4a183131291117e49e861d1269073622f8c1f039a35524dbcb8b136d32966db8d79047636aa650c1c31ddd03ee16c80fb0b292b2e5658221149532762df8764992f043c0154c91851e0a440154b8f85262e3a02fc0610192017a61cc545158b2b142b34c2b844a159a21dc43b086a1652562c5450b322b142ea4b978a8a166435b42ef85de17745cb49918bc2264222fc45f18712e3e14a802a927b0c5c18c893c95c309d41004ac59c7e00ba551c2b305620a3418044ad8f9e0ac4147802a88bf085c1048c2a88630fd424f843088b337b4015811108390cd622c833508bd039e29884ad0952063c0734a8594723bbc4e44a83813a0f52177c88905de2b844ee42ef85de2e3a4f2c315062e279222cca8515461164562433588ba116c541433386660cd46a14ba7862621ca24cc4991186127c45b44fb89f62e9a647c8cb191b12544604c399b0e073461c4b97908e2e5c4434c89910e2174173881285d30ba417987fa8dd704d437540f381e603d42ca4a038b42280a642c2ed1111017e02f80c706560b4a640c09102d531fe0698091160131f625381350891) (ReplayFast.packedGroup 6 0x101623683a286a737b418d4201880e101401541e786a6079a0c3c1870401241620d812082f705ec6098175180d23f62a184db045a1082005c00b11fa2412762c4c303921392761cb4312623b060e281c912fd3aee2ee88c0847b08f46344eb9936e225259dc18b07d23904013833882170f5408583d2965f07245978b3a9447130c5114eb79ace163c36c4b3b85da2cea75ac4c317b9289e49d8a269abb2e3c01584db03690fae0088d5c87770fac1dd4e17894e385a529ca5306553ace13b832a89072534126430989060c222fdce5f04e617ea745c0c3171e3a2a755c9b5120a041c51c400b801623f675588fd12153a2e2df8e8b1c3123f618c88fc9c5f0fdc18f4b13962638ba758c31115bd3abe45887f3020e211a755c315062623fa754c5911d013a9e2ef887e9d4b178446a4ea385121eb2719c2c5088910561af8414940b28144404ae995d20a826f0c4a10975281640682ed108116862d385a1140913fe2d484fe856f14f415b4a93804a2a4a6edc54f1a4d24d6742893499bb151c1e9426d8b9a09b2057c5c1015d31e629e8c78998b0fdc66e49f3804627ca63ec549198903ee14a80fa98e3152412a40e787da039a549c01315252d0e14c8b4295b7173c56d40af8b4202ba5bfc5bf18f922364468c7085270a4c5bf4c57809a38ca629c11d0242013c48043cf80960d341e783808bf716142fd4a4798ae291c1cd839718a5315e6f08ddb073a315a750c11702220d226f4c27304092f665ec8de89d3b119408684249d3315243404e95835a28da748c54912b20952747c5bb07ee10fa746c4c317912b5e1b08a5f15ae1a5a6b2c37d0706012c1ea44ff8992154c27f4c739aca16525d4c51d00712236446845718e522364458451111913ee27d8ba911513a2620d8e789b5b013c6d64b73899a2dca743c44501de19e2740c2d705b209cc7184e7f8702171c1a74e7d85f631b6155858704ad1b762618b34821b0fdc36e831f009e0e040138351069a10fc222818f1cce04dc086802f03692ece1468bb295cb0a2c31b46c183961acc32c86c109c525660ef81e30a923c620f2c2e71065064e0b5816f032625640f2859b0b3a03c402080e483cb05ac0b789251c41064e0b7819303c9256657286488b5f2e0426e8e1f002a0472299c4c30b5e14ca275c28918d910b61f484ea837710b40dd89589cf3013c3da83829ceb213c173887492a70054012811e837706ec216835b12a539ce08a810f069139c602782d09a430aa44f1442d885a06ea456c7ef115a041c4214bc586260c64527412b842e04aa56cc36117891ea607a87a88bef34842fb8bc8860f14ac56c8306982b0a340f38c149cdf15244bd4e6d808e02825b8c1c916e127c64f289f0967f150459f45778aee16046f9419b805208bc11a8271033539860e48e61054539ae012801303c119d62e686748ca315743284e6999220ac21bbc377063534fe69f8d289ccb0a3415586e903aa04cc0154e618eba13925f3c54f04a913ae1a6825e889b13ac46988b1089a22fa275c4eb17ce22a2275c45b09d5397e2c2859305ad2cb62cc8b2c9cbb0334100427f80c209fa72dc2890396363c110871d02c20a8220ac10716261052376c291021e1bb272cc36d0745395e2a683ae9cab04fc3614e4786ae13a271ec1d502360ac2541c54f15052e9e2c8858305a910be2178ba7062e0c64430427f8356277a12cc25904fd38c671d820084ff08ec13f4e2d808639325bdc29316f62dfa6a8c1b9046d0e3e06f8d5084bb0644197417782ee09741c749df869e277a712c18f027137761d2804495bf1b5c77a45078a0e2b7a048c09102dd291e6ee839918b5283e1558e39130b013408f472d930a1cb24fac9f5148e0c4c50749e993ea0c5c18a89e8974f10bc5d38888885f10bc42f4e1d8bc626823b4c769116538665c786e89c2f04d42df84429c2b207c3eb8107102d12061fa84809c2712ec23d4e118a1a148a707c36107e22f12706c0510709368e02585990b360d346d14e0987322f4a703c0811696094a217c42f10991da63b488489c07202c3ff81950fa938062f0897092770c5c49d4a3d947a28141898a589bf7225c6fbc5e110e937ae17188009bbf005401483829b931ffc2f088149b6f046433f4c6b8a9636da032c06518d536f623684be9b6f0dd41eb4db586e21bc232fc081010a197a5a5c0110042078a352c46d083912061d686a5090108f611f823d19c526be5a589ae8c8b021c04286449b5f0fdc23084449b5b106c1c14d418a9218ba003c375000e1b62379c3c31a820ec20e8c54d06f61bca0cec4d103a21b62033c067033936ae4178da790a2041c3ed499f8bc6202a4b7c0df1759249e2ee895e8bb3249c4cf81c312dd0f2e1e585d909d11b062b8829c8bef17dc3604bed8896165c6d38bed097e234a5f6c59717d9369e6d3859b0bba22ca6d4c5dd112d369e22d8c1b1b4b112c25f4ccb8bc2221a270ce6f09c109a61348ccb0c7d368e1e783849b2b2fb44694c8f908e072c46c4aad8bc22ab224cc499191e23526c9c5bd05b9363e14482210619362e2a184d308412f262d88bc89b13072417182870f59361e1398b0a9b03166c16a82d9031a03ec0da81389af30c441834d77984a0e6c6bf4635802a18d26b6c047014d35a614782aa9acf0dd418f4d6587fe3272690c1ef0516)) (q (ReplayFast.packedGroup 6 0x104a228c4510e61094e042808104a52f2626485531791381e2a480851c0d3ce632f8a4b01a53cde684832d06f612b279ac49104a92ece0e78bb29e670dd4377437786ee0ab2552c3f9154a0d2a205c40b14813cc60e48b208f571eac01c4f2f853a15b42e14f1f88f63c7a796c49115a205ba3aac75510f13cae10180151c993c1e13a85669df3173c7654db1842236c2541cb3d163a2a0a572c3f315c93b862ee8a509dbb161c78f414d8b760fdc2308ef8827b04ec0a6813c9d3b1b646358edd000d0dde2c983769cd3151c2b34bfb8b9e02c2481cdb712052dc620c8ee08dff173437f4a93804e2a4a5adc3fb17f517de2d885f6941f16dc74e417785e22dc2095c59d16b503761468a0e80cf03740334033806604aa070c0e102ed09e606f827887571c8c1d5862887d3164c1538f06824f39a41de80cf024e0fa21c2c04f070922661af835d1131350e0678d4286ff16541a7841906fd1a96352877c9e5311744594f278bba365a514c35f06ba28a275dc4571d75168606185a094b7173c52d83ff09a93c960178f0b885a1122783cbfb06ef0a3c6c08377161d113622584bf08991a961b983651b022874352490382321be418d81db1e15128e23689011206128c783836507793a3e2318e8e93eb060434049e993d227d276ac58f1daa1b4a791c11917dd116e54f845b157d3c8601384010cf13c7e2c982910cf13c6e506845b13fd3c5615582b3022a2c3a789c715161e0ab20c6c34303220634220473f817a02ec39f4f1185d6217a786ce6b0561261615582ad1cd6261262bc28f18ad155e2ab83c89d9f3b3c1274f0b83a62872784c37b06d600aa713c28b0442389a783ce690f093c0e2a786809e03129c4f74d0f8b36343a77ec93506853be674387429de7152c6934ef1824231a24aac5e114f925464a889549ddb17742f18a0c93f7178c4b849f993f6177c4fc4eeb929a093a774c0f3023d0f5604a83d493bb0124026816e891317bc244490988062772396c72d121139961b58e649dcb177440a4ee181ea264276ec4cf09a23602732c4cd06f6399270bc3f708c2385a76bc935005d3b56088831a9da7039432849dd8b7e2772759c1891d653b3e53582509d6b0c0c16c4d5d82720b5a45ccd5d1171186e2f2861a88b30d9422c4ea18052005c0f04e8b8bba178c55f4e7387ee11221f4c34b07d239a26a1c6ef1a860d2a734c3f90de603c41e14e199c320b62732c59b143a24f272dc0b304a527ce00b89f29c5f0ab45e28a0e9c330a34164813901de0ab26f6c457100d360608d8d808cdb093c3368250999f333c20e4cc5998a11841c08e2e9b2f230422888b288ab230422a88d4982b173460a4bab97563bda6c0c1130055357622888aa978b03bc16c40fb81f630fa574c3f1020e2ba42084a2788021352508c4611c5d27be23084b69277151c6934313862627bc1898bc514210c4e5138313127627ea336c04903c519ae17688348c1713146ae44e7898a19ac336860b00da15d4273871d078e14b26aece5b09c5223e2f1888e9a730a1c3c64d1f80a228725d5c14117552f46358853b17a1343e1fb84d49907164c18f4c539906314a080c10106ee00aa676c31b065a0ff41fd81d5039e00aa671c5090a06360266dc289179532be0d781e2992f345c1a14c9185fe0d1263fc18902d11e863d087e098af254c158421d838a2b5413d821c988b15445e440038006336a1a9c00306a508060018200982b000c6ae4c138006315a600c0031d152f9e0018ea09767000c7344b95800639923d4c0030f510d26001834889ab000c26a4b8f800639ca5adc00318291946001865093bf000c4ef4b598006347a599c0031c3124f6001893c8da7000c369455b8006156a58ec003195d2c5e0018bb288b3000c22c4b0f80063242256c00309592c260018b8e94c7000c63f403f800600fa4f9c00313e51926001864881a7000c069402b800600aa50ec0031bd924fe35f8bc88193130c06447a1820e20d23cec54f15991d862cb86748eb7167433a474f859234e2398c75b18891cae2a7862e8e4b134c50e47198e322b4a391c54f013a094a38ccc130d7502d600180b48e2b000c08a8c968e2303bc09c470d87323662381c54b15991bfe2a08acc8dfb0a243c6432d865a0ac237cc119065a1b42106c1190da2164c20e40618a8e2b3200ecced18020834671400396b61484001401988e638d2007c3991a99000e58e870d0e9e000c007872b05d61be2007c2b505be0064030801d001e165c3b7864d0a360e04391871106ba14545878b171b2d000e5ac86ff0e1a1d3c16f80030ec21cac37e87310e061dbc71a851b08de0a2438c844b0a2a1c8c38a85ab07e23ad4392476196121caa3a7cb5b0a422e52383c1190635069e1068d0e8007000c16f8b950a42069a196c59306350c5e531829e8193155459a40c7813a2f9a02fc1190636164c1564003834e017c38380c9018e148419686ff0a2a000c18b876080071d3c59980028e9f01843ce893f0e9d1d863d0876105ce000a60ec20f18393b362da82569d9715245664ec9842e30ca72dc6b10d76199c2f685ef1cb53b1e1fc80fe99b7166c079841918ad322e2af8d1c82bb05740b0815f19b50576634815d1915304e2f68242980f022c6344187830e38b22d0c0c10655061e0d580430a2e061a203c5a50b41) (ReplayFast.packedGroup 6 0x88c27c817103ea0f7c0f6400585f60014092814708f63cdc00282fb05ea07ca0a3c05f000a0ac414883430b0e164c7338444800b0bd41a182cf05f6001423d811b0f9e017c1fb8343054e04940a3400586863c5c17d82f500be0cc41478b9918ae2bf40ff8b27000a011c053823904f206ec5b28e5684f331546cd8dbb1afa096c13c400585f62e6457e8f1700be0cc40028b65068315141d74005964e148c0dd84f918aa366c6dd8c3500090a3e1a182f5051e0b3e7298e6c851f046c3e7805f07ee0d0c153812505f6051e2ce893509aa2d1c291405f80be3cb40a34235892205ba109c99f102508361be83eb0c6a04641068d1f0839017e02f82131502051c23b811902de00e40258235023205a46db878106ce0ddc4b48cc103c212b211ac11902d200e42ce8b6f046a2fe447d8e77068508d601c811902de012c1c083511a5618d40ff86d10b1a161c68a86808427017c0a3821305f6095c28d85810b0e2d9c156811906f9084e02f81470072367408c820d06f6107202fc05f04260bec28a83411c3239ea109c14708ee00e46db81190df20c6c67685850b16163c4ee8acd0156345202fc199028e017c25f8d8d148e2f0c28a89810c26084a0ccca470331051e1678f43068a0494167814705520a3c11a844b083a0e8c1bdc58b07f601441a4c78107010a3e0e984f503b60d4a11ac345028e0a94154812505f60bd4167859d0a4608d40288675051e073c7378ecb143a006c196836702023a5c3a78c8a865b2e140178e851ca629aa147c2cf028e08d45fc80090f0108d61a282fb17260b3c1a2814705521bbc17d812505ea0b7c2ce831b19da162c3c0867507de08d446c8d9911c6239c42e887111921fcc2628a0315c508d620385c30dc21acc63185dd11b620b461188a2828f051c1a2819985f62e4a0a3c2cf068a0bec17a859d028e066462482351a7a3b2c0bf81b304d33b8c0b84235936e19d4624844b04d22d1c11a42698b9e264c1a68e05096d08d61ab87811d7620ac46c87f31142071404583ca8333051c167834505ea0bec0cc841b06f607ce158858d0b0e16441478acd03fe34520ccc147059e081c0f98ecb033107ce3c08b470c6906660a382cf0f9e0d140928f09059e0d140928de5040e1e040a387bb0f9e0bec2ce82990a4613e433a8ccf159a10740158565054e0d3c6c1850b164e36840d081f30c6614d462d8199046a328a11fc5590e49051e1a282fb028e112c25f89b6828f0b3c1a28147002a00a425682f50b3a36e433a823f1cde31c476583c11cda394c017423f801216740a38029059e0d1400a84ad148e0bec6dc8675051e08fc291841709ae13e45d285070b3e142c3868dfd002a029c13482df18c508fe2a284d1075d051e1a28125059e37940a3844b063d051e2ce81470cea31f20a3c34505f60b3c092863f0a4637943e782f50b3a19d4196811b054e0d246dc80a7196e38443408159032e051c11a8179047e26541ae89a29c23148c2e885950a161c346fec8131b8337f41088b8a9b7300243264cb78cea029c65b868102b2051c11a8179047e391265bc0a70a460d2427c85d10aca1654285826905be101c631c5c30dc21acc631463f8a8a0ebc2c884cf196d07ce31f81f304b63702134c70d1c2209a41088db89c231c346fecc2504122e2a631c5dd12e625d4631895a9bcb164c1fd8cb79b020ac2134c70d073232dc0d48b8b1afe09a46f24d158aca3842689c58d168d30466898d15182137b6725833e9b3322fc464849f11cd363673e8bc2936f26dc75c4c6b863e31ac50e4d5b8e1a083c5c54c499bda204a618cb0f1bf926de4db8f408d1330c41ce8d98881338b403a8d290e7d0b3e3ad8688816b102405a421389f6084a05ac421059e021c05a4a8185f60d12344ca811dbe12446388c571daa2b4403a82fb056202ec23b888d0d1208d462441ff83fe0d0a593cd5b164e309c1088d6e9ab736347648d5a9dbf0d1417d84771b3b22341038b47068a0bec23b888d040e2e4c6ce806106f9367617d8d9c9b3f3b944094d9d88ee291a624c06519461f5a619c04f07052a06716834505f611dc6198051150130ce1a282fb08ee22345f88951150312fc540410981d204225f8c20703ae2e4c7a28a46950311dc5238a809787291c5c94a81911e2a024a8c4f50fc5235e618839b1b39084e4a88c4911ae083c1098c4091af30cc10d8d8c81bf037c619470d8e1a30c244fc8af11ae231c5e1889e8fc72fc41c1464f87b207da23fc027002e047a13ec06508fe1f843f2835b0fc5037e6cd83991b3d001606f825b04fa193c76f8ee700093d265ac834d03a60e0a6a9c21b0432084c6a94f4781e603727a2c79d06f91c363868d9c9a2b0e6468a412585ea04927a1cad11c5a0114196437b89e20dac1bd84f5159a12b420d8206969b371c5a68c4686ef106c1b383769e83234c22988be895b0bd409284ac9dab2b4471682b29c370ac42c983909c330bec694828d0b720c841918a1b1c3137f66c082ac89fb16ac27e4bdd898a2f72536c0d114d9342615582ad009a37f25e0c35f17821ce2641c4f309e2320c15546d38da62c240da4baf98d60dd476a425f9c0a12ea0cec00718d60dd42a58d0907b201241a9819d013e02fc12f8e1a8a531acc3628a41175e14a279fc3f9154a0d341e14f3d93160d2449e4f3b8ade))))) (q (q (q (ReplayFast.packedGroup 6 0x145c344493f99aa3b9449f8535120d251e2ee808f11b524fe04785dd120e236c41681c5000a1d6c61b84071b2e170c37086b315a61dfc54883611541241e2e08c9091df0d841ae8a7491db119c3a948eb86c213a2474c5c10bc63bb44ea8abf11372d0c69c486f9b7a148a3f7cc371b2d1f8e0998e808f9f389425c408f8bba023c62c44579182115c44b476b87e234623a7c3f51a311d260d485bb18410d2e2c785891d51023e28e850f011d0d0609386ee811f1d3c5cb808f0a9a095463e801518560282047cb970dee023c2a2859906960d042c485d4869701144c98b46811f15143a4808e831f063c1a5456b820e15ac3b585c28f770bac4d641279702049a3dcc9d705ca28320fcc5c103f10d4e1a98313071627a23d2c5bf0b2a1114164802e8ef7001462f4765849e39b405e82368e9f17045d447479e52225a392cc1f11111c6622e80b88e0f19d4471423f8a7a08fa382c9471ae11c0e2ee87019e22205237cc73111451bde23d8c5e8d132a7c54e868912bd1a9626c8c5e8d132b544cc4629821e0a342ce81cf0e2a277c0f386288d0f203417988808cef0d3c0d7420181022c9c33b412b840204aa341c5051dd103ae2a180ea8cef328c3a346558042008c26e464f8b3a18c231fc28d056118ce0598250875b23241d688a085d30ba44bb45bb835230b41048c3a8b0f2f44569435b86b60e2c65941af835e1a0a2b1cbb3005514fe2a48f388a6b36f4002450b9272141e4838e8c8a0716c40f78cbd15a90986145826089b3145c00244d587e62582268c2030c2635a2256c4c5193e24fa228c4510b861b8425683f30e6218dc2618a2c895b28d42568a3088a328cc51d8451145512be71e82ab039e30c2256c3f517a90676799819c84e708141398342816b39ac05a40cf819e054223dc51d000909e60b7827902d111563338e2687cf09dc1f3406b80d62dbc37942bb8e021bdc15d8704886f319c63a8c6886ff0a9c1bf443387b2011c04f83d3017e1e921b5c36b1b01105e11e8ce0881330ac04f43e98ca210821f3c7b900e60f9a1e5c0730dd109e602582788523150414843b787da12da007cc17001e35221cec54706da0f620cac1950fe50dee23f8c3286f3046c2ad427d86f60de413e437b9b9a312c1cd8dd086f30e741cb8c4c86ef12646ec43699bae373c1cb8dd280d72e145d18d4300d509e60b780a301760ca20cdc4d9033609e21a9ca3d13e20c644f28a12859f2874352419591a6065444340b18b9a02c2148c5cd0d010a3e229885684fb31441cc8dd484f30edc33b420d9c9e29b424d844883ff12bc1f341f38bba11520edc58d037738b456882b0800b10240024199849a09542a18d5083133c540e781d51e2505ee2e785d10b9a00bc68e864e81d71954075417389ea148a092cd5b169903f61cc8d7e81bf1a2406f4005800a0d1202fc17302ea0514756814a800b0024030800500be0bec01c405f800a03f41be805f041a118417d8d0281fb0bd4002819905f6017c0bd847b0686167425d8433086e361c25081910baa049447d873f10de148c68a8d1701fa2e3c786417b87ee1c1a0a9c679004e348a0a3c89b004e0f0201bc0510fc5001600282f5028e076c0eb803706863bf4729809e829b154c40a4147824a0bec17a805f0a4600dc2c585bb0686394c74b82770c922be422440378b3a193401b41099b9e313c1cc8dd2806f001401b81db03ae029c77e84f3159903ae2e684d3028d00de002805f054a049417d859d0a4600dc0e781d50a92159c2818009028d00de02f814d05f603ac01b8b9281d7129425d4037800a2af42ce814d02a60bec1a18e6b1cce3a84225805f054a0424154874306fa0bd472881bf06620a641de86871a2e1c340758189006e08443eb87ed113e1c643ee4037982205ec01b4189837623b447488ef17be23aa0a9c4bf029b0bec0a6815308f62e641038b4682bf07bc3f74153800a05340ed84f503a60aa40928352829b001415482fb05ea017c19885230b760d0c0a6847b17322fc41be8e511cd62af413e818902a60ffc33c414d80be0bec29185bb029a0014152812505ea16740af8b6f17f218d44ef8e6f0659057e02f83f7000a0aa418d40eb935e2ce41cc8c6718d203ac0af8cc8829b173400282a505f6017c2ce81090a7e2b320a3c765144e00aa084c5cd0a4616ec63c84d3056e31ca06ccd010732341201bcbf7182e300c06c8b37006e0422075ccd707323362002c05f028e001437f87030a963a74779858b0b0216242c68c57075e0ac41bc811f01de3c2c0178cc3181100160a38005029a03aa0cfcbfd04122ffa0a6c05f029a344c158414d8a8a118457e83af0b122d1a075c147000a049417a805f0a8a067c1d780eb15fa3b7415840eb8a8a3c0479b868101d616046d741478b3a36e417d82f5028e315c0ff8b9306fa1c346e08d9e828f001402f82f505f605342914005800a051c74e8c570a963bcc17d8e9d08f6049417a805f033e0ebc1b48379161e00ac2b382b101de11042988342833f163c2c885831d0e0ac20a3c2f500be051c158858705f6001409283e91e3d051e0cf804f028e047c0f6c0270705067e17d814708f62f0a0a3c00502360d0c78b834305ea16742a387810cea349c00d8b2502b2394c0bf893514da017404f8e9f1d2e01a463e82770a62158c0d9877b033e) (q (ReplayFast.packedGroup 6 0x6fc4ee82a915a605bc0518ef907710f0e2ce85471276193435580b300110ee626f889e876f02742a7879d1a160f621c4c38902fd0ece1878c12866b0e8459e432d8b0238a2187c0290f65069678b81a502d109160ef81768163177438080b0846715040c5c5590acd049e312818a8163317c2ee80b10b4e217a058c1270466153c05880050b82177412285e31dda376c4b88ab316be154428b8abf098612b4746891b0d7e0a4425a8ae51485091609382330a9e02c4002859d0bba1bfc3ce830f048a0b961b682e4848b153c2ce86ff070e37d4002879d076615dc1228b5f0dca145c11285c30896365c25b83b702a6192468e8cdc861f246419a84468467170405885dd024e0c3c11985e306aa3bb44d08971127605945de8a4308aa1ac2119c30f016200142ee81270b82178c48d8eed0a2e26844b88abf0a822b54358853904650c3e05881270dfe00142ce8547127619341878beb0742168a187c58d0a2e10240238049056102c6093832d0b3602c42ee85c1061e153c2ea838707860ee414385a70f5a06fc2cd854f0baa13141228e971a7a196c27b8551043e15cc1ab86c68773166c2a785d500360e1c4f688ff0772282a1e1c01b0b8223e44da89d30773050417f8b48861f0ee405885dd061e261c66d89ec8773049c05885dd12fe151c4da822112623b045608586865b0cb416180b10bba27fc6c4895e865b0b0c05885dd07720cb447f43b98bba217c14385a7098a34dc2b5865b0cae155420584ca865b3624478430f850e36245e5892a81631774093830f0a9e0cb405889190b36292419ac5d5070e3bec0a08ab8816302c4196c30f065a23942ee812704ba1d5c0c583b90b82178c25a8643177a0cd41f9851712e22c8c22d43b991fe3c6c2b589fe8317153c1dc8bfb0afa15ec1d883c3167e062c1ea8650865b0c3c42285c113aa09765af855d0686097425d430f88ba0cb45c185dd024e23a42f184d30ab2286452189fb167e087c187432d865a11742ee84bf0896118420385c30dc21b04416445d865a2114058c59b0162049a196c32d08ba17747768e1d0b4e1b0437085c30b8223a428b833488bb122c196c32d0bba2124459822b1b52145c470889b10bd0cb62ee88f9065a1b843ed85a713250cb632c86c11c2a1d2c47942e59bea1df2122c54f12ed049e26f812719a907e61af8718824f049c2ee88a2824f317c0fc8535024d07e62ee8c65024e13840df81f9000a2d7c28b8551048a257c2858a9e848b0d8427488e10a0e20520fcc4e1024e3a8470685dd18ca00140df82e5105a07e4550891115a6022c35d85ed048a088451c41f98a2e07e2172c127000a13847508e0d0bba31940df853d0a2e238449c86b10a7207e44af823395823a320fcc36109c2184c55e882d102a23843fa808b03de326a093c12705ca0cb40fc812709c206fc11982870bba1eb4548432d89c20cb42ac8b5f03bd0cb609382e503f2049c27081bf04660a1c3c685dd151d08ce2ee89fc83f3049c2ee89c6824f17740fc85dd0466138409381df111e39bc2a486810b160cb430b831a8467177427081bf0eca077c22e888f108a2b4c2aa86e5111e138411985491cde170c340844b0b160cb418f445d846627244ed87310a2e11723b2c4e1037e130c49c86b10a72077c2a4856713663114498445d937e11744e4475d8eca0952240c49f09011c962ee872488270d8420946f98282352a2b6c1c5048914fe269893c89c314fc62f43e9850e1382172c56d05e20b9449b426f8a7a033413783e88d130d7427546438b82178c48a84b50f7215aa2b6c7bb125914fe66381768a07130c28144e786ea31aa25ec0151765128e1718f3082032d6c08044898b7a338a228c1cb09cd0d066298784865f17743b4426982d605bc0788d16845711742b5417799aa26542ee856d02ee08ac4a188f10a9231c43408e6f0846352c0a0896c845715b4115826902ef251c11585dd04e205dc4ad88f112be25d40838b4515b2122435d4177865e243c5438a91020e13140bb432f83920a641978aa1098a1da40bb432f85320d8427486bb0bde2582187c5c103921cf42f1835502822ef2115c271053215b42e0830f18f615ec69e834319220adc11583230a7d0c3e13885dd0ada223c4a3812712b6243c5178a870392299c3ae87ee824f049c18781c910290c3e14484eb0f1a23bc1b08517153d049e14c89431d5628e40e483610c8501ae1fc84a3024e01ac1a0427199aa15b43448270850b1abc0b54271858617742b68947000a36f469e800516be09c469485171722087c77c8c7106860cbc18880bb032239b425e82b10896119c14285c30df211443708911152e0504334830e932b1a242b6497796be24fe2a88c3884d3152469e8c710d0214dc211826902fd223e2cd8c7a8d132b9c2a483430976292c3248b5e8adb17744518977128e17745a1856d1c3a178c4fd86890d7617bc7778a428d13178c5a1893918462afc28b888e8adb17744a389771686023c49f8d290d1220b436086e1132a1aec2f7829d0ada264a4cac4e909c60d5c2b48a110b86115e6de8456932736942e149778bba24fc69488488d131a2445147ef927213a4547835f0a2e29ca344ccd310922d0c41686c10dc21a2435d85ef053a15b42e187ef0e8d1a26274868906c2257a4b0c76905451a263bf88ef06c2) (ReplayFast.packedGroup 6 0x75416f867c867729545348a591216293c5ba835b14a1075e0eb867c86570ca40ea82df06550ab615681d4865716e41468e390c16074c33e432983aa331c182c0eb05be0b3c177c68711b10b3e14685b909aa38e4089868f0cf905760ae8d2502ba28fc6664065886e01941cb89ae853716642c78589099e16fc58487e300550a0e2e7872a845f17ec20341e78b7e0cea0eaccc7026b04d428d82ee826b331c0758a04814b20ac45081211d5e029460387f28257004c01381330806142459940fb87120562075c5cb09be03ac010801105be19f43ab81e081d70e7c2e5828d0536167428384df05be122c2de80fb025634cc33e8e39021e04545c78a5b026a06240e780eb08022fa42e88b7f068a1154194863302f205140ea81fd05aa09dc28641d58656298c017812f094a0ed41a68305160629c40cb41359c722e3c08a810f0cfa16f4146859d1d4202ac58d82d5026a1a440ea8eff065507562de8c13087610f425c412b81f6122c1cf85cb05be04ac637867d03aa38e40e787a9051a3424476800508fe30041e580dc825703ec1cf85cb051a137c16f8c6f130903ee24585bd0b960a6c28384df05be03ec0f38d330cfa38e408781150ca206fc0e78103025627844718459099622c20f3c48b0b7a172c146829b0a0e0b7c0f3822f1c7214dc33e81fd030e0a0c68482d7059e173c0398d9904450b3e16f85cb051a16f471c867d03aa111c29b42838b9608bc16f867d03aa0a342458e390a6e061c0fd81e70536141c1cf859d095e044c16789f30256352c14188a106ce065c1ae857286cf106c3e7820703d615f4215814a85070d9c66e83b5050508be2e5828d09be0b7c11789848997168c45044478b3a1a0a117c48b0b960a3426f82df1c7219f429b811b0155079e245839f0b960a3416f8d3f000a34ac29b81fb059e13da07dc48b0b7a172c146859d09be0b7c2e684d301f616540fe81fb045e19f471c810f022a194438a86290256150c0f384470ac2091c5318df102d508be24585cd05be172c2ce828d0b7a134c07d81fb03fa08bc7a38e38845f16742e684d30b2a287471e822f1431122e1cf85cb05be190c348848b1a6619f471c8115020619ac26585bf0b960a3414d859d0a0e137c16f80ab05aa238c45886311c7e3a5a318c4df0c6219341f78ad91141122e16f85cb0c860a3426f86970916261234bc39f18de190a348cc370009190e14d85cb0b3a141c26f82df198e190c6998e3909aa040c2c0866b0c9a238c450861f1c1e15f2321ccc7073e190c335829b0a0e172c081828d0b3a0b7c348867d039e182c2c085491df2193434089e111c6228456c861e8d230a6c2e5828d09be0b7c43789848cd71d6c2e546438b960ab614682df055914de2de85368c4b145c6f6461794ca13a22e5c29b08d7331c177439f8536141c6ca42ed88d634aa14dc5b909be0b7c321876f04ae11bc14d851509a90a6e14d85cf1a820e7c32182df0b72095c2378cc70e0611cc335835f0a2a1dbc312877f0d621b1c17684318bc220ca176c2ed110621ec43084c30b521daa1cfc2df0b72190c3b7825708de1454239844b100a2004407835f16621ae42e5839f100d0a6e16f85b90c86095c23784730ede137c28a84d50536185c21882df068a19ae335887488632d4c22582df06be103c34b86910aaa1a741a287010d561bac41d843110851bae1768ec51105185e16f84df0b72190c3b7825708de145426a829b068a1c0a26ac28d0c2e38e430581cf0cf90a6e16f86430ede16e428a871109aa095c239844b068a1c04400880f0d8e0d7c26186eb081e0a6c348892f0d3a10c2388c2df0b72095c23788048e0720e417688788e03202441e82ed10f914660e48bc088d70a342dc800508d6146430546ff812a0392375c5a90b56258a363c8150d573214424455d908a07242ae4617851a194430b82af1cd61a3e61f8e4b14360b5c06681388ca30a3433e8e39022a043c0558c3e8c87331c3218ea510fd190e2f38cc71035189640e82ed102d185e4a9860b8c1632b45e28c3e8c170b5c16a8e5d0e21161e4058807101e20042c388028abb21140e58928847b31a411e824119ed082e105855c8bdb200c1b088048abb354c60e8c18841708541058219185110d62ae85ec859b10d416645ed8fee072440b433b852a0cea06cc0d918050f5623183d506e7045c1b9831a83ff11bc71a418f823a1bba07bc0f7031e07fa2d3c35f13811396359893885370fcc29380b905361a5c2aa84e48b471e9c209458786ba2f64511457f8396182a2becaad14ad15de0dc824e8ae7243453f8141144907fe1fc81fe8abb072c5e6453f893e29ba29bcb1b01de30fa228c22108a2363a285c5cd0a7d04ae2e7812a8a13300419580730dd5141e16f83450e4913de2de82df1c720a342ce8d0901ba2c6c28485051d2e03ca265c5bf0cfa073c1468549095a0b6416a813514a512d6146801f018216846ae41e78b9a150c0f3868e895b2b842b3448b8b7e0a3415581cf1c7211fc6848b9508bb392c16c445b8b4214145d34459821e2a0a22accc30a6e0b52223cd8b07ca158464e43cb82660f2c3ac440b8b1a15fc2ea43d78022008c1c183d6880f0cac72f43d588b2156a1dccc5f04e31c0c48380050b820a640588cd50a6a30dc3ad8407097611342e186e1068a1cfc35983c304e2))) (q (q (ReplayFast.packedGroup 6 0x10de43c85e1116510b640a88031012120440843ad875a238a200c7e1111615ac41a435b809a357a085c50f02162e5c2a2834301c7038c2b3410b972e15140858bb10a1e2b12085c51b175212ec5cb85450b32100428783870baa0cb42c585890b1a02541ad842d021510065cb85450b32175404a8400882f22846a387f2881336c4621436d86ea0db429144078b322dca200c54709ea143c5f5804908110f2e7618973134a070c4ec439f886a0f2a085c5471856042a199c5ab07e21cda09ecd3b02790b862ef885e844b3abc77841e58116079210dcb6717120df20f4c49103ad03c602380f102ce04720ddc1bb0b9e21242ee8b67108d06ee2a38567072a13e41128075107a211442088490aa6151c29486bf09fe17740f48847108206ec5b38831073e352c0a087d88377077c21a81bb0b920a9210cc201107d08562ef883e841f148441a42018bbe21220d9c51b15ed05b604e816d0e450216193808506661ffa042c0851b42083c6df4085864e0b7c100821918da086410a81b3010a329469e821a810b0854042421b923a247c17089228433080416f8400842b080416f8215043608642008d6e842b0b7c10a8ecd0406081400a80bd0a4201c210ac2df1882085461384019d9a184a0f2c8bd03c90d261a48ac285b713242a982da87db24bc0e2897c8797209442081c310190b6e110828b05b50ed649e8b0a81c70fb465540e181c6038432543b38f5e22d207ac121023a03d418f43af96960eca096c1630ce204b210fc28903962b4c11087ad0d620b7c3338d79067d05b60b6821f1ca90e7e0638e950f790dbe0c38180812b153404a836f09ea091c1ec436f8b1a16242c0858b0a9a0d6c1b78f3500110256034854d09ea0f642c48729012a0e7a02fc05f02a90e7e6ff800886ff146c3d543798ee639021bbc11919d90dc62ed8f3a86d72c542ea4369811621721b3cc7113ba3a421adc599075e17442ca43019bae0c0462743539b4236fc1088c5a86771e84445432b89ea0df2194c1070c2d03060608b26864b106c4c8423d847a105a183c0150cf50c166a68c170736353a180c39b1ba50bbe46b8da083271924040819285db11f4254417b802e00242488071017e394c0bd42e99bd6022c42742ad855a26f4002895514990aee17b800a855b29f415d82ac85b70c6418342bb8576146c53b42d58dc206fc39d42bb857607244a742bb8576288416a86fd14f10aee15d894e85ab29f42ee851514f50aee04582e313ed0ab62ee8a7a854b35dc6c141e5905e07943fc429b82823b4213ec2fd0b720c0a13cc08b117908be473831910e107c612d820903e1080604582e91911075e0b7816b01e201020ddc20b039906a63c2841d07460ff413c41a78abe1432095c3711205046e415822110e10376024824b03c103160b4809e8183030406280dd041216ec2158c0c81bb30842158c0a818b06a410b821116550306062842b1a1a069c607408588be1872008c5e71291002e00283010a2a0014005858d03760c9c097835303d5002e00283010b92002c060867f055236dc0088e4d0042080c0428201097e13ea060c00b018200140618325003e04ec01082030576001418085c9000a0c0428d80050602002c01082030022393406e811b0e1d037606080c3064a007c09d8011023e0aea005c0050602172400582a5000a0c04095859d16ce03740058e2d148e075a06ecb6f0c6a171c4ef400b8016001418080dd15a201142e48e1a81bb001418085c9000a037400581d7060204ac08d878509520c9c217837682371674153811b148e2d9c73f40dd800a0c046aa800b8256002c002830116ce0df479681d70b92291a005c1d7000a08bc06e80750166011472680130176054405e8325060217240ae800b06d1057e0af87da81bb001418085c903ae04ac002859d0c9a0df406e422f800a0c042e481d702560dec5688a4683db152409a41d7800a37ea0eac1b30499074e00981ec826b02cc12a412b800a146c18040eb8b3a0dfa06ec327085e09f2062c5bb1ad5001e003808e816f323c415408b81160314043802f016e02040088dff1269031607580dd02560314289808b0256004405b80c101d603740628135051a0b7c2de84b5099a16644c4822f08761c2c33e8dff09ea291c3a882f30f3d04d6062851101d50316146808b018a030c06080b7003e0b7c57685a105b504ae09a80dd81d6022c00f82df03aa00140958ae701ba11b46418acc8257075404582df00420bb439087c08117022c28780ea811703ac28e80eb05be07540458e3903ae0a342df847b0cfa01340c3851b03a604ac01c80dd06d60de423081551c060a6c0b8820f02fd0a6e2e884ac830f37fc0c3828105a9075e0ea82df01d6022c33e8e39009a074c14d8b1681d7022c07582df068a0bbc3b787448117022c28780eb03ae022c28a82ee83af075469580051a52022c14682df0c4a14da045c1d5051a0b7c045867d1c72043c34785b9198e2ea4182408b81161474194408b85be075419481d706b60d9c55e8005055a022c27a85dd0bca0cea045c32903aa0d6c16f81d706560d9c1568abd111a11dc415808b11410ab60ea832906b60ab416f81d3051a182c2c0873486cf0b7c0ea8329055a0d6c0e983668713001448b43678a960a34196860a8117225445f88df0fe60e2c0458cb886b7) (ReplayFast.packedGroup 6 0xa6a0afce35068a0bec2db82850292165c2c983f701fe38d41a282fb0b6e0a140af401d9c6a0d142db82fb050a019400e42ad9cce0d0a14dc67909de18aa0afc0d905d103fe27a879a80cb011424880751c9a02ec009867907fe03fc174806502bd09360ae817b049a0d1402285b705f638d41428bff19ea33bc14bc39b05d1093612680df05d10a161b78120849b2b44679415d868a0b7c17d81bb1c6a214c0ae88bb0b6207bc14d8e3510a60934460415d917638d41a2885303de05ec3f382fb0376040c08388a502ba38d442982ad05de37a44608301049b0c640ff415d808a124403a839101763b1c0ae418d808a2b441d1417b868a0bec71a817b0a2a06344e68a01050a2a2429082ad0a360932142c52108ad093622a8aa6831b148422b818d0685084652382e8831b14540c685b7088a34bc1ff8521068a146c17d8a0f1a2e2eea0d4c1a907da272a0d4c1c904210696142824c82f7148421a845702f613e414b85b70a3638d40c6844507de162c0d48891097e2c8c4fc418d8b2e19d428d85b71c6a063409b840301f22a4c70f81a50b290a5e2db8e351e4105ee22b834505f638d42cb82ad02f60ecc00b8e4d148e171c14b43b388ae0ab40bd81a9968e3cb46a08a4706fa2ddc0d4417b9c6a17342e7817b07823cb41d981f488af151c5b3845f001106961a28e350b02054c01781a5088910d61a282fb037510b67968206881b18ac69043e983de0b8c6c843bd877a1bca1f0c0b300863a421e3c10b0a4508460e1899a83e707cc2ee84571e4d067e77b8868803b00740cf82170422337a1bbcb0d188d0dc62f88ad10db50dbe1fb8e8686cf316c5688458862f36dc1bb40d781ae285214dc2870c4d07fe14d81ff10c2178443941ff829a148418b886b0a2a21b443985df10d20ba400281bb03fe0724432893917821aec43385ef0ede128c17c884a83ff07fc4358317862e146c43843178bc6042c43441ff83fe0a6e43885dd10e507fe0dd88730bbe1784434886103fe1454425886d029a130c25181c90ee103d607a83a283cb0ba40f282990a2a209c0a6843505360c5c61e8820862f0a6426f81df071612fc2e48d728537022c171881883cb0a6414d82df068a079214dcd550b2e137c14c829b11f60c5c04e8b3d1cf205ba18bc4df05d222641be8f2d032d0a6e17484df06ce0a6c1be889905320484680836705321d542f08768853705340e4831705121eb41b787e5115e21e409388b30536229a1b7c1c906be13aa18bc8650fba0d7c18b4367853204842a4817d029a0724136862f0302052417c87f11b121eb4144884a862f041c0e482a31cc20dc432e42e985d2224c29e85cd1b5218bc44a42e9912e37dc43183171122053400281bb03920ba475143178a362e4a109c211029b367c1b783c708960f8412b82df06ce084c406814d0bda201440183d50376130c36e86b10d721aec2ed85ef062e103459487fb1c6a37221f0c367042620340a685ed100a0f540dd859f0b6a16dc2dc880f100e1fec26183f107d105366cf85210426203428a880f09860d9c401880114461ac429c83e1100e0534317853d102213f440a43e184260d9c50743c79b3e0f1c40388150bbe30f440543c79b3e084c406836710060f1c4028ad709860dba1e3c4271b3e0d9c1ea8213101a0f8440783c70986053474c8521073e077c55d880086df145440743679b922054772881306ce0f540dd8213101a1ff4144842d0fee0e7c1b7829d0cb6155428a8939101d10b62cb87fd0faa0a0c47d88090a42006c0a0817d02890dbe1ea81bb042620340e58ee51026177c40587fd06ce1f5416f876f0a42201c2bf880110222f04148880486cf0d9c6988d9e86cf084c40683670ffa0f543fb8811043e06ea1b3c21307aa02741b34061851a022c03082f51a7e0dbc69443e18a2a367a1eac3d5000a37221eac5211b3d084e085851b04250f1e23784710b0d05362e685cf10220534216437985ee0b3a137c5cf06f1075630981d48487160c12140c3818609ba1d2c08b1ce90d2e01084bc84d70e9479a42438af60d2a115c05112a108860288f4883db08ac454417d9c5a07b206dc613044e34f2036c3f707a900ee0e584c505120884777873d0bd6196c32b803b00da15d4333871d048614ac296863d01b605841e3826b07c205f4301447d8512072c777865b0cae15d43338af30bae346a236c2f5068902460488c81020604fc56f445f892201141ec445999fe1724683445586ba072429784a288630bdc2dc828d0116167402281811ce21e6c157441f83921392161c5c90301086628b88de840311c4100846d1b29083e36c808e8403178c2368c1a8377212410081bb043221020ddc2c3108e148441a82c3108e165c26f81ba8403080441c8849106e107c10c884108b2210c22a883b041e1ce43ba8a228433042c10a42019092086441b845f040108664248b570a4220d410c859b02160b0c42381bb8a2a210c0dd87f8840320d442483c5040220fc085884108b20b0c42188470b52130c5118a0f0d6220ec2188539071607fc280882f03de1fe20ddc6750375117e2908b5688b30b0c28a884688ab085442082c3108e148441a8a230d6214e42cb84690ff217844198e35105e2f2433a8844886310c442444478a8a0e1a085c5990a8a0e1c085443d8a362ea2085c10b0975)) (q (ReplayFast.packedGroup 6 0xe0202fc5cf008e0d3469140478302399c01740358266011c1fb831f08723cd408e8e6705960c5c11c825501e21a0402e81eb044605c475e812f02fe055402f83e304ce3a7c771803481fb35ec07e8c24823b022c4fa4047823a011c12a411d942204cc129817b02be04ec79a811d000a19f429182cb1a1e05540b881591c0608240bf417b965a022c2c481d11b6a0764287817b08c236d42c481d10276223c21381af005e0b1c16482b51c9a07d40d2814b02e201fc492817f028a017c74f825b01da3b6c74b83db195506be0bd80950b9e15344478ce70be200220d2c08b030200bc163817103ea05fc12d82c9029601fc2e782b5029203a402f8e9f1db63a5c1ef80e7044505ee6da858903a202542e7813b111e0fdc18f8b8502f501c63d2807082f700bc04583f70b3605ec038c181050201c20bdc5890f49057e5eb846507ee333c5c3813b111e057c0b08d410b12173c212817b013a342a0bdc3f70b362e143d24161813e04720afc4651301057626e81af0aed04f65b581e28277163474c413787520ba2094c00f0686065208bc42107760f9207ccb4d05d103d62df8e7281bf0a7441f40cd8a0a0ed2056c3a11211027e09985bf1a5e0e8409980270b7e027c6d68d2e813f004c726840302660a5401385bf0116166404f8c0103ce06042038e30813f04cc2df809f120a34ba04fc1330b7e34bc17b810b0c11018e7778868807710ec37440038a2a148471a801d084e0d1401d8003097e0b7c1988e4d1c5a13ec00a82031b4202cc03183671976360c6df8d4f02c6188201dc51b000600ec06f80f8800714542cb8675000602b404f831f0746045c573855b1c6a09cc0de858b0d02033412481a50685027e0568e35003a109c09e8ddd01ea13c404f868081eb148471a80f5007618d409b40f59bba000c0568e35003a109c09e80c10299000e00180f509ea0c7a07ac0030b1613cc3404003868a0bec0ef8003063e162c74c4003868a0bec5a5830f03be02b471a801d084e04f42cb805103c606c42e38ddd013e000c125816e815b0d1417d80ad0252010c6ee80f4825302b41a282fb007603e402884f5061e14841c040f98a420842056c34505f602b41a084bf029a007421384991b0a146c0dd81c917c102b600e8427097e02b41fc84a8815b0d1417d80ad00760c7c07c87611e7d03e600e8427097e12a2056c0ad199e26e420e403b868a0bec0dd84bf0075028610f81fe813f081c0a5842b03d500ee29080a1007603e404f814d003a109c1a282fb1c6a13ec0948515027633ac4568abb067504ee0e18e1519fa085c1048c051e5633d2094c34505f618e2050c2830a9e00ec07c809f029a0074213834505f638d439584a9012a0284094814902b2072457b41298a9e02cc13583d88143109c315813b014202cc6ee83d88143088c1038429029500ee07c8969013e028471a8345003a109c09e8d3101f2053417d82df02520e7c0ff82891dde195c333833d02ba0fc401d88250f5a20a201dc1ff17c23bbc32b8667067a17bc144853302be00ec23e872e82bf145446e415d9156207c4578713007504a60ef812915dd03e604f834505f6048405080f902be057416f801d029a040c094815916cd057e2cb8df3013a342c59e415d824202cc0eb4129838607242ec89211266265a050c01d084e028428f84fa81f304844f186ad06fe18aa04fc34505f6027c094830701f2139c0268eb681f30d1404f81291ac214840a6801d05f638d42cb82e902ba07241cf885918f6057c07c415d85d2063415241378a2a080a094c785013e10741fe8157068a0e8c1ba82fb0b161cac0ef8357003a38d4290814d05be0a4431783d1026e04a44bc8ceb1a5a32640b087da826f077c174815f03fe0e7c2758ceb1a5a32640b087ec813f027c20e83a302de0f446fc409f803a027c6988521029a04dc0ae82e902bf114c4668d8911a10576290818d040e2d9a09bc103013e34c41a28521029a007417d82df1c6a04a407c89790546196c2aa885915a6216a094c28f05d103e6781858b040e199456840df8a420df2066ce63068502865b4851f0859027e5b4858b1acd01a659a856f082500760a68515003901961f081de803b14840bd834505f638d40ae801d020601940348e2d0142027c27a805112b102860348103068a0bec02480a109ea0c3c30a40a1868a0bec0348e2d00ca040c71a809f8dc622b419d8dab03de037a034c10317ae027c032834500d20bec71a88ad067636ac09485b7068a02cc17d82df0b2e07bc0b883430622399c0dd82bd080603e43318595083e2bdc27680de813f0d1417d85b7013e22b471a81bb1b4e16c414381ef05be0d0c18882bf0cc6107c0d9406998e20d1417d82df014207fc1568103019a385403481ba819b100c20e40a18b6e0d1417d82df013e38540dd81ff00d3328432d855500d1027e1fb844480d322b456a81b280cb16dc1a282fb05be38d413a82270406184c1028015004a00a40db80bd019a0344032813703aa111457883ff0ed222b470a82b90fe206ec57d81fe803b05742db817b068a0bec16f8e35003a089c1018613040a00540128307017a033409b844508820fbc1ff849300ca075411e81bb03fe1f5c5d5882280cb027c03480a0803b05742db817b068a0bec71a8597049a0a140328149003a057c33c844501f2) (ReplayFast.packedGroup 6 0x174036c7950bc21f4202ec00100ba01b2039c5e10e6501c650b879080db285c3c885e10f850176036826d1a8201fc03c807d0b9e01740388aff01222c12038c05d1982173c04e8607198608dc01780d103ed01b603f807d00da017476c8b9d167612ea036c0010a4201b403b862f097e11a415d82b309e62774342406d985e01b403b8119043501b66178f2d00da059c03880c3014601ca061c7630bc21d32051c70904f61bea039c079194e2fcc1cc8ca880e31e3c2f087a280db05ac5b38077185e3cb408a807b014612fc23482bb021614540a6837909a204946308313074a34d2000c06d00e2000c239846f000a00040f4807300fe01f413680770b9e01740bc81f501231fac137400180da01c40018473000a02440dd800308e600142258000812f006c02e40018b2e00041c386f50d2a1c6a048c06d00e2000c237871680e701cc03bc0010c5d01ce03e805d1db205e2038c06d00e601c43e586bd0d9617d403b408380f201f42b640718a7a020c3b686b700f201f42ce85d30b3616643bb87b70f8a01c4323871c8107223c2a187b700e219bc03bc78900f601f419e830b061a1ddc188828b0f060bd419f407180e21d0403d807f00f215e42f486cf0d6a1ddc69387be80e3020c06a87cb18f615ec04b877706860c4403b834505be0adc3c480710122040c0618c7f01a5035604b8777013e1f1435e86cb0bea0cf43c4409f821601b204bc083068601b403f80790b3a14d41db8c7b0f6e1ec43e5809f0d160f241b084bb0f8a064459686ed1c820172041c06d01061f2c3b6875f012e1ddc2ce85350f6e027c358810b0f8a12ec0e2848d07861ec204fc07b00fe1a7c29d86b50d7a1efc22387c4812f01b4039807900fa1b32041c75f0eda2e5c3e281c5068a0b7c03d807d0eb61ddc39e878880e7042c3e240718dae0cf2036c71f0bbe1cca01dc03b11be01b400289ea80db36f401d8e8b11bd007e00f8027095e39aa01dc2cf011626042dc852106e2060433e8e39009a00ec2c78d410c9d00ee146859d00760b3422e405f8116170c79785690ee1015e0cf883e807b00f40b48e99006a0fdc02b84610836173c2c085cd041a00bc59e814680af173c2c085cd02a600bc7278a6d088612fc24d403d807a044402f854902ce00d412889830b3631ec340826f005d00f602b803d004e017e7378c96807b00f41fb831b17ae017c0368039070101b61fb809716d631c202fc3f70daa02742a78083006a1ef402f86af0056053c78185cd0fd600ba02bcbd700ad017e78c8254807b00f474c40478052150c26d80468097150c0f181b1008f08b408b403d88c600d42c083f706de107201ac3f7111e04ec01a803d0ca6118c02383650096173c1e0802f0b7e111402885bf011604cc02f82c9030d012e01a859b111e04ec0bd803d008e16fc1fb85170ced011e23185bf07ee2844480843f1c16188c1d4403d807a00d41fb8b6b008e3c0c2cd804702760fdc4c5817b198a057c1c483f70b36011c0bd85bf195e00d2023c03502f6223c2df808b07ee16247168181008e069c039898d0635011e045803507ee05ec7168181008e26341638d1d0635011e045803507ee223c09d817b0096009c71681810052173c2c485d10b7e143451b86a704a21d0c18d83cf01ce011c739404b87ee2dac2c4808b0b3601b40398cbf0672012c230807080e7173c2c485bf011602fc06a8181034e0b1c1658f2480db16242df808b07ee284418d804b017e2b2c0c0898d034d012e2e785bf011632fc19c849b0eb239cc7168046806b05ec09d888f0b7e0fdc2cd8073006a020432a8f050b2900d6039803500da1bc41b283f706e62fbc0888f230096057c2df808b0b3600ac04f894d1c760c0c2e88e5b0301027e1fb803508c61f4c01a806d1e46012c0af813b0b7e3ad444780350ca601b43788ba307ee0dcc1b28bef022200ac02584630b7e022c2cd80ed00be00bc31d860e80e7145c01a406d806a2fbc02584630ca604ec44783f7063e333c1b281610cfa01cc036865f013d01ce2df85d10b9e1d741278b85045200bc03982c9089101b6447817b027616fc1fb859b036a15240ae404b806a2fbc2cd888f01c616fc01a813b07ee012c0bd81b50caa34a42d7806d01db06e469e40e39a5200d4231888f0b7e022c1fb85d1083a0c7c66781610222292c222860f00bd012e01a84630ca604ec447808b07ee166c3a98e8f0266012c2c485cf083a2ec43d2802f008e0a04307404b806a118c1fb8753026604ec2cd804b199e3cf2025cd2902f6381a01ac03502be012c2e88255056a022c071849115460602071c5d104720cc412782551e1e12440b8815902fe07c412d8ee31d3e3a4a025c5490096093a02bc743122d012e129803d027606d428283f70b360a4c44780571a1e00d43a1815f111e0954248804b012e026c2708cc302520ba202bc5bf0266330c16e403d82f6057c29140358a921a0401a8f3501e2284444782b5084e05640cb814b007a015c071834704aa392402e8145026203b430c848f0342068c0b88f0f02f1038e2e783f7023a03d470280e3005d047604581810b7e11242e785890b7e381401782c70a621432078c5bf07ee106c222409f87ee166c0da8f3d17ce027a01ac25302f6057c09d888f0b7e022c1fb859b026600d420d804f1e6a017c1a78f3d06da)))) (q (q (ReplayFast.packedGroup 6 0x16841f581e1005e1e7203ec28d000a01f42de8b1b05ae168415581fb0b7a022c0228181051a167413f80ff051a399400f407d851a01f416b85b902e60aaa03ec08b008a060400285a100fa01ee03d852280fb090c146859d0b720b641a78cad1c963c5400a82af1302106c774407b8dee005a039c34b018901b603e8073000a148403682eb002d01ce03682eb002e01f403682e700e6220416f85151106222429082e903de3b5404584d102e201fc03d825708d23a9a03fc8830c5a140c765881c80f701b417382df0a2a220c0f7852100fa3b5404584d102e20ba403988810b6e171431680850a06113c74c881c80ef0d742d3407380da0bac28d801680db01b41b480730116042c776407380da0da4179808b109a022c036836904e22162036c52100fa01b400283a480e30bc4039406d80fe01dc259806d00e206ea036c07f00f6022c03685dd136101fe1ca807b000a022c160407d99a201cc0dd407780ee01ee045885e80ef177c03b406d85e201b203bc08b10ad01ce036807105c6022c170407184f20b8c045885700060b8c04582df0ede11bc239885310a2213c28d851910b101b6171836880d7177c4654067919611cc02ec5df118501061a285c9000500fe71e8a1c807b023c04c8baf041d009e72186ad0779006e4b5808b14120b8c4e840179b2a01b402e807700e200f402083ad003620ac20b80171d5e04840528225017a02fc05381f7002a33ec6748231047633e200bc10b00ba01b4038803d0082005c00d8417075a228403b88e311b202dc2628acf192a35b403d401b80e20104464803d0fe601dc03385490035005e1e08029004e005c1fd803e80371a0400d81ff02820514211825480cf01fc458803d00ba01c445087f300da238c0dd8073169d010602e81bb02162364039810b11b201740dd803d0fe601c4450806d11c62d3c03588b0807b042c03888a111b2010401e835d1b7a225201ec03d02062c64443805d0376019c09f81ff068a0d0c16f8eb080cf019c02083f900e201dc036805d02d63cfc3be82e9092203f473780b680cf01b447188d900e222841d6806702d60224564406780da010446c88e3027e019c4f386a280cf01b403883ad119222844718def090a0fd424989ef117d010601e810311b201c4450806d11c622c41b08041011205ac09f8067119226ac7158b9a80cf236403888a111620d8402e803d020601b447184c50376239c0ff82890666378445f4041807a01c402e87b5070a236445088b106c2040c58c815b00ee12cc03681bb00fa2a4c5da80410246321c5fa8c93005a0724033407d914201b446483ad0aae26aa01ec06d11c623642628071114205bc0b48089027e01f401e88b106c2024446483ad010502460ff88e71bc222c402e81bb051222fc1f885ab089a149a01ec169027e05bc0448071114200f403d88bf1cde01b447188a111920eb41fa83c90d9237ba041c3610f0e2e6a03ec169027e01b447188d900e2228402e81bb105611440ff407180ee2c64443806d11c601740dd8071018e20ac08580a111b101c60ff807110561fcc03e807f8216236203ec06d11c601742bf81ba80e301c403b805d0376153c03e812100fe173c1c38b2d010501fe3f9807700ba06ec464814100fe2cb42ea808391b201cc58a407f80362c4203ec54f0fe601dc172807c80e31fcc03b806d11c601740dd81031d5e067403888d903fe15fc415854f00fb3c0c4bd88c91e6a1be203bc1bf00ba06ec03e86bb0bde01da03ec10b11b206fc0368ad311c501ee1ab835d080a225203bc1ff08d63bba036cd9500ba06ec08588d900da01dc0a6846b03fe3bbc32d855500f220ac4478127046622c425f88c90a46112c19a8eaf162501e629e8ad50316237a03bc10b11b201740dd80738392204a036c10b11b2228402e81bb00da022c0a681ff03923bbc32d855514c2237c28b868905d101b629e805d0376217403688df1e0e053417f83e880db2174450810b11b201740dd8517029a11541744061820605b202ec8e71996017426c88de80bb01cc46c81ff07aa13e4261805d1a522174117806118e2036c059820b0bee15445af406180ba34a442e88e703fe167441582db0e0d017603988d900c201b403988d900c222841ea81bf1272017445883610d72176c26188e70b5207fc77c88c916be0fcc4d5855104c2040c695885c80c300140ff88e70b3a151c49d88c90a3a236403b805d076e22c433a832d07e6238c03084c5023621742d6860d16c101de002893b11921fcc03b865300f6217403c8d2880f7194c45883f303fe0504473822f0bbe0c244698493160501e6002828d05ea16fc3128e2e80ef24ec46481ff0fe6050447388bf1b32388c35485f515ea11b442e407391ce042c678407184023962036c00507aa20ac45081c50eb6238c6ca805d1162123435c85db186e22fc2268a5e80bb239c6ca85e10a6a221a000c0010bca01b4000807b00fa017404585dd0ef21d8c2f187c3021601c40e4873d0f15017604f800100e60172036c05d00da11ec038406d80ba00042ee800104e234a40df806d0eb61f32038c071000101ce13880718bba1f22036cad311ea1af202ec0010bba1e5a000c00100e601c4036807300021d3402e8767021614543c9872701062f3c56a405d80da017404b8d4080db0004036405d8002) (q (ReplayFast.packedGroup 6 0x10c02a805b00360064174800308de112c04580530a3606ec46281ff114e10543f4401b8066019c02e806f00522ad4558805d12262a540838a09050e006c4ce81cb05420ca432d835f0aaa0ba449c82188037017448981071412014c2a4801b1a6e196c32e85550bb601a4545825d1cd224fc55b406f805200cc033805d14122ad40378ab512d6223c6c48ab680df01745048053133a072c00d896b1642196c2aa816500f22ada019c02900ba00ca033c05300ba00a44e8405d80a606ec001805b08d222d4001805b00ba112c03387e910aa0a1c28d8ae9118a072c0f240678006016c23788a680cb146c462405d80ce000a02dc05d1195014e02a852100a50156014801680a70014021c065119500e6014851b0067042c55840298bba232a000c0010b32174c2ce80290086077c34c81ad0c6500a60198001074e2fb401480010b32165c2e9859d16fa04d405b4033805200042cc85970b36174c2ce8e2d092207a412a8eaf00a60212014c0290002174c716845f09c100a601c83a7000100864548641107d00065758bad0002084c5c640018002174c2b3851700de2534127808316f1000657582e9000238242cc859b06fa2f1a000c2e9000238245e3400197a616642cd85d307ae39a40198d6517b600a41a383dd004200045bc40218b321674187400196c62eb44b783c500aa008410b838f000217e43008bbf0bfa17cc3248277071a096437f852504622e7a019cb63175a00842cc859b069a368c6198ac3160e039458f8b790c92058c0198bbe80a7166c2ce812080432bac0488bed00a602244b784270b2e16745f18be5176e2f4c1f1809305d20e8417f8bc705920b2c02d8bbf171a3afc01040938b2e166c1ca8e1281232fb45f185970b3612ec23a40838b32165c2ce8082811316742cb846a810b02dc58a4083807e02da03fceef03fd01f632c85e301bd01ee0ce835b0a96083c00383750865018e031883e80af040c02b402787f2390c3568027019e2a9202bc5e300ad01ce036814c80cb178443e405f9106179c46740598046042c52e4023868a11ec02c82f90376008c00b405988f6146c17f4023821601640df808b005e1b8432c8eef004501662a6859909c202542ea40518a42007a01fc5dd079500de2ee8a38805f317c2ee802f19aa00fc1a280350216022c17a803702ee1034085808b02ee00d41878e0d00ca15243ab8b5f06860c8c19080510cda016463b8193097501665af8549006a022c3b48de11d9e02fc0238cab0a2e1d1c06c840080a33a0c1238ed2806f1d5c61b834302fa1bfc01b403f99aa042c017808b0bba00e42308467003e09141e581df007e12ec25084a716020d0c7348093032500fe2a3845f02b204843b4836a807312fc66a402f8bc6177446a81f3011600bc2ee85c30b4a02bc26c89cf00be07244b2402f82163562011c5e310d1000600080e08043000402c400d8002003200fc2e9001f008400782a90b3a00bc32684e100420bdc00b400f8b3a00bc2ea807b004200e4028802f004612cc00f859d056a13cc2b28b7b01b22e2c06e80d7007e0b2c74d8c11021203a40078337077d00fe01c801f0046014403d84f3005e167401082f70aca2dec06e8b8b01ae1524735803f00e60ad4286870d0b1e0c6c23b8427097603642598f1d001e30440ba8611025a2fda03dc02100460bdc1e340738b0a16fc18d84768073008417b803880a3008417b800500a100fe01082f7000a00fc028ce2d15a22a8a01fc01f148d00e60028aa2805f076c004402380420bdc1c44021803e022c5a68e2d0cf9007e00f850f005d007e01785bd008a008c14680050b3a022c00f802103021b6c02780ef1ce210642ca845b1e790086011802f003e0bdc14685bd0b3a0b241658039069e0084002854716ee2a8a010c023005e16f416482cb00722b3200fc5bd003e0b241658021007316240d38d1c804316f4146859d069e01ea00fc0510b7a0114146859d011606041a780ff0912007c5bd8021005500be002803f00e6146c08580390dee0654017407b80a20d2201fc03f00e7148c17b8431084a0b3a01fc28d0285008e03e82f7004601ea017c0450c120c12011c02300fa0bdc14680050b7a00fc551807f1b2607ec287854904a601cc78283cf005d01ce2ce834f00e501fe17b8005154616f4022828d000a16842ce850f00fe00247388f0301d501fe2ce858909ae0d44039cd811ce100fe01f802300fe043c14686d1009e16f4022859d00e6143c7384073851a162c07d80731b2501fe022800500fe143c1bd407f809e16f4146859d0226106403982dd0b4203ec79e40738b7a0a342ce81fb0152141458e8c090b2900fe011863e806f12ec3248e68804701f417b80230b7a05ca011c07d05ee05cc028807d0552011414680050b3a0ad427c84f5007e074c1c1837d006e0b4411080230a9e07ac0a58149005e07d431d80e90ace19240c18222807f13d403e8051008a0a342ce802100e6073c01f807f16b20f3c1a68b6f0a16020c6c981fd00120332041c54f19860942039c05105520a34002859d0156078475082dd09ae14347108935198218ec039407f80fa13d401082a9008a0a34002859d039e01fc5b789df005e3b5c73b863b02d229aa03fc28d007e0014080807f058e3c0c2c48eb30a1901fe0178f02804301440028021010e) (ReplayFast.packedGroup 6 0xfc0078a990bba00fc00685e5004626ea006c03f003600340078a98803700fc00685c102162752006c03f1dca00e40ef800d1c8a070c01f8507001e17040908af7054633942f782ff0dce00ba006c03f0072077c27080530b82148c287800f00660034003853d0815003600685bd047e001a006c0070466003400d850f001e009445c400d8d4a0034012c88f000d0036003801b09a616f42e6805507de00bc37085dd0a1e003c349865909f2001c2928ee50a0e1f1c54e8a8d148a2aa44ec8411081e0a240e385a5020a3bbc1ac8637038212ac006401b800e006c01284d30b7a17346fa8054804b006c2ee80070a82143c2e68acd005e1b8432c8507001e0f2c4ec8eef1489006e00385cd09a6019c2de8055000e134c63c82b71939001e2838029002a00dc0038093007a06fc012802f0dc21964015400798be0054011803f006e00ec014802f0dc2196401280150a0e006c02b8006803700dc56e85cf0052009400a86ad1c862db401386d3003500ee01f8025005200bc3708659002a141c01d808f037e00aa01dc03b006e01ec00a403f8dee005201dcc5f0046005201bc0150dee00540128507087a1474021402b8bc6018a012c10b0029006e02983f91ace170423c40159ab2003e007808b0771003e01f8549002a162c340800e802b0ee400a800f005e1b84359877b004a00ac27081bf09d20d5c3be894a802b00ac2708025005e1b843598037001e00ac01f84df0b8206fc31584e906ae0d74174877d0076006c00a81e300922db4026830302ae1cb200dc77d006a0dcc09e8303003623f40d580f707ce0b4a01dc037005e1b8435984e906ae003c1ae82e90efa2b4c3468025805e1b84359802b02ee003c01d802b001e05dc01b802f0dc21acc0df84e906ae0d74174877d09c615c403e4015802a009402381cf031d01863778018806f1794007802b007e00dc77080971d3100de058802b09c200bc37086b3001e00fc2f28ee11cde00ec01b85dd145d00de00c80b1005e1b84350800f007e00d40158037138e270c29f88f6807706fc26f82f509b224e401d4037805602c427082d5005d003e1dc800f0b82187c01786e10d6600dc0df800f11d617940158ee0806f00ac270400f805605dc01786e10cb206fc00780370bba2a12007c1bf001e00de6b18d2a801f00ac01786e1001e0ba455583610cb21acc28b8939145a3bbc4e2400f805e1b8432c802b072a003c0bb81bf155601dc7778a28805700ac01f854f010900ae043802b077200bc37086a10cd2196436f82b5078a00fc00c803700c2020404c83f5098a131c2ee85e51232050471186c31dea121c24e818504c60c741c683930ce5020604085dd077200fc01a88c081030ee401786e10cb200ac01b8eef03921a4c04082e9003207e44934037806e040c1dc802b005e1b845aa81c90bba250a01bc3b9005e1b8401580870d66026c0e48091006e0c6c6fa803e81370ee401786e1010e1acc56985dd149102461ab8a41128100de1dc802f0dc21a4c04082e9003207e401b40878102137c2e082330a45020601f808100560ee401786e10cd2196403085dd0bca01a404b8a1e8103014c01583b9005e1b840408b5503923b92040c299065d00ae1dc802f0dc21b14359803f0b8202443bd828d00a601e401583630102021c23f8d2b12ad021e1b18b3c8103131456981bf05620eac23f402b81220ee401f802f0dc21acc0438ad3037e1b142628a4106ae0eac3bd805318ae01e4040854f04aa026c01580b30b8233746ed825f0145021e01f80911df202443bd80a5007e014c2e083b900f2020404380a10136153c04f825f07a5027e00c877b005e1b84349803f06ae027c0f980b9096102962e080791235028e0298e0507521d6423a40a1807e0ee42a7825507b206fc01786e10d66391a043c18905ea255a040c03f0a9e020404386611dae2b3204fc0ad023e158a03cc5cd00f1024604885cd00d200fa048c3b9005e1b9401f854f12ee211201fc5dd18be09c401786e10cb2022c26f8091131e00fc1e58eef12fd00fe01f8c5f012226a429e8271005e1b8435984df1a5234fc0df80b50ab224e44d34091807e317c138802f0dc21acc04f877b1a5206fc49c80910a2e2b1a04fcc5f04e200fc045802f0dc21b0430286b309be0f2c1228845127213a44ed835717d62a6c50c403f98be09c401786e10d66137c56981bf1a5200fa04ec3b1003102662d2874e8087010c17440978012173c1a180b304d1000e2398002812b291c09b405d80ba2dda030ceef1dee06fc030409382561dea000c001075d02460008674811300040cc408580020e1a041c00111f501e6000864c80df0004738406b8002355a034c0011be5019e0008ada80cb0004079405d80020d3a02dc0010ba90156000859480a7014c2a380011969014e059839c809700042df8e330b29010e2e085e313aa07b41aa4029805200e60858cd4805300a462f40338c3600a62ee827111b500660218029009600144658215006600a4025801905d201ac5038039155e11544b3404b8002006402a8003089600a4002803305d211a423788550376229c0a688b5050e16cc5d083f10d3617bc5a8882318f6231c5ee806480332274014807300aa000c00c8b671e5a0b0a019c05500860be41a240298a42015200dc30f0095002e00f800a8033))) (q (q (ReplayFast.packedGroup 5 0x11640098d05052e37746014013800e000c16f84591a0200cc682400f801a009c01c400380e6001c29080031b96371c14b8033188e01146e24003801e000c5dc80830099000e00380030ede12cc0258cff01f212442f8803d0025000e017802b009633fc001800f004200540dd402f805e0994003802f001e2ee4018814d009a01a41be832b0a220ddc2418d90809b001c001822b1aea146c1cf4031805e001c007804b1772000c0188d75009a01a41be851109e2053477581cc809b001c28d8003073d00c619584f512d2377c018402f809608d407c400f800e00ac0208dc708de003c017805e801f00ac00b800f116d012e0018bb900962b4407c404b864a3a2400385c5005b13b4032401380e61244726807519623514009802d0176058c046813902ea3442024c00b0005010e0228ad100c100ee01580170075008e0158436802301440034003800e014400180230086177c03680108007008c0368043000625140018e0080872a040034023800e1484002801b1b8500160028326803f007c64688d4803f127c021401b800e2a040038051085d000e00d8003003e10ba00dc003003e0c9c00d801f800e2604239801e8037006c0a6800700da14543098d9100461484716401b800e14840038515003e00142178005008e007c19384d100360532023ced5000e124400f8005064e002c7168f2d15a2393403a81db0b6e004c05e80bb02a20ac42c9808900d610bc4ae81dd0fad010e24b88b680831454003403f8a42001a01acde31bce0a5c62e4029801a0272013cb77063d005e0038465002e16dc1b78bd6802f005c00ec51b000d005e00b801f08c62604003401798de001c232801d0e8a001c5c3803f002e13042628029004e21143228042804f005c2b8803f0206022c0038465006a0fdc260829f0cb615542628b8706ae109401385cd0095009e2ae84e8802f001c5c3835708ca007401f8103006a022c02080270f32005c4914041800e119400e80410bfd010e088804f006a30540cd8365141d010600384650b7e1dbc0208521021901060038465170e385c00e8547096e294c31784a51a3900fe5eb8006800700140018006807b32c46d982411ae900ee2f0887a8073003420e40378bc22382019c39705d100be1c582e88033173c00c402b8082001a014c04f02c10076213801c800318ac000402780e23982012c06d0bed008e0368408803701b438240178bc224aa00ac5e70ea9003e2f3887a800f001c00b400d87f20062003c5c1000e2ea400a4007800e01640064007801e00cc01f800d0036001c283800f005e223c3708659004613840df8af70545008e03c80068037) (ReplayFast.packedGroup 4 0x5340e480090bc2196c0648052801706ec00381070bc2013a003c1bb029a29840dd814d03921aec2f7800a80030004011400389860092000c03f0002005446a88690006010c00b8027001a015c0038315009900360068027063e0064014834d1682016c1e6800e8007000c013818d0129000e00a800111aa00ec00b82ed008a009c0014001804e063400f80390206000200fc01709660bb400f8034802b005425f40138026154429e85668027154c2f0804a801701cc15140038976000c01a400580220012004c07300fe06ea003cc4f1ba60a5c6eb4003892a127c46a4001808200fc0098ad1004e0254001803f000e004c5688009000201241538017003a01ba000c013000600fc0038ad1001200ac00e80010b221e0402e4001807e000c003802700262b44004802b003a005c5b88001005e015406582c5010600fc0098ad1001500ae030802d1321009e013800280170534001800b06a603043a481a900bd001e003800b0055018673c82a700dd000627a800080bf0a5c612402b805609f202cc02b085d015e0158e36800f16dc0034053805621da028c02b1101013e01587de809b00ac43f404b8056221201ec02b111100ce0158882806300ac426402f80560bf2013c5c9000d0086015881c802b11bc0034013800e1484003800305be)) (q (ReplayFast.packedGroup 2 0x2002c041006e0534000801100b200742f088db000200140238011025e217c10e8ecb1059000e0098002800301040038001006d001e020803300030004003801d11b5001e2f0801d00a2000600080070376053401e8b2f03fd001e00381bb029a072400485e10cb62d7401040078016001c08189690376) (ReplayFast.packedGroup 0 0xfc0028001002200740208007029a014401981ff007a000c01840078036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24491 : (runProg 6 (evenMask 217) (s24491,get4 s24491 0) p24491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h40 h64 h76 h80 h84 h88 h93 h94 h99 h104 h110 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s24491 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),Z5476,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2123 121),(R Z6737 u88 88),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3357⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4832 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1206 u56 56),Z5691,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6934 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3647⟩,⟨⟨Z436,(R Z4966 u93 93),Z436,Z436⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6060 u88 88),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2637 u52 52),(R (R Z7147 u40 40) u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R Z3992 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z5208 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1761,Z6404,Z1761,Z1761⟩,⟨(R u121 Z2954 121),(R Z7548 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4356⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4775 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R Z5523 u93 93),Z1032,Z1032⟩,⟨Z2186,(R Z6799 u99 99),Z2186,Z2186⟩,Z3443⟩,⟨⟨Z295,(R (R Z4857 u12 12) u76 76),Z295,Z295⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5785 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2428,Z6976,Z2428,Z2428⟩,Z3735⟩,⟨⟨(R Z489 u76 76),(R (R Z5059 u84 84) u93 93),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1584,(R (R Z6152 u40 40) u104 104),Z1584,Z1584⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7299 u80 80),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5297 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1858 116),(R (R Z6476 u40 40) u104 104),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z3019 57),(R (R Z7623 u40 40) u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4793 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R (R Z5565 u93 93) u127 127),Z1088,Z1088⟩,⟨(R Z2237 u99 99),(R Z6835 u88 88),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3527⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4875 u12 12) u76 76) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1366,Z5848,Z1366,Z1366⟩,⟨Z2507,Z7055,Z2507,Z2507⟩,Z3792⟩,⟨⟨Z609,(R (R Z5111 u84 84) u93 93),Z609,Z609⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6240,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u126 Z2806 126),(R Z7428 u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4115⟩,⟨⟨Z866,Z5363,Z866,Z866⟩,⟨Z1922,(R (R Z6584 u40 40) u104 104),Z1922,Z1922⟩,⟨Z3071,(R Z7729 u88 88),Z3071,Z3071⟩,Z4668⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),Z5636,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2269,Z6889,Z2269,Z2269⟩,Z3572⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1395,Z5992,Z1395,Z1395⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7083,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3859⟩,⟨⟨Z657,(R Z5157 u84 84),Z657,Z657⟩,⟨Z1729,(R Z6328 u80 80),Z1729,Z1729⟩,⟨Z2863,Z7506,Z2863,Z2863⟩,(R (R Z4186 u84 84) u127 127)⟩,⟨⟨(R Z913 u84 84),(R Z5419 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1993 7),Z6672,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R (R Z7823 u40 40) u99 99) u104 104),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩,(R (R Z4739 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z971,Z5486,Z971,Z971⟩,⟨Z2136,(R Z6749 u80 80),Z2136,Z2136⟩,Z3376⟩,⟨⟨Z247,(R (R (R Z4837 u12 12) u76 76) u127 127),Z247,Z247⟩,⟨(R u57 Z1242 57),Z5720,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2334,(R (R Z6939 u80 80) u99 99),Z2334,Z2334⟩,Z3663⟩,⟨⟨(R Z461 u12 12),Z4984,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z6084 u40 40) u104 104),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u116 Z2646 116),(R Z7173 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R (R Z3999 u12 12) u76 76)⟩,⟨⟨(R u71 Z745 71),(R Z5222 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1770,(R Z6424 u99 99),Z1770,Z1770⟩,⟨(R u121 Z2958 121),(R (R Z7581 u88 88) u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4780 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1050,(R Z5532 u93 93),Z1050,Z1050⟩,⟨Z2196,(R Z6807 u88 88),Z2196,Z2196⟩,Z3470⟩,⟨⟨(R u7 Z302 7),(R (R Z4861 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1328,(R Z5806 u127 127),Z1328,Z1328⟩,⟨(R Z2448 u127 127),(R (R Z6985 u88 88) u99 99),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3741⟩,⟨⟨Z493,(R Z5069 u84 84),Z493,Z493⟩,⟨(R (R Z1602 u93 93) u127 127),Z6184,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7308,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4035 u12 12) u76 76)⟩,⟨⟨(R u1 Z827 1),(R Z5309 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z6508 u88 88) u99 99),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u57 Z3029 57),(R (R Z7647 u40 40) u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4531⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4798 u12 12) u76 76) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1112,(R (R Z5583 u93 93) u127 127),Z1112,Z1112⟩,⟨(R Z2241 u99 99),Z6844,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3534⟩,⟨⟨(R u71 Z328 71),(R (R Z4881 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1373,(R Z5868 u127 127),Z1373,Z1373⟩,⟨(R u57 Z2518 57),Z7060,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3806⟩,⟨⟨Z623,(R (R Z5126 u84 84) u127 127),Z623,Z623⟩,⟨(R u1 Z1663 1),Z6256,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R (R Z7463 u40 40) u80 80) u104 104),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4127 u84 84)⟩,⟨⟨Z879,(R Z5381 u127 127),Z879,Z879⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z6612 u40 40) u104 104),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u116 Z3117 116),(R (R Z7754 u40 40) u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4819 u12 12) u76 76) u93 93),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1148 7),(R Z5646 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2274,(R (R Z6896 u40 40) u104 104),Z2274,Z2274⟩,Z3591⟩,⟨⟨(R u1 Z389 1),(R Z4911 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1401,Z6008,Z1401,Z1401⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7089,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3866⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5168 u84 84),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1744,(R Z6348 u80 80),Z1744,Z1744⟩,⟨(R u57 Z2939 57),(R Z7513 u88 88),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4211⟩,⟨⟨Z917,(R Z5426 u93 93),Z917,Z917⟩,⟨(R u71 Z2018 71),(R (R Z6688 u40 40) u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3317,(R (R Z4743 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z976,(R Z5509 u93 93),Z976,Z976⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6759 u40 40) u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3386⟩,⟨⟨Z287,(R (R Z4843 u12 12) u76 76),Z287,Z287⟩,⟨(R u121 Z1271 121),(R Z5749 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2346 u110 110),Z6950,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3707⟩,⟨⟨Z473,(R Z5020 u127 127),Z473,Z473⟩,⟨Z1553,Z6108,Z1553,Z1553⟩,⟨(R u116 Z2694 116),(R (R Z7252 u40 40) u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z4006 u12 12) u76 76)⟩,⟨⟨(R u71 Z751 71),Z5245,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1789,Z6440,Z1789,Z1789⟩,⟨(R u121 Z2962 121),(R (R Z7592 u40 40) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4443⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4785 u12 12) u76 76) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1072,(R Z5542 u93 93),Z1072,Z1072⟩,⟨Z2210,(R (R Z6813 u40 40) u104 104),Z2210,Z2210⟩,Z3498⟩,⟨⟨(R u7 Z314 7),(R (R Z4866 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1339 u94 94),Z5821,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2453 u127 127),(R (R Z6996 u40 40) u104 104),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3775⟩,⟨⟨Z519,(R (R Z5087 u84 84) u127 127),Z519,Z519⟩,⟨Z1606,Z6204,Z1606,Z1606⟩,⟨Z2755,Z7337,Z2755,Z2755⟩,(R (R (R Z4046 u12 12) u76 76) u127 127)⟩,⟨⟨(R u65 Z847 65),Z5325,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1888,(R Z6524 u88 88),Z1888,Z1888⟩,⟨(R u57 Z3033 57),(R Z7688 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4547⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4803 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5607 u127 127),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2245,Z6852,Z2245,Z2245⟩,Z3548⟩,⟨⟨(R u71 Z332 71),(R (R Z4885 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1386,Z5960,Z1386,Z1386⟩,⟨(R u121 Z2542 121),(R Z7070 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3833⟩,⟨⟨(R Z646 u93 93),(R Z5131 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1695 65),Z6272,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2825,Z7489,Z2825,Z2825⟩,(R Z4144 u84 84)⟩,⟨⟨Z897,Z5395,Z897,Z897⟩,⟨Z1969,(R Z6632 u99 99),Z1969,Z1969⟩,⟨(R u126 Z3197 126),Z7772,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4824 u12 12) u76 76) u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1171 71),Z5661,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2282,Z6919,Z2282,Z2282⟩,Z3596⟩,⟨⟨(R u65 Z418 65),(R (R Z4920 u84 84) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1409,Z6020,Z1409,Z1409⟩,⟨(R u116 Z2598 116),Z7101,(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨Z705,(R (R Z5177 u84 84) u127 127),Z705,Z705⟩,⟨Z1752,(R Z6360 u88 88),Z1752,Z1752⟩,⟨(R u57 Z2946 57),Z7522,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4284⟩,⟨⟨Z938,Z5434,Z938,Z938⟩,⟨(R u57 Z2086 57),(R Z6716 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3322,(R (R Z4747 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4769 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z984,(R Z5516 u93 93),Z984,Z984⟩,⟨Z2171,Z6793,Z2171,Z2171⟩,Z3424⟩,⟨⟨Z291,(R (R Z4849 u12 12) u76 76),Z291,Z291⟩,⟨Z1288,Z5772,Z1288,Z1288⟩,⟨Z2407,Z6955,Z2407,Z2407⟩,Z3713⟩,⟨⟨Z485,(R Z5053 u127 127),Z485,Z485⟩,⟨Z1566,Z6124,Z1566,Z1566⟩,⟨(R u116 Z2700 116),(R Z7294 u80 80),(R u116 Z2700 116),(R u116 Z2700 116)⟩,(R (R Z4014 u12 12) u76 76)⟩,⟨⟨(R Z780 u12 12),(R Z5276 u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1822,Z6464,Z1822,Z1822⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7607 u40 40) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4470⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4789 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R (R Z5550 u93 93) u127 127),Z1076,Z1076⟩,⟨Z2222,(R Z6829 u88 88),Z2222,Z2222⟩,Z3505⟩,⟨⟨(R u71 Z319 71),(R (R Z4870 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1349,(R Z5834 u127 127),Z1349,Z1349⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z7018 u99 99),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3782⟩,⟨⟨(R Z541 u76 76),(R Z5093 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u64 Z1615 64),Z6224,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2770,Z7373,Z2770,Z2770⟩,Z4060⟩,⟨⟨(R u65 Z854 65),Z5350,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1905,(R (R Z6552 u40 40) u104 104),Z1905,Z1905⟩,⟨(R u121 Z3048 121),(R (R (R Z7707 u40 40) u88 88) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4590⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4807 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5624 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2253,(R (R Z6869 u40 40) u104 104),Z2253,Z2253⟩,Z3564⟩,⟨⟨(R u7 Z336 7),(R (R Z4892 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1391,Z5976,Z1391,Z1391⟩,⟨(R u121 Z2550 121),(R (R Z7075 u80 80) u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3840⟩,⟨⟨(R Z651 u93 93),(R Z5142 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1717,(R Z6300 u80 80),Z1717,Z1717⟩,⟨(R u120 Z2852 120),Z7495,(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R Z4167 u84 84)⟩,⟨⟨Z909,(R Z5407 u127 127),Z909,Z909⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6652 u99 99),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u64 Z3221 64),(R (R Z7788 u40 40) u104 104),(R u64 Z3221 64),(R u64 Z3221 64)⟩,(R (R Z4735 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4828 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1187,Z5675,Z1187,Z1187⟩,⟨(R Z2293 u76 76),Z6924,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3613⟩,⟨⟨(R u65 Z427 65),(R Z4951 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1427,Z6040,Z1427,Z1427⟩,⟨Z2613,Z7112,Z2613,Z2613⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z714 7),Z5193,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1757,(R (R Z6382 u40 40) u104 104),Z1757,Z1757⟩,⟨(R u121 Z2950 121),Z7535,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4311 u127 127)⟩,⟨⟨Z943,Z5447,Z943,Z943⟩,⟨(R u121 Z2115 121),Z6732,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3351,(R (R (R Z4752 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),Z5479,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2125 121),(R (R Z6743 u40 40) u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3372⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4833 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1207 u56 56),(R Z5692 u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6936 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3651⟩,⟨⟨Z440,(R Z4971 u93 93),Z440,Z440⟩,⟨(R (R Z1446 u76 76) u84 84),Z6068,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u116 Z2640 116),Z7148,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R (R (R Z3994 u12 12) u76 76) u93 93)⟩,⟨⟨(R u7 Z723 7),Z5209,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1762,(R Z6408 u88 88),Z1762,Z1762⟩,⟨(R u121 Z2955 121),(R (R Z7557 u40 40) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4363⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4776 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R Z5525 u93 93),Z1044,Z1044⟩,⟨(R Z2187 u110 110),Z6800,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3445⟩,⟨⟨Z296,(R (R (R Z4858 u12 12) u76 76) u127 127),Z296,Z296⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5788 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2429,Z6978,Z2429,Z2429⟩,Z3737⟩,⟨⟨(R Z490 u76 76),(R Z5060 u84 84),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1585,Z6160,Z1585,Z1585⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z7300 u80 80) u99 99),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),Z5301,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1859,Z6484,Z1859,Z1859⟩,⟨(R u57 Z3020 57),(R Z7634 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4511 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4794 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5571 u93 93) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2238,Z6839,Z2238,Z2238⟩,Z3528⟩,⟨⟨(R u71 Z325 71),(R (R Z4876 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1369,(R Z5849 u127 127),Z1369,Z1369⟩,⟨(R u57 Z2509 57),Z7056,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3801⟩,⟨⟨Z618,(R (R (R Z5114 u84 84) u93 93) u127 127),Z618,Z618⟩,⟨(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),Z6244,(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128)⟩,⟨(R u126 Z2807 126),(R (R Z7440 u80 80) u88 88),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4120 u127 127)⟩,⟨⟨Z875,Z5364,Z875,Z875⟩,⟨Z1923,Z6592,Z1923,Z1923⟩,⟨(R (R Z3095 u52 52) u58 58),(R (R Z7736 u40 40) u104 104),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩,(R Z4671 u127 127)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4814 u12 12) u76 76) u93 93),Z141,Z141⟩,⟨(R u7 Z1143 7),(R Z5637 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2270,Z6891,Z2270,Z2270⟩,Z3574⟩,⟨⟨(R u71 Z361 71),(R (R Z4899 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1396,Z5996,Z1396,Z1396⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7084 u88 88),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3861⟩,⟨⟨Z663,(R Z5160 u84 84),Z663,Z663⟩,⟨Z1739,(R (R (R Z6330 u40 40) u80 80) u104 104),Z1739,Z1739⟩,⟨(R Z2877 u127 127),(R (R Z7507 u40 40) u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨(R Z914 u84 84),(R Z5420 u93 93),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u7 Z1995 7),(R (R Z6674 u40 40) u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (R (R Z7824 u40 40) u99 99) u104 104),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩,(R (R Z4740 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z972,(R Z5487 u127 127),Z972,Z972⟩,⟨Z2138,Z6750,Z2138,Z2138⟩,Z3382⟩,⟨⟨Z267,(R (R Z4839 u12 12) u76 76),Z267,Z267⟩,⟨(R u57 Z1248 57),Z5730,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,(R (R (R Z6941 u40 40) u80 80) u104 104),Z2336,Z2336⟩,Z3671⟩,⟨⟨(R Z462 u12 12),(R Z4990 u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6092,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u116 Z2648 116),Z7202,(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R (R Z4000 u12 12) u76 76)⟩,⟨⟨(R u71 Z746 71),(R Z5227 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,Z6428,Z1773,Z1773⟩,⟨(R u121 Z2959 121),(R Z7582 u88 88),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4782 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1053,(R Z5534 u93 93),Z1053,Z1053⟩,⟨Z2198,Z6808,Z2198,Z2198⟩,Z3471⟩,⟨⟨(R u7 Z304 7),(R (R Z4862 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1336 u94 94),(R Z5810 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2450 u127 127),(R Z6986 u88 88),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3756⟩,⟨⟨(R Z514 u12 12),(R (R Z5072 u84 84) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6188,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7309 u88 88),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5312 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z6512 u88 88),Z1871,Z1871⟩,⟨(R u57 Z3030 57),Z7656,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4539⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1121,(R (R Z5586 u93 93) u127 127),Z1121,Z1121⟩,⟨Z2242,Z6848,Z2242,Z2242⟩,Z3545⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1375,(R Z5871 u127 127),Z1375,Z1375⟩,⟨Z2530,(R Z7061 u99 99),Z2530,Z2530⟩,Z3809⟩,⟨⟨Z625,(R Z5127 u84 84),Z625,Z625⟩,⟨(R u1 Z1672 1),Z6260,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2815 126),(R Z7464 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4132 u84 84)⟩,⟨⟨Z882,Z5384,Z882,Z882⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6616,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R Z3120 u128 128),(R (R Z7759 u40 40) u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4715⟩⟩,⟨⟨⟨Z164,(R (R (R Z4820 u12 12) u76 76) u93 93),Z164,Z164⟩,⟨(R u7 Z1149 7),Z5648,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2276,Z6897,Z2276,Z2276⟩,Z3593⟩,⟨⟨(R u1 Z392 1),(R Z4913 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1403,(R (R Z6010 u40 40) u104 104),Z1403,Z1403⟩,⟨(R u116 Z2587 116),Z7091,(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3868⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5170 u84 84),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1746,Z6352,Z1746,Z1746⟩,⟨(R u57 Z2940 57),(R (R Z7515 u88 88) u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4231⟩,⟨⟨Z919,(R Z5427 u93 93),Z919,Z919⟩,⟨(R u71 Z2019 71),Z6708,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3318,(R (R Z4744 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z978,(R Z5512 u93 93),Z978,Z978⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6764 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3388⟩,⟨⟨Z288,(R (R Z4845 u12 12) u76 76),Z288,Z288⟩,⟨(R u121 Z1276 121),Z5759,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2401,Z6951,Z2401,Z2401⟩,Z3708⟩,⟨⟨Z476,Z5034,Z476,Z476⟩,⟨Z1554,(R Z6112 u80 80),Z1554,Z1554⟩,⟨(R u116 Z2695 116),(R (R Z7267 u40 40) u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R (R Z4009 u12 12) u76 76)⟩,⟨⟨(R Z754 u80 80),(R Z5246 u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1791,Z6448,Z1791,Z1791⟩,⟨(R u121 Z2963 121),Z7593,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4447⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4786 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1073 u93 93),(R Z5543 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2216,Z6814,Z2216,Z2216⟩,Z3500⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1340 u94 94),(R Z5822 u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2454,(R Z7009 u99 99),Z2454,Z2454⟩,Z3776⟩,⟨⟨Z535,(R (R Z5088 u84 84) u93 93),Z535,Z535⟩,⟨Z1611,(R Z6208 u99 99),Z1611,Z1611⟩,⟨Z2766,(R (R Z7338 u40 40) u104 104),Z2766,Z2766⟩,(R (R (R Z4047 u12 12) u76 76) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z5326 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,(R Z6532 u88 88),Z1894,Z1894⟩,⟨(R u57 Z3034 57),(R (R (R Z7692 u40 40) u88 88) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4550 u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z4804 u12 12) u76 76),Z88,Z88⟩,⟨(R Z1127 u94 94),Z5615,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2247,(R (R Z6858 u40 40) u104 104),Z2247,Z2247⟩,Z3550⟩,⟨⟨(R u71 Z333 71),(R (R Z4887 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1388,Z5964,Z1388,Z1388⟩,⟨(R u121 Z2544 121),(R Z7072 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3835⟩,⟨⟨Z647,(R Z5132 u84 84),Z647,Z647⟩,⟨(R u65 Z1703 65),(R (R Z6276 u40 40) u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2836,(R Z7490 u88 88),Z2836,Z2836⟩,(R Z4148 u84 84)⟩,⟨⟨Z899,(R Z5396 u127 127),Z899,Z899⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R (R Z6634 u40 40) u99 99) u104 104),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u126 Z3204 126),(R (R (R Z7777 u40 40) u99 99) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1172 71),(R Z5662 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2285,Z6920,Z2285,Z2285⟩,Z3608⟩,⟨⟨(R u65 Z421 65),Z4922,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1412,Z6028,Z1412,Z1412⟩,⟨(R u116 Z2599 116),(R (R Z7102 u40 40) u104 104),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3939⟩,⟨⟨(R u7 Z707 7),(R (R Z5182 u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1753,Z6368,Z1753,Z1753⟩,⟨(R u57 Z2947 57),(R Z7524 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4291⟩,⟨⟨Z940,Z5435,Z940,Z940⟩,⟨(R u57 Z2089 57),(R Z6720 u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3326,(R (R Z4749 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4770 u12 12) u76 76) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z987,(R Z5517 u93 93),Z987,Z987⟩,⟨Z2177,Z6794,Z2177,Z2177⟩,Z3425⟩,⟨⟨Z292,(R (R Z4850 u12 12) u76 76),Z292,Z292⟩,⟨Z1290,(R Z5773 u127 127),Z1290,Z1290⟩,⟨Z2409,Z6963,Z2409,Z2409⟩,Z3715⟩,⟨⟨Z486,(R Z5056 u127 127),Z486,Z486⟩,⟨Z1574,(R Z6128 u88 88),Z1574,Z1574⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7295 u80 80),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R (R Z4019 u12 12) u76 76)⟩,⟨⟨(R Z783 u12 12),Z5279,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1827,(R Z6468 u99 99),Z1827,Z1827⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7608,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4490⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4790 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R Z5551 u93 93),Z1077,Z1077⟩,⟨Z2225,(R (R Z6832 u88 88) u99 99),Z2225,Z2225⟩,Z3515⟩,⟨⟨(R u71 Z320 71),(R (R Z4871 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1358,(R Z5837 u127 127),Z1358,Z1358⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R Z7027 u40 40) u104 104),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,Z3783⟩,⟨⟨(R Z543 u76 76),(R (R Z5101 u84 84) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1623,Z6232,Z1623,Z1623⟩,⟨Z2771,(R (R (R Z7378 u40 40) u99 99) u104 104),Z2771,Z2771⟩,Z4064⟩,⟨⟨(R u65 Z856 65),(R Z5351 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,(R Z6576 u99 99),Z1919,Z1919⟩,⟨(R u121 Z3058 121),(R Z7708 u88 88),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4628⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4809 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5631 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2254,(R (R Z6874 u40 40) u104 104),Z2254,Z2254⟩,Z3568⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1392,Z5980,Z1392,Z1392⟩,⟨(R u121 Z2551 121),(R (R (R Z7077 u40 40) u80 80) u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3841⟩,⟨⟨Z652,(R (R Z5147 u84 84) u127 127),Z652,Z652⟩,⟨Z1723,(R Z6304 u80 80),Z1723,Z1723⟩,⟨(R u120 Z2854 120),Z7497,(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R Z4171 u84 84)⟩,⟨⟨Z910,(R Z5411 u127 127),Z910,Z910⟩,⟨Z1977,(R (R Z6654 u40 40) u104 104),Z1977,Z1977⟩,⟨Z3231,(R (R (R Z7798 u40 40) u99 99) u104 104),Z3231,Z3231⟩,(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4829 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1193,Z5678,Z1193,Z1193⟩,⟨(R Z2294 u76 76),(R Z6925 u99 99),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3620⟩,⟨⟨(R u65 Z428 65),(R Z4952 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1433,(R Z6044 u80 80),Z1433,Z1433⟩,⟨Z2632,(R Z7122 u88 88),Z2632,Z2632⟩,(R (R Z3983 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z5194 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,(R (R Z6384 u40 40) u104 104),Z1758,Z1758⟩,⟨(R u121 Z2951 121),(R (R Z7541 u40 40) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4319⟩,⟨⟨Z958,(R Z5453 u127 127),Z958,Z958⟩,⟨(R u121 Z2117 121),(R Z6733 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3352,(R (R (R Z4753 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z968 u84 84),(R Z5480 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2126 121),Z6744,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3373⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4834 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1235,(R Z5707 u127 127),Z1235,Z1235⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6937 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3658⟩,⟨⟨Z450,(R (R Z4978 u93 93) u127 127),Z450,Z450⟩,⟨Z1461,Z6080,Z1461,Z1461⟩,⟨(R u116 Z2643 116),(R (R (R Z7153 u40 40) u99 99) u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R (R (R Z3996 u12 12) u76 76) u93 93)⟩,⟨⟨(R u7 Z725 7),Z5216,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,Z6416,Z1763,Z1763⟩,⟨(R u121 Z2956 121),(R (R Z7558 u40 40) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4778 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R Z5530 u93 93),Z1046,Z1046⟩,⟨(R Z2188 u110 110),(R (R Z6801 u40 40) u104 104),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3456⟩,⟨⟨Z297,(R (R Z4859 u12 12) u76 76),Z297,Z297⟩,⟨Z1316,Z5794,Z1316,Z1316⟩,⟨Z2432,(R Z6983 u88 88),Z2432,Z2432⟩,Z3738⟩,⟨⟨Z491,(R Z5065 u84 84),Z491,Z491⟩,⟨(R Z1600 u93 93),Z6172,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2719,(R (R (R Z7302 u40 40) u80 80) u104 104),Z2719,Z2719⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5302 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1860 116),Z6492,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z3021 57),(R Z7637 u88 88),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4514⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4795 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5576 u93 93) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2239 u99 99),(R Z6841 u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3531⟩,⟨⟨(R u71 Z326 71),(R (R Z4877 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1370,(R Z5852 u127 127),Z1370,Z1370⟩,⟨(R u57 Z2512 57),Z7058,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3803⟩,⟨⟨Z620,(R Z5120 u84 84),Z620,Z620⟩,⟨(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),Z6248,(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R (R Z7448 u40 40) u80 80) u104 104),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z4123 u84 84)⟩,⟨⟨Z877,Z5368,Z877,Z877⟩,⟨Z1924,Z6600,Z1924,Z1924⟩,⟨(R u116 Z3105 116),(R (R Z7743 u40 40) u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4687⟩⟩,⟨⟨⟨Z160,(R (R (R Z4816 u12 12) u76 76) u93 93),Z160,Z160⟩,⟨(R u7 Z1145 7),(R Z5642 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2271,Z6892,Z2271,Z2271⟩,Z3579⟩,⟨⟨(R (R (R Z386 u80 80) u88 88) u104 104),(R (R (R Z4900 u12 12) u76 76) u127 127),(R (R (R Z386 u80 80) u88 88) u104 104),(R (R (R Z386 u80 80) u88 88) u104 104)⟩,⟨Z1398,Z6000,Z1398,Z1398⟩,⟨(R (R Z2584 u52 52) u58 58),Z7085,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3862⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5164 u84 84) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1740,(R (R (R Z6332 u40 40) u80 80) u104 104),Z1740,Z1740⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7508,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z4191⟩,⟨⟨Z915,(R Z5422 u93 93),Z915,Z915⟩,⟨(R u7 Z1996 7),(R (R Z6678 u40 40) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (R (R Z7826 u40 40) u99 99) u104 104),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩,(R (R Z4741 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,(R Z5493 u127 127),Z973,Z973⟩,⟨Z2140,Z6751,Z2140,Z2140⟩,Z3384⟩,⟨⟨Z268,(R (R Z4840 u12 12) u76 76),Z268,Z268⟩,⟨(R u121 Z1265 121),(R Z5742 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2342 u110 110),(R Z6942 u80 80),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3675⟩,⟨⟨(R Z464 u12 12),Z5000,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6104,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2665 u99 99),(R Z7204 u88 88),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R (R Z4002 u12 12) u76 76)⟩,⟨⟨(R u71 Z748 71),(R Z5229 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1787,(R (R Z6430 u40 40) u104 104),Z1787,Z1787⟩,⟨(R u121 Z2960 121),(R Z7584 u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4783 u12 12) u76 76) u127 127),Z35,Z35⟩,⟨Z1056,(R Z5537 u93 93),Z1056,Z1056⟩,⟨Z2204,(R Z6811 u99 99),Z2204,Z2204⟩,Z3472⟩,⟨⟨(R u7 Z308 7),(R (R Z4863 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1337 u94 94),(R Z5816 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2451 u127 127),(R (R (R Z6987 u40 40) u88 88) u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3763⟩,⟨⟨(R Z515 u12 12),(R Z5077 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1604 u127 127),(R Z6192 u88 88),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7316,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),Z5316,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,(R (R (R Z6514 u40 40) u88 88) u104 104),Z1879,Z1879⟩,⟨(R u57 Z3031 57),(R (R Z7673 u40 40) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4540⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4800 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5589,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2243,(R Z6849 u99 99),Z2243,Z2243⟩,Z3546⟩,⟨⟨(R u71 Z330 71),(R (R Z4883 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1379,Z5956,Z1379,Z1379⟩,⟨(R u121 Z2535 121),(R (R Z7063 u40 40) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3823⟩,⟨⟨Z626,(R Z5128 u84 84),Z626,Z626⟩,⟨(R u65 Z1692 65),Z6264,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2816 126),(R (R (R (R Z7469 u40 40) u80 80) u99 99) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4139 u84 84)⟩,⟨⟨Z885,Z5385,Z885,Z885⟩,⟨Z1956,Z6620,Z1956,Z1956⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7769 u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R Z4719 u127 127)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4821 u12 12) u76 76) u93 93),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),(R Z5649 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2279,Z6901,Z2279,Z2279⟩,Z3594⟩,⟨⟨(R u1 Z398 1),(R Z4915 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1405,(R (R Z6012 u40 40) u104 104),Z1405,Z1405⟩,⟨(R u116 Z2589 116),(R Z7096 u88 88),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3875⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5171 u84 84) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1749,Z6354,Z1749,Z1749⟩,⟨(R u57 Z2941 57),(R Z7516 u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4247⟩,⟨⟨Z922,(R (R Z5430 u93 93) u127 127),Z922,Z922⟩,⟨(R u71 Z2023 71),Z6713,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3319,(R (R Z4745 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z981,(R Z5513 u93 93),Z981,Z981⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6774 u40 40) u104 104),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3413⟩,⟨⟨Z289,(R (R Z4847 u12 12) u76 76),Z289,Z289⟩,⟨(R u121 Z1277 121),Z5766,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2402,Z6953,Z2402,Z2402⟩,Z3710⟩,⟨⟨Z483,Z5040,Z483,Z483⟩,⟨Z1557,Z6114,Z1557,Z1557⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R (R Z7273 u40 40) u99 99) u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨Z774,Z5266,Z774,Z774⟩,⟨Z1818,(R Z6452 u88 88),Z1818,Z1818⟩,⟨(R u121 Z2964 121),Z7599,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4463⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4787 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1074 u93 93),(R Z5546 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2219,Z6823,Z2219,Z2219⟩,Z3501⟩,⟨⟨(R u7 Z317 7),(R (R Z4868 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,Z5826,Z1341,Z1341⟩,⟨(R u64 Z2464 64),Z7012,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3778⟩,⟨⟨Z538,(R Z5089 u84 84),Z538,Z538⟩,⟨Z1612,Z6212,Z1612,Z1612⟩,⟨Z2767,Z7353,Z2767,Z2767⟩,(R (R (R Z4048 u12 12) u76 76) u127 127)⟩,⟨⟨(R u65 Z851 65),(R (R Z5339 u93 93) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1898,Z6548,Z1898,Z1898⟩,⟨(R u121 Z3046 121),(R Z7693 u88 88),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4566⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4805 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5616 u127 127),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2248,Z6859,Z2248,Z2248⟩,Z3551⟩,⟨⟨Z334,(R (R (R Z4888 u12 12) u76 76) u127 127),Z334,Z334⟩,⟨Z1389,Z5968,Z1389,Z1389⟩,⟨(R u121 Z2547 121),(R Z7073 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3837⟩,⟨⟨(R Z649 u93 93),(R (R Z5137 u84 84) u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1704 65),Z6284,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2837,Z7491,Z2837,Z2837⟩,(R Z4154 u84 84)⟩,⟨⟨Z907,Z5401,Z907,Z907⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R (R Z6636 u40 40) u99 99) u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z7778 u99 99),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,(R (R (R Z4733 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4826 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R Z5671 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2291 u76 76),Z6922,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3609⟩,⟨⟨(R u65 Z422 65),Z4929,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1421,Z6032,Z1421,Z1421⟩,⟨(R u116 Z2602 116),Z7103,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),(R (R Z5189 u84 84) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,Z6372,Z1755,Z1755⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7526 u40 40) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4299⟩,⟨⟨Z941,Z5438,Z941,Z941⟩,⟨(R u57 Z2095 57),Z6723,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3327,(R (R (R Z4750 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4771 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z992 u52 52),(R Z5519 u93 93),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R Z2183 u110 110),(R Z6795 u88 88),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3427⟩,⟨⟨Z293,(R (R Z4851 u12 12) u76 76),Z293,Z293⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5778 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2412,Z6965,Z2412,Z2412⟩,Z3716⟩,⟨⟨(R Z487 u76 76),(R Z5057 u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1578,Z6136,Z1578,Z1578⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7297 u80 80),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R Z784 u12 12),Z5290,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1833,Z6472,Z1833,Z1833⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R (R Z7613 u40 40) u99 99) u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4494⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4791 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,(R (R Z5558 u93 93) u127 127),Z1079,Z1079⟩,⟨Z2228,(R Z6833 u88 88),Z2228,Z2228⟩,Z3519⟩,⟨⟨(R u71 Z321 71),(R (R Z4872 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1362,(R Z5842 u127 127),Z1362,Z1362⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z7037,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3784⟩,⟨⟨(R Z544 u76 76),(R (R Z5102 u84 84) u93 93),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u64 Z1626 64),(R Z6234 u80 80),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7405 u80 80),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z4100⟩,⟨⟨Z859,Z5354,Z859,Z859⟩,⟨Z1920,Z6580,Z1920,Z1920⟩,⟨(R u121 Z3059 121),(R (R (R (R Z7713 u40 40) u88 88) u99 99) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4636⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4811 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),Z5632,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2256,(R (R Z6875 u40 40) u104 104),Z2256,Z2256⟩,Z3569⟩,⟨⟨(R u7 Z339 7),(R (R Z4894 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1393,Z5984,Z1393,Z1393⟩,⟨Z2556,(R Z7078 u80 80),Z2556,Z2556⟩,Z3854⟩,⟨⟨Z653,(R Z5151 u84 84),Z653,Z653⟩,⟨Z1724,(R (R Z6308 u80 80) u88 88),Z1724,Z1724⟩,⟨(R u120 Z2855 120),(R Z7501 u88 88),(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R Z4176 u84 84)⟩,⟨⟨(R Z911 u84 84),(R Z5417 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u7 Z1990 7),(R (R Z6656 u40 40) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R (R Z7808 u40 40) u104 104),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,(R (R (R Z4737 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4830 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1203,(R Z5679 u127 127),Z1203,Z1203⟩,⟨Z2295,(R (R Z6927 u40 40) u104 104),Z2295,Z2295⟩,Z3642⟩,⟨⟨(R u65 Z430 65),Z4953,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6052,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2634 u52 52),(R Z7124 u88 88),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),Z5199,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1759,Z6386,Z1759,Z1759⟩,⟨(R u121 Z2952 121),Z7542,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4328⟩,⟨⟨Z961,(R Z5463 u127 127),Z961,Z961⟩,⟨(R u121 Z2119 121),Z6734,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3353,(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,Z5481,Z969,Z969⟩,⟨(R u121 Z2128 121),Z6748,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3375⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4836 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5716 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6938 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3661⟩,⟨⟨Z459,Z4983,Z459,Z459⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z6082 u40 40) u104 104),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u116 Z2644 116),(R (R Z7163 u40 40) u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R (R Z3998 u12 12) u76 76)⟩,⟨⟨(R u71 Z742 71),(R Z5221 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1764,Z6420,Z1764,Z1764⟩,⟨(R u121 Z2957 121),(R Z7578 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4779 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1049,(R (R Z5531 u93 93) u127 127),Z1049,Z1049⟩,⟨Z2189,Z6802,Z2189,Z2189⟩,Z3469⟩,⟨⟨Z298,(R (R Z4860 u12 12) u76 76),Z298,Z298⟩,⟨Z1317,Z5802,Z1317,Z1317⟩,⟨Z2434,(R Z6984 u88 88),Z2434,Z2434⟩,Z3739⟩,⟨⟨(R Z492 u76 76),(R Z5066 u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6176 u80 80),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2735,(R Z7303 u80 80),Z2735,Z2735⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R u1 Z825 1),(R Z5306 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 Z1864 116),(R Z6500 u88 88),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u57 Z3022 57),(R Z7639 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4530⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4797 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,(R (R Z5580 u93 93) u127 127),Z1108,Z1108⟩,⟨(R Z2240 u99 99),(R (R Z6843 u40 40) u104 104),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3533⟩,⟨⟨(R u71 Z327 71),(R (R Z4879 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1372,(R Z5865 u127 127),Z1372,Z1372⟩,⟨(R u57 Z2515 57),Z7059,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3805⟩,⟨⟨Z621,(R Z5125 u84 84),Z621,Z621⟩,⟨Z1659,(R Z6252 u88 88),Z1659,Z1659⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7457 u80 80),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R Z4124 u84 84)⟩,⟨⟨Z878,(R Z5372 u127 127),Z878,Z878⟩,⟨Z1931,(R (R Z6610 u40 40) u104 104),Z1931,Z1931⟩,⟨(R u116 Z3106 116),(R (R (R Z7749 u40 40) u99 99) u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4689 u127 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4817 u12 12) u76 76) u93 93),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1146 7),Z5645,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2273,(R Z6894 u99 99),Z2273,Z2273⟩,Z3589⟩,⟨⟨Z387,(R (R (R Z4903 u12 12) u76 76) u127 127),Z387,Z387⟩,⟨Z1399,(R Z6004 u99 99),Z1399,Z1399⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7088 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3864⟩,⟨⟨Z683,(R Z5165 u84 84),Z683,Z683⟩,⟨Z1743,(R Z6340 u80 80),Z1743,Z1743⟩,⟨(R (R u120 (R (R Z2928 u88 88) u104 104) 120) u128 128),(R Z7512 u88 88),(R (R u120 (R (R Z2928 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2928 u88 88) u104 104) 120) u128 128)⟩,Z4203⟩,⟨⟨(R Z916 u84 84),(R Z5423 u93 93),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u7 Z1997 7),(R (R Z6680 u40 40) u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R (R Z7843 u40 40) u104 104),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩,(R (R Z4742 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z975,(R Z5502 u127 127),Z975,Z975⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6753 u88 88),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3385⟩,⟨⟨Z269,(R (R Z4842 u12 12) u76 76),Z269,Z269⟩,⟨(R u121 Z1270 121),(R Z5746 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2344 u110 110),Z6947,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3677⟩,⟨⟨Z472,(R Z5011 u127 127),Z472,Z472⟩,⟨(R Z1473 u61 61),Z6106,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7216 u88 88),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,(R (R Z4004 u12 12) u76 76)⟩,⟨⟨(R u71 Z749 71),(R (R Z5234 u93 93) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,(R (R Z6432 u40 40) u104 104),Z1788,Z1788⟩,⟨(R u121 Z2961 121),Z7588,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4423⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4784 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1070 u93 93),(R (R Z5541 u93 93) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2207,Z6812,Z2207,Z2207⟩,Z3489⟩,⟨⟨(R u7 Z311 7),(R (R Z4864 u12 12) u76 76),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1338,Z5817,Z1338,Z1338⟩,⟨(R Z2452 u127 127),(R Z6988 u88 88),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3774⟩,⟨⟨(R Z518 u12 12),(R Z5079 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6200,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2748,(R Z7332 u88 88),Z2748,Z2748⟩,(R (R (R Z4045 u12 12) u76 76) u127 127)⟩,⟨⟨(R u65 Z845 65),Z5321,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1885,(R (R (R Z6516 u40 40) u88 88) u104 104),Z1885,Z1885⟩,⟨(R u57 Z3032 57),Z7675,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4546⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4801 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5597 u127 127),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2244,(R (R Z6851 u40 40) u104 104),Z2244,Z2244⟩,Z3547⟩,⟨⟨(R u71 Z331 71),(R (R Z4884 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1384,Z5958,Z1384,Z1384⟩,⟨(R u121 Z2541 121),Z7064,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3830⟩,⟨⟨Z632,(R Z5129 u84 84),Z632,Z632⟩,⟨(R u65 Z1694 65),(R Z6268 u99 99),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2818 126),(R (R (R Z7479 u40 40) u80 80) u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4142 u84 84)⟩,⟨⟨Z895,(R Z5389 u127 127),Z895,Z895⟩,⟨Z1957,Z6628,Z1957,Z1957⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7771 u40 40) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4720 u127 127)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4822 u12 12) u76 76) u93 93),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1169 71),(R Z5652 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2280,Z6918,Z2280,Z2280⟩,Z3595⟩,⟨⟨(R u65 Z415 65),(R Z4917 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1407,Z6016,Z1407,Z1407⟩,⟨(R u116 Z2590 116),(R Z7100 u99 99),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3881⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5172 u84 84),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1750,Z6356,Z1750,Z1750⟩,⟨(R u57 Z2945 57),(R Z7518 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4252 u127 127)⟩,⟨⟨Z926,Z5431,Z926,Z926⟩,⟨Z2083,Z6715,Z2083,Z2083⟩,Z3321,(R (R Z4746 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4768 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,(R Z5514 u93 93),Z982,Z982⟩,⟨Z2166,(R (R (R Z6788 u40 40) u80 80) u104 104),Z2166,Z2166⟩,Z3422⟩,⟨⟨Z290,(R (R (R Z4848 u12 12) u76 76) u127 127),Z290,Z290⟩,⟨(R Z1282 u93 93),(R Z5767 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2404,(R (R Z6954 u40 40) u104 104),Z2404,Z2404⟩,Z3712⟩,⟨⟨Z484,(R Z5041 u127 127),Z484,Z484⟩,⟨Z1560,Z6120,Z1560,Z1560⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z7283 u40 40) u104 104),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,(R (R Z4011 u12 12) u76 76)⟩,⟨⟨(R Z779 u12 12),Z5271,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1820,Z6460,Z1820,Z1820⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7605 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4788 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1075 u93 93),(R Z5549 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2221,(R (R Z6824 u40 40) u104 104),Z2221,Z2221⟩,Z3503⟩,⟨⟨(R u71 Z318 71),(R (R Z4869 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1347,Z5833,Z1347,Z1347⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z7017 u40 40) u99 99) u104 104),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3780⟩,⟨⟨(R Z540 u76 76),(R Z5091 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1614,(R (R Z6216 u40 40) u104 104),Z1614,Z1614⟩,⟨Z2769,(R (R Z7357 u40 40) u104 104),Z2769,Z2769⟩,(R Z4052 u84 84)⟩,⟨⟨(R u65 Z853 65),Z5345,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,(R (R Z6550 u40 40) u104 104),Z1903,Z1903⟩,⟨(R u121 Z3047 121),(R Z7701 u88 88),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4583⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4806 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,Z5623,Z1129,Z1129⟩,⟨Z2250,(R (R (R Z6864 u40 40) u99 99) u104 104),Z2250,Z2250⟩,Z3563⟩,⟨⟨(R u7 Z335 7),(R (R Z4890 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1390,(R Z5972 u80 80),Z1390,Z1390⟩,⟨(R u121 Z2548 121),(R Z7074 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3839⟩,⟨⟨(R Z650 u93 93),(R Z5138 u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1712,Z6292,Z1712,Z1712⟩,⟨Z2839,(R Z7494 u99 99),Z2839,Z2839⟩,(R Z4160 u84 84)⟩,⟨⟨Z908,(R Z5402 u127 127),Z908,Z908⟩,⟨(R Z1975 u110 110),(R Z6644 u99 99),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u64 Z3220 64),(R (R Z7787 u40 40) u104 104),(R u64 Z3220 64),(R u64 Z3220 64)⟩,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,(R (R Z4827 u12 12) u76 76),Z194,Z194⟩,⟨(R u71 Z1175 71),Z5674,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2292 u76 76),Z6923,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3610⟩,⟨⟨(R u65 Z424 65),Z4941,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1424,Z6038,Z1424,Z1424⟩,⟨Z2611,(R Z7107 u88 88),Z2611,Z2611⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),(R (R Z5192 u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1756,(R Z6376 u99 99),Z1756,Z1756⟩,⟨(R u121 Z2949 121),Z7533,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4307⟩,⟨⟨Z942,Z5445,Z942,Z942⟩,⟨(R u121 Z2112 121),(R (R Z6726 u40 40) u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3339,(R (R (R Z4751 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4774 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z5520 u93 93) u127 127),Z1023,Z1023⟩,⟨(R Z2185 u110 110),Z6796,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3428⟩,⟨⟨Z294,(R (R Z4855 u12 12) u76 76),Z294,Z294⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5782 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2413,Z6973,Z2413,Z2413⟩,Z3733⟩,⟨⟨(R Z488 u76 76),(R Z5058 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1579,(R (R Z6150 u40 40) u104 104),Z1579,Z1579⟩,⟨(R u116 Z2706 116),(R Z7298 u80 80),(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R (R Z4023 u12 12) u76 76)⟩,⟨⟨Z811,Z5292,Z811,Z811⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z6474 u40 40) u104 104),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z3018,(R Z7614 u99 99),Z3018,Z3018⟩,Z4508⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4792 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R Z5559 u93 93),Z1082,Z1082⟩,⟨(R Z2236 u99 99),(R (R (R Z6834 u40 40) u88 88) u104 104),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3521⟩,⟨⟨(R u71 Z322 71),(R (R Z4874 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1363,(R Z5846 u127 127),Z1363,Z1363⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),Z7039,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,Z3786⟩,⟨⟨Z599,(R (R Z5107 u84 84) u93 93),Z599,Z599⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z6236 u80 80),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u126 Z2803 126),(R Z7417 u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4108⟩,⟨⟨Z864,(R Z5362 u127 127),Z864,Z864⟩,⟨Z1921,(R (R Z6582 u40 40) u104 104),Z1921,Z1921⟩,⟨(R u121 Z3060 121),(R (R (R Z7723 u40 40) u88 88) u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4643⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4812 u12 12) u76 76) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),Z5634,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2259,(R (R Z6877 u40 40) u104 104),Z2259,Z2259⟩,Z3570⟩,⟨⟨(R u7 Z340 7),(R (R Z4896 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1394,(R Z5988 u88 88),Z1394,Z1394⟩,⟨Z2560,Z7082,Z2560,Z2560⟩,Z3858⟩,⟨⟨Z654,(R (R Z5156 u84 84) u127 127),Z654,Z654⟩,⟨Z1726,(R Z6316 u80 80),Z1726,Z1726⟩,⟨(R u120 Z2857 120),Z7503,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4183 u84 84)⟩,⟨⟨(R Z912 u84 84),(R Z5418 u93 93),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u7 Z1992 7),Z6664,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z7811 u40 40) u104 104),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩,(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4831 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1205 u56 56),Z5685,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2310,Z6928,Z2310,Z2310⟩,Z3645⟩,⟨⟨(R u65 Z431 65),(R Z4965 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6056,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2635 u52 52),(R (R Z7132 u40 40) u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z5207 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1760,Z6392,Z1760,Z1760⟩,⟨(R u121 Z2953 121),(R (R (R Z7547 u40 40) u99 99) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4340⟩,⟨⟨(R Z964 u84 84),(R Z5472 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2121 121),Z6735,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3355,(R (R (R Z4755 u12 12) u76 76) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24491 ok24491)
