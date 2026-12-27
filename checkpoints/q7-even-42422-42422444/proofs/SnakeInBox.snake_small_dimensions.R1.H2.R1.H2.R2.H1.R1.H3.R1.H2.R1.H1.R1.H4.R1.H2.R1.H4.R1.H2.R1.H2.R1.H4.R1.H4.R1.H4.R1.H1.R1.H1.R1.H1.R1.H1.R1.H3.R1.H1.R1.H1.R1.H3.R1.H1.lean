import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s22550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136351925076026) (lf 155653) (lf 155653)) (node (lf 4228259887) (lf 101166479376426) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 936856481612562500) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 16712130743)) (node (node (lf 14026940553) (lf 109963645616186) (lf 14026940553) (lf 14026940553)) (node (lf 136902151184567) (lf 6051252709085342334988) (lf 136902151184567) (lf 136902151184567)) (lf 121510733439179) (lf 3326241)) (node (node (lf 18143888187405) (lf 126459138850916) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 6125039690877872898070) (lf 35738356162593) (lf 35738356162593)) (lf 123709890896033) (lf 3506533)) (node (node (lf 15235113123) (lf 101165002981396) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 8191210142822503530532) (lf 48933166964805) (lf 48933166964805)) (lf 15168258218) (lf 7822320292945868685340))) (node (node (node (lf 9463472261) (lf 139651399532616) (lf 9463472261) (lf 9463472261)) (node (lf 16040452263) (lf 891817188951375934) (lf 16040452263) (lf 16040452263)) (lf 981901281160872082) (lf 1007707)) (node (node (lf 14161240211) (lf 123158187999296) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 7305793435686459179020) (lf 103916399583387) (lf 103916399583387)) (lf 794717) (lf 3440955)) (node (node (lf 6375612447) (lf 16442785896) (lf 6375612447) (lf 6375612447)) (node (lf 869298094524989600) (lf 7305631313796454940698) (lf 869298094524989600) (lf 869298094524989600)) (lf 1859747) (lf 3539321)) (node (node (lf 127005875364007) (lf 855766401699790870) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311039013061) (lf 972878685722574886) (lf 119311039013061) (lf 119311039013061)) (lf 17114718415) (lf 8412724189696705167388))) (node (node (node (lf 1155085) (lf 126458467762266) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 936859782294929482) (lf 3959873587) (lf 3959873587)) (lf 9003002018649834291348) (lf 140204243271902)) (node (node (lf 100066162565266) (lf 126457259802696) (lf 100066162565266) (lf 100066162565266)) (node (lf 864795044787617948) (lf 828750302298767380) (lf 864795044787617948) (lf 864795044787617948)) (lf 12913288357932668928030) (lf 3293511)) (node (node (lf 14966841503) (lf 1103486373316771876) (lf 14966841503) (lf 14966841503)) (node (lf 6778593349) (lf 828753601639006240) (lf 6778593349) (lf 6778593349)) (lf 57731273252903) (lf 94568469331996)) (node (node (lf 1342104577880973346) (lf 999883788799164442) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 119860593516738) (lf 936849889374634032) (lf 119860593516738) (lf 119860593516738)) (lf 1007715) (lf 8412535047308448284716))) (node (node (node (lf 1433759) (lf 8486367065097252634678) (lf 1433759) (lf 1433759)) (node (lf 135802505339063) (lf 828743704692031500) (lf 135802505339063) (lf 135802505339063)) (lf 1117015867454554312) (lf 3244303)) (node (node (lf 120407194837147) (lf 139652204838996) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200686117047) (lf 7969786154746709934100) (lf 140200686117047) (lf 140200686117047)) (lf 53332690051161) (lf 3539285)) (node (node (lf 864779649745649808) (lf 666609719791747084) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1026937276696404100) (lf 909815092638990368) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7047274597) (lf 136349911810076)) (node (node (lf 103915728511147) (lf 891802895300214820) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731147) (lf 972885284000301124) (lf 7449731147) (lf 7449731147)) (lf 1108019663920054450) (lf 9371954890327439704108)))) (node (node (node (node (lf 1161964990027153412) (lf 1572928) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 7449468971) (lf 101166882029616) (lf 7449468971) (lf 7449468971)) (node (lf 15101206729) (lf 972886378143219782) (lf 15101206729) (lf 15101206729)) (lf 1144050661371723958)) (node (node (lf 7674638256168252833928) (lf 9150539925943575281722) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16644513974) (lf 7231844329804901122060) (lf 16644513974) (lf 16644513974)) (lf 122610245001371) (lf 3457321)) (node (node (lf 103914386186389) (lf 139654620758136) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691421881) (lf 8191093041535610290198) (lf 106115691421881) (lf 106115691421881)) (lf 1013431976446263456) (lf 3285391)) (node (node (lf 125905692565637) (lf 909808497716707348) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745223) (lf 7674737337554715590692) (lf 57730333745223) (lf 57730333745223)) (lf 1957999) (lf 8486403079600620503068))) (node (node (node (lf 10000375941) (lf 125358553464916) (lf 10000375941) (lf 10000375941)) (node (lf 4362477615) (lf 104462732296254) (lf 4362477615) (lf 4362477615)) (lf 102762974726248130400632852) (lf 893021)) (node (node (lf 10182981046450943836164) (lf 8486511185782886891584) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 102816351084699) (lf 891789699013197836) (lf 102816351084699) (lf 102816351084699)) (lf 761885) (lf 3326271)) (node (node (lf 4228112407) (lf 1103472078591655956) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 891813891624452122) (lf 13356277955) (lf 13356277955)) (lf 107598678076773038304280644) (lf 3391869)) (node (node (lf 126456052433063) (lf 972859992011636758) (lf 126456052433063) (lf 126456052433063)) (node (lf 972891882211819716) (lf 7969849215037097885734) (lf 972891882211819716) (lf 972891882211819716)) (lf 17114718415) (lf 100067101294636))) (node (node (node (lf 95118293049477) (lf 136354475212896) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 999913475613114448) (lf 12282388627) (lf 12282388627)) (lf 6510288981) (lf 1148553160883421374)) (node (node (lf 100066162565266) (lf 9371927884122838220872) (lf 100066162565266) (lf 100066162565266)) (node (lf 69823350956087) (lf 7453205263087864905748) (lf 69823350956087) (lf 69823350956087)) (lf 123710025195679) (lf 3260747)) (node (node (lf 6509830173) (lf 134703463465030) (lf 6509830173) (lf 6509830173)) (node (lf 117111478853827) (lf 7674638256163890004000) (lf 117111478853827) (lf 117111478853827)) (lf 127008828350631) (lf 8486276978811053899804)) (node (node (lf 12550774955) (lf 792721504474628128) (lf 12550774955) (lf 12550774955)) (node (lf 7315529797) (lf 7305793455477668479024) (lf 7315529797) (lf 7315529797)) (lf 679987) (lf 105564659515436))) (node (node (node (lf 1187857) (lf 116560447045686) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 7453151215494289850380) (lf 105015642841255) (lf 105015642841255)) (lf 136354476007624) (lf 3227925)) (node (node (lf 120407194820755) (lf 8412724220483030745172) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911309471) (lf 936849887495585812) (lf 105015911309471) (lf 105015911309471)) (lf 53332689952801) (lf 3277151)) (node (node (lf 1008911880453062800) (lf 747674513084563468) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1468229558850879559) (lf 972865487422292000) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 66527500738633) (lf 100066027552796)) (node (node (lf 103915460059277) (lf 90169081135140) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448523) (lf 972891881070067792) (lf 14027448523) (lf 14027448523)) (lf 2040053) (lf 116560447045686)))) (node (node (node (node (lf 1335443) (lf 126456722931776) (lf 1335443) (lf 1335443)) (node (lf 11879702699) (lf 96766150901808) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322158224) (lf 972891875701358672) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1693419988264583256)) (node (node (lf 10134659219) (lf 9371981919621785370682) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 8191093036038052151308) (lf 34638576050203) (lf 34638576050203)) (lf 999920078253801626) (lf 3326251)) (node (node (lf 8117288054694580748428) (lf 9371972933313251541088) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691323553) (lf 7674638250666331865110) (lf 106115691323553) (lf 106115691323553)) (lf 15504023779) (lf 3424627)) (node (node (lf 125355399856260) (lf 81372988112916) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333810761) (lf 8781587017975575740452) (lf 57730333810761) (lf 57730333810761)) (lf 13503584176538181550126) (lf 8412670146501176623132))) (node (node (node (lf 13221666949) (lf 1785946) (lf 13221666949) (lf 13221666949)) (node (lf 11215908654132681342992) (lf 972885280779075652) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 119311307530389) (lf 1810621)) (node (node (lf 954848892909928580) (lf 116561655005256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 846779546229620890) (lf 5903633724897170210836) (lf 846779546229620890) (lf 846779546229620890)) (lf 15101305045) (lf 3440961)) (node (node (lf 10805829783) (lf 134700241584150) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 972862188887408666) (lf 13624729795) (lf 13624729795)) (lf 134155788370116) (lf 3506557)) (node (node (lf 7046832167) (lf 747682209665957914) (lf 7046832167) (lf 7046832167)) (node (lf 972891882211819656) (lf 8191246172719034187814) (lf 972891882211819656) (lf 972891882211819656)) (lf 1949872) (lf 116559775957036))) (node (node (node (lf 94568470151309) (lf 139653278580836) (lf 94568470151309) (lf 94568470151309)) (node (lf 1499191) (lf 130851011412072) (lf 1499191) (lf 1499191)) (lf 66526963769417) (lf 3514795)) (node (node (lf 5972959253) (lf 9150611991234194735176) (lf 5972959253) (lf 5972959253)) (node (lf 96114251527134608588390430) (lf 8191093040436098662420) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 140202699612319) (lf 3490125)) (node (node (lf 87046201075363972919820304) (lf 12349038696) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111478853765) (lf 972878685319921696) (lf 117111478853765) (lf 117111478853765)) (lf 1108016365720846534) (lf 105563585773596)) (node (node (lf 837765199746654370) (lf 936836692550746144) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12249124504285802430476) (lf 891809490222497840) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 2007251) (lf 116559775957036))) (node (node (node (lf 5436088337) (lf 8412724203990356328502) (lf 5436088337) (lf 5436088337)) (node (lf 135802505322647) (lf 666609717644263436) (lf 135802505322647) (lf 135802505322647)) (lf 51133398278171) (lf 3195163)) (node (node (lf 981871590655615122) (lf 8486529211176512684116) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 140200551833759) (lf 7453367392674450538516) (lf 140200551833759) (lf 140200551833759)) (lf 12986944727638820388896) (lf 3408225)) (node (node (lf 11208532131) (lf 76974941601804) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 828755800930730020) (lf 127007486189767) (lf 127007486189767)) (lf 13282196222757368004680) (lf 7084387479601361141788)) (node (node (lf 846773498580123812) (lf 855775197792813094) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13893198023) (lf 118759604682840) (lf 13893198023) (lf 13893198023)) (lf 8523817079) (lf 139650191573046)))) (node (node (node (node (lf 1409392645) (lf 1638472) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 114361558433872) (lf 11745452199) (lf 11745452199)) (lf 14295916739) (lf 136905708437688)) (node (node (lf 10403111059) (lf 9371846814931498893376) (lf 10403111059) (lf 10403111059)) (node (lf 11585104749883086422042) (lf 882806691430170636) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 6510321755) (lf 3424567)) (node (node (lf 8117414157133615890572) (lf 9372063008604333998182) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115288670369) (lf 6051252716781923729434) (lf 106115288670369) (lf 106115288670369)) (lf 1892579) (lf 3424633)) (node (node (lf 3691307043) (lf 747680010642702358) (lf 3691307043) (lf 3691307043)) (node (lf 110514274869385) (lf 882806693175001126) (lf 110514274869385) (lf 110514274869385)) (lf 1958063) (lf 125354795368476))) (node (node (node (lf 109960827576452) (lf 2031736) (lf 109960827576452) (lf 109960827576452)) (node (lf 12953460909) (lf 936857583271673926) (lf 12953460909) (lf 12953460909)) (lf 9003002018649834406084) (lf 14093884496544902529118)) (node (node (lf 116558702747780) (lf 9371900862525073948744) (lf 116558702747780) (lf 116558702747780)) (node (lf 12685107357) (lf 7010456383720266088468) (lf 12685107357) (lf 12685107357)) (lf 1826911) (lf 3195205)) (node (node (lf 12819095707) (lf 1103500666699710496) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 7305649331493499338784) (lf 15235375299) (lf 15235375299)) (lf 1892455) (lf 3408255)) (node (node (lf 1400875) (lf 891797397742075930) (lf 1400875) (lf 1400875)) (node (lf 1486237360290619458) (lf 8781650069469870669862) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 1007735) (lf 125355869110316))) (node (node (node (lf 1216014783430770704) (lf 7379535399074901999670) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 105015777091763) (lf 6051198665889813790732) (lf 105015777091763) (lf 105015777091763)) (lf 123709622493385) (lf 3260685)) (node (node (lf 10404368998033204142098) (lf 9372062992111659581512) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115691405471) (lf 7674593213570546450452) (lf 106115691405471) (lf 106115691405471)) (lf 9371954918371161129118) (lf 3391829)) (node (node (lf 106113677893777) (lf 134704133898320) (lf 106113677893777) (lf 106113677893777)) (node (lf 954873085387358340) (lf 8191237162221244547104) (lf 954873085387358340) (lf 954873085387358340)) (lf 1108016365720617126) (lf 119857237147676)) (node (node (lf 24741897609229) (lf 765702105733611556) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 972881985465417790) (lf 6376005711) (lf 6376005711)) (lf 2023603) (lf 125355869110316))) (node (node (node (lf 11879456909) (lf 7379562422871689527354) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 7010456379322219577356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 104576584825608357357895706) (lf 3178785)) (node (node (lf 1286173) (lf 125358956118106) (lf 1286173) (lf 1286173)) (node (lf 9371810785588751483038) (lf 891794097059708948) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 123710025179345) (lf 3375461)) (node (node (lf 11476983971) (lf 738671711876317204) (lf 11476983971) (lf 11476983971)) (node (lf 126457663258823) (lf 936849888569327652) (lf 126457663258823) (lf 126457663258823)) (lf 15235375275) (lf 9371783744745506291740)) (node (node (lf 846773498580074636) (lf 999890385868931110) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714439) (lf 7674737355146901635140) (lf 16040714439) (lf 16040714439)) (lf 8523800631) (lf 119859250413626))))) (node (node (node (node (node (lf 286725) (lf 139650460008506) (lf 286725) (lf 286725)) (node (lf 7449485359) (lf 891806193835098154) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573321) (lf 972885278631592004) (lf 123709085573321) (lf 123709085573321)) (lf 17114783975)) (node (node (lf 11879587985) (lf 8486403096093294919738) (lf 11879587985) (lf 11879587985)) (node (lf 12886417590) (lf 6493974566855176880140) (lf 12886417590) (lf 12886417590)) (lf 121510733373595) (lf 3260711)) (node (node (lf 88521223397525) (lf 136354743648356) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926223028272) (lf 720658410730946582) (lf 175926223028272) (lf 175926223028272)) (lf 1013431976714764496) (lf 3424615)) (node (node (lf 1351717) (lf 855765302188163092) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 7305793448880598712356) (lf 57729259987013) (lf 57729259987013)) (lf 893029) (lf 109961632350236))) (node (node (node (lf 10000343173) (lf 1736788) (lf 10000343173) (lf 10000343173)) (node (lf 16040583343) (lf 909831587460890686) (lf 16040583343) (lf 16040583343)) (lf 1744981) (lf 1007675)) (node (node (lf 7748434236364146507923) (lf 136352327729216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276715) (lf 7674728317161321299980) (lf 105015911276715) (lf 105015911276715)) (lf 6510321693) (lf 3522875)) (node (node (lf 2080595991) (lf 1103463281961631756) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 7969714100451206758426) (lf 1597507) (lf 1597507)) (lf 1876069) (lf 3187075)) (node (node (lf 100067236438178) (lf 891795198718820374) (lf 100067236438178) (lf 100067236438178)) (node (lf 114912455598217) (lf 999900283486847014) (lf 114912455598217) (lf 114912455598217)) (lf 17114718383) (lf 8486511165991677591580))) (node (node (node (lf 3020136461) (lf 139652607492186) (lf 3020136461) (lf 3020136461)) (node (lf 3959840803) (lf 999910177078231114) (lf 3959840803) (lf 3959840803)) (lf 1777753) (lf 140204243271870)) (node (node (lf 10604437650) (lf 136352864600136) (lf 10604437650) (lf 10604437650)) (node (lf 1564735) (lf 7010483405318030360596) (lf 1564735) (lf 1564735)) (lf 12913288357382577569822) (lf 3342663)) (node (node (lf 8191210140627843104918) (lf 1103500666968145956) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042054213) (lf 747685506053357600) (lf 55531042054213) (lf 55531042054213)) (lf 61029808136231) (lf 7084324429206577840156)) (node (node (lf 11745468587) (lf 84671522996250) (lf 11745468587) (lf 11745468587)) (node (lf 5436432453) (lf 972878686393663536) (lf 5436432453) (lf 5436432453)) (lf 1007699) (lf 102266124582956))) (node (node (node (lf 1695903) (lf 109963377180726) (lf 1695903) (lf 1695903)) (node (lf 101717107859607) (lf 7010429357724455305228) (lf 101717107859607) (lf 101717107859607)) (lf 123159866671304) (lf 3260687)) (node (node (lf 102814874558611) (lf 8265123246295321624660) (lf 102814874558611) (lf 102814874558611)) (node (lf 140200686117039) (lf 855785094202769428) (lf 140200686117039) (lf 140200686117039)) (lf 53332690051105) (lf 3391835)) (node (node (lf 1008894837821505680) (lf 693631317556019212) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1630279) (lf 7969930276531855818784) (lf 1630279) (lf 1630279)) (lf 66527500755017) (lf 139648446742556)) (node (node (lf 97318390292621) (lf 936838891574001700) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 107764488405060) (lf 6375989319) (lf 6375989319)) (lf 991349) (lf 9371972904725949218860)))) (node (node (node (node (lf 1204357) (lf 119859653066816) (lf 1204357) (lf 1204357)) (node (lf 4228243495) (lf 855780695350951984) (lf 4228243495) (lf 4228243495)) (node (lf 123709085524113) (lf 999907975907491910) (lf 123709085524113) (lf 123709085524113)) (lf 2039929)) (node (node (lf 1204243) (lf 139650460008506) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 7305631306099873546252) (lf 136352328261814) (lf 136352328261814)) (lf 120410684874907) (lf 3195179)) (node (node (lf 103914654638229) (lf 8486529214475047567450) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691421873) (lf 828753600967917590) (lf 106115691421873) (lf 106115691421873)) (lf 1013430876934635680) (lf 3309935)) (node (node (lf 94569074278532) (lf 936830095480979476) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852101) (lf 8191246171619522560036) (lf 48933703852101) (lf 48933703852101)) (lf 1648378493358686254) (lf 9371846795140289593372))) (node (node (node (lf 11074117765) (lf 126458065109076) (lf 11074117765) (lf 11074117765)) (node (lf 4362477613) (lf 891820487486259268) (lf 4362477613) (lf 4362477613)) (lf 102762974726248130400518164) (lf 1711434936395595868)) (node (node (lf 117108525670547) (lf 9371954901322555981888) (lf 117108525670547) (lf 117108525670547)) (node (lf 855787295844221098) (lf 936825695286984716) (lf 855787295844221098) (lf 855787295844221098)) (lf 15101305051) (lf 3350935)) (node (node (lf 6375596055) (lf 134702523645972) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 936849887898239002) (lf 13624713411) (lf 13624713411)) (lf 107598678076773038304280612) (lf 3416479)) (node (node (lf 1035927981531652258) (lf 999881589775908886) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7969930299079227113608) (lf 855775195645329446) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 17114718383) (lf 102266124582956))) (node (node (node (lf 774704907479523460) (lf 139653010145376) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12550824099) (lf 114358336946256) (lf 12550824099) (lf 12550824099)) (lf 66526426865737) (lf 3195139)) (node (node (lf 2214780949) (lf 8412724213885960978504) (lf 2214780949) (lf 2214780949)) (node (lf 69823216705591) (lf 7969714097152671875092) (lf 69823216705591) (lf 69823216705591)) (lf 140202833862863) (lf 3342667)) (node (node (lf 53328528777233) (lf 134704134553680) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907571876035) (lf 7969786161343779700768) (lf 125907571876035) (lf 125907571876035)) (lf 135805726941351) (lf 9150359765465805717532)) (node (node (lf 11745452195) (lf 101165808287776) (lf 11745452195) (lf 11745452195)) (node (lf 5436383245) (lf 7674728336952530599984) (lf 5436383245) (lf 5436383245)) (lf 111830139851395718072385586) (lf 8265006130714777223212))) (node (node (node (lf 2214731789) (lf 123157516910646) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841239) (lf 7674512144379207122956) (lf 105015642841239) (lf 105015642841239)) (lf 1117015867454554312) (lf 3227927)) (node (node (lf 120409073901723) (lf 8486511196778003169364) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551866551) (lf 972878684514615316) (lf 140200551866551) (lf 140200551866551)) (lf 53332287299617) (lf 3318163)) (node (node (lf 2617548835) (lf 765688911594078220) (lf 2617548835) (lf 2617548835)) (node (lf 1468229558850871362) (lf 999887085186564128) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 8121032805) (lf 8264961085922410414108)) (node (node (lf 103915728511141) (lf 765703205245239334) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448519) (lf 999913478834339920) (lf 14027448519) (lf 14027448519)) (lf 2007269) (lf 1490998)))) (node (node (node (node (lf 1597587) (lf 136352327729216) (lf 1597587) (lf 1597587)) (node (lf 11879702695) (lf 104465953783870) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1071978764487688286) (lf 1728595) (lf 1728595)) (lf 1693419988130267224)) (node (node (lf 10403094675) (lf 109964048269376) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 828753600296828940) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 990912328639266970) (lf 3457325)) (node (node (lf 8117414157133615939732) (lf 9371981940512506298464) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557171377) (lf 7969786155846221561878) (lf 106115557171377) (lf 106115557171377)) (lf 1876195) (lf 3252619)) (node (node (lf 1026915284114751620) (lf 693636815114158102) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101532535098593321028) (lf 999889284209819684) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 1958119) (lf 9371900838335818137628))) (node (node (node (lf 13221798021) (lf 1835104) (lf 13221798021) (lf 13221798021)) (node (lf 11879702701) (lf 999906878543347780) (lf 11879702701) (lf 11879702701)) (lf 121510599237829) (lf 16376365244)) (node (node (lf 116558702747794) (lf 8265096218100487585864) (lf 116558702747794) (lf 116558702747794)) (node (lf 855786745484361882) (lf 6051207677487115059220) (lf 855786745484361882) (lf 855786745484361882)) (lf 15101304989) (lf 3506497)) (node (node (lf 12819112095) (lf 134700510019610) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 828752502127362080) (lf 14161600707) (lf 14161600707)) (lf 134155788370084) (lf 3539325)) (node (node (lf 7046832165) (lf 101165405634586) (lf 7046832165) (lf 7046832165)) (node (lf 972891882211803272) (lf 7969930279830390702118) (lf 972891882211803272) (lf 972891882211803272)) (lf 15973613744) (lf 1409068))) (node (node (node (lf 94568470126724) (lf 136354877866086) (lf 94568470126724) (lf 94568470126724)) (node (lf 34638307581975) (lf 5534689831825006821388) (lf 34638307581975) (lf 34638307581975)) (lf 6510288969) (lf 3547567)) (node (node (lf 1269787) (lf 9371972920119112007752) (lf 1269787) (lf 1269787)) (node (lf 96114251522628260181950494) (lf 8781388850795878055956) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1144037465621479630) (lf 3244369)) (node (node (lf 106113677910173) (lf 134703328591940) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907571875973) (lf 855771897110446112) (lf 125907571875973) (lf 125907571875973)) (lf 1108016365720846502) (lf 109961632350236)) (node (node (lf 1417261) (lf 972865489569775648) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 936845486496284720) (lf 1695823) (lf 1695823)) (lf 2007219) (lf 8412670155297269645356))) (node (node (node (lf 5436219409) (lf 8486529194683838267446) (lf 5436219409) (lf 5436219409)) (node (lf 135801968320663) (lf 8781316788803793485836) (lf 135801968320663) (lf 135801968320663)) (lf 52232909840411) (lf 3277083)) (node (node (lf 981886983952629915) (lf 9150611997831264501844) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 7084410014100092207262) (lf 7674728321559367811092) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 123710025212121) (lf 3440993)) (node (node (lf 11476967587) (lf 675621317093015572) (lf 11476967587) (lf 11476967587)) (node (lf 113263121064130) (lf 828759099465662500) (lf 113263121064130) (lf 113263121064130)) (lf 16040878283) (lf 102265050841116)) (node (node (lf 792728653582860428) (lf 891803994811842598) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 1071975470918910040) (lf 14966972619) (lf 14966972619)) (lf 8121147495) (lf 105565599039546)))) (node (node (node (node (lf 2483134469) (lf 123158724870216) (lf 2483134469) (lf 2483134469)) (node (lf 12819226795) (lf 118759604944984) (lf 12819226795) (lf 12819226795)) (lf 14295916691) (lf 1121531563521802424)) (node (node (lf 12013723795) (lf 116561118134336) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559979) (lf 909828289194442764) (lf 105016045559979) (lf 105016045559979)) (lf 6241869909) (lf 3522871)) (node (node (lf 2214846491) (lf 134701181370404) (lf 2214846491) (lf 2214846491)) (node (lf 869299194305118384) (lf 828750302701420570) (lf 869299194305118384) (lf 869299194305118384)) (lf 15504007363) (lf 3449251)) (node (node (lf 6912663591) (lf 765694409152217110) (lf 6912663591) (lf 6912663591)) (node (lf 119311039013063) (lf 891813892429758502) (lf 119311039013063) (lf 119311039013063)) (lf 17114718439) (lf 136349911810076))) (node (node (node (lf 13422895236) (lf 2080894) (lf 13422895236) (lf 13422895236)) (node (lf 11879686289) (lf 972886380290703430) (lf 11879686289) (lf 11879686289)) (lf 9003002018649834406036) (lf 14093884496544902529086)) (node (node (lf 1237015) (lf 119860189937736) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 7305604288900155785236) (lf 12953559213) (lf 12953559213)) (lf 69825498701915) (lf 3211591)) (node (node (lf 14966579355) (lf 1103503965234642976) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 7969732118148251156512) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 57731273482279) (lf 3441023)) (node (node (lf 32438747504683) (lf 909811796251590682) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893198019) (lf 828759099868315690) (lf 13893198019) (lf 13893198019)) (lf 974947) (lf 126455380754476))) (node (node (node (lf 1302673) (lf 102266795671606) (lf 1302673) (lf 1302673)) (node (lf 101717107957927) (lf 6124985642184786214924) (lf 101717107957927) (lf 101717107957927)) (lf 136904298930389) (lf 3293453)) (node (node (lf 10404369013426501156891) (lf 123159530176596) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 140200686117051) (lf 7969741118750436147220) (lf 140200686117051) (lf 140200686117051)) (lf 1144037465621381278) (lf 3424597)) (node (node (lf 123705863938193) (lf 1103503968992739416) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026930679425286276) (lf 882793494874718240) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 9076870067985174806694) (lf 123155772080156)) (node (node (lf 26941055082509) (lf 792723703497883684) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 104465953521726) (lf 7449747535) (lf 7449747535)) (lf 1859795) (lf 139649520484396))) (node (node (node (lf 14026940557) (lf 105565599039546) (lf 14026940557) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 7231817308207136849932) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 104576584816600607743361050) (lf 3211553)) (node (node (lf 18143888236565) (lf 136354072559706) (lf 18143888236565) (lf 18143888236565)) (node (lf 9371810785588483047582) (lf 7674755343157132083220) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 123710025179297) (lf 3391845)) (node (node (lf 12013854883) (lf 747678911131074580) (lf 12013854883) (lf 12013854883)) (node (lf 126457663250626) (lf 999900283352629284) (lf 126457663250626) (lf 126457663250626)) (lf 15973761226) (lf 105563585773596)) (node (node (lf 1433647) (lf 91268592762918) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 7969885260326791331908) (lf 16040845519) (lf 16040845519)) (lf 7986798647) (lf 123157785346106))))) (node (node (node (node (node (lf 286739) (lf 109964048269376) (lf 286739) (lf 286739)) (node (lf 3154468903) (lf 909820592344612906) (lf 3154468903) (lf 3154468903)) (node (lf 14027448521) (lf 7969930297422576746566) (lf 14027448521) (lf 14027448521)) (lf 17114783927)) (node (node (lf 14027071633) (lf 9371846811632964010042) (lf 14027071633) (lf 14027071633)) (node (lf 136352328261814) (lf 828750301761896460) (lf 136352328261814) (lf 136352328261814)) (lf 122610245066955) (lf 3309863)) (node (node (lf 121506840682651) (lf 139653278580836) (lf 121506840682651) (lf 121506840682651)) (node (lf 175926223028256) (lf 7010501420816051503126) (lf 175926223028256) (lf 175926223028256)) (lf 1013431976714764448) (lf 3309929)) (node (node (lf 6778363941) (lf 882786899952435220) (lf 6778363941) (lf 6778363941)) (node (lf 48933703852103) (lf 7674728330355460833316) (lf 48933703852103) (lf 48933703852103)) (lf 7315693613) (lf 8265042150715703230492))) (node (node (node (lf 11074084997) (lf 119860995244116) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 936853185225162814) (lf 1450033) (lf 1450033)) (lf 48933972254741) (lf 1007725)) (node (node (lf 1220629) (lf 139650862661696) (lf 1220629) (lf 1220629)) (node (lf 105015911276699) (lf 882782499758440460) (lf 105015911276699) (lf 105015911276699)) (lf 761941) (lf 3277119)) (node (node (lf 4228112411) (lf 747674512212148236) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 720660609754202138) (lf 4765294659) (lf 4765294659)) (lf 59930430971973) (lf 3219847)) (node (node (lf 126455515504802) (lf 909809597228335126) (lf 126455515504802) (lf 126455515504802)) (node (lf 119310502109321) (lf 101166210678822) (lf 119310502109321) (lf 119310502109321)) (lf 17114718439) (lf 9371954881531346681884))) (node (node (node (lf 9887652997286160605188) (lf 125359358771296) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12550856883) (lf 111059802062922) (lf 12550856883) (lf 12550856883)) (lf 53332287332425) (lf 140204243140798)) (node (node (lf 12215050386) (lf 139651399532616) (lf 12215050386) (lf 12215050386)) (node (lf 35738356244535) (lf 7231844334202947633172) (lf 35738356244535) (lf 35738356244535)) (lf 123710025195727) (lf 3457353)) (node (node (lf 1318945) (lf 1103503965503078436) (lf 1318945) (lf 1318945)) (node (lf 6778691653) (lf 828759099197227040) (lf 6778691653) (lf 6778691653)) (lf 108203214782563847118798886) (lf 94568469331996)) (node (node (lf 102815948431523) (lf 738678308946083872) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436432397) (lf 999900284157935664) (lf 5436432397) (lf 5436432397)) (lf 811091) (lf 8412553061706957799468))) (node (node (node (lf 1695919) (lf 8486403093894271664182) (lf 1695919) (lf 1695919)) (node (lf 135802102669479) (lf 7231790286609372577804) (lf 135802102669479) (lf 135802102669479)) (lf 136354476007636) (lf 3293455)) (node (node (lf 120407060603027) (lf 8412697198885266473044) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200686117023) (lf 882806691967041556) (lf 140200686117023) (lf 140200686117023)) (lf 53332690018385) (lf 3440987)) (node (node (lf 1008911880453079196) (lf 720652915320291340) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1468216364308684866) (lf 8191291205416773091360) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 8121032807) (lf 6863008536317934354460)) (node (node (lf 103915460059301) (lf 972867688593031204) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731143) (lf 936859785516154954) (lf 7449731143) (lf 7449731143)) (lf 958565) (lf 102266795671606)))) (node (node (node (node (lf 1335429) (lf 123158187999296) (lf 1335429) (lf 1335429)) (node (lf 7449468967) (lf 972874285662797872) (lf 7449468967) (lf 7449468967)) (node (lf 14027399313) (lf 8781650087062056714310) (lf 14027399313) (lf 14027399313)) (lf 13872496543863466164312)) (node (node (lf 1812111379) (lf 9150593969139103825978) (lf 1812111379) (lf 1812111379)) (node (lf 16644571321) (lf 7969714092754625363980) (lf 16644571321) (lf 16644571321)) (lf 999920078253867210) (lf 3260715)) (node (node (lf 103914386137229) (lf 9371981937213971415130) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691389105) (lf 747680008495218710) (lf 106115691389105) (lf 106115691389105)) (lf 1859683) (lf 3342703)) (node (node (lf 125355869642914) (lf 972858892500008980) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729796874309) (lf 891802893152731172) (lf 57729796874309) (lf 57729796874309)) (lf 1648386740299874350) (lf 116558702215196))) (node (node (node (lf 13221601413) (lf 136353669906516) (lf 13221601413) (lf 13221601413)) (node (lf 35737416605713) (lf 909834885995774020) (lf 35737416605713) (lf 35737416605713)) (lf 121510599237843) (lf 2007261)) (node (node (lf 117108525670533) (lf 9371972915721065496640) (lf 117108525670533) (lf 117108525670533)) (node (lf 855787295844221082) (lf 972854492306014220) (lf 855787295844221082) (lf 855787295844221082)) (lf 14832853205) (lf 3375425)) (node (node (lf 6375858207) (lf 1103500665894404116) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 7305766421785276301338) (lf 14161584323) (lf 14161584323)) (lf 107598678076773038304034852) (lf 3441021)) (node (node (lf 3288653861) (lf 82472499740694) (lf 3288653861) (lf 3288653861)) (node (lf 936859236700815496) (lf 7969876236634862157862) (lf 936859236700815496) (lf 936859236700815496)) (lf 16040730801) (lf 105564659515436))) (node (node (node (lf 85771571798148) (lf 126459138850916) (lf 85771571798148) (lf 85771571798148)) (node (lf 12550824083) (lf 118756383457368) (lf 12550824083) (lf 12550824083)) (lf 5973385289) (lf 3318163)) (node (node (lf 5972877333) (lf 9371954905720602493000) (lf 5972877333) (lf 5972877333)) (node (lf 69823216705583) (lf 7010501419716539875348) (lf 69823216705583) (lf 69823216705583)) (lf 140202833862815) (lf 3391821)) (node (node (lf 53330676293661) (lf 134704671424600) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182403) (lf 855785095008075808) (lf 125908377182403) (lf 125908377182403)) (lf 131407143297191) (lf 100066027552796)) (node (node (lf 12550791339) (lf 882793497022201888) (lf 12550791339) (lf 12550791339)) (node (lf 12249124504285802479684) (lf 882802290967740464) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 2023669) (lf 9371810775139363586092))) (node (node (node (lf 3288473613) (lf 126456051843126) (lf 3288473613) (lf 3288473613)) (node (lf 100617327796375) (lf 7969660049559096819724) (lf 100617327796375) (lf 100617327796375)) (lf 1794139) (lf 3277079)) (node (node (lf 120409073868947) (lf 9150593983432754987092) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866527) (lf 101165002719252) (lf 140200551866527) (lf 140200551866527)) (lf 12986944728738600517712) (lf 3342687)) (node (node (lf 2885984291) (lf 792710509358350348) (lf 2885984291) (lf 2885984291)) (node (lf 113812943986883) (lf 828753601907441700) (lf 113812943986883) (lf 113812943986883)) (lf 7047258185) (lf 8412535038512355262492)) (node (node (lf 97318390243469) (lf 792724803009511462) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 114361558171728) (lf 14966989007) (lf 14966989007)) (lf 2007253) (lf 125356540198966)))) (node (node (node (node (lf 1597603) (lf 139650862661696) (lf 1597603) (lf 1597603)) (node (lf 12819243183) (lf 108864000294982) (lf 12819243183) (lf 12819243183)) (lf 6107603027) (lf 136905775325369)) (node (node (lf 12013707411) (lf 8412616123096857378880) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 828755799320117260) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 999919527894007962) (lf 3178801)) (node (node (lf 8117414157133615939724) (lf 9150621013826612281444) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557171361) (lf 936849887629803542) (lf 106115557171361) (lf 106115557171361)) (lf 15369789635) (lf 3375481)) (node (node (lf 125355869642884) (lf 720658412878430230) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912455614661) (lf 8781650068370359042084) (lf 114912455614661) (lf 114912455614661)) (lf 2089199) (lf 119857237147676))) (node (node (node (lf 9664798852) (lf 1867876) (lf 9664798852) (lf 9664798852)) (node (lf 12953460911) (lf 107761267179588) (lf 12953460911) (lf 12953460911)) (lf 121510599237781) (lf 2089087)) (node (node (lf 116558232961156) (lf 8412670170690432434248) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953559227) (lf 8191029990041315360788) (lf 12953559227) (lf 12953559227)) (lf 14832803997) (lf 3522881)) (node (node (lf 14966595743) (lf 134702523744288) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 7010501426313609642016) (lf 15235342531) (lf 15235342531)) (lf 1099004218327990436) (lf 3359103)) (node (node (lf 162734700544036) (lf 855768600723046426) (lf 162734700544036) (lf 162734700544036)) (node (lf 1663051) (lf 972868785957175334) (lf 1663051) (lf 1663051)) (lf 15973613744) (lf 119858310889516))) (node (node (node (lf 647185) (lf 139653412798566) (lf 647185) (lf 647185)) (node (lf 11437512784544503578662) (lf 5682263784414951669772) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 8120967257) (lf 3383707)) (node (node (lf 50031738724379) (lf 9150620998433449492552) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691405495) (lf 828753600833699860) (lf 106115691405495) (lf 106115691405495)) (lf 1008928926708908190) (lf 3342673)) (node (node (lf 123705863954589) (lf 134703462809670) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377182341) (lf 7305793446681575456800) (lf 125908377182341) (lf 125908377182341)) (lf 1071983720075411622) (lf 116558702215196)) (node (node (lf 26941055131685) (lf 87970057879584) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 972874283515314224) (lf 5436465227) (lf 5436465227)) (lf 2023651) (lf 9371900847131911159852))) (node (node (node (lf 9731940489) (lf 9371972910223507357750) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 6493929530858903093260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 104576584825608357357961290) (lf 3293467)) (node (node (lf 981886983818403986) (lf 9371972926716181774420) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9371810785588751548590) (lf 882786897804951572) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 123710025212113) (lf 3490145)) (node (node (lf 12013838499) (lf 693635715602530324) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177416278210) (lf 855785095276511268) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 16040878251) (lf 8412553052910864777244)) (node (node (lf 846773498580123788) (lf 936839991085629478) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714443) (lf 891817186803892286) (lf 16040714443) (lf 16040714443)) (lf 8121147447) (lf 116560715481146)))) (node (node (node (node (lf 2483200005) (lf 125357748158536) (lf 2483200005) (lf 2483200005)) (node (lf 16040452267) (lf 122058139828318) (lf 16040452267) (lf 16040452267)) (lf 14698569923) (lf 136905573990584)) (node (node (lf 14161207443) (lf 9150539929242110165056) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559963) (lf 936849886958714892) (lf 105016045559963) (lf 105016045559963)) (lf 761947) (lf 3359035)) (node (node (lf 2214846487) (lf 16443179144) (lf 2214846487) (lf 2214846487)) (node (lf 869299194305118368) (lf 7010483408616565243930) (lf 869299194305118368) (lf 869299194305118368)) (lf 15504007331) (lf 3473785)) (node (node (lf 10847144912193109418018) (lf 792716006916489238) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 114912455614601) (lf 909828290939273254) (lf 114912455614601) (lf 114912455614601)) (lf 16040911055) (lf 139648446742556))) (node (node (node (lf 13422952585) (lf 123159932829786) (lf 13422952585) (lf 13422952585)) (node (lf 12953460881) (lf 108860778807366) (lf 12953460881) (lf 12953460881)) (lf 9002984002601856041108) (lf 14093884496544902398014)) (node (node (lf 1252030385236402194) (lf 123158724870216) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 12953559197) (lf 7969687075554907602964) (lf 12953559197) (lf 12953559197)) (lf 12913153249393756454942) (lf 3227975)) (node (node (lf 12819095703) (lf 134700912672800) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 8191093047033168429088) (lf 1613893) (lf 1613893)) (lf 61029942616135) (lf 3506559)) (node (node (lf 10994520702001000833058) (lf 936833394015862810) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 14698537163) (lf 972870984980430890) (lf 14698537163) (lf 14698537163)) (lf 974931) (lf 136350985551916))) (node (node (node (lf 1433745) (lf 8486340043499488362550) (lf 1433745) (lf 1433745)) (node (lf 105015777091751) (lf 6272559594774731063308) (lf 105015777091751) (lf 105015777091751)) (lf 136903762026697) (lf 3162383)) (node (node (lf 10404369013426501148690) (lf 125358553464916) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115691372719) (lf 747678908983590932) (lf 106115691372719) (lf 106115691372719)) (lf 1144036915530023070) (lf 3473749)) (node (node (lf 123708011454621) (lf 134704670769240) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670170696942895236) (lf 7674737335355692335136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 66527500755045) (lf 125354795368476)) (node (node (lf 11068532857727317475340) (lf 101166076723236) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5302214727) (lf 909834889216999492) (lf 5302214727) (lf 5302214727)) (lf 1859763) (lf 8412697176895033917484))) (node (node (node (lf 10805715081) (lf 8486367067296275890234) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651826838) (lf 7305604284502109274124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 122610379350219) (lf 3244321)) (node (node (lf 18143888236557) (lf 125359358771296) (lf 18143888236557) (lf 18143888236557)) (node (lf 9371806279240076607646) (lf 936830093333495828) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 123710025113761) (lf 3424613)) (node (node (lf 15235080355) (lf 765693309640589332) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 101166076461092) (lf 1646665) (lf 1646665)) (lf 15973761194) (lf 8486367050803601473564)) (node (node (lf 3288719403) (lf 1071947979906990118) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 891820485338775620) (lf 1712209) (lf 1712209)) (lf 17114800375) (lf 125356808634426))))) (node (node (node (node (node (lf 548899) (lf 116561118134336) (lf 548899) (lf 548899)) (node (lf 4228243499) (lf 999892584892186666) (lf 4228243499) (lf 4228243499)) (node (lf 15101206735) (lf 936857581124190278) (lf 15101206735) (lf 15101206735)) (lf 16577781943)) (node (node (lf 14027202705) (lf 8412670162993851039802) (lf 14027202705) (lf 14027202705)) (node (lf 136352328261814) (lf 7010483400919983849484) (lf 136352328261814) (lf 136352328261814)) (lf 122610245066907) (lf 3408169)) (node (node (lf 86322065875085) (lf 139653412798566) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926222913568) (lf 7969732112650693017622) (lf 175926222913568) (lf 175926222913568)) (lf 1013431976714698912) (lf 3260783)) (node (node (lf 125905692565667) (lf 891794099207192596) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874311) (lf 882795693897973796) (lf 57729796874311) (lf 57729796874311)) (lf 892973) (lf 8412616103305648078876))) (node (node (node (lf 13221568645) (lf 123159530176596) (lf 13221568645) (lf 13221568645)) (node (lf 35737416622125) (lf 972881982244192318) (lf 35737416622125) (lf 35737416622125)) (lf 102762974726248130400632900) (lf 1007709)) (node (node (lf 5704491029) (lf 8265123235300205346880) (lf 5704491029) (lf 5704491029)) (node (lf 105015911211163) (lf 7674737324360576057356) (lf 105015911211163) (lf 105015911211163)) (lf 6241820701) (lf 3309887)) (node (node (lf 6375596059) (lf 134702523580428) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 7010510430214329516058) (lf 5033746499) (lf 5033746499)) (lf 57731139018789) (lf 3375485)) (node (node (lf 126456052375714) (lf 936831194992607254) (lf 126456052375714) (lf 126456052375714)) (node (lf 119311039013001) (lf 7305766428382346068006) (lf 119311039013001) (lf 119311039013001)) (lf 16040911055) (lf 9371981903129110954012))) (node (node (node (lf 95118293082253) (lf 126458870415456) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282388643) (lf 972891877848842320) (lf 12282388643) (lf 12282388643)) (lf 66526963769429) (lf 140203706269886)) (node (node (lf 12215107735) (lf 8486484168583169130568) (lf 12215107735) (lf 12215107735)) (node (lf 69823350956091) (lf 7305631310497920057364) (lf 69823350956091) (lf 69823350956091)) (lf 140202833862875) (lf 3195211)) (node (node (lf 4362346525) (lf 134703329247300) (lf 4362346525) (lf 4362346525)) (node (lf 97926681115941660810297348) (lf 7231916398394055458848) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 131407143526567) (lf 8264916049926136627228)) (node (node (lf 11611234467) (lf 747685508200841248) (lf 11611234467) (lf 11611234467)) (node (lf 5033730061) (lf 101166881767472) (lf 5033730061) (lf 5033730061)) (lf 811059) (lf 9371783753541599313964))) (node (node (node (lf 113261375897744) (lf 9371846809433940754486) (lf 113261375897744) (lf 113261375897744)) (node (lf 135802102669463) (lf 7305577262904345001996) (lf 135802102669463) (lf 135802102669463)) (lf 136354006204616) (lf 3326223)) (node (node (lf 120409073885339) (lf 9371927890719907987540) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911309487) (lf 891813891221798932) (lf 105015911309487) (lf 105015911309487)) (lf 53332690018337) (lf 3162463)) (node (node (lf 1008911880453079184) (lf 738667313829806092) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12027736546106405347394) (lf 936836690403262496) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 7047274569) (lf 7084369465202851627036)) (node (node (lf 95119232770189) (lf 999889286357303332) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 111063023288394) (lf 7449862223) (lf 7449862223)) (lf 958549) (lf 105565330604086)))) (node (node (node (node (lf 1597573) (lf 125357211287616) (lf 1597573) (lf 1597573)) (node (lf 7449600047) (lf 999895883427070000) (lf 7449600047) (lf 7449600047)) (node (lf 15101206673) (lf 972888577166475338) (lf 15101206673) (lf 15101206673)) (lf 1693419988264583272)) (node (node (lf 1812127763) (lf 9371972912422530613306) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 828752500785184780) (lf 1531963) (lf 1531963)) (lf 999920078253867162) (lf 3309867)) (node (node (lf 6936696433977169445004) (lf 8486529217773582450784) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691389089) (lf 7231916392896497319958) (lf 106115691389089) (lf 106115691389089)) (lf 6913040483) (lf 3482023)) (node (node (lf 1026915284114751620) (lf 999880490264281108) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745221) (lf 936838889426518052) (lf 57730333745221) (lf 57730333745221)) (lf 13503584176538181550126) (lf 8265096193911231774748))) (node (node (node (lf 11074183301) (lf 139652204838996) (lf 11074183301) (lf 11074183301)) (node (lf 4362477585) (lf 936856483760046148) (lf 4362477585) (lf 4362477585)) (lf 119311307530437) (lf 2007229)) (node (node (lf 85771907383428) (lf 9371981922920320254016) (lf 85771907383428) (lf 85771907383428)) (node (lf 855787295844155546) (lf 5682272796012252938260) (lf 855787295844155546) (lf 855787295844155546)) (lf 14832853149) (lf 3408193)) (node (node (lf 10805829787) (lf 134700107366420) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 855768598575562778) (lf 15235326147) (lf 15235326147)) (lf 125909316706469) (lf 3473789)) (node (node (lf 7046750245) (lf 720660611901685786) (lf 7046750245) (lf 7046750245)) (node (lf 972888033719779464) (lf 7969885243834116915238) (lf 972888033719779464) (lf 972888033719779464)) (lf 1949904) (lf 109962706092076))) (node (node (node (lf 94567664820356) (lf 136354743648356) (lf 94567664820356) (lf 94567664820356)) (node (lf 837769598262853778) (lf 122054918340702) (lf 837769598262853778) (lf 837769598262853778)) (lf 8120901717) (lf 3449251)) (node (node (lf 5972959255) (lf 8486529204579442917448) (lf 5972959255) (lf 5972959255)) (node (lf 96111964126363120197550110) (lf 7969732111551181389844) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 140202699612367) (lf 3457357)) (node (node (lf 6510092321) (lf 16443179112) (lf 6510092321) (lf 6510092321)) (node (lf 125908377215173) (lf 936849888300892192) (lf 125908377215173) (lf 125908377215173)) (lf 135805189808295) (lf 102265050841116)) (node (node (lf 12550758563) (lf 891800696276959264) (lf 12550758563) (lf 12550758563)) (node (lf 12249124504285399777292) (lf 7674737344151785357360) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 2007267) (lf 8486403088396713525292))) (node (node (node (lf 3288604689) (lf 139650191573046) (lf 3288604689) (lf 3288604689)) (node (lf 105015642742935) (lf 8191020978444014092300) (lf 105015642742935) (lf 105015642742935)) (lf 52233044189211) (lf 3326231)) (node (node (lf 837756402579759250) (lf 9371954912317672259668) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 140200551833775) (lf 7305793440084505690132) (lf 140200551833775) (lf 140200551833775)) (lf 12986944728738600517664) (lf 3375457)) (node (node (lf 2886000675) (lf 891789701160681484) (lf 2886000675) (lf 2886000675)) (node (lf 127007083520195) (lf 8191102056431446442020) (lf 127007083520195) (lf 127007083520195)) (lf 8121032777) (lf 9371765730346996776988)) (node (node (lf 103915728511117) (lf 101166210940966) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730831) (lf 999917876880851032) (lf 16040730831) (lf 16040730831)) (lf 2023543) (lf 126456051843126)))) (node (node (node (node (lf 106663500726404) (lf 116561655005256) (lf 106663500726404) (lf 106663500726404)) (node (lf 16040468655) (lf 111063023550538) (lf 16040468655) (lf 16040468655)) (lf 14698586323) (lf 136905708437720)) (node (node (lf 14161191059) (lf 8486403099391829803072) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957843482) (lf 828759097855049740) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1810525) (lf 3359031)) (node (node (lf 8117414155484147122316) (lf 9371981942711529554020) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557105825) (lf 972878684648833046) (lf 106115557105825) (lf 106115557105825)) (lf 15369789603) (lf 3408249)) (node (node (lf 1368103) (lf 738672811387944982) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 828759099599880230) (lf 119310502125765) (lf 119310502125765)) (lf 1958095) (lf 123155772080156))) (node (node (node (lf 109960827576452) (lf 1884262) (lf 109960827576452) (lf 109960827576452)) (node (lf 106114751766673) (lf 909835985507401798) (lf 106114751766673) (lf 106114751766673)) (lf 119311307415701) (lf 69826438225983)) (node (node (lf 954848892909928580) (lf 8486457146985404858440) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12685107373) (lf 828747003763834900) (lf 12685107373) (lf 12685107373)) (lf 1008927827197329564) (lf 3547567)) (node (node (lf 10671579287) (lf 936836691275677728) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 7231862355198526914592) (lf 14161633475) (lf 14161633475)) (lf 134155788124324) (lf 3383707)) (node (node (lf 162734700625956) (lf 882790198487318554) (lf 162734700625956) (lf 162734700625956)) (node (lf 6107553867) (lf 999890383721447462) (lf 6107553867) (lf 6107553867)) (lf 1704112) (lf 123156845821996))) (node (node (node (lf 647215) (lf 139654620758136) (lf 647215) (lf 647215)) (node (lf 11437512784544503578646) (lf 5903624713299868942348) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 8120901705) (lf 3195149)) (node (node (lf 10404224882845128286226) (lf 9371981927318366765128) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115691405487) (lf 7231871355800711905300) (lf 106115691405487) (lf 106115691405487)) (lf 1144037465621479582) (lf 3375445)) (node (node (lf 123708011454623) (lf 1103500669920936016) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026937276696404162) (lf 7674728328156437577760) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1108012517094375590) (lf 1277980)) (node (node (lf 26941055131661) (lf 747687707224096804) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 882809992917844030) (lf 5436465223) (lf 5436465223)) (lf 2023635) (lf 123156845821996))) (node (node (node (lf 10805715085) (lf 9371981917422762115126) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 828747003226963980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 104576584825608357357961242) (lf 3326235)) (node (node (lf 981886983952621714) (lf 9371981933915436531796) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9371810785588751548574) (lf 7674737328758622568468) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 123710025212065) (lf 3514795)) (node (node (lf 15235063971) (lf 720657313366802452) (lf 15235063971) (lf 15235063971)) (node (lf 126457260597442) (lf 882806693040783396) (lf 126457260597442) (lf 126457260597442)) (lf 16040681643) (lf 9150422815860589019164)) (node (node (lf 846771849111306380) (lf 972868788104658982) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972615) (lf 972881980096708670) (lf 14966972615) (lf 14966972615)) (lf 8523800679) (lf 1523770)))) (node (node (node (node (lf 4630814725) (lf 136352864600136) (lf 4630814725) (lf 4630814725)) (node (lf 12819226791) (lf 12349145192) (lf 12819226791) (lf 12819226791)) (lf 14698569875) (lf 1040507)) (node (node (lf 12013756563) (lf 119859653066816) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 101164465848332) (lf 103916399648923) (lf 103916399648923)) (lf 6510321749) (lf 3391803)) (node (node (lf 4228128799) (lf 134704671031384) (lf 4228128799) (lf 4228128799)) (node (lf 869299194305052832) (lf 7231844337501482516506) (lf 869299194305052832) (lf 869299194305052832)) (lf 1859779) (lf 3506553)) (node (node (lf 127005875298467) (lf 101165137199126) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502125705) (lf 936849888703545382) (lf 119310502125705) (lf 119310502125705)) (lf 16040911023) (lf 8412697168098940895260))) (node (node (node (lf 109960827576452) (lf 125358956118106) (lf 109960827576452) (lf 109960827576452)) (node (lf 864788446912544912) (lf 1071965572093034566) (lf 864788446912544912) (lf 864788446912544912)) (lf 9003002017000365523092) (lf 140203773386943)) (node (node (lf 100615985488019) (lf 125357748158536) (lf 100615985488019) (lf 100615985488019)) (node (lf 12684992669) (lf 6051252713483388846100) (lf 12684992669) (lf 12684992669)) (lf 105785658228184424664121374) (lf 3260743)) (node (node (lf 14966579351) (lf 134702523777060) (lf 14966579351) (lf 14966579351)) (node (lf 5704851525) (lf 8781388857392947822624) (lf 5704851525) (lf 5704851525)) (lf 61029942616103) (lf 3539327)) (node (node (lf 1342097980676988962) (lf 972862191034892314) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 14698504387) (lf 855785096081817648) (lf 14698504387) (lf 14698504387)) (lf 974899) (lf 139649520484396))) (node (node (node (lf 1695889) (lf 105565330604086) (lf 1695889) (lf 1695889)) (node (lf 105015777091735) (lf 6493920523659648335884) (lf 105015777091735) (lf 105015777091735)) (lf 136904298930377) (lf 3211535)) (node (node (lf 102815008792731) (lf 136353669906516) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691372703) (lf 7969759133148945661972) (lf 106115691372703) (lf 106115691372703)) (lf 1843297) (lf 3490133)) (node (node (lf 123708011454609) (lf 134705073422430) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026937276495052932) (lf 891800694129475616) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 57731273498697) (lf 126454307012636)) (node (node (lf 97318390292645) (lf 882795696045457444) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 936856486981271620) (lf 6375989323) (lf 6375989323)) (lf 1728691) (lf 8412724198492798189612))) (node (node (node (lf 11879456905) (lf 9150449853951027707962) (lf 11879456905) (lf 11879456905)) (node (lf 9076653868811560468630) (lf 7969687071156861091852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 122610379350171) (lf 3293473)) (node (node (lf 15944730714125) (lf 136354475212896) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 972858890352525332) (lf 1581121) (lf 1581121)) (lf 123709890961617) (lf 3457381)) (node (node (lf 12013887651) (lf 792714907404861460) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 7674701308757696561188) (lf 44535120453701) (lf 44535120453701)) (lf 15973564586) (lf 9371810766343270563868)) (node (node (lf 3288719399) (lf 792727002032767018) (lf 3288719399) (lf 3288719399)) (node (lf 6510223433) (lf 7969930296323065118788) (lf 6510223433) (lf 6510223433)) (lf 16712130791) (lf 126456320278586))))))
set_option maxRecDepth 524288 in
private def p22550 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd72392c62b0e471ad4182432f865e0cb42f0471b812232f4061423183ae08c213ec085082109d613a85d904f918f630f863c8e27048c66741c1840e0702387c3d919d51c361058cf286d70f7c1b542f78c3e0bda385c6230e6d1c2630f8c6e8e0700bc05c44798c4211e223ac62108e910ae2f3842a8853179c214460f8bc6183a31cc61f0c710a4e311829288f7188423d44778c4211da205c62108150a663118298852f188c14b42958c460a52309c5e30c25109e2f384268c77187c31d452d8bca14b2294c5e50a5114ae2f2852a8b971c6c2e546f78e361c0a34cc71b0d311b3639587288d6f1cac36646698e2619a232ec7230cb91ad635b86b48d471adc35146f58dee1bd236fc6f70dbd1b4637b86d08d9f1c3c36746c58e1e1b1237fc70f0dfd1aae355870c8ddb1aac37646d58d561b52375c6eb0e151c1637587048dd31c2437440098e4a002235cc7250d7118ae399862a8e5f1cc431547298e5218aa396c72f0c55192e396862a8013192c0044d1d8522049410382ce9a2f046c68b45338bd614ca21dc5ed087514de2f585368a6b17ac29a44418bda110221ec5ed087910e62f68438887f17b421f46198bd2186230dc5e90c35346e2ff8c62988b0cc46224c3b804a30ea01bc027006d34661118caa9a2f023407d80d69a2b147c00b4673857607c2088c131018d043e0888631021d030609880c08383049414880d70ce60702689c13509b51a362ca86468ce71a3433946a78dd61a9a365c6ab0d95006e03681db00360112688c13b1a05343e04980169a1b04c40334d0b80b6017c26e4663804a00e202cc66300b11a0e01086829a1300943734d07804a314a682c02118a5340e0438d0187da019a67fc07f0ee3003401a47658eca0b243b840c18182002c373403f804e00fa67ec6710d751b1e39286c699f708440334cf98476019a67bc21300cd33ce0928cf299eb0fec26e4cf3811e094c335466580b21994375870b0b1d199e333805899e318dc169465d8cba0162677c02f015d33b611c831e99d713a420042d18c6e0b42352c7090d491a3e375868e99d30244673c13f018533960b981f499c702440ca46c38d561b0a670c1730315197e32f805899bf0c641464cdd842e16ba66dc08b01e9326e0b88c9a99b30a440de4cd7851a09e266ac139042a0be265bc5e3196d334e115830699a30b1c1814ccf825604a463d8295199b1ce434fc72b0d3d1a36384868c9997008c3734cc98046314a663c3eb06520dca32dc68f0dd6196a025c07903da012a662c7190d61330e10981a29983183c65fc62b0e2e1cac39446898e1e1a22648cc9102a132f602d8c9e9977024406246118bc61054227849b0c2132e61098c8a996f17c430746e38e561b8a65ac5890aa531b62c485b08d3b31b434e47198e361c62659c66500b132c6204850a8db31cac36c4c7198e21a72657c13905f932b62ae8c288e6f090416582948e6b1cdc39a8c7a99570fbc0334ca987f613620cac13d0329329e09e825f018d19ae02c866b0179329639b869c8caf018c17e46558e4a195a31ec6550c79012e015804a8d171c943454ca382ba0c82650c0210046045a330c66100b11af638986bc86d70c9c1b54c9f804600d264ec3e900cd19ae33587130cc1326e10f825d0345326638486728ce31c943384c9787e6137264ac31105f11b2633987090d91324602c8c910cf11a1602d823e8d0701d401a466d8cda1c24341464d8c9a1a120cac25f018106360c6800d0329324e1d2803a99231c8c32e4c8f80b6017417e4c8d843e322e0b881a2991312e42834c8786520dda642c00f190700540c54c33804e30ca32ac7350caa1c9e393862a984b0fdc26e42f78be2309217ac2f700c20bd2640c06305f11a6e2cd86428ca7194c34d465182f605f42f046178bd2117430b461188521b7c30886510e3d31fe2f6863298fb128c0a484ee98f717c46354c6798ce1a72327c7190c9e1ac41814c7980ca136a63bc6010bd20a0430d4c758dea1944359830498e7311c00b4c718caa1ab2637c5f90c7931b632a86ad06091a5e39b869698d7187c31e47118bc618422e5c7110b951b6e38d86da98d317f43214c678e6e1c52632c083047d318e2f4861698c308f411a806698bf0af43194c5d84360742276c4ed0de71c6438d86f28a6317ac2984c5b8016004c1ac4c5982ea05cc1584c5782e607940e84c5585b60ab2629c07f006930e61988c389477314c52383871475314e6258a4b071228e2628c2b70561313e15d8632989b017c031816298970e441c28a3c8d7f1afc624c7090cd91bf631586fd0e361cb2623c17502ee1782622c3f106e5310e2fe84d2988316bc2db8217187f0fec0334c3d8262058a373c07d006900de03e83a5006d05a639186e682cb05a402d81648c3b17a430e4c3b80fe00e261cc3f1078130de280863289eb13d431944f7826a058c27b863289af0cac61844d389ae018c2694c3587d60e741ba4c3381020e8c01b4c3187d20f02617c3eb073a0dca616c2bf0c6530ae0bc81d09853178c307852b184f1c5c37dc72b0df51a4e31586930e1e1cba205c49908ed100e201840b00cd3096307863b18471c54610c7370e69307e05080f0983b178c2b784510c25306e2f185f50c21306620c841b002d305e3118241058a0a4a60ac179043206aa306c5e30c19) (q (ReplayFast.packedGroup 6 0x17b42f484609ceb163c1868e74884310842f04a7f820203ec53f46b38dea1aca73cc5d70bbe09fa73bc4b30c6539d631a82fa9ce72c847398a2a96432c8451a837f149539ce51c838d14792c861c38b209ce30e244c84e6f8e6a32da736c0e7048a0ab2735c7170db210aa734c4890cb12c861c18a2e951714442994a11942227ea2acc50f0a5115562ac85d50aa929f653e8b2101fe2a2a53ec10101f629f2733c5eb0c6539962f886389cc70b1c63d49af85720be24b2c96312ee258407e897492c7258c4b280ff135d258e08080fb12c539864c88387130d38662c28e189b9f0aec11c83208c7b126431e4c13857a3952606c601050218624cfca1b019e267a605c0cb133d2ee64d38bb78196262a0b1c167057a058a5d8cc0b176e2ec429e8bb89817304c605853f1819304e2a0854318251bbe6e786ee9cbf0b243848e5d8606396e35a873e942306b45084b5384a62d4a72cc633096a0d624e4c9c70362272272bc2b5063d395625786329ca714442ab4e5189060f02727c0351c9b00340d14e4b8aee15e42a84e49826e030a723c32507020d9203ac0b5015e12d421c4021804201d2649c027192539161fc83749c87018c02f81669c83169c71fc5190aa1196619583c0837b023407f80d8800b181432140038ca2068a000c29103ae000c06b8001000a06f2001c67519321a3c32c8cd90006011271ec47301b933c6096820f19e106f60fe81bc9c77048c04780bc9c7308140ce407580ea00e2348c1bf0d221aac2c54ab19562162a0adc14f02b6184a71bc1090171374615a8dd09c6b1d7405388289c671c5c37d85289c6317f46314e2f856a18ca716c59b0c061902715c5f30c190f362c383cc999f0ebc66783b29c53008c01d4e278966141a712c60505c219126f0c1331bc1388e2f8860c9aaf355c0894dbf8a2634c46df857a9c4314442984dbd8a6614c40198dbc8e5b144c0e1857c8d9f161c021872d0d9e0f4223ac499097611d270fc34b06a6005a70ec2c90609386e01680528d37180c34d4a9583b62a5270cc1850a59385e2fe86189c2b17fc30c4de39bc613ba709c6df084d31fe25a82bd18fd38462c4863a9c1f164c2d84e0995822adc07e8a60963b116421c4ab18dd632ca214c41508512abe5578a5301fa2ac2561c4a10c952a1e39686ff0a5129e653c8e09158603fc5434a7994f22c72329c6530e4138366dd84269c1716542d94ab98df61b342e0852a94f32ae40808a789c1303ec07e8a62951b03fc5464e07843205e40d24e05842638020bfc17f03021782701c1fd196538060b881a49bff1cac15f804c9bfb020c18c823e87bf0f7c32e41e380f2078c0274dfb8bee18ea6fcc0831bef04cc0334df589ae123c21984ff08d537ce041813500cd37c61fc83789bdf08440ef8ded82e6074239ac7350e2937ae613860e9bd30f141e18a649bcf32fc60d41bd83ae06f232dc02f016906f6022865b0379379610a823e9bc71bd43974de18436019a6efc033002d377630385e09bb70f9429e83669bb3019402f81a5001a00e26ebc137013203221b0c3f106c1375609c82a704360bca6e9c079009d374616a8245055537366e683209b9f308431c4dcd9a82142a6e5c50f0a551b6e36d873a9b9312c43194dc7896210e26e2c6010c3102e604980ee816702e400580b29b87176c2984dc1882e10e26dfc21d18ad0d86198837486af0d5c00783609b7b0cac1ac4dbb8dbe1cba6dcc4ad082e10ea6dbc6d90df614a42e284269b6b105c21f4db3858e0a5a196c5db0a6614c4019832d06b136c60e48c509b5f0ae43194dad8a2615ea6d5c5d30c6536a60ae831c9b4f0b0c1564da5895e039c2474da3869e14c26d0c4bb08f1367e36f871f0e2136762f887109b3702b421f4d998a2e145400b4cf9846633e26cbc2b70c6511ee24d847a9b2b168c2d0806702aa103c283415b998a0c120aac15b02aa019a6c9c1c90af9364628985329b1f07241554d8d847216ca6c5c5950c85362665f87109b0f0fb4207806688f7105423d4caf84360a9c6574d858016062a6c1c329072e0dca6c0c02d00990b4e14882d29aff04d40428d008d7f0dac35f80bc9afb17ac0c84d7b8a3215ea6bcc4b30231307e09b809901dd121e2438c1e9aef14f42c54d758bc2311c00b85150325040e049812f020603ba6b9c0ef01e602842464d7183d618ca6b7c02d009d35b61d3803c9a2b148468a4d6b88da13526b4c3ed09b5359e25a86329acb117c1464d63866a0ccc2f04d61865e0d6218bc3170c65357e10a8083062208fa6aec13d00cd356e00880ae9ab30c4c31946d58daa10026abc029009d35562d486409aa7065400580349aa3144c2984d4f8b2a15fa6a2c2f905f60ae46a24d4d80ca10426a5c14105e53526014804c9a7f01e40158d3e9a8f04cc0b04d45848a0ac26a1c2d900cd350610a81411a0534fe0f6804e987f050461f4d3d8b2e019a69dc03306b1346609e8d189a730cbc1ae4d37894a18aa135c27104d6178269ac3f706f530fe1118c3e9a670fdc1bc4d318a261602697c3f706e534b61f583729a570ca41ac4d29802a0d6a693c5e90c653496194837a9a470a3c1794d218056013268fcc47032533ce012803499d715041928366999f0fac1bd4c6f881216da39bc63f04460bea399c13d018d1cc603d804c8e5701ec02747298652) (ReplayFast.packedGroup 6 0x32dc7964ec1836227ba6a2c19b0fc9350e15f8513039215f46a18ee301ce12bc76082af044618fc0a08d449dc7144c0e4857d0b020fd477183c09d9f3b3c7324d438392144c2c0857d07ea072415f8fa305ae0abc06f859900cd0b5e16b8d429f470afc023823703e93e86470844d11893e7e1fb83b09187237c22688c29f3b0ec477e80349f37039c2494f998bae10e27cbcccb07553e5614682749f27017402d82fa9f23085417d4f8f8c0e154a7c6c2c906053e2e14186189f1318047864eeb9cb618ea391c2c90e463baa7c3c3410ada38626cac4b31b2a19027c2c4b508753e0e63083209d3b146c74e47358be21cd23e8c4470fa13b9e7738e868b37166c71685b11f0335042d74f7f8506385a7bec0d302251bbe37784ee9ef7066c7584f7980fa046226ac3f309a93dde0898115005202d27bac22100053dce298803303153dc622988b098471c44611863a9edf018c2084f6d813a03127b5cc211c2132fe2f18cbe9e2b053c78a862a9ed3118c30e4f67805a045a7b2ce1f0a61320e64183589ec709741554f618bee23027afc05f09b53d762508c4a9eb70cf42984f598a2214d2471c4a511c53d5e19f8e8689db13b438848e3894212744714ddd8bd614446ee48b3894222ca7aac5650ade22da477c45511dd3b5e1158302893f127c76b4f1184960aaa40fcf11103e115446f4f1191b63c4447f4f538be217d42f988769ea3030c13a4f4f8bea1faa7a6c46908713d2e1f984da9e9320ec25d88309e8f115441946138bc6184a7a2c24b055922f622b88bc8497092c12680169e8717d442f4f4185b619121e6c3ff07993cfe0ac831e9e7b175c2178c629cbb397431d4f3b8aae154c79cc3f906e53cde623818a9e6b161471948f9897623e2799c2130b613cc625d88fe907b127441e4de7907e126442246e58bb21b9243ac5e31bce21d2797c5e31b11229e250849d114d3cb62f9890697f30e441c7838917f13cae2568417087236e4794c32b00620d6a793cc450aa93c960a68e1c9e471284254875a9e4312a43ae4da7895a105c6d0c033005e10fa372c4bb0dca1cec6d08c7b01a6369a78fc5e9048a18042f0464f8c9e183a78ec24505653c6e2c286cc9c27384c3804f19868a36da78bc5cd0b9e154271ec07f1c793c1e7838700998700346614cad8a1e17cc6564847888e211a66eccdd0b6d3c5635a8cd29e2718042318c629e23112c45e4e0d8bce3832787c5e91c5d17ee2fe86408abb17ec2f2855d19813c3622f8c629e0717cc7814f0b87fa16242d94ec3895e0ae47614f09951615542da8ea519710ce600a800f06713c06043823e9cfb10242d7472f8572039c24785d10c651b461128f008d270ad412282d50559077634981dc879f010c39786d1079d0ce619c832b1cf91e3e25284a909421e3a715c55d1c55388e015804d00f616da613ce8b184e388a783c6df08553b1e6db8ec69db30fa476c4f05883e03b42474f038aba183a780c3fd0b6d3bfe2c18e329b7736ec2154efd8752009c1d847238e461cfa75dcebb0c893bee12282e905551bf662882ab027203c2295c6fd0a553be60b085069def306421c843b065602ac00b4ef580c60bea687c43908760cac6874ef38576349a081c1030a093bc609c82f88d671acc1834eef8026003c05a4eed851a24fa775c5f9059218ea774ccf90b653b9e36f87009dcb0ce4771c32b0a613b860c081730a653b3e767873a9dbf09e4765c137013203c2625c61f1d952f162888bc18bfe15425a2cbc1168a13a45e24a3b9476312a308c0a70c213b7600781909db717343194ed987ea16ca76bc44708553b5611b81f89da701840b347358e6a1c42768c1890a693b3e38c8cb69d9b04bc0334ecb8d9a1c5c65b4ec98c3e1b34763c7171c453ab638b860c888b111440c4ccd8736155249dc5fd0c8924e6165870b199a18ea272c93909ca13ac49d4cbf8c3e17c46c44613997e184a4adc5f10bea1fc249cc93909d2256a40fc445088e207a000c20100011b3e25486ce82b711540ad4e338aba38ca727c07d00791afe09586be85a7081c1694d7787ca35da389c61f0e2538f61098e4e824f049c71e40bd825602f26fcc2151bf1368624c8da099b3081c66c470f80e21c3a17bc5e305ed2c762588b1c82f705ec7564e9982763a62724c0991c913b1616487088e6f050439b4dff80f637fa62ac2b518a90a6e10d829a890f04ec2434c2b843230aa761c0e71d83123c2ef82b09d7f08740334ebd87ee360a75dc5d905553ae622c85029d6f05747134dc788b2105c6e342e185c2001275ac561030a16146e54eb3842606a2758c561030a16140dac1b51b961a1e37d86869d5f004400581909d5b096c0d34eab82e2069a754c07b00a138e61fd81410c7e1362591c16f1c712a3601780b694ff29fc5468b229d4f12c421d4ea58c0e14442a84c4b9496312c5264ea382e6063a750c4ab1d3f105c24740b9827602e274ec51d002d3a6e17e82fb056a0ac274cc3f30912136274bc741030a1d7274ac08302c2059c11f8273896630b2064c5550aa209cc0644e9382e206aa748c1c903e13a3e10981a49d1b00f401d805f001e0dca745c5830a5138ce2f9850f1c66183a744c47313493a1e24d8415084d3a1631c8c230e213a0e2c985549d03078411f4e7f89fe18ca14dc29b18ad39f60c585349cf7))) (q (ReplayFast.packedGroup 6 0x214655500982be0b8a2d0c5a100cd3ff62d186469fdf132c6aa4fe7842e37ca171c2e505c6019a7f1c4c70a0d3f8625d87089dab011c76a4fd9805a00c40874fd78afa30ac2ad4fd184c217827d5c2c5060520f62eb85d901451456250883c80db14541a68530800301b40004fa79fb214da7aec0cb13393b4e2ee85d504f135e62a585e0981f0af40ae8d789777050417c48b3894a22ca0e1c417083603da0aac1c3096a17ac61681548777145c0c385328387055415f85eb038618ca0f3c05d1da5072e09780f683873f5c0aa81e71eba12bc2598fab0a263e9c5dd81cb03860eec6f78013181e16ca7d5c53718b63ec47d5865903953eae0318e431f553d766a181549e63145c2994d89802e038c7a24bbb895e3e9c0e58def1fcd072e0e18dac82ab2eec0aa84431fde17ac7988e771b1236e46e080310212042c1a68ea10a16132428989191b0e072c2cc857c9b1336245dd489b9136112c4494f319fde4022761c44f1ea936be252849d10492eee41c88bd02a90f367f78dae82ab05542f583cd052e2eea605c9cb1003302c4c04297857239da0aac83b202a3f5c1e68d890bd639dc15c81550a261ef44298801102617dc1638fd10d5a308431d8c6b0b1212e42be8ea10372034c14b41558a2614c41e685eb1cee0ae480a8fef1b12144c1aa8d911f9e33841de857d0b1216640aa8e59081e12e403380e11d4136262f58e770572144c7f0853282ab16242cc8e5902aa32226bac4a50f612276250884a879b405428983cd113a14d21e6c3cd202a3fbc1aa8daf1d86215c3ed84170a2617ac2998d851ee635d42f7884b0bc6161c2508d890c46200a761d01506aa144c7fe8532914f164c2be43cd90720f342898535202a22767f78f30879b3f5c7f790151b5e3b0c1e683550a2614cc670857d0b12308c16387fb113a15bc440489d8bc6161c7ae43cd867a3f5c7f790151d86367438b87190bc6187c1e683b51b5a162472c84b9113a229c402c5870c950f3640686b7100a12841e64ec38a263b0c29a8f319b5e3cc47f0cfe31bde3f82761c51306aa1f242998ce11ffa15f42c48e59184612e476182c70f852eee2898a8b0b263f3c2be8c2b1e4d2dc61638ed691db129425088ec952b2eec54a8b709b5f17ac6d7501982820ab280bc2c7052940562898dbd1f7d236614688d8a027009401d5011858a1fc27d2c56f104103960728fa49feb01947fa500f8422085c2be500d8a262a2c2c9900b9bde15f2804c5eb0c660ae47f8500784220742802c02700753dbe02d8f6e9f7f144c2998fed1f7d400e7438830a00308ac0db4fff80c21a127fecce11fc53fee6c88fe31ff333847fbc5131fd93fd602f823e9faf17ac15e8e77057a17ac6b382bd0bd63f5c3194fe19f9e3fdc7f04ff19fea36427b9c5dd02ea3dca7ebcff102b23f5c7f74ff78b2e3b646d64ff1857a17ac7f882391b9e0c7c289828904c2096419685e09feb144c6de8fce9fe704e407b4ff19b22361432d8d911b0a3fc425782bd03ce043c07b8139063e37bc7f14d85802236127f8c2bd1fde08e46e7831f05aa0a227f7c513095e36447f18ce11fdb00cc2984feb8656005a7f4c32b1fcf3b641e04ec98bc63b227eecfdd13193f962c686ab0d513f8e289857d0b02165c7f0c33907813f7e11c81f89fbb26a44e9c0cb13a53f6e1448dce9fb30d6428a85329faf08e47424fd5857a399a7e6c33707813d362898fa69e63105c7a648fb9e6223ea0f6c21f0349079e0f681e71f9a00ac0c585170a613f4e16383049fa33b5c3de4fcf8a2636b42c081731f8107b62f582bf1cee011c0f381ed0a6d3f360f385369f972f645f7863717e53f26070848e8f9f15943e741ed83da3a127d4c60718e328242f046db8db610aa14bc2c71dae31c414b48d991b2277245ec4551179227620b8fa89113227416388889f8f09ec7e1c09d0bc1374e02e805b05f1079e01681e71ba63f0a7e2c38714293f0e0f3872b0b6d3f062c0859903a13efe289858119c214ca504c2471f7d1cae016872a91b323645044fa79f4e15f27dfc249002d079e0f381ed008e0afc2f58e771d0b3a142db4a0f93f206c45074fbd84420692742c41107de16c2611c5f1184539662f88e8497cf12841ff84f083cf00b40f348d9835a27ba0f3c2bf0bd614cc28a8e588387164c7d38577038e070c6a1851311b214c42998def03ce2f9c2db8fbb87423ee66318fb78c3a39ae300828297cf2f9c2988e6b034a0a347604be78a620a345f383a3143d39ae61985b691b317ac15f8e770b2e3e9c6a1851311b2349c6c884b51bde079c29885b718b6303e208805b010a03dc32d810e91b317ac15f8d6711b1246625a8c19002e02ac21d48d98bd60afc73b85970b263e9c2bb8d430a2614c429981e708c2207c4718def18b60cf460788d90b6e104402d808501ee043c05288390be239aa46ccfb711b2159c48c4fb79eaa3edc743856512193ede36f871f109630744104c0f955a303c1e28c1118662932735c7111cd63d527dac2c70592216a180cbd917860c045a84f71858e0a4a222c4451ee13ece127832e9f6300c405a4faf8966349a04ac095012e1782760cec114113eb609d84da97cf2f9c54f83c517d93eae07b810e9f5312bc2464fa7857e144c2f5858107ea14c41958e5507813e9620f848e9ea30a347a84ee38c1e) (q (ReplayFast.packedGroup 6 0x51428284df006201ac17f8e2f017202bc83f811b02a219ec32a801b037506f64ce80cf141906ee6c289e5019e265a0cac1a9034a099432841698a2605a20bfc4b1028a006421b8ce90a0905a68078d0281530af408a404582fe074200cd073028a12c411880d10032142c28287af1fb90066118806b20e603cc00c84df05fe032c05484f91d7a05a4724907b19ce1a4c00881950236054433d867f0cf219c432a86a7208a011423681d3072606ec50c83c5142d06ee128825f04c606f45208a25076e06ea0dec3c5146e288c1eb81bb9a3a19740fd820b03a227aa0cac9b9136626f41eb825f04c626d44d8811f041632420b4c2ff09be269c0b4811b132606541e289a4832b0fcc734416980d6054433d8671078a26941f9865908da12240de8992815310bc22c823100d641cc0798041181e006426f82ff0196121c0a284b10bda141c66380a91356268c605812107c6054433d86790ce219540b4865d008a06544c981bb04c2266c16689a10402356483c42cd82720a9c6b94261840e075c4d0830d20f106ee0e9812109ae35642368e2f1eba12fc10081d70c6a26844cd8caf04c226fa0cac9ab01a641141a38e88815311640a284b10a0e331c217823100d641cc079801909be0bfc06584870bda39241a380a90236054433d86790ce219548228d17008a06ec32e8195142e11cc50e41bb876e290c1f18a36832b074c14781fb037606545038473140906560e8801102fe099c06240a980d641cc72482310032010460780f305fe137c21189c1136626ec09081510cfa19e433483df0152392404580c5032a389434989b50e9e0b343b14487828a12c422d8c770a0a41ec06889a8846312c483980f3028a08c428584870a0e262c75e8e60890f0514283850b1d7a01ac17f84df1316261c1eb848712e604740a886d50d01121e0358e4919ce25d4045811b02a219ec33880d908da0f144c4839387e61962118d0730082303c0798231028a2ad4258850508b21e0a118c3fd028a01ac8398041181e03cc17f833d09be1b1c72484870886116c27c8cdb0462054433e8679131e1af40b483e309821e6c25e85f108da1c4426b871d13121b141b585630725336e1be8cc7130d1b1e1be8cc720e6261c17f806b01e6137c83989750236054433d86c719b62ad627c87af1569336e750898f09ae0f8c4c48b29864e11cc1dc4ab5931a200606789728f5f12c427c813f0876106c06142318242047455a40f381e61ebc0a29073046203e407e81010bda25d42438b291001317623680f096530c2473f44878962121a3d7c4b10bda38bc3d749bf82fe31723d7c4b1028a10dc28280f9017203cc3d7837d20e603f466389bf137125f6185863284631ebc0799073028a12c4118831d056a25f421b850501f202e421b837d01fa331c4df8b28890f1414243843a92fb41cc07e81010462200234ac5130b5a15f2118c4b10bda3564258814520fa141426f907301e61ebc21b837d198e420472480f902020bfc18f82bb056a260c4c3811f00d625cc4c7897f07c6080432e8cdb0d2a30ac118897c99b7047c02c86e9131e25ec12984bd0cd611b466d508181fa04044ba507d81e6040407e80f920e612c427c908120fa10ea840c1450bda12c407c8d59063e0ad405c80f901e641cc07e803109f242024dfc9bf0712270a841c395198d1ebe25881450f5e10dc282803101f241cc2f68e2f017203f407c9081815e024483fc9bf019e264a3d7c4b10bda41fc75384590f5d41fe0a29073020203f407c84b1085e141483ec48712e903ce8398145096217b428584370202051428380fd01f238bc4ba813b01e612244c583c5131141de077800b20ed2ade1208294900320047248ab68f5f313c02187aea0f704fc06350799eba25fa82fc033002e0d3482f5073828a12c401390730102142c22c803aa0ef004c1ad4fb3802a004c7d9507581962982839c1450962009c6198039074a142a6b6c0811ad941c6012853103211e8e15f8fae8efb1e8c0a7877ca0df01f409881668ed71dac0cd87a2a0db05e410c81a2a0d7322c012805d006941a60d48061018d02d601180b4a0cf0fc4198837a9157053c3bdc1490ef51e963d288ab02921dfa3d2c14f028e1e922c8c3e70b21419625584c7091d418e11081a8a0c30884749505f8066064a82ec0331e76416e0cf818aa0b312c42048eb88857129c053842a8da31b8436c86b50de20c1c36884f0a0af0fcc1e050558a32154a76cced90b2e15ea829c3bf091941462f184a9189533b615d8ceca09f00cc7f5504d825e021464e4c9582663252825c651034d391e1f18e46a0930204680c1411a01411e10c8066a08b023408d80d8830307440c0857aa087144c2be50418b2a16c281fc5950af940f62568e9ea07712bc69350398a32364a81bc5d90bae123c31882aca06b1284366503381ce40c615c82aca05f0ed42bd502d84820952815c0cb13a940a612082c504a9409e11c85b09b1f0adc6c7502587fa0eb2811c34f1c4140860a087371c5e0bf27cdc54d1f790b4e09282d29d2312bc7cd4df5856e3a42072c4af01c937062568dc0868f0e846fa401d803a0e241928527084a0d1a78dc5e51e3536ee2f38dba9573179455c501f893a192a7f1c4ab1fc502c60188c5b016140762fe8641044624ea80dc03d1fb9166e2cd869aa02b) (ReplayFast.packedGroup 6 0x165c66e85b701fa318c6f9861d0c0217bc2ea85d90bae02342c48225097219a42f486310626142c8108c4309b604ec24985771b7a0acc1ea835d86ba1abc39c863910ce22647d5888487ab187c311888486bb22cc44981ef1172234c2f3835c83df18e40f78a7b0e7d07be42c8e5f10f103f604685af0b26162425c80fd1aa207bc22d83d50c3e3d8431c8739116222fc2f384a506b90f56334882083df03f46a88443011a16bc2c985970b1216dc25c866909b6134c0a0813b08c612b420b8679092615dc33483d5119a234c25085830bca07bc30c85d9056622143118de3029e052444c82bd0f150f567b086390e721cf437a83d50942206a1eac61f0d6613bc1ea8c7d029e1e1c15e889487ab187c1ea46b391960f562f2835d8b061b320f7c225062622640e0c14f0d6613ba07ec5af0b2e16dc33480fd027626e467c81ef1d3207020f7c0fd027616bc2cb866907aa137207ec5af0b2e33742db833d011a164c2c484b90cd203f422d835d07aa137409f81410cd207bc4104323857a02ca0f7c443116207bc30c85ef064507be1128443116218540f783238c721ce436c8e87117503f633480fd09a507be2fb85f9116e231c4328e87181a09fc12286e1112e29ec44140fd92de16bc2cb8cdd0b6e37cc04686690daa03f42b98485064610dc4dc805b027e050460584371a4e19a42f48d59050608fc78f88a703de1e0c462889311020b1c53c496f8d9216da046c5b714fe1b242d7859719ba16dc2c98d33011a28dc53f8df3134e25bc1c389d1134610dc5db49a38b5e164c699808d134e25bc1c385b7146e268c30a8a18934716bc2c98d33011a268c5018141134e25bc1c38a250b6e337453f835d13ea150412985971be627443f785b719ba16bc2c9835d04fe09247d88bb6940733742d785970b6e164c699808d146e29fc03386691501269e4d185af0b2634cc0468a03070e269a501c9ad134716dc2d785931a66023451b8a7f0b2e3374334813f1502019a4b7c5af0b2e16dc2c98d33011a28dc53f866912de28a461f8141140525be50f85b70b5e164c699808d146e165c66e8a7f1be6292c4ea807107ae19a44b789fb0e1a270c09d89b919f2268c01880cb1321280e11d8a029503342c1ea84da94ff16bc2c98d33011a1e8c5904a37947601fc01c8027146e0e241c1838717fd28de51b8c010702304251bc37f070a300a046c08d0f4628f2501c9b9134600cc6c883569373116c26d49a386ae320c6c8496f8bd20d7421781948f47036c2db408d8b6e036c04646c980fe00fa279c38d1809036e03f803c811b16bc2cb8cdd0b6e37cc33485e9147628e44e7838d1456036c04684d308b6137409f89a3142a35647ff87a3019602cc4c3408d8cd216dc2d78cdd0b2e164c6f989cf07aa02344f9835d086e136c4c3813f08ff032c4d143d58b5e165c2db845b099233e40e083238ae6046a046c6690b6e16bc66e8597147237cc4e780db1f5a02320e0cfbf06ad02364dc80fd0ae615dc501816f023610dc26d89870282023407d81c11441046e6de835681fb124c79e846281b710cc2798a7d146e0f54269846d095e11fc1ab89b91b2234c408d8033009637bc1ac896f051e0c8c07e83b90d92036a53ec47d07250d767028d9114fa06ac006801506b929f62f486010c3206940bd800d1a7129ee35a8cd094ef306c6338c1682ff29fc0bf4a4388b232c251fc34f1b862c72118c2311d89288e2ec85dd0aa1285e5968541164d28465408b1901fe2afa503ce7f0b6d25ae2a08a3e82a329f40a8496792d6281c4b381d512d9281e0eb81d913b5281652c852714c927fe26d84ab0925276635e836686d70dac67e812692d725ac4ec81db13fd280600a8013049d071615b8a01038a3c42500c01701da3d124f5c513002607241268d931a6231441fa80ed078127961aa8ed09383072415b8df503ee26ee03c804c936b0b1c7758fd28947128c36649b38bda26c64118449106526ae42281850f6d26a60ae8504934b07246e8499b8bda266c22788229343143c543499b8bd220e2394c0270e51265e22a88ea8d8f1b1c2d74993881a16da4c7c60704fd262628c857c831f07240e7818e8cd316542d786690b6125d68318eb30b6125ce28c85a50af922be02381f8914f17b415f8d6690fb025400b48619b6e3ab23d7c00d1a511ea610f825d00051b5621984628d8f0fec7f346c5859617d42b2867d0ca632da340c33f094a160c2b48ec68cff04ec80c467d833640b233dca1113d119e62f684ad0c6519a62fd8d4118d1197625d8e648cab12ac25980f0890f00c421c42938596090414940f38a32229a05cc487017203ca328c093012e123a260c4b5087d12f62c98d7a890f04040794425915e21f4165886087bf0fac1bc43b7876e2df45e381ad17490ede1db81b3035e2e5a1dbcb7303622db2166c2e30c8909861a08e8a8463396c70e420188b6318a0dec1bd01fe03ec54441bd94f6040458f415182a2299a0ddc00f007105fe5368abd01fa2b2a0a8cac701fa2aea079ca8501f629da06bc381084a1e0205cc0ff163501ae0c2884e80371fb40c287a8803312c42f68c5f096217b4627814520e6006421b817f0962141407984df0bda006c018806b05fe18cc6ac897d056a02bc05c8011011641fc08d81510cf619c406b900714020a44509401b837a)))) (q (q (ReplayFast.packedGroup 6 0x2584538889114e202ec4b6c1b114b525a62bb8a6892c70e6c1ef494b80de22fe52b800912c11dc645a8a62817702ec529805b00c2258401a800d1172068a05dc771017625823b8c05b00c2068c00683da81771dc402d819f017629c401b8a5f036633cc52c477180b601843b881a48dcf0e6c622464984a2068a2c7c40519ed0f6e01a896084cb15343d741fd83fa082452f8a73010e0fbc67b403780fe084c0d280350c0e294c0048a5711d2009c530825d14c600dc5328a7114d60e340048a5700e201fc01e8927073e299c1eb8325117e1af41038a5d1c96221201bc00914ae35b41ed400994c2252c53389350b1e298c5388d090dce00dc52c8a05001a06cc0048a5f14d6084c71e85ad1afe06941328a7314de192475286371209252e49a8a7100fa2984684803d14b20e7c0d98a5f1c7a0c641328c6305190d8e1ce81bb186900de01b8a6d004e01f401c8c33073229ac1b18a66926b296c53888b31123224452f458f94c2087c12e8e4d0dcd086629c807314d6086452e821314be088453981fb1c061bac2c7806500c218d431b8a6f09b613f427c892794ae0f6e0678a6c80e7084c52f822114e607ec03983db156124760fd8213042a296c531816f04a606743368e3a91d3047408f8a5304de298a46bc09b1f85234e534906714cd23360a0863f0aee27fc26e48cb810201fc2db466180fe019a103c2070cc123261988c2e918f0cbc6ef48bf86ce376c29c854114e6296c3b88fbc91770dfc532802706fa00ea452ca590e0b06cc52f457180fe297c0d98a7082db0dcc02f8038811f0f8c4528a6e803f0c6453040098366258452f8a6106c629b401b8a651a0e296400f8571042e0c9445d83d712460c6474a812f02622954529808f06ca1aec00483c302da29a4360c57714b915c61b18a6d006e299419288bb14e6226429e8ddb14be1b046838705140a15c43058cdf14c10d8e03e836307fa110c45f83a9007922fe01386e6880301cc20048bb870a0dfc4b08a6d006e299245cc26314c122de66180388d23082434848b584ba2982459c1b114e122961eb904914d52266101807307ae06c40d9896114c2296c52c8d091936295c531811f0cce1aac6bb489794e222460d78d0714b121de227845511d102e605c8e08884b109444882c510ed217621282c9058e217233dc2b70cf522563a080a70f61224e2578fc8911737a4579488591062bec1e38a6a91070f2c433c3c314d1218e11c87870bd208e41468867047224d44cd894d006e35b434188629103164c2d7487987f23e6c2a6801506f5219e11c8787028a08ec11c88670c5a17a4146803d129a32c44d9486790ce35b43418c9310c7218c49383cb1295219e2f4828c89d70f5c275838508012196007837490c717a41468946816f00c405b48598bd23bb2410cc450af5206e1fc85ae8f5f0fe41bd478b86ae254a3c3c5e9051a24723c2c0db12411cf62ff87238b264152370ca1f0dab27bc0d789dc8d673acc83680f28cf7314409c82aa8a4f140413e44f592e225b40d8896889df3b0450f40758cd217a4028807509ea03f2222c9c913a90f56053876286bb3dcc0c643239ada02320f4cb0316a62d0a0dec1af138d01d6028807518c619a427c80fc81af25fc06b899082a3027c07740d7836225ea046c67b09de111427789da80eb023402883ed0cd2175c2ec85d50bfe180407e81ef1a66103c27e84f91b0e04fc0a0813b0992035c2c082b307260f04009800f1bfe01d40878039037a05440bf80391f42258c738835c81af014433480fd09f218742ea81ef081e035c1898e80837b0f547ee40d780a217540f7866901fa07a42ff8d87027604fc27c84fd081e34cc04685b10aee0c8c08780d7030636440de901b07ab1e342268782837b05fc0a8835707aa034405381bd019a0e04581852711690f5655780cf1592295c1e38ac481af014433480fd0baa07bc6c3813b064613f40f4810f0b62162427c813f0bfe34cc3008631011a17a406b8c571c5e0f5206bcd9106ae035c5838acf01962cea06bc0d7019e034455941e99bfe07a400681d105723aa206bc10f166e2ce455f8a1101ad10e6445886f058a2292191c08d00a219a407e84f90c3a0c8c735408d80a219a4359843901191ace1f68c6304023dbc4dc443980a219a407e845b0cd2014407e85d503de361c26486010bae18c42f4843909ae15ec3598e2f189e3efc3d78fc08d670a0c30e44ef8cf606cc0d789ec888b06c44eb43d58fd620ec3ab8809028e1c8a0f7d00f0b3216c207ec3ed1ede136a028c6690b6e16bc66e859701fa318c30e85d71be601440f7808d0c62142c62184db00b604ec2498f2b1b2207ac11f408d8bd2023431941ef8bd20c4c6ac808d8cf212c462140518b5e165c66e85b701fa318c6f986010bb21874046866909de07bc6308239061a08f409f813b0cfe00f41ea8c43207602cc02888c506ba1e142228fdc87ab3ebc0598051118a1e0c1aeca7911020b2c43141ef8bd213bc31985b719ba16bc2c980fd0c3a318c2eb81950c0217bc2ec808d1a66165c2c48225097219a439b835d09563ebc26e813b0cfe224c0f788d710ce22143c588c9058a035450b8b2e86bb17a4277863301fa318c30085ef0baa176404685af0b2e16242db8225097219a462184db08fa19fc2c083d51bde36441ae44ef8b5e) (q (ReplayFast.packedGroup 6 0xf8405e406980b2297c02a8a530256001c52a8057011602ec10b809d0cd601a4128825314ae298c188808305e6038c0b0406980b2297c10b809d00aa294c0958057011619ac83a825104a625842d08a6280b30154529812b00e6299c02b800b129625840048a570cce033c3618a6d112200ea003c059000e29cc05d8217013a082c0038a7300aa294c091807314ce015c1e983f507de199c5348a6b0d8601a202cc00714e60154529812300e6299c02b8a5f129605ac33386c300b20fd41f78a6914d601a6193857506c9016652f894b00aa294c091805702d6199c376805914b6023c530825314c60944034800714e6034c009800b017605bc537812701ba01545298123002618d4261846d08e60f04534412780aa294c05d80d3000e29cc52f8069011e094402c8a5b04a6298c530816f14de252c091805702d6199c376865f0ce2022c0938635098611cc4b4412781760bf42bb828f024d05be009800b0c7e1cdc17e830904960814158416b80aa294c02c8a5b011e094c531825114be01a40038a7301a601cc5338013001602ec1f183dd14de29a431f857701bb0bf41258e9a811f297c034807314ce0374531816b011e25820b5ca5f12960b4a06ec0691296016452d805514a61c340398a67017608aa034c94b000e29cc02c8a5b00aa294c091807314ce022c05d8065044608745318a5d04a60a440b782d301ba0f8c2368a6f0b561372003c05914b605ac003807314ce016452d854300aa294c108891d14b9001e0398a6700b2296c2a1805514a6022c05d84bf000e01a445f894b031e019c5358a5f04a60fb41f48a6314c229bc534830d1a460daa003c05914b6001c0b5c8b314bd001e02a8a5300b2296c0038a6104a6298c0398a6707ca048c02b8cb30dd612fc2a180bb1ce9001e0398a6707ca0154529812300ae199c3618cb30c9a016452d8543033a22cc003816b14be0d9c52c837d1876258225fc07314ce0f9402c8a5b0a860154529812300ae022c128839f8cd6063e0398a6700aa294c04580bb00d222fc0338a6b07da0fa453786bf14d101660088059031e252c7478a5e831f01641cf8011031e0b4a1cfc07314ce02ec1e983e507ae29cc535822103fb07f403340598022016410f88b50345016602c8a7085a7015452981230116099602b866a80b3298c069807314ce015405d839f04420164115c3d307ae0994033405980aa01cc069839f044202742a3853914a6048c53380570116004c00580110176248c659866700b21a9c3618c49045602f453783fb00ce09941c38367064e29a4169863509ba107c7d481a285a70b4c360439f907a288c2a885db014505b604f80a103f501ce4b0839f0a7212fc128805514a600440048a57023a153c531825314b605b40d1839d00e629aa2a7c16d073e02ec1b888cb14e2019c10a821f12da297a0b6c013001605b21cfc05500260e7c1bb44bf80aa294c02b808b097e0f4c1fb83eb14de29ac09588bf0cd512fe009837300aa0e7e529896100120e7c49343e18cda2c8a1edc2130457004432441ff8cd6063e12881a682df19d4353868f02de094c66c822b1a39015602a800b00ba0f6a0a5c53920cd01560a5805f00aa298c4b08d5314c1015604c8a5500ae049402a809d02960f4c1fc83fb07ea199c5338a6f14d21b2c594414b83fe296c53880d9817606c41058a5e813b02ec03488bf00ce0fbc53540558132295409281ff14b6015c04580bb14e6027403488bf00ce29ac1f583ed14ce29bc2a1863700aa1c1c2c84055917e29ac1f68a6f07d229a4239805519321ba406c84bf01f2137c0a58c4d14ad0276539854f0132295402b812503fe296c1f08cb30dd60274537818f0a7e29c20c7c63700ae164204ec3e1002634d45338a6120f607fc52d85430132295402b81251966193404e809b0016248c1288267164606742f08a5d02d622cc52c8a5f0a26063c6f743e187ca0f84469454f8176153c30380c68a9f027404d89230a3217820ffc8b90b5107ee2a4854f0bc1015e0fd801103fe015c0d1426594d607f6040896080af19dc539826514ce07fc02b808b0176248c12882490ee214e42d285a7054e29c404e841f14a6137453780bd0d7e19bc53486c30aee0da452e838703fa29aa3b8c1ff03f600440d2467783fe07ec00881a3041e2334531426583fe19dc3b881ff0026083c1328a72919b22d40ff467783fe07ec2d4c0110345049e0938a688aeb22ec4b043b9834a0a9e2a38d78840b18fc466841f09b907fe52d81ff14be02ec0fd8205041719844b0420594b6081452e81ff14be082c531820d14e607ec05d89230b520a9c17e8c9505f2092452b830d0aea3f1c138907514a50a9e1068a7307ea29a41fc8a67064e0fec537820514ba082c531805701160a3c1538a5508e6049c33b86cb077116a610685a914e507f60fe820514b5269e32085d50af5268e53389a30a7a29c24d1ca67064a0f5c1be870f86ce1af4369870e803f2994533832507ae0df445f80bb07e6268c539801f14ae409403f866119ee33ec10a8a5b14ba298c2a1811f13b2081a00fc3fd0176002404183ab09f6007c0b349a387e60ff405d82170cc20eb24cdc3f9017625fe10b86608b43088c05d807f061a168417d4971842e32aa4b7c081007922fe03888be91230df41d28a7119d6299205dc0bb14b6) (ReplayFast.packedGroup 6 0x1b0e15d8fde8d8315d446146bf895e1cba35ec329066610fa353c57b0b020fe475f41dd89120772347c02f18e51a0605780b30062370233bc2b9057e401a33ac02d06560d6a168c20f05a1199609686370cc919c6202859d06e23c2210fc21f03510a7614e8cd48cdf12841a2844710c113567e98cc509a919b620985db1eb6109a335c1a51c0a3cc2333d0830aa9193611e89928c9708e41f08fde8c9317fc5e28e5315160884645463f876634941d8443d86a210f223bc4b3057a37340ce4429882a10a423b80a51ef917062528f188b57178c62545a9896626a22d2c44b1ead16861f780688b2317b46e444cf88961a020c7c2bb031d093e127806709a20b32127c4cf1aa9026e04d824e8b1f119420484668947161c251457588ae113c45845718d8e16da2a7cd851519059e04181668a83116c30e451b8a1e0862275c5f509c7178c66044dd8a1a16ec708857c89870b1c65f8d9d0e6a1c8427184c289ab11546ce44c38d6a3f4a25fc0730aa5100625a8119021e0ae40e143e398c2007a1f0c18d19ca064217ccd150b0102261fd8223028218fc1f083e305f20af408c8093187e10042f68c61097e361c05a8088897f0fec111863f07c205041f182f9057a04642008f8318c217b40498ca901ce0bf412e80b50cb60232200c3e118be0be611181410c7e0f841f183fb05f2039c26e43e3822a02a44d743e1895e12cc71c42478bba09241238f6487bb01040eb8a9487b7358c1b943d7868a205a1e7c75f014e20aa170c59505c1044e08a802902250ee6017802b022d0e7e32585c10a510dae15b81c913d6350c37e4369857619e21b3c0290e610d963d2816516a10d8e7da885e866312ec37743278b0e160c3ee432587ea1962188c4c9112507de0e482b703ed0bce7fb8d90837b0bcc0de89c513ce13a44f141bd837a06bc4fc84e913e90bce52589d509d2293a169c83f0f6a3ad44204291897a03cc61c8e4a84cb164c81c4253847216da115c5991a7908661a28e8a841717046144209857e044a103c013001e02ba102c1fd089e115446d41ff908e265a0fec8ff0892237a0eec13b09a906ce7de857c833b0af46d4418f84720c6a0b7c2bd056a03ba0b5c6011c9209e2095c99f1395049e2c383ce8247161c02184a903b904762ea8da281930ae406440dd839e387c6a840d9a0da30e42aa40c99b4a3a4433f8f4a817b30cc68385b68177050426d40a183921602047c2b9011717b46b340738bba175413b4069844637da02bc0b31815015662f823e803f0af418f400982e2231a003c9610176007c5398009000e015452f82170b3a019a02ac007003e29cc53880bb00aa29ac1f7806880ab001c004853900e6299c00f8a7314e202ec1eb838700aa088403383f500ae29a4369832713b1001e004801f14e629c4003892300ba01fc0408a5f14d6023c52d854b036629645308025191605c412d8017054e231c19b808a811f0284538400994e2023c52d80090143017402f80d8801301cc5338a71011e296c2a0801f14e6002452b80bb00aa297c01b821700b229ac0338a6907ae0e1c1fd83270e1e29ba04ec0270069023e00f8a7304423ef4700800d14b215c401a40739196007c539899b14be0fe453880bb00d3019c110896c803f29c4003801f0a7214fc29e8a5b14ce01a4535807314b200940b8801706520cc4045c86714c901ce2b88a71003e14e429e8a6700d229ac29f8a5b017601cc1cc8a6511060fc467b870480e700e46ec886480d302041b1401f926a022c039806914ce0f94538801f14d630cc5328383064a0d9c36180810012295c05d8e0714ba082404788e90cce252c2c78a5e811f29c47598eab1149022e0348a6707ca29c400f8a6b186629941c1832506ce1af42c4800914ae001c05d8555011600940b880170a361544064860714a632e48368c8d023a297c52e8a631296081a045c58900d21554538801f14d601cc04080bb0b1e2292039c01f12de29aa00fc06914ce29c444c8a5f01b601cc536806914ce29c444c8a5f0012295c1d28a65134629bc00f886680e701a45338a71070e22fc1f2800914ae13ac36986bd06d101a62c4806907d616ba034ca71000e01a452f81b10366296c52c802502e2005c194833520e101a605d807f19ee225c52d405987ea25fa02bc00914ae0f5c1fd8a6f117613a42004037810e25c2003c01300e6299c0038a55006e0f4c1f183dd14de01a45344037801600dc52f8c5312c100de01b80559166296a01bc03700ae084c52f894b00aa294c10f8a630252086202bc0370426297c4a5805514a6087c531812900ae022c00881fe806f01640478a73006e2582047c00714aa028404f801112460ee201bc07314ce015400881a314e200dc44c8a5e80d312241e0405980b229bc05d8a6b07da07f202cc01100b2296c034821f0c92016452d8069043e0154529812b00ae022c3358011013901a602c8a5b0022298c034808f1296297c109809d831e14e40d2408f94c6022c02a8a5300d204ac132406980b2296c1ed8a5f1296094402a8a53025600440d382190345016602a8a5300b2094c04e8a6280b3016452f807314ce01a45398543011e0154529812b00ae022c1cf409d80b2297c0398a6700d229cc2a1808f097202ec1288a61061a0bec2fd828a811f0154529808b0422085452e8a6304a6))) (q (q (ReplayFast.packedGroup 6 0x9b6202840d00cd01c634786070c1629c403884050b3a0dc4534855108ca151a038c071097229c434786070c160ecc102846507b2177412d82690d36136c02d813506023e7412d8b5104da2c5c1b78a090256032c0118aea86031a6c2a485510b1216b472c830114e515261ce8a1a87b329c43058465040a0ecc038868f07b2151c146894d0a92166c05d45498c0e235a1ecca710c160ecc0d080710d1e181c206830700ce04fc66b43b38c0e1c8a1afc69b09b604fc7ca430781760504177806680e329c434786070c16119403884050b3a0dc453485470aa101c64648e2d14f629c43058465040a1a3c3038539051a1c4439086b50b261c8c5f9835f04d22f641078bd917de2fa41ec85b517e63f2c112866514e601c4183435f929a181c1d9887907523bf4197835e8767181c4a68547033e15442da836f150209bc6fc8b1716a2032c575809510ce3ec41d945478a92151c1d88efd18a616d2174c2e705d12326538860b08ca0814303828d0a32164c25e85511192286a1b2cfcb06c92a067168fcb14dd0ba6174806694e3164c5384a7f875a3ec46054a7b8be229ba539c56b115929c673e868e94df15ac4824a6d890e343a535c4db0276124a46bc28d04f204fc46b48b183e222c40fa481d90c63ffa347c56b0ade2072243c487087513b62f88499097613b221fc68f087d29a62ce83710aa9299e1f583da94cb091416a8edf0d25298e3118f1a94c312d42ef8a0906a2366a52fc0ab0d1d100e255850b0a0a13242014919815a2462262c4c5077a123252ece4904fd296e1758922852b0b2c7f084bb01aa0a5439c4a598ad6138a52bc28908ed2956283858f0a091c261658c21194a1c2425c8a55156d18f625d863c94ab034c81e4a53a0da3c9a2d4c15d003d11de0ae84770b51169e2d38e4107e235ea521c5e5150d27262c28f14933717f42ca8d8b0bf605042ca8d8b1336086c4e449978b2a362c34685d90baa265c15648cf8aca233a4dfc5950b5d056e161815a8d03362c32089bf1335040e25884171b72419426381028ca319443404a37953e2fb41e2c3cb17c50f0e51b8a43078a0f0c54c4a4397ba0f2c54d4a37953a2f941e38bde944b3fcc07b8a23899a19120e5c1cb022d285e07b80a8942300b41ad4a0194020f6a502cced186e094a16dc4c705b507762ca8d93039217742ea8d4f18a207743204a039a2a364a4ffc21b1b1527d62ca902693c70af425789e30c6527b62ca868d0c82175c2ea8605091e375481f49e3898e17442e683111b29276e2ca84c7133e26a434685d70c0a40fc6ea90648cdf35cc24845bd894a0d1433785bb0b7a384c74549d98b423ab24ebc5191fad27267f78d871dd126fe10d8181139226fa4cdcd4f133640fa4e9c5952082274c2d749a78b2a16bc82089a70af635042ea8d8a93a7181400289cb9a8219024e4c5d71f9a12146aa48d5856e23524e2c5dd048a1cdc2be405380a6386c015853693730ae472a49af9176414c00b49a98956131c2ed85d5091a15cc4cf49a38a2640fa4cfc4c70c81249602189249337147c82b499783ba15ea16dcf410bae0b6c32382b51d7612ac2bb848c932731d427841cb839604624bfc897039202842bf85dd0cf600da4b8c19f1f1d235e46b80c292db160c48a4969857a328a4b0cb3316f613a45bc494b895618ca49ac4ad1b69249e222810109e9248e15c8e6c923b11b41e049158c42407a337c5830cdd10a624d842891ff119c5f048e989623ae246fc4b11485236e2ef88bb039e0ac2018c0311ecd23566d58db091a3234448a856d11a923462b3856111a1234e2ee85d90bbe155c7ba8a22919b15ec2c0821d008919f625a84408ca7145c0b88532858b0b1433e86531081232e1758d8a8faf1f443eb48c79e9220ca0eac1d5151d230e32082fc89e70e0c27948a3980630241bf8c109137226c4514485890a0fcc7e648bf8bc222ee20f841d002d1dbe2ed876e9173009401a805d1c0202f40b888b90a8e41c245cc8bb20d6009401a805d1172380245dc025006a017470080bd02e2152483848b982e23a940c84097812e2a3245bc50b026a140a45accb108123e5a459c0a107ea364a458c02b0321229620785b2913314840e3857c912f0adc448c1c903e91d9607682a5883e028a0a8c139054a0542398c7650e621de2441c2b5055521f65bb81af1731219e011887c90cb06143df4781895212943c041d7800e2b7c0eb8ae090c3123c2ed857c90bf28247e84847821e04642578ff28eff1dfc1dd8e1e8ff307248214735894a0d14783821882c3017c03181608b93157c28782608817188431187f8852b1a7c37182950b92102a34ec2c50d3a1cd2420c5f30aca183a41fc2c706091e262b28788902f0fd41e04305860a331465b477f8efe14c21eac3d5105d1dfe6cc81890a6d1d9e1dd8f648ecb1cc43b2400181fe0002398c7310efe0b2c3b347b58ec2029c4164771a022200a3b7c0a31d391cd61628ab68e630b1c162876e8e5f05347e9470f984237ea386c14d13691c16422875d029a203a0d5cc150356088482145c18a2614cc6de8dbe8b43160c2e042d1810a1682096c12d05a113560a784d48dfb0af479f4125857a3b52000c12500010a76185829c8ddf01fc45b4673847219ca376c07b1b011ba615c8d888da712d477b46cb819a274a363c5f11e59) (ReplayFast.packedGroup 6 0x2c637823b006a182c2048253051a09cc059804d1cfa004c13b87af075a0cf443384430d8e3374335858907f6058428384ab05ba308c6ce82c30e2e09d436c80990172400c3aa427780e2067c0958c6f027a08ec20482530efe39f41238a3f0bd6182c7108607151619c41cc8133017e0a3413b806904e6015a16ec2dd0aca243430888f685bb15943d3413d80e2067c095840919ba31bc51f813d047e31947ff807f068e144c6c88fbf1b0a419c16e8d65018629fa1a3c409110104f6038819f025639f4204864d0b2e337403381571b223efc64283c109561702095c19f00e2182c0aa8415096201b421f8a090b3e0eec60c812b04a616dc2d7823b051a1a9c2c88ddd1f7a04f2095c071033e10542cf84b1087e182c20787110bd601b42038c4f077630640d28039002e365c1468591027a16c46c88d510456018405f82751b7e3bc40348bbb068e04aa09eccf903d604f42994711896210fc1dd8c1900da28246ee46a78962018c1fd8ef88b3f067c038859f0b5e162466e85b7082a12c43538c650a0e142c25c84431cb23e92353c5af0b6e12c42f586a707f61b3e18b85068d4f16dc11e8cdd00da12c40338fbf02ae0f042e0c4c90a0d10fe0058355087e22f22cfc19f0c1601c40aa83fd082a12c42cf8fa50c3e170419e85371b0a10fa2e0c5e30ade1e2436787ce887f01b42f585310bb6175421f459f80da181c7108a8b0a22417220ac60b00e205540cf859f0e223e947aa86a70be217042db8a7b03d61dbc19e8e67095610523b7cd5100e117060cf859f0c1601c40aa87111f4a3d543c083bb0bd6103c6c881891a42198c6a88c5b1fd625fc2e08e7f1d861dba20acec308291dbe1468a1a827b01cc09e876e8f0301c42f582bb031e113c4638a048e2301c47108511119e0ca42c98ea48b3f01c42cf80710a26233a353c56f0f0119f620784071ab9167e00a800f03163e9a1b6c7111b3a3cb216ec63f0762017c33e41b39c0e06ca0cfc19f00e217ac1b68a7b05ba0d3c6d1806d0bb6175452f84c085bb29ec1b6859f0c1601c40cf83b308ca0b7414686a70776350c7a68a691bde2e840d88bc28d4f354419e86a685bb35441a585130bd6193415e81ef0c66219c25782dd080a09b432c815319da3efa433c9171f391a9e36383b30d4e1c4438b86d910ce20bc21385c3143a3cba433c3b30d4e1d2650e8cbe8d4f128425288ea86db067c038836d0a2f0d3c6a8436d8b3e182c0cf851700be10142328f9d06da245a28bc59f0c16067c23286a70c9a29ec69085170e92409c12982390576346461e831e8e9339243058465076602cc3c78d85018604c40bf85650e9232fc3d345178b3e182c23286a714f601c40cf864d1a4202cc1238517204e094c11c82bb0efe0eec43382dd03ea0c7c13f821d1d9a20f228bc59f0c1611943538a7b00e2067c1d98c850a2e175429880bd016615941e7898c8d4f0ecc30586a694f7364403841a5834a3ef47994517848e145c13c82dd14e70c342db4a7183be33e469880e90cb129a60d28fbd0e59288e02e804c91d715944754a1d8b0e1eca20aca1d082a20c250ecd9f084d167e038819f1c42181c54583992046182c2cf828d08ca081450d459f80e2067c1808e2106a62a2c67080f28343181c2cf81a10aa50e661cc88b91ca524662238832922f1ebc2d748e9828e1df246ec14d17cd1d262c3874891af161c6dd48cf8a6234ec29948c1885e17820cfc19f0ade159446048c99a4207d243cc319189a09f42db45178a2e14c40198a0910f209fa28bc5dd0a2d231e161830d18da308a3b7c5dd0edd22f629b853306aa366213dc5dd04f521e63298fbd204e062a28bc51704fe219e7de8e050b611dbe2ea82788d4f0a340598aeb0aca0f3a13dcf730a65063e6e7902704a60b440c7427984f61a9c13c472384260652353c65303d9067e03886071c422a2c2888033033e182c0388e21151622f423480330c0e0d64196803b0652394c6ee825b1435067e0368f3b033e0d92178c60505e2288a34dc44f11b91a3e2c190348cfb419c353466591d215c446f464b844a31ba2d3c22b0b5d0bae17586051b1515461f785ad081a3b3418f45498016013a2a3c5870f7110f62b5843c80e301c425fc56b097d14562cb8c60897f1594480443d8aca245a1ecc153057a12bc0708370876715940ff439b8ad615bc4674181830215fa1cac93520ee40f21b8cd57015101c6038860711020dc412282d50d2637441cd840f080e0e521cdc371110201c4303839b1ede169c2c98c610b610e6e6e8869305aa09143038405081a0e5652e904701d60a421b8c0710c0e03cc2c98723204e30aa1b7c05b00be13621afc05b1ebd0c1e15d864a8603164c81342778c0e09da16ec2df05ba09b213bc27704f2068405f806684df145465f42698bda105c2f040718b2601c2099ccf90b6d01c6305828d0d1e01c409985af0c0e1024202840d060e1a6c1af84d309b6067c20b84ad027e3b4c13c855104920dbc1cd8487002d04ce2d783010d1e01c4305828d1c5a0ecc134826f0342181c204826d026604e481e83710aa20e541d388c714390e561ca8cbd02550e562ed843d0edd0dc61ce839b02550d962f68c191f510c062d786071c7e38b4305868f08120a34180819f00e20dbc1cd839506e23d1c1b24371923219f2180c607097d)) (q (ReplayFast.packedGroup 6 0x10a425c84091d6d10a637186d90df639bc47b842905a5149606d86e08a13182c6c8828911e2119c3ac84090b7a10f428a85b70a12110c2d18cbf0a4a151a284c15700c622dc28486310282242a2dec60b1b220a2405985bd1d662df45768ba50036066c1e7490b863a055c63045bd92ea0eda233c60b1b220a242de846691e302cc1cd8b7d15da238e71a81851129168e21e85a31b391b1e65b883a8b7b10242de8515881216dc28a8e7c8b471c5c36c856b0aca23c4743890a8ab3238c7a9860d0e2e1bec36c8a5f0b4615646db882a8b47168c3634a5f8c1a1c5c36c89171d0e0c9a45ac2bf116904ae7f5812a94bb091452e82ac94af16248174a539e4616aa523c5130b020c948214537865214da50bc0651901228e6e886931c0e228a4fcc4970b5515263058154839712d400580ad039502a62a480a886e3057425982bd06e1228e76582748153057425980a9142d1dd642f8cec8edb0ef42bd46979e9e138a348c07f03f1035641880d50ead170e0af822a8b47170c21388a28653270401681f684ab381c7b14199996e1c542f8861f04aa138c4fc81990b0e1f020ccc2cb0331095619487750eda1c242d14199996e1c5434b87170d3e0bdc73783e70be21b14120829304aa06642c3869093f3161c3e2487f8dc2314c1db446788ce1b0443f49e793ce06bc4fc48f791ee291c47a40d98b2603cc06c84bc8fb3161c2c187d8948f3ad43ea48a5914a019a522c6831a0e07d21b0c3611c8a15fa323c3ef07da191a33dc67b01e126a602e8233043607c20a8c41713520542399c733018e04c46764a3f8ca6069a0bec1a720da05f481f4a318b2a353c2bd85d5132527fe0438410911b0b94077487f87362fc23bbc77710fe0534446499393fe264a152c0e9054928867cf863e93fb088c4e949a18baa175c4d089d2932716544fe8d8a86770cec00b481f934e1a044c985d5207d11ae235881f1fb928761a88934940b15f42bf851f07810eae4e0802903ed0d9e6a4836700be0eaa4fecd4b0c811086197842091cb239415649f3845615f219dc8bb067525c62c1897093a73bc45dd848e9343088c10d857c8e8f053c3a3452b8b7614aa2a2c50f0a89264e2ca90410b5e401c00a8c308d0316543404747828e1d1a4c6c22518d925fe0a7899292e3161c3f1496b8bca2682188c31100cd0bee15582fb055604e415848fd91fa2642493cdf111e70f7c2d740a381d2028a473c8f3067e239a48cc8bb091d107607384af083a0efc24946d780ca3bd229ec70f0dad10e629f853d174d0d8e21c836305963ed443d48e78ac615a447848a38c3e188447344f389e62fe448c8c01070a2ff2279c4f31145245e2c1891689e713cc5ff838717f524661c58381180d0cee1df833a91e70d0419f88f2922f161c3e947798ef2010c3e3491381721cc2295c5e50a550eae1bd83aa911f188c44748fb91f62422486c43701610e462398a448637243418d838f072228ba000cbd516622ef45fb8aff00022ab2445c92701ad2216442888b15e1243618d8a350716292a423c847063d0c6e5188a47071a2932168c5b106420b4418d48fda05626b247cc593097a294c07948ef8b26275a475c4a91e352396724827491c312c462744f589ea27cc29e89fc91a72ebc5d6837f1765234668a857c8a9b15346f844f58a7e25aa00cc445003213d21ccc399143d195e0328656916b12bc7334441896211042049059116a22dc612475989521d623bac4a90ee9233e2c185aa8de711445f386f318391ebe3d78612873f183c38b87190df60e7a464c62309c5231625084e2915f33e445780668eb312743ac41518c0605442f048c1891204ec64b48bd82921f2a3adc03d004238a47bc466b830a1eb22f9c2dd09c517060a3875a8b7b12ac2e0451d888e16f21cdc39b11a10b162f982c4841716e410541518bb2054224cc51d12e105ae140816a873f17941cf41278952049a198c49906611896109866a8417189410543dd844a0f723adc14f0eb51e363cb84470f1905462ef815120c9221e462844b11c121d6221850b040902a60ae84b3181e024c054487385961fda434c45914ad217622a88fc901b0ae408c43d980b60f623e7c4a510550ca625483288f5f21ac22388688aa71554666855321063e623d3c8f911f91e7e23288668f2317d42f988728f132464477442590ba10922e9c5d311a51e06252849d11c91dbe25288868edb12943b6459f8be6167a227c44f11ed199620486648edb12a43c8476591ee111c489424d849a1d923aac4a1094a209a392c4a511e91c46144831a8d8f32fc43a466780ba016c02f815905fa0f8a2e0c1570b81184625284a90ea9168e254876c8b3f17d443641f1919207c203bc07703e916762ce85b48a5f1c9c6108ec50592139c3924151898e0544322443f8712288220ac07b03e90e667e28a1886cb3dbc17e4329893a1e7a184c5f10c750bbe33385ae809b274c02642dd8942203213cc5eb0a5e230213bc5f3106d067e015802f023105862888e5306523cea002c2ef0b460012038c34d00e104f62598c5e825722ec2464099861218ca038c51106aa0d92026c071033e04ac73e813d0efe004c13b87af001631bc11d840904a6091c51f85eb0c1600d414683ad04e602cc0268133017e364413c8a71107901360cf8071025628fc09e85eb0efe) (ReplayFast.packedGroup 6 0xa660e78f108487197452b8474845f055c2e1422988b20f220cccdcb0e1e1be20a8c56b0b06006c0c1819d09523c8c308819902a21d8a0dfc5951cf905462f6801b030632b40ce875f02a21d620ccc01b0306160c65b87170df614b41a0833d0c6a2ae40cc87530a4a3c8a081c3b50372160200dcd91003620d206ac61f111d006e06a801b05d6006c06a8245020618442548583009a1d8c7918759196e105c38b86fb037e38cc29485150a1a181c13441bf867a0d0458e87528207006c02685830729035629781d30a8e006c0268d91037e0354081861081ab006c02685470a5e074c0df85830bc60e7c19e834510461fdc31184e30c56184c2df86a30886370413b89730372035414c41bf8b0615640cc8395092e12a43ac8763082e32dc163883f0e2e1c8473782f70d3e1ad425c83e702423344247822f0452034c32f90171b661a2c12181be872b16ac41d41039e461d6417885910206131c22c83948a5f006c026804105821684302852f0b0618440ce839f030a0d143d845a18b0606642f685a10ec62194254819c8b43160c2d584970c6506662c186110b5606641cf45598e9e4144401454780822022297c5ed0cf21a02194c46d1871006e020801b06523c8c4ed87588653006c254852f0ad618443ac874d0ec632dc16487150e421c2435a874f1dae0ca43a0401b8b0615ac1cf8345033a0104305828500362544275401b9b22006c3f483290fca188c34b452f808214bc25487508a5f14bc2fa85830ad601040ce839f09c606141a286230f5a201c19487f28a5f01043f3452b83723dc21cfc5e3073e16ec2dc8a868a4b11646e087588437018410d89f28a2b12a43af4509823a185a278c61f0a5d13b602f86a6898b0bfc47442a3854627121bec37d113510f625686511b710e5681e8e3707290f66391827e86430af40ac82890641010602082e5934e41042ca8239046a08f42d78c9d05ca190c34685d90b9a34442688c55103d0c4625984c506210f463c084e2865307244e083290756002c007893505de177433d8db085df028445983c083ff0c0421e4199868a20ba020c83b07b215ac02041258cba3c2c276404183320f640ff88a704720bbc3618041024a0f442d8822b02a60b7c00f43d18b061d5465b87170d6e182c19382c305ee16242d983fd0b420f42177c67304720aec17785a90586086c16f8e6f115e12e42038eb683ff13c421481fe88cf08e463744298bda23821eccd9110690bbe0ae860b1fb50676105852b09c5066641d82ef033206741ec842918fe013465b87170c3e1422214c2ef0bda12c462f8199033a0bbc1ec804d196e1c5c37d861f11d638647c3833d0b7a1d4a1ecc04d196e1c6430f85e30b060f6456187b687b317b42588c5f0b06013421442ef8332067417783d9009a32dc38b87550c3e3c6a1ecc2ef009a32dc38b86fb0b0a06142928eb50c3e3c6c1a387ce85df013428a419d9b22067442842d3988a23ba0cec1991b221ee41698c7f03390b4e6c881990f7201342f8861f0b0e3c84271419d809a36442a341999b2206740cc8a6f05a615ac177858710ba21142508cbe85df0d1c47c42d38be2187c47c859301e6220406c834720da16c41778ccd07b237043c787d90fae3cba0cccd91033a0b4c23381990bda178c2d1886504161efc42585590e2e128c250876314c612d471788028b4736440ce82d308ce17c40cc85830ab7187c46288328a133c8c78d419990a217c430f81990b0e231442241998ab617b40cc84b50a11156e3ef8cb70e320ad42f686330a3212f42c980f3095a0ed461c906d0fba1b942ad446785a6364423388510a3b20bc28e884a88cf36441698755119e1d5423342d385a6182c2d1886505122df22d1c2d31b2221422acc95b0c1d149637d85590a590b4e2928c7f0b4632dc38b86fb0c3e364430582d3030a386419e82891e361d6420b8935163a38a44ee45bd88b237043ac8f1a85a712c42f682d28b4731fc6c887b90b0610a2292cd91196e1c5c37d85250a8e38642d0c345104515667c383d68a8f161c2d584a5105114963dc85158b0611da25fc3450a5911de6ba85aa83ff160c30885aa833b06746c884be833b36440ce897110a221946568854833b06740ff85ed1b2211dc2c189f918be13c223bc5ed08ee142662f82d289e3160c5294477892e119e2a385aa833b36440ce860b051221444328b7c8883010c3b144298b5612a43a043c99b8211020cec1ff079236443058583051206745be90511d2d0f2625885ed1b22182c144819d05a738bc0cc419d90d206744b480db043e1b820ffcd91097e10a47a98d9105a61f646f588770792372c0ff43c9935606143e84327857a1c42169cd910852119c305832707923d4c30687170df61d54309862105a50f266098289129d0c9e7a9860d0e3e1bd46c8842908ce18a44b88583064e11dc0a2815902a608ac2d983fd09e22112193c58312e2119c1ec8559064e21141e484ec87b308f41ec8c1318c208ac2e7876c88ef0af400f88c70641119e3c78467087a0ecc3ec8cbe88cf1e3c7a984670fb237ac43b85ab0eca21946e544678f1e3d4c30687170fb23b2437d88f70b422142214cf531b22182c23382890a120574259819d12d23acc214839b0a2a10240a08506885306744b482c308ee110c259815d057a364430687170a4a))))) (q (q (q (ReplayFast.packedGroup 6 0x141429780171ada410c0b881870b5a006416040019aa2364401983e90cb204d428983371b4610340d5804f0002025482781ff0e06175c2898247014609b4807809a814702fc051409b881a026c41e80bf045616c204dc40d0a2635446c8803301d209b411589f30e5a338204ac135066e35446c883e90cb210340d5804f0a2600042eb817313e6224c1d18171208616b404a8d911aa2144c6d18011016e05cc82185ad02e20e841d180d6812b099c27740019aa2364401985eb0a26091c2068da30742318c2f088bf083e122c0b88173030e39e482189f30b5a04c432d8205021e00040bf804d03ae1d2a027cd510656013c04a8d511b2200cc28981750496026a0bac5eb1eda178204dc1750135025619b8d510742013c6318d91026a0fa432c840d0356144c6d183a3006617ac04a8469209e22ec45f824d03fa123c2978d910c62410c2d681f506b914be2bb84d19bde16c2234cd9102e205cc82185ad051213ba04ac5130bd6025432d41ab806635bc690818703fd013e19b840d0a26368c6a883a10746364401983e90cb204d40b485d7035611a40088173030e410c4f9804f0b3216b444980b709a204bc09b866689a3175c449848f206e18c406b84a99a1a12a2234c5d7081a0e8c01983e90cb2413c0ff86ed08d2123c81b81ef09a2343429785ad201514be048863109530c7c31584a889a31c0c41e446981d210f60f7826c835732e40b88e0f03550cde6a88d9107d2196409a85130236186c20b84ad207a0cdc0b88a6d191614bc23443379b2204d41f48d510cb2144c08d83370bd6105c81e81fd0c0205a40aa846908790cde6a8832b07d217ac2898d910cb2046c20b8135207a07f41b98e830822021c04084ad02d2182469383370c2a13ba1cbc61518150cde6dc810908790b4e676828c83fb1784623809f209d04d6289813502d235a40f78d86826b0fa46a88659091236440198a7d067a144c24284b902d217ac0308135027e13247b783a30742368c16985b10b12164c2bb8e671bfe07f4749833718c617641598397057a0d8c254ca29141606c44f843978166199a19bc609188e413c04a866683fb399c6d185eb048e3c742f085ef0c020cdc0fe801f0a9e199a0fecf1d0582043c05281fd149a289c02688ed10ae18e436d8888866f17ac12385e10c02368c0c38ced116a069419b81fd83fa01347678788866f2934513804d088a1ddc42b82c710250b4e6a88d910066144c2f585ad0c6615f4153c1e51dc2062a0b4c68d0b2a0fcc6a885af0b621964268816880ef33b415d8076832b08840ca82a704b6174a148cd6d0b6d046608c8115012602d2134c9ab029e19ac40741e3959a032c58241798efa13140a488a881b315ac04780d90c0e164c25e85ed02f20cdc1df88a7095105e6303851902f22984134868e82f3229c30382d281b314640bc802f01e6164c25a860b11f241b42aa855301b216d423381e305162fc41cb8a3682f3110c2c984bd01e60a4436981791e4e0d1c7a34291896a02b42438db90bae0a42347c2910c0e03622e3c7a7120914ae20285a687733fe40c64339819e2752108c3b91d4507464e68383139d064e2ca89a7208226fc04383e90326074481f85d51396362a0e8c21119f613444f6868d095e0bb46f6801a8327269c4df83e92082021c2ca8c31140a00540078339042233ec0e8819305da006c15c899689bb171c29584dc8d1728041b942438e2e1c543718c21048519f644389088cf70314063800b00b600d2333cfdd0cce1b2c06889948ccf20044bb465f8cbe2c4453a83cb161d197e0678b4915060f2c5a345a99c8609f208bc1190b52045a06bc0d70cba197c066899d0362266232fc9f70362283232eca4d019a26b232bc6830d2200f2328cf6f01de35a424a462b91161cc230dc05d1a99184e10a8c688b8b087c8318c6883770de41bb805f0375170e300861a8b7f13b41bb45bd809a0bda0f6ce0703da0aaa2ddc4bb0f2916e62ed89e5183101de03b81f08b5304bc0b345a38bd60c5a2d0c3a11aa1156613685a682c3181c7108a8b02c200cc82d41d78f6a02cc0eb4547941209e20d9c1710365100620084c08a5f18042f48355085e0d3463845298bca1a3a292c8a30c0e299228ec61f0c461f1a28ace0d0b8a290a276c2070d7905ae12282d502d61a4a018c4b5015a00c426044e3815a0d4426044a98a32233461c89d688cf02b450e433b926a02b40558d150675101e1228d8e8793101c27685b287671814465868086e3212440988dd0ec10b4e16984bc839701240e5421b881e086c33e43278bae176c1e441ff895e03944d7402f805e182c29181ff094e409c23383078b260e6a0ffc02f02a2148c25382e5114e409c18385890b2608ac0a98ced05860ecc61181fe8643005476e411381ce12bc6d2811311b50a6614c86e881530dc405480f6805f148c017819f93ea11d2017c1510c16148c01785ed096a11d411c8e2f064e0c8432b902700d23f6a017c52302a2129c11c860b00820c9c161819f060e3a14017858905ee1472017ceaf057a08e46c68899080a064445882d7009200bc6f08846860f199c0e48fa2833f3abc15e823909660574139819f0ba2173c6be83071db2005444c81c7008e166417c83110781129e2918475831a01021e4c993207d0e563a784a70fe90bae5fa85431755) (q (ReplayFast.packedGroup 6 0x346ad40858c160134017828680e711b42694037806e0fec2834027934a028c0c68041013637440e68693056a0b54013857701ba091463080eb05c2038403989a5014606340e7816b05fe01ac0748085172a03bc2c888fa81df02cc3da8ad281d325045ba863309063b2c18c8b350782081c0f140dd8b66413418f4085851e094406e808481c30ad433f8e9918c2229206ec20f07ce33c431b8fe4810b083c1478251128a18cc2418ecb161204a416786a90d5602141f28c391715021610782450b16052c042409b80e6374401385770af22694051818d05c2073c34982d5056a09140b582ff04a2017c03183d31db20fc41f983bd00821494078806b0632002c01a80e911f62e5404d8b8080e7374401385770af22694051818d039a073c122869305aa0ad40b582ff04a2037c02183d31db20fc41f983e900823adc035807301c2026c5ca8b9101ba2cfa070cb3517022dfc06ec4e91091026e147820f010a1c1c35282cf025a047c59e4085841e16342c586370a722e2c0f6854316dd01ce6fe8105127e38ba021c3e302b2019a013c69305aa009c06f80430b2e08ac63086fc80870ad46e881cf048a12f40f682d5013615ec2ea8042804f0ad46e881cf048a12f40f682d5004e17540218072804f0ad46e889a5014606340e6869305aa05ac2bd8597004e03ac33c8c6100ce0c7c03e80e0804f165c15a8dd1097a2694051818d05c2073434982d502d602141158ecd02760c7c2d680dd0d06332401a8027008203bc2c887b5110903be035818d11f62cf45488ad102021d8206ec2b51ba21a4c122822b0276073c0f680a305c226940b580dd01d306342c880e1816601043da806b12f103760c6804111f601ac4f38b92810b08f418f80850b6d028e4d280a31f7d02de1dc853281470b54000409b85aa0ad412288e480d701ac3de40919a8614da02ac5110bfe3cec645806504420dcc5e24043856a010a028c5eb057a39547fd4043848a095452e402b856a072411c8673112e22c47578321005605dc62c82f911663942004c519097a31145e040078726135c281400180023b9400383c100be018c2d34007800216dc772801902d217ac0048e990916120c02a80071c4214440198fa91972164c80680f31e4e3c1406e400780aa34fc0048483091600640b480010bd63814048805104a6304c7178d5906ba153c2d78c1f0ae609d429885e1067a341c304861d0886001c04d8a12800f1e3c1ea8043000d014604880551c0a0024241848b003205a474c8ee5000217ac05180e501ce224c05b835d1fea144c6a8900f1fe217840198feb18ca19843198e370186014430483970c7d01462f585e10c02014205bc189030e005a051c0550012120c2f58d7100aa00240518fff1b0a03ba051c09100aa0024241848b003205a474c85eb1e0a03ac546835d077a144c80786610bc231940618c0b012f0a0c300828c812301540048483091600640b48e991dca00042f58da70122092c78281c51c5e03ac6cc80170a62368c2f081730d920d848078c650186369404b843b0886206479180a30e9220ea051c3970886028c3de88130ec20dc442b814d0de2187c1ff89370945028e42486150731025e21b8a3b1031024602a8da70012120c2458169000217ac04885af07ea15cc2988da303fa30ec04b8c131ab20c5c6308c1f01d202bc6054097987633740f58c651ffe0b0471b81551f0a180430a8dd71815024600484831ccd015600085330ae616ba027c5d50bba0f6476940098a2614cc28985311dca006400081690bd6024401986310b5e07ac02783f50aee40f424780951b7a175c2ef841f0012015473c80b71ffe030a02accdd03d618c4051805518c20d8a02acd3f00b63ffc02a8d59062e025c05c87630ee60b2c3b440a38bae34fc66e80a300b63ffc02a8d59062e025c30c8a790f361e3450983a517b1028e3308c611f160a1450940919dca006400085eb0a6218cc33c8481110236f404880b70146000477280330032341c129864d0bd6219c2328a130c2a3cda05bc64d110230343cf40a3812219e42f580011dca3954298803302d2028a021c0430ef2188c46b87da8147094c7a28d3f0a9e026c1ea80a3000d010e3c980430fa9028e22087be813721cc3f5409181363b941fa86791b7a17ac72a8019009e14c40198f451bde34fc0b480a30ece33e405b80bf0262024452282831226284a05bc1650285028e000809b1dca220470286790bd618cc2408e55042e14c411f8c651ffe01fc6c280330bd6005c62380c3016e028c3008f5081470a0c605409b800216ba027c48508fa364400081690bd616bc2b88e670ae607ac298857701e63814027813f0136304c6ac827506ba178430480750c3a368c6498056813711f46c8800119ba399c0f58685009d025612582b2809f0fcc00c816909b5006600085af0ae605a41fa85310cb216dc2998577110200646de90670bd6252c68383b108be38140f5803319ba013c24284c918c2062c028c5eb0022311c7a88608809f17ac4a581eb0956141c3678c64803316bc1fa8cdd0b6e006404185711d9a40f200cc5b70a6619942d785eb129607ac25583f50a0e1324244805118c20554160835d056500062f583e90a2635446c881350cb20cac0198001081212ac207894b023607bc0d5903d193a038409780eb01d2) (ReplayFast.packedGroup 6 0x332c08c40119a3631dc008802d030620dc3f5819b106a160c05e402d98ee00b400886c3009502f62b081b48023318c2ea853318ee04c46c280c5190a3aac0088c630baa0474284864d10ce14c405e81d719c21a5405980d68263004463185d9023a1424059802d18ee0aec73382390b6e1ccc00c877f204e07d420284b7043a0a94098404b8fd620dc3d98f7b106900b608e8c77005a069c0b181a8805b0474016804b1c4500b608e81bb0dda00b44dd85b6837718743418011023a31dc0dd8319011906ee0dd8ccf0026031433341bb840e0d9a0bdcd450ffd058e0068a228223058c3a6409b862a13da008c819106e159c63b809b0fd6066c0089005007a06ec33d896f00ba01f40d488d301a20334580401198ee04440d38011018a1972088c9f701a203344e381111331026e40c88370ace047463b817b041e095404d81a713f6066c3f542558ace2642107c81901b64014010803d1c52404c33d896f00ba01f40d48255041e066c0d6886b08a62b3a107cad915b60e2c56b417b903209ac41b861d18ee1fac0cd820f04e225ec4c185c5182a05ec41d888310e509c663b88370fd6066c08e82710f663ac413ac019106909c605984b11de509ae80281bb12de13ca08ec11d1a3620da133ca3b190e0c6a0f4c68319e607e208ec53918ee25d430e8e3118c631dc3f5819b057a0474187830d194e07a45da8b0d019e2d0a0f4c5d50ac220d400c85311a4e14cc41980bd095e3d246218a0e823b38c441d8c6318ee1fac0cd81e90fee0b2c5d58ba90ace158440c8835003204744d841e998c617542ec8c770fd6066c44190311bae038c0f485670ac2206441a85311dc2387a0f4cbb5161a03340678add13f6332c0f4426589da0dca10bc2170c25095632f8b4b1626032c570424f8e8e22f43a1424d809a183a070c019181a038202ac0551eb107460e889d4847f229c32d8fb10a69052e15f814a83970afc0e5423781522892117c0a9133508662248219068a3b9a09ac2c709b902be12280af06d5015602a806d026908ae0bb8d908443144c05089eb209d0386813825307de186c7b7827d19da165407082fc84370a240c7420f861e087c4e389f701a2033c4bd8ce3133105d6132817483fb091c3bf800b0776318c2f48d910a26354445f83a1148e077c2db412793460ee46c841238a2e0552081c1230206049a0f1c0af0121057e300861682bb164c39e86b30b61055e142801c815302a44ed41298f6a054471a40a9898e02a409481572012057c7fe806682533f8c20780a905c6131c34640a98252131c71282db0956019402f806302ba3f8c1f4864707de02a4337415d80c6131c16d84ab02ba0ef43374129898e0b6c25581e313c607f424683bd0956131c16d81e313c607f424682bb0c6617343228129133e093c8048577046e10547f141fd8bae107c446864483c712ac83285d1189d071629487168013164c00441ab85c200ba0bfc417065903d623f89ce81633c042d740898bee397200cc51303ae022463785130bd6364429885b10b6e103c11580f5027a08bc0d580190c6212c418f80b10cc6346427f8666803336442f58633003236fa07ac0890b6e103c28985311b2241040f78c6f1c1e3b641bc81e30c62125c25984ab096213fc2808d811fd207f4700866301ea083c05886670436088405082ad048a05fc53c8a27038a1e0a0bfc17f0cfa25943c1837d05921da20bfc17f0ec61d8465f85870e8908866c882d31f9d083e63185d90c0202c4333840f208207bc76c821b055a12a207ac5130a62316c07a80a11f7d07f604485b7081e078c27f8c6f0c3a12c401c86c11435078e2898d910bd618cc00c82a70b01071621f8a28803302242d885b7081e08ac28981ef0a6231bc00c811b1fd2340409c8e9e8113144c2f5900f038a078c73e86651b2214c4204834b06a600042cb83251a7e37e425584030a0e25f41d284850e6e022442f826b00ad078e0f181c50a2617ac2988019023612c44be41e385e60714289900f0bd6364429880191dca046c69f8c3b0962164414d903f2086291c14e85970b5a105c81e8df913a60a8c39b80890a16178442f8271121a302a0ebcfed1b2107166c885130b02077c7df41ab85b2395a0c3cff51db105de268904282eb4034707417190ca21420b5c06b127d05a61c6898482c7029c3f440a9918602a42eb831082b3018c02f8c40820f008408c40af8a2602840c3818913d60efc00b40298052024c08380ae829b066c00e414b809207d20a1d0130cad04d67108a8b0c9200cc6954133858e16f2098c26d026504062578100825f0b2472e412d8966006a094c4c7133e088c322411f94d6134a04ec46d09ad00764f7809d173e35b404e8b9f02522d0408f84fd17462e846198b99025a0e745d28b9b1c8e1aec35c8ccb1a122b5400e8b6c823f04a45a0811f19962b5208fcba1013a2e7c6198b9902522d0408f80cd161604c48378163025e2e741f48c6105a104be09783c71525027604e812f8d0627ba04ec11f025e2e6404e89ee825f0f2c549412993de04a456a80d11742324c5cc812d074e2e7c1e58683152504b608f803c825327bc64f811f93de01fc2db808113dd041649786328203039c46a40ef809a39ba074c13f1ad1038611c82bb04a6409c1f782d700f6224206ec26d04a5028e6f78d308137))) (q (ReplayFast.packedGroup 6 0x37430285ef0b9a15d40ac829713b2203c3f68a770ff905660a8883481f3158c0df881881bb02f400c85fd105a20a405e80a90b9a054406e84b3185a206448b85691b5e0d041cf40dd837e02f630280a3008620d409381dd03dd028e2fe8838813f165409387f903dd022654a81d303aa2a5a036c19f003e049c0cf40419d5e0102034c06d181a18046318159013e049c034801906be16842db8fff188101b604f812700d200641af806d0b5e30fc138406d80da05bc2d0801080db01d4034c089181a01a405e8d9080d301b404480a30a1201a42d18fd51b22341c2f58d5900ad01a604f827b0112028c036823d0c6203e4630816101ba01a416b80eb055901a605185090112027c07c8d911b0a196c0368d07047a3efc0bb800100d20c3460541618112027c02840f98112028c036823d00c614aa051c08900da0064051801106160c3430c8f690baa3b6c219853081c313d407c408982de01b404f80890c4a194c0b08e2115160d4c0c5408982de027c04481611c421444070408982de18046318443013e09ec0368fff0032059c09382250bd636446838d85190a030c13f82c3042a37946e980b10b12144c6a882f30a8e1784210833d1f621d5420986bf02fe062404488070a7a109a0c4c7a507aa25da0bfc811098a0a620b7c06d013e3ffc0938f9104e1058e3cb85bb0f3901b6036814380223ee2095c2f500023f3a036c5b70b42027c036812b1aa210cc1798358825704ac30a814302b3027c036827b0bd636446a882f30a8e35820a1c12b05063c3c04f81270b6e006430d8365014504ae04f827b024e16dc2d880191b8a18642ea8edb025614cc30d80a31d0a3dbc6c28f9302de3a6a095c5771f7d028e04f827080db003c642806d1f4d027e28983bb003e17ac299853103ae0564051863103d6050c0bf8163025622ec04f848d117e17f44d0800082c716dc0b1853282ff050c29980a303d614c42db863102b2075c1dd891902c7135c6df414380ea14cc05181eb0b6e14c400f8fba8147075c1dd801902c60624051860118c6118c2f58247117d028e0ac801f0a663dfc17a80010146007c29881590286058c0c4817f1f160e847db417f83ae14cc00c85eb02fe36f462d83591f6617f432880a3814616da0c4c1630286006425b8d2682c7349c298843318c6007c7db41598bd6365c14784ad02c5050e6a188a70a66006400f853102860a0c30e8f69074216dc6f78f4c8287006430081fd1e2505061f6815881c319c42ff8d1b1b06155a06ec0190a1212da06bc5b10c863e0432040778266202200fc0d7181a007c06b818f204e094c1f783bb181a01dc17282bb003217ac0aa8d910312144c31984b70a4e01b42dc877481af035c070821a81af094c0c78d510742035a03bc239057622d403b89a902861dfc32680dd204e107c0f882df0281050e0c788b5057601dc1b48019061e0a6c140825f028602cc235414185ca01dc65788b5057626a40a08577092905060a081e305f901de15d88b500ee33b4172801904fa1dfc0008253204e107c10e8551041e125213ec8b519da0064626827d04a50a6e070828885330f3c0598976851f144c4f581c91a621d9c6de428788720baa13bc2b9053109c60008fbe84df146425e85931a362f043738880816302c42d8426b9bca3a1212ac05b1ffe3a12126c24d009a1b1a126c24d0b3609da125c18d003508fe0e584ee841f0fec689420786820f5a09dc139027624ea0fac45b002107be2ca822a83b3080404b854083a72a541ee81d916e5072e01e808117da008454f9005078903e64fd8a3d0a86294205fc90f033621c204dc5f91271007e28982391db207bc06e8253031e1dfc81385eb189e0aec6c881d7039619340d9828905be02fc676801f000239e42a8809b092a03e20e5c0f3060233820e3c5e71a6d064e11f8c8482c701b417740f98032145c25b40c9803220ca00bc5db0836105c20c816305de072c00b4043805e010c7a1815100621f244508583094203e444f810110f6188c06440f98c42010c01788a10942160c7a180c988aa3cba021c0c90086023c0a840c98086054401880c9114e1f0a064c623019221ac294871708aa1354715886f0b3621b2064c6230b0617d441984a114b1010e2b5875502a200c42c1839f068a032431080430f62040441240438b060e7c1a2804281931d5427587ae80873d3c46487f48063032407c80430ec6032407c8031120e03640c940318192064c07c85850bc6071c78187170e32298c4018031122a210a0e3c0c901f22272064c0c90082074c291818c8193032402681c70be2187c2c285f28193071c16e81c701921fcc3f385850bc6187c39381c70be2064c38482cb106618f440541c7819216142f181c7009a06ec65f81f50ff613c442d41f58bc6187c2c286cd0e721abc65f8fd31cc6139c41941c78be216142ad41bb894220ca0d5c4c309c2398a064c1510b0a064c419845501f209bc018c2b9082e107407380c90062092a0c9c0f910761d542c2860b040a32fa07cc1ab03a6064a021c0f902a1007e00f80428323058c0c841b5977227420b1c0150a42071c0b14077847201da0d3cda10321058e2be88170b01052641985c10ef504c652683391359007e0a9801e823b24ac31940d780220a2205ec0c50e663612025c9ab02923a5a016c0b30d06) (q (ReplayFast.packedGroup 6 0x61e4918830805b00b46164185805a0652027c02d009d05fe0168a6682ef00b43454173805a0eca0b7c02d0d0105b60168e54813300b404c413d805a04f20b5c02d1a3d058e01689b882c300b41394159805a0f6a0a9c02d02d9051e01681fa808b00b40224139805a1ea209bc02d209504b60168296825300b473b4003805a000a093c02d1ac50496016832e823b00b4623411b805a178208cc5e5139103ee1f58264806700ac289860b0232364408e803306b2046c6d68d31097a4184642801f03be0a1407d411d9aa200aa08cc02b0232364401681270032144c6a88fbf03ae00046708a47095a04744be8e2f191e3a1208ecfbf000200647c9826a823300ac305801f050a027c6c888f9012228fc17a80011a62077c07dc119047d00ae41a88190056182c092835701f6112c1a1811c81f704943f4802d0c16206441a8129024a0d5c015828b014603ec021815105920d045eb829705e904a609280a31075049640c88350ad204a40928cb70e2e1bec38a8c210d3e03ec0a88261011e04d43fb4129906a160c41a8043015220c440c8569068212741cf4125805620d40a8808f05ea182c14580fb103215a43b88bda823b0a2c47f40fb906a20642b4802b023a115c7a180fa823b00b441a815104e6010a07dc60d0b061c5c37d83410cd614b2017ced70fc500ae40c802f0fda00ac2b7847500da00bc4288cb70e2e1b6401682bb129620c401784290b4a20a2015c02d00da21442b78cb70e2a308438b86d90d3e20cc228811d0eba11d415d8239024a20c41b4863310521bcc19f849f01f61c2c01587fc823b00b415e8c7f1caa20a42d288308073152c01c41199032159c40c856f10a5041e1a683551411041602381f681af00b40158e2e814b0ae412282e9055640c40e680df00cd02160168d9680ff0614800406f805a18ca020c151101e0104051801b0496165403781dd01ae41042ea900a80df1654054859103d607941e48a04808301040a888508083010405282250b620544020806f00fe021479280a5044a182c2c9839b18de243a042c2c90bea1ab47b58084814b17d47c6812f0b1202160a8890104a223e435887191836054473e885c80ff05443cc406f80820b242fa860f05ee39bc39086b50606080c1f38e1d024201ae0378ab080830b24020807f044a01ac63682f680ff010416485f50c9e01ae29c860b073639f42c4856310320b242fa864b1cb901062b281510bea183c39086b500823c943ae40418bea183c39086b50f42051c70e4039a0da262201bccff1d1d00b609b80850bd618bc0168025031a35f40b98a44805b0104042803702c200b403580a5007204e42f485ed0f6a081404285e90d06303c146406b8072021401b85eb0c5e17a44a1806b0d0607e2016c0850c5a18bc2f6802d006e18bc09481f9007217ac2f4812c8083010401c8085006e18b42f5862f0bd217b48098021020e07e43da811d025901067278084807304e4042803900fa00dc2f5862f0bd207a423a828c807317b40518589023212e401c807f1d9e01041ea407f827217a40268288807300e4042862d0c5e17b48098107003500e603f81390082047449685eb0bda00e4020811d0c5a18bc082407f810a0e9c03f4119823201062f680850c5a18bc02041298d06021208cc153010a056408e807f074e04642f685eb0bd204a208cc62d0bd618bc2f485ed125a04142b5811882b3054c40c845702b239ec4ab84e510650566042808107de10420a9c0850c5a141c6b685048273021401b813902a605640b0c3a70b6d05664d9894c82a7253c09c85e9103217b40a98949071205620a9c1390bd220642f68153128e0e3c0acc4611299054e04285eb0bda1ca209cc5eb0bd217b403f84091032253c1ab89470b26239a09bc0370b6104762f680b2810b01fc2f485ed010a163c48f40858bd217b410284090d8101fe01b85b68073021434d403780fe00e401b85eb0bd20c1a03fc0370f0900e601b88190bd617a409b839b124201fc364803912a6003c1bb8955023a0e046b6895c826f00dc2e788211e2d047640c85eb0bda25641bf878a823321dc48140418d06046201bc03702de05aa01bc5ed006e028c2f4862d0c5e174440e8153023a0a24026893d008202cc0828139026e04fc499848f12be03ec52a8162808317a4144804d127a18b431785ed00823ddc09b813982c224c2020c81d0bd6010208ec5ed0c5a17ac317831d027204740208f76806f00dc40e815902a70c640a9811c82b317a431685eb0c5e17b4431818d00d6246c682802d02321ed449440378bd217ac01b886300d500de43185e90c5a17ac2f6818d02b2216411a826d0632318443a85af006e11944a1416f847a01fc3c3416b8b9e403c2ac416780c6017c29541618c5a18bc0658921199204120acc5eb0bd206340b5411d8c5a17ac31785e90bda02cc08e412d80d624a208ec129023903e64b886cc809318a46fd81991cba1cec0d686f70a89011e0238049080e09141748db11166038c68a4091877602441108d5081bb00442f482390576281a051c0a30b2a035a05ec24d0e2e178c20586cc8147173405e80a301ba09cc0a8827481bb02f400c8603106e028c03680bd015217542e68595207e15ec06e84091c1606340c3812d00360f0431980150ced03762ea903f037202f405180f900da) (ReplayFast.packedGroup 6 0x20642b780050b12165c0528053058640cc1b785c71d9e05c45c94053849a1c8435a80050b7a00be01788ac8087152400dc005106a010c00f804300363644057801b00a601b403b87f680db162411540539076010604f812680370014029801b0fda214403680408037014c083801b1d56010c04880c9013e1fc442a82c5003e2052048c09100850326083860b100605ec036815680a7041c00d8eab0086182c06b80c90122014a064c12b1062035c0838043025e1d7c3f78295019104ae06b81070b3e010c0f1812b025e1d7c00c801f045620cc40885890e1904be42086c50e421d3435a8019003e20cc39787e68257010c06b81e3020e006c755860b00a705ec02940d78086041c002884d0fda010436280d70ff9014e00e801f0509010e1258d910086027c28981d71f7e33840009043058616242de883a8087144c08381b30086027c00c8ee30e2e20cc2f181d71f7e338400090430586162417b87f10ec621543df819b00a5010e08380050bc6159442687bb0ebe3644289809f1aa2060c021885480a7014c49284a2820f041c093c00510690486121897082172fc41d284ee820f146454580f303ae05d46704103800a1ff2054cb710f71026e002880e80d70014035891116e21f7a035c00509aa053c66987e280870cf404d4017813e040a002c0a90086001400b815080870014021810700d6006a083c24d0e2e1bec02685830152060c296833d0682206458e820b0a5220ca06cc935106101ae03580a9800a02a4021c04302c20542054c0050152058406c8183009a082c12687170bc6160c09540a9809a093438b86fb01b2060c083804d049a1c5c06c81830151036606c824d0e32178c4b6883081b3001400d82bf02d902a61058529104d01ae4538005894e0012022c48d106100c681e8830800b0544002806b0062042c09c851d008a14a43fd404580d600c409c851d0242049c12687151842042c01885e30f7e160c41981ab0d990016093804d02161bec09c80a30b2a1814002817301b2105c0c0804520ce40fc286852106760cf4745406b824e04e403580a90c0a05ba093c1390a4600ac021812700d5042e09c85230e2e1ce4126802b008610241a384b3024e3d4c003836d0886140c78184b9089e10946354007896601bc204822908b2237c82c88b7021636e475380070bb633d42bd4127814602a4518832720b20fcc32c8b1c824304e402180310f96093428e81c480d7160c2f1806b01b204bc09087ad024e2042097c5e30f7e2154093cf031e6a1c6409741218272048411488df20b20cf40a284b91dfe08c43ff87ef009a20fa090c523103200ac2b484570682093477f8c270e2e1c543ff869f184204d2035c583107601ac40384cf068a206477f8347102101ae30f81390bc6048435786b10d6a1b3438c81c7049a1fd403587e8824304e4093804d024211da093c61f0a4600ac1a381270fea1f943ff84a50ab9049e3258cd0824304e4026824d0b561c5c38a84a50df630843fa82c71cc63344099883f024e0f9c11682270242102465988190dd617242c54139827206ec2c181390086093438b804d0062178c2d586cd033a18840c188310036296c49187e102b61f3209cc12d02a104be19e8341122a20646e38830825718443664127860a16ac7378145092e3222083c583097d040e6c883cd0255026e30f810280d70b242fa8241025e049c34c902904ae1c4c083809b0e161a7410686a30d3e1cfc3578c7b19a20f9c03541078bea049c34c90290e32183c097849701a604ec41881390972123c2eb85db020d04e609c9028827711bc09cc1b11cbd049e16486a10e76049c55b8c7b08de20c2097c2c9025e20c409c86a10e762adc2378c7a827304bc41882410bea189c2f187190d32183c814853b0a7e172c238809a825f090416485f5024e1c6434c8d9d0c1e40a412b853f019e26d2093c2c9092e1a8439d8ab7052631ec18480d3037212e42c48860820f17d438c86990c1e40a40cb81b1025e32d441b40f1906218841e8404f8bb6013a04cc10704f101ee22f801080f30af403740679c62117c40c807b024e04ec7398067027638c404c845f045e34bc00a800f0666385c2fe818b011a153409c8c6880cf085c04c84cd0996019c03c813b024e38c427d807b08be206422d822f1ce634cc69780150026003c77780f1021e05a40c58f588277026426584cd0276085c330413b9c62117c0108127013213ec265807b1032116c11780a92026062409d803b1c52002c00780f10782043c44a8884831338c422f8e8c8277067c09d838d06fe2aa45c681db17a104ee0c4813b070e2a940ed8b86833f067c0df838317962e140ed8aa2837f2f4c5c781db1555067e5538bcf03b62e220b4c18d016605a471a88e30ada27a204cc0990bfa191403d8e1714e63e2a04cc5fb0bfa191403d8e3108be206404c81270f4639ca093ce3108be116c0cc40998bfa3ce470b8259024d01ee03d8e3108b602cc0cf8e17027a0a0a03dc09900f6067e17885fd1c6213e46ca407b8bfa38c427c85fb07de02647c582cd00f6303a04cce171c6213e42fd83ef203a17f432284ff045e103c693809900ce0bb4160419980d20d5a09dcb8303b62a82078c0a90bfa04ec32a8237101a03c20cac9b708e628b20c7c1e100dd06265e68387179105a64c881691315)))) (q (q (ReplayFast.packedGroup 6 0x23f2063c01b01d6035c14080ef018d03ae440808d81d60232077c01b002211740fa8f6e811b006c06b82810022117401390050c2a10bc09b80ef011a361408e905e81df035c189801b004e0044219806e81d7006c008802708663bca06bc02701ae30cc0008a1e81af006c013801108ba401470a8c8701ad02fe64e8038804f006c008845d004e036c14840278036004422e80270bfe1854025c0bf143d009e00d801108ba1864013831518fe18c460682b501d603ec02182bb03ea01a40c6804b01db03b44f440eb81d603540318c4507ee00e46b98050804f006c30c81f50022117463f8879003601bc008843501de006c606801103ea11747b780c7004e02fc47e40ef8036004422e80d50036014c0fa80ef005e01ca077c01b01de004422e8373181a056419a8177188a014c02882a90b0103be00d801108ba206c06a40ed93be026c4f040eb82ee035606a8a4b145e026c51c40d581aa027c0578a2a81ab28d405b8a3c80a3035407580ed00a226f2076c09f032903ae524809f146502fe05f801a81af035c50a40e79c2a006a072c1430035038e25d883a81bf01a400d40478b06011a013c4bd004e037c0374047808e25aa01cc0050071037e194805280c3018463c40dd857a016403740d7943e02bc50c40a3953a2cac07f8ae880a329042398a48807f028c5f2401f95da007c5728c8715ce02bc4c08ae9010200fa00fc09f01362ba41ef8ae6803304f406b801f00a204f406b80191c6a0284471818d1c6a0d5c1038b86803f01ec00f40cb819623f206bc1f50035035652783911385034e4e889cf015e2752065c0af01e9032658a80cb169d028e5f584731655000600d826f000101160058fd9011e022a01cc0530089009e25e80f31d0600e472540018192009c05180c9004e0d3c2b080008193032405fc0a3017d03261d0861700223eda05fc0a100d2213205ec1f503b102de1bf8818815f0e1c40c40a9870a2062052c3891031028e2b38818814315b440c409f871a206204dc383103102462268818811711b407b4083892220c203cc493106101de1de883080db03ac418406b88fa20c2033c0ed10610166257883080a712b4418405181ba006a026c6011ada318a023c3411031010e0e888188083099c40c4033823a069a017c669003500ae033801a8003000442740278002214a00fc0010f69006e0008838802f157c40c400781ca20c2002c417106100060008823024e006c020860b024500060938019000a093438b86d9009a108c00081270a26041c00d8d910366010430587551066111c0aa801f0a62091c3368f4d0236077c04b810a800b049c000801f006600142b281070002049c289801b1b2206cc30582851e9a077c0b085311066111c08540058002049c2898107003636440d9860b050a00740208f4d03be009c17a8425177e06c45ed4001800e01040028851000e041c002884d0002001c01380050d8a1ff2000c007000200143f640078036014400080170035000602080270036093438b86d9000e00ac2898ffb00a2006429880b70b0215f400084af0eaa0cf42c482c313fa16f42098789084e20ba015c041004e001406a8007049a1c642f1802b0f8a1dbc402402b8082093438b8007004e001406a8475005e00ac04d402f800a178c39280f88057093439086b5000a02a2003c01b0c160104091818d096a01e4015800d009a041c00381a5051a072c37040078036182c0208123000a009c015824d08ce138c00388311bce02f420985db024220ca015c01b096a01e4026802b0c160a3401d8a1e8057006c30580410246009c12687210d6a001c081806b0135009e00d82b9004e022c0514027804e006c6a183cc804f00ac01381070c1600bc23a818d050a010c70383b6808700ac01784750c16009c00d8285031a041c02185df0bb204dc1db404385720aac17d82b10dae088c0738a04805f00ac23a801b004e00ac7ff802f039a3fd433083b90d6608943058005020e1e4414286d51dc6023c0b1872101e21ad44b88587101e3e343e0402f804e00ac7ff8f911fea1acc00d82b90252041c002860b05560abc0c682850bba039c00e857d0b0227cc26c80bf0b5a016404181bc8057009c015801b057200140e4802f046608e411d82fb0202177445980a11b2627cc32c8c390b1216b406f83a9055e110c1618c23120900be0e48df5029604040c8402780360ae4094824d0e2e1b8c00d82b9048a009c0158107000a182c02180471c0e073c02984af01ce40cc10882c3005e12e40ff81131942357c46c4053800a041c00d802b049a1c5c371804300a6011c7038245004e182c2e3802f058640c406f8f50805f093439086b5000a00ba029c24d0e421ad400280270036002c00982770b8e0b0c017c0ef005d011e12687210d6a1c5c3718005004e0914015801b05720ac415580d301c6039c161883100a616242be857f11a2176c1da84e308f61f4c76b880680870ae412281010392011c6d888311df6225c06980e319f2165c4598a030afe176c27183b51bce11ec23c88f50976209a015c01b103215bc021802b049a1c74344806d020a011c0c18897044a06da036c04300560914083801b057201dc2ea852103da297403680430056009c17380b080ef010c015802700da15f40e680b080db006c15c80430056009c094818d048a) (q (ReplayFast.packedGroup 6 0xfe424c800700e2069c0de401389be003608480d2801704240214003801a039400584df00ae013c0018e49002601642608f6f0385004e05580248007137c02784b5001a0394005806f057e004c00a810f0e56010c26085db0a6206340014015896a03940378437086202b4086801901ca002c02780130086137c25a80c9022a0afc06f816b0005004e006801901ca12d44b18d2d002a004c20c83350d7a229c07880070342040419140259ede022a006c0e5001612d426f805700e600940168437001a007a016c033003212d402b804f0d7a0ddc1b98063022e0114104802c808b392404581530492263a019c0df01ca00640058037085e10dc02784b509be015c03980c9006606f402681251422032425a8033006e0234090804506b5009600c80e50016013c6228037086e0094724802a804b10dc08780250ce9015e072804f00f6015c02d803100723924622805d806e10dc015405b800a014c26f805d09be015c03d80e5009e014c002805b006e10dc1f984db027e00aa02ec141023d016e1fb8c45023d015e26f80fd00ca137c4ff8039188a00c400280e5009e0174049805719de0c8c02d85b080bb00c4724807b01b2016600088fc80af00e4622801900f6001402980e5009e137c06484370086037c01988a70007000c076404f89be047405a810b0b6e229c077402b809e00ac0da404f81a6032c5dc401b803214e42c485b10036015c7038059009e15f200dc05d0b1216bc00c801b0a7223cc070405d8b1216c42d7808707fa006406480cf0886008c29c810700fa00d43aa805d11320694035897f106501f683381670af6147c1bd406b8b1216c42d785390c6a0b0c31b8bb101d201cc027857b0afa01ac0c7405d8b1216c431a80b101f2084c03082870c6e2ec2003c097000d016e0c2800680b3098c003405784ba001a026c25b000d012e06680068077032400c4037875a0352016c0eb0b3900ae4c880af130d00960648d510132364200cc019000d0086026800680170084649803d1c9e38a402d8400800f01f406f8007018a3abc00580e720d221fa00fc0510105003e02c802c800f039c003800f003b00bc41d400f804620dc3f5819b059200ac00e4007801e007c05e8d6d000e1a0c6498025006e007451b887d035e0f2c5474025852202f200fc0df0d0600940c68d07057e0f82007c00f017a007c06380b501ce012c0108e2901b600f4809803b1ada01ec02e805b00be002c62e8d6b035202e400e876b168a06b44b0404b81ce02f400f80c70095007e06f801e8057087c509401f81ce003c05a80b3003e2b0408180f70ac22bb200fc0b5079e0444419819b003a05f410f80a701e62d32007c0e7003e003c05e80a3017e00ac02b8a1301ba044a007c0bd014602fc0078111079e03440a68021182a22e4377808903e62252007c0bd014602fc05980d1001e02f405180bf0166007c571802b01ba044c605401f817a028c05f80b301a200ac00f80a787aa044416480c1014e030a05fc0bd01a200ac05f8d6d1c9e00846498e291c4e043c46083c2817f04b401580ff005602fc509412380c63172078c193034d025e12d8146809b025c078401b809a006a001c00304d1048600182548163000c058411d800616a208bc003142d044e0018d468217000c0f3410980060522083c15f00350416001824e812f000c04b4103800605e2080c0031e0103fe001836281f3000c6f240f780061c1203ac075003503d6100801a81e7000c45540f19e1a006a077c00318c903ae0018ff481bb000c7c940d79e7a006a068c45f0035033e631801a819b185400d40c98c02006a063c45d0035030e00188068183000c3a840bf80060bd205ac00302c9028e22d801a806b3e2400d402784de006a011c00310110036084806e800f28640068b4f000e2fa406780d1162a1c6c57440078036030405f800d08ba385c05180c915d2008c05a8eef016600d4049805f06be009c00340a3800602fc341800d169e1c6c724810f014620cc0a787508183003406040bf8036003405f845f018338a401d803d15d2002c02d80c301910036006807d9b8a006a006c01b000601f466580c11c9e342401a8ae9162a2de400680cd17d2117c0f38bed034606bc00e40bf80362fa42e180bf15d232ec58a80cf1432332c5a740bf81a203345a78a1901822c52032c06300be01941f680be817b187400d408d80060afc08b81f880f7401471480d880d302f400d40098036002402ac01b02be006c22e861d0033000c141400fa00a35b401e803b15ca2ba402f800f016e0dd457340118bee20da001c01b181a000c0ae88368007006c001882300d220d400c807b10660044221850f0ac21cd410c80a701ba1d5a00bc0170a35006600d80030332006c0088003018e02cc231801900aa2bd44c28e8d1ada2bbc0578af280ab006c00880d70502000c06380b308c6006407589910136027c4c3898b12c6015404640eb9d1a35b40758af9013e2bda075c09b016e2bf206bc01b0006031c059801108c6006406b8ae513023a346b68ae7016e2ba206bc01b0006031c059801108c600648028980818f006c0018011027a118a046c0a1106900fe0508e18804f247401f40038036004422e81f501d6186c00d80c701ae004422e8027050202340759083200a000430a8437085e000c2aa80ef202a) (ReplayFast.packedGroup 4 0x15400f83df188a321c028401f800a00bc0398055002a002c00680d3013a00045b58b6108e62c92006c003011e0422005c003011e015400a800a800b000c00680310072019c0369067000a031c1d783510762345421e4005801a00e483380030062019c0128053003e00ac0028cef000a00b401480150086000c4ff83ab00de04141508966805b037c7944005800a000c21d804b13fe01bc2d8829f0ae6046a015c041001a00e483380150062392402e401f801a01dc01c400d804a005400f83f700ca00340638a20803f00140298003003e0adc015807920ce00bc03080bb00ea031c1d78487069202542bb80b08057000c036802f09b5007e029806e802b009407280a30169001600185d701ea001404780b4800b175c067842d018e03d406b8015004a001407d800a800b009400a80050bae03d40178073019e10b4063841b01ae177c01b8c4502b2048c00f4025811e000a00ac5d7019e031c4b785d7019e031c3d1401380be00f2001c02f0005001e21b80590055000e02a80030032032407a88328007006426f804f00ae01cc00180070026038c0848b6516d6027c5ac401389be03244b780f300860fac0bf804d13fe1112003c04f0006137c8028007000204244ea400781ca10cc00c9005085e013c02b800309be01cc00985bf04ca))) (q (q (ReplayFast.packedGroup 3 0x187c0234007803617dc01180050142001c1638048800f000424b80850fea0e5424d800e800b0064000801d0c3e001401180350eaa20cc08c87b2800b0084013803b019e007400884430002008c419814f0eaa00bc3688005001e038c198898d038100160008823068a10ac3ab4003801e1d8a000c00900d2001402a80010006020420840038006042402a800506f2000400a800700162d74052809b16c6324c5ab400b802a027c057900516a9001e00a8b6716be02a405b8b6919262d6a002c05500260002001c0550002000c15c84b50eb5000602a8927000a0054724800b001a034c000800702610016002802f00e6) (ReplayFast.packedGroup 2 0x1e00080050142009c0118007001a1ec441580091d6900360038005003202840138023068a024400587bb0a1e17dc00d8e8b00461be43808c210dbe18ec743842b05860b1c3a081870f55002e050803f00131a1c03f4007800200140508027000e1f3c000882b068a024430f85830a29001e00280a1000e)) (q (ReplayFast.packedGroup 1 0x6000802f004e0014003882f10aa0d14004809100061b7437f801680070004017882f1d0e10ac0014009800200140178007105e0d14011800b0f7d) (ReplayFast.packedGroup 0 0x80df1069))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22550 : (runProg 6 (evenMask 217) (s22550,get4 s22550 0) p22550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h43 h64 h76 h84 h90 h102 h107 h116 h117 h120 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4277 u26 26) u43 43) u90 90) u107 107)
  have u67 := (R (R (R (R Z4278 u26 26) u43 43) u90 90) u107 107)
  have u5 := (R (R (R (R Z4279 u26 26) u43 43) u90 90) u107 107)
  have u69 := (R (R (R (R Z4280 u26 26) u43 43) u90 90) u107 107)
  have u12 := (R (R (R (R (R Z4790 u26 26) u43 43) u76 76) u90 90) u107 107)
  have u20 := (R (R (R (R (R Z5079 u26 26) u43 43) u84 84) u90 90) u107 107)
  have u38 := (R (R (R (R (R Z5364 u26 26) u43 43) u90 90) u102 102) u107 107)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s22550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5338 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1137 7),(R (R Z6819 u4 4) u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u56 56),(R Z7810 u116 116),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z5523 u43 43) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1427,Z6932,Z1427,Z1427⟩,Z2326,Z3475⟩,⟨⟨Z663,(R (R Z5802 u43 43) u107 107),Z663,Z663⟩,⟨Z1614,Z7189,Z1614,Z1614⟩,Z2495,Z3782⟩,⟨⟨(R u65 Z856 65),(R (R Z6738 u4 4) u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,Z7536,Z1820,Z1820⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z4992⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5362 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1174 71),(R Z6849 u4 4),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2131 u107 107),(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u65 Z431 65),(R (R Z5618 u43 43) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1481,Z7009,Z1481,Z1481⟩,(R u62 (R u38 Z2362 38) 62),Z3593⟩,⟨⟨(R u7 Z714 7),(R (R Z6022 u4 4) u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1658 u128 128),Z7300,(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u121 (R u117 Z2551 117) 121),Z3864⟩,⟨⟨Z961,(R Z6755 u4 4),Z961,Z961⟩,⟨Z1855,(R Z7593 u28 28),Z1855,Z1855⟩,(R u120 Z2859 120),Z5036⟩⟩,⟨⟨⟨Z247,(R (R Z5392 u26 26) u90 90),Z247,Z247⟩,⟨(R u57 Z1248 57),(R Z6869 u4 4),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2188,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z5675 u43 43) u107 107),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1547 u90 90),(R Z7072 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R Z2426 u43 43),Z3649⟩,⟨⟨(R u71 Z751 71),Z6366,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u38 Z1724 38),(R Z7413 u28 28),(R u38 Z1724 38),(R u38 Z1724 38)⟩,Z2623,(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R (R Z1049 u5 5) u53 53),(R Z6776 u4 4),(R (R Z1049 u5 5) u53 53),(R (R Z1049 u5 5) u53 53)⟩,⟨(R (R Z1919 u69 69) u102 102),(R Z7692 u28 28),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,(R u57 Z2942 57),Z5216⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5438,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1374,(R Z6891 u28 28),Z1374,Z1374⟩,(R Z2289 u107 107),Z3385⟩,⟨⟨Z629,(R (R Z5760 u43 43) u107 107),Z629,Z629⟩,⟨Z1586,Z7124,Z1586,Z1586⟩,Z2455,Z3715⟩,⟨⟨(R Z805 u76 76),(R Z6713 u4 4),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1764 u102 102),(R Z7477 u116 116),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u20 Z2670 20),(R (R Z4950 u26 26) u90 90)⟩,⟨⟨Z1104,(R Z6799 u4 4),Z1104,Z1104⟩,⟨(R u7 Z1993 7),(R Z7744 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u121 Z2964 121) u125 125),Z5297⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R (R Z5343 u26 26) u43 43) u90 90) u107 107),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1145 7),(R (R Z6829 u4 4) u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2073 120),(R Z7828 u116 116),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R Z3069 u107 107)⟩,⟨⟨Z386,Z5549,Z386,Z386⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6938,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2336,Z3512⟩,⟨⟨Z684,(R (R Z5816 u43 43) u107 107),Z684,Z684⟩,⟨Z1633,Z7212,Z1633,Z1633⟩,(R Z2505 u128 128),Z3823⟩,⟨⟨Z909,(R Z6742 u4 4),Z909,Z909⟩,⟨Z1826,Z7547,Z1826,Z1826⟩,Z2825,Z4997⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5376 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1187 20),(R (R Z6854 u4 4) u116 116),(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2159,(R u62 Z3191 62)⟩,⟨⟨(R Z465 u26 26),Z5633,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1490,(R Z7020 u116 116),Z1490,Z1490⟩,(R u62 (R u38 Z2368 38) 62),Z3612⟩,⟨⟨(R u7 Z722 7),Z6114,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z7355 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2581,Z3874⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z6760 u4 4),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1865 u116 116),Z7601,(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u117 Z2865 117),(R (R Z5193 u26 26) u90 90)⟩⟩,⟨⟨⟨Z290,(R (R Z5401 u26 26) u90 90),Z290,Z290⟩,⟨(R u121 Z1277 121),(R Z6875 u4 4),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u12 Z2255 12),(R Z3263 u125 125)⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z5686,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1560,Z7076,Z1560,Z1560⟩,Z2431,Z3666⟩,⟨⟨(R u12 Z771 12),(R Z6542 u28 28),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1740,Z7439,Z1740,Z1740⟩,Z2655,Z4932⟩,⟨⟨(R u117 Z1058 117),(R Z6782 u4 4),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u38 Z1936 38),Z7705,(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u57 Z2947 57),(R (R Z5238 u43 43) u107 107)⟩⟩,⟨⟨⟨Z334,(R (R Z5464 u43 43) u107 107),Z334,Z334⟩,⟨Z1378,Z6895,Z1378,Z1378⟩,(R (R Z2293 u76 76) u107 107),Z3415⟩,⟨⟨Z638,Z5768,Z638,Z638⟩,⟨Z1591,(R Z7132 u28 28),Z1591,Z1591⟩,Z2463,Z3754⟩,⟨⟨(R Z810 u76 76),(R Z6718 u4 4),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z7484 u116 116),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,Z2680,(R (R Z4957 u43 43) u107 107)⟩,⟨⟨Z1110,(R (R Z6804 u4 4) u116 116),Z1110,Z1110⟩,⟨(R u71 Z2007 71),(R Z7759 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5317 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5347 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1158 71),(R (R Z6837 u4 4) u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2078 u102 102),(R Z7844 u116 116),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u65 Z415 65),Z5580,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,Z6956,Z1461,Z1461⟩,(R Z2345 u125 125),Z3525⟩,⟨⟨Z700,Z5842,Z700,Z700⟩,⟨Z1640,Z7243,Z1640,Z1640⟩,(R u121 Z2535 121),Z3837⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z6746 u4 4) u116 116),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1835,Z7560,Z1835,Z1835⟩,(R Z2851 u53 53),Z5015⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5382 u26 26) u43 43) u90 90) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1206 u56 56),(R Z6859 u4 4),(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2166,(R u126 Z3209 126)⟩,⟨⟨(R Z488 u76 76),(R (R Z5663 u43 43) u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1498 u125 125),Z7038,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u126 Z2386 126),Z3616⟩,⟨⟨(R u71 Z736 71),(R Z6226 u116 116),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R Z7393 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2607 u116 116) u118 118),Z3878⟩,⟨⟨(R u20 Z977 20),(R Z6766 u4 4),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1869 u116 116),Z7615,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R Z5198 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z5407 u26 26) u90 90),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1341,(R (R Z6883 u4 4) u116 116),Z1341,Z1341⟩,Z2259,Z3337⟩,⟨⟨(R u12 Z559 12),Z5696,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1578,Z7092,Z1578,Z1578⟩,Z2443,Z3677⟩,⟨⟨Z782,(R (R Z6563 u28 28) u116 116),Z782,Z782⟩,⟨Z1753,(R Z7449 u28 28),Z1753,Z1753⟩,(R Z2660 u116 116),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R Z1070 u69 69),(R Z6788 u4 4),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u38 Z1950 38),(R Z7716 u116 116),(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R u121 Z2952 121),(R (R Z5268 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5488,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1386,(R Z6899 u116 116),Z1386,Z1386⟩,Z2302,Z3443⟩,⟨⟨(R Z647 u69 69),Z5774,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1598,Z7146,Z1598,Z1598⟩,(R Z2480 u64 64),Z3759⟩,⟨⟨(R u65 Z840 65),(R (R Z6729 u4 4) u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,(R Z7502 u28 28),Z1797,Z1797⟩,(R Z2687 u56 56),Z4966⟩,⟨⟨(R Z1124 u118 118),(R Z6809 u4 4),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2016 71),(R (R Z7764 u28 28) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3019 57),(R (R Z5326 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5354 u26 26) u43 43) u90 90) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1167 71),(R (R Z6843 u4 4) u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2117 121),(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u65 Z424 65),Z5597,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1472 u30 30),(R Z6993 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u62 Z2351 62),Z3575⟩,⟨⟨Z704,Z5868,Z704,Z704⟩,⟨Z1649,Z7293,Z1649,Z1649⟩,(R u121 (R u117 Z2544 117) 121),Z3860⟩,⟨⟨(R u20 Z919 20),(R Z6751 u4 4),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1848,(R Z7589 u28 28),Z1848,Z1848⟩,(R u120 (R u117 Z2855 117) 120),(R (R Z5023 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R (R Z5388 u26 26) u43 43) u90 90) u107 107),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u120 Z1223 120),(R Z6864 u4 4),(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2183,(R Z3232 u64 64)⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5671,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u126 Z1536 126),Z7059,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2401,Z3633⟩,⟨⟨(R u71 Z745 71),Z6334,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z7404,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2613,Z3882⟩,⟨⟨Z1023,(R Z6772 u4 4),Z1023,Z1023⟩,⟨(R (R Z1897 u5 5) u53 53),Z7631,(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,(R u57 Z2938 57),(R (R Z5202 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5419,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1368,Z6887,Z1368,Z1368⟩,Z2279,Z3376⟩,⟨⟨(R Z621 u5 5),Z5707,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1582,Z7102,Z1582,Z1582⟩,Z2451,Z3708⟩,⟨⟨Z798,(R Z6682 u116 116),Z798,Z798⟩,⟨(R Z1760 u102 102),Z7465,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R Z2664 u116 116),(R (R Z4944 u26 26) u90 90)⟩,⟨⟨Z1082,(R Z6794 u4 4),Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R Z7737 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2957 121),(R (R Z5279 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z5509,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1390,Z6923,Z1390,Z1390⟩,Z2319,Z3469⟩,⟨⟨Z652,(R (R Z5790 u43 43) u107 107),Z652,Z652⟩,⟨Z1603,(R Z7156 u116 116),Z1603,Z1603⟩,Z2485,Z3775⟩,⟨⟨(R u65 Z849 65),(R Z6734 u4 4),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z7526 u28 28),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u117 Z2764 117),Z4978⟩,⟨⟨(R Z1128 u118 118),(R Z6815 u4 4),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2022 71),Z7798,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3031 57),(R (R Z5332 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5339 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1139 7),(R Z6822 u4 4),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2061,(R Z7813 u116 116),Z2061,Z2061⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z368 71),Z5527,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6935,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2330,Z3503⟩,⟨⟨Z679,(R (R Z5805 u43 43) u107 107),Z679,Z679⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7200 u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2501 u128 128),Z3787⟩,⟨⟨Z864,(R Z6739 u4 4),Z864,Z864⟩,⟨Z1821,Z7539,Z1821,Z1821⟩,(R u62 (R u38 Z2789 38) 62),(R (R Z4993 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5373 u26 26) u43 43) u90 90) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1175 71),(R Z6850 u4 4),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2136,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z436,(R (R Z5623 u43 43) u107 107),Z436,Z436⟩,⟨Z1484,Z7011,Z1484,Z1484⟩,(R u62 Z2364 62),Z3596⟩,⟨⟨(R u7 Z716 7),Z6030,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,Z7303,Z1659,Z1659⟩,Z2560,Z3866⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z6757 u4 4),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1857,(R Z7594 u28 28),Z1857,Z1857⟩,(R u120 Z2860 120),Z5037⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R Z5396 u26 26) u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u57 Z1253 57),(R Z6871 u4 4),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2242,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z5678 u43 43) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1553,Z7073,Z1553,Z1553⟩,(R Z2427 u43 43),Z3651⟩,⟨⟨Z754,Z6386,Z754,Z754⟩,⟨Z1726,(R Z7421 u116 116),Z1726,Z1726⟩,Z2632,Z4924⟩,⟨⟨(R u117 Z1053 117),(R (R Z6777 u4 4) u116 116),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u38 Z1925 38),(R Z7693 u28 28),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u57 Z2943 57),(R (R Z5226 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5445 u43 43) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1375,Z6892,Z1375,Z1375⟩,(R (R Z2290 u76 76) u107 107),Z3386⟩,⟨⟨Z631,Z5761,Z631,Z631⟩,⟨Z1588,(R Z7128 u28 28),Z1588,Z1588⟩,Z2458,Z3735⟩,⟨⟨(R Z806 u76 76),(R Z6715 u4 4),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1765,Z7479,Z1765,Z1765⟩,Z2674,(R (R Z4951 u26 26) u90 90)⟩,⟨⟨Z1105,(R Z6801 u4 4),Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R (R Z7746 u28 28) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z2966 57) 62),Z5302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5344 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1146 7),(R Z6830 u4 4),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2074,(R Z7830 u116 116),Z2074,Z2074⟩,Z3071⟩,⟨⟨Z387,(R (R Z5558 u43 43) u107 107),Z387,Z387⟩,⟨(R (R Z1445 u76 76) u84 84),Z6939,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2339,Z3519⟩,⟨⟨Z690,Z5823,Z690,Z690⟩,⟨Z1634,(R Z7217 u28 28),Z1634,Z1634⟩,(R Z2506 u128 128),Z3824⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6743 u4 4),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1829,Z7549,Z1829,Z1829⟩,(R (R Z2848 u53 53) u56 56),Z5001⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5377 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1193 20),(R Z6856 u4 4),(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2162,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨Z473,Z5637,Z473,Z473⟩,⟨(R Z1495 u125 125),(R Z7029 u116 116),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u126 Z2377 126),Z3613⟩,⟨⟨(R u7 Z723 7),(R Z6130 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z7357 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2582,Z3875⟩,⟨⟨(R Z969 u67 67),(R Z6761 u4 4),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1866,(R Z7603 u116 116),Z1866,Z1866⟩,(R u117 Z2866 117),(R (R Z5194 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5402 u26 26) u90 90),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u121 Z1279 121),(R (R Z6876 u4 4) u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2256,Z3319⟩,⟨⟨(R u12 Z547 12),Z5687,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1566,Z7078,Z1566,Z1566⟩,Z2435,Z3670⟩,⟨⟨Z773,(R Z6550 u28 28),Z773,Z773⟩,⟨Z1741,Z7440,Z1741,Z1741⟩,Z2657,Z4935⟩,⟨⟨(R u117 Z1062 117),(R (R Z6783 u4 4) u28 28),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u38 Z1937 38),Z7707,(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u57 Z2948 57),Z5240⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5474 u43 43) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1379,Z6896,Z1379,Z1379⟩,(R Z2294 u76 76),Z3425⟩,⟨⟨Z641,Z5769,Z641,Z641⟩,⟨Z1592,(R Z7133 u28 28),Z1592,Z1592⟩,Z2472,Z3756⟩,⟨⟨(R u1 Z814 1),(R Z6719 u4 4),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z7486 u116 116),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,(R u20 Z2681 20),Z4959⟩,⟨⟨Z1113,(R Z6806 u4 4),Z1113,Z1113⟩,⟨(R u71 Z2010 71),(R Z7760 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R (R Z5318 u26 26) u43 43) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5350 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1161 71),(R (R Z6839 u4 4) u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z7852 u116 116),Z2083,Z2083⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R Z5589 u43 43) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),(R Z6961 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R Z2346 u125 125),Z3531⟩,⟨⟨Z701,Z5846,Z701,Z701⟩,⟨Z1643,Z7244,Z1643,Z1643⟩,(R u121 (R u117 Z2538 117) 121),Z3854⟩,⟨⟨(R Z915 u90 90),(R Z6748 u4 4),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1844 u4 4),(R Z7564 u116 116),(R Z1844 u4 4),(R Z1844 u4 4)⟩,(R u120 (R u117 Z2852 117) 120),Z5020⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5383 u26 26) u43 43) u90 90) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 Z1212 120),(R Z6860 u4 4),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2173,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5665,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1499 u125 125),Z7039,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u126 Z2390 126),Z3618⟩,⟨⟨(R u71 Z739 71),(R Z6286 u116 116),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R Z7401 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2608 u116 116) u118 118),Z3879⟩,⟨⟨(R u20 Z983 20),(R (R Z6769 u4 4) u28 28),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1870 u116 116),Z7623,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R (R (R Z5199 u26 26) u43 43) u90 90) u107 107)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z5410 u26 26) u90 90),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1358,Z6884,Z1358,Z1358⟩,(R u12 Z2260 12),Z3339⟩,⟨⟨Z599,Z5697,Z599,Z599⟩,⟨Z1579,Z7094,Z1579,Z1579⟩,(R Z2448 u107 107),Z3691⟩,⟨⟨Z787,(R Z6622 u116 116),Z787,Z787⟩,⟨Z1754,(R Z7459 u116 116),Z1754,Z1754⟩,(R Z2661 u116 116),(R (R Z4940 u26 26) u90 90)⟩,⟨⟨Z1076,(R Z6789 u4 4),Z1076,Z1076⟩,⟨Z1977,(R Z7725 u116 116),Z1977,Z1977⟩,(R u121 Z2953 121),Z5271⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5494,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1387,Z6900,Z1387,Z1387⟩,Z2310,Z3446⟩,⟨⟨(R Z649 u69 69),Z5777,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1600,Z7147,Z1600,Z1600⟩,Z2481,Z3760⟩,⟨⟨(R u65 Z843 65),(R Z6731 u4 4),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z7512 u28 28),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u117 Z2757 117),(R (R Z4970 u43 43) u107 107)⟩,⟨⟨(R Z1125 u118 118),(R Z6811 u4 4),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2018 71),(R Z7765 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3020 57),(R (R Z5327 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5356 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1169 71),(R (R Z6844 u4 4) u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2119 121),(R Z3120 u128 128)⟩,⟨⟨(R u65 Z427 65),(R (R Z5608 u43 43) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1475,(R Z6995 u28 28),Z1475,Z1475⟩,(R u62 Z2354 62),Z3579⟩,⟨⟨(R u7 Z707 7),(R Z5974 u4 4),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1654 u128 128),(R Z7297 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u121 Z2547 121),Z3861⟩,⟨⟨(R u20 Z926 20),(R Z6752 u4 4),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1849,(R Z7590 u28 28),Z1849,Z1849⟩,(R u120 Z2856 120),(R (R Z5027 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R (R Z5389 u26 26) u43 43) u90 90) u107 107),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u120 Z1224 120),(R Z6865 u4 4),(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2185,(R Z3233 u64 64)⟩,⟨⟨Z493,(R (R Z5672 u43 43) u107 107),Z493,Z493⟩,⟨(R u126 Z1541 126),Z7061,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2404,Z3644⟩,⟨⟨(R u71 Z746 71),Z6338,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,Z7407,Z1706,Z1706⟩,Z2617,Z3883⟩,⟨⟨Z1025,(R Z6773 u4 4),Z1025,Z1025⟩,⟨(R u117 Z1909 117),(R Z7633 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2939 57),(R (R Z5203 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5422 u43 43) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1369,Z6888,Z1369,Z1369⟩,Z2280,Z3378⟩,⟨⟨(R Z623 u5 5),(R (R Z5754 u43 43) u107 107),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1583,Z7103,Z1583,Z1583⟩,(R Z2452 u107 107),Z3710⟩,⟨⟨Z799,Z6690,Z799,Z799⟩,⟨(R Z1761 u102 102),(R Z7466 u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2665,(R (R Z4945 u26 26) u90 90)⟩,⟨⟨Z1088,(R Z6795 u4 4),Z1088,Z1088⟩,⟨(R u7 Z1987 7),(R (R Z7739 u28 28) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2961 121),(R (R Z5284 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R (R Z5512 u43 43) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1391,Z6924,Z1391,Z1391⟩,Z2320,Z3470⟩,⟨⟨Z653,(R (R Z5794 u43 43) u107 107),Z653,Z653⟩,⟨Z1604,Z7158,Z1604,Z1604⟩,Z2487,Z3776⟩,⟨⟨(R u65 Z851 65),(R Z6735 u4 4),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7528 u28 28),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z4982 u43 43) u107 107)⟩,⟨⟨Z1129,(R (R Z6816 u4 4) u116 116),Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z7799,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3033 57),(R (R Z5333 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5340 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1141 7),(R Z6823 u4 4),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2062 120),Z7823,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z369 71),Z5531,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6936 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2332,Z3505⟩,⟨⟨Z682,(R (R Z5806 u43 43) u107 107),Z682,Z682⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7206,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2503 u128 128),Z3799⟩,⟨⟨(R u20 Z877 20),(R Z6740 u4 4),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1823,Z7541,Z1823,Z1823⟩,(R u62 Z2790 62),Z4995⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5374 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1182,(R Z6851 u4 4),Z1182,Z1182⟩,Z2151,(R u62 Z3181 62)⟩,⟨⟨Z440,(R (R Z5624 u43 43) u107 107),Z440,Z440⟩,⟨Z1485,(R Z7014 u116 116),Z1485,Z1485⟩,(R u62 (R u38 Z2365 38) 62),Z3610⟩,⟨⟨(R u7 Z719 7),Z6051,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R Z7305 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2572,Z3868⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6758 u4 4),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1859,(R (R Z7595 u28 28) u116 116),Z1859,Z1859⟩,(R u117 Z2862 117),Z5041⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5397 u26 26) u90 90),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u121 Z1274 121),(R (R Z6872 u4 4) u116 116),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2253,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z5679 u43 43) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1554,Z7074,Z1554,Z1554⟩,Z2429,Z3656⟩,⟨⟨Z758,Z6390,Z758,Z758⟩,⟨(R u38 Z1729 38),(R Z7434 u28 28),(R u38 Z1729 38),(R u38 Z1729 38)⟩,Z2635,(R (R Z4928 u43 43) u107 107)⟩,⟨⟨Z1054,(R Z6779 u4 4),Z1054,Z1054⟩,⟨(R u38 Z1928 38),(R Z7694 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u57 Z2945 57),Z5229⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5449,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1376,Z6893,Z1376,Z1376⟩,(R (R Z2291 u76 76) u107 107),Z3388⟩,⟨⟨Z632,Z5762,Z632,Z632⟩,⟨Z1589,(R Z7129 u28 28),Z1589,Z1589⟩,Z2459,Z3737⟩,⟨⟨(R Z807 u76 76),(R Z6716 u4 4),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1787 u3 3) u43 43),Z7480,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,(R u20 Z2675 20),Z4952⟩,⟨⟨Z1107,(R Z6802 u4 4),Z1107,Z1107⟩,⟨(R u7 Z1996 7),(R Z7754 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z5313 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5345 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1148 7),(R Z6835 u4 4),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2075 120),Z7831,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u1 Z392 1),Z5570,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6942,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R Z2342 u125 125),Z3522⟩,⟨⟨Z695,Z5831,Z695,Z695⟩,⟨Z1637,(R Z7225 u116 116),Z1637,Z1637⟩,Z2507,Z3825⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6744 u4 4),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1830,(R Z7550 u116 116),Z1830,Z1830⟩,(R (R Z2849 u53 53) u56 56),(R (R Z5012 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5380 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1196,(R Z6857 u4 4),Z1196,Z1196⟩,Z2163,(R u126 Z3205 126)⟩,⟨⟨Z484,Z5642,Z484,Z484⟩,⟨(R Z1496 u125 125),(R Z7032 u116 116),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u126 Z2380 126),Z3614⟩,⟨⟨(R u7 Z725 7),Z6154,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),Z7363,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2586,Z3876⟩,⟨⟨(R u20 Z971 20),(R (R Z6762 u4 4) u116 116),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1867 u116 116),Z7608,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u120 Z2914 120),(R (R Z5195 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z5403 u26 26) u90 90),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u121 Z1280 121),(R (R Z6879 u4 4) u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u12 Z2257 12),Z3326⟩,⟨⟨(R u12 Z550 12),Z5692,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1568,Z7086,Z1568,Z1568⟩,Z2437,Z3672⟩,⟨⟨Z774,(R Z6554 u28 28),Z774,Z774⟩,⟨Z1746,(R Z7444 u28 28),Z1746,Z1746⟩,Z2658,(R (R Z4937 u26 26) u90 90)⟩,⟨⟨(R u117 Z1064 117),(R Z6785 u4 4),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u38 Z1945 38),(R Z7710 u116 116),(R u38 Z1945 38),(R u38 Z1945 38)⟩,(R u121 Z2949 121),Z5246⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5476 u43 43) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1381,Z6897,Z1381,Z1381⟩,Z2295,Z3427⟩,⟨⟨Z644,Z5772,Z644,Z644⟩,⟨Z1595,(R (R Z7135 u28 28) u116 116),Z1595,Z1595⟩,(R Z2475 u64 64),Z3757⟩,⟨⟨(R u1 Z817 1),(R Z6720 u4 4),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1792,(R Z7491 u28 28),Z1792,Z1792⟩,(R u20 Z2682 20),Z4960⟩,⟨⟨Z1114,(R Z6807 u4 4),Z1114,Z1114⟩,⟨(R u71 Z2012 71),(R (R Z7761 u28 28) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5321 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5351 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1163 71),(R (R Z6841 u4 4) u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u57 Z2089 57),Z3107⟩,⟨⟨(R u65 Z421 65),Z5592,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u30 30),(R Z6972 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2347 u125 125),Z3545⟩,⟨⟨Z702,Z5855,Z702,Z702⟩,⟨Z1644,(R Z7252 u28 28),Z1644,Z1644⟩,(R u121 Z2541 121),Z3858⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6749 u4 4),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1845,Z7565,Z1845,Z1845⟩,(R u120 (R u117 Z2853 117) 120),(R (R Z5021 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R (R Z5384 u26 26) u43 43) u90 90) u107 107),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u120 Z1217 120),(R (R Z6861 u4 4) u116 116),(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2175,Z3211⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5666,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 Z1530 126),Z7050,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u126 Z2393 126),Z3619⟩,⟨⟨(R u71 Z740 71),(R Z6310 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),Z7402,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2611 u118 118),Z3880⟩,⟨⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R Z6770 u4 4),(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨Z1871,(R Z7628 u116 116),Z1871,Z1871⟩,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R Z5200 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5411 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1363 u28 28),Z6885,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u12 Z2261 12),Z3341⟩,⟨⟨Z609,Z5700,Z609,Z609⟩,⟨Z1580,(R Z7097 u28 28),Z1580,Z1580⟩,(R Z2449 u107 107),Z3696⟩,⟨⟨Z788,(R Z6646 u116 116),Z788,Z788⟩,⟨Z1758,Z7461,Z1758,Z1758⟩,(R Z2662 u116 116),(R (R Z4942 u26 26) u90 90)⟩,⟨⟨Z1077,(R (R Z6791 u4 4) u116 116),Z1077,Z1077⟩,⟨(R u7 Z1981 7),(R Z7728 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2955 121),Z5276⟩⟩,⟨⟨⟨(R u71 Z361 71),Z5498,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1388,Z6906,Z1388,Z1388⟩,Z2316,Z3447⟩,⟨⟨(R Z650 u69 69),Z5778,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1601,(R Z7150 u116 116),Z1601,Z1601⟩,Z2482,Z3762⟩,⟨⟨(R u65 Z845 65),(R Z6732 u4 4),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1814 u67 67),(R Z7522 u28 28),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u117 Z2758 117),Z4973⟩,⟨⟨(R Z1126 u118 118),(R Z6813 u4 4),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2019 71),(R Z7780 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3022 57),(R (R Z5330 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5357 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1171 71),(R (R Z6845 u4 4) u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2126 121),(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R u65 Z428 65),Z5615,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1476,(R Z6996 u28 28),Z1476,Z1476⟩,(R u62 (R u38 Z2356 38) 62),Z3589⟩,⟨⟨(R u7 Z710 7),(R (R Z5990 u4 4) u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1655 u128 128),Z7298,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u121 Z2548 121),Z3862⟩,⟨⟨(R Z943 u3 3),(R Z6753 u4 4),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1851,(R Z7591 u28 28),Z1851,Z1851⟩,(R u120 Z2857 120),(R (R Z5028 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z5390 u26 26) u90 90),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u120 Z1228 120),(R (R Z6867 u4 4) u116 116),(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2186,(R Z3234 u64 64)⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R (R Z5673 u43 43) u107 107),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R u126 Z1542 126),Z7064,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2423 u43 43),Z3645⟩,⟨⟨(R u71 Z748 71),(R Z6342 u116 116),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,Z7408,Z1712,Z1712⟩,Z2619,Z3885⟩,⟨⟨(R Z1044 u5 5),(R Z6774 u4 4),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u117 Z1911 117),(R Z7683 u116 116),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2940 57),(R (R Z5206 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5426,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1372,Z6889,Z1372,Z1372⟩,Z2282,Z3382⟩,⟨⟨(R Z625 u5 5),(R (R Z5755 u43 43) u107 107),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1584,(R Z7105 u116 116),Z1584,Z1584⟩,(R Z2453 u107 107),Z3712⟩,⟨⟨Z800,(R Z6694 u116 116),Z800,Z800⟩,⟨Z1762,Z7469,Z1762,Z1762⟩,Z2668,(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R Z1101 u30 30),(R (R Z6796 u4 4) u28 28),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1990 7),(R Z7742 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2962 121),Z5286⟩⟩,⟨⟨⟨(R u71 Z365 71),Z5516,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1392,Z6925,Z1392,Z1392⟩,Z2323,Z3471⟩,⟨⟨Z654,(R (R Z5796 u43 43) u107 107),Z654,Z654⟩,⟨Z1605,(R Z7165 u116 116),Z1605,Z1605⟩,Z2489,Z3778⟩,⟨⟨(R u65 Z853 65),(R Z6736 u4 4),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,(R (R Z7529 u28 28) u116 116),Z1818,Z1818⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z4986⟩,⟨⟨(R u7 Z1132 7),(R Z6817 u4 4),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,(R Z7801 u116 116),Z2030,Z2030⟩,(R u121 Z3045 121),(R (R Z5334 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5342 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1143 7),(R Z6826 u4 4),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2064 120),(R Z7825 u116 116),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z370 71),Z5545,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6937,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,Z2334,Z3509⟩,⟨⟨Z683,(R (R Z5810 u43 43) u107 107),Z683,Z683⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7211,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2504 u128 128),Z3822⟩,⟨⟨Z897,(R Z6741 u4 4),Z897,Z897⟩,⟨Z1824,(R Z7544 u116 116),Z1824,Z1824⟩,(R u62 (R u38 Z2792 38) 62),Z4996⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5375 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1184,(R Z6852 u4 4),Z1184,Z1184⟩,Z2157,(R u62 Z3182 62)⟩,⟨⟨(R u12 Z453 12),Z5625,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1487,Z7017,Z1487,Z1487⟩,(R u62 Z2367 62),Z3611⟩,⟨⟨(R u7 Z720 7),(R Z6062 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z7323,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2576,Z3873⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6759 u4 4),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1862,Z7598,Z1862,Z1862⟩,(R u117 Z2863 117),Z5050⟩⟩,⟨⟨⟨Z287,(R (R Z5398 u26 26) u90 90),Z287,Z287⟩,⟨(R u121 Z1276 121),(R Z6874 u4 4),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2254,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z5682,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨Z1557,Z7075,Z1557,Z1557⟩,Z2430,Z3663⟩,⟨⟨(R u12 Z770 12),(R Z6538 u28 28),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1736,Z7436,Z1736,Z1736⟩,Z2652,Z4930⟩,⟨⟨(R u117 Z1056 117),(R Z6780 u4 4),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u38 Z1931 38),(R (R Z7695 u28 28) u116 116),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u57 Z2946 57),Z5234⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5453,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1377,Z6894,Z1377,Z1377⟩,(R (R Z2292 u76 76) u107 107),Z3390⟩,⟨⟨Z635,Z5767,Z635,Z635⟩,⟨Z1590,(R Z7130 u28 28),Z1590,Z1590⟩,Z2461,Z3750⟩,⟨⟨(R Z809 u76 76),(R Z6717 u4 4),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1788 u3 3),(R Z7481 u116 116),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u20 Z2676 20),Z4953⟩,⟨⟨Z1108,(R Z6803 u4 4),Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R (R Z7757 u28 28) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z5314 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5346 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1149 7),(R Z6836 u4 4),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2076 120),(R Z7838 u116 116),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u1 Z398 1),Z5576,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R Z6949 u28 28),Z1447,Z1447⟩,(R Z2344 u125 125),Z3524⟩,⟨⟨Z699,Z5838,Z699,Z699⟩,⟨Z1638,Z7240,Z1638,Z1638⟩,(R u57 Z2509 57),Z3830⟩,⟨⟨(R Z913 u84 84),(R Z6745 u4 4),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1832,(R Z7559 u116 116),Z1832,Z1832⟩,(R Z2850 u56 56),Z5014⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5381 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1199 20),(R Z6858 u4 4),(R u20 Z1199 20),(R u20 Z1199 20)⟩,Z2164,(R u126 Z3206 126)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5646,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1497 u125 125),Z7037,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u126 Z2384 126),Z3615⟩,⟨⟨(R u71 Z733 71),(R Z6162 u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R Z7368 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2596,Z3877⟩,⟨⟨(R u20 Z974 20),(R Z6764 u4 4),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1868 u116 116),Z7614,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R Z5196 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z5406 u26 26) u90 90),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R Z1282 u90 90),(R (R Z6881 u4 4) u116 116),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u12 Z2258 12),Z3333⟩,⟨⟨(R u12 Z553 12),Z5693,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1574,Z7091,Z1574,Z1574⟩,Z2441,Z3675⟩,⟨⟨(R u12 Z777 12),(R (R Z6562 u28 28) u116 116),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1752,(R Z7448 u28 28),Z1752,Z1752⟩,Z2659,(R (R Z4938 u26 26) u90 90)⟩,⟨⟨(R u117 Z1067 117),(R Z6786 u4 4),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u38 Z1949 38),Z7713,(R u38 Z1949 38),(R u38 Z1949 38)⟩,(R u121 Z2951 121),Z5253⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5480 u43 43) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1384,Z6898,Z1384,Z1384⟩,Z2299,Z3430⟩,⟨⟨(R Z646 u69 69),Z5773,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1597,Z7145,Z1597,Z1597⟩,(R Z2477 u64 64),Z3758⟩,⟨⟨(R u1 Z823 1),(R Z6724 u4 4),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1794,Z7498,Z1794,Z1794⟩,(R u20 Z2686 20),Z4965⟩,⟨⟨Z1116,(R (R Z6808 u4 4) u28 28),Z1116,Z1116⟩,⟨(R u71 Z2013 71),(R Z7763 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3018,(R (R Z5322 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5353 u26 26) u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z1165 71),(R (R Z6842 u4 4) u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2115 121),(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u65 Z422 65),Z5593,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1471 u30 30),(R Z6982 u28 28),(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2348,Z3572⟩,⟨⟨Z703,Z5856,Z703,Z703⟩,⟨Z1646,(R Z7253 u28 28),Z1646,Z1646⟩,(R u121 Z2542 121),Z3859⟩,⟨⟨Z917,(R Z6750 u4 4),Z917,Z917⟩,⟨Z1846,(R Z7578 u28 28),Z1846,Z1846⟩,(R u120 (R u117 Z2854 117) 120),(R (R Z5022 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R (R (R Z5385 u26 26) u43 43) u90 90) u107 107),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1222,(R Z6863 u4 4),Z1222,Z1222⟩,Z2177,Z3231⟩,⟨⟨(R Z491 u90 90),Z5667,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1535 126),(R Z7058 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2396 u102 102),Z3620⟩,⟨⟨(R u71 Z742 71),Z6329,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z7403,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2612 u116 116) u118 118),Z3881⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z6771 u4 4),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨(R u38 Z1873 38),(R Z7630 u116 116),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R Z5201 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5417 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1364 u28 28),Z6886,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u12 Z2262 12),Z3373⟩,⟨⟨(R Z620 u5 5),Z5701,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1581,Z7099,Z1581,Z1581⟩,(R Z2450 u107 107),Z3707⟩,⟨⟨Z794,Z6674,Z794,Z794⟩,⟨(R Z1759 u102 102),Z7463,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R Z2663 u116 116),(R (R (R (R Z4943 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨Z1079,(R Z6793 u4 4),Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R Z7733 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2956 121),(R (R Z5278 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z5502,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1389,(R Z6922 u28 28),Z1389,Z1389⟩,Z2318,Z3449⟩,⟨⟨(R Z651 u69 69),Z5782,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1602,Z7153,Z1602,Z1602⟩,Z2484,Z3763⟩,⟨⟨(R u65 Z847 65),(R Z6733 u4 4),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z7523 u28 28),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u117 Z2761 117),Z4977⟩,⟨⟨(R Z1127 u118 118),(R Z6814 u4 4),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2021 71),(R Z7792 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3029 57),(R (R (R (R Z5331 u26 26) u43 43) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5361 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1172 71),(R (R (R Z6846 u4 4) u28 28) u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2128 121),(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u65 Z430 65),(R (R Z5617 u43 43) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1479,(R (R Z6999 u28 28) u116 116),Z1479,Z1479⟩,(R u62 Z2360 62),Z3591⟩,⟨⟨(R u7 Z713 7),(R Z6014 u4 4),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1656 u128 128),Z7299,(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u121 (R u117 Z2550 117) 121),Z3863⟩,⟨⟨Z958,(R (R Z6754 u4 4) u28 28),Z958,Z958⟩,⟨Z1853,(R Z7592 u28 28),Z1853,Z1853⟩,(R u120 Z2858 120),Z5030⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5391 u26 26) u90 90),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1229 u84 84),(R Z6868 u4 4),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2187,Z3257⟩,⟨⟨Z531,(R (R Z5674 u43 43) u107 107),Z531,Z531⟩,⟨(R u126 Z1546 126),Z7068,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2425,Z3647⟩,⟨⟨(R u71 Z749 71),(R Z6362 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u38 Z1723 38),Z7410,(R u38 Z1723 38),(R u38 Z1723 38)⟩,Z2620,Z3886⟩,⟨⟨(R (R Z1046 u5 5) u53 53),(R Z6775 u4 4),(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,⟨(R u117 Z1914 117),(R Z7688 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2941 57),(R (R Z5207 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5434 u43 43) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1373,Z6890,Z1373,Z1373⟩,Z2285,Z3384⟩,⟨⟨Z628,(R (R Z5759 u43 43) u107 107),Z628,Z628⟩,⟨Z1585,Z7114,Z1585,Z1585⟩,Z2454,Z3713⟩,⟨⟨Z804,(R Z6702 u116 116),Z804,Z804⟩,⟨(R Z1763 u102 102),(R Z7472 u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2669,(R (R Z4947 u26 26) u90 90)⟩,⟨⟨Z1103,(R Z6798 u4 4),Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R Z7743 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2963 121),Z5292⟩⟩,⟨⟨⟨(R u71 Z366 71),Z5519,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1393,Z6928,Z1393,Z1393⟩,Z2325,Z3473⟩,⟨⟨Z657,(R (R Z5800 u43 43) u107 107),Z657,Z657⟩,⟨Z1606,(R Z7168 u116 116),Z1606,Z1606⟩,Z2491,Z3780⟩,⟨⟨(R u65 Z854 65),(R Z6737 u4 4),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,Z7534,Z1819,Z1819⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z4990⟩,⟨⟨(R u7 Z1135 7),(R Z6818 u4 4),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u38 Z2041 38),Z7808,(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R u121 Z3046 121),(R (R Z5335 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22550 ok22550)
