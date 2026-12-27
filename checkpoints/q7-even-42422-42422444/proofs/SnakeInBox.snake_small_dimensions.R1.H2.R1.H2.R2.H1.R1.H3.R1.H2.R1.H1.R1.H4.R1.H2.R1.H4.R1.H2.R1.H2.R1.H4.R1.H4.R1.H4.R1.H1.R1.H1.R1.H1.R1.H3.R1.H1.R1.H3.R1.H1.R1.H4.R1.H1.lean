import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s28701 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080949679992307736) (lf 90117) (lf 90117)) (node (lf 55528357437477) (lf 1053942375476953142) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979623499) (lf 7969732118148251156512) (lf 58829979623499) (lf 58829979623499)) (lf 132507192058031)) (node (node (lf 1155085) (lf 100066027552796) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 1117009263874310228) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406036) (lf 972891881070067792) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16376496348)) (node (node (lf 1220629) (lf 123151745466408) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 134703463465030) (lf 135802102669479) (lf 135802102669479)) (lf 53332690034775) (lf 3162407)) (node (node (lf 990879889489084564) (lf 126456722931776) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115691323553) (lf 6493974571253223391252) (lf 106115691323553) (lf 106115691323553)) (lf 1071983720075411622) (lf 3408225))) (node (node (node (lf 1138823) (lf 15435874328) (lf 1138823) (lf 1138823)) (node (lf 10847144912193109418018) (lf 954868679890862144) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1495239061920055308) (lf 8191102056431446442020) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 132507191877809)) (node (node (lf 647199) (lf 85768618442780) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 1053965465221365856) (lf 11879702699) (lf 11879702699)) (lf 66526963769431) (lf 3195139)) (node (node (lf 10256632915856673923090) (lf 1117019159478976552) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 136352328261814) (lf 6272559594774731063308) (lf 136352328261814) (lf 136352328261814)) (lf 139652943790238) (lf 3244351)) (node (node (lf 10805829783) (lf 704588) (lf 10805829783) (lf 10805829783)) (node (lf 15235342531) (lf 7231916391796985692180) (lf 15235342531) (lf 15235342531)) (lf 7584129065) (lf 3285391))) (node (node (node (lf 1409392645) (lf 116554004594712) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 123151745466440) (lf 1400875) (lf 1400875)) (node (lf 101553310987325458780586000) (lf 828759099599880230) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2023603)) (node (node (lf 3288473613) (lf 12885426216) (lf 3288473613) (lf 3288473613)) (node (lf 91882494582086001678942224) (lf 134702523580428) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 103972048106303450790821912) (lf 3195149)) (node (node (lf 5972959257) (lf 139649520484396) (lf 5972959257) (lf 5972959257)) (node (lf 1564735) (lf 7231817308207136849932) (lf 1564735) (lf 1564735)) (lf 123709622460577) (lf 3342667)) (node (node (lf 87046200935750735069642768) (lf 139652204838996) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14228693124) (lf 7010501420816051503126) (lf 14228693124) (lf 14228693124)) (lf 1630361895557480490) (lf 3416479))) (node (node (node (lf 2751668241) (lf 131948912345112) (lf 2751668241) (lf 2751668241)) (node (lf 3020251173) (lf 1144042956669141064) (lf 3020251173) (lf 3020251173)) (node (lf 14698569923) (lf 972878685991010346) (lf 14698569923) (lf 14698569923)) (lf 17114800375)) (node (node (lf 1543675923) (lf 105557948629032) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 1103473179177041956) (lf 1466419) (lf 1466419)) (lf 121510733439179) (lf 3227927)) (node (node (lf 18143888236557) (lf 116560447045686) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117039) (lf 8191246158425383026700) (lf 140200686117039) (lf 140200686117039)) (lf 1603336999258325028) (lf 3408215)) (node (node (lf 1008911880453079184) (lf 131956428636256) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 48933703852103) (lf 7305793441184017317910) (lf 48933703852103) (lf 48933703852103)) (lf 16175177901) (lf 14630469643)))) (node (node (node (node (lf 155659) (lf 123151745089560) (lf 155659) (lf 155659)) (node (lf 94569074278532) (lf 1116992771199778870) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385788735498) (lf 882806692772347936) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140203773452463)) (node (node (lf 81000834017446539126980612) (lf 116558702215196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693858444) (lf 123152013983830) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775721031) (lf 7674737351848366751806) (lf 52232775721031) (lf 52232775721031)) (lf 1720444884563640382)) (node (node (lf 117108525670547) (lf 136347495612456) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642742935) (lf 1103489673596534846) (lf 105015642742935) (lf 105015642742935)) (lf 69825364451415) (lf 3309863)) (node (node (lf 1302559) (lf 622664) (lf 1302559) (lf 1302559)) (node (lf 106115624206496) (lf 7674566191972782178324) (lf 106115624206496) (lf 106115624206496)) (lf 7584145509) (lf 3514795))) (node (node (node (lf 1204363) (lf 17046683672) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 1008911876358930496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449747535) (lf 7305703376888051138596) (lf 7449747535) (lf 7449747535)) (lf 1085498367919390896)) (node (node (lf 1187975) (lf 1008892084881113116) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 9372063005305799114848) (lf 11745452199) (lf 11745452199)) (lf 66526426882073) (lf 3318163)) (node (node (lf 819742003734659206) (lf 105564659515436) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819259563) (lf 7231790286609372577804) (lf 12819259563) (lf 12819259563)) (lf 53332689952801) (lf 3350935)) (node (node (lf 12819095707) (lf 15435874380) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021443) (lf 936849887495585812) (lf 55531042021443) (lf 55531042021443)) (lf 8121098313) (lf 3359091))) (node (node (node (lf 4630814725) (lf 119852807929880) (lf 4630814725) (lf 4630814725)) (node (lf 10994736874783047434250) (lf 139646433149000) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16107962577) (lf 882806693175001126) (lf 16107962577) (lf 16107962577)) (lf 1108019663920054450)) (node (node (lf 663569) (lf 704552) (lf 663569) (lf 663569)) (node (lf 132503030849709) (lf 1103496267310956556) (lf 132503030849709) (lf 132503030849709)) (lf 136354476007636) (lf 3162383)) (node (node (lf 10404368998033204142090) (lf 94564711465004) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 69823216672815) (lf 7231844329804901122060) (lf 69823216672815) (lf 69823216672815)) (lf 1013431976446263456) (lf 3490125)) (node (node (lf 87046201075363972785569808) (lf 15435874390) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12027664488512367419458) (lf 6494001593950499291158) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 130307900137643) (lf 3441023))) (node (node (node (lf 1188989885655154692) (lf 1144042956669141016) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 3288702989) (lf 136347495612492) (lf 3288702989) (lf 3288702989)) (node (lf 48933972254741) (lf 8191246178216592326704) (lf 48933972254741) (lf 48933972254741)) (lf 17114783927)) (node (node (lf 1812127763) (lf 6711476264) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 1103489671851704356) (lf 12282388643) (lf 12282388643)) (lf 122610245001371) (lf 3162395)) (node (node (lf 18143888187405) (lf 12214632502) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325175) (lf 6493929535256949604372) (lf 17114325175) (lf 17114325175)) (lf 6912794663) (lf 3277145)) (node (node (lf 2885984291) (lf 15704342628) (lf 2885984291) (lf 2885984291)) (node (lf 598087) (lf 8781587010278994346006) (lf 598087) (lf 598087)) (lf 62129856897071) (lf 15704612970)))) (node (node (node (node (lf 548883) (lf 864785690750451736) (lf 548883) (lf 548883)) (node (lf 30239321546787) (lf 9371981917422762115126) (lf 30239321546787) (lf 30239321546787)) (node (lf 128657491845258) (lf 7674728328156437577760) (lf 128657491845258) (lf 128657491845258)) (lf 1144045712696983726)) (node (node (lf 702640716170477700) (lf 128653330300956) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4228259887) (lf 1117021358502264918) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151174) (lf 7674755369545411149892) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140204310257855)) (node (node (lf 116558232961156) (lf 1080987063388209192) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925158) (lf 1103503967650562116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 140202833862875) (lf 3244331)) (node (node (lf 6375612447) (lf 15033172040) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 7010501419716539875348) (lf 5033730115) (lf 5033730115)) (lf 8121098343) (lf 3506533))) (node (node (node (lf 1597587) (lf 5100863512) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 136347495530568) (lf 2751782949) (lf 2751782949)) (node (lf 6375989319) (lf 972878685588357156) (lf 6375989319) (lf 6375989319)) (lf 811091)) (node (node (lf 1433739) (lf 8855446047466539712540) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 1117024657037197412) (lf 16040452263) (lf 16040452263)) (lf 66526426865737) (lf 3383707)) (node (node (lf 819742003734659206) (lf 11543429164) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12752142506) (lf 7969660049559096819724) (lf 12752142506) (lf 12752142506)) (lf 12986944728738332016672) (lf 3227975)) (node (node (lf 14966841503) (lf 14227783764) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 6493974572352735019030) (lf 55531042086981) (lf 55531042086981)) (lf 13282160192310947151912) (lf 3252619))) (node (node (node (lf 11074183301) (lf 139646433148952) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 123152013983816) (lf 15772000427) (lf 15772000427)) (node (lf 131956429430928) (lf 972878685722574886) (lf 131956429430928) (lf 131956429430928)) (lf 8523817079)) (node (node (lf 10805715085) (lf 15435874344) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833297) (lf 1103489670777962516) (lf 132503030833297) (lf 132503030833297)) (lf 1794139) (lf 3293455)) (node (node (lf 10537361555) (lf 954857684774584364) (lf 10537361555) (lf 10537361555)) (node (lf 11732696719070564040734) (lf 828753600296828940) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 7181475939) (lf 3293521)) (node (node (lf 106113677893777) (lf 17046683734) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027736550504854511682) (lf 6494019608349008805910) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 129207851638955) (lf 4832034827))) (node (node (node (lf 106507) (lf 85766739132444) (lf 106507) (lf 106507)) (node (lf 130304007577771) (lf 1117021358502264908) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510599237843) (lf 891820490707484740) (lf 121510599237843) (lf 121510599237843)) (lf 136905775325369)) (node (node (lf 12013707411) (lf 136347495497768) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 1103512761596231716) (lf 1499191) (lf 1499191)) (lf 990912328639266970) (lf 3293467)) (node (node (lf 88521223397525) (lf 139650191573046) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200551833759) (lf 7969669061156398088212) (lf 140200551833759) (lf 140200551833759)) (lf 131407143526567) (lf 3473755)) (node (node (lf 12013838499) (lf 128658296356966) (lf 12013838499) (lf 12013838499)) (node (lf 598085) (lf 7231844337501482516506) (lf 598085) (lf 598085)) (lf 110620845065368920025317422) (lf 136348502523976)))) (node (node (node (node (lf 1138821) (lf 622616) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 105559827742784) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 6494001601647080685604) (lf 42336231399437) (lf 42336231399437)) (lf 62129856716849)) (node (node (lf 253969) (lf 864776895194464284) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 1144034160576069722) (lf 7449468971) (lf 7449468971)) (node (lf 48934106603593) (lf 8191291226307494019142) (lf 48934106603593) (lf 48934106603593)) (lf 140204243140798)) (node (node (lf 30238650343447) (lf 131948912345128) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 5682263784414951669772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 139653010940122) (lf 3244337)) (node (node (lf 4228112407) (lf 16107044936) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 828753600833699860) (lf 14161584323) (lf 14161584323)) (lf 8121016361) (lf 3441003))) (node (node (node (lf 106501) (lf 6711476248) (lf 106501) (lf 106501)) (node (lf 3288670245) (lf 1053958868151468104) (lf 3288670245) (lf 3288670245)) (node (lf 53331750395977) (lf 8191264186018032074788) (lf 53331750395977) (lf 53331750395977)) (lf 2007251)) (node (node (lf 783713206245867654) (lf 94562832187432) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 35737416605737) (lf 1103466580496564236) (lf 35737416605737) (lf 35737416605737)) (lf 53332287234073) (lf 3260681)) (node (node (lf 48930482233367) (lf 126455380754476) (lf 48930482233367) (lf 48930482233367)) (node (lf 104465551409306) (lf 6272568601973985820684) (lf 104465551409306) (lf 104465551409306)) (lf 123710025179297) (lf 3162443)) (node (node (lf 53328528777241) (lf 126458065109076) (lf 53328528777241) (lf 53328528777241)) (node (lf 116561454579844) (lf 7969714098252183502870) (lf 116561454579844) (lf 116561454579844)) (lf 61030076604459) (lf 3449251))) (node (node (node (lf 1368199) (lf 123152013983768) (lf 1368199) (lf 1368199)) (node (lf 8633859947400709554314) (lf 128649974808648) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839151123) (lf 7674737338654227218470) (lf 5839151123) (lf 5839151123)) (lf 8523800663)) (node (node (lf 14027071633) (lf 17046683688) (lf 14027071633) (lf 14027071633)) (node (lf 1080961229026328720) (lf 1103489671180615706) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1558297154224209946) (lf 3227925)) (node (node (lf 14698111123) (lf 1053936877918928940) (lf 14698111123) (lf 14698111123)) (node (lf 17114341567) (lf 7969786150348663422988) (lf 17114341567) (lf 17114341567)) (lf 15504007331) (lf 3424597)) (node (node (lf 864779649745649808) (lf 136354072559706) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 126457193447558) (lf 7969786155846221561878) (lf 126457193447558) (lf 126457193447558)) (lf 1062978719843958954) (lf 126452897726504))) (node (node (node (lf 1155211) (lf 1035913683047612444) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 116554944135252) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237829) (lf 936857586492899398) (lf 121510599237829) (lf 121510599237829)) (lf 136905573990584)) (node (node (lf 14161207443) (lf 131948912148520) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 1103512761730449446) (lf 101717107957911) (lf 101717107957911)) (lf 15101305045) (lf 3244321)) (node (node (lf 88521223348365) (lf 12885606464) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356162593) (lf 7305604288900155785236) (lf 35738356162593) (lf 35738356162593)) (lf 131407143297191) (lf 3244383)) (node (node (lf 15235080355) (lf 136355548954736) (lf 15235080355) (lf 15235080355)) (node (lf 729161) (lf 972878684917268506) (lf 729161) (lf 729161)) (lf 132507192090855) (lf 85767678558232))))) (node (node (node (node (node (lf 155653) (lf 327704) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 1116992771199696950) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979639883) (lf 828753601639006240) (lf 58829979639883) (lf 58829979639883)) (lf 140203907735727)) (node (node (lf 42334217805837) (lf 105563585773596) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907620) (lf 9371999948313946046548) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9002984002601856041108) (lf 999913478834339920) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2089087)) (node (node (lf 46731190542357) (lf 6711590952) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669463) (lf 134703731900490) (lf 135802102669463) (lf 135802102669463)) (lf 69825498701915) (lf 3211559)) (node (node (lf 990879889489084556) (lf 128655746220096) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115288670369) (lf 828750302298767380) (lf 106115288670369) (lf 106115288670369)) (lf 1108012517094375590) (lf 3440993))) (node (node (node (lf 1204359) (lf 15704342552) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 8634031095177303195712) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465227) (lf 7305676355290286866468) (lf 5436465227) (lf 5436465227)) (lf 132507057660081)) (node (node (lf 647215) (lf 1144000075715379228) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 1144037459110953056) (lf 11879702695) (lf 11879702695)) (lf 53332287348761) (lf 3227907)) (node (node (lf 10256777031044749778962) (lf 1117021358502264872) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 16644513974) (lf 6493920523659648335884) (lf 16644513974) (lf 16644513974)) (lf 1843297) (lf 3277119)) (node (node (lf 12819112095) (lf 14630469708) (lf 12819112095) (lf 12819112095)) (node (lf 14161633475) (lf 7674638249566820237332) (lf 14161633475) (lf 14161633475)) (lf 8121000009) (lf 3309935))) (node (node (node (lf 2483134469) (lf 1008922871206674456) (lf 2483134469) (lf 2483134469)) (node (lf 10994466657705893576714) (lf 6711590984) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 101553901283135817486237712) (lf 7305703377987562766374) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1859795)) (node (node (lf 5435957261) (lf 589864) (lf 5435957261) (lf 5435957261)) (node (lf 91882494649641645491159056) (lf 1103486371706159116) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 103972048137830297584074776) (lf 3244301)) (node (node (lf 1269787) (lf 7822239236948668891180) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 7305604284502109274124) (lf 69823350956087) (lf 69823350956087)) (lf 1013431976714764496) (lf 3375437)) (node (node (lf 87046201075363972919820312) (lf 14630469718) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1630279) (lf 7231862349700968775702) (lf 1630279) (lf 1630279)) (lf 13355938164155175485482) (lf 3359103))) (node (node (node (lf 4899151889) (lf 139646433263640) (lf 4899151889) (lf 4899151889)) (node (lf 24741897609229) (lf 1144046255204073544) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 7453367404769078444074) (lf 14698569875) (lf 14698569875)) (lf 16712130791)) (node (node (lf 1812111379) (lf 105558217064488) (lf 1812111379) (lf 1812111379)) (node (lf 3691405347) (lf 1103475378200330276) (lf 3691405347) (lf 3691405347)) (lf 121510733373595) (lf 3277079)) (node (node (lf 2214830107) (lf 12214517814) (lf 2214830107) (lf 2214830107)) (node (lf 140200686117023) (lf 5903633724897170210836) (lf 140200686117023) (lf 140200686117023)) (lf 1892455) (lf 3424599)) (node (node (lf 1008911880453062800) (lf 136354475212896) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5436416071) (lf 7674728322658879438870) (lf 5436416071) (lf 5436416071)) (lf 131957302050988) (lf 1138788)))) (node (node (node (node (lf 286731) (lf 131948911853592) (lf 286731) (lf 286731)) (node (lf 11074289796) (lf 1144014369366655030) (lf 11074289796) (lf 11074289796)) (node (lf 129207314768067) (lf 936849888300892192) (lf 129207314768067) (lf 129207314768067)) (lf 1080995317913796782)) (node (node (lf 95118293082253) (lf 10469687324) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 1080987063388209238) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 7674737355146901635140) (lf 52232775720983) (lf 52232775720983)) (lf 1720444884563509310)) (node (node (lf 117108525670533) (lf 1144034160575987752) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322647) (lf 1103492972534120516) (lf 135802505322647) (lf 135802505322647)) (lf 105784551419033653416149022) (lf 3326247)) (node (node (lf 2214846491) (lf 14227767368) (lf 2214846491) (lf 2214846491)) (node (lf 106115221553312) (lf 7969714097152671875092) (lf 106115221553312) (lf 106115221553312)) (lf 8121016421) (lf 3375461))) (node (node (node (lf 1335435) (lf 105558888153112) (lf 1335435) (lf 1335435)) (node (lf 1035927981531652230) (lf 8855446067257749012544) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5302214727) (lf 7969786163542802956324) (lf 5302214727) (lf 5302214727)) (lf 132507124760752)) (node (node (lf 1302673) (lf 1144000075715493916) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 1080990361923141732) (lf 12819226795) (lf 12819226795)) (lf 53332287332425) (lf 3326211)) (node (node (lf 86871553228934) (lf 11543314476) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819259547) (lf 7305577262904345001996) (lf 12819259547) (lf 12819259547)) (lf 53332287299617) (lf 3195205)) (node (node (lf 14966579355) (lf 15704342604) (lf 14966579355) (lf 14966579355)) (node (lf 46734412161093) (lf 7674728321559367811092) (lf 46734412161093) (lf 46734412161093)) (lf 8121098281) (lf 3391859))) (node (node (node (lf 10000375941) (lf 123151745466392) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 1008926169741606984) (lf 11745468587) (lf 11745468587)) (node (lf 15034097808) (lf 891813892429758502) (lf 15034097808) (lf 15034097808)) (lf 2040053)) (node (node (lf 3288604689) (lf 14630469672) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607919) (lf 1103503963892465676) (lf 132504104607919) (lf 132504104607919)) (lf 16644776148) (lf 3211535)) (node (node (lf 10404368998033136959498) (lf 1053936877918847020) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11732417495893667069982) (lf 7305631306099873546252) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1013430876934635680) (lf 3178833)) (node (node (lf 106113677910173) (lf 15704342614) (lf 106113677910173) (lf 106113677910173)) (node (lf 12027736546106405347394) (lf 828753600967917590) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 131407411962059) (lf 3473791))) (node (node (node (lf 1188989886728896516) (lf 1144050653250650136) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 3020201997) (lf 139646433149004) (lf 3020201997) (lf 3020201997)) (node (lf 1531272257522516036) (lf 7674755358550294872112) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 16577781943)) (node (node (lf 3422773267) (lf 126450682888232) (lf 3422773267) (lf 3422773267)) (node (lf 12282388627) (lf 1103490771363348516) (lf 12282388627) (lf 12282388627)) (lf 999920078253867210) (lf 3195163)) (node (node (lf 2214830101) (lf 128655075131446) (lf 2214830101) (lf 2214830101)) (node (lf 17114325167) (lf 828744804740546580) (lf 17114325167) (lf 17114325167)) (lf 61029808365639) (lf 3359067)) (node (node (lf 2886000675) (lf 16107044964) (lf 2886000675) (lf 2886000675)) (node (lf 5436416069) (lf 8191327228716233981974) (lf 5436416069) (lf 5436416069)) (lf 69826572574767) (lf 16644104312)))) (node (node (node (node (lf 548899) (lf 1008900880973791256) (lf 548899) (lf 548899)) (node (lf 56627600613411) (lf 9150639002936354357302) (lf 56627600613411) (lf 56627600613411)) (node (lf 1053962173196812426) (lf 8191237162221244547104) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1974385)) (node (node (lf 774698310208405636) (lf 131951865233436) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449485359) (lf 1144042956669141078) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 7969930296323065118788) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140203773386943)) (node (node (lf 954848892909928580) (lf 1144037459110920232) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 1103512763743715396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 123710025195679) (lf 3309867)) (node (node (lf 2080595991) (lf 819272) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 7969732111551181389844) (lf 5033746499) (lf 5033746499)) (lf 7584145481) (lf 3309929))) (node (node (node (lf 1597603) (lf 116553870278680) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 139646433067080) (lf 3288670247) (lf 3288670247)) (node (lf 7449731143) (lf 8191210142822503530532) (lf 7449731143) (lf 7449731143)) (lf 1666396739890462770)) (node (node (lf 1302663) (lf 9371954881531346681884) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 9150666050922397696102) (lf 16040583343) (lf 16040583343)) (lf 48933972287513) (lf 3178761)) (node (node (lf 18143619768341) (lf 119858310889516) (lf 18143619768341) (lf 18143619768341)) (node (lf 12752142490) (lf 8191020978444014092300) (lf 12752142490) (lf 12752142490)) (lf 123710025212121) (lf 3260743)) (node (node (lf 8191210140627843104918) (lf 119860995244116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042021381) (lf 828750302432985110) (lf 55531042021381) (lf 55531042021381)) (lf 13282196226605658472488) (lf 3375481))) (node (node (node (lf 13221666949) (lf 1008926169741606936) (lf 13221666949) (lf 13221666949)) (node (lf 11745452195) (lf 1035951066443415624) (lf 11745452195) (lf 11745452195)) (node (lf 5839167571) (lf 999900283486847014) (lf 5839167571) (lf 5839167571)) (lf 8121147479)) (node (node (lf 11879456909) (lf 15704342568) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607889) (lf 1103496267847827476) (lf 132504104607889) (lf 132504104607889)) (lf 52232909840411) (lf 3326223)) (node (node (lf 120407060603027) (lf 8634031084182186917932) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575607) (lf 7305676342096147333132) (lf 12953575607) (lf 12953575607)) (lf 7181492323) (lf 3342673)) (node (node (lf 123705863938193) (lf 123159932829786) (lf 123705863938193) (lf 123705863938193)) (node (lf 13356253318) (lf 7231889371298733047830) (lf 13356253318) (lf 13356253318)) (lf 1071986469458690250) (lf 327691))) (node (node (node (lf 221195) (lf 85767678656540) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 1144042956669141068) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530437) (lf 936856486981271620) (lf 119311307530437) (lf 119311307530437)) (lf 136905708437720)) (node (node (lf 14161191059) (lf 139646433034280) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 134702523793446) (lf 34638307581975) (lf 34638307581975)) (lf 15101305051) (lf 3326235)) (node (node (lf 88521223397517) (lf 12885491776) (lf 88521223397517) (lf 88521223397517)) (node (lf 9371810785588483047582) (lf 6051225691885624573972) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 127008828350631) (lf 3490139)) (node (node (lf 15235063971) (lf 136354877866086) (lf 15235063971) (lf 15235063971)) (node (lf 5973352521) (lf 7305631313796454940698) (lf 5973352521) (lf 5973352521)) (lf 110621361578709332567638062) (lf 85764591550488)))) (node (node (node (node (lf 1204357) (lf 704536) (lf 1204357) (lf 1204357)) (node (lf 10846928735012546469922) (lf 1053947873035092032) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 44535388872717) (lf 828753601907441700) (lf 44535388872717) (lf 44535388872717)) (lf 7583965233)) (node (node (lf 385041) (lf 864776896133988380) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 9150639022727563657306) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882133) (lf 8781587036667273412678) (lf 66526426882133) (lf 66526426882133)) (lf 140203706269886)) (node (node (lf 47830836387863) (lf 136347495727144) (lf 47830836387863) (lf 47830836387863)) (node (lf 136902151184567) (lf 5903624713299868942348) (lf 136902151184567) (lf 136902151184567)) (lf 123160269373598) (lf 3309873)) (node (node (lf 6375596055) (lf 16643981384) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 7969741118750436147220) (lf 15235326147) (lf 15235326147)) (lf 6912811049) (lf 3457387))) (node (node (node (lf 172037) (lf 128649974579224) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 1117009263874179144) (lf 3288670245) (lf 3288670245)) (node (lf 62127843418185) (lf 8191327236412815376420) (lf 62127843418185) (lf 62127843418185)) (lf 2007219)) (node (node (lf 1187857) (lf 94563100622888) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 1103469879031496716) (lf 62125695672361) (lf 62125695672361)) (lf 66526963769369) (lf 3293449)) (node (node (lf 5972893719) (lf 128654404042796) (lf 5972893719) (lf 5972893719)) (node (lf 532525) (lf 6493929530858903093260) (lf 532525) (lf 532525)) (lf 123710025113761) (lf 3195211)) (node (node (lf 53330676293661) (lf 128657088397396) (lf 53330676293661) (lf 53330676293661)) (node (lf 13222035588) (lf 6125057705276382412822) (lf 13222035588) (lf 13222035588)) (lf 58830516477995) (lf 3506553))) (node (node (node (lf 1630343) (lf 1035951066443415576) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 136347495727176) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 8781587019075087368230) (lf 14698586323) (lf 14698586323)) (lf 8523800631)) (node (node (lf 14027202705) (lf 100060390408232) (lf 14027202705) (lf 14027202705)) (node (lf 8855301943827497320592) (lf 1103472079396962336) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1558295504352788506) (lf 3277077)) (node (node (lf 8043492070650799079562) (lf 105565330604086) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691372719) (lf 882806691430170636) (lf 106115691372719) (lf 106115691372719)) (lf 15772442819) (lf 3473749)) (node (node (lf 1008894837821505680) (lf 139652607492186) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535120453701) (lf 882806692101259286) (lf 44535120453701) (lf 44535120453701)) (lf 1071985919098699946) (lf 139646432772107))) (node (node (node (lf 1269899) (lf 94568469331996) (lf 1269899) (lf 1269899)) (node (lf 130304007577765) (lf 1053958868151484500) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510599237781) (lf 1071965575314260038) (lf 121510599237781) (lf 121510599237781)) (lf 2007277)) (node (node (lf 12013756563) (lf 136347495530536) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 1103489672254357546) (lf 105015777091751) (lf 105015777091751)) (lf 15101304989) (lf 3277089)) (node (node (lf 121506840682645) (lf 119859653066816) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362477601) (lf 8191048004439824875540) (lf 4362477601) (lf 4362477601)) (lf 135805189808295) (lf 3318163)) (node (node (lf 12013887651) (lf 139654620758136) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 7674728324857902694426) (lf 1663051) (lf 1663051)) (lf 140203907735787) (lf 1008892084880637976))))) (node (node (node (node (node (lf 286725) (lf 105557411561496) (lf 286725) (lf 286725)) (node (lf 94569074278532) (lf 8634031089679745056822) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 7674593220167616217120) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 140203773485287)) (node (node (lf 80999653353768227677749252) (lf 10469572636) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907596) (lf 119853479051350) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002017000365523092) (lf 999917876880851032) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 69826438225983)) (node (node (lf 10182728842672787832836) (lf 126450683002920) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015642841255) (lf 134704134553680) (lf 105015642841255) (lf 105015642841255)) (lf 69825498701911) (lf 3227943)) (node (node (lf 990878240020267148) (lf 136352327729216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115624272048) (lf 7231844334202947633172) (lf 106115624272048) (lf 106115624272048)) (lf 1108016365720617126) (lf 3473761))) (node (node (node (lf 1335431) (lf 16107044888) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 9371900858127027437632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465223) (lf 7969759141945038684196) (lf 5436465223) (lf 5436465223)) (lf 132507124990160)) (node (node (lf 9961593105864873607178) (lf 1144000075715411996) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 12819243183) (lf 9371981940512506298464) (lf 12819243183) (lf 12819243183)) (lf 66526426882121) (lf 3252619)) (node (node (lf 10256777044239291973655) (lf 1117024657037197352) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 136352328261814) (lf 828743704692031500) (lf 136352328261814) (lf 136352328261814)) (lf 53332690018385) (lf 3309887)) (node (node (lf 14966595743) (lf 15033172044) (lf 14966595743) (lf 14966595743)) (node (lf 15235375299) (lf 7969786154746709934100) (lf 15235375299) (lf 15235375299)) (lf 8120999977) (lf 3342703))) (node (node (node (lf 4630618117) (lf 1053958868151468056) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 128649974693960) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901350691461298454544) (lf 7969786164642314584102) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1859763)) (node (node (lf 270353) (lf 622632) (lf 270353) (lf 270353)) (node (lf 91882494649641645356941328) (lf 1103489670241091596) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 136904298930389) (lf 3260685)) (node (node (lf 10404098780955983101962) (lf 8265006130714777223212) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 69823350956079) (lf 6051252709085342334988) (lf 69823350956079) (lf 69823350956079)) (lf 1013431976714764448) (lf 3391821)) (node (node (lf 87046201075363972919820304) (lf 15033172054) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 56630687899719) (lf 7969732112650693017622) (lf 56630687899719) (lf 56630687899719)) (lf 131407546245323) (lf 3383707))) (node (node (node (lf 4899282969) (lf 1144040757645852696) (lf 4899282969) (lf 4899282969)) (node (lf 3020251149) (lf 1117009263874179148) (lf 3020251149) (lf 3020251149)) (node (lf 981901281160872082) (lf 972878686393663536) (lf 981901281160872082) (lf 981901281160872082)) (lf 16712130743)) (node (node (lf 3422724115) (lf 1008911876090232872) (lf 3422724115) (lf 3422724115)) (node (lf 1378131176212152338) (lf 134702523777060) (lf 1378131176212152338) (lf 1378131176212152338)) (lf 122610245066955) (lf 3293463)) (node (node (lf 15944730714125) (lf 119858981978166) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292335) (lf 6051207677487115059220) (lf 12819292335) (lf 12819292335)) (lf 7449927751) (lf 3490135)) (node (node (lf 1335331) (lf 139653010145376) (lf 1335331) (lf 1335331)) (node (lf 5436416071) (lf 7674737329858134196246) (lf 5436416071) (lf 5436416071)) (lf 1957999) (lf 15435874315)))) (node (node (node (node (lf 548875) (lf 136347495235608) (lf 548875) (lf 548875)) (node (lf 94569074278532) (lf 981884781036519478) (lf 94569074278532) (lf 94569074278532)) (node (lf 119860392116362) (lf 972878685319921696) (lf 119860392116362) (lf 119860392116362)) (lf 1144046262788374702)) (node (node (lf 95118293049477) (lf 10469802012) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 1117015860944044118) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 7969885260326791331908) (lf 48934106488855) (lf 48934106488855)) (lf 140204310388959)) (node (node (lf 85771907383428) (lf 123152013983784) (lf 85771907383428) (lf 85771907383428)) (node (lf 135801968320663) (lf 1103496271069052996) (lf 135801968320663) (lf 135801968320663)) (lf 105785658228184424664121374) (lf 3162411)) (node (node (lf 2214846487) (lf 704584) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 6272631656766815633428) (lf 1597507) (lf 1597507)) (lf 6913040457) (lf 3391845))) (node (node (node (lf 1597579) (lf 105559827677208) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 119852807848008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 8191147092427720228900) (lf 6375989323) (lf 6375989323)) (lf 132506990543024)) (node (node (lf 1433745) (lf 9371927859933582409756) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 1117019159478976612) (lf 16040452267) (lf 16040452267)) (lf 66526963769429) (lf 3350935)) (node (node (lf 100065692762246) (lf 11543347244) (lf 100065692762246) (lf 100065692762246)) (node (lf 12819194011) (lf 7453151215494289850380) (lf 12819194011) (lf 12819194011)) (lf 1585320401457315920) (lf 3162439)) (node (node (lf 12819095703) (lf 16643981388) (lf 12819095703) (lf 12819095703)) (node (lf 55530505183301) (lf 7674737328758622568468) (lf 55530505183301) (lf 55530505183301)) (lf 7583899689) (lf 3424627))) (node (node (node (lf 11074117765) (lf 128649974693912) (lf 11074117765) (lf 11074117765)) (node (lf 129204361732267) (lf 119853479051336) (lf 129204361732267) (lf 129204361732267)) (node (lf 16107839632) (lf 909828290939273254) (lf 16107839632) (lf 16107839632)) (lf 2007253)) (node (node (lf 5436088337) (lf 15033172008) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766673) (lf 1103512759985618956) (lf 106114751766673) (lf 106114751766673)) (lf 16644833497) (lf 3244303)) (node (node (lf 10671595675) (lf 1116987273641558060) (lf 10671595675) (lf 10671595675)) (node (lf 11732696719620923834398) (lf 7305649320498383061004) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 1859683) (lf 3211601)) (node (node (lf 123705863954589) (lf 16107044950) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736550504451858498) (lf 7674593214670058078230) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 131407411962027) (lf 3506559))) (node (node (node (lf 1188989886728962052) (lf 10469310492) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 97318390292645) (lf 1144037459110920268) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522515988) (lf 8191327243009885143088) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2039929)) (node (node (lf 10134659219) (lf 128649974579240) (lf 10134659219) (lf 10134659219)) (node (lf 1466531) (lf 1103492970386636836) (lf 1466531) (lf 1466531)) (lf 999920078253867162) (lf 3244315)) (node (node (lf 2214830093) (lf 131953610063926) (lf 2214830093) (lf 2214830093)) (node (lf 17114325151) (lf 7231799298206673846292) (lf 17114325151) (lf 17114325151)) (lf 61029808136231) (lf 3391835)) (node (node (lf 11208532131) (lf 16643981412) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 6051252716781923729434) (lf 5436416069) (lf 5436416069)) (lf 69826438324327) (lf 16643981323)))) (node (node (node (node (lf 9518817198302440800260) (lf 12885426200) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 56628003282983) (lf 9371999931821271629878) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388921925) (lf 7674737335355692335136) (lf 44535388921925) (lf 44535388921925)) (lf 7584211025)) (node (node (lf 774704907479523466) (lf 136349911810076) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3154468903) (lf 1144050653250650198) (lf 3154468903) (lf 3154468903)) (node (lf 1777753) (lf 8191291225207982391364) (lf 1777753) (lf 1777753)) (lf 140204243271902)) (node (node (lf 116558702747780) (lf 126450683117608) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076626847213796245654) (lf 1103512763877933126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 140202833862815) (lf 3178801)) (node (node (lf 4228112411) (lf 15435874376) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 8781388850795878055956) (lf 13356277955) (lf 13356277955)) (lf 7584145449) (lf 3359083))) (node (node (node (lf 7158066364012550996100) (lf 5771952152) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 116554004594760) (lf 3288670247) (lf 3288670247)) (node (lf 7449862223) (lf 7674728330355460833316) (lf 7449862223) (lf 7449862223)) (lf 2023669)) (node (node (lf 1433735) (lf 9371999917527620468764) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 9372063010803357253738) (lf 1450033) (lf 1450033)) (lf 66526426865689) (lf 3211529)) (node (node (lf 1677910037) (lf 123156845821996) (lf 1677910037) (lf 1677910037)) (node (lf 12752076954) (lf 8781316788803793485836) (lf 12752076954) (lf 12752076954)) (lf 123710025212113) (lf 3293511)) (node (node (lf 1318945) (lf 123159530176596) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 7231844335302459260950) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1925227) (lf 3408249))) (node (node (node (lf 13221798021) (lf 1117012562409111576) (lf 13221798021) (lf 13221798021)) (node (lf 15772016811) (lf 1144037459110920264) (lf 15772016811) (lf 15772016811)) (node (lf 6107603027) (lf 1071957877524906022) (lf 6107603027) (lf 6107603027)) (lf 8121147447)) (node (node (lf 14026940557) (lf 16107044904) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 134702523662358) (lf 864788446912544912) (lf 864788446912544912)) (lf 1558297154224275530) (lf 3178773)) (node (node (lf 14698127515) (lf 9150539918246993887276) (lf 14698127515) (lf 14698127515)) (node (lf 12953575599) (lf 7969759128750899150860) (lf 12953575599) (lf 12953575599)) (lf 15772475619) (lf 3375445)) (node (node (lf 123708011454621) (lf 14630551642) (lf 123708011454621) (lf 123708011454621)) (node (lf 126457193447558) (lf 7231916392896497319958) (lf 126457193447558) (lf 126457193447558)) (lf 1071986469458690218) (lf 1138728))) (node (node (node (lf 352267) (lf 1008892084880736284) (lf 352267) (lf 352267)) (node (lf 130303739125925) (lf 1144046255204073548) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311307530389) (lf 972885284000301124) (lf 119311307530389) (lf 119311307530389)) (lf 136905708437688)) (node (node (lf 10403111059) (lf 123151745384488) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091763) (lf 1103490771497566246) (lf 105015777091763) (lf 105015777091763)) (lf 14832853205) (lf 3178785)) (node (node (lf 121506840682651) (lf 12885524544) (lf 121506840682651) (lf 121506840682651)) (node (lf 1581121) (lf 6125012668180596998164) (lf 1581121) (lf 1581121)) (lf 135805726941383) (lf 3162463)) (node (node (lf 11476983971) (lf 136355146301546) (lf 11476983971) (lf 11476983971)) (node (lf 5973352521) (lf 828753601236353050) (lf 5973352521) (lf 5973352521)) (lf 110621361578709332299202606) (lf 774704900767711256)))) (node (node (node (node (lf 1335429) (lf 15033171992) (lf 1335429) (lf 1335429)) (node (lf 10847144907794660253730) (lf 1053947873035124800) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1495239061920104516) (lf 7305658340891777351716) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 132507192107217)) (node (node (lf 647185) (lf 864776897073512476) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 9371999951612480929882) (lf 7449468967) (lf 7449468967)) (node (lf 48934106603545) (lf 8781650087062056714310) (lf 48934106603545) (lf 48934106603545)) (lf 3162371)) (node (node (lf 47832447000599) (lf 139646433263656) (lf 47832447000599) (lf 47832447000599)) (node (lf 12886417590) (lf 6051198665889813790732) (lf 12886417590) (lf 12886417590)) (lf 1144037465621479582) (lf 3309875)) (node (node (lf 6375858207) (lf 17046683720) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 6494019607249497178132) (lf 13624729795) (lf 13624729795)) (lf 8121098341) (lf 3506539))) (node (node (node (lf 303109) (lf 136347495497752) (lf 303109) (lf 303109)) (node (lf 335909) (lf 1144030862041055304) (lf 335909) (lf 335909)) (node (lf 62128917192781) (lf 8781650068370359042084) (lf 62128917192781) (lf 62128917192781)) (lf 2023651)) (node (node (lf 139277) (lf 954857684640038952) (lf 139277) (lf 139277)) (node (lf 62126769446953) (lf 1103472078054785036) (lf 62126769446953) (lf 62126769446953)) (lf 66526426767385) (lf 3326217)) (node (node (lf 2214797333) (lf 131952938975276) (lf 2214797333) (lf 2214797333)) (node (lf 532509) (lf 6051225687487578062860) (lf 532509) (lf 532509)) (lf 123709890961617) (lf 3244363)) (node (node (lf 53330676293657) (lf 131955623329876) (lf 53330676293657) (lf 53330676293657)) (node (lf 116561454579844) (lf 6272631657866327261206) (lf 116561454579844) (lf 116561454579844)) (lf 1630363545429098570) (lf 3187075))) (node (node (node (lf 2751668229) (lf 1080987063388209176) (lf 2751668229) (lf 2751668229)) (node (lf 26941055131685) (lf 139646433263688) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 7305703380186586021930) (lf 14295916739) (lf 14295916739)) (lf 7986798679)) (node (node (lf 936845490254913676) (lf 100062269456424) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1080969475564880016) (lf 134702523744288) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 122610379350219) (lf 3162391)) (node (node (lf 1286173) (lf 12214403126) (lf 1286173) (lf 1286173)) (node (lf 106115691372703) (lf 891813890684928012) (lf 106115691372703) (lf 106115691372703)) (lf 1053968771877191842) (lf 3490133)) (node (node (lf 1008911880453079196) (lf 15033204832) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 48933166964805) (lf 936849887629803542) (lf 48933166964805) (lf 48933166964805)) (lf 16175177963) (lf 1105992))) (node (node (node (lf 1400971) (lf 7084324429206577840156) (lf 1400971) (lf 1400971)) (node (lf 130304007577741) (lf 1117009263874195540) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307415701) (lf 936859785516154954) (lf 119311307415701) (lf 119311307415701)) (lf 2007261)) (node (node (lf 14161240211) (lf 116554944118824) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091735) (lf 1103496269324222506) (lf 105015777091735) (lf 105015777091735)) (lf 14832803997) (lf 3326241)) (node (node (lf 121506840682637) (lf 123158187999296) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691389105) (lf 6051252713483388846100) (lf 106115691389105) (lf 106115691389105)) (lf 1108016365720846534) (lf 3342687)) (node (node (lf 15235113123) (lf 100060658991158) (lf 15235113123) (lf 15235113123)) (node (lf 50033081294923) (lf 6125057710773940551712) (lf 50033081294923) (lf 50033081294923)) (lf 132507192090799) (lf 85768618082328))))) (node (node (node (node (node (lf 548869) (lf 4832165912) (lf 548869) (lf 548869)) (node (lf 11544076450) (lf 100062269718582) (lf 11544076450) (lf 11544076450)) (node (lf 99740291179273090748661770) (lf 7969741125347505913888) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140203773485231)) (node (node (lf 81000833945388945089052676) (lf 10469605404) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062944631225090188) (lf 1117012562409111638) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834291348) (lf 1071975470918910040) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1720444884563640414)) (node (node (lf 83418980732527781374738436) (lf 128649974693928) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015642841239) (lf 134704671424600) (lf 105015642841239) (lf 105015642841239)) (lf 69825498701855) (lf 3260711)) (node (node (lf 990879889489035404) (lf 139650862661696) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115624272032) (lf 7305631310497920057364) (lf 106115624272032) (lf 106115624272032)) (lf 9076870067985174806694) (lf 3490145))) (node (node (node (lf 1597575) (lf 16643981336) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 1053947873035206720) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 828759099465662500) (lf 6376005711) (lf 6376005711)) (lf 132507124990128)) (node (node (lf 1187979) (lf 9150539909450900865052) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 9371999954911015813216) (lf 16040468655) (lf 16040468655)) (lf 48934106505241) (lf 3260675)) (node (node (lf 10256777044239291965458) (lf 100067101294636) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16644571321) (lf 7010429357724455305228) (lf 16644571321) (lf 16644571321)) (lf 53332690018337) (lf 3326271)) (node (node (lf 10671579287) (lf 819276) (lf 10671579287) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 882806691967041556) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 6778593321) (lf 3482023))) (node (node (node (lf 4630683653) (lf 1117009263874179096) (lf 4630683653) (lf 4630683653)) (node (lf 10994736874783114616842) (lf 136347495612488) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 132506252353681) (lf 855785095410728998) (lf 132506252353681) (lf 132506252353681)) (lf 1728691)) (node (node (lf 401425) (lf 14227767336) (lf 401425) (lf 401425)) (node (lf 106114751783085) (lf 1103492968776024076) (lf 106114751783085) (lf 106114751783085)) (lf 15034163412) (lf 3326221)) (node (node (lf 85232590831888008332066826) (lf 94563100852268) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956063) (lf 6125039685380314759180) (lf 69823350956063) (lf 69823350956063)) (lf 1013431976714698912) (lf 3457357)) (node (node (lf 87046201075363972919787536) (lf 819286) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 56630687883331) (lf 8191093041535610290198) (lf 56630687883331) (lf 56630687883331)) (lf 131407546245291) (lf 3408255))) (node (node (node (lf 1188972293469110276) (lf 1117021358502264856) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 26941055082509) (lf 123151745466444) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 7674737344151785357360) (lf 1744981) (lf 1744981)) (lf 17114783975)) (node (node (lf 5570207763) (lf 1053947873035026472) (lf 5570207763) (lf 5570207763)) (node (lf 1499315) (lf 1103486373316771876) (lf 1499315) (lf 1499315)) (lf 122610245066907) (lf 3326231)) (node (node (lf 1946378253) (lf 123157516910646) (lf 1946378253) (lf 1946378253)) (node (lf 12819292319) (lf 6124994653782087483412) (lf 12819292319) (lf 12819292319)) (lf 7449927719) (lf 3178841)) (node (node (lf 2617548835) (lf 15435874404) (lf 2617548835) (lf 2617548835)) (node (lf 5973286983) (lf 8191264178321450680342) (lf 5973286983) (lf 5973286983)) (lf 69826572574827) (lf 15704580202)))) (node (node (node (node (lf 286739) (lf 11543085080) (lf 286739) (lf 286739)) (node (lf 11544076420) (lf 8486511180285328752694) (lf 11544076420) (lf 11544076420)) (node (lf 128656485138570) (lf 7305793446681575456800) (lf 128656485138570) (lf 128656485138570)) (lf 1144046262788341934)) (node (node (lf 6346382602072256233604) (lf 126454307012636) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 126450683117654) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 8191246189211708604484) (lf 52232641372183) (lf 52232641372183)) (lf 140204310388927)) (node (node (lf 116558702747794) (lf 1053965465221333032) (lf 116558702747794) (lf 116558702747794)) (node (lf 7010591510958326464662) (lf 1103500669115629636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 105785658223678075989245982) (lf 3195179)) (node (node (lf 4228128799) (lf 14630469704) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 6493992585651732906004) (lf 4765294659) (lf 4765294659)) (lf 6913040425) (lf 3424613))) (node (node (node (lf 1335443) (lf 1080969471201902616) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 128649974612040) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 855785095276511268) (lf 7449731147) (lf 7449731147)) (lf 974947)) (node (node (lf 1302667) (lf 1008892085149630492) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 1144042956669141092) (lf 12819226791) (lf 12819226791)) (lf 53332287332377) (lf 3514795)) (node (node (lf 100066162565254) (lf 116559775957036) (lf 100066162565254) (lf 100066162565254)) (node (lf 12013887643) (lf 7674512144379207122956) (lf 12013887643) (lf 12013887643)) (lf 1585320401457315872) (lf 3211591)) (node (node (lf 14966579351) (lf 17046683724) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 6125039690877872898070) (lf 55531042054213) (lf 55531042054213)) (lf 8120770601) (lf 3506547))) (node (node (node (lf 13221601413) (lf 136347495612440) (lf 13221601413) (lf 13221601413)) (node (lf 11611234467) (lf 1144034160575987784) (lf 11611234467) (lf 11611234467)) (node (lf 131956429430928) (lf 936849888703545382) (lf 131956429430928) (lf 131956429430928)) (lf 2023543)) (node (node (lf 5436219409) (lf 819240) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607917) (lf 134702523645972) (lf 132504104607917) (lf 132504104607917)) (lf 136354476007636) (lf 3260687)) (node (node (lf 120407194837147) (lf 1144008871808434220) (lf 120407194837147) (lf 120407194837147)) (node (lf 96114251527134608588390430) (lf 7969732107153134878732) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 6913040483) (lf 3244369)) (node (node (lf 123708011454623) (lf 16643981398) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027736550504854519879) (lf 7969741119849947774998) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 131407411765419) (lf 9060024344))) (node (node (node (lf 1188989886728962064) (lf 864776894657396764) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 97318390292621) (lf 136347495727180) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522401300) (lf 972881985465417790) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 206716307161176)) (node (node (lf 10403094675) (lf 131948912115752) (lf 10403094675) (lf 10403094675)) (node (lf 1466515) (lf 1103503965503078436) (lf 1466515) (lf 1466515)) (lf 999920078253801626) (lf 3277083)) (node (node (lf 1946329101) (lf 136351656640566) (lf 1946329101) (lf 1946329101)) (node (lf 140200551833775) (lf 7674521155976508391444) (lf 140200551833775) (lf 140200551833775)) (lf 131407143526599) (lf 3440987)) (node (node (lf 11476967587) (lf 17046683748) (lf 11476967587) (lf 11476967587)) (node (lf 5973286981) (lf 6125039693076896153626) (lf 5973286981) (lf 5973286981)) (lf 61030076833839) (lf 16644137080)))) (node (node (node (node (lf 1106053) (lf 589848) (lf 1106053) (lf 1106053)) (node (lf 56628540153895) (lf 105558217130048) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921869) (lf 8191327234213792120864) (lf 44535388921869) (lf 44535388921869)) (lf 7584210993)) (node (node (lf 774704907278172292) (lf 139648446742556) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4228243499) (lf 9150593986731289870426) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348821) (lf 7969930297422576746566) (lf 53332287348821) (lf 53332287348821)) (lf 140204243271870)) (node (node (lf 1237015) (lf 128649974808616) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 5534689831825006821388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 140202699612319) (lf 3211569)) (node (node (lf 6375596059) (lf 15704342600) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 6494001592850987663380) (lf 13624713411) (lf 13624713411)) (lf 8121016393) (lf 3391851))) (node (node (node (lf 1089541) (lf 123151745351704) (lf 1089541) (lf 1089541)) (node (lf 335911) (lf 1008922871206674504) (lf 335911) (lf 335911)) (node (lf 1712209) (lf 8191246171619522560036) (lf 1712209) (lf 1712209)) (lf 2007267)) (node (node (lf 1433759) (lf 11543085096) (lf 1433759) (lf 1433759)) (node (lf 26941189365801) (lf 1103463281961631756) (lf 26941189365801) (lf 26941189365801)) (lf 66526963769417) (lf 3227913)) (node (node (lf 2214797335) (lf 11543543852) (lf 2214797335) (lf 2214797335)) (node (lf 11946770586) (lf 6051207673089068548108) (lf 11946770586) (lf 11946770586)) (lf 123710025179345) (lf 3342663)) (node (node (lf 35736342732825) (lf 14227898452) (lf 35736342732825) (lf 35736342732825)) (node (lf 14228693186) (lf 7674566193072293806102) (lf 14228693186) (lf 14228693186)) (lf 61030076801099) (lf 3424633))) (node (node (node (lf 1237127) (lf 1144034160575987736) (lf 1237127) (lf 1237127)) (node (lf 15771984035) (lf 126450683117640) (lf 15771984035) (lf 15771984035)) (node (lf 6107619411) (lf 7305793449980110340134) (lf 6107619411) (lf 6107619411)) (lf 8523800679)) (node (node (lf 11879587985) (lf 16643981352) (lf 11879587985) (lf 11879587985)) (node (lf 1080969475564880044) (lf 1103489670912180246) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1558297154224275482) (lf 3195157)) (node (node (lf 14698143899) (lf 9371900847131911159852) (lf 14698143899) (lf 14698143899)) (node (lf 12953575583) (lf 7305703363693911605260) (lf 12953575583) (lf 12953575583)) (lf 15504007363) (lf 3391829)) (node (node (lf 123708011454609) (lf 128657491050586) (lf 123708011454609) (lf 123708011454609)) (node (lf 15436669062) (lf 7674638250666331865110) (lf 15436669062) (lf 15436669062)) (lf 1071986469458493610) (lf 100059182333963))) (node (node (node (lf 614411) (lf 85768618180636) (lf 614411) (lf 614411)) (node (lf 130303739125901) (lf 1008922871206690900) (lf 130303739125901) (lf 130303739125901)) (node (lf 117112149942421) (lf 999906881764573252) (lf 117112149942421) (lf 117112149942421)) (lf 1121531563521802424)) (node (node (lf 12013723795) (lf 128649974612008) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 1103496269055787046) (lf 101717107957927) (lf 101717107957927)) (lf 14832853149) (lf 3211553)) (node (node (lf 86322065875085) (lf 116561118134336) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592289) (lf 7231817312605183361044) (lf 4362592289) (lf 4362592289)) (lf 135805726941351) (lf 3211615)) (node (node (lf 12013854883) (lf 139653681234026) (lf 12013854883) (lf 12013854883)) (node (lf 663625) (lf 936849887898239002) (lf 663625) (lf 663625)) (lf 110621361574202983892762670) (lf 85767007469592)))) (node (node (node (node (lf 1597573) (lf 819224) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109426215) (lf 1144019866924712000) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1495237412451287052) (lf 7969741127546529169444) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 132507192107185)) (node (node (lf 385055) (lf 8855301932278463594524) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 9372063002007264231514) (lf 7449600047) (lf 7449600047)) (lf 53332287348809) (lf 3187075)) (node (node (lf 47832446984211) (lf 1080990361923141672) (lf 47832446984211) (lf 47832446984211)) (node (lf 136352328261814) (lf 6124985642184786214924) (lf 136352328261814) (lf 136352328261814)) (lf 139653010940062) (lf 3162431)) (node (node (lf 10805829787) (lf 14227767372) (lf 10805829787) (lf 10805829787)) (node (lf 14161600707) (lf 828759098391920660) (lf 14161600707) (lf 14161600707)) (lf 7584129097) (lf 3162479))) (node (node (node (lf 565253) (lf 139646433034264) (lf 565253) (lf 565253)) (node (lf 401449) (lf 119852807929928) (lf 401449) (lf 401449)) (node (lf 62128917192777) (lf 828755801064947750) (lf 62128917192777) (lf 62128917192777)) (lf 2023635)) (node (node (lf 2214731789) (lf 12214255656) (lf 2214731789) (lf 2214731789)) (node (lf 91880723694654925561987088) (lf 1103475376589717516) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 103971162662587912732344344) (lf 3178765)) (node (node (lf 5972893717) (lf 136350985551916) (lf 5972893717) (lf 5972893717)) (node (lf 368669) (lf 6125012663782550487052) (lf 368669) (lf 368669)) (lf 123709890961569) (lf 3293515)) (node (node (lf 87045020344130017658339344) (lf 136353669906516) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 116561454579844) (lf 6493992586751244533782) (lf 116561454579844) (lf 116561454579844)) (lf 1630363545429098538) (lf 3219847))) (node (node (node (lf 4899151877) (lf 1144037459110920216) (lf 4899151877) (lf 4899151877)) (node (lf 26941055131661) (lf 1117019159478976584) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 7969786166841337839658) (lf 14295916691) (lf 14295916691)) (lf 7986667575)) (node (node (lf 1204243) (lf 1116992771199516712) (lf 1204243) (lf 1204243)) (node (lf 1080969475564863632) (lf 1103489671583268896) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 122610379350171) (lf 3211543)) (node (node (lf 18143888236565) (lf 12214435894) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117047) (lf 936849886958714892) (lf 140200686117047) (lf 140200686117047)) (lf 6778560549) (lf 3359063)) (node (node (lf 8265006124671624773776) (lf 128657893703776) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4899528773) (lf 972878684648833046) (lf 4899528773) (lf 4899528773)) (lf 15906726061) (lf 1138760))) (node (node (node (lf 1663115) (lf 8264916049926136627228) (lf 1663115) (lf 1663115)) (node (lf 130303739076749) (lf 9150566961834990714964) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406084) (lf 972888582535184458) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1941725)) (node (node (lf 7748434236364146507923) (lf 1144030862041055272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 134703329247300) (lf 101717107859607) (lf 101717107859607)) (lf 1826911) (lf 3195173)) (node (node (lf 720662262378037388) (lf 12885721152) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691389089) (lf 6125039689778361270292) (lf 106115691389089) (lf 106115691389089)) (lf 1108016365720846502) (lf 3375457)) (node (node (lf 1351717) (lf 100062269603894) (lf 1351717) (lf 1351717)) (node (lf 58829174317131) (lf 7010501426313609642016) (lf 58829174317131) (lf 58829174317131)) (lf 140203907735783) (lf 1053928081825431576))))))
set_option maxRecDepth 524288 in
private def p28701 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x356266ec07d19b9335e03e8cd6999701446654cbb81b232ea04bc079012d024e03c8092995b0164656422580b20892207c07f081d08b602c822c84530164114422780b2089a115c0590455096603e825889031934240412f80ae04ba098c0570261025603c8094825b015c096412b80ae04aa243c64d090d120e326848288ff193423f44858c9a121233ac64b0ce919de3258676994b01ec652415b80f6056a1ebc05b07ad37ce33186729be30e741e94ca180b232826f7c2b3017137b60a081c09a43015c6904deb80e6038c0af81449bd317743164de781a2024603c80908253015c0d081289acf06541798d669bcb14ec3ba4de38a8211426f0c1a50a72076a6efc53903b90f6602d83d89bbb177c1424ddb8bf61a6a6eccd430e4b1dec39247418e521d026ebc6bf0dd31ef43744dd580e2030413380430109374e03d81ab1b1d37460b581c09b9f068405c43bf80660efa367c2ad0c21029636780a49b1f036c05c46e18d5a022236dc7a10db51b3605286cd0f621b846c781209b9b0f946e5c619088537261bc81be9b8f01d469f4dc58e5a1aca354c0770d52368a6e1c6eb0e5d35866b081c69b230e4c6c847018e020292687c2951a1d370606d8dbc9b7f1cbc39dc7bf0e7536f603e82a10171104603f84108d93029436487bd0d6601ac0028d869b770b4405c4db981ae076a69cc0a51a72048a398c0a50d921b343de87b10d661cc46dbc0691b6b001c1e4441380fe104a6d9c059054602e26d8c3ed088136ae0ca80731b5536be29184449b5b0bcc3844dab81d236a61798d3e9b4f00e40444da58d6e1c426c5c0c70856362a6d1c423072636861f283ca9b3f031c21885691b15366e6cd80a49b3b1d2c2214d9b8d9a366635b806a8da71b4c0524d978d0a0d426cac47d098d364e09b81229b2316e42044d8f85e2089265ac5291969363635b874e9b1708fc1f486a49b131b240524d87841e08723d5c7c10f5618ca6c2c0510219360e118803d00cd360635b87189aff04dc0628233051e1c226bec03f07e201a26bdc379058535e629484449a3f062405580b70d0a17d41a7861306ea0b72384cd430ef61c2410d800f000a347a6a1c6bb0dca350a380c701043d1c8e3d087229a47029469181c68e271dec3894d7780ae06bc0954d7583de0a1239bc7290e6d1ab635680a49ae709cc6b8c1ef04091b2e36580a49a4f02946938144996b02942228cb50d9134b60f68d2c9adf19b41914d6d80ae06b40944d6b817a02140348d698d6e1b0a6b3c0e90241359622b850109ad341e02c8d069ac71154235424380ea090a6b0cd3b0df1357e16782049abb1d4c39486c69ab7034c13c82d4811f01e40698279011d356615182249a0f0a8c6834cd599aa14ba6abc7c70edb1f043b647b78f721eda368c6d101491d5e3e087569aab07541c44d538cb2141434547c38f8a1f0c67e46d78dae1efc35a470d8f7a1c326a8c1eb0ada0882382c7b10e09353e37c86b78f621ada6a6c137037d34fe0528d39024d34de06c854103c11c3e3878d3f05811b063df86c0811f01340474d338f7e1c3a380cd370e091ab636487bd0d7d1aa639b80a50d5a1b4a34fc7010e121a7c35486b30e6a34ca6a5c6cd01491a9605286c90d9a1a7c35286b30e6234ce699806a9a931ec43984d4783d608726a2c393091e0f426a1c067000604826a0c6c11a7f1efc38b4d3d80fe02e269acd35014934ee3d886e09a731b8469bc7b10d9934d63678cc302411c6e354871a9a67001c1e546dd8f7a1b72698c03d018a04dc697c0671a17029468586b29a5b0abc02c82fb04491bbe3d086ee9a37346c3804d2b83260482694c7bd0e011bae3df86ea8e5b1ef43964d278dd61efc3654d258dea0702691cd0b0de9348607681288dc71b8c3d087069a3f04840338d1d8dba346e3de86b29a331bdc68bc7bf0dad345635487089a2716f4688c7c70f2f1f043cb420f8e12029435486d0840f081c00e820e9a1f07ac10d4d0d857e029438a8d0b8f7a1b22684c059055e341e0f682249a0b007c01982049a0717fc34b4d0183ee07e432446af8eba19bc35787ba8d631ac43e14cff837214ba67ec6510d151ac635887b30cdd33ee332864b063619da339c64b0ce533e60f98034841301341044cf78cb61a2a67ac52d0eae1f043c04cf388aa11b23d6c7ad0c651d663dc875899e3198434b4cef8eaa1dae3e2876a99db07542a54ceb89ae18cc3b787b90f5933a62488ce78eaa1d7e3e2875e99cb0ccc19a82ed04b1338e2ae864899c30e2466fc2d3059602e22aec02f0062157266ec1fd055a096266dc65f0946336608e849299af0aa412c4cd58f6e1ee43c14cd388a611aa668c01b00620ee2667c333066e01f40f782ab04b133361ac8332999703c40864cc9873a1032663c10d005e082a38fc7bd0e3d33163998cc38f421b8a0f9c1f103e619221e9c05b07a533063308518997f0a9c05c4775834a146a0f1c7bd0ee907760f180ab03b919e63258678997b192c3308676997714ec2284cb981ae0e0c16e4cb788821cb465ac7bd0e9532ce153860e881b01fc20645358a6a1a02658c07f072e10321eac05b072a0f52657c655097619ba3c6c7c10f1932b62bc8ca099571a24654c7b3194f1f143e14ca581fa056a651c6550cdd117e22e845f006932860fa82a90459327e280845709a9) (ReplayFast.packedGroup 6 0xcda7aec76d0f0214ba7adc075051a1b427acc1ed044d3d5e215839307a236fc2044f558a72147a7a9c0db089d3d4606b838305a93d3e21783930ada0f427a6c0e91a713d2e03b842d0f353d2614d819d1a953d1e069826f01253d1632b86889e87035c7a0c1a301713cfe06b8f3d834a02e23e1c7c30f653cee22a84d69e7315442b04f379e3202e403d83369cef39dc1e44f35966204ec58b4f339aae135a798c40d0bb53cbe18e86769e5b03640688b2e9d1b10941f28e8d079d3cae12e82429e5300e420b80869e4f134c2024f2580a20442791c6ef0d8a021a790c19301d2051278fcd8d08853c7629d844a9c13011c7044f1b8b7217ca78cc07d055602e278bccb116593c5615782248daf0fbc23486d700d13c4e07080e916311b5e36b81069e2301541054f0f80aa00d2786c5570cd61922785c0ad0d261832784c28d03d209741224f07886615941e54d419a820b02782c1a701ea04c2781c5bf1e030d0412083308c5f18bc3434eff84fa034c04942df8cfe060429c84ec85af0b7c05682d69dfb0e1c0bd86809df70d4c77cc2e7066127e64fc8ef711ae16844f64ef78b56167446749f993f23bd646a85a513d53bc6778838a9de7329c3434ef19c62152a777c453092e11b2774c4531dd13bb624b85051aa63bae29787870f993ba624b8d5308da3b9e3ac87c89dcb13e423f410f822a006c0874ee385560dca770c45b08fd3b7e2628ed49dbb17743404edb873a0f6276cc63f0ce50f062ef8680876f0edc00f83c09daf01541e04ed589ea116c2404ed388b61212768c7450f013b3e3ac846a9d9b1e542e04ecb84a20cda764c1d5070d1df63be87429d8f1e042964ec58a061362761c7b50cdd3b0627b8ebf82aa13b275ec45b09d536ee1648dba9d7718d43404eb98c0602e47598eb7888e151a75ac60301713ace0e981cd01713ac616783889d5f09442ea4ead8e8e1dc2755c1ef04b13aa634883329d4f3594752c76f1d471edc3374ea186b21a5a74fc44701713a762a885c089b7115426d4e9b8e6a352468a8d4b0016087274cc077085e1e6a74bc07901a202e2711c1bf1c46021274ac04f012138ee06c8e3a9d2708fc748c39307d23a3e1e58e8d9b8a01aa745c1a51d13036405c4e87891e1ec466281269d0b05a40424e8385220de41a54e81807e031c11f83f100d539fe2aa85d29cfb0a441bc86d10e4a0d2a73dc4fb030d39e601f83df079639de6e280689ceb006c0484e7389ce3292738c5550c1939be0428e23038139b60cc82f3024139ae061804508360222387c25d03d21c3a734c1a107020782181c12d06060f4a733c53d0d0115be2b785750c91399602580909cc719343404e6180f2061272fc4fd0d010c0e17c830307430e841cf86489a4f01d414b8d269a37346c10e4d6785e6359c371821a9cbb09f40494e5b8a020702723c0d31c8d39660f38d831caf346c10d4e55884e1e6a729c39507a5394602b81ad0171393e29d81e09c9b00e41f6841b1c9701a4724cd69010d391e13c8e45809a024a721c1af026139062ee85d78bf6175a6e7c0571b9d38fe31186809c7b0a646a54e3b8a76077a71cc195028938de1b98e3585ce0cda719c357017138c615281b11b1d38be0d88dee9c5b0e3c1e44e2b80aa0ee2714c1ad00ae37ba713c12b1c4b00c41e94e238d821bda710c30b060e192270fc28f0ace185c2f84e1d8aaa160a70dcd4f0381382e3498e0a9c331ba40a34e178836021a70ac0330415384e01983ba9c231e6c36986b30e6e36d40354e0f8c961a02706c48f024d34963cd8d249b3b1e6c6ce4e0b8566183a704c469020d381e0ae81129c0b1e4c2f946db8db61a9a701c6930a41380613f86809bff07cc1064d8b818e0fd46c54dfd871e0f2a6fdc37f06391c3e146870f048937e63a584409bef1a4c15983728ecb1d943194de78dba34aa6e6c395077536c606a80929b570e541de4da781b2076a6d0c17d0d010e661cd83990c91367e026827f0125364e0cb879a9b23019c68e8d2a9b17186421484429b131e1c2964d7f822213f40c14d7b81b2112a6bcc1371a550c5e02581791bcd0c3e1878641062d1b3602c86cc9a3f10d468f46e180e21b826b5c0cf1b99351603b8d8a9a630a3c6cf46a988561aa2663c18d1a611f160648db08f83109c6bc47bf852235ea3dec0771b211ee614d8daa8f6310b46a247af80e235aa3d6c051198d1ea602d8d8e8f4f06346c947a5831a35fa3d1c4251b411e860388da6828b01cc0a2408980e20222122c0750489051e0398146829701cc0a5408580e20212203c077080d05260398148880b01dc202408780e2021a124c0750491102603b8408848f01d4123479f8f721eb23b1c7b90ec51e3e3dc878e8e8b1f043a246a38f621a8a36cc7b10db11e6e3de8d888d3b1ef434e47898f7a1e7a39cc7bd0e711e1e3c487868ee71e243b947658f121d923aec7890eb91d263c487488f2b1e9c3cd47478f4e1d1a355c7c50d551df63e287948e531ca43d2477b8e521df23a9c7290ea50b963bd82e48f271dec3d147698ef61e4a395c7a10ed11bee3d086fa8d431efc350471d8f7e1caa37fc7bf0dfd18ce3d786328d571ea431942e58e3a0b9200ac6ab00291a9e35380148d471a8c00a46a18d42005234ec69d002937d60ca8297069534ae0748d2a9bd7062c6f54d5980b2)) (q (ReplayFast.packedGroup 6 0x19ba2e1c5530bda170a861c5830d9d430627686390d0105ae4ef8891137627dc4e58ee902d63bb285fc19f017142f675d8698a177315c3ee50b9910a0cf44b946319d861d5c3cb846b0c621702416c1b9105942de156862aa16b25fc19e888ca167222419e8976a163224419e8982a15f12ac24b898ca15b0ab431350ab8d361a643338e8ea1530c8c1c350a78cc21a62852c19f03bd3b3e7678798a147169446050a1895a12bc4134fd181923f4239fc42f0e7d3a4e2158e92a13f01541dd4e6f817e39ba693c1951a4d427633d8f749b6f03246db4ded818a37b2746c0c91d193a1e0cd8e86a1370a5c1a84d678536359a6b5c4291ad51aa606486a8a0c3035c8304e6981ae39a280cc0e320313f8e0218fe2991b0fa46465099832e3f2270bc0c31c2d3d0e1528f429eff114c7bf4f55834a3d52742c0411d0939360618e4ca12f0a5c12147c1819a1f023dfc0cb0f7d1ef621587bc9aa30a646a847af80721eba840c4f7210141c627a9070a0c707dc831504580aa411281ec423207940ee0d5903aa12b06ac814501b8082406a849c1a102553f6607a8fd8a1230d0c67b4df7836237da71dc1a51c75397606a8e5c8f4302f43d0508f835639ca66ec5cd19b942362e48277211741ec8428092a1131044207845b072e1212843c4111d7f103c1d18ebea10b007c20750838ada1a7a840c15509dd41fe33f907d82aa13b43238336a0f702b412c8033081d41e615680b8a0ef0cb41c450758c820cc2839c1d51f4541c60aa9042a0df07b4112506d9d4a327a835c35f1f9941a6151822aa0cf00bc00d820a8e631cc4000800d1ced419600d80310775418e17b8228a0c30e0c0ef505f83da08a282ec6450b05416e09b8584a0b3031c34f50579a3a01a282ac383206d414e06a80949d1f0ab42e7860a8d3f3a3c34f4fbb83d63eea828c0510225413e1d88f38a09b0cfc49f504b89f21202824c0db01ae1522823c33704da333a64bc3e9192d41161368d70a087116c27650418c920e6481fc559006940f61c88415080940762e7840e99af07d466b4c1d983a08cc80e503b89d2147281cc86d10f60804446503781ae07640f082d505ba40d627d900ea06707b411650318546089a7eac56d1fa91ac63588686a05f14dc816c4d10a3540ae0c3815aa05313a40ad5027831a032c69c4e23817e388a812c19b2047123c09150218a82112a738c3f11ce1407e2338106a03b08c4614501b82d202fc0435019808205940834c5787e2315a803c2f30f493f8e133808898af0fa400b805b18ae39c61fb8c8a98af3f8c02d801707d2401c02c8c5700ae2f842a08c0f026e39c280bc17301214056329866ea00f0fa48035013818e08cc147879b1a721acc0018066991b0fc41fc8c8ca02307ac6c3500780b60fe41f890069a8f0a546a34e5984623962807c5e10d0140363028696992f0fdc1fc8c96a01714dc225500989d232c25f9c73b0e05161614d8dac8b03161431e858097b72f6c09b8c0896970f7c6394b4396862fcc0b28b4a968705a40af8b42a00f005c64650058dba0482801c37f03c13fae3338feaa003009c7fd4fff872610127a6c1931e993ff627a8680802f009c00b83ba9ff717742074e8f802600147474ff9859e0e2a638c3e507da31c27fbc665063619d27facd830d6608643cd4bbb891a2eea73cc38f1cf1307660e823918853fce6c082c098032f1409b8c009fe308cc09f8b8e980f2f3c09b8c069ce308dc3e74bb38b0639c42c24b83970604dc09e8b6a97072e0c09a8bb29fdf088437181269de73bcc3bf4d899b121f327f6c5e10c4d2dbe09b813d16dd3fae02d80590bfe16127f4c35907113f9e27b86809fcb198433a4fe38152112a613c2330462309a7f0c75f0efd2f961f48be49b6f1ae439983e51b6d3f7e2e785d10af93a0e0c78e829fbb0a3c6c3469f8d3e08727edc2e706653f660d3812a9faf0e3c1ee83c89fab0a7410e4fd389fa11fa7e8c4411b3336643a74fcf815a1a4c3084fcd8cd21a5a7e5cd0104491cfe20385f10f261cfa7e4c4d30295365e0ce829f1b2d3f1e0c980e9024d3f160cd86d09f870dfc1984fc1874a19227dfc0a9014e0e5c02980349f7b13a46644fbb852a08827dcc199024d3ede2e58fb5874a103a7d9ceb31f453ec63ca87709f5f04ac18c4fad903e223408189b69f5719843394fa98bfe3e9e33386949f4b19943394fa389f6151a7d0c66906be1a627cfc1a31e313e7633f81830302012c04947918e921e427cdc50309a93e6602780969f2f31241ef8c4a9f2b30fc62685b918a9346e68d806a9a07199c681446d820211b27c9c6630ce93e4601582248baf17742eb475d876218ce319875d08d53e3e03c8029003201ec7c6c11103093e162798f849f1701e400c807d00563dd27c4c07900fa3dbc1404f8380f201ec7c14f8796fa058458e4f8580fe01ec28884ee9f0713ec0ea81829f03100426a4f7b80fe01ec27a8f7a9eff197c08e849d0206124c673846c9efb10042e04d7f80f200a400c807b1afe05fa7bdc45b09e13de633f81829eef00e40334f7584160a1a7b9c5e105093a462158e909ee30a1c7b7c0190056082a2ebc07f00fa175a7b6c50309ad3dae01c80691ad21e827b4c2a903ea089a7b3c3f1047a157c4744f659afa3d8e68e81209ec30a8c7ac4f5f809e024a0fec64903fa) (ReplayFast.packedGroup 6 0x442e66b83308b0f4424320858720fe335c1578334a2130cdc19982ab04b1441e2848a88a20b1914198504da09a2252881c2e706ca0cc2880c66b2081435e32685e11ff9435627a845b2187015402884849d8b140c3b787c91d8a41b686b8cfc9a270b9c19c4d11894241b232bcd131a22195a3c8c791127541f62298a86925324a483e508793020cec49c507f844a161a517c3b1075e28ba4bec7cd0cad2226444897c8caf17b432b868696f71eac76149a988aa154432890cf0a061dbc3b887730f3e1e543e682e11d3a3c0467e4891867624fa444c33b1269220e4bd833b12651e664a0833b130d1a262d288ca804f009c208446f891e2cca013c0270bc22dec237892f067e2222237c46f1f5226a4013846f112219fc84390d506b219ec8618fa90bc20fec3448799067626123ccd0fb0f320cec3a488831d3a090483f50fb867625fa344c689127d435680085e100fe1a6c83a860320f602e2861c661214e1a542078fb7074613b41958648a17b090474e4891804e11bc19f8890a10b0d6483a48918bc2224449f90a706b224a2448c5e11f521a22237c0270bc22dec23788910bc243524e0c2e71df60d4c332831b19ae0c42237c0270bc22dec1fd846f111a42141d887491d3a099413089c08e930ec43a45085867e221a43dc33b12e911be01385e116f643dc1fd8937125a250487d887b0aa20ec417890c3217a24fc6f98495101e040c237875b0e8e1e5420e85bd086e1794842862b0b0215646ac50bd804e178485e50ff8a0a1a1a5bdc67f16f641fa446c33f111943ee2f0867b124e0b9c861866b21f63edc20783a30c9143ee33590f71f6a15f2861c5e1126e24e42c788b6a10f055c1b684ed0c7e1a62767c201118d0b5606b82d5016e07623c8c33b1305170e19d892a89c3198434a4027804e138476787910b8641f643d833b11051e4627b90868ac3107c3c885609d9f009c27085c3125126a64f489f10b1a265a3ccc9a90b16269a344c9370b1624e2270c7991f82009c344887b1d9e225432590f70676383c44184e109c63bec19b83350c8219141aa867506fa3f2c31385830c213f0627b907c8d13009c34490d49f1b0e8c7e04e15893612b45444d138aa617b42de46898f3243dc01383fb1a263e342718335066e0d0432282e71c2a154419f904d1282249c32d8689210b17942f690d112713e3668980271c1e4132689c02721851a2668986889c2b0cfc49b4929867a24a25bdce15210a422c7c647998f322dec0138e15210a422c44484f71f1b05547c64b7b804e1e6419f892e8f33009c12083fb16f6430444890c1110e21ec44683b11d3a1d263cc879d0f1e1d24827826b083d2dee0138e15210a09040ae8113218643541fd833f209a24dc4968e0f1d3a0ec427984e30f321e7449a87590e92107c20e816702de2dec292846ea1ab0cfc49d50c3867e42f649b85a5116d3dd619d893a92530cfc4944e158062103a0b5c04d0121009e03f90c102d6385470784e3066e0bb47ba840f004e007c6dd820b05053dd6055840f003e02447ba4e15a182385476788949c2b05ac70a833d13ce261270ac2cf05060a14207804d1c293b3e87d888c93cf428c4bf49c1a09e1e4420f49b5910e0cf44ba47cb89e61a020b5cecf02d6170e1ac90bd0d32138c24bc641199905ae76782cf04820fec2e1816b1376270474e87950f96093c4df8e0f09e6138c4da90d9092e18c62f28626892f258432d86870a0a26c2127c5a3131505ae860824f112227dc4d583b113ce27d470784f313be125c4ef89ab13ee224416783fb0c621e040b58389036a14bc28289ca82d70d040b549e7876219444f3849b1395279e1fd8ec30c631d143ab90fe849f0b3c12083fb1d3a1e643ce878f0e92093c1d8904f083e07fc0408288849f0fec1208e9d0f2a1f2c127824b21ee26bc31889ad1c1e13cc4d289e7218626a24f3c5ed0cae1a1c28289a08c63168c4c445c387f63b3c127824b21ee269c4db89ef0c6227b470784f313ba170c4f390c38cc643547fb8fb7044a430a2e1c9e9048217b42e186570f2a1f2c3438505138d18c64f789e904820fec328899309620eac31850cd86d242ce33486989d9f090486083fb21663b3c70784f3216242d474e87990eb2440486690b8a203440c19e8975220225e2881c887111644061d88cd29d9f0fec8608241216643748589101067a25d44bf8ecf12f14406443888d11163b3e1d88e9d08a6126c76750ff88de05bc20f50fd85ce3c3287dc5a510d943e64f485a511a543de1ce840ea18313dc0aa90c0a0eb41d434c50f585ce0d9c19845978b5e165c48a4859837606dc42c445f80fe117c23f8481072e042401a50f38b3a168c4cc50f1905232bc4b8482d905a2272877c4b7097620e2542c50515093b1e00f8397090a2136077810c8fe3315c3f844af8eda3b1a24bc4af092e2132876c143030543ae1938ae4a1d3196c1a186889d9b27b44fd8ecd13c5439e01890e5803e0442871c0d9030543863338586a1bf069c07a815aa1570d6485550dd912a0cf44c250db828643661a98fda9d9b3b3486750d78682050c19950d59fee08942c050d381b60b72868c6630af9433e22a8f9aa19b42bc865c499138933be22a84db19de11aa864c0cf1b391dfe298876b0efd431e00f820a9d9b15447668770a18b02dc0f047c38f86))) (q (q (ReplayFast.packedGroup 6 0x13dc8b9426b84d6263a1bbc377083a20644f7892d150a27544e089c713d225a440f845719b61d843b68f9b0802269a496c3771382459c20e8ed10c7e191c22d846302aa442400e833306820cdc27b91991dda04440da86772232125484084ff12bd20661bb89c1083a288c28c8ee9139a20644e091170a06272c49d896b1046047410388d304022f1a40cc9c1139a270488b8503103224f4013896d040224c449689272272203a4b6c8c51e0244da40cc9c1222e140c4b68027040e30e440c84011341257e775868a90332f1c61c840112be047440c51179e0a04b401782ef221127364fb89d1135e115c2009183232d24f64e685e7127a080446a49cda09e140c34387c70f921e5c3b18fb104c224c4493915b101d25b628189c1040e2f1c78085a1139a25b408e88249e03200c45f811d11913bb6199910906fe00bc8cc4ee99446232e4c785a71195288e20e898782aa13dc768864708b625068b991089273272c4dd86579dda445c774462f8c5e16fa1bbc97f083a288c4c3887b1282140c19d879122aa100432b8c9f12721dcc3b68df30f9a1e0424a8d5306ee14ba4c3c98712ea1e448aa85510802196422b8c9f0ede1dc43b9879f0f2a1f3417085c11e02354a511ca2311053d762518f5d193d2f6609a8bd892830cec4a04ef39de614ba8b3c6590cb6281a827c6590cb6258a424c5030a0a21227d8c5510b7d288e20e8a2283fb07f48844a2394463b460aa8ec1223e147a511c45b22cd268e100880293070ebc6b1496785da0ca44b3478d855a33c23c2d08509251d167c6841289b7136c7d885bc8957016c05c44218066119220ec41d22520554896426b875e12ac49989a3087214b43c0878d0e8a413c1358420893f45fc79d441d92fe1e444c1841d22ae1e1443d83ad08720cec441892f02aa13dc22d907122aa13c427f849e8f0b25dc4bd897509fa116c838815508720eb427884ff12f2127e1fd849f1da110763c28a2310f610e41d68401083a1d0c3b5833b193e24c2511c5c30f0b1e144b94981880210723c2c64b12ee25d427e8439075a1004340858d083a178c4c087471be63ea43c2916e92ff466c4bf498388ce288c441898310f61e448b585c2a17b0ebc4c44983a326260a50dc1552299239e50d85a711cd33be20083b11ac633bc3ad81430f2a42f419b50e58cc23cba511c15509ee459c8b98ec109e2442428b82ef081e4394899495394460cec4a9519b867624da855c4570a0242ac6b24be787420f624b3ccf1055a096240ec9e512ce271440e811d0a122f9a8b9c01d005e45ca8ccc1810306012c088519793a220a44b889db19b546561588fcaa32725cc8b58974a323114c31944b9897228d42518832a197432c520849d106d463e66d880e995732ac337518d8ca63a9a8b7c49522dd462e2f284ff09c146261569184a30f053428d51858a361a6a50ec0f90259252e4a5833b1439460e8428c9ea303345c39744b9893e12e4420514f82aa13dc8ba9109229e00740178110a2eb13dc0aa917499eb33d46b1517f8ede1d646b1517d898e3eaa8b3c15509ee459a8bdc4570a02336a8bcccd722ef0bec19851758c8e0bbc278840f003e45ce08891689dc70cdc771833292fb1dcc4be517184c6107a8b3c64708c6442400e9166a2530d64894516f89fe14b236dc2e30db604128b6cca312c145ae22a840109560eac21c916a9c470644711516b88d610743a3875a8d5f1abc6b146a78dde1a9a756cead083945a60c0818501a2024a7b6c4551ed9459e088914ca2cb24bc8b1c33b12ed12de85084b7131528266a98cf71411447e057911ea2c301ec010914a98df01ec015910898cb2f7c6288c65181a401c637515f9e0a04c405b8ce4a2bb04ac187512d8cc23c0c28d80af225912be21c84aea2a7272c411896b22a6456e22b8cda90f721ec49651598caa194c4b1515792560cec4b9515592620cec4bc515393ae14044e549dba2a6276c28089d0a2a7141428189c29d471004751515191820cec45b514fa21206040c2801d03a2024a8a6d1330666068c0c04ef78542034c16c4ef59dee3bd28a5c333066a01f489e514980f601f419a51478976128425b88349aff029c05781e11afd451689e803522870544884513fa22a054489f5141a28212a425e8a40a28320dc252884aa27f4454885814d025544f617682ef0069398603d8e60a117339419a80ad211607840c15129866a0ccc03e86412251125e24b8f02a2770cac34c5139823a44de2008be6a26b0d641c351338302061406881e0a2631004257512f85420962896c1ab223d44ae3308f02a2530d646728335224f0ab434b510b85ce0da4334910b06313d161988cdd0c9134660838d1903813c0e1ac86988bdb0e5c20744af8a0212bc64f45538aa617b47818f449da31074768852ca24b07441c451238c7e11cc3394faf86a60b9c7d7512187a6160a88fc0b70362339288ec66505ce446e198833319ae05340a88faea23313dc8458184a22f04040da8180a22b0b9c1b48332a2270b9c1b48330a22300d4176904099ff141467f50ab8ede1d8c66d4491892242163b1876e9d8f42ac8424ec58ca2195450a4ea39d463b12013c02708212a162818a84804f009c27a907108b613b4763840ea21f336c413510d912226122acc66b0ab21922546c5090a062a32843c58b210d) (ReplayFast.packedGroup 6 0x33bc19d88188b773acc2a545b78692220a2c3c3af14590ece27d8eb90d290ea622a845714f90dde1b5912706610d2600a826189f6144475f908081d713f4240401581d6277407589e90752005432082e10c8e0ddc07583490f3243bc4ea89ef138e1944542866f08ae1ed43d9876d0f2e1eac6538c9f0b7616dc3174015802a0ea44c1837701d643bc4ea89c70ca60ecc280845704c227ba00ac0eb0b820ddc00a858713de2a144ea8651136e271c22982608b8303ac00a815509ee0ccc1a089ef136e195c4e345879c2a128453c43a981d625fa1bbc7e101d70ddc07583a886ef0ddc4f180eb81d60ddc87c89f48977169445e44b799be0e2a075c0eb0c8e12dc1a486410f32276c173868b22b20ddc344914709761b6c4b844b78b0e1a2c07582e7096e24cc49884a10b8112de2c3868b01d60b9c25b87848b0f03ac3238ed101d61fb432381551d8213dc27885171ef61a2c17382ed0c8a422c87b86930b0e421a345c37701d60b8417385510e92191c1a4868a8f3344a48c38f028d1725bc4e7865f13b2140422b87ab0ec2443a1a4c15522523b42171c557207d09ae0aa833281d709ac07583a884d703ac171426184d619ba075c261228e03aa135c7b50f661db4653906d09ad03ae130826b01d60d244e586530cde272c26887b50f661db43af8d6521b6454a1d9c65307650d261358261069219442d28ea3118912ee345866e869303ac1358261069243640a1913f12ae27421a4c0eb04d609848ac834912c625c41d9c4bb19990d26130915901d609ac1d986db199a0d641a481431a063a9c2c589c88db7274441490f108ae277a1a4c34909fa14b632684038bc61a021d9c4d109fe14044ed881b06b232bc34d83310f6a179412087971f610d26075826b04c2222432885030b4a0ecc1a488be876743641d988c68693140c2ce86510b4a231c3e989a919de100c33787b50f661eec3b68ca70f0e168c7b68cfd0a5e14b40c58349019a3672345c7b30f76329c3c38cfd0a5e0d040da90a88977050c75340eb84c203ac25d880f04c203ac25d833b102903ae07587908767050c1d942e58ca21f0a075c26b04c224e44be82f10aa213444ed87990ca2455436d845702ba1a2c6a981430f8e1f2488487ab0ec60794075849305ca1bc4790497d89a2278249cc26b04c212dc2e046db86820ccc0a189568b8324c4493850108ae328c3d9875f231d12de8ac833b14ce25e2135c26104d6260c344426b802a12dc4ed89d704d626ca25bc26111120554199833702aa09041bb84b7068213dc32889390cde1ed43d98797194e3a7467e83fb09fe13ba2accf0d0ab24512130c26106ee261c3a485c1227e3bec86c8cd7028605347d7866b13f6140c4fa89cf13e625f46b245c184c20ddc4c286db0286273c3458d6506821dc419887950482170236dc50306660cdc1a0824114121f1c3cb85c193ea154436d85c0930b1d241308377130a050c4b789cf2156209a4c2cccd13f50986130837713b2260e0aa83330c9a116c8388ed10d2207f24abc4a12319136679c84010f161dac26c489180aa37fa444c261002a1e7e2d288d8895b289419d895684c31f841bb89e306ee24fc4488015095a0b9c170864706ee27ec1bb89f512de154432d826113b21154281879f0ede1b6c26a426186ee27d42a8815509ee13c41fd8261135912b63a4889106ee005420e89f506ee12b477d824113062762256c37713f60ddc4b789d91112050c2568341066209044c1c6db1d9922262818333068233dc3e387572142260c4cd441d82aa1074884474986ee1d2449f47ed802a191c76844ad8a063db46ab8cf6802b00544ee87ed002a2224894814302aa261489f84ad139a28348c68a06939b19544ea8ea7138d261600a89b69113005449b801521f51fb600a87e186ee27b23dbcd5d08811e1619d897a8e930cec4c246db880226b22b0c5ff1f52189c7188624893f1ce435f43b39d4a3cea130c3b10e9217041308560802b005417183a98b4a2332171c37713c5005644487b7093e12b489f912902aa050c1ac9159002a272c4e1855108aa3b0c3b687970f56135c17084ff06621a6c12085e50b7d00562568ea713ae25942a88453095a0d643f08ca30f6a1d5c3cb87ab1dde11ac17082e301ca0ec41d483b30662005412087410b7e17042178404893f1edc444913f225205540a1837702ba273c4ec87ed13ea25bc85084530a0235942a8865f139a127c3c2876f07520ecc08f87590f3e1b6c77747b7911244a40aa8143112226cc4d884570a02194c2508d650f0a1dbc08b87b7221645b2448c377137d22264488888942f197c3194891a2ca285c4488a2313c23dd48ac8a23067624cc4988a679a22100443d4a23895a055488a833b124e24c465184530f6a1d5c23583b110f5224650b83771121285e851898586ee26124f0d115230e43324efccdb0ebe1eca4e6c65f023a27324d3c65f134d27362808784934f04743c249a58c06337c49ed12501711e163c284d691c7197c8c8481991c6169c50b437786ee27741bb881913bd20761a0868a8ac309942b04819927a0ddc40c912d0a32274c4d380271382269420091171039269e4f085a111991a2e32c84570a123ccc3454987805e450a4b6ca670a1229b24afc51b214d24f60aa88192252261a496c31d1fc920661bb8888883b)) (q (ReplayFast.packedGroup 6 0xbb4177900121ee3efc08584470256117c1a4834122b21f0c4e88971105226744d7811d075a135a26cc817083a263226bcbe307ca2f82104c01509f6093c32680170d02178c20184d7098a08244fa893f139e266c4d689fb05ce43641d684bb0286276428488d70402136226bc0151f06075427d854b0a8a111c71f875707120d5416fd0bb0171082600b801509f6093c32686810bc6100c7c181d5098a445c4fa893f0fd6273c413896f133626b44fd811d075a0ecc4ec845b02aa41c416f84bb039a3e740c1875708fa0bb466f907b04122f0c5ea825d17a50ece32f84570802142420e908509a9005e00b85a322ad01263cf8553076601242d187dc8767168c4ca4017849e005427d83b3002e191c32082ed05ce12040858f2f041a0c8461887eb09ae117c63f81cd13ea10044ec41cd82aa13c200bd10d002a005c1d9824f09f607348259123090d073600a84bb0a5a3e940e6452d802a13ec2a287570a4112ee00a845b02aa442401984ba839b07340b88ee2897713ec23bc40f09e10b7e0aa82de869300540aa8f7b20e214e400a84fb0306153c672404998de156200bc24f0c9a005427d8681076614b400b80490c8e190417684810b821a5c12c861d0b7a0cd2024c01509f6193434080171f5631bc4c383330662161c8af8cd7009218fc24081710642152c71f8c6480930cc4637801509f6170434b82590c3a00942dd40178c9a005427d868106d20db487280170c8e190417783290b6e18bc0988df70822195a00bc36d06d6005427d864d18de01241a4848108ee05c42a580171d3d11de1b6836b002a13ec88481fd004a1a4425d85428693012400a84fb06d20db44c381310692193487286810c7e117423b862f082637dc319832d0caf0c845ef8c8718fe31842dc8a13152204744334633802a13ec884801d22d1012600a84fb06d20db44c38131069231bc1b5847f090e18fc22e84131e5e0c845ef8c7f18ea01dc1c8804902e2152c3f88e9e80930574667910917f230c40f28f2101d20124353462f8a86187434a452d802a13ec296824e8b7b05c42a544d789ae253225dc4471e6d11ae2a885bc8767005412784c52219093e25d8749049e0b9c3ae424f89761d24201914f049e0ecc76289bb13ae28bc357441d8a1211aa201c01503aa13ec319863b0c820b8632b8680849f005425d81d5076613ec20e82e10c76190417782e70d02100c32b86ab049e1a2422a85510ec211542a889710c5e26ba201c01509f6107431d84028ec319445bd441d8766107412786890b4a33bc462475d930e00540ea84fb1df60d4c1c482cb05a6096400e81110126061a3a4d0f307651d0e00e81111cf518ce00a8f8303aa1b6c1ac833107120b2c12c802519bd12ee3c8916509760b9c17083b322ea15443a1887b07620cec499892708aa1954319474392f6256c4ba84550c5f19543ae44bb8f2212ec20e87430c5e24ca3a1c33b21460eca25dc3b312ee0cec25d45878cd20da488d446b88ae33621d9c01509f611ac170863b0c820bbc17383b30b0e1a0488681d50cae26fc35587428d170ec43454743935a27d44b789d913f60ec42a884550cb618ca355c1d509f605548cc465786b20e2430f86968b0f11ac31d801509f6100a2a7c0ad012512b66eb8f2088db0c7433a43b3802a13ec70785e3076e0b9c177863b05c20ecc2a781d52332050c195815511960e243a48e3f08da11548398551095a13fc8278cea8a9f1e4400a84fb1c1e178c1db83b322ea0b9c170855122ca220c22a84ad209e18cc26dc3b1217912b64d789d112e20ec450b43b385ce0bbc32082e10c8e005427d89670b6e104425689ab13961fa44dd87e712d60ec4229865f0c66153c4f88df31a060ecc1959198895b191c2db82e705c2154425685871f5642ec22a85510c8213ec17382ef0d560ecc8cc8143065633c485385e509fe136c200865713410ece0e6853907651aae00c81111cc1161e4e189650b0e238a256c551133e26c44b0892f1366262c32f840108ae0eb43558c630f161d0c256446d939627dc4b5882308da275a2dbc5111d81135e10088fa895b45c479c446b8b6e12b43b9841d0f0a2a445388ab51536114c1d8850908d61d543b584d702861d823c2c9ad19de2762236c50908d91dce2db89bf095b12b44e0876102860554465874908aa1dcc51789f70f0a358c3aa876b09ae14242d389068ee733bc4d789a108aa142432b47498e9226c43d5850908ae1dcc26b876f0f1e3ce4767892e8f5728f42d388fe8ee7267c1d6898a895b1d840a18155095a275c4a989f70ee6289c19d89588ee7115428484d70ede1d646b183b112951d263a48a82895b1d840aa8883095a1eac510833b12a112b63b08143095a1dcc3d5ccef10f51dce3b9881d22391dce284845712ee135c3b987cd21220cec4a144ad895a33bc50f833b129d1d8600a84fb12811d5e0a6911e88db114c32f811d134e124c0a1876103021d5c23647998e761d323c2ca4514021e1441d474994f628143a488448f0b14244d347498a12115c4d346db86da0534199468b875e28c232bc4d70ede1d646b183af13fa269c41845878762161a2e0c36b0c061a5a2dbc015130e13ec2db81d506b20e2419882a104b200747a38111030d16de2db85c1127624bc317ccef128e169c45d45c18b820cec47345c1a2c6) (ReplayFast.packedGroup 6 0x1934265493589d21dd2100c8cd13ba080449a47678e5a1d9a637c15521b124f6163893c98cb37144d54c6381aa1132630c1d50a89317e1288efa98631acc0334c278a46113a612c0c912712fe60f789ce8c6719346d5462f8c6618bc42f4bf18cd60c625f0c19f1b712f7e0d2819f092d22f61ac90a7117a33c25eac32f211e3d1245ec8bd22692f4e07790949787193472f43a387461394209474986220c540d6874902552ee61ac838488a70f0c2294b8b860e04c25bfc01d1c252dee15782fb1f951fb60d587ec838b14a40e24b79818e0a340524b75944a08e45164b718c9a3ff25b4c4e11c6233c25acc0e1031a34625aac4f309f6056a5a7c04d1b612d26029847e88a7334c2298ce89683115c7c04b3f8bbe094419a83310c8a03ec84a85d8902b155440a40f381de03cc2764ab589fa1212559c5f91cfd2ac603e82ad1d112a6e0b4815f167d2a5e14d821e952310cc8414a8d817a01aa441c8830d312a1e2a180d90a892a0e262867294ff29fc0b2815f169129fe5a0816917e124964928b2a8b5716ac58f4a7d8c1a3874307496996ee05845c24925970e05845bc45ab96ea05845bf45918b2229f448d89250b1224822cec20113d916462d5859d1232164448a492792d20804493459d8b16167448f45ab8b3216942d58aaa94fb29f45588595155929f62c785a1156529ee7c880b8944b00f45124a79847e01ba53ac03d00d125de0a08976926708cc4994a718456089c1808d0094db00e40424a6781d2048a531c4f91cc5291e0748146948b06bc51ec0ed025528c60a0818b12c528be268815a945b360415f4a278522348a512c23900cd288e2b4869e9443123425f4a1f807201a250dc0ab0899285e07c8130942736f477d8322941b06bc0974a09831a35840904a0780ea0a3412e8d0c940b07d41548224940344cc4fec1a1030127ee74d83cb113700340098d86905720ac0de81bb0ff120ae41581b9113527de2f0828293eb13cc28884ec93e703b409649f1856208aa4f7c1ad025d278e0638ff300d50efe2ff857c841b01541df820c93c3108c22149df8c863ed427849d989ee383a3bbc50b028e1bac3bb49d7866a0e240cf8e88939f01543ee49cd851e41624e5c19f00f63a224e3c0cf1b95270e6808228938300ec071815f018a26ee0a3884100d126de2188fd6936710942468fd6936301f415480b8935710ac1c983c893530fbc20c8e4a934f149c0c88dec934303d484a46d780761b5a4c3c19b1c19261606a8091003e10324c1c13d026e2da24bfc5fb0c4d25f62fd85d492f713d48214977826e2f124bac0b30152400a4b8c0c700d525be2aa89528927190431f81551d523b0222cc0e108b2124a4b5c4f71435259e1a082e492cb403c00a4963818a06fc6a7806892c319a4191495b8bc20b3c313495980b6016402b866b1062191418c495792a6094488249538bbe3aba348c5790d2125460ca909a902b177440a41cd89ee07324a7c0c11fc5253605f8e8488bf13dc22f494b89ea3b824a3c0ed2125250e14f8d1e9283063c73e493b84623fc249cc3ed007e01a2499c7070d72019c002821c8f4f04dc6db83e519861e9c00880031ced24c62fc840e925f0d2400a42c7859a0b1c05c485389e6214a483c35907120b3489448ff8cc21a5415990a691f7158468148e780a60ee2471c5150a8d0dde34b82ad06ee0cd407d815a917b0e14444c2a71e7d220e1b18361017121ee1b08697054e3552433c1d70711214e288854690a3140c67b4849815a1832423c63f0c8203fa422c07b00fa02bc0588e3722c1210637586b4907b15dc324483b83aa39ea418c66b0b0520a605690c49047061c0c180ef1e49195e5468657152d20768bf90ce9033231c46183ab118920562fc85d48fe301ec03e83368fbb01fc3ee47ed83620cca3f5c7eb18be2d641318c2a8fd71fac12e826716a91fae5a7825f18491fa66f8858088bf054c22f47e78156112a3f0c0451c2d1f761cb80348f871f0c5c5813716e11f4e2f987290e4d1f36004879a8f93038409147c7859e0a223e1c135027a2ee23ddc5b904891eae1d1840c8f3f06b40954791815614823c5c2af044d1e1615986108ee7123c7a6447789ee118c0a9847687530ea483e8a7e829f053c2764761889618b23afc66b05d219222dbc5b7184e306a3aed14722811d2618a86ab81f21922174c2e90d551ac60278db08d5f02b430845b7847216da355c2eb00691a9e308862a8d230ac411346898ca232aa32fc6510d6112ce25991328caf1414543464f8cca0c72319c84910a6142442544b9a15e12e2317c8570b7b140442845b7984e31022c3c05302211566531843914e9154e33284d68a9f13ec707452d81e203cc32444d98bbe383a26bc2eb062112f60d2851e897708fc11b8c40896706940c044b181de060a22fc46309d9100e1aa8e32869313ec340420988c2103a024c209009212cc24e8a4685db12c425e8840849f0534290420994fa211c2538a3a809320f424c884e802f005c127864d002a13ec10486810bc60bb477d81d506a60e241658259003a100c173898721b2053466b8faf0c9e18fc33787b50f661e5c653804921f10bb6176840322b21e7c33787b30ebe456434483490b4625721a4c5a309b10bb6201801509f6193434081d508b6055483884bb039a06047ce84ff0eae)))) (q (q (q (ReplayFast.packedGroup 6 0x2c7401b81ed007e00d41cc8b2895ff2c9417f8b1695fb03d40954afb9e5a0f9411c803d15d52be611e803d1d212bde0988b1688df38bc2374af1834640da576c38316492bae064806a95d3033c30d844495cb0ab42e78e8f081e104401984e3201e0962117c25d045e0b02571c2ff16492b8617d8b2495bf01d48084add819e0a741198adb87ca2a4256bc5ed16512b5603a807315a72c84568c32d16312b3e2b38ac715f12b3602d86170ace08d41478f191642351c38587290be216d487b4acb965e158c1478ac70d921094564cdf116552b1e000800b1a352b0e2b1805b0af22c7c147823500422b0c7458b2f07ee2b04562c07708461b22561c579163e08d41478563055a1804590807503d6361c65d8b2f08462b066f88b2c957f2c5c79a8dac957b2c5c184813095773da45904ab988663edc59a4a598ada0e3c21983d084f309e43584a398116061a519c13b027e05045b14923818a353248bc91704c6097459d4917966e097c5df414f89ee053a39fc0c91b32278233ec137024918ce3488579099f00cc1ec431f8c960b3c193831f0c9a0edc567431f863e28e41678abb099e28e452c826d1ac23dbc39f8ad705a20b24167825b157a18cc20d864b158918ce064864b0c9a3dac1938f25122e04d46e78ad4899f28e452c826d0bc218cc26745d5817a3daa267c31f147229641368d611ede1cfc33e86370c720b4416485e112462b2431085d514662b1c20984cf033e069427644cf8c6e18d43d48db30afa133a519c621159a09b42f086370baa2afc7b78635059216e451987a90afa3d842674a33959a19f431a8639033e068c0d28ab909da1a5c5618acb0d0a134c54e4923859e2b5c39f8a591246096c05e8a331ed5248e325864d064e3c9448b8b05027e04d4583892315a928ce51c82cf14662aee3258327158128ce51c8a5904da358432582cf1466103c55d8419158b0c9c57f4abb8c960c9c5814a33807209b431b85e104b616d440a85d51ec2188457b8afd03d60a5411b82451b4a2a3247dc04b02251cfe16482cf0e7e031405e8adb1ab62aea39fc31f0e7e2b5c32682cf04b628e447d8ad315be2b1451987af02ba05a48288ad095a709b46b08abd8c9a38aa52cc2cf11f51cfe39f8a39859e09e447dc64b21d51cfe167873f11f600fc56b867d0c9a184c51c8ac9157a0fb41368a331ac201a435e87530f822b2c4f08ac7081a13442748ab90306062c4e09051156d278620a89e094732b5c167825b063e192c875803f0c9a28cc03487af0d6a05740b486c120a239ac5694a338c9a04f4792891691f7192c1938adc8e7f348c18f86210c6e18d42f0861315c2158c2bf857d00b22b9405788fb0c760f4c6f88033003e35641058af115d22bb439f826f157a1fb41b3841915de2b9c3428a328e7f2bc431b864d15c6175414c90f715da0e442dc8a5914720ec439f4ae1863e188432582c915c23d841138af100660f64575856515f52b8618f862105920b3c5708d5b04da35841ec84cf8c96133c57dca5f11d6169452b4ae195e22b842b3823711d52be614e8af5846e1b22572c2d10bc236ec6de80791ee12b660c98cc30dde1bec0918e5b028d2b5e167864b064e419c5728031003619341de8acf9ece2bfa491c1a11a6d245e3258327159d201606483f5088a363403444cf899e159c2b48b14899f2be42b28af4863f0c7c167864b064e133a319c64d050e358471544cf87d22c0218fc3f10c6e18d432582c9059e201431084cf063e2bfc31983d5003a33ba402c3f107ee19341db8b0c899f0fc431b864b0bc21884267826f04f2354c2ea8afb15d22c4c6f8823d161616e448b85a31245133e17883f11ca637c41e98ac51616133c4028d60899f0fe416480210f520fc41fb82d1059e39440d484cf15ae355c6918d2b15b1201613683f9059218841f8864d05a220141db8b12900b18d434b80bd00e200843d4818905e219342178d9d014a1b4c3918729076e112c5878ae9161214dc11e8b1112861a144024d9d853e394c5844d81886a331a6b0c033003e427256bc64d076e2b5a267c64b099e0c9c56a4d5787f2192c32682cf04b635846ab8d5309962c3a267c64b0c9a04dc1938add160e2c142a084ce9ac3330c35c86df0d82192c05e8039010a019c0ae85af21b9355e32683b71589354e02786329a4719341db4d1f85323c6a68cc01107912ff611b823d1835239619b81a90661201648e858d11e51fce40287f290df08f411b8bfc901319142e68336900b20140de81b910dd201647281b710e91fce404880503761fca688c5331c1d34367738d628fc7137465847d58bc23e2a1dfc6430c7e0efa010c0210faa16943f14cfd87ee0fc45d54b97846e08fc5cb4b8f84c6097c5c74cf7805a0f4a677c2250afd306632086450af91fbe1f48e7080431fbc66c802097db3e1c5b94b45968a2fb40b28b7c94f7399c316402194f6008418e4a7b815e02c4010807d00f63f941b986750c820ce2010c021015e029c0588ff714f6006403e802b00f6452419b86410cea0df47c482050faa2d1e11b823f047a30625a1c165168d24965a1892499d7190482e455f963a157c5944ce98a3e13cc2784ce580fa01ec1b48d1299b301f403d8e3499a705840e04ccf88fa0ef23d8c7b11b864262657c5e11c1d32ae83b8284990f0cbc3244c7f8c96) (ReplayFast.packedGroup 6 0x2dc113869116560894178856303120fa44a88b3308622b8c58b848f03f233140924951835e06c40d28b1700562c6a4a1c23d163923ce5988f350282068458d47db89f21212391cb2b0263158c1eb4061964a15ec05b8131163e018458b867d85fe36622bdc433085e2b0459541318ace08dc14e818902622c5c0d08b1b018a2b3c1f483f116560e8e7298b2882630a740c481371636067c0d281a316322ccc593807305e6087c38087070e16031c391872900c7250c5914061826e2c6c0d18b27034a2ccc3428b25022e3cd42f2813100c61a6c03088f283f3123c1e7413183462c9c14f81a516661a1421a819f163201cc0c480b7014a1b4c3918729026217d42b1822b1ed20bc44a88b20826302ac05b861319722c8c30c8de3165d02ce17880b7044a28140f68b21163a01d414c8131005500360068b2107a2158c7b4402b818a2c9c0c480b7016602bc55b802b166a1f6c1d1823d163a2c940f6906f1ec215ec18082f705e2158c2b88b2b0c920fa40fc8b3303562c647898d791eca1b9c6618b290e6e1ae4581806908c6001c1e5842b1e2d0e8e3ed802b166a03145938189016e2adc33e82f11a0e2c7401e89f1044a281403385630aee15e40f28b210d661adc6808b2b052e2c2c3868e9108622cb459983a30b6a092233ec02b166a03140c48d81163a00f46c8806716321acc0d586dd166619f42478633165536060158b35018a2c9c2bd8b2b07d207e40378b330d6606ac36e8b759af22c623edc02b166a03145938189016e2c8c11f857305e2350c3e6c7251d0515ce11f8b2706f20a44062906f163a00f45ba825b04ba2c840fa8cad1942096459585630b9e3a44596402b818a2c9c0c480b71b0200ac58c81ab16661a142b98b230c2e08fc35287bf05e21c6483786b7144a2c722b9c0c500562c640d58b33086a36045938189016e02cc0578ab70fb608f458e8b2503da41bc0fc8f6105e20c0417b8b2b0ae6192407e8b03165235f47b287cd0d651f6e59984350fb60bc46838b1d198f331c6e2ca0500ea2c823edcb2716661a1421a85e5018a06246a187250f26250c2b1869b1ec21f6c6638b1c8d4b03141bc823f1bb20d3a2bdc0b70af23d620fcc0c5031202ac05b83e9091e10c439887a7053e0a4414b8b2f166a2c8c590862104da0b62015cd81031201cc0158b2b0aca10cc1f486a51b6e06ce11e81ed163900ae0da8117028606cc0398d810bca2adc6e2803303f207b40fa8b1d07b208f42bd8cc71a0210bc0158b2c9b8b36046db8dc3885e2b026e0c617058536de0748073031202dc3664d81815602dc059809b05320a7c1498b21164e2c8c0fa8f9f035a06a458d8b17163204dc5668b1d007a08f46c88d2385e20892566c3671a0d133e02d802101723c6414582af054a2c8458f8b2303d6348c10e870b0e52387c2dc8acd165911be0648d9a8263068c0d88b1b1b022cca015c4e51e620e8a012c1f5164207b458e802b004a133c2bc813108de2caa267c1f5164207b458e8033005600941ec8b2b091e12345998b311c5e1a4c0d884cf1eaa2c1406e4daf8af20f626d6c299166a0a345918131099d2be657c856313e12be604d8dad1646341c57c8b1c9b5b0a346ce4da5852236926d5c28d1b4b2c8c06d8db29b3b28145904d99844a00bc0964d6181ae373a6adc4231aaf0e442034d5387e235361ec83951651348e01085671bde2cd209cc5631a462cbc1548b2100ea0a8c59182b1166a0a2c0568f5b0f361e4c37a81390bea184c2264139816e1a0c3428b330a3e148c29d853716362cc41bc8139038d348e1548b2100ea0a8c59182b1166a0a2c05b80cf0852186436986cb0e521bac2f885f50b721a0c3428b2d1666148426884e916323c4c0a54d1b83320bcc37f8d4b1a7e1c1400782208dff00240058fee8b630a2c15182a5163e2c9c0f582f30abf08843718fc686131864864420399d2071a0ffc18d031e2c5c1848b26826307a40ff85791656158c05d803d07d208f40358e910d661ad4596870d02621bfc591825d1e12080c2da85ed0abd04c606d8b2f026210942148b2b0af22cd2098c0d71636036c59780bb01561b74396803d0ac601d455b85b116560f9474687a315d6004435c86fb1a36027c14b8299164e2cd42b8857702622c5c09b848f02422ccc17886931bee147c1ba8523038d04c618481310d5703dc3554d1b998e1e6c58b818b031e2c6459383091e0916c606d8b2f007a0fdc575856303fe1acc35d8d290ed2346c58f8579166a08f41fb86150b62394c2af4d1b83d20a54118821c899f036c5978d230176036c59780d71636346c58f80ad1a9a2cac26782269a9b035c58d8137031a01d406d8b2f017602ac1f287a7091e29d459986b30d7a1adc3cd875316160a645938b351c161a4c3098daf0a3d348e2118425165a3b6c5954d1b80ea04dc0c6829504623964663858505e2109c2148b25164e2ccc59a8cef86fa37da674c13715ed32d61468f2a96c71cb45708cad19422cac2b183e9079d2cee2138cb4966f06c434985cf19d2148258acb251a5a2c72589c61305ad2c461f283e7165e14dc5984b0d831e0a443cd4b0b80ea0a5c6a54b09813a02842128423084e10a45958b2d16662cd403f8edb11122b0c5914b07851e0a545918dc116412c1634985370a3d2c0e1cc8f0e9603016455b8a2500ce)) (q (ReplayFast.packedGroup 6 0x2e405d8ae3164e03d458c807301f203dc07e80df00622adc34786930c922ccc0cb8931165a10b459d4cb9907a2dd611b8b1e967702943779098966f008c0148025160f02ec05c4ae381ea0d0456cc0f7066527ee2198ac0907b2b8c41e4409804a04ba07ec28b005e102407e822490832cbc79680db16362c8c09b83e914f103f656c8b3510822cac07e84090146037c0148025156e0bc41758b070ac6181430880f908c62c5c2908b33130e3a1c3738b2d0e6e173c0fc8b2107c627ec5974b0788120a2c57ac02f044d2b66204828b005e089414f8ad9164d2106204884100561024018829f1b5e2cd256ccae108112106204828b107b00bc11240fd88120a2c01780fd04491ec684c8b2c81fb102407e8b35053e00aa07ec0290516008c2048031003600bc55b913d01fa089c308c571107903f601880290046006c89e84090516037c017802501f2118c07e8b1708262c6459686110ac615e459583330f62380c5994611845a4454308440981360a2c06f80310036008c014802f004a2c7c14e829b051e0a5459a8b2716462c847a180b9163644f41968b19081209648238dbb163a3c2c306860b007a08c4599868f15b203e42318b17082604dc5968d831082426256cc56301362adc324856f16563a447db8b2c88132c7c14a8b2105362c9c196829d166a00942048acf96662b363498b3708c61482204cb1f052a2c8414e8b350b9e2cb42da829b164e0cb458c80a301be00c426990990de61d04204839315830f4c5954abb804a2c1a4fdcdab052a2c7a4b8c6950c7a174a192c4e1064924c62e5840e91e7009409547bb82562c5a3dcc1911675157e14e848f0ada157a3a2c429086610bc5978b2b165a01fc3d446a58d062c6c0c682f1014e2c8c012813701ba2c9417d8b271b4a1a92364c1990d6e03245858b210d661cb400480110f360a6c58f8f690ac615e43d18b2a85330664064813706061b2435986b70e5a1b74090800900220a6459a8633165610943d18b0b0ac62aea364c0c907ee01a2181c199019200040038003007a048458e86e71a763d8439b85630f462cac2bc8b35053310a414f8d4a843308cc4b841b3818a050403441638e1634a439b86b30796001c03640b385321eea030cd151f7500960128061165e02cc595806387da0e8a012c061165e00942118b2d01662b22012c1b31636018459780c9004a2c7c03180730002002458c81a703522c5c593813720ae39b2031c1b31636018459780c900c6009458f8189046e2b043648b3305362c9c0d681a9159e2c5c58c8f1300de1ae40b18ad8842b1d4c22041b380c22cbc0648063004a2c7c0c4819f03462c64593807305362bd2031c56301662cac0128b1f0312018c1ec8edb072a2cb45948077007e08dc6cd4063804a2c7c14d8219042a2c9c5678acd00c502ce0128b1f01662c5c0d68b270536018459781a1163603341f28425036608dc34f41b3804a15a458f40b380c22cbc2128025163e06240598b1b019a06cc2478b33036206ac5938b191e260a6c1798073026e34d20d9c061165e02cc58d8425019a1e9a059c061165e10940128b1f033e06940d18b1916662c9c064848f0f7101860128b1f046e0c0c0628b1b0342067c0d18b1716322c9c17980610166359c3728cc3000a345435c81b30ac62a5a030c303018a2c6c0638b23015601844798b350a82188422843039262009458f823703120c0c595856907d227ec14d8b27159e1d14566cd1d00dd0c0e0128b1f046e24c40c48ab71be22cb403b8acd159e2c9c5ba8b1707a600c41818b2496eb0a6c17981310e012b3e0d181ad163604dc58b4acd9be22cb40128b1f046e2b045998931159a35f41d14acd80ee009458f81890d661adc3748f49164e06b40d48b1716323c4c7e44931804a2c7c11b80ab013a15ec59a8ac1166610c42168b2b165a0e7476d893108992b060128b1f031206bc0d881a5162e2c9c82d8b1a92a319fc3164745831206b40d481b1162e3c4c8118b328cfb0a4c6e041f7818e28920d9c06d07e20fa4594812587aa2caa059c1a1033e2c5c6958b1880c7068c0d681a916362dd458b4025804a02dc33e8b2480572b84593402580562cd458b8061004a018a015cb17016e00ac11281250d220bc4595813716362c940cf81a503463c4c5998b270166261a015c02b004a2c5a059c6df0dce34cc39b80b303ca07b40fa8b1d1642425c12d825d1ea22c8a059c2270d22158c595843107d207e2031cb1b03462c9c0d28b33033e2c6405b802b044e0894092856305e22cd46958435053e1b946db87250f26031c031402b9636068c0cf81f703ea0ce2012c1b3018a04dc0598b35024a07b458e803d00ce1acc36e802b031206a40128f13024502ce09b80c5036606242bd80b30e8a0004001803d1a6a2c74149802b159a2c8a3a2c137036602cc06281890e8a019c0048f628e8b01840d98189018a02cc6c88d2f16320a7c0d48b26836706cc58b80b7164a250c17f906e836702dc0d982f10e8a018409b8065166a2c6c4a1819f034a07b47ac8f1316661a442b18b2b130e123c21886e70e6e0f3a0d9c0b7036608923a2c189015602dc55b8951047a08fc5998b1d164a2c8c8378f5905fe0bec17b82f106022c5c0158b1b033e0e0c7a88b191e260b741368d2b102a1b7c375909902962cb42688744824b) (ReplayFast.packedGroup 6 0xdf419283728abf38945958339162e037c15082a516422c9c17986e3130d143e1e88b2306722c5c0cd8e251656123c0a58b1901fa037c01282a7166e056469f850f05e62c6c593838101ae05440ec415982962c6401881588a1f0f4459182a7166e0ce458b819b1c4a2cac24780fd01be04dc69c44098ada08cc15c43d1818e0ce458b819b1c4a2cac24780fd04660d462b482b882b301d403b8b21165a173c0ac841285733a6c44d83d0829738945958339162e03f4039819306a22c7c2b88b230a1e031c2b1814b1666123c21886d30e6e0f4400982331b0d052e2b8850f06a20ce40a188471c4a2cac0a5842b165a2ae42c1414b88122cd42af8b270d2600a42b88b230572008c01280c701720ce458b819300e603f406f86cb0dd6052c26887908abf15c45918351163e0ce458b82f30abd15c62048b3506a22c7c19c8b17032601cc7128b2b01fa037c0118029004a0a9c59b80b901ae036c58d8b2f026e109459287731a6a2ccc17882f319de2c9a287c1430062006c01180290b6238945958339162e00940a18409166a2c8c15c857106a22c7c1798b270e062ccc2478029004602e4063819301fa01cc2fb86d30ef61b2c37580df00621abc341850f09a2134c59685cf08251abe35785cf0f611c0e0148023017200c400d8fcf227a2b3419b45f786722c5c1a88b1f0ae20bcc5938b230572102459a81431c4a2cac018801b004600a40128431085602e45998b2d1f9e173c2d8d13d066d15c659182b906a22c7c7128b2b06722c5c0118029004a15c421280b91e5a1e9458d45719646157c59380c708122cd419c8b17032601cc7128b2b01fa037c0118029004a34fc247848d16662cc47178e0b1f9e2c146f4455f8572031c1a88b1f0e2e38945958339162e008c0148025084a02e4796900716350ae60638409166a0d4458f8339162e064c7128b2b01fa037c018802505660ab45938b2105e60ae42b8814b086210ac2688b33165a104c303852088130d4458f8339162e064c7128b2b01fa15b421984090abe2c8c0638cb905e62cec593455f881238945958351163e15b419c8b170326037c01282a1054a2c8459381eb0b620bcc2af848d1aa232e45998b310e0603243758b2f205e052a204c023005200945838e25165610cc1a88b1f0ada0ce458b819300e603f436886d31a2a1cdc65c8409164608cc7ea8013000a0f4408e8d2e88130ce458b8351163e32e459282f3164e38945958433032603f403986d30e6e1b443c986cb0dd610242b680df006200941be83730d0617d42fb814b0c2616d426890d3165e104c6d18b2c99733894595843306722c5c0c980fd00e61b4c39b86d11a2a0d4458f856d01be34d4420c7010442004c03283ca88133894595843306a22c7c2b68339162e064c03980fd004600a401282f1166e1b4436987011a2a1cdc11982211646004c6c783e387960f8c5974351805e0d4420480c720622c8a204c14306a221040178cb905520abc1518b21164e2c8c204857099730d4457a48419c4a2cac19c8b17004600a40178025086610c42128b3516662cbc1588e891b1e08b405c82eb01fe118c352879086a300bc1a882af0ebf2b8411247179c4a2cac19c8b1700e6064c06f80fd1a7e1234598848f16661b4439286cb0dd625041a5814516360dd40ae8dde8ae338945958339162e01cc0c980df01fa34fc2468b31091e2ccc36887250d961bac71c8df502ba25041ba8ddf16350d4659381431c4a2cac19c8b17004600a40128cb905622cdc1a8842501722cbc796884101b62c6c3598b230dba35e409b82f10ae50d4619c8e25028632e41588b370ae22c5c0c98073165603f406f80310036008c014802f004a2adc36880a50e4a330c38b898716660d44341852108c61d7c1124cb9908e30642be864301fd2cee15282ab16462c84063823315bd2c465938f1916412b8e19c8b17004600a40128e3101b62c9c6d982f3163d2b6e01f873f1f7a2cb2567c32d16412b1e09b8b1a93f727ec0354ac1846608644fdc005043524c611b8ac70e011b8e3718fba907b0a8c38bc02f1a451bc606b8b1b026e08dc38444cf9a7e1026178822885731bc439287130dda1c140f582f3212e086c15c8df486731c5c2048b35055a03d4159833888131c5c2048b2301ea0a94150833981ee0ce2204c4cf163e2c9417f8408899f08cc2674809807e3532267c03113f6031c26780f5163201cc07e8031004a0f4c595856d0e020bc409744cf8e2e02b407a8b1901fa008c01480990142065c0c5819516662c6c5938e2f1e860abc59a8b23163e08cc2678b2b15222b74588844b165d133e01284ce8e2f00c45608717166a32e40148023004a02e405d8ae3164e20f458f80f5163203f42b6843310122c6c0c58b3a901302ec56d8f2c8e2f03d407c80f7156e34ac38b88090c9109263818d3304911c5e4988cc50c1e184c01280f501ee2b8c5938d2b1ace2cb465c8029004602e405d8b1901fa037c185833706e60dd466f8b2305861c5c3759099159d331655b80f501ee03e46958d67165a158c2b78cc51655359e2e783369a5724c45718b2701f203dc0188ab70f0a158c2b78b2b198a103c5964cc5997200a40118025017202ec5718b27107a2c7c07a8b1901fa10ac59d818b16363cb41f2869e967701cc38082f113dd24c60148023004a))) (q (q (ReplayFast.packedGroup 6 0x2c9c0378df70d720dd437d82030a46008a014cb1b1646004c09b809d0142009405c8029163e00ac593837900ba0bc435280610a4614dc74f8a09038e2cc430780030df215e435b8b2b07d206ca030c0250a3d017600981370ae500ae58d8029163e009400986930a3e2c6c09b80250a6e3a7c5988e0b0af22cac1f4848d106900a60098137013a0284051800d004a1e9480382f1164e37dc1ba80230a463a7c1018e0b0df6158c49940238d26147a009c2b105662c7c8038b26801b00c47128b2b02962c6400684310856157c599400d82962c6419c8b1701fa037c0118029004a0034599801300ba018459a8159017200ac5978f2d1ba62c6c5918137204d00ae0158127163500ae09c805d00c22cd40ac800d16662cdc009802b163e38945958339162e03f4011802911120f945918e1102a61cd439b8d150d7a2b0408c806e82a7389459583e5001a2ccc009814b163200c44d5855e8273018459a802b163e003459980230052049c58d888904662c8a093c05d166e004c7128b2b06721e9c58b4061801a2ccc02e8b370026052c58c8e2516560ce458b802300c22c8c6e98b2f024e1e9c58d412780ba0034599802300c22c8c0148f3e80c33894595802b163e15b40068b3300ba2cdc0098339162e03f4011802904660ae40c68b1b1d162b74597405d802600ac58f8e2516560ce458b80fd00ba018409c8b350ada346c59382a505562c8c59082331a8e1c2c39b8f4f14b22cb46588b2880c3004c0158b1f001a2ccc7128b2b06722c5c06f80990192031c5978b2315c60a9c1508127166a2c84372856d00c104e6009802b163e0ce458b80fd01be0acc1568b27164206641798dc680bb004c0158b1f001a2ccc0a58b1906722c5c07e80df09d22cb403b805d02722cd41598b27033236a209cc05d02962c640068b3309d22cb4268801300562c7c7128b2b06722c5c07e856d1a363d5c59385b905562c8202ec013001a2ccc19c8b1701be026406480c7165e2c8c57182a70542049c59a8b210dbe1cec1e7401380562c7c0068b331c4a2cac19c8b17004a123459880130192031c59b8b2f164614dc57182a70542146c59a8b210ada3eec5f983ce802738945958339162e1234598802b163e0034599814b1632008c0148013031a066458d8b270b622cd402e8e8b165e2b7479f8b2280bb14e40568f550eea0d840a990a4802700ac58f8e25165601745938013054a0aac1598b2316422cd403a81eb0ada08cc7ee4013802605641078b34802700ac58f8013164a0bc402e8b271c4a2cac0068b3302962c6407e80250da61b2c3948d330ad204e41088233164633bc1be8b35065a0dcc5908683048617d412d8b12827300ac58f814b163203f456f8ace80273894595802b163e004c59a81590ad204e202ece2516560ce458b802b163e03f406f82f300262cd40ac8d4b0d9634d435b870502720f141e389fb00562c7c06f821300ba1a8209cc339162e03f406f8d351a961c146a4802b163e38944208b2a802704e40158b1f001a2ccc0a58b191c4a2cac07e80230ada083c6a587011a921c1411982211646004c6e983e2841f3894595802b163e15b42f2800d1666052c58c8031004600a4012807500ee1f945908b2d09d2104c05c87910ba2438209cc02b163e0034599814b163238945958031004a04e403a807716422cb415684e908262cd429085d10ada43843f2413982722c8c0158b1f01fa352c382820f166a0ab459082331a1d083e7128b2b01fa15b4119821e827300ac58f8e25165603f415382a1166a2c842b68075041e3eea015c32506722c5c01582a31646031c1578b27033204e2192c00d166600ac1548b2105622cd403a80fd05462c8c0638339162e0abc59381990da61d041e7879b0dea1b4439280df005e00941928b1b06f2133c0cc851b0a42148c34181c7023a0d3a1e7c14b1632389459584d109d21ef4596432580560aa4590807501fa0a8c59180c706722c5c1578b2703321b4c3a082b1166a0034599814b163238945958325091a2cc429c89350eea2cb426887bc864b00ac1518b23018e0ce458b82af164e06641548b2100ea03f406f802f099d00ae1e883251c4a2cac19c8b1701be00bc1f28af50ac60f3c3998cc3044a0bc47dc802a87a30c940068b3302962c647128b2b06722c5c07e802f091a2cc42b8811b026e2c6c29c8935165a0f44354457186722c5c59b80fd01be00bc2b886cd03322c9c017875e8b631a4c7aa4571801a2ccc0a58b19006201dc2afcb2d0a1f13a42064325801a2ccc59b814b163238945958339162e03f406f8023005200bc0128b2f1d162c6c0c68137064a123459885370a3613a459680770d990c960068b3302962c647128b2b06722c5c07e80df1a721cc403b83df165a4024594400d805e0c9458f800d055e348c1928b1f001a0abc19c8b1703363894595848f02962c6407e80df166e34fc03a8ace87a3158c113400d964e389459580df06722c5c1e889870dce1cdc69d8325163e066c24780fd0a1e34fc585800c8a1f031c59182a3166d0f461928b1f107a2c8c06382f106722c5c0cd802f045204e4112432586722c5c1e882f3064a2c9a1e8c3d116463894595850f166a15b42af8339162e066c24780fd01be2cdc37f8d3e864b0f445918e251656143c59a856d0abe13fc01282f1164a) (ReplayFast.packedGroup 6 0x52c58b80bb00ea00245908121208a330c59486b91271016e178814b162e2c9c0cc8013017604dc58d8f2d01ae2c8c119805b1652394c59583e5053200040058e570431016e01f813107da366c359800b1a52086a02bc01301760d42009c2a31656015c02e8b1f046604e40a58b1703322c9c0128193163201ec02d819b166638bc59a8013165e186478c8b21051e031c0ac86b30d7634a438d8d47058208bc2b1825b163a34141ec415980262cbc1518b2b00ae017458f8233074604c601f83ed15d5004e00982a31656016c02b805d163e0a3c11980c7004a04c401080b9055a2c8403a81591a962b7c35b85631d0235320acc13105462cac02d8025004202e41598243164d04c61518b2b026205645968b3505462cac012805b0272058c78c8b210b72017458f81eb00ae0a3c11982491a8d04e60ac8b2d00ee0a8c595801300b6015c02e8b1f051e08cc063802505522b7c09c8b1085530a8c39141398026015c02e8b1f051e08cc063800d004a04e43804163964e00940ce818f16662c6c1eb8cbb0a76340c28f415985462b22009c2a31656004c6e18b348027004c0b18b328027015c02e8b1f051e031c119814b0026056459382a31656016c0128435085a2cd459682b31a79004e0a58b1705462cac02d8057004a15ec59a82a91666109c2168b2f165a34f476d80130c02378c58d42a98af62cd40b1c14b162e02841518b2b00ae031c7298b2902c62cbc0118ac307ad058e05082a31656015c02e8b1f08460fb459681631db50a8e006802505520284151411985e20034012811915ed0aa602b80c700ba2c7c14782330ad20aaa08dc00d004a046c3dd42a382560a8c597805700ba2c7c1478233018e2c5c59282a90ac60ae459a802107d20aac6a28431165a2ccc011853b061a0c9459389751c5d0c9611982f3152e1c1c6948cc30d663ee40018218861b0a8c597853b091a379449a8b3109ba06146f042b98552158c02b805d163e2c5c1518b2f051e08cc0638025152210cc20483e718ae2b7c2478b3116422ccc29b84510a3e3c6468142a9962e015c02e8b1f051e08cc06382a9166a15b421984090fca361c380879b000a047461842a9962e0a8c597805700ba2c7c119856907d21f944e68d3116663c7401142a380ae017458f828f0466031c1f2842514450a663cd8d4b1b3638443598705000a01bc08e821a8487003401281990f75017614c82b1166a015c02e8b2f0c320ad4315823f07ee23ba02ec29905522c841588b3500ae031c11f861700ba2c7438782430b6a16e438c8b2d0d6e17b4058ce811651017602b829905622cd430b823f055e2c9c154828b00b2031c0068ab703da01744e78b2907e23a0447780b10d761c6c33e87bf05820dd458d825b1a0a009c7fd892f1c7502c647788151db623ac2b28b2a80bb07b402b823f05320aa459082b1166a0a2c0588059001a2cb42dc805d1d022ca402a8035072a0e6c59585db07d223b214cc059004a008405c4243851a090a02bc0571645084601f83ed0e7d04e617882f315ed049e1078b1a816b0f94575409d99d22c6a02bc02100ae158c1088057004200942b38569166a2cac15384aa80af027402c8b1f046e1f6404e805b00b22c7c11b805719d6049c335831500ae2c5c05a8025156e0a643e74127964a0274093805b00b2160405a802519de0df41b98fa905b9049e02c8b1f046e016c595805702722c5c0068025164e256414d815903320aac2c2842519d22c945978b1b070634da04ec021004a027411b8db3163d02761518b350042009415c830d163e160414e80b9013a0a94593812702962c5c0cc82f30af624c2186c021004a36ca15cc021057208461088b1e85ff340411342b985462cd40108025053a36f405c8b21013a351c69486b305722cac21982aa8573354c404806a85570fa434f42a38042009465f4299a0aa2b1a13dc395073a2ca459683eb13c1090e12e82c0843f0cb45934213884a0f6c6fe4211804a08446d941ff96462b8459381ff00f6344a0ffc21303fe0bc4063800d05ce3a0c39087250d6e350c580830d162d084e09b8afe842341a406b8b1b01b62cbc107cb2505e20bfc17d8b1705322c9a101c00d004a123455e4163886e08cc14780c70ac62b145658b2c82b32c5c0cc8abe82a70dec470413982722c5c01080c7164603245978025013a1ea459583e9018a2c6c05d81531c9e2ccc247883482a7031c59180c515da2c6a09cc0c51636031c59180c9165e009479a8aed1a6d02760628b1b018e2c8c0648b2f013a02ec0068025054e0a8c1508b35163e2c842b382371a8e04e459583e902c604ac8108f34827304e40a5c00d11e504e60628b1b018e2c8c0648b2f004a2c5c5928383027234dc79a4139818e2c8c1518b1f054a2c9c1798237054e2cd42b382a11642351c69486b30e0e330c04c8121000601b4093c3f1074503f6151875e80c30fa4783405d804a01644d88b210d761c6c3598789004202e46d982b1055e2c8c59a8b27018e08fc30b842f1d3219f41a38d1e805306447a54023963604dc04e80a1014600a402c8023163e2c8c3108b2500ba2c9c11b8cef05e21c2202ec09d0146016458f80b501522adc1798e59163a0b6413d8535089d00a60108025005200ae1538d8e804704dc04e80a1001a009402c8b1f0f4a401c1198c5705e2)) (q (ReplayFast.packedGroup 6 0x2c6c09b80bb015a009413681ef065a0b5c12c8b190bf60dcc1fb82f100de34746bc400b96ea002458d80030026029c012800b164e0a446d28b23165e083c02d40098006004c06b8b2305222c9c1468b2105262cd41478b1f0146052c58b8005165600243598b630406123c59885b11665002600980d716460014595800305222c9c1478b1f15f62c52002c00305222c9c1468b2105262cd41478b1f15c232b2001c0130152000c0028b091e590016001800d002603740028b2d00122b22002c14b162e10bc2168004801b003400180a102962c5c00980bb015a009406d80d70e8a2cbc58d8b35084e003c09b8b33163e2c946778b27046e1612006c0030142052c58b801301760bc40068b1f0de2000c178800d163e008c21b801301522c2406e402382962c5c0098b2f1e5a036c58d87a5164500361788009165602840a58b17002602ec0068b1d001e2cbc79680db16362c8c09b82390242350c0ff8f130e3607d401186911669008e009800f165e036c5918f2d1636185c3df821e801f002459584290c662cd2006c013015a002459581ed044e15e42bd8b348013052c58b8013084a10cc2188b2f1e5a001659a80231665000e0048005163e000c005cae11a12250a001c005163e00240a58b17000604dc5928b1b05f637ea001c003001e1acc386814b162e064c58c8009000a2c7c56a805d16460cb45908b1503d232d2001c009000a2c7c56a814b162e004c05d8d2f000600f469a8b1d05e202c2002c005163a079c00980bb0012002c00686b31a52086c02b870d00be2c8c65a8b21043a052c58b8ad5065a3fd40c98b1880af001458e81e7001600343598d290436002400980bb02322b543cd400d800a2c7401e800b02962c5c00980bb00ce04dc58d81591e590016005814b162e004c054800d00c604dc58d8f2d013a1acc0988b29000a1c2c382873700ae01d403b8b2117f22cb202bc01302962c5c09b8b1b1e5a04c459480bb1a96046c7298b2b07ca36d405a40058016004c0a58b1700c604dc58d8f2d013a1acc0988b2900aa00143a580d7164602ec10e821b0ac6046408e80571656186c13d83d8800b04c459480130152029c00681e5000a00d405a839516550276004814b162e018c0058013017634a456a879b0232064c6878ad280c7002c004814b162e004c05d805f1646018c1ba809d0d721aec09286fb0e362c6c15f818d067e248a04ec00b002602ec033800f00020272092c37f1649018e02f8b23001600240a58b1700262b5404e81930336063458c8b3316363cb400786b31a52018c5958add166a37dc1788d0f159d018e009814b162e063458d8f2d03362ccc0c98b19001602a4053800d00c60494594861b15b5049602a8395006a079410e856307a9018e009814b162e063458d80631e59003e009814b162e063458d8f2d017624e4007409d80be2c8c005814b162e004c05d879b1a9634bc80986b30e0a0014037821d078a1c8a02fc00b00122b5402ec14b162e004c06b8b1b031a036c59780bb0f3634bc359803f001f003c037400b8012052c58b8013017608cc59180db01ae2cbc58d8137031a2b543cd8d4b0d66352449c805d1652001c0018d35042e1e8c005405d802602ec49c8069001f2ca41f2800b9ca62caa004c14b162e004c05d8b270332002c59180db01ae2cbc58d813700122c7c1798e59001e2c72004c14b162e004c0058b2301ae2c6c0048d07163a331c02dcd071285002e004800b047208cc04e8b1d03da2c7a005c0130176052c58b8b270332002c6a587050f361acc004805b1652017458f82f30b0a1c0456081390ac6017c05a812480bb002402e803d163a02c60f68013015a089202ec00902962c5c5938199002602ec005879b0d6602b400680251a5e33a458d8f2d20de058c58e405b807e0172005c009164e052c58b8013015a02a4006807500ee00040058b21165a016c58e81ef139e2ca404e805d0d6634a4058906f163d02c6179821a813b004c0568233044a2c7a02ec01301760034012813100ce3cb404e405b8012052c58b8b270472016c58f82f30fad016e6e2800982962c5c5938199002602ec054800d05e2016c58f80b100ea01dc0048b21165a07d40938b29139e2c7402e8b2f1e5a036c58d8b23026e048202ec00d00ea2c840fa8077165a004c05489cf163a01cc58c800900020bc40a58b17033202ec21b805d164603740908f3502c61acc36e8e531656261c59981eb8a7224d20b1c23902b3004c05d83f700d504860908d1d1449049e058800900020bc40a58b170332004c05d81271646036c06b8b2f16360fb409b8f6300d1049e0588077165a01d4590800905e2052c58b81990026049c7968b1b026e04843e686e4824f0ad400980bb156e10dc1f680dd164a0bdc1808e810d761af438d8753047e186c57482c30582148c1ba825b03ba41ec4b585d10f561922058c2f102962c5c0cc801301761e6c359813900ba049c0588b228273004c05d8b2f1e5a036c58d89411645049e0a58b170332004c05d80a9014e003455b805d16462c9417b8301024e2c7401e823907ee366a093c1ed1605017600980d7024d016e178814b162e2c9c0cc80130176016c2c28e5904662c7459180db165e003e02e879b1a9634d435987050006003c49c806904422ca41f285630249017600980db165e) (ReplayFast.packedGroup 6 0x1ec62cd858f14b51eae478891b0b1a24823d4c6450c82191c2c1919518311e9e1b481208f4b105c3d047458e8a2fb23cfc07b217d1d165a2816902be2cf23a0c9db0e82274a272c4e50f55194e29487448b7316e435044918ca612423c9c423082e11046ae8088890f13e4243446388c6118401a40ff8c8603fa3c4c6970a411e16214861908891e0e34c85450d9a150a3c0c4470c511dfe23e810e8ee709446ee476d80fa41e23b1c0731b251d7e24584dc8e8b108c06680291bf1113e055844e8e83279428489c48e7f441c55147358a061404524473186b20cc2392cca3195243a2391cd7706311c8601385f4815302a4412430988520c2238ccb8f00051c5e34b88890d311c3e03a828d1a951c2e3528dbf13551c2632086450afd1c1e05890888e0b19a428886988e0715844ca46e581861b92380c07905011bfe018801f02251bce37c8d3b09b91bc605e8f768dcb105c21186e08dc703440ec42e3904e225408189be81ff03fc171429ba0ca121214bc29b052e30fa36bc85d105e06ec40046d19f6e13aa328c0f71ad90c1632286410afe0c1434b44918caa1944505445788ae12445a046cf8cae2a7a2afc18b0abd1b3606c800c8273164c09c402589fa009208dc2eb02350a3e0c5828e843300fc10c41f9886207e232cc65921fd1b2603a8b788d5f10a44e345618ac2340a1b0c0b706c11a962158ffe8d4310546ad469f84de3bda005c0db00151a4605e8a1e8cfb0b3c4fb464f80722a3230fc489136d17f62ee897c80b301644d84597805a165a2fbc5e10f8d17d627a8ebc828705c40a145db8bba2aca2ecc0d51d290dde1b583768ba313ec75c441d8cb210722b0cfeb0ac10d861b091888b63031c749459780322112024c3250091165685790ca8b13168c2cb4585872a0e7c242457b947e293c2828a4a8aef034474a457381a2405a031c4e900c515c60288cf88abf02fc6694531821a043c029894a89bb064c53344cf84be29b225cc0ed0f3d12d60278397077512be0d48f1889570ab42e78eaa818303046a08084895331c463c410b8216042417144a7855e08aa151c2a30511129627b8964893717845e144138c8e18fc78184e71999102666a901487c7178416782a30f8d0f6e18d8ec887a3131409580ed01f2412a1e7c12f1fb243621e3c4fb1de23b221d1c4fb19d90e6e029838581620eea1bdc4fb18c10d4633c864f0ce50d3e4f489970b4e234a1a3c45b21aa37fa19cc999132a16544614325864a0bb625282ec864b0c9425484b514690c96419849b10690c3625c90cb146e210c2538a76860715046bd430180a6333a124c249122e2ce2179c0d703c10b0e3208a05058308ac157833084db014c23e826c8573300c09b8bca85570abc11642a9898a19e213dc35904f63c0a151c207041617846ba429d82aa148214cc18d03810a5630f8680851f04f44e0427b870e0e14444869684db439c1de42498102245c5de826717a1090e1d083d2845f26241d8898a844f223c4dc8103104108860688094843f17ec835421d8862149c24483c90ece12fa10dc6670d3108661f789a71a9e06ca107c0e30dad080e2168f2683ff060c025818083eb0144026818483bf029c05781de83db1b3c3c2833082c703bc0ad414381de067c0ad402593a226bc27c84f50286058c0128a4f0802295441f850103723d72012c14302c613d427c81ed10be10e442b862f10c60eb401241ed892a07b455185a7122507b621c81b903da2a642d3890a83db1004280877f193d050e0b1847909ea13e424a8aa714e62a7453088690a322a4c21c81b90a02115c29887810f061db43b18d6519b6050c50a90d9155e07741d68c1283cf26742d785a31239058e45a88a509ea22b420084f91166125445184af115505662818ef2829f195c554414b829616242c988e8829723ac2cf8914827316342cd89188263144c0a74127808a02fc0b08f23028d04960d88d02824317ec34b411ba1b23bec1a980f51ed20c6208cc5dd156620546648fde81fb1784167862c817317f405c40b18062007c08640a9937a040c44940a380fe3cf204ec1db01ae0e12033cbdd026a2ea2031c1ab0a35017e31f864706250176167838480b73f6418940578bc21132012c4011d5a2d02011ca050fd1004e2ef82510bb1003e213819d0f3500361598f40800f109c061841709a6051c37986ef0e821b142028007010d002e153862105b500260668e54800b013c3ee400380160bc40068b1f02962c5c0018013000a341c58e8dad1b39001600582f1001a2c7c0a58b1700122c6c09b80030146004c05d8b2305260a340028b3516422cac6508af90ac615dc5968e791fbe2b5a005c14b162e002458d81370006004c05d800b16460a34148800516422c9c59583e914f20cb43598de71631002e0068b1f0006052c58b8013001e2c9c0058b211b5a2c740f680fc8017003c593800d163e002c0a58b1700122c6c09b8013017607d41968b191b2200dc01e8b1d04da0812007c01301b62cbc0068b1f0016052c58b8009163604dc00180a3013e02ec14f8303166a019c35986c920090036592814b162e002458d8137002602ec0068b1d007a000c14d8b27051e2c8c1be82951642002c18e82f11b222b42006c00305362c9c1478b2306fa0a54590829d166a004c0548abb165e002c0a58b170012))))) (q (q (q (q (ReplayFast.packedGroup 6 0x88c16f8dcf03460c9c189805f1832394c772490d83ce0f1c2d785a3150a2432498c2e700b524ae16f8b551d6d18de2c087090afe18dc12149158cda012426589149073077460689e70fe616942d7883914a1246601082df088e18ac81b8546922b0edc336832718ea20642d285af1325241e5a48480917341242238951150d217633f8626908f06c416f405b80b60cca3dac2e706320cca3cbc2e7222a0da418ccfd90631182630482de8e0f0a44007431581da0c522cbc35d05bd128628284a10cbd118e45c833f10e109ae3d98ca70f6a1e5c0aa84f70b2e424427f8ec11f824204323824107f609ac7718e9d034607fc231834e8b1704cc5ac43c78af6140c2848a40853707547c183c706f5046e14d88471fee046a1a3c707081d046e08d885d0536211c330864d06b217046788d030456162c27a90d7068e0a545a388c28b171984483835902423c0c494877503563ac4894449b85ce06ac199440986b219a47d0840920d50a6e14d899a88132f5477d429b908e217408d840905360724381429b86b2452432684f904363b74894849b0fbe3554652815b02c60a6a24dc3590a2a2f7c34d82950711102642e811b21ae263c08d885d108e0d6475881b50bc2298c681849b0b1610244c6458b8b16294a24dc85d06b23ac40da811b0bc2298c52884091485072624d864d09fa0722204c4a1081116662cc8a56908f25cc19e88468e4320bc2888720913317ec3124847908e046c42e849b22ad211e4238898920f13147d548bd8c161a5a451c67f051114c60798530908b0684097483d830e013c77f483586b213f40ea81d1039620d40b88ccd066a19043b68696906b120431f89288fd70534163478383a2072c3ba876d10791c2e269870a8eaf0e0438b46db8a2a1a622e1c7750d31165617383690db609ac4af454f8cc21e0c270433b9fb2280219cc0b71089046e4c5833b06b2452408d8cf1214e0ce42e186610242153c2e0864b0eae081c89481ab17aa1f7c1c488ad0b2a131c3f5892a8eaf0d648a490a70cc2170475888a301f91c8e2c789948b8714543ef88671231153e1ac9149122a072c758875686730ce48be811a86730cec1ac811b214e33c4330864b2292086c28a833906ee0b7c0eb8389058e170c48388351a223eaa19cc33b06b2046c85385150436452445e831b19e21984325854f03aa21ec6aa893105be034c41d8f7921ce03bc1e984651e8a1ea419c411b867627e41ac8d030e462f7c08d91348e470cec4fc83591a06452408d87df1771046e1ac83230cd20b9c77d8fa102363da4391493985a60b2c0e782de9253146c781488d88263b1c2754703910a0cfc49545c3a11e056c1778f448437144410d433b93160cec4b943b1802a24a219dc8470e06192c19d885d076227642ee84a48763217419d87031326170c4468989131e0ec41a74463a176118a3b6d0bb0ed91e7e85d879e81ff42ec07f427ba17609ea3c1d0bb0f0515c685d85708e2f42ec38b48bda17622f2085d0bb02151b3685d86cc895f42ec25743c7a1760f1a051d0bb014524de85d8ce0817342ec05c4935a17634f2002d0bb000924ce85d89ce805742ec015400da1760032498d0bb127924be85d8a12910742ec4414923a1762da2490d0bb15610b1e85d82c6923b42ec744491ba176272a48cd0bb1d69222685d8888922f42ec4eb4403a176100a174d0bb05d1245685d89a4896f42ec25b4913a17644f2485d0bb229523ce85d911091df42ec88048eda1764102475d0bb1f3d238685d8f3e91a742ec78c48b5a1763d0a459d0bb1b7522b685d8e96915742ec75945d1a1761742452d0bb1d3d228e85d8e8a913742ec7174895a17638c2449d0bb1ba5223e85d8d8e8fbf42ec66f4035a17600d2381c99b10ba264c2e187df0bc2162c381488d8bf6254c12886450c7a390419b80630d2916ee2f08560867725cc42e85bb108e192c19d8869092a3eaa19dc64b206a0cec4a445bb8b7625ca434c4fb206a3b7400b45bb908e217427d8f8f0b76264c421899a8b7742ec27d86671f52170428a8e9f0b75218e081881690bb26644c988578b42230a204c5010811211e19e88848b77132c85d85ba841314444fa820909dd17f62fd8ddb0d2a18fc31e84ed065a17f217ec2fd13dd211685d8a1b1f6520e60de88388c6b390431a85fc88ab125c22a86248ed715542ed8cc90ed61032421c5a50b1623aa3b5c03320fd1d6e85d85dd0bf6189424b85d712e2174c718863d0241115685d86691f9a38c434a43b188020ec422a8fab092a358c3ad87550f2a1dac235918b09a9108601784209083199c806401384a244140094097812e3e640258484907b055419a483599e2171c19a468b94761a2c52d45cb89e61444321863d09d6172c410482f89e617ec2ee8ebb1041209e33084f5098a42ec2888f850f062082412c60512dd208628886948c6b156c20644978bba25fa10dcf030c6a18fc1ac821b0d3641d424b84f315ca13aa404c5110a8920063028fa68fd3067c0b881d88fcb0bec50247dd87022bc2355c6ab0255072676e80148387072404c81c28fb313cc76e47d789ea3b4a3e7cbd917491f361188bc88f8f134420647bf813201a23dec1910381161e23e858688c7191c2318257066d1eee44689368f63116c652427b86b2452413d47ab8f561ec455685a714bd) (ReplayFast.packedGroup 6 0x245e1ac838917be22b248ac1ab05bd24467b49176921b44bc1be83309213128c67f4023804627e240ac5f9102a176c5028cc90b01240e04590e28f031fbc08d44218f020b7a1b8c4211a010d961b883648a3702ac28d48fd84e235520fac1f522d123e630382de81ff191407f48f593de04bc0d08eb08f0b036c225468b8f760e220f3c1e702350eae1d5868a855729fc4b48002845b08b4155878491df068c34c40b593062e0409a8bb0807b00f405a48e9826e2d92472c719171921fe646811a90d721ac19941bd837a06dc43f41ad835a0cca1b9c33111ca0dca124c1350491237e2fa862e88c33c14506897a8817055427b8461081613c23d5c6470f552376056860e85b70a9c16d43ab91ba2a041d583af14dd23761d683af14c91b3e05b80ab05b5195e28f84ec829f195c0a786cf0a022a5246dc50114d5152e2a580db1c7e113245cce3f089108c66008231180d219e1fc8866916324941ef8a7f000622c40b08b7691632e141ef8b86915f22bc21c843f11f122be488843b11e9219e1f888668f5313f41db40238bf2176c01188148e8b20343d488de864b1d14118832490d73f641874855854a0b62427c84f10aa142443548a598a204ec5e548a188de366c05e8b5e913f227c2b3856918f5227e625856518a9227662583e5189d219e1fb8c9290b3356478a83889087210c11882331855210e6228239183d20b661d823918d91f3e41682330f9d20b65cd8135179d202660d8b5104c630fa3ddc0ad016e076a2bdc1db016e0b621e3c3c70af61cd452a47b3807600e400147b1818a071a254c4a918e22d2a3d5c645074d1ea608e8908841313cc10447979fc245ea382c3690e091e4608d899c8f0b0ac434b477789e620223aec07d00f20a1a392c2e50c911c260dc89448da306dc2d7433d867a21b2366c12d1e0a27bc56c466f825e3c144f989fc8b5f227c0de88b0896312c442c882d1451126e05e85ae86cf0d9c24d465580b61eaa067c0cf0f09133e05e84ce838b03340e242e58c820b9223bc03108ed194618386508c7705ec23d810e8c470cb45ea4601a292245a184c29306110dde05b83768b5f01144d445ab832e1dda107c13f041d16260658b0c801306440044007832e001a0e2c191038912c644e87fd037a22ba172c64705ca27d2250c359117912460ea84fb096220ea231c4031aa9114e47287b1066d0d5e32386411f961c221a0c02709dd0cfe31d87a8864b16ac54d8b4317dd0c7e436833f116d073e27981ce85db1624141405d80ba016a0e7c63d0d9901760e7805d05da13f4326866d201e27e202ec0590da20bb433689f900ba42e2176c66d13f21b448ab88b9039e13e432680210d02118c24a87bb06ae188c1d142e58a2244ea135c7910a8d079e1fb83e918f10176191805c839f19b44fc81cf0042158433d811b05da168c2d780590f2e23f432a8d031f52199c2ff8637055e13fc48188191f96114c1df41cf8cda27e4192805908c617840f3826b14ba290c4ff81cf14320d0c17284ff0a12293419e90c11141073e2f0802112b603f402e85e50c020d042508eb114a2073c48e426b83ce16bc46741e783ce118c3ae80590b46169446d85e1092219bc3d98ca71086279c392909104d617941e39035063e189a421c5a321711d76231805d00b235ba231c4630da2264a1abc0150eba0e8c1aa83571149118e2d185a5002e118a2ddc0210b751e5e02c88dd0b5e27fa3aecd5500291b6e0ea80148da316bc2d188ce8d9b190c28886d110411a2616388668cd7013402881868cbf0dbc3018fcc8c6302dc05582d888a302b4228459984b20a8485b458982d60a121a0c34106fa18c4344452d8a022a9202ecff90042256c07e86cd00b91156334911319ae1e5a1aec55d0a590c6633483710db504662ee85fb08a9016602c805b8b12210c2c4859911d1016602d866b1dea197c173835321b23bec08c844706ba016418c41198cbe016c77a875d0fce046445cc0150f75046601085dd0bf21f7c313405980b2335c0ab811886bb00844ad860105be0d740e78eb08ebb1f9c3ae465f80b63bd407e865f05ce0d4c86c8efb19ae3f645f847bb8f76168c2d28462907302ac28f4831809e061a3aec02112b6180448e83531d61197e2ee85f90c490d961b782de84470d941b382de80bf2254312405b85ce3bd411185ff03ce179402d805f09fe1d7432f422385ce088a189c51f035613c2111c05b122a19ac33684cd0c9a19b401083270eba20e411182430af9088e27e86430216120202fcef51f52016c48a864d0cda008419384cd0eba017c41c890d09fa117c22d894b120e23ba02fc66d064e13343ae8c8480b719b402f832704460b9c77a85ff03ce12542f28689068219ac02d422385ce3bd402f82230a6e19ac31b86250bc2245432684f91dba335c27f84950625151609b8bdc8627444c198896703cd088e1738ef5122a13e4326866b0c6e088c80782430afa155466b90f51231017e48a8ef5062622e402f85ff03cd017e48a8ef50626151445c866d00be008434182e70c9a184422d87910a42226c24d45458cd644842a28830917319ac2be83d30a8b11741ca8ee4862713e43218557120e0eec772405f89f219ac01085451172150c49e86010d9a22ac6e783270626017c1758907021a120249ec4f91172151433580210c6e)) (q (ReplayFast.packedGroup 6 0x1f361f580ab13621a42314c6f1189e109c1f580ab12e21d3c3a686b70e761b043e68c4101a6035c5a88c03082e406c3148690936328f415c47cd8de2313c148828d188e30fc3c5903d09a61f324d2c23f0c9d25c61f586f1189e02ec220841716a2034c5748c4080d71bc46278c53084e0fac0358b5101a603446208ae918061bc4627842707d602ec3a5800180021d8c4d882b880031d3c3a586b700120004034406b8de2313c629842707d602ec038806b1796066c3cd897080d71bc46278c53084e02ec05680a7134a300c6b08c4100d626de3b189b19fb22fd24d7c13f173101ae01c83eb01761acc11f806a935300e462080710de2313c21383eb0176105c3c9844104be1d2c61f8763001e2fd41968c46934b01c43788c4f18a6109c00483eb0de2313c05d89718e9624fe2208937882e23966f88c4c909f2e643c4c85118990fae3788c4f0f120fac3c5ce5318911e2644e86f181b603546208b510f121e2c11f86f08f17036460180d516a2036c620884f07f231443c58b99126e23941cac47d072a239a49bc26d1f2d24ce1f48c4a91cb0fc4624486b9ca6312a431cdeb17e921460ae816117ea03bc814484f81b612ec3c488068fa712ac61f47cd865a2fd23c5c6b50d8209a44a6478981b21ca660180ab0cd51c9e15c813d148a2e62392cc030daf1a44335c2b90cb304f430a463d9f7a3132314c2b90c2b28f45cc45f384da2e622f8c18b031a17be5fa8fd91795176e80d8b988ba7300c15c813d1a422e622e3c323013916be2d786d685db234c3b687888027177c128895700262cfc76388dd19660bb22cecd0d10a10f8e0ea84fb0bee19ac1f1457d996211342248b7f076e41947df8ede8adb0314692449f8e4a081a21ac8850843218c4c5434b8f9a210a124c5051b121962101c3910832080c24f80868007092400188e485e301d471e42578bde101a10fc6150885055e2688518829f0054099c0230b8e3bec12a90d906a617742be85cf06960b9c3f887df02ae087c21085d318be081c30982571fee0dd42ce813305e230f421a8a63029d10d608782e3172904ce5738c2f0d02138c86f838317fe30cc20680b10266213a1a5c62912360e22178c5b505e210d41a544218fe21fb481d87df084110d614f84351b2e1a143e9434b853e16d41788aef0d02138c86f8bc703320d2c39387290ada10cc6648c368adb0a7c17385f10ada158c76d45d39df6171c12a82e70fe243641a9814d0ba515b614f85f30be21a142b18c370f1615b461045d3926e16c60e882de8afb171c17387f121b20d4c2d8814d0afa02e43ef91248afb3bec12b82e70b8e176c3c5835310d617742e9863d0af916762ce88d690d70d4c173886a8b8f3fdc4fc459d8b3a24fa2d8cc5f1fee008c826431f968e0c7a2bec2e712221ed21b9c5550bb637c486842b187ca247a057c63f015e19ca0efcc37187216c461640af8c7e2a0c0ee84fd015e117432386430c9a11cc89082430afa383c158863f1506191c326824303ba13f433a8185033e1e7c0e4891d0fde046c42485c706620bec1b940af815e35fc0ef40af815e029c27c8e6103b10c9e18e8665064d247e3d98068846f08fc11b8c428da319240f980fb126501be062806e8c230ac4538861105ee0cfa11ac6170ace08d448f4133972204cc5e046a79bd21a9a2d7c5af03721b44515410b82162ad23f5c3f112e101661ac80590fd51e664cb87992079268e5a7827f0a69267e5bf8f108427106c65b8212932f108c20a87c4930f00ec74849838dba1cb424784311a3240924bfc03f00d230940628c0483eb38040fa47cd8f9a307411c8233177525f60d181a5214d24ee09f893b02762d9a16ec0b705b91f0e51987c28f9b307424687cd177d25d6415884a85bb02ac16e4941825a287400d8031128125c61f48c0e92df188449148798b1a21e24a4c187129206124b5c2f3016e25aa3e7cb97027e1f3a09cc96f0b5a04e42d38aaa92df04e40a5891e92d7035c16e49699db2120a4b3c0ad08950a961528cf092cb129c4f88cf0816b08fc05a495b971204d45db46778cca19da18acb5d07be2d6a174c0b1021a0ba418a42eb85d6338a187c66906be0c3c7d0465789ee195a3a4c63f0e912566625843118a5254645682888f173da43c58330813b02741c34949833e0bca454cce719e51c661318c5c836f06dc454400380061c641338b9c901f268c4074945816216122a9c55322b9250e7ec86568e93190c3238748875f0ebc4cf49418776120a495c3b70fdd245e2f28e7e8ee706ac28f428780f601f403c8f79050d1c0603e870080b301643b948938066431a392ce0110450ce60d58338839f193422d81cf0e4921061ac8840870b1204483838508fd1f7603d892a8ed717e43b54689814e1a223dcc0cd0f71102620490d88a630a943ee41278316049a1b1c4f50a623b52165c75b092e17ec2ee82cb05a6189449a83630d2e376c3208893199919ee7d0906b0cd20d7c62f8cd91df60b9c86c83670496423c16389170c160a2433d88fd8c221ed23f5c251167e41d2336c32d1ef1016e5e1835311fa3bea02cc2510fd60cd2011c05900b619b4011805c902b17745b88814927b0acc1c449198a361db23d3c6690f4d243e30586948f27030c3c9426b89f209aa187c4d71aee0c3a47bc90f087a23da43dc64110f5) (ReplayFast.packedGroup 6 0x19043238af30baa253c12d88911835059e05380ad11c2310405588ad16a20004320864707d61bc46278af30836059c5fa81ed1c9a17540b2825b04ce2e6460d80511bfd07b605580ad115a2d4405388e11882000432286410c8e2bcc3558bcb114a04d429c8b990a3603c40f6825b04ce306c2b88ccb081600520f6c6f1189e106c0f64167815602b44568b510de2313c20d80a711c2310400083eb04ae1e842ea86bf02ce1ce429c851b00c60996268826482cf059c452425780021914320864715e6097c12b4265a07a313212bcc87187d05b61f5869100de2d4406984ba82cf0b9c78240018002047e08f8b5080131af43a9899711c900060048c510156099412b8c4902ce029c00080ad02da300c4708c41001231441f586f1189e1a442ea86b30d7a096c133825f0e721d4c60d8c3f1b163aac62a85b50b9e1a84626425782ce029c00080ad02da300c4708c4107d6095c15d85d484cb229409f861482cf029c00080ad02da300c4708c4107d61bc462784170836313462483970a1e2fd412b826902ce1eba12bc00918a2229409f8b99015628f20b6c0390012314400083eb0de2313c29581b302821ad435c86bd0d821bec3a9855f17ea095c6248265082e05b2132c3eb0de2313c05d80ab2036021c2208b9908461e2212bc00918a200e41f581b30d7a1d4c35a86c10de2313c29580010156106c3f089972036213a10fc8511731054e0b084d10293058c5fa4009823e0024625800107d6049c601811b1ea9049e5a880390de2313c21283eb017606d406781270d861bb437c873d0e9e054c62481490882157c20b821197ea05b68048c4c82931bc462785230a3613440b68417189a13a45fa8161031605220b6c0bb0156406c04386a5109d054e0b68e4c824f1c9c601411f81a2300c0698c410de2313c1f580ab014e12ec30d8999096e054a004c3eb0de2313c7298c4900122d4406984bb18823a0430d86bb04221da46268edb0ac6008c2d9400995e600047298c4907d61bc462780bb0836002462080d71806095c0938c55023e3b6c5f38c4d0d1a27843098cb2824f10a410f411f98921bc4627841b00020fac05d80ab15e615bc2ba84e5189a108c22085231072146c7f286050d261344273805d06222fd45348a171406049c08f8bca84af300c3a7874d0d6e1b043e685da80131bc46278af307d60ad430d83d7048626642ba862a80031bc462780ab015a314c21380010a52300c45680d716a2310400483eb0de2313c05d89a50c363c7a004c0010012312c05580ad0de2313c6298529180622b449b8b50801302ac05686f1189e314c2948c03115a2d4401c80d718820fac0048c4d04ca10f420d8257189231541cb82930612278c84f85b68613313c20d8c4918820aee12d826704be306c61f80551ae109960048c4d015602b43788c4f0a52300c4568b5100e2035c620842707d6099412d826704be306c61f84ab1d5631542da82930c320c246b585071c0a1d42132c0ab015a1bc46278529180622b45a880d7188207b61f587a10d8601ae35b89a480131bc462785291806035c62080ab015a22b45a8842707d60e4c20b80090f4a1b0c35f8d490e7226ac280840480131bc4627841707d602ec056825b04ce097c60d8c3f1d5616d4203873d0e721adc3a5864f0576110a000c6f1189e314c21383eb00d6312c0008b5103da300c06b8c4100720024626841713521e4c15b8fd0801300e406b8c4100121bc4627842707d602ec12b84411fa21d342db86c10f42096c12f87d284af035c62080710de2313c21380bb0156106c1098c49187e0e5c146840f0b6a095c69987130d963f140cb8bcb15fa2fd212bc3971e12427c60d4213883640741cb8c4883db00243788c4f084e0fac05d8039019e1b0c3a78441082e106c6268c49072e407461f826502da0212067c1b507d602ac22240098de2313c21383eb017631540678c4101ae300c0048c4d0726105c22086530e9e1d340f6873b04ad002662a80cf1882035c60183eb0de2313c055800904261f043a784458d6e1b5a109c0cf1882035c60181910de2313c21383eb017617a42f58213189207b43bc850d03f3134465841ed87d602ac6a486b703f21a4432c8bca8013300c03886f1189e0fac05580090d661c92067c0710de2313c21383eb01760a4c067874b0f361d8c0cd85ee800301ac6258c5307d61bc462780d301a231046018001189a01dc0f68c55052618643dc41ed989a034c62086f1189e314c1f5844503da3122222c427007e105411f8fd083db313403b80d1180606440698c410de2313c1f581ed187e0a3435487b90ac6184c08d88dc83db013c62680d11806034c62086f1189e07b46b9803d8b6e00f460d41ed872601dc3788c4f084e0fac05d80ab015a2bcc35986bd0e5a16243a98da30792311c2228563091e184c46e860b17961a3c2e686aa8003034c62086f1189e109c1f58ae901a2300c3788c4f084e0fac05d874f0e96352400080d318821bc46278af305220a4c1468c4718aa30fc2e7840f071a3e343d1868f0ac607b2035cc5300d618a4626839d127e2d440698970927f314c49f806a92e325c4620493f8c52313404f83eb017626c462080d7180624fc5cc813d02d2386c34849b1873a25c6149828d18aa407461f493f8de2313c21383eb01761f3435e8753127d))) (q (q (ReplayFast.packedGroup 6 0x14c4623800f04b639ac36386c10ea61f1422185230c2625ac0528db9031206843658bcb114a0a5c09a8271173218ec34040a5800a300c0e582c6801f00146018af30a62311c03a841b018601c4000800f02ba1f8435f86c70ea6110c30982d905160a843cd8199032a2f2c5fa8ef91e09003e0028c0315e614c462380750836030c038800105aa02943a6874b0ea61cec36087e1019e24e416c828b05420a9c3cd800f187e31540cc819518a616e45e58bf513423132067c00518062bcc2988c4700e236e45f08189034218c45fa86d3114a059414f8b9918aa18ec14a40a58f8a110c29186130af501ae6208b5100d6106c361873d0e9e1e844a786af04b6097c60d8c55187e07bc25582ad04b231342da8d5a80d701ac6204089a1262f2a03ac429084e31544448c52800b00140da82b900ea06b40da866a80eb06d47ec82b880df03b42c38c4900723e5c6f883d31fb231340588bf502ba080a002c1b5027a2e6415c82e713e5000605380ab000219040448c03014a2d44067815d000a04f42e98b9900960ba2002c0a516a2034c620800518a6022460186f1189e0fac05d806f021a30fa037c1910a52109c03a828d0d921c3c3dc86fb0d6e071c15e806e821b02945a880d3188200146298089180606443788c4f0a52109c00086450c82191c05d8af3190e0ca45fa8c4700e60de451340cf814a04345a840a5800a314c0448c030de2313c294842707d602ec06784410e9a1b040528039010d029608f8b990112300c05280ab02ba05840a440cf8de2313c20d80cf1891047e3788c4f000a314c0448c030a52109c1f580bb008205a40b38c49019e1edc04340cf814a1bc4627841701e102260028c53015602b445680d716a231040448b99019e1bb408f825717ea065c0b280e30289047e06786c3015602b44568b51014a1bc46278e6b0f4a3124078ccb11899033e0448b99015602b44568b5100020fac35b8691026a05b45e54089814a0014629800102862fd40cb80cf03e202ac05688ad16a201c401c80d718821bc4627800518a6109c1f580bb0b6e306c32788a104ce1ad4149828d0d82315461f87a50112084c62640cf81ae310405580ad115a2d441f586f1189e014402985b71836312432782671ad239aa052c0050002191c3788c4f09a202940678bf509da19fc08f8b5102c205946018b9901ae3104078805100a616dc60d82891892099c20d88ba81e3000426880a5019e2fd408f8b5102ca2e64078800512f6381a08fc00500021344067897b17ea02940ae80d11806057c5cc80f111f5033e3788c4f000a314c213800101560cac623832f05ce067461f80cf16a2034c0688c4118061b2429483790df6174c3d840cf80020cac623832f187e0014629819d0de2313c21380bb023e310406b8c03019e2c2a08fc001065e30fc03a832b188e0a5c0028c53033a0ad412f86f1189e0014629842700021914320864707d602ec579803908de1b9437085b7189a106c3688c48814b1bc4627800518a6109c00083eb017604345a88071023e300c06b8c410072049c0b68bcb014a291c5fa82570336021462387070d7d029601c80710dda1bbc35b86c5014a193c15b808483370cac000416d81ee424a093c00518a600040cb819b033a2fd45e58c47060e3c1208fc10d16a21bc4627800518a6109c00083eb017602ac0da85290322049c623811f1796059c624816d0a161dec37e82b9038105b60028c53091e21aa0b3c41b0f6e1f82093c00518a606443788c4f0a5206d40868b51000202ec055812703820ae407b812a824f001462981910de2313c2948071084e0fac05d86f50dfa078c3a9850d0f82110434186850c26105c62a8849189a173c14b879a821b1bc4627800518a6109c00080bb0156034c0688c411806043408f8c4706f20a440e289b70de9047e07b8b8a821b1bc4627800518a60344601852901762f2c15c82990df21adc0b6400580020fac3788c4f0176059c601821f000a31240f6897f007e1acc35a86b90dd21b0437d826517ea04343f0896303822d4429180d30a3631042688379028e311c07481fa821b049c5a88167180609945fa815f1732012c00080f1023e0432132c00518920fac378816703da25fc3598739023e000462780ab01f6056c84a8264824f001462483eb0de2059c0f6897f0d661ce408f8c030002313c0558161024e2fd462680fb02b6134481e411f82ba001462486f1189e07b4726811e843f063c0c68c4703f719445e5412782d2087a002c167180609a45e5818d00021bc462780bb1ca6312c212812701a6013c62083090d6e1c3c61f81fb057601dc0398c4d17ea03ec00242bb8002059c6018e531896049c0698c4104d22f2c0c686f1189e109405d804f06121adc3878c3f05760ca4623430980021bc4627803d03e307c410542bb82ce300c7298c4b024e034c62086f1189e10941348bcb031a07b41f583790b121bd43d88523023620e2134c00101ee35da0f6c72902cf0004322864101562bcc0b38c4903da1aac5e588a5026a14e46ca8b9883db059c62480a7015a238462080ab115a2d4400086410c8e0fac3788c4f15e61a44359870d03da105c62683970a1e103c5fa85b504d21ebc0b28b9901e2014c01a857103f6306c7848c3e84d3000405382671836015448941ed87d61a4435a86c10002) (ReplayFast.packedGroup 6 0x36343e2404b8df21adc6124045809631240228b5102f2300c0bb8bf50316003c0ae8523000a031408681c0809701145a88179180605dc5fa818b00960574007806f1b9a312c291800515e603140e086f90df61adc05c8c1b14ea07dc1f38c4118a2397473340b98d622bcc13c82731346310461f89590d9101be0228b5102f2300c0bb8bf50316003c291800502ba313c06681c10df21adc0008af301e229d460d8d9f06910116007815d0a460114624806f1806045462780f1017a001434880b90d72314c37d87bc822b04545fa806f180601146248053001e049c1368c50824f01ec05e815d0a4600140008dcd18960f9c34886b50d721b0437d81c1134e063c6298c47095e225408fcc3f099e310208ac06f0102003c27d90ec81e3394c44e406f808a31240ae800f02e22fd40378947179501be002819300de14ec2a08c5318a21d7c36f86eb148e134426980f080df048c62780bd000a1afc3598f290d2231346f8889c808b02f4007804518a201bc5e5815d0a4600147268c4f0a82300c14c810d8df2023e35b8d7c80df0114628800f02ba148c00280ed1aee314c7268c4f0a82300c0c881c10df21adc0378690808b04345e58045010f2fd40078523000a0fbc34886b90df6157c4a38c02808b04345e5815d0002069c0b88c03010e312c1ee80450832313449a821918a613a4208825522063482022c045000a023a043c171180601ec022815d001e148c0028001022a021c35f86c50e721bec0e080a10322063c6298c471f7a12bc44d8c4d1f2a355a08ac41b023d0436022815d001e148c002810d091a122c6258c53022a05c460182990dee1b0404384190c7904565fa804502ba0454256808682471ba4790411588322392086c00f092a0a6c022815d022a1ccc362810d0fc2021c625811f989e106462690f71992003c0008af30fb2113208ac15d001e148c0028cc30df6137414c8bf502e2300a086c38f07ba0114291800515e626cc30f83cd079226ac6278c530ac602842198c4d0a76315460182991cde1be412d8d3b001613746208bf504be2b9461f408f8d2202f4724406d800a01b434884bb17fa023c5a840e98e5a1b741e48011024502e606680050d221ad435c86c10df63ca42af8210813f000420d8e6516a1003e00784c718a20c34007c0e91896394c0078c4f013e31440748c4b1892252c05c8009800a002461240e9813e31440078c4f019f0f84052898c817314ac2928c030eea314a052c489091a314c5228bca813f003c627847d189200141f6881680eb001428c862f18a501c63b384c0800f0f9c003406b87ce00f6246800798ca1a42002c005180601d40028c03000e0c0c627400f8002112a003c00f00d6001c0028c03000202940ed853f18a239944d7400f80d6001c0028c03044200040358005180602940ec80710132027c1ba8af3000e003c625825b0d02380413e8c410b6e28b401e40a5801e312c0028c0303422f2c0d28c53091e10dc44e898c80e301ac003800518060884579800701920dd40078c4b084a38043408c1b04ee09f4038406b801e001c21b8005180600040bc817d1732227409a8bcb034201ac0f080a518a605f405281a1025e04ac187845f078d02960d08d77141a03e418789430a3101c662085b7140e30fa035c007000a300c0bc8b99027e3144064817317ea05f40078c4b084a0004579853918a61a040cb806b1892013c6cf8eff012600f462082770d6e1c3c61f406b800e0014601817317ea05e45cc813f18a214e462981970a4604d45e581a10076003c21b889d00e6312c0358071189a134c3cc4071800a300c003817d15e61a040648179173205cc5fa80e302ba003c6258425211a07d461f85b71a4e14c4623406b819210946cd828b1159003e00380051806003c18b8b98801f00146018135179606847134007801e3124729800f189202944528bcb026a2e6423e80051806001c0cf8bf5034a314c5a8843718962274247806b189a0e5c473406b882e1c2a003c0a5114a003c624806b014a2f2c5a880051806000457981351732014c298807103b20bcc3f4815d0a722fd462980e9000e31341cb890a80e32bcc0028c03001e312403580a5179604d45cc853108fa014c0388ec9022901c60358005180602945e58af30002003c6248135173214c4623819916a2030c0ed815d02e23bf45fa80e900e2314c21380071a4e313461f85c904e20052038c0c300e200047298c4b084a349c61f82a10eda028c62a8c4d053e1ab479440a580d6003c6248005180600040d08947025e04ac7ec8b9901ee04fc62880a50996133427c80b906160cca05cc4d7070206140ec40a5834204ac018801b025e154c73483d1077901ae0028c0300d601d662888a5027e251c5cc406b87ee01d40ae8b51007231040358c1b0b6e37546b48aea80d7003c624806b189a0e5c84f406b800a300c0528bcb03422d440008417084612ec03540a5801e312409a85f280eb310430d8074810703b42c34075800231045a880c3086e001460184bb07ee269443889990d761af4315871b0ea601d46f08c53084e2ba42218523010607741ba82c480eb00844528679034223c405c805c80d700e457586b50d82030c0438fd102ba148c0ed400f87da2d440028c0315e601ac00785312291003e0028c0300ea106c061807115e6)) (q (ReplayFast.packedGroup 6 0x5f401f8e3f184d01c62448007173200142ec8023189211a4038861e809b001c5cc808117ea038c0378b5118a2001400080cf1892013404a809302ba007c704820f081a1b5404c84d11c3101360038b99019e3124023808117ea038c039806f16a23144002800104b6027c00f804d081a103c60d84d10b6a0fbc1478c0301460a2c1268c3f03d2091438886b70d4630941c78c4f0226312a04fc0cf189213940038b9901022fd4071806f16a23144002800115e602440ae8e090daa1ba404f8c0302fa0454208847713be13440a38193032a2f2c6238e210251027e0038b9918a202045fa80e3000a382436c809e822b2bcc1e040cf80de2d440008af31ebe1f8c1e085ec810301bc5a88001019e314c040815d1cea4252040c081189e31440678c5309d232c462480071732001408a8bcb01c2382436a872d136633246254115819e314c0d5807f000203d4721822322b9033e0408c4f07f602f606480c0810301bc5a8800115e602f4271808102ba0244829801f0782103a040c0bd09c6001c76a800100de2d446288b990102024482985d9003e3124011840f08d21364453408195e600040378b510102314c1fd81731806031406040bd95e600040378b510102314c6288007173200144c28cb1199210340b98c4918960e34601846907ba0872040c07f09d206ac2878411003e156c04985df12a614d447c851c80df31440038b990002020402080bd180602fc0b4811f0172314c0378bf509d206ac6588935189211a40678bcb0b16148c03140cf89d2268420882551cf640ec31a845080df02f40378c02817b314403f80071732001405e8df118960f9c348811517ea059410780cf03f2312208ac3fb022a314c2748de5000e2e640b780b8823f0fec08ac0bd0181044e0008af3020f33241ce8c6308963fec3e540c1989a001c0608cb11daa0eda060cc51000e2e6401d800518920fbc03486b30e5a187c029406184ce08ec14986170181004605c80071732010400286910f5e1acc35a86b904b61cb468b86fb020e00445fa901908ce0832008cc4104b601540038b99000a044c62a8dcd189601841c68011203e38aa089c0050002188415382db1ea61e7c1ba85230386300a083c25b00aa041a05cc0071732044c05c410784be35c461f40b9822a313c06180071732010400280b9189a3ca436186d9020e119c1db40b9989e030c0038b99008202040028df1189602e41584115989e00147268c488227038407185ee819715040658c02821b0294082c3031805033e0038b9902ca038c35986b50dd21b04067814681e30c0c62840cf800e2e640b28001032a311c47588b5023d02e635a8d17020902960528c4b000e2e640028001018a02e435986b90df6033c0ae816916a202444c285d920a6007c2748f97081e314c4c18bcb034e3c1449a82512205033e000844b0197001429185370382064462940b9818a001c5cc803b189600141f48068814b001c5cc800517ea038c0af818b0076031405286f90dee1adc3758069028e07e47cb40a5818a001c5cc8bf50316057c00280010382148c225406f800e2e640af806f18a1027e0038b990dda37aa043c005054e0acc6208045188d01be0038b99018a083c6248e531962312c26883e7051d014e6f88c4a808b032c6e4403f800e2e640718431000a12242d584d11962312430f91811c1100261db80088073001c5cc8005035e06940d58bcb18062fd40af8298801331242918009189d003e6128d8d132d001e007800707a6312a007c0071896014c01c8045001e0e7c77286fe807b00fc0d94007807231440298c4907ba011400280011cca2d440378c4d083200f45e5849b0d22001c35984890e72251c62986a5180606bc0a9403d80de313400080451cca2d440298c49007231441ee8005007901be00080451cca2d4404f8c4f078600e4628800f0a4600140438bcb091a01bc4ac853b180602945e98bf4814b1bcc2af4087807231440298c4907ba011400286910d661cb430f8c531342021a037c03918a2014c62483dd001e148c002848d1c5a1ccc39580230985014e01c8c51008a00140378c4b0172313c2ec8b5100a63134052800680a701bc625803918a20f9c01c80b9189e01142ec8b5100de312c0298c51000a1a4435986b90dba1bec39580cf08ce044c07680ef17962fd424684dc819f00e46288045001e148c0028a21097e2f2c24480ed128e314c84a80ce817301bc05c40cf97ea157c60140b99896027e01c80cf18a101be0298dcc8073027c01c8395189100e6078800f01722d4401c80bd0a4600140378c4f0a8214f429b8c0318a6064408a8c4d085a0e4420c812717ea04343d88143011e1cf20a1c375189a0114579840509a2058c0d48c4706f2310471f86ce821b02f4002810c824f0584101406f813e01bc21188e481e303c462681159be2027a078c0f1189e096c00780b916a200e429183f70f2503c6000800f15e6015c73340b980020114732409f9896027c627889d084a01bc624847d00de31240648045001e148c00280011d2a239c5a883970d22313435e84170429027e04f8c49008a1dfa04fc00f0a82300c29b8c53032203144ac8c4b0a4600141ef803f00d21acc35c86b713061bec5e587b101da27cc09584b90fa20c646238d4b068a20fa037c045001e148c002809f184a) (ReplayFast.packedGroup 6 0x14e42a08c53189e22740cb84d3019226ea014c0091806000401481e0808331440048c03002206840038af3025e1d2433b80eb009100f6628800701d60c32014c30f0cae01d2008cbcb189600fc62680071732001401d8011126600f44d5401180222f2c625848f091a314c62883e90012300c29c81a5000e2e6401d803f189a312c0028029189e032403486b30e7240b435240298012300c0008f1c8023001c5cc8bcb01c200fc6268c4b08560024601800500020044627802918923e5c0388f1d18a500f6399873719861af43df87c880532f2c0088c4f189600a45a8803f189a001401e806b18a100f6004810480532f2c0088c4f007e3134625842b0012300c0038b99000a2bcc2ec817317ea064c0148c410076031c07883e7091a01a407486b2805317640278e5d1b41004601f8c4d0012300c20b841516a2312402785770ae605745fa80c9086e001c5cc8005113a00ec03481230d6500260048011189100260148009189e14a401f8c4d000a003a01cc03508960d24048403580ae36c2014c0290022312401f8c4d001210b40c88077000a03140478d4a8053004462483f1002200d404d8007173231240238009000a000403486b90df600a462583d3073e112c06587db084100a600280071732011c04d80690d660a2c01f8c4d085a0f0c73c89830ac62f2c0148c41113e188403f4035989200240038b99000a3144293846907de20dc243883280530004148828d0526311c61f8c5500fa38a2008c01107d221aa008c01117ea01ec01a81a7007e3134004800717320014000803b018a01a43598099005100d60048007173200145e5803b018a01a4359898310d50046004803f189a001c5cc84d3051d002601f8c4d002210ac625878b18a6002401f8c4d0022108c627842f18aa00d46288007173200ec0d986b90df61ad438e86b30e1a0284000846907220ed420c83ff07fa2d44147807917ea06ac3b682df005630fc0438c4102ba3c240b58c1a806b0fe46284011801231441fc803518aa0044623818f00123144629803f189a01dc0038b99000200ec06281b300a61ad435c8291052e1b0437d8c410eda00f401c81ab16a214ac5fa826f189e057c10786b1189100f60c78007173200140b48063129a01140df825b18820dd400540358022311c0c7800918a200fc6268077000e2e6414f807316a2010405f8053007a3124004803518a101ce01e8c4900123144039804f07ce373462540738022311c14f818f0012314401f8c4d00ee001c5cc803b018a014e68581b2807b0044623829f031e0024628803f189a01dc1f780c51a1600f2008c00918a2314c01f8c4d000e2e6400081b111a630fc0088c49008e11a41c883ef018a00f435a86b70e3a0ed420c8b5100f2226c62a82f1031606345fa8bcb01ea088c721401180123144008803587ce21aa008c0c5000e2e6401d8c530362000401a88d3001231440d986b50d82014c5a88169010a004440440538d661c340d8800111a630fc01f80790d62226c423825b1f2a0a2c123403580123144629803f189a001c5cc80050002313c031852b16a201e444d8c550076003c1fa81b3100a31243598619009e1c3462080931e8e391c12d8c3f183607a4059400998a6002401a889d18a60004805403598a600048058005000e2e64629803b018a01a435986e90012312c0318b51006a2f2c0c680730356218a01acc5300a6018c5a8804f00f226340048c4b007e31342158393000a001c5cc803b018a01a4359872d0796197424a807700022bcc0d780730316087c0c78bf5188e03d4782889b061631541cc856b006a079434e80e501ce1d9422c407380f200fc626842b00ee000404c879a80c7001c5cc81690171014e000805300e6112a029c03f189a0024625842b0726312403980530e9a018c1e58077189e03344f080890be21b2a044c6130ac60a2c2f48c5500ff046c3074073989200fc62680050a4614dc0078c4e80c700fc6268009189610ac3978d490e9e014c2918537189e033420a844080a700fc6268001009a112c627404d8e7640f4268811b0a31002600080072016394c1e9839f009a1f6c004404d87ae3e4c266404b8626146201fcdf100962d440448c03000e2e640b480b9014a00fa025c053013e313c0268c490096022460180071732001461286b30dd201cc291806310c501ce002809f189e01346248c250d721bec212804b0112300c066807f000e2e64000803905be0a2c0398bf509d2143c2908411003e0e9447c8953012501ce039818b02be15b2025c0891806027c62780cd000e2e640028c53032214a46e88005009a012c624409f8112300c01f800115e6041c0524089807e0c0c6278053000a01346248c250d6e032401f800101122f2c03781a1025e2fd4039809f032e06546298c4701460dbc7aa409f884a01fc0008d4b01330a2c16f4089884a00fc0408005009a312461286b30dba1adc0648001204a314c29c806301462fd414580730326352a040c0071732037c070808880e3409424786e70e6e38b2026c03f000e2e6400284b516a237c4625804d189e02e4061816902ca300c5fa889d123e1acc0378bcb130607ac629406f81ea424a026c03f1be2043201fc04d18a602045fa806f16a231441fd800115e6030405e80c7018a313c6208c030226312c1f3807102ba)))) (q (q (q (ReplayFast.packedGroup 6 0xcd40d588f881870dfc0ee40c1a22a137c86640bf80f2015a05ec5a50b46230a048c3550d1501a61ad859680bb2dbc4ad40539aea0a22024d0c3041501060d282de806b0c8c017cdf3008200d401780cb076e11244338045932616844cc4041806a0edc01a802f19f601240348967045601048338f2500a6015a020ccfb0cf202fc017804900d20f5c4b3822b006a0c34065805d06960e0c020804500ad01a63f3812e8093032c4338723132500d601a8049019101061008041094608c2024ccfb019600bc01a80490ce6198c27e864b16fe01a411480b911722d1a034ccfb0cf2032c01a80490ce6198c27e866f16fe015c1148b47070621bc0628995042e2572024c99f019200d601a899f0091014e06586790f860e0c3e74049806a1eb44b4403580ae014c33c802f019633ec01a8483143a02f43e187bb1be608aa01accfb13e600d41b18049005e02fc67d80110e82128c5f5811d110206e40348c1680a733ec0298091073625040658679017a015a048cb7f1ab1014e0298df30181014e02980cb012202fa029ccfb00a50246729834a809344ac01ac02f006a13d46608672808b01145e24035805e00d41c2864708b6333428c4035a11e241c4268480805f00bc27c80351db20e12017c02f006b13ec0ea83a306f6192c01a8348805f032c33c8cfb06ea043c02482fd1e0a04b40978845141a00bc00d803119a202dc0558549044a02441e9844d071223d46af8325191a40e421a80c2809337cc1eb8048819b015c03289948093015c33c810f019633ec3e18383019a417c02440cd8cf2043c0658cfb015a02f2034c0bf0cf2015c00884a301960e0c03487411059012611b8b970f9e0122026ca1d009a1922065cdf300ef01dc46140c99db23f4a022c11d022e011460040bf817e2322063ca051f8502fe6f980be818b25dc11c80c510860e0c11840c5827605045d78383179102f63e183830179030e5c98b7d16e61ecc51840c18cf233ec05640bf931a166c4e440bd9276210a01ac54b006a0e241ac803a8173325c1ea886681670a243368280815b328483182c0814b419c792405d99f637cc167805d108502864a283d2813f22d438b409b864e2a0a04cc669222a0da488990cd0356246434b40938a2a23bc471408f854e0a92044c171021d021e04387f5102206ec4094087837a1c2443e408587ee2dba040cbb5026a2e1203fc35909423fa434b80ad00e2076a03cc8c7020621b203bc8cf0b1a2342036c19f00d900fe3f8803e809b03dc026407581b23c72039c5dd113101c60ea878280df0bdc488406b81561a2202dc1d518de0d4c77d90d90266016c6aa912f04a6053422a888f04d60b6202ed05f194219f2014c479076d00464c888cd0b4e2772007c36905ce3d147399114801b45e43da40018a220004400805d001e003410d90dc801f0004288880104c100360068fe480030004006c21b0e0a0c72000cfe50e0a00044f8801080030004429800d0eee144400780ab099625ec2fa87d7035217b46ed844c801f086c19080110002214c00687771f0a00ac00782df0996111c2308b830976203440385a91015003e008800d00021ddc28884f3001e181c31f84eb0bda1f6c26540118a22138432a400d801a004422d810e802300442e582e50052192c3308648805313cc00885110bfa27e2008c00d09e61444079802900220822014c51109e618fc27580b1081d004600085110d32003c41081a90fba182a006c493000213cc28880f3001e208400684eb13ea04c43ee890f0b8a383c2c8400d82aa18e4410800f0a2213cc277800d121e17141a4400d905e0822000cf85000200340b889f50c7e0042006c4f30a2201ac31f84eb13ea00342a1891b06d61a6c0148e8f20e90036279851100d618fc2758edb00021c14006821b0a8201c2035c001039e043a006c827021d000628890cd1f0a144427980010a9e209c1eb854100dd0006006807300ea068c10d800d105e01747c2851109e60acc2e888b506421c841a0822b00020b8c7ec806a80e720bc28884f300e6208203ac00d105e1444279869900e718fc01384ea801b003428890a70b2101c619081e6801b003406c89f9104e0f5c037c92b023500367c2800d0a2213844fc406d82e61b8a035cb9f16d608cc3a24069997a0dfc85340638bf20dca02bc803103e169c40b4053908a27bc1c4404d85f204b2024c435044e0f1440d404798ce31ac4c38ba2808b249c45f4041901e207a01fc403066100f612c912f215900d60c181ff01aa00d201dc1b1053900e61fb83e9191100a66ed8026802322ac007c51110420acc34c40098456199c7e54007871621541c3400598b615a464d400180220024601800107a60e7c0078c4f000e001462981a50a76402c01e81da800f003c62780291892002460183ef01e100160078c4f00220f4c00f8007173200ec0048c03000a000457980390d222d4401a8da100d900e64c6803f189a10b401c802918920e4400286b30e721014284811b107d00e60078c4f00220f4c00f8029189200fc626800115e6106401c8b50801f00fc6268029189200141f68c25001e1acc35a85230e72013408d903d0e6a314a014ce53002300a400880091806068400083cf03b100a60048c030022068401f8c4d000e2e64002815d00760104849808100de03e40978bf50052) (ReplayFast.packedGroup 6 0x16429b86610d3200840358047088e024a035c66100b214dc34c8001003213142a0853d02863f94696810f0042011450d80e7172e419c46a881902b6066202cc01900de1314016c92b008900667d584c500b2006406d80d705a200b472983d321ce01ac27d8a3880d701142628cfd0152167c7d6402d9f56011402c8019098a036c49540199f56016433080190a661a6433f875d011e0db416f4019808a13140358019005a0f4c1dc87ef0a6e113431084e080d7023c33082df013e047c471896f05b90166380806b0cc20a0402c80790d320db409040798002145417640599f56131403582810cc2037401c85410a72074c34c8fe5021e011433087e5063a2d1c17a805700f205ac02c40dd898a01ac45182810cc2037429b84470d320cb448183b7021e01141408fe50fca2d1c46a88190333167c155887680d701ac7d5412185be234c3c6406b80d614cc33086990a7a14fc27d84f900020edc1b6819880d73eac02284c50e02198403580470bc20edc2b083d70fde14dc06a869901270d94236406b8e023eac03584c500021984631809302420edc0ccc0450cc21fbc7138377008a1fbc1eb866102d6066418281848333043c0228633168e206402b8079010a2e12090c0390dc501ae262812101160edc2268661012601ac30482df06d633c2035c04507ae1fba009c06b0025065e0358890832b01ac1ae404d80d60132007c06b001d00260358008832701ac308419180d6127a0c7c06b05d5063603582fe831701ac1e0418980d62f9a0c2c06b06ad05de03584a482e701ac170416f80d621a20b6c06b190d05ae035824282d301ac76e416780d62dea0b2c06b1385058e0358f4482c301ac0fe415f80d6403a0a9c06b11e5053e03590fc829b01ac476414b80d634020a4c06b1f95051e03583a0828b01ac71f414380d6380209ac06b073104c603581f2825301ac324412580d61a02090c06b2069046e0e48448822f0194022411589520112082c5a70089040e2cf804481ef164c02240f38b5a011202dc353002a3b246aa86db05ce3bec86c890d0d3e054402d874281a3232c4ea40bd88760112035cc7f0c9a0edc02283f900d502ee1f68044813b0f94022407f87ee0112038c3e9008901be44983d280d70fc458740458f222634022806f13150116035895d008a02ec27984fb131e22142848f7f00ad01ae03580bd008a0dd408280ba80df011427c80ba808b01c40228bc300dd01c6008811b133a262c03f899300d602740318070813b02744c78993069e0c3407989890802207205ecff712e5027605e815d00df42e4037809c817b0114035864b1fce221204ec99300ae01ac08d8045133a00444ae809d131a383c5e184f5110a263c3cb8908813b02744ae801100fe046c0358f93133a196c4c5806b118600bc24a80450c9602f47f3898f131203cc2818d63103a1d541fd8401194e0d3c48b8686817b015c4428435021e06e41db80f3170a08fc1c18ba081770114707806a813b25cc3c88011118625741a1837500fe011403590b9132616844cc8df313b2072424a898f131603cc2ce407f932a230c2c78992808b264c022807f22ad026e04d82a880ff01ac33f8caf00e3215c4cc4045918601c41a785dd008901c6461804500d616d401784950cfe192c657899301ee01ac33f8caf0e0501be7fb806b933602f44c9405987d20452023c02f0c960b3c2f08a7a80830054826401386e208b2006c3592292003400081d503ae032478183770081003601c800d002604841ac8f0300e21a5a009c013001a19341ac8bdf007236e404e80471a06016434b8929022e01aa02cc35912c20272023cbdf06b202743dd8013001a00e402384130192193434b88bd06460b9c47e404786b201642e1400d801a0324781400d807213241ac8bdf0026011c334906b12620b9c88987b5001a01c4490806f0af203f433d8ed710fd011e01c8359008e01c403ac0c90d2d011e1ac8bdf0b8d00e63308f03005e3fdc13d8a0d0a720e0c1ac8cf1229225f4325801300ea45f44948071082613d46f087bb01420d1c05d80d1001213c401c85ff02061e0409881250c4609b40944039a2fa1984017892916e23c0c7fb8a0d06b21a0c1ba807f0ac6160c2ab87810236178c180909f0072096c5a388af008e0a4415f87150e3e0d340cc8be482633f947fb8125070625945a341298502049a009c8410025048624984cd1069004e00982cb0b21004e330897d1fee0d648a489650d2e04843ab88f900260744103831e824f000c02b406b80d60c8a092c89307b2427c3c04123854e24f2071c3590c023fa40718920823f0b1c1668515110503d607a82c6822f038c00084f521ae2234346807e820f015c08388c2822b0fdc5d64005800a159c2b28c5880bf189c34b805f0d29044e3f38da6821b2a3c4c685a71209041e1fb805c8007000c45b410589f642e2081c91d01f903de434801481eb3dbc14340f3845e0eb41d740f1824a3ea2075c1a90356429a074c6610bfe18da073c02b12450396262802e81c72f7c7f440e18c060b2431340598c821cc41b0866706b2182c34d87ed2309004e1ac8059104a004a035c06b029e102206fc25f04ce308a067c14b11a9032e502833081931984062c6670ca901ae18c906b06be3bec099876d00d6115202cc35900b2094483a89570116)) (q (ReplayFast.packedGroup 6 0xdf418d86711c8a01a45a3810680d3129c0b382af030a190c0b590d0807f040407081d509f6060400c883b07121a7c16c81ab00c200fc43d80b8806b075401a838910760e8c0ea84fb030206ac06a829b005e24ba01ac83b074603547c18069006a0a6a070c10103aa13ec0c080e10356000414e40e189f607542a3814503aa13ec2a384471f06118a003c38b024a034c13e800681bf039403240db80fe01c460a40558f52061a011cc8309a62fda00dc06500ee198c541811b0035008603b80650cc62a0c224401d80e2008a00dce5300ca006c03b8663004200740178ff708e60cfc832814c803b019403b866315060074224404f8962040c2d7401d80ca01dc3318a83000219cc031912308f217b400e80730ee6021200ec06500ee198c541801d0fce4194517401d80ca01dc3318a830fce019403b86631506000433980631ca6077423e84952246176400d84370042007409780ff02520bbc06d401d829e0eea00dc06500ee198c54184490ce6018c23c801b1fee057c1d8401b80ca01dc3318a830fce006c22486730256394c7c98967009e015400f801d044a0c742c091210bee188466e8b4701cd036e51780cd01b61ffc3fc87fb22621fda06dc8871116225c44083b3069d03360388924810b016c042407780ee031606280cc81b3041455540d181ee031446a409b81ca026a064c1a5205901161ef8044818b166c02240c187e2011205cc4d10a4102a62688464814f134428e409989a2104203ec4ed01a101ee27780d080e713c4068406b8a260342030c15501a1017e27b80d080b713d4068405389e60342023c13300b5010e02180608083002c2ca402b80021a9a011c0c500462d4c12e8b568047037c38c400f8fd60112004c86f027a08f447440018012003c2f087d50c5a22cc1b680010a2e008a000c00f001201ac000809901fa24b432a401381720112007c00f0002002433080730081003e035800f002600ac33f800d02e500ae18e86750ca9004e000800900e60ec4004862d0b8201cc1ac91291e060b4c8a48914801f00040048073002a19a41b490cd1f9a0d9c007400980d600040158009002619a432f8ce506d20b9c08c90cd066600541b3807b09ce0632009c02b00d6004c2e0822a802700ac03582c2801300ac2f080e1002618fc33480088027004c2f080e10faa00ac03580a900be03043108ca120660a0a009c15f005601ac00084f70392032404c8012805700ac00087e6805700044b3806b0002011c07180db00fa17840af888f0ec2036406a88a300561954022806b0cc219cc85383d700a6029c07484df00f5014e000817712bd00ae0af85e100021d8406a88a31ee6014c31380d9008a01ac3478065065a19cc1eb80e90056029e05390b481d301140ae80e9076e22c40ca8d8481d311ec23c88b081b7125c3ad80db1269038e00687df1fd101f600083b080f7056c65280fb01c5011e000807b00fa175c02387d50761039e10380570d6209b400140e38aba04a206ecb47024d01260988048814f21e41f4823680d7340c1ac85ff014e3fb403540c598462d3412f8c28814f029c07880c50bc21f7c035c06b01cd03166818fa9014e22542ff8624814f17fc00080a7089618942eb80011a0617841ac83b08003002c00080e28047032434c4001801603d406280c90016008c00080d1069e154420080e902161a5427f84d50ede1dc43c787590e8e1e547be804501d6107c4c08f390caa0fcc13185bb1ac60372085c00b0215031600580c5021717fc32a40c58016298c2f080e71d42002c06240f58bf600043d380c90d2e0dac3b5865480a310e4022402b84e6082c028802a81af1784151406580ae011403280d68047008c4f6404180460102075c023075503a601183a881cf008c88640e3804626b206ec02312a9035e01188d6818319a41b490b306ce340c173833302be423c060818f02b502ce22d80d0815317ec2eb805e813f10fc0224093875a0112047c7d701a1022e0858128810b13ac068408192f6034203cc1a3116a2542037c0391ea901ae3308f9301d2340c2ff82af05f6059c0c2816b077d00ae142832d02fd0066035802f03aa13ec02280e5076e0064015808b02be1132035c4fb02be27e2015c3e3005603944fc402b83aa20ec2488111003a01ac015885906a60f6a015c02b103213ec7c183e303aa060c19c819101ea2d1a015cf8307c613ec0ea818306721244035802f025620ec87383d3008a0edc00c8537022200dc00e819104b605741ba806f0636216401580b31aa900ae0158581027101be604831518ee2f6c711406b87c627e202cc4990089011e1ac8334803300647d184c500d50066262800b0a661fbc6f883d3073e01ac0e690e7049e0602005c045001601bc3f7804700de3eac02c85390a2a002c262801907a6389c019801f073e439c7f28661040a01e4319816719e101e60228b4700ae20640428080808f01bc00580450fde33dc04780590a2a0b7c069806f1f5614e40058045098a1fbc1e9803121ce011c0bf806a80df3eac26283b680d7043c67e8fad0b4e02fa02cd0cd0cc23c0c236400b9f56006433085370d32138400588ff01c64334236400b86b2002a023c00101d62d5481540199f56131400c80590a8214f40a18823076e016429b84c5008a011c7d6859f0b1a02a47d48226808f) (ReplayFast.packedGroup 6 0xee00180ee8073000c8a8402380ae00ec0338069004637c4136803e8047019401c8c0b0076019c034863b008a131429c8089004601ea022c0030072302c01d806700d218ec26381dd08ea037c0b880c900e500ee00180650072302c0d08fd9128e04ac5d480f9027e320401d84c503ba13f4899403b8072302c26385390a7e01f40118df119a200fa01cc141027a15146408ba9010603b408a8d771be23f64011808121ce0f4a019c09f0ab100be001806509fa198c13f804908ea02bc0c340198136019200bc00313690036001831c801313fc281800780be02fa001c003076e0194006831b0006005c087802f098e001c00580570056232446388d9001222fc071811d16da3f640978a1d00a500360328003002e043c01784c7000e015c0068ba7022e002200bc06b003e0194001802f098e13ec00c8057092a05a408b8017119d007e00288d4801b000c1db400980062062002c10513d5000e032800d005e007c338831b000a11cc01d80e500061eec729812301761602001c065005e007c18d8003000a419409684790ce211cc024803301fa11f40a48039020e0024079810510c100e6032802f003e000c01980fd001a19c400284790076028401c8bb28067019400180e50065000e002801b00ca007c18d86cd00ca0034002802f003e19c418d847908fa11cc01d80e5008a0e0c3dd80a1067e065c0a481290b022d1c66e8057012e000a022c065000a00bc23e802b020d00f603f805c8057045c02b400d80ca0394015800d006700cc224400d80ca00ac0178005003e19c418d847301fa05944cf800d168e033a006c065005e007c18d802b000a419409680fd08fa0e0c0068106805701940178005003e0c6c23e803d009a00ac1c19065025a0112015c065005e0014239801f0ce200f418d80b7045601340cb802a809b019407287e6807b001400d8065005e001400f831b025e11f401d80e5007a4184022c0c5020d00f6032801f040e0c6c056803b01ca0244015cb470056033a019c065005e001423c815e803f001400d8065000a3e4c1ea80f0801b034403580d8800b0194002866300ed0016032867501ca00bc01d8ff7001a19fc238805b003e0e0c08987bb108a01bc01c862d029200cc03f8005008900ce6f883d3021600c405c401f80ca00bc006847b08e219fc0728ff70176013422487e7025e02741eb83d308962054019801f11261e1406a80d7168e00f4093409d80ca3fdc017800d01ca11c401d80bb009a1f9c097847b00b619fc3c2844b013a0e2406a8a2f065a32ac83380dc813b0194006805b005e3fdc23880e50176013404e87e7025e112400084370f0a112c42e80d50bca028c03b80b52242155401240b580ca00bc23d803b019a030c08280b50ff9030e032803b01ca00bc24a8875049221ca051c033003e0e9c3d5855b01ae442204ec0651fee03942248099102a01da026c06500b619d47fb80a31fb22834026810b074a1f1a047c05d01d60272006c0651fee031c04780a300ca023c0178ff70cea031c072803b01860e0c3dd80a100fe00340378045019600140af862b00560cfc2c1864302c5032e50280e70291001653e8581000a03dc07a810d023a2f5c5e6823517d1023e0328e0f00ca00ec0508ff701ca11244b3861d011e160403b40c793e62874242408f80ca08ac0a4864321a101560608c348077019402a808f09fa3fdc337803b0147030403f80a28177052c42c40a397c6304409b8056811f019401c806501763fdc1bf9149005e19c401d80a3011e0cfc04586430196160a047c065014603940478157005e00ec6f880c70606042a063c065005e02ec3388ff7007613f40b884850b0a190c32380c72241042e081807f018232442698bfa820701fc04e40a387ae0194072808f023e040a047c06500760394051808e8207019401d80e502ae0114069c0d30392034205dc06500aa00ec7c983d7022902760608c9480ab0194072811e808b011405d809d191d011664a8045193100ee03284fd1c1e019408c802f020619c47fb8473007615540948e53067d00ee832810b0bc6019401784fd08e6040c3388049023204447fb847d1cc2394c19f814d011a0154140824b0075047e08584488233019401781030ce211cc7fb8165022213f40248b470216033a088c065020600bc23e84fd070620f2085c06501ca0722081c0651f260f54072811b01e301c407840ff80c20cca07dcf9300c903de42d88650a0a0432075c0eb0b7a217a075c50901d503d60868a0f0a0a2842078c07f18f103be0b881dc81d7140c42540e980ca00bc1a840e78c8e114a051c0b300b605c40e8808100e6039c051408581660212073c0b70a3d038e24e88a90839038620089810efa11aa06fc47502e2008c04240d3821a1424296406b81e6040c467405380a601ac03e40bf80c201f205cc19f145d029e0388bac80d32f7409d8c80808f0694053403f98e6011463c403b839616c2011c02318f900d60778a2e800f001c06f80bf020a3eb2003c10101c2001c0ea84fb1076318c2a340078202075427d81811076001c0699125006a002c01d403583aa040441d800701a60e2c191801901c23e0c02340078202075427d818101c200fc0038fd900ae2e0c00c8f83008e0c8a003c1d5107613ec00384fb006a14dc0ea81811fb23e0c44d80191076))) (q (q (ReplayFast.packedGroup 5 0x2c0ab807d08e211d404681c9023602dc04780330206140c004803f017a2a2a007c01b0079003603d80a30036003c00680b4802701c403f8c98801b0414053400b8016027a004c02d12d9001600d8013000702041818055001a015400c80050012000c7a88069040e05d4173833305f60102004c055013e01cc004801505ee051c09a8066802b155c04f800b010200640398583097a394c1cf839d098e121402680848013002402a8005040e00640018f510081002602a809f05ee0bec002801900d201cc004801506620ccc03680ff0aaa05b40a880af0151002602a82f705f6006401d8332800b0154040801900d2000c24a8073036a003400582e7000a04040bd803b0046062c0af81251fb60cdc05f860d05f6090413a857f168e190c2a688d911aa23dc2f385bf0f3a23343c380090a5d001602a801900d20034173800b0122000c002867f09fa017c0ba80471fb63b2c03c8099112638ac085400581020064263805501020064034818b001a0b9c04b80610132002c023800302be18340a8806d018e0494048815d00e6158c02e80af005e05ac09a8153006e010c0798004808723640218049008901b60bc806d02fa025a016c50311b500660398019014a027200cc019005901760578484809b00ec0854049807e010e0ef807116c231a40218c9c80832d1c01c400b8106002c263804901720104005800108e611f423c8e5300ea2d1c02e80bf009a02b44374049817201ec061847308f20122061c00b098d02e600580010892002c263806707ae0f4c22e814e815b03cc05640418082019203ac05505f6064c03a409f801a0152033c07f00cd01be03780b9013e06da060c05f02bd015607d8076806700cc4f2403f8a0214244f240238046030c03e802300aa0034061803f08fa019c052c2e702d5019e060806680ab01542638023018601f2033c07119150156074803f04da03a401f8053014a015411e80e900a620640748053007e439c03883d31915019619e80668017002c0324003800620a2063c003129101b6001806c810f000c04340c58afa0192057c065000602ba061c003064d018e0318064817f000c4b540bb80060b7205cc00312e902de001833a816b000c258404180820192056c0030b5d029e00187f281472a0c032409f800620aa04ec065000611b204dc0030965025e001914c8123000c6bf408da2460192044c0032161020e7d58064810337cc032407d8ce6019203dc66500c901ce331806480df000c4bc406980060772033c0031181017600182d680a71314032404f8006013a026c187024a023477f40458a06240201fc03f1ca6029a01fc0c11755) (ReplayFast.packedGroup 4 0x4031800b00b600a40ab80990216019c0b582ef145d002e03b8073000a0024003848520ca04ac0318001001e028c00180a10a3e17b401e88df0025001603b80730146001403e80210002018c012867f0a3e009c0428437001e1254004800b07860f4c0a787850c4e179400a800d016a459c0ac873f1512115c5504015801e005a006c00f01260384044400b801e000c006400580ee01cc003807d00060024242906502560012003c00f00ee01cc03e80a308f611f400a801900ce006c01a800b0a3e001c042401b80ee01cc03e847d0032019c05187e68033003c05883d2802b01dc039807d08f6003c23e80a30142019c224812500ee01cc004815f0c3a177460c8160801f000c27e801503020424007401582a2003e00782e7013d003e03b807300fa028c04884fd00060024045847d10620532003c0070162103c0b48448800f002424285ed02d20312002c47d001e015a001c0090006005427e800500a6046c1eb806708fa00640038061013500660058015000a014c08d800307ae03240698012800b005427e800900090056004801500320016002847e8033014c034401589f201a2004c63f0c8e02340518009000601a40c4811b00cd002631f807d08e2002400a80a1001b003404f40158c7e0234323816b00cd0026059863f0146)) (q (ReplayFast.packedGroup 3 0xac4638011215e000446c88cf09b603042818cf500a22312002c06b003d000e03b800307a600240a7809e8007001400380bb000a003c03b807300fa028c00180090002018c3f3806701b611e42f6806f0096021401f8012800f001c005807700c60014055800f00e6028c00180090fce025403380db16fe065c04385990039002e00280ab00ee01cc05185e10ec1001e002800f00ee01cc0518003089e002a002c009000e00342428e530009002e02780da800b002c002800301b6003c03b80730146013a006c077000a01cc03e847900ce37c402d800f01460f4c018902d145e042a005c005001e01dc039807d0146) (ReplayFast.packedGroup 1 0x5005600044648065000600ac46388cf00b205ba000c02b007200ac00280650006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28701 : (runProg 6 (evenMask 217) (s28701,get4 s28701 0) p28701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h52 h64 h76 h84 h90 h93 h100 h102 h103 h107 h114 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28701 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4748 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z877,(R Z5450 u100 100),Z877,Z877⟩,⟨Z1879,Z7407,Z1879,Z1879⟩,Z2858⟩,⟨⟨Z247,(R (R Z4937 u26 26) u90 90),Z247,Z247⟩,⟨(R Z1123 u94 94),(R Z5777 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2185,(R Z7759 u28 28),Z2185,Z2185⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z440,(R (R Z5158 u84 84) u107 107),Z440,Z440⟩,⟨Z1376,(R Z6542 u28 28),Z1376,Z1376⟩,Z2402,Z3498⟩,⟨⟨(R Z701 u94 94),(R (R Z5347 u26 26) u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1640,Z7071,Z1640,Z1640⟩,(R Z2662 u116 116),Z3759⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z943 u3 3),(R Z5608 u107 107),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7498,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2914⟩,⟨⟨(R u7 Z315 7),(R (R Z4996 u100 100) u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R Z5839 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2248,Z3319⟩,⟨⟨(R Z514 u3 3),(R Z5185 u84 84),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6889,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R (R Z2453 u103 103) u107 107),Z3609⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1701 65),Z7120,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u52 Z2679 52),Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4859 u76 76) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R (R Z5673 u100 100) u107 107),Z1023,Z1023⟩,⟨Z2052,(R Z7578 u28 28),Z2052,Z2052⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1205,(R Z6062 u28 28),Z1205,Z1205⟩,Z2266,Z3373⟩,⟨⟨(R u4 Z564 4),(R (R Z5207 u26 26) u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1553,Z6924,Z1553,Z1553⟩,Z2498,Z3670⟩,⟨⟨Z780,(R (R Z5381 u26 26) u90 90),Z780,Z780⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),Z7206,(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,(R (R Z2744 u54 54) u61 61),Z3875⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4891 u76 76) u114 114),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u30 Z1081 30),(R Z5704 u100 100),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2126 121),(R Z7648 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z5115 u84 84) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,Z6350,Z1235,Z1235⟩,Z2326,Z3425⟩,⟨⟨Z654,(R (R Z5317 u26 26) u90 90),Z654,Z654⟩,⟨Z1588,Z7019,Z1588,Z1588⟩,(R (R Z2585 u54 54) u58 58),Z3718⟩,⟨⟨(R Z809 u76 76),(R (R Z5400 u26 26) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1823,Z7265,Z1823,Z1823⟩,(R u126 Z2813 126),(R (R Z4283 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4761 u76 76) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5479 u107 107),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1897,(R Z7445 u28 28),Z1897,Z1897⟩,Z2869⟩,⟨⟨Z270,(R (R Z4942 u26 26) u90 90),Z270,Z270⟩,⟨(R Z1128 u94 94),(R (R Z5796 u107 107) u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2194,Z7777,Z2194,Z2194⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z473,(R (R Z5163 u84 84) u107 107),Z473,Z473⟩,⟨Z1384,Z6570,Z1384,Z1384⟩,Z2413,Z3505⟩,⟨⟨Z705,(R (R (R (R Z5352 u26 26) u90 90) u100 100) u102 102),Z705,Z705⟩,⟨(R (R Z1656 u94 94) u128 128),Z7077,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u52 Z2667 52),Z3763⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R Z5632 u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1987 7),Z7515,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2928 u128 128)⟩,⟨⟨(R u71 Z319 71),(R Z5022 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),Z5852,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2252,Z3326⟩,⟨⟨(R Z540 u76 76),(R (R Z5195 u26 26) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u93 Z1484 93),Z6893,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2463,Z3613⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5368 u26 26) u90 90) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1720,(R Z7132 u28 28),Z1720,Z1720⟩,(R u52 Z2683 52),Z3833⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4868 u76 76) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1049 u29 29),(R (R Z5679 u100 100) u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R Z7589 u28 28),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1212,Z6082,Z1212,Z1212⟩,(R (R Z2291 u76 76) u107 107),Z3382⟩,⟨⟨(R Z623 u29 29),(R (R Z5252 u100 100) u114 114),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1571,Z6938,Z1571,Z1571⟩,(R Z2505 u128 128),Z3677⟩,⟨⟨Z784,(R (R (R Z5385 u26 26) u90 90) u107 107),Z784,Z784⟩,⟨(R Z1787 u3 3),Z7216,(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2755,Z3883⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R Z4900 u76 76),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u30 Z1090 30),(R (R Z5723 u102 102) u107 107),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2151,Z7715,Z2151,Z2151⟩,(R u121 Z3057 121)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5132 u84 84) u100 100) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z6370,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2336,Z3441⟩,⟨⟨Z663,(R (R (R Z5321 u26 26) u90 90) u114 114),Z663,Z663⟩,⟨(R u93 Z1592 93),Z7042,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u52 Z2623 52),Z3729⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5404 u26 26) u90 90) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 (R u4 Z1828 4) 52),Z7286,(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,Z2832,(R (R Z4300 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4771 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z919,Z5502,Z919,Z919⟩,⟨(R (R Z1921 u102 102) u103 103),Z7463,(R (R Z1921 u102 102) u103 103),(R (R Z1921 u102 102) u103 103)⟩,(R Z2877 u103 103)⟩,⟨⟨(R Z295 u102 102),(R (R Z4948 u26 26) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1137 7),(R Z5812 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2210,Z7803,Z2210,Z2210⟩,Z3256⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5175 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1389,Z6618,Z1389,Z1389⟩,Z2430,Z3521⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5356 u26 26) u90 90) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),Z7086,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u52 Z2671 52),Z3782⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R (R Z5661 u100 100) u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u7 Z1995 7),(R Z7527 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z325 71),Z5039,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R Z5860 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2256,Z3341⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5199 u26 26) u90 90) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6897,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R Z2479 u64 64),Z3645⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,Z7191,Z1729,Z1729⟩,(R u52 Z2689 52),Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4875 u76 76) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1058 93),(R (R Z5687 u100 100) u114 114),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z7593 u28 28),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1224,Z6138,Z1224,Z1224⟩,Z2295,Z3388⟩,⟨⟨(R u93 Z631 93),(R Z5268 u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1579 u29 29),(R Z6961 u28 28),(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R u57 Z2512 57),Z3694⟩,⟨⟨Z798,(R (R (R Z5389 u26 26) u90 90) u107 107),Z798,Z798⟩,⟨(R Z1791 u3 3),Z7227,(R Z1791 u3 3),(R Z1791 u3 3)⟩,Z2764,(R (R Z4003 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4909 u84 84) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1106,(R Z5748 u102 102),Z1106,Z1106⟩,⟨Z2163,(R Z7741 u28 28),Z2163,Z2163⟩,Z3107⟩,⟨⟨(R u65 Z421 65),(R (R Z5136 u84 84) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z6398,Z1341,Z1341⟩,(R Z2346 u125 125),Z3447⟩,⟨⟨Z679,(R (R Z5326 u26 26) u90 90),Z679,Z679⟩,⟨Z1598,Z7049,Z1598,Z1598⟩,Z2652,Z3738⟩,⟨⟨(R u65 Z845 65),(R (R Z5408 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 (R u4 Z1834 4) 52),Z7299,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,Z2848,(R Z4506 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R (R Z5592 u100 100) u114 114),Z935,Z935⟩,⟨Z1931,Z7490,Z1931,Z1931⟩,Z2888⟩,⟨⟨(R u7 Z304 7),(R Z4979 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z5827 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2244,Z7824,Z2244,Z2244⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z499,(R (R Z5180 u84 84) u114 114),Z499,Z499⟩,⟨Z1393,Z6885,Z1393,Z1393⟩,(R (R Z2448 u103 103) u107 107),Z3547⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5360 u26 26) u90 90) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R Z7097 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u52 Z2675 52),Z3805⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4843 u76 76) u100 100) u114 114),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),(R Z5668 u100 100),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2041,Z7554,Z2041,Z2041⟩,(R u121 Z2952 121)⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z5061 u84 84) u100 100),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1193,Z6038,Z1193,Z1193⟩,Z2260,Z3355⟩,⟨⟨Z553,(R (R Z5203 u26 26) u90 90),Z553,Z553⟩,⟨(R (R u93 Z1499 93) u125 125),Z6905,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2487,Z3661⟩,⟨⟨Z771,(R (R Z5377 u26 26) u90 90),Z771,Z771⟩,⟨(R (R Z1760 u100 100) u102 102),Z7198,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z2735,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4883 u76 76) u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1072,(R (R Z5694 u100 100) u114 114),Z1072,Z1072⟩,⟨(R u57 Z2099 57),Z7613,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1231 u84 84),Z6262,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R (R Z2319 u46 46) u61 61),Z3415⟩,⟨⟨(R u93 Z644 93),(R Z5281 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1583 93),Z6988,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u121 Z2548 121),Z3710⟩,⟨⟨(R Z805 u76 76),(R (R Z5395 u26 26) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1817 u103 103) u107 107),Z7244,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R Z2770 u125 125),(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4916 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R (R Z5755 u107 107) u114 114),Z1114,Z1114⟩,⟨Z2173,(R Z7749 u28 28),Z2173,Z2173⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R u65 Z428 65),(R (R Z5145 u84 84) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1370,Z6446,Z1370,Z1370⟩,(R u126 Z2386 126),Z3471⟩,⟨⟨Z689,(R (R (R Z5343 u26 26) u90 90) u107 107),Z689,Z689⟩,⟨Z1614,Z7061,Z1614,Z1614⟩,Z2658,Z3753⟩,⟨⟨(R u65 Z853 65),(R (R Z5415 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u52 (R u4 Z1838 4) 52),(R Z7358 u28 28),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,Z2852,(R (R Z4742 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z887,(R Z5462 u102 102),Z887,Z887⟩,⟨Z1885,(R Z7413 u28 28),Z1885,Z1885⟩,Z2860⟩,⟨⟨Z267,(R (R Z4939 u26 26) u90 90),Z267,Z267⟩,⟨(R Z1124 u94 94),Z5785,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2186,(R Z7760 u28 28),Z2186,Z2186⟩,Z3211⟩,⟨⟨Z453,(R (R (R Z5159 u84 84) u107 107) u114 114),Z453,Z453⟩,⟨Z1377,(R Z6546 u28 28),Z1377,Z1377⟩,Z2404,Z3500⟩,⟨⟨(R Z702 u94 94),(R (R Z5348 u26 26) u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1649,(R Z7072 u28 28),Z1649,Z1649⟩,(R Z2663 u116 116),Z3760⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4795 u26 26) u76 76) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,Z5613,Z961,Z961⟩,⟨(R u7 Z1981 7),Z7505,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2920⟩,⟨⟨(R u7 Z316 7),(R Z5001 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R Z5842 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2249,Z3321⟩,⟨⟨(R Z515 u3 3),(R Z5188 u84 84),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6890,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2454,Z3610⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5365 u26 26) u90 90) u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1703 65),Z7123,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u52 Z2680 52),Z3824⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4861 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1044 u29 29),(R (R (R Z5674 u100 100) u107 107) u114 114),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2053,Z7581,Z2053,Z2053⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1207,Z6066,Z1207,Z1207⟩,Z2267,Z3375⟩,⟨⟨Z599,Z5212,Z599,Z599⟩,⟨Z1560,Z6925,Z1560,Z1560⟩,(R Z2501 u128 128),Z3671⟩,⟨⟨Z781,(R (R (R Z5382 u26 26) u90 90) u107 107),Z781,Z781⟩,⟨Z1765,Z7207,Z1765,Z1765⟩,(R Z2745 u61 61),Z3880⟩⟩,⟨⟨⟨(R u4 Z159 4),(R (R Z4893 u76 76) u114 114),(R u4 Z159 4),(R u4 Z159 4)⟩,⟨Z1082,(R Z5706 u100 100),Z1082,Z1082⟩,⟨(R u121 Z2128 121),Z7661,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z5116 u84 84) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1250 57),Z6354,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2330,Z3427⟩,⟨⟨(R u30 Z655 30),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1589,Z7038,Z1589,Z1589⟩,Z2613,Z3719⟩,⟨⟨(R Z810 u76 76),(R (R Z5401 u26 26) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u52 Z1824 52),Z7267,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R (R Z2821 u102 102) u114 114),(R (R (R Z4292 u26 26) u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4765 u76 76) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5480 u107 107),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1914,(R Z7448 u28 28),Z1914,Z1914⟩,(R Z2874 u103 103)⟩,⟨⟨Z287,(R (R (R Z4943 u26 26) u90 90) u107 107),Z287,Z287⟩,⟨Z1129,(R Z5799 u107 107),Z1129,Z1129⟩,⟨Z2196,Z7798,Z2196,Z2196⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z484,(R Z5171 u84 84),Z484,Z484⟩,⟨Z1386,Z6606,Z1386,Z1386⟩,Z2423,Z3506⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5353 u26 26) u90 90) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z7078,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u52 Z2668 52),Z3775⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4829 u76 76) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u84 84),Z5635,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1990 7),Z7518,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R u71 Z320 71),(R Z5028 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R Z5854 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2253,Z3327⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z5196 u26 26) u90 90) u100 100),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u93 Z1485 93),Z6894,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2472,Z3633⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5369 u26 26) u90 90) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1723,Z7147,Z1723,Z1723⟩,(R u52 Z2684 52),Z3835⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4869 u76 76) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1051 93),(R Z5680 u100 100),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R Z7590 u28 28),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1217,Z6090,Z1217,Z1217⟩,(R (R (R Z2292 u76 76) u100 100) u107 107),Z3384⟩,⟨⟨(R Z625 u29 29),(R Z5264 u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1574 u29 29),Z6939,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R Z2506 u128 128),Z3689⟩,⟨⟨Z787,(R (R (R Z5386 u26 26) u90 90) u107 107),Z787,Z787⟩,⟨(R Z1788 u3 3),(R Z7217 u28 28),(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2757,Z3884⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z4903 u76 76),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u30 Z1093 30),(R (R Z5724 u102 102) u107 107),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7718,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z404 1),(R (R Z5133 u84 84) u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1277 121),Z6374,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2342 u125 125),Z3443⟩,⟨⟨(R u30 Z664 30),(R (R Z5323 u26 26) u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u93 Z1594 93),(R Z7043 u28 28),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2625,Z3733⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5405 u26 26) u90 90) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1830 52),Z7287,(R u52 Z1830 52),(R u52 Z1830 52)⟩,Z2834,(R (R Z4306 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4777 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z921,Z5504,Z921,Z921⟩,⟨(R Z1923 u103 103),Z7465,(R Z1923 u103 103),(R Z1923 u103 103)⟩,Z2878⟩,⟨⟨(R Z296 u102 102),(R (R Z4949 u26 26) u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1139 7),(R Z5813 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2212,Z7808,Z2212,Z2212⟩,Z3257⟩,⟨⟨(R Z491 u90 90),(R Z5177 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1390,Z6626,Z1390,Z1390⟩,Z2431,Z3524⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5357 u26 26) u90 90) u100 100) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),Z7091,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u52 Z2672 52),Z3799⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4839 u76 76) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R (R Z5662 u100 100) u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u7 Z1996 7),Z7536,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z327 71),Z5041,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),Z5866,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2257,Z3351⟩,⟨⟨Z547,(R (R Z5200 u26 26) u90 90),Z547,Z547⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6898,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2481,Z3647⟩,⟨⟨Z754,(R (R Z5374 u26 26) u90 90),Z754,Z754⟩,⟨Z1732,(R Z7192 u28 28),Z1732,Z1732⟩,(R u52 Z2691 52),Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4876 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1060 93),(R Z5688 u100 100),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u57 Z2086 57),(R Z7594 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1228,Z6150,Z1228,Z1228⟩,Z2310,Z3390⟩,⟨⟨Z632,Z5273,Z632,Z632⟩,⟨(R u93 Z1580 93),Z6975,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u57 Z2518 57),Z3696⟩,⟨⟨Z799,(R (R Z5390 u26 26) u90 90),Z799,Z799⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z7230,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,(R Z2766 u125 125),(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4912 u84 84) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z5749 u102 102),Z1108,Z1108⟩,⟨Z2164,(R Z7743 u28 28),Z2164,Z2164⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u65 Z422 65),(R (R Z5137 u84 84) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R Z6410 u28 28),Z1358,Z1358⟩,(R u126 Z2377 126),Z3449⟩,⟨⟨Z680,(R (R (R Z5340 u26 26) u90 90) u100 100),Z680,Z680⟩,⟨Z1604,Z7054,Z1604,Z1604⟩,Z2655,Z3739⟩,⟨⟨(R u65 Z847 65),(R (R Z5410 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 Z1835 52),Z7300,(R u52 Z1835 52),(R u52 Z1835 52)⟩,Z2849,(R (R Z4733 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z938 u3 3),(R Z5594 u100 100),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1937,(R Z7491 u28 28),Z1937,Z1937⟩,(R u52 Z2897 52)⟩,⟨⟨(R u7 Z305 7),(R Z4982 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),Z5833,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2245,Z7826,Z2245,Z2245⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z500,(R (R Z5181 u84 84) u114 114),Z500,Z500⟩,⟨Z1427,Z6886,Z1427,Z1427⟩,(R (R Z2449 u103 103) u107 107),Z3550⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5361 u26 26) u90 90) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z7103,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u52 Z2676 52),Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4845 u76 76) u100 100),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u52 Z983 52),(R Z5670 u100 100),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2042,Z7561,Z2042,Z2042⟩,(R u121 Z2953 121)⟩,⟨⟨Z334,(R (R Z5062 u84 84) u102 102),Z334,Z334⟩,⟨Z1195,Z6042,Z1195,Z1195⟩,Z2261,Z3357⟩,⟨⟨(R u4 Z555 4),(R (R Z5204 u26 26) u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6906,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2489,Z3663⟩,⟨⟨Z774,(R (R Z5378 u26 26) u90 90),Z774,Z774⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z7202,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,Z2738,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4884 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R (R Z5696 u100 100) u114 114),Z1076,Z1076⟩,⟨(R u121 Z2115 121),Z7626,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z370 71),(R (R Z5090 u84 84) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1232,Z6294,Z1232,Z1232⟩,(R (R Z2320 u46 46) u61 61),Z3417⟩,⟨⟨Z647,(R (R Z5314 u26 26) u90 90),Z647,Z647⟩,⟨Z1584,(R Z6993 u28 28),Z1584,Z1584⟩,(R u121 Z2550 121),Z3712⟩,⟨⟨(R Z806 u76 76),(R (R Z5396 u26 26) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1819,(R Z7249 u28 28),Z1819,Z1819⟩,(R Z2771 u125 125),(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4921 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1115,(R Z5757 u107 107),Z1115,Z1115⟩,⟨Z2175,(R Z7753 u28 28),Z2175,Z2175⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z430 65),(R (R Z5146 u84 84) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1372,Z6462,Z1372,Z1372⟩,(R u126 Z2390 126),Z3472⟩,⟨⟨Z691,(R (R Z5344 u26 26) u90 90),Z691,Z691⟩,⟨(R u30 Z1620 30),Z7065,(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2659,Z3756⟩,⟨⟨(R u65 Z854 65),(R (R Z5417 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z7372,Z1871,Z1871⟩,Z2853,(R Z4744 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4755 u76 76) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5469,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1893,Z7418,Z1893,Z1893⟩,Z2862⟩,⟨⟨Z268,(R (R (R Z4940 u26 26) u90 90) u100 100),Z268,Z268⟩,⟨(R Z1126 u94 94),(R (R Z5790 u107 107) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2187,(R Z7763 u28 28),Z2187,Z2187⟩,Z3231⟩,⟨⟨(R Z461 u26 26),(R (R Z5160 u84 84) u107 107),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1378,(R Z6550 u28 28),Z1378,Z1378⟩,Z2407,Z3501⟩,⟨⟨(R Z703 u94 94),(R (R Z5350 u26 26) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),Z7074,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R Z2664 u116 116),Z3761⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4796 u26 26) u76 76) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),Z5616,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1984 7),Z7508,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z5011 u102 102),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u71 Z1163 71),Z5846,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2250,Z3322⟩,⟨⟨(R Z518 u3 3),(R Z5190 u84 84),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6891 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2459,Z3611⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5366 u26 26) u90 90) u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1704 65),Z7124,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u52 Z2681 52),Z3825⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4864 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R (R Z5676 u100 100) u107 107),Z1046,Z1046⟩,⟨Z2055,Z7584,Z2055,Z2055⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1208,Z6070,Z1208,Z1208⟩,Z2280,Z3376⟩,⟨⟨(R Z620 u29 29),Z5240,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1562,Z6932,Z1562,Z1562⟩,(R Z2503 u128 128),Z3672⟩,⟨⟨Z782,(R (R (R Z5383 u26 26) u90 90) u107 107),Z782,Z782⟩,⟨Z1773,Z7211,Z1773,Z1773⟩,Z2748,Z3881⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z4897 u76 76),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u30 Z1084 30),(R Z5715 u102 102),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2131 u107 107),(R Z7693 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u1 Z395 1),(R Z5120 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1256 u26 26) u29 29),(R Z6362 u28 28),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,Z2332,Z3428⟩,⟨⟨Z657,(R (R Z5319 u26 26) u90 90),Z657,Z657⟩,⟨(R u93 Z1590 93),Z7039,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u52 Z2619 52),Z3722⟩,⟨⟨Z811,(R (R Z5402 u26 26) u90 90),Z811,Z811⟩,⟨(R u4 Z1825 4),Z7273,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2825,(R (R Z4295 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4766 u76 76) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5482 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z7449 u28 28),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,(R Z2875 u103 103)⟩,⟨⟨Z290,(R (R (R Z4946 u26 26) u90 90) u114 114),Z290,Z290⟩,⟨(R u7 Z1132 7),(R Z5800 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,Z7799,Z2198,Z2198⟩,Z3254⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5172 u84 84) u114 114),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1387,Z6610,Z1387,Z1387⟩,Z2425,Z3517⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,Z7083,Z1659,Z1659⟩,(R u52 Z2669 52),Z3776⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4832 u76 76) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R (R Z5655 u100 100) u102 102),Z969,Z969⟩,⟨(R u7 Z1992 7),Z7519,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨(R u71 Z321 71),Z5035,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R Z5855 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2254,Z3328⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z5197 u26 26) u90 90) u102 102),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u93 Z1487 93),Z6895,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2475 u46 46) u64 64),Z3642⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5371 u26 26) u90 90) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1724,Z7153,Z1724,Z1724⟩,(R u52 Z2685 52),Z3837⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4872 u76 76) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1053,(R (R Z5681 u100 100) u114 114),Z1053,Z1053⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R Z7591 u28 28),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1222,Z6098,Z1222,Z1222⟩,(R (R (R Z2293 u76 76) u100 100) u107 107),Z3385⟩,⟨⟨(R u93 Z628 93),(R Z5266 u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1577 u29 29),Z6952,(R Z1577 u29 29),(R Z1577 u29 29)⟩,Z2507,Z3690⟩,⟨⟨Z788,(R (R (R Z5387 u26 26) u90 90) u107 107),Z788,Z788⟩,⟨(R Z1789 u3 3),Z7222,(R Z1789 u3 3),(R Z1789 u3 3)⟩,Z2758,Z3885⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨Z1103,(R Z5737 u102 102),Z1103,Z1103⟩,⟨(R (R Z2159 u46 46) u58 58),Z7727,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3071⟩,⟨⟨(R u65 Z415 65),(R (R Z5134 u84 84) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6378,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R Z2344 u125 125),Z3445⟩,⟨⟨(R u30 Z666 30),(R (R Z5324 u26 26) u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u93 Z1595 93),Z7045,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2632,Z3735⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5406 u26 26) u90 90) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),Z7293,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2836,(R (R Z4307 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R (R Z4786 u26 26) u76 76) u90 90),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z924,Z5505,Z924,Z924⟩,⟨Z1925,Z7469,Z1925,Z1925⟩,(R u52 Z2884 52)⟩,⟨⟨(R Z297 u102 102),(R (R Z4950 u26 26) u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1141 7),(R Z5816 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2242,Z7809,Z2242,Z2242⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5178 u84 84) u114 114),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1391,Z6650,Z1391,Z1391⟩,Z2437,Z3545⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5358 u26 26) u90 90) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),Z7094,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u52 Z2673 52),Z3801⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u52 Z977 52),(R (R Z5663 u100 100) u107 107),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1997 7),Z7541,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z328 71),Z5053,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,Z5871,Z1182,Z1182⟩,Z2258,Z3352⟩,⟨⟨(R u4 Z548 4),(R (R Z5201 u26 26) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6900,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2482,Z3649⟩,⟨⟨Z758,(R (R Z5375 u26 26) u90 90),Z758,Z758⟩,⟨Z1734,Z7194,Z1734,Z1734⟩,Z2719,Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4881 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1064 93),(R Z5692 u100 100),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u57 Z2089 57),(R Z7596 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),(R Z6194 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R (R Z2316 u46 46) u61 61),Z3412⟩,⟨⟨(R u93 Z635 93),Z5275,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1581 93),Z6978,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u121 Z2544 121),Z3707⟩,⟨⟨Z800,(R (R (R Z5391 u26 26) u90 90) u114 114),Z800,Z800⟩,⟨(R (R Z1814 u100 100) u103 103),Z7240,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R Z2767 u125 125),(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4914 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1109,(R Z5751 u102 102),Z1109,Z1109⟩,⟨Z2166,(R Z7744 u28 28),Z2166,Z2166⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u65 Z424 65),(R (R Z5141 u84 84) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1368,Z6422,Z1368,Z1368⟩,(R u126 Z2380 126),Z3469⟩,⟨⟨Z682,(R (R (R Z5341 u26 26) u90 90) u102 102),Z682,Z682⟩,⟨Z1606,Z7055,Z1606,Z1606⟩,Z2656,Z3750⟩,⟨⟨(R u65 Z849 65),(R (R Z5413 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1836 4),(R Z7322 u28 28),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2850,(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z940 u3 3),(R Z5604 u102 102),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7494,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2907⟩,⟨⟨(R u7 Z306 7),(R Z4985 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),Z5834,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2246,Z7831,Z2246,Z2246⟩,Z3317⟩,⟨⟨Z503,(R (R Z5182 u84 84) u114 114),Z503,Z503⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6887,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R Z2451 u103 103),Z3560⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5362 u26 26) u90 90) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),Z7107,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u52 Z2677 52),Z3808⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4847 u76 76) u100 100),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u52 (R u4 Z986 4) 52),(R Z5671 u100 100),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨Z2044,Z7565,Z2044,Z2044⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z5063 u84 84),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1200,Z6046,Z1200,Z1200⟩,Z2262,Z3359⟩,⟨⟨(R u4 Z557 4),(R (R Z5205 u26 26) u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6918,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2491,Z3665⟩,⟨⟨Z777,(R (R Z5379 u26 26) u90 90),Z777,Z777⟩,⟨(R (R Z1762 u100 100) u114 114),Z7203,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R (R Z2740 u54 54) u61 61),Z3866⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4886 u76 76),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1077,(R (R Z5697 u100 100) u114 114),Z1077,Z1077⟩,⟨(R u121 Z2117 121),Z7636,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z386 u68 68),(R (R Z5096 u84 84) u114 114),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1233 u84 84),(R Z6310 u28 28),(R Z1233 u84 84),(R Z1233 u84 84)⟩,Z2323,Z3422⟩,⟨⟨Z652,(R (R (R Z5315 u26 26) u90 90) u100 100),Z652,Z652⟩,⟨Z1585,(R Z6994 u28 28),Z1585,Z1585⟩,(R Z2556 u114 114),Z3713⟩,⟨⟨(R Z807 u76 76),(R (R (R Z5397 u26 26) u90 90) u114 114),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1820,(R Z7252 u28 28),Z1820,Z1820⟩,(R u126 Z2800 126),(R (R (R Z4266 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4924,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,(R Z5759 u107 107),Z1118,Z1118⟩,⟨Z2177,(R Z7754 u28 28),Z2177,Z2177⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z5151 u84 84) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1373,Z6474,Z1373,Z1373⟩,(R u126 Z2393 126),Z3475⟩,⟨⟨Z693,(R (R Z5345 u26 26) u90 90),Z693,Z693⟩,⟨Z1637,Z7068,Z1637,Z1637⟩,(R Z2660 u116 116),Z3757⟩,⟨⟨(R u65 Z856 65),(R (R Z5443 u100 100) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1873,Z7398,Z1873,Z1873⟩,Z2855,(R (R Z4745 u76 76) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5475 u107 107) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1894,Z7419,Z1894,Z1894⟩,Z2866⟩,⟨⟨Z269,(R (R (R Z4941 u26 26) u90 90) u102 102),Z269,Z269⟩,⟨(R Z1127 u94 94),(R Z5794 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2188,(R Z7765 u28 28),Z2188,Z2188⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z462,(R (R Z5161 u84 84) u107 107),Z462,Z462⟩,⟨Z1379,(R Z6554 u28 28),Z1379,Z1379⟩,Z2411,Z3503⟩,⟨⟨(R Z704 u94 94),(R (R Z5351 u26 26) u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1655 u94 94) u128 128),Z7075,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2665,Z3762⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R Z5621 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1986 7),(R Z7512 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨(R u71 Z318 71),Z5019,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),Z5849,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2251,Z3323⟩,⟨⟨(R Z519 u3 3),(R (R Z5193 u26 26) u90 90),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6892,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2461,Z3612⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5367 u26 26) u90 90) u102 102) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1706,(R Z7129 u28 28),Z1706,Z1706⟩,(R u52 Z2682 52),Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4866 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1047 u29 29),(R (R Z5678 u100 100) u107 107),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2076,(R Z7588 u28 28),Z2076,Z2076⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1210,Z6078,Z1210,Z1210⟩,(R (R (R Z2290 u76 76) u100 100) u107 107),Z3380⟩,⟨⟨Z621,(R (R Z5247 u100 100) u102 102),Z621,Z621⟩,⟨Z1563,Z6933,Z1563,Z1563⟩,(R Z2504 u128 128),Z3675⟩,⟨⟨Z783,(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114),Z783,Z783⟩,⟨Z1779,Z7212,Z1779,Z1779⟩,Z2749,Z3882⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R Z4899 u76 76),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨Z1088,(R (R Z5718 u102 102) u107 107),Z1088,Z1088⟩,⟨Z2136,Z7713,Z2136,Z2136⟩,(R u121 Z3055 121)⟩,⟨⟨(R u1 Z396 1),(R Z5123 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6366,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2334,Z3430⟩,⟨⟨(R u30 Z660 30),(R (R Z5320 u26 26) u90 90),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u93 Z1591 93),Z7040,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u52 Z2620 52),Z3725⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5403 u26 26) u90 90) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1827 4),Z7280,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2827,(R (R Z4298 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z5489,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1920 u102 102) u103 103),Z7461,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,(R Z2876 u103 103)⟩,⟨⟨Z294,(R (R Z4947 u26 26) u90 90),Z294,Z294⟩,⟨(R u7 Z1135 7),(R (R Z5802 u107 107) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,Z7800,Z2207,Z2207⟩,Z3255⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5174 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1388,Z6614,Z1388,Z1388⟩,Z2427,Z3519⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5355 u26 26) u90 90) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),Z7084,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u52 Z2670 52),Z3778⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4835 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,(R (R Z5659 u100 100) u102 102),Z971,Z971⟩,⟨(R u7 Z1993 7),(R Z7522 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z324 71),(R Z5036 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R Z5859 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2255,Z3337⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5198 u26 26) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u93 Z1490 93),Z6896,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2477 u46 46) u64 64),Z3644⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5372 u26 26) u90 90) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,Z7189,Z1726,Z1726⟩,(R u52 Z2686 52),Z3840⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4874 u76 76) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1054 93),(R Z5686 u100 100),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z7592 u28 28),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,Z3018⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1223,(R Z6130 u28 28),Z1223,Z1223⟩,(R (R Z2294 u76 76) u100 100),Z3386⟩,⟨⟨Z629,(R Z5267 u102 102),Z629,Z629⟩,⟨Z1578,Z6955,Z1578,Z1578⟩,(R u57 Z2509 57),Z3691⟩,⟨⟨Z794,(R (R (R Z5388 u26 26) u90 90) u107 107),Z794,Z794⟩,⟨(R Z1790 u3 3),Z7223,(R Z1790 u3 3),(R Z1790 u3 3)⟩,Z2761,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R Z4908 u84 84),(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨Z1105,(R (R Z5741 u102 102) u114 114),Z1105,Z1105⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7737 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R Z5135 u84 84) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6390,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R Z2345 u125 125),Z3446⟩,⟨⟨(R u30 Z669 30),(R (R Z5325 u26 26) u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1597,Z7048,Z1597,Z1597⟩,Z2651,Z3737⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5407 u26 26) u90 90) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1833 4),Z7294,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2838,(R (R Z4308 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,(R (R Z5587 u100 100) u102 102),Z926,Z926⟩,⟨Z1928,Z7483,Z1928,Z1928⟩,(R u52 Z2885 52)⟩,⟨⟨(R Z298 u102 102),(R (R Z4951 u26 26) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1143 7),Z5821,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2243,Z7823,Z2243,Z2243⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z493,(R (R Z5179 u84 84) u114 114),Z493,Z493⟩,⟨Z1392,Z6884,Z1392,Z1392⟩,Z2443,Z3546⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5359 u26 26) u90 90) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z7096,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u52 Z2674 52),Z3803⟩⟩,⟨⟨⟨Z35,(R (R Z4842 u76 76) u100 100),Z35,Z35⟩,⟨(R u52 (R u4 Z980 4) 52),(R Z5665 u100 100),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨Z2030,Z7549,Z2030,Z2030⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1183,Z6030,Z1183,Z1183⟩,Z2259,Z3353⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5202 u26 26) u90 90) u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6903,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2485,Z3651⟩,⟨⟨Z770,(R (R (R Z5376 u26 26) u90 90) u114 114),Z770,Z770⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z7197,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,Z2731,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4882 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1067 93),(R (R Z5693 u100 100) u114 114),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u57 Z2095 57),Z7605,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1230 u84 84),Z6202,(R Z1230 u84 84),(R Z1230 u84 84)⟩,(R (R Z2318 u46 46) u61 61),Z3413⟩,⟨⟨(R u93 Z641 93),Z5276,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1582 93),Z6985,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u121 Z2547 121),Z3708⟩,⟨⟨Z804,(R (R Z5393 u26 26) u90 90),Z804,Z804⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z7243,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,(R Z2769 u125 125),(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4915 u84 84) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,(R Z5754 u107 107),Z1112,Z1112⟩,⟨Z2171,(R Z7745 u28 28),Z2171,Z2171⟩,(R Z3120 u128 128)⟩,⟨⟨(R u65 Z427 65),(R (R Z5144 u84 84) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1369,Z6430,Z1369,Z1369⟩,(R u126 Z2384 126),Z3470⟩,⟨⟨Z683,(R (R Z5342 u26 26) u90 90),Z683,Z683⟩,⟨(R u30 Z1609 30),Z7060,(R u30 Z1609 30),(R u30 Z1609 30)⟩,Z2657,Z3752⟩,⟨⟨(R u65 Z851 65),(R (R Z5414 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u52 (R u4 Z1837 4) 52),(R Z7357 u28 28),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,Z2851,(R (R Z4740 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z4793 u26 26) u76 76) u90 90) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u3 3),(R Z5607 u102 102),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7497,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2908⟩,⟨⟨(R u7 Z314 7),Z4988,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),Z5837,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2247,Z3318⟩,⟨⟨Z509,(R Z5184 u84 84),Z509,Z509⟩,⟨(R (R Z1442 u84 84) u90 90),Z6888,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R Z2452 u103 103) u107 107),Z3606⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5363 u26 26) u90 90) u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1700 65),(R Z7118 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u52 Z2678 52),Z3818⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4848 u76 76) u100 100),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u52 (R u4 Z989 4) 52),(R (R Z5672 u100 100) u107 107),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨Z2047,(R Z7568 u28 28),Z2047,Z2047⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1203,Z6054,Z1203,Z1203⟩,Z2264,Z3372⟩,⟨⟨(R u4 Z561 4),(R (R Z5206 u26 26) u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6919,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2493,Z3668⟩,⟨⟨Z779,(R (R Z5380 u26 26) u90 90),Z779,Z779⟩,⟨(R (R Z1763 u102 102) u114 114),Z7204,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R (R Z2741 u54 54) u61 61),Z3868⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4888 u76 76),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1079,(R Z5700 u100 100),Z1079,Z1079⟩,⟨(R u121 Z2119 121),Z7639,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3034 57)⟩,⟨⟨Z387,(R Z5100 u84 84),Z387,Z387⟩,⟨(R Z1234 u84 84),Z6318,(R Z1234 u84 84),(R Z1234 u84 84)⟩,Z2325,Z3424⟩,⟨⟨Z653,(R (R (R Z5316 u26 26) u90 90) u102 102),Z653,Z653⟩,⟨Z1586,(R Z6996 u28 28),Z1586,Z1586⟩,(R u52 Z2576 52),Z3716⟩,⟨⟨Z808,(R (R Z5399 u26 26) u90 90),Z808,Z808⟩,⟨(R u4 Z1822 4),(R Z7253 u28 28),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u126 Z2807 126),(R (R (R Z4268 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4930,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,Z5766,Z1121,Z1121⟩,⟨Z2183,(R Z7755 u28 28),Z2183,Z2183⟩,(R u126 Z3207 126)⟩,⟨⟨Z436,(R Z5156 u84 84),Z436,Z436⟩,⟨Z1375,(R Z6538 u28 28),Z1375,Z1375⟩,Z2401,Z3489⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5346 u26 26) u90 90) u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1638,Z7069,Z1638,Z1638⟩,(R Z2661 u116 116),Z3758⟩,⟨⟨Z864,(R (R Z5448 u100 100) u114 114),Z864,Z864⟩,⟨Z1874,Z7402,Z1874,Z1874⟩,Z2856,(R Z4747 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28701 ok28701)
