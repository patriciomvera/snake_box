import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s27777 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109960223064104) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 954857684640153644) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 8855419045659984740416) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549855972) (lf 8191264170624869285896) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 9740205152083120300038) (lf 918834388870463542) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 97318390292621) (lf 1008911876090232884) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 8412697199984778100822) (lf 14295916691) (lf 14295916691)) (node (lf 2023607) (lf 111060607123476) (lf 2023607) (lf 2023607))) (node (node (lf 1812111379) (lf 1080973870792310856) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 954863182198292534) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691900407449987498056) (lf 1103503964563554326) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3195163) (lf 7453376406470775062560) (lf 3195163) (lf 3195163))) (node (node (lf 10404368998033136959498) (lf 119852807700520) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5570617411) (lf 1026932871938015290) (lf 5570617411) (lf 5570617411)) (node (lf 1843297) (lf 5534653800828964536328) (lf 1843297) (lf 1843297)) (node (lf 3424599) (lf 12349423658) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1204359) (lf 1026915282100977708) (lf 1204359) (lf 1204359)) (node (lf 94569074278532) (lf 8043681230626878980140) (lf 94569074278532) (lf 94569074278532)) (node (lf 50033081294923) (lf 8486457146985404858440) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194343) (lf 6125012663782550487052) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887797105876965343236) (lf 105557411708939) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4228243495) (lf 954875276826345524) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 8855446081551400173658) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577847487) (lf 6494019608349008805910) (lf 16577847487) (lf 16577847487))) (node (node (lf 1243039678052057092) (lf 1035945571099918422) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 7010591510958326464662) (lf 8412616117599299239990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950553) (lf 134702523777060) (lf 16711950553) (lf 16711950553)) (node (lf 3326247) (lf 7010555471708161441828) (lf 3326247) (lf 3326247))) (node (node (lf 120957017686156) (lf 918844280247222312) (lf 120957017686156) (lf 120957017686156)) (node (lf 46734412161093) (lf 1080981565829988410) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 7453160220494521352200) (lf 7181475939) (lf 7181475939)) (node (lf 3457381) (lf 111062486171696) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483134469) (lf 112159514787892) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 8855473077860397006892) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849541) (lf 8855446071655795523656) (lf 121509793849541) (lf 121509793849541)) (node (lf 974899) (lf 7453277316283856453644) (lf 974899) (lf 974899))) (node (node (lf 81605370723245044590002182) (lf 123154362794042) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 1117009263874179124) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215151174) (lf 1103478674856214536) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 7453223280784909303834) (lf 3318163) (lf 3318163))) (node (node (lf 14429708439) (lf 136348770959466) (lf 14429708439) (lf 14429708439)) (node (lf 483373) (lf 8855419040162426601526) (lf 483373) (lf 483373)) (node (lf 999920078253867210) (lf 1103500667370799146) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3506485) (lf 130852890460196) (lf 3506485) (lf 3506485))) (node (node (lf 12819095707) (lf 981902372551442472) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 1117019159478976570) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789637) (lf 7969732104954111623176) (lf 15369789637) (lf 15369789637)) (node (lf 3408241) (lf 1071967774337515594) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1105927) (lf 126450682724363) (lf 1105927) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 109955995090996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 8855464088253328293964) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 6493992585651732906004) (lf 2040053) (lf 2040053))) (node (node (lf 1187857) (lf 981890281211904064) (lf 1187857) (lf 1187857)) (node (lf 1080961229026328720) (lf 123152416636980) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798002144061571222) (lf 1103473178103300116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162383) (lf 130852219371546) (lf 3162383) (lf 3162383))) (node (node (lf 12416360585) (lf 112155286732840) (lf 12416360585) (lf 12416360585)) (node (lf 1581121) (lf 1080969471201902650) (lf 1581121) (lf 1581121)) (node (lf 53332690034775) (lf 16443228222) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342663) (lf 7453340380972290916390) (lf 3342663) (lf 3342663))) (node (node (lf 12953329809) (lf 918828887084269612) (lf 12953329809) (lf 12953329809)) (node (lf 56630687948871) (lf 8412634137495366893632) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911015) (lf 7453277314084833198088) (lf 16040911015) (lf 16040911015)) (node (lf 3473785) (lf 111063962566726) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286731) (lf 119855827861544) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 1026915279751823404) (lf 15235113123) (lf 15235113123)) (node (lf 12101460469257547055112) (lf 8855446067257749012544) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136355549839560) (lf 130851011411976) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 900799099506311300) (lf 981884783385329718) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 96768634470564) (lf 1080969471201902644) (lf 96768634470564) (lf 96768634470564)) (node (lf 14698569923) (lf 8412724221582542372950) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 7453178242589612261398) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 963886874261880839) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 1026920777309962294) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709622509769) (lf 1103500666297057306) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178785) (lf 8781559994178788212768) (lf 3178785) (lf 3178785))) (node (node (lf 981871590588432522) (lf 7114014760) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13356277955) (lf 963886874261880890) (lf 13356277955) (lf 13356277955)) (node (lf 193520556769312) (lf 7453115184498247565320) (lf 193520556769312) (lf 193520556769312)) (node (lf 3359067) (lf 108863060230186) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335435) (lf 3892740103) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 7896161321232462676012) (lf 1368103) (lf 1368103)) (node (lf 113813212455107) (lf 8043744296414825070664) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040911055) (lf 8781343810401557757964) (lf 16040911055) (lf 16040911055))) (node (node (lf 11611021453) (lf 109960491499578) (lf 11611021453) (lf 11611021453)) (node (lf 11879702695) (lf 1026932871938015284) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406084) (lf 8855473103149164445786) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16510730430) (lf 96767089967126) (lf 16510730430) (lf 16510730430))) (node (node (lf 1745045) (lf 1117012563684425818) (lf 1745045) (lf 1745045)) (node (lf 9076653869361651826838) (lf 7896161326730020814902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 16443015204) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162411) (lf 891813892295540772) (lf 3162411) (lf 3162411))) (node (node (lf 4228128799) (lf 109958276907048) (lf 4228128799) (lf 4228128799)) (node (lf 46734412128261) (lf 1035947767908483130) (lf 46734412128261) (lf 46734412128261)) (node (lf 15504023779) (lf 6051252706886319079432) (lf 15504023779) (lf 15504023779)) (node (lf 3408231) (lf 909831590682116158) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630814725) (lf 117656804573236) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 900819985864507444) (lf 26940786663461) (lf 26940786663461)) (node (lf 120960038027460) (lf 9150611991234194735176) (lf 120960038027460) (lf 120960038027460)) (node (lf 1666396739890462770) (lf 7453340366678639755276) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433745) (lf 125353654517818) (lf 1433745) (lf 1433745)) (node (lf 91880723694654925561987088) (lf 1035945568885194804) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311441748167) (lf 16442785800) (lf 119311441748167) (lf 119311441748167)) (node (lf 3514795) (lf 93468823470106) (lf 3514795) (lf 3514795))) (node (node (lf 10134659209) (lf 864785690750451752) (lf 10134659209) (lf 10134659209)) (node (lf 1564735) (lf 1026920777712959542) (lf 1564735) (lf 1564735)) (node (lf 999919527894007962) (lf 1103489672657010736) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424567) (lf 93469628776486) (lf 3424567) (lf 3424567))) (node (node (lf 14966841503) (lf 1026940568519524392) (lf 14966841503) (lf 14966841503)) (node (lf 8412634141899923931268) (lf 7822320312737077985344) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099004218327990436) (lf 7231871349203642138632) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3506545) (lf 999917876880851032) (lf 3506545) (lf 3506545)))) (node (node (node (lf 581639) (lf 7113965579) (lf 581639) (lf 581639)) (node (lf 95669055742090) (lf 119852807700532) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040714439) (lf 8855401042256591503444) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 7305658332095684329492) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731785) (lf 1035933476472012864) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 125351439925300) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 1103489670777962516) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 90170691190816) (lf 3293455) (lf 3293455))) (node (node (lf 14563942537) (lf 123151745187880) (lf 14563942537) (lf 14563942537)) (node (lf 106115691389089) (lf 963880277192015930) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025195727) (lf 1103500669115629636) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162443) (lf 107763280150566) (lf 3162443) (lf 3162443))) (node (node (lf 15100813457) (lf 1008900880973856812) (lf 15100813457) (lf 15100813457)) (node (lf 118210990497987) (lf 8412670166292385923136) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076870067985174806694) (lf 891813890416492552) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3219847) (lf 122059347443786) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548899) (lf 126452897726504) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 1116987273641410604) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502125705) (lf 8043699260418551283784) (lf 119310502125705) (lf 119310502125705)) (node (lf 1630363545429098538) (lf 81373255860236) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 614411) (lf 1026920779927552054) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 963880277192015924) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 1026938369899003990) (lf 48933972369429) (lf 48933972369429)) (node (lf 25233924184) (lf 6493992586751244533782) (lf 25233924184) (lf 25233924184))) (node (node (lf 14161207443) (lf 1008922873824018516) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091763) (lf 1116992771199549494) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711885015) (lf 1103489671583268896) (lf 16711885015) (lf 16711885015)) (node (lf 3359011) (lf 7453232293481722200100) (lf 3359011) (lf 3359011))) (node (node (lf 14832328845) (lf 918839882200645672) (lf 14832328845) (lf 14832328845)) (node (lf 13624729795) (lf 116555346772026) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961569) (lf 6124985639985762959368) (lf 123709890961569) (lf 123709890961569)) (node (lf 3318163) (lf 891813893100847152) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 105562176487476) (lf 1597603) (lf 1597603)) (node (lf 56628003266595) (lf 8412679162496524402732) (lf 56628003266595) (lf 56628003266595)) (node (lf 981897982156300426) (lf 9150548940839411433544) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 24696987758) (lf 828752500785184780) (lf 24696987758) (lf 24696987758))) (node (node (lf 112711552835717) (lf 116557561364538) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226795) (lf 1117004865827602484) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834291348) (lf 9150666047623862812768) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3187075) (lf 7453340372176197894166) (lf 3187075) (lf 3187075))) (node (node (lf 10256632915856606773254) (lf 1117015861950873696) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622839) (lf 8043744286519220420662) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287405265141786) (lf 134702523793446) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309867) (lf 7305766427282834440228) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 1008918473160097832) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 1026943867054456890) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 7010483398720960593928) (lf 15504007331) (lf 15504007331)) (node (lf 3359083) (lf 13154844740) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221568645) (lf 119852807651339) (lf 13221568645) (lf 13221568645)) (node (lf 1333091880732508196) (lf 981884780365135924) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 120960037978252) (lf 954875278302806092) (lf 120960037978252) (lf 120960037978252)) (node (lf 2007219) (lf 111060070252556) (lf 2007219) (lf 2007219))) (node (node (lf 1695883) (lf 7114014731) (lf 1695883) (lf 1695883)) (node (lf 132503030849709) (lf 1008926169741606964) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804250415303) (lf 1103472078054785036) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227913) (lf 909828290133966874) (lf 3227913) (lf 3227913))) (node (node (lf 12416458903) (lf 981879282806915112) (lf 12416458903) (lf 12416458903)) (node (lf 11732412989545260630046) (lf 918839882200645690) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1810651) (lf 134703329247300) (lf 1810651) (lf 1810651)) (node (lf 3350935) (lf 96768163708966) (lf 3350935) (lf 3350935))) (node (node (lf 1319071) (lf 1117015860944044072) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 8412616123096857378880) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 7969741112153366380552) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473779) (lf 111063425695806) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1630343) (lf 136348502523956) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 7114014772) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 8412724220483030745172) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 7453277320681902964756) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715085) (lf 954873081225707592) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 1080990361923141684) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348809) (lf 1103469879702585366) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227925) (lf 91270202834976) (lf 3227925) (lf 3227925))) (node (node (lf 972865490509791368) (lf 136347495333928) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115624272048) (lf 1035937872303685690) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101321375) (lf 1103500669249847366) (lf 15101321375) (lf 15101321375)) (node (lf 3490125) (lf 111061815083046) (lf 3490125) (lf 3490125))) (node (node (lf 2617548835) (lf 1080958476085526572) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 9150539929242110165056) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712081639) (lf 1071957875511640072) (lf 16712081639) (lf 16712081639)) (lf 9060122635)))) (node (node (node (node (lf 1204357) (lf 136348770959400) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 8412580083304722071596) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490495625) (lf 7896161336625625464904) (lf 13490495625) (lf 13490495625)) (node (lf 62129856897103) (lf 6493929530858903093260) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1663115) (lf 1080963975456096310) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 1035937872303685684) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522515988) (lf 1117010363385987158) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1121531563521802424) (lf 90170020102166) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1220629) (lf 981902375571374166) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 8855301946572114755638) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368585) (lf 1103500666699710496) (lf 14564368585) (lf 14564368585)) (node (lf 3211559) (lf 828755800930730020) (lf 3211559) (lf 3211559))) (node (node (lf 87971266199692) (lf 1008911876090232872) (lf 87971266199692) (lf 87971266199692)) (node (lf 15235375299) (lf 1008923970718318650) (lf 15235375299) (lf 15235375299)) (node (lf 123709958062240) (lf 81372987424776) (lf 123709958062240) (lf 123709958062240)) (node (lf 3514795) (lf 7453340386469849055280) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 109955995041803) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 981879283881033772) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 42336231399437) (lf 981894677043822664) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194289) (lf 91268860657676) (lf 16175194289) (lf 16175194289))) (node (node (lf 385041) (lf 119852807700487) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 1026937269984591924) (lf 16040583343) (lf 16040583343)) (node (lf 48934106488855) (lf 1103464381204840456) (lf 48934106488855) (lf 48934106488855)) (node (lf 3252619) (lf 7969903249436533407766) (lf 3252619) (lf 3252619))) (node (node (lf 84023517546408279781031942) (lf 1080990363466727526) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959775259) (lf 9150548930943806783542) (lf 3959775259) (lf 3959775259)) (node (lf 122610245066955) (lf 1103500667102363686) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309873) (lf 108862657576996) (lf 3309873) (lf 3309873))) (node (node (lf 10805829783) (lf 981901273039798312) (lf 10805829783) (lf 10805829783)) (node (lf 125908377215173) (lf 1117015860944044090) (lf 125908377215173) (lf 125908377215173)) (node (lf 195719848542244) (lf 828752500516749320) (lf 195719848542244) (lf 195719848542244)) (node (lf 3244399) (lf 1071965575314260038) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074183301) (lf 125353386082356) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 100062672109620) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 9150548943038434689100) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 7453178241490100633620) (lf 1859795) (lf 1859795))) (node (node (lf 1433759) (lf 900825487650652224) (lf 1433759) (lf 1433759)) (node (lf 132503030833297) (lf 1080983764853276724) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653068487) (lf 1103464382010146836) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195149) (lf 108861986488346) (lf 3195149) (lf 3195149))) (node (node (lf 14564139159) (lf 100059182432296) (lf 14564139159) (lf 14564139159)) (node (lf 12953575583) (lf 1008911876090232890) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 134704671424600) (lf 14832804045) (lf 14832804045)) (node (lf 3162439) (lf 909828290939273254) (lf 3162439) (lf 3162439))) (node (node (lf 15100813471) (lf 819749693805723692) (lf 15100813471) (lf 15100813471)) (node (lf 56630151028807) (lf 7822338327135587500096) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400242012120989734) (lf 7453250292487068925960) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3375481) (lf 111063828348996) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9740061023700435124228) (lf 100059450884107) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3020251149) (lf 918839882200645684) (lf 3020251149) (lf 3020251149)) (node (lf 6107619411) (lf 8855464092651374805076) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 7453340371076686266388) (lf 16712130775) (lf 16712130775))) (node (node (lf 11879587985) (lf 1008916276754251848) (lf 11879587985) (lf 11879587985)) (node (lf 3557072917) (lf 1117024657037197364) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769429) (lf 1103490770423824406) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 12349341728) (lf 3277079) (lf 3277079))) (node (node (lf 972878685320413320) (lf 109955995090984) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1597507) (lf 954875276826345530) (lf 1597507) (lf 1597507)) (node (lf 14967070879) (lf 1103503968053215306) (lf 14967070879) (lf 14967070879)) (node (lf 3473749) (lf 828759099868315690) (lf 3473749) (lf 3473749))) (node (node (lf 11208532131) (lf 8412535047308448284716) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489772093574) (lf 9150548936441364922432) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175112393) (lf 7453376393276635529224) (lf 16175112393) (lf 16175112393)) (lf 9060171816))))) (node (node (node (node (node (lf 286725) (lf 112159246352424) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 963864884029112364) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 8412724209487914467392) (lf 48933166964745) (lf 48933166964745)) (node (lf 131956832239816) (lf 8781559980984648679432) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 9731907717) (lf 954863185621057590) (lf 9731907717) (lf 9731907717)) (node (lf 95119232770189) (lf 1026926274868150324) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698602707) (lf 8486484176279750525014) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 118757188632596) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812127763) (lf 981896878281670732) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 963870381587251254) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441764553) (lf 1103469879971020826) (lf 119311441764553) (lf 119311441764553)) (node (lf 3244315) (lf 108862389141536) (lf 3244315) (lf 3244315))) (node (node (lf 10404369013426501148682) (lf 123151745237032) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 6644359235) (lf 112157300195386) (lf 6644359235) (lf 6644359235)) (node (lf 53332690018337) (lf 5682227753418909384712) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490135) (lf 972878685991010346) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335431) (lf 100064618266676) (lf 1335431) (lf 1335431)) (node (lf 125355869642914) (lf 900814490588217388) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979623499) (lf 954873079279550536) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192058031) (lf 6272586616372495335436) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 81000834017446539126980612) (lf 105562444922938) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 963882476215304244) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237829) (lf 8486529214475047567450) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577716415) (lf 7453250300183650320406) (lf 16577716415) (lf 16577716415))) (node (node (lf 1220755) (lf 1080981567373705302) (lf 1220755) (lf 1220755)) (node (lf 9076653869361651925158) (lf 900819988146356278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885001) (lf 1103486373316771876) (lf 16711885001) (lf 16711885001)) (node (lf 3408169) (lf 7305703376888051138596) (lf 3408169) (lf 3408169))) (node (node (lf 1302559) (lf 954873077803057192) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 1117010363385823290) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 82472499068936) (lf 7181492323) (lf 7181492323)) (node (lf 3506533) (lf 118759067680816) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630618117) (lf 116557292929076) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 1116987273641803820) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 9150593976835685220424) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 96766418878476) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 123154631229498) (lf 1187979) (lf 1187979)) (node (lf 35737416572945) (lf 981902372551442484) (lf 35737416572945) (lf 35737416572945)) (node (lf 103367511432038939215151126) (lf 134702523547656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3350935) (lf 7453232287984164061210) (lf 3350935) (lf 3350935))) (node (node (lf 14429905047) (lf 94561490010152) (lf 14429905047) (lf 14429905047)) (node (lf 532533) (lf 8412724203990356328502) (lf 532533) (lf 532533)) (node (lf 999920078253867162) (lf 1103512761998884906) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522869) (lf 828755801064947750) (lf 3522869) (lf 3522869))) (node (node (lf 14966579355) (lf 1008923970718318632) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 136347495776314) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789605) (lf 6494001586253917896712) (lf 15369789605) (lf 15369789605)) (node (lf 3441009) (lf 14497022040) (lf 3441009) (lf 3441009)))) (node (node (node (lf 73735) (lf 126453166161972) (lf 73735) (lf 73735)) (node (lf 96218878664867) (lf 112155286782004) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966972619) (lf 8265105231896812109908) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 7453223277486374420500) (lf 2007269) (lf 2007269))) (node (node (lf 1140957193) (lf 1008911878707740736) (lf 1140957193) (lf 1140957193)) (node (lf 1080969475564880016) (lf 1080987063388209204) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9076770979996205891734) (lf 1103475377126588436) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211535) (lf 6125057710773940551712) (lf 3211535) (lf 3211535))) (node (node (lf 14563844233) (lf 116553870114856) (lf 14563844233) (lf 14563844233)) (node (lf 35738356162593) (lf 1116998268757737530) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034767) (lf 1103500668712976446) (lf 53332690034767) (lf 53332690034767)) (node (lf 3408201) (lf 104464745218086) (lf 3408201) (lf 3408201))) (node (node (lf 15100813457) (lf 954857684640104492) (lf 15100813457) (lf 15100813457)) (node (lf 98530627489893313900199942) (lf 7896161332227578953792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781959) (lf 96766150443016) (lf 16577781959) (lf 16577781959)) (node (lf 3506553) (lf 118760544075846) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548875) (lf 119856096297000) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 1035922479140782124) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477229061188648968) (lf 9150593972437638709312) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 61030076801067) (lf 5534689831825006821388) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 106507) (lf 981884783653765174) (lf 106507) (lf 106507)) (node (lf 96768634470540) (lf 1116998268757737524) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698569875) (lf 8855446079352376918102) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161176) (lf 8781343815899115896854) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161191059) (lf 963886877550231636) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 1035927976698921014) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930391) (lf 1103472079396962336) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211553) (lf 828753601907441700) (lf 3211553) (lf 3211553))) (node (node (lf 10805797005) (lf 131948912001064) (lf 10805797005) (lf 10805797005)) (node (lf 13624713411) (lf 981901273039798330) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212121) (lf 76974940848136) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391835) (lf 111062083518506) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597579) (lf 9060171828) (lf 1597579) (lf 1597579)) (node (lf 30239321546787) (lf 8265096202707324796972) (lf 30239321546787) (lf 30239321546787)) (node (lf 120410416455883) (lf 8265105225299742343240) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911023) (lf 7231844329804901122060) (lf 16040911023) (lf 16040911023))) (node (node (lf 13758505101) (lf 112155286781963) (lf 13758505101) (lf 13758505101)) (node (lf 12819243183) (lf 1035940071326974004) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834406036) (lf 9150612004428334268512) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16510599358) (lf 8781442895090918227990) (lf 16510599358) (lf 16510599358))) (node (node (lf 14295408773) (lf 1026943869403299936) (lf 14295408773) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 8043735279319965663286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275530) (lf 1103500666968145956) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195179) (lf 909828290805055524) (lf 3195179) (lf 3195179))) (node (node (lf 6375612447) (lf 1117002666804314152) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021381) (lf 119853881704506) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789635) (lf 6125039683181291503624) (lf 15369789635) (lf 15369789635)) (node (lf 3424615) (lf 12752191550) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9463472261) (lf 117653515960331) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 918834384642424884) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713499443340) (lf 1035937872572366920) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023669) (lf 7453367388276404027404) (lf 2023669) (lf 2023669))) (node (node (lf 1695889) (lf 126452897726522) (lf 1695889) (lf 1695889)) (node (lf 91882494582086001678942224) (lf 117654858416180) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881991) (lf 1103500665089097736) (lf 122610110881991) (lf 122610110881991)) (node (lf 3547567) (lf 7453277323980437848090) (lf 3547567) (lf 3547567))) (node (node (lf 12416376981) (lf 918828887084204072) (lf 12416376981) (lf 12416376981)) (node (lf 35738356244535) (lf 8855464076158700388406) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305051) (lf 16443113520) (lf 15101305051) (lf 15101305051)) (node (lf 3522871) (lf 828759099599880230) (lf 3522871) (lf 3522871))) (node (node (lf 1318945) (lf 119853881704488) (lf 1318945) (lf 1318945)) (node (lf 8412670170696942895236) (lf 7896107289032050409536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 7305658325498614562824) (lf 1892455) (lf 1892455)) (node (lf 3359091) (lf 107764890763326) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122439) (lf 9329000500) (lf 1122439) (lf 1122439)) (node (lf 94569476931722) (lf 123151745237044) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040845519) (lf 9150548947436481200212) (lf 16040845519) (lf 16040845519)) (node (lf 8121147479) (lf 91269397528596) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473609) (lf 1080969472745799744) (lf 3288473609) (lf 3288473609)) (node (lf 3959857203) (lf 1080989262411497524) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 1103490770289606676) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326223) (lf 6494001599448057430048) (lf 3326223) (lf 3326223))) (node (node (lf 14564139169) (lf 126450682724392) (lf 14564139169) (lf 14564139169)) (node (lf 106115691323553) (lf 981894675969933370) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321435) (lf 1103503967650562116) (lf 15101321435) (lf 15101321435)) (node (lf 3293515) (lf 7969876236634862157862) (lf 3293515) (lf 3293515))) (node (node (lf 15101075617) (lf 1026915279751774252) (lf 15101075617) (lf 15101075617)) (node (lf 118211393167559) (lf 8486457142587358347328) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175128805) (lf 909828288926007304) (lf 16175128805) (lf 16175128805)) (node (lf 3416479) (lf 130855440597066) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060565032) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 7896071249239915102252) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490512009) (lf 918844282260521032) (lf 13490512009) (lf 13490512009)) (node (lf 1630361895557480490) (lf 6051207673089068548108) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1155211) (lf 1035927978913873974) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 981894675969933364) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 8855464093750886432854) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130777) (lf 7231862349700968775702) (lf 16712130777) (lf 16712130777))) (node (node (lf 12013756563) (lf 1035944471588290644) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 7527136373262611120182) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930389) (lf 1103490771094913056) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195173) (lf 91270471270436) (lf 3195173) (lf 3195173))) (node (node (lf 10805747853) (lf 954868679756480552) (lf 10805747853) (lf 10805747853)) (node (lf 14161600707) (lf 1080980466318344250) (lf 14161600707) (lf 14161600707)) (node (lf 123709958095064) (lf 6272559592575707807752) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408225) (lf 909828291610361904) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7158066364012550996100) (lf 105557411659787) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540137507) (lf 8855401020266358947884) (lf 56628540137507) (lf 56628540137507)) (node (lf 981896882577490058) (lf 8265123239698251857992) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 202317723713584) (lf 7453223273088327909388) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 13758734477) (lf 117656804573242) (lf 13758734477) (lf 13758734477)) (node (lf 16040452267) (lf 963886874261880884) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 1080989262411546724) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 107762206408726) (lf 3195139) (lf 3195139))) (node (node (lf 10256777031044682629126) (lf 1117015860944044043) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711688377) (lf 8265105215404137693238) (lf 16711688377) (lf 16711688377)) (node (lf 122610379350227) (lf 1103486373450989606) (lf 122610379350227) (lf 122610379350227)) (node (lf 3326251) (lf 104464611000356) (lf 3326251) (lf 3326251))) (node (node (lf 4228112407) (lf 1026932871938015272) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 1035951066443415610) (lf 125908377182403) (lf 125908377182403)) (node (lf 1035953273856082082) (lf 7305631303900850290696) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391851) (lf 1071964475802632260) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000375941) (lf 119856096297012) (lf 10000375941) (lf 10000375941)) (node (lf 1333088032240467976) (lf 1008906378532012084) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1695823) (lf 8855392030659290234956) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 118756651761676) (lf 2023651) (lf 2023651))) (node (node (lf 1302663) (lf 136348502523962) (lf 1302663) (lf 1302663)) (node (lf 132504104607919) (lf 1026940568519524404) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976631495) (lf 1103489670241091596) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260681) (lf 12349292570) (lf 3260681) (lf 3260681))) (node (node (lf 14563942551) (lf 1008900880973791272) (lf 14563942551) (lf 14563942551)) (node (lf 106115691372703) (lf 954868679756480570) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305045) (lf 134703463465030) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 7969786164642314584102) (lf 3547567) (lf 3547567))) (node (node (lf 12953329823) (lf 1080989262411497512) (lf 12953329823) (lf 12953329823)) (node (lf 43435608825923) (lf 8486403099391829803072) (lf 43435608825923) (lf 43435608825923)) (node (lf 13208400242012121219142) (lf 8191102041038283653128) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3506547) (lf 7969903271426765963326) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1122313) (lf 136347495333899) (lf 1122313) (lf 1122313)) (node (lf 3288703019) (lf 131948912001076) (lf 3288703019) (lf 3288703019)) (node (lf 6107603027) (lf 8486511196778003169364) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 96766955749396) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456909) (lf 954873081494143048) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 1117019159478976564) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 1103472078725873686) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162391) (lf 7453250305681208459296) (lf 3162391) (lf 3162391))) (node (node (lf 972878685320429716) (lf 963870381587218472) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115624272032) (lf 109958276907066) (lf 106115624272032) (lf 106115624272032)) (node (lf 122610245099727) (lf 1103503967784779846) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375445) (lf 118758396592166) (lf 3375445) (lf 3375445))) (node (node (lf 2885984291) (lf 1116987273641361452) (lf 2885984291) (lf 2885984291)) (node (lf 7896134315035445444742) (lf 8043744292016778559552) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175128777) (lf 7453340364479616499720) (lf 16175128777) (lf 16175128777)) (lf 9060122664)))) (node (node (node (node (lf 1335429) (lf 94567060111404) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 8486367059599694495788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270217) (lf 8043735289215570313288) (lf 14564270217) (lf 14564270217)) (node (lf 110620845065368920025317422) (lf 7010438364923710062604) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1155085) (lf 1116992772475125814) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 109958276907060) (lf 3154468903) (lf 3154468903)) (node (lf 12544182333624451366932) (lf 9150666042126304673878) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007261) (lf 6494001593950499291158) (lf 2007261) (lf 2007261))) (node (node (lf 46732801122323) (lf 1008923973335646294) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802102669479) (lf 7822320307239519846454) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885013) (lf 1103503965234642976) (lf 16711885013) (lf 16711885013)) (node (lf 3227943) (lf 7010528450110397169700) (lf 3227943) (lf 3227943))) (node (node (lf 120957017735316) (lf 1026926274868150312) (lf 120957017735316) (lf 120957017735316)) (node (lf 8338874188302428700867) (lf 1026938369496236090) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709823844512) (lf 8781316786604770230280) (lf 123709823844512) (lf 123709823844512)) (node (lf 3375461) (lf 107763951239216) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483101701) (lf 109960491499572) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 8412724198492798189612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 182524098199620) (lf 9150566955237920948296) (lf 182524098199620) (lf 182524098199620)) (node (lf 16175186096) (lf 828755799320117260) (lf 16175186096) (lf 16175186096))) (node (node (lf 385055) (lf 119855827861562) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 1035944469373550644) (lf 1450033) (lf 1450033)) (node (lf 52232641470535) (lf 1103469878763061256) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260675) (lf 118757322850326) (lf 3260675) (lf 3260675))) (node (node (lf 10671546515) (lf 1080990363735162982) (lf 10671546515) (lf 10671546515)) (node (lf 34638576050203) (lf 8265123229802647207990) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 1103478677137915946) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375413) (lf 111061680865316) (lf 3375413) (lf 3375413))) (node (node (lf 12819112095) (lf 1008922871206674472) (lf 12819112095) (lf 12819112095)) (node (lf 125907571875973) (lf 125351439925306) (lf 125907571875973) (lf 125907571875973)) (node (lf 1603336999258325028) (lf 7305649318299359805448) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3285391) (lf 13557497930) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 125351036878859) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 1080963973643681844) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 8486484170782192386124) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 7453205263087864905748) (lf 1859763) (lf 1859763))) (node (node (lf 1695903) (lf 954868683447631936) (lf 1695903) (lf 1695903)) (node (lf 132504104607889) (lf 1117012562409111604) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976533143) (lf 1103466581033435156) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244301) (lf 111061009776666) (lf 3244301) (lf 3244301))) (node (node (lf 10805747849) (lf 3892740136) (lf 10805747849) (lf 10805747849)) (node (lf 12819292335) (lf 1026926274868150330) (lf 12819292335) (lf 12819292335)) (node (lf 1810645) (lf 134705074077790) (lf 1810645) (lf 1810645)) (node (lf 3227975) (lf 12349390886) (lf 3227975) (lf 3227975))) (node (node (lf 1319057) (lf 94561892728876) (lf 1319057) (lf 1319057)) (node (lf 56630687899719) (lf 7896125303430559924288) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007367) (lf 93467615510536) (lf 15504007367) (lf 15504007367)) (node (lf 3408249) (lf 118760409858116) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9740205138888510980100) (lf 100064886734902) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288703013) (lf 954868679756480564) (lf 3288703013) (lf 3288703013)) (node (lf 14430150867) (lf 9150611997831264501844) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 104463537258516) (lf 16712130743) (lf 16712130743))) (node (node (lf 792721505079361672) (lf 1026930675263766600) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1387137825643986964) (lf 864791188308705334) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426865737) (lf 1103492969447112726) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293463) (lf 7453340377673756033056) (lf 3293463) (lf 3293463))) (node (node (lf 1269787) (lf 112155286781992) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 963882476215304250) (lf 4765294659) (lf 4765294659)) (node (lf 14967038159) (lf 16443441240) (lf 14967038159) (lf 14967038159)) (node (lf 3490133) (lf 7453277332776530870314) (lf 3490133) (lf 3490133))) (node (node (lf 11476967587) (lf 864785690750566444) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489704943750) (lf 8265123235300205346880) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16711983305) (lf 108860778528776) (lf 16711983305) (lf 16711983305)) (lf 105557411561479))))) (node (node (node (node (node (lf 548869) (lf 116557292929064) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 981879282807029804) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 8486511185782886891584) (lf 48933166948361) (lf 48933166948361)) (node (lf 136354878750920) (lf 118756383326216) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 13490004101) (lf 954863185889493046) (lf 13490004101) (lf 13490004101)) (node (lf 97318390243469) (lf 1035933474257109044) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 8855419057754612645974) (lf 14430134467) (lf 14430134467)) (node (lf 16577781943) (lf 122055723565076) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 1080976069815566412) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 981884780365168694) (lf 65424633159703) (lf 65424633159703)) (node (lf 136903762043093) (lf 1103489671180615706) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277083) (lf 111061412429856) (lf 3277083) (lf 3277083))) (node (node (lf 14698143899) (lf 125351036928040) (lf 14698143899) (lf 14698143899)) (node (lf 5570650179) (lf 1080976068271767610) (lf 5570650179) (lf 5570650179)) (node (lf 193520556818520) (lf 5903588682303826657288) (lf 193520556818520) (lf 193520556818520)) (node (lf 3178841) (lf 7453340383171314171946) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597575) (lf 100059182432267) (lf 1597575) (lf 1597575)) (node (lf 125355399856260) (lf 8412634126500250615852) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 8855392028460266979400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194319) (lf 6493947545257412608012) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887797121270128132100) (lf 109960223064122) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7449600047) (lf 981896874993221684) (lf 7449600047) (lf 7449600047)) (node (lf 119311307415701) (lf 8855464095949909688410) (lf 119311307415701) (lf 119311307415701)) (node (lf 16040845503) (lf 93468555034646) (lf 16040845503) (lf 16040845503))) (node (node (lf 14295408787) (lf 1117010364392734806) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 9150485880549023481910) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9150593986187843240136) (lf 1103489671851704356) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3457321) (lf 96768029491236) (lf 3457321) (lf 3457321))) (node (node (lf 2214846491) (lf 981894675969933352) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 1008926169741606970) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913024067) (lf 7453178234893030866952) (lf 6913024067) (lf 6913024067)) (node (lf 3539301) (lf 122057602613296) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2483200005) (lf 116553870114827) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981061849222) (lf 100059450884148) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849485) (lf 8486529204579442917448) (lf 121509793849485) (lf 121509793849485)) (node (lf 811059) (lf 909828289194442764) (lf 811059) (lf 811059))) (node (node (lf 1187975) (lf 125353386082362) (lf 1187975) (lf 1187975)) (node (lf 62126769446953) (lf 1008923970718318644) (lf 62126769446953) (lf 62126769446953)) (node (lf 103367511405016791359471638) (lf 1103489669972656136) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3449251) (lf 91269800181786) (lf 3449251) (lf 3449251))) (node (node (lf 7896026205551422750854) (lf 819749693805658152) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 532525) (lf 1008906379203444790) (lf 532525) (lf 532525)) (node (lf 999920078253801626) (lf 134702523875376) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3359031) (lf 7231889380094826070054) (lf 3359031) (lf 3359031))) (node (node (lf 12819095703) (lf 1117010363385823272) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172896167502018) (lf 1117024657037197370) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 125909316706469) (lf 828753600028393480) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457393) (lf 14899675230) (lf 3457393) (lf 3457393)))) (node (node (node (lf 188423) (lf 7113965575) (lf 188423) (lf 188423)) (node (lf 783720904639398026) (lf 116553870164020) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 8412679184486756958292) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 90169885884436) (lf 2007253) (lf 2007253))) (node (node (lf 2214731789) (lf 1008911878976176192) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564863632) (lf 1117015860944044084) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9076798002144061472918) (lf 134702523645972) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244303) (lf 6493992592248802672672) (lf 3244303) (lf 3244303))) (node (node (lf 14564139157) (lf 117653515960360) (lf 14564139157) (lf 14564139157)) (node (lf 4362477601) (lf 918844280247222330) (lf 4362477601) (lf 4362477601)) (node (lf 53332690001999) (lf 1103490773510832196) (lf 53332690001999) (lf 53332690001999)) (node (lf 3457353) (lf 7305793449980110340134) (lf 3457353) (lf 3457353))) (node (node (lf 15101075617) (lf 963864884029063212) (lf 15101075617) (lf 15101075617)) (node (lf 98531217785703672605851654) (lf 8043735284817523802176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 7969786148149640167432) (lf 15503777959) (lf 15503777959)) (node (lf 3539321) (lf 122059079008326) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286739) (lf 123154362794024) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 94565114003500) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 8855464081656258527296) (lf 13490512069) (lf 13490512069)) (node (lf 61030076604459) (lf 5682263784414951669772) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 221195) (lf 1008906381149601846) (lf 221195) (lf 221195)) (node (lf 95119165653132) (lf 918844280247222324) (lf 95119165653132) (lf 95119165653132)) (node (lf 8043744303020015894674) (lf 9150593984532266614870) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 25233924214) (lf 7453205264187376533526) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403111059) (lf 963886874261880843) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 100062672142390) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272279) (lf 134702523744288) (lf 15101272279) (lf 15101272279)) (node (lf 3244321) (lf 7231871364596804927524) (lf 3244321) (lf 3244321))) (node (node (lf 10403094669) (lf 136347495383080) (lf 10403094669) (lf 10403094669)) (node (lf 14161584323) (lf 1008922871206674490) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212065) (lf 5903624711100845686792) (lf 123710025212065) (lf 123710025212065)) (node (lf 3440987) (lf 7969903260431649685546) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335443) (lf 3892740107) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 8486457131592242069548) (lf 56628540153895) (lf 56628540153895)) (node (lf 8043708269824413548682) (lf 8412679177889687191624) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080995317645164718) (lf 7453205258689818394636) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112711552868493) (lf 116557292929082) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 112157300195380) (lf 16040468655) (lf 16040468655)) (node (lf 9002984002601856041108) (lf 8855473106447699329120) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 15973728446) (lf 909828289865531414) (lf 15973728446) (lf 15973728446))) (node (node (lf 1237015) (lf 1035951068658057312) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 8265096208204882935862) (lf 12953526455) (lf 12953526455)) (node (lf 1558297154224275482) (lf 1103503965503078436) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244331) (lf 12349374500) (lf 3244331) (lf 3244331))) (node (node (lf 2080595991) (lf 954875276826345512) (lf 2080595991) (lf 2080595991)) (node (lf 97926681079912863791333380) (lf 1080983764853276730) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789603) (lf 6272613635771236352008) (lf 15369789603) (lf 15369789603)) (node (lf 3457383) (lf 972881985465417790) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10000343173) (lf 119852807651335) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663433) (lf 954863182198259764) (lf 26940786663433) (lf 26940786663433)) (node (lf 120960038027404) (lf 1117002666804592712) (lf 120960038027404) (lf 120960038027404)) (node (lf 2007267) (lf 7453376395475658784780) (lf 2007267) (lf 2007267))) (node (node (lf 1302667) (lf 126450682773515) (lf 1302667) (lf 1302667)) (node (lf 91882494649641645491159056) (lf 1080981565829988404) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804653084887) (lf 1103503963624030216) (lf 135804653084887) (lf 135804653084887)) (node (lf 3178761) (lf 96767358402586) (lf 3178761) (lf 3178761))) (node (node (lf 14563860629) (lf 954857684640038952) (lf 14563860629) (lf 14563860629)) (node (lf 96111964126363120197550110) (lf 9150620988537844842550) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853205) (lf 1103500667773452336) (lf 14832853205) (lf 14832853205)) (node (lf 3211583) (lf 7305703377987562766374) (lf 3211583) (lf 3211583))) (node (node (lf 1297071879269629968) (lf 1117012562409111592) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 8412670172895966150788) (lf 8043681241621995257920) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808365639) (lf 7453232278088559411208) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391859) (lf 7453376422963449479230) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1237127) (lf 131950455947316) (lf 1237127) (lf 1237127)) (node (lf 95668988559498) (lf 125351036928052) (lf 95668988559498) (lf 95668988559498)) (node (lf 1071978770998051014) (lf 8412697198885266473044) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147447) (lf 7453250299084138692628) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288604689) (lf 1116998270033264704) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 1117018059967332404) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603593) (lf 16442884116) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178773) (lf 7305658338692754096160) (lf 3178773) (lf 3178773))) (node (node (lf 14564139145) (lf 7113965608) (lf 14564139145) (lf 14564139145)) (node (lf 106115288670369) (lf 1008916274136809530) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321431) (lf 1103512763743715396) (lf 15101321431) (lf 15101321431)) (node (lf 3391821) (lf 108862791794726) (lf 3391821) (lf 3391821))) (node (node (lf 123708011454609) (lf 1035922479140732972) (lf 123708011454609) (lf 123708011454609)) (node (lf 127008023060679) (lf 954868681233039424) (lf 127008023060679) (lf 127008023060679)) (node (lf 16711999717) (lf 12349145096) (lf 16711999717) (lf 16711999717)) (node (lf 3383707) (lf 122060286967896) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 131950724382760) (lf 1106053) (lf 1106053)) (node (lf 55528894308389) (lf 8043645201829859950636) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270277) (lf 8855355999663247949896) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 6124994649384040972300) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 1035927979182309430) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 1008916274136809524) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 9150611998930776129622) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130745) (lf 7305649325995941199894) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161240211) (lf 1080980467862077524) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 8043645207327418089526) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272277) (lf 1103492970118201376) (lf 15101272277) (lf 15101272277)) (node (lf 3227941) (lf 7969741127546529169444) (lf 3227941) (lf 3227941))) (node (node (lf 14832377997) (lf 963875879145439272) (lf 14832377997) (lf 14832377997)) (node (lf 15235342531) (lf 1117009263874179130) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976714764448) (lf 6493920521460625080328) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440993) (lf 12349472816) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1089541) (lf 105562444922932) (lf 1089541) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 8265123224305089069100) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981897982089117834) (lf 8412697192288196706376) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 202317723713584) (lf 90169349013516) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7527046280383705464964) (lf 117653516009483) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 981901273039798324) (lf 12819226791) (lf 12819226791)) (node (lf 52232775721031) (lf 9150666049822886068324) (lf 52232775721031) (lf 52232775721031)) (node (lf 3219847) (lf 108861718052886) (lf 3219847) (lf 3219847))) (node (node (lf 10256777044238822162438) (lf 1035953267681312868) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136352328261814) (lf 8412679167994082541622) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610379350219) (lf 1103489671985922086) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178801) (lf 107763145932836) (lf 3178801) (lf 3178801))) (node (node (lf 6375596055) (lf 1117004865827602472) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 123152416636986) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 7453205256490795139080) (lf 1876069) (lf 1876069)) (node (lf 3441003) (lf 909835988728627270) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074117765) (lf 123154362794036) (lf 11074117765) (lf 11074117765)) (node (lf 1333091880732491784) (lf 1026920777309929524) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5302214727) (lf 8043744298613848326220) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 7453160227091591118868) (lf 2023635) (lf 2023635))) (node (node (lf 1433735) (lf 136347495383051) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 1035947767908483124) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976631447) (lf 16442818572) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293449) (lf 972878684917268506) (lf 3293449) (lf 3293449))) (node (node (lf 12416376969) (lf 1026915279751708712) (lf 12416376969) (lf 12416376969)) (node (lf 12953575607) (lf 963875879145439290) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 134703731900490) (lf 15101305037) (lf 15101305037)) (node (lf 3457347) (lf 882806693175001126) (lf 3457347) (lf 3457347))) (node (node (lf 15100813471) (lf 1117018059967332392) (lf 15100813471) (lf 15100813471)) (node (lf 47833655337027) (lf 900825485704495168) (lf 47833655337027) (lf 47833655337027)) (node (lf 13208400242012121219110) (lf 8781397851398063046664) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539315) (lf 118760007204926) (lf 3539315) (lf 3539315)))) (node (node (node (lf 40134925950981) (lf 136348770959412) (lf 40134925950981) (lf 40134925950981)) (node (lf 26941055131661) (lf 136347495383092) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933443) (lf 8855446078252865290324) (lf 5704933443) (lf 5704933443)) (node (lf 2040055) (lf 909828289731313684) (lf 2040055) (lf 2040055))) (node (node (lf 10805715081) (lf 963880280480464968) (lf 10805715081) (lf 10805715081)) (node (lf 100067571941522) (lf 131948912394292) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526426882121) (lf 134702523662358) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211543) (lf 96767761055776) (lf 3211543) (lf 3211543))) (node (node (lf 972878684649324680) (lf 1026920777309929512) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115624206496) (lf 1080973869248479290) (lf 106115624206496) (lf 106115624206496)) (node (lf 14967070935) (lf 16443326538) (lf 14967070935) (lf 14967070935)) (node (lf 3391829) (lf 122056931524646) (lf 3391829) (lf 3391829))) (node (node (lf 2886000675) (lf 819749694074175532) (lf 2886000675) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 8265105220901695832128) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711999689) (lf 104462731952136) (lf 16711999689) (lf 16711999689)) (lf 9328558120)))) (node (node (node (node (lf 1597573) (lf 94567328546860) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 864785693569187884) (lf 125905692565667) (lf 125905692565667)) (node (lf 972888033719779464) (lf 8265096218100487585864) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13503521126143398363182) (lf 7453160222693544607756) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 42334217707533) (lf 105557411708935) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228243499) (lf 1080973869248479284) (lf 4228243499) (lf 4228243499)) (node (lf 1531270608053633044) (lf 8486511200076538052698) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1999068) (lf 7453232285785140805654) (lf 1999068) (lf 1999068))) (node (node (lf 46732801122309) (lf 1008923973604081750) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015642841239) (lf 7896107283534492270646) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930377) (lf 1103473179177041956) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260711) (lf 7305676355290286866468) (lf 3260711) (lf 3260711))) (node (node (lf 120957017735308) (lf 1035933474257109032) (lf 120957017735308) (lf 120957017735308)) (node (lf 1613893) (lf 1035945568885194810) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 5903633718300100444168) (lf 1859683) (lf 1859683)) (node (lf 3391845) (lf 7453376415266868084784) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630585349) (lf 112159246352436) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360931) (lf 8855464070661142249516) (lf 100617059360931) (lf 100617059360931)) (node (lf 182524098199564) (lf 8412724213885960978504) (lf 182524098199564) (lf 182524098199564)) (node (lf 974947) (lf 7453250294686092181516) (lf 974947) (lf 974947))) (node (node (lf 647199) (lf 119852807700491) (lf 647199) (lf 647199)) (node (lf 35737416605737) (lf 116555346772020) (lf 35737416605737) (lf 35737416605737)) (node (lf 47834326425623) (lf 1103472077786349576) (lf 47834326425623) (lf 47834326425623)) (node (lf 3285391) (lf 122055857782806) (lf 3285391) (lf 3285391))) (node (node (lf 12282159251) (lf 1117019160754192486) (lf 12282159251) (lf 12282159251)) (node (lf 532539) (lf 8412697182392592056374) (lf 532539) (lf 532539)) (node (lf 122610245001371) (lf 1103489672254357546) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391797) (lf 118758262374436) (lf 3391797) (lf 3391797))) (node (node (lf 14966595743) (lf 1026937269984591912) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 1080989262411497530) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603336999258325028) (lf 7453223270889304653832) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309935) (lf 972888582535184458) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221798021) (lf 125353654517812) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 1116992771199516724) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 981896876067078220) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 87970862596116) (lf 1728691) (lf 1728691))) (node (node (lf 1695919) (lf 963875882433953856) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 1026943867054456884) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9076798002144061571270) (lf 1103469879568367636) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260685) (lf 7969903251635556663322) (lf 3260685) (lf 3260685))) (node (node (lf 12416458901) (lf 105557411659816) (lf 12416458901) (lf 12416458901)) (node (lf 12819292319) (lf 1035933474257109050) (lf 12819292319) (lf 12819292319)) (node (lf 1810637) (lf 134706147819630) (lf 1810637) (lf 1810637)) (node (lf 3260743) (lf 972878685722574886) (lf 3260743) (lf 3260743))) (node (node (lf 1581217) (lf 864785690750517292) (lf 1581217) (lf 1581217)) (node (lf 56630151012419) (lf 8043699256020504772672) (lf 56630151012419) (lf 56630151012419)) (node (lf 15504007335) (lf 828759097586614280) (lf 15504007335) (lf 15504007335)) (node (lf 3424633) (lf 122058944790596) (lf 3424633) (lf 3424633)))) (node (node (node (lf 79791760605864921497911300) (lf 864791193073483830) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 963875879145439284) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 9150666041026793046100) (lf 14698586323) (lf 14698586323)) (node (lf 2023655) (lf 107762072190996) (lf 2023655) (lf 2023655))) (node (node (lf 1204243) (lf 1035937874518523976) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 900819985864540214) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 16442900502) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326231) (lf 104464342564896) (lf 3326231) (lf 3326231))) (node (node (lf 32437673615379) (lf 116553870164008) (lf 32437673615379) (lf 32437673615379)) (node (lf 5033730115) (lf 981896874993221690) (lf 5033730115) (lf 5033730115)) (node (lf 14967038111) (lf 16443490398) (lf 14967038111) (lf 14967038111)) (node (lf 3359063) (lf 855785095679164458) (lf 3359063) (lf 3359063))) (node (node (lf 12013838499) (lf 900814488306401324) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 8412697187890150195264) (lf 1646665) (lf 1646665)) (node (lf 16712081609) (lf 7969885227341442498568) (lf 16712081609) (lf 16712081609)) (lf 105562176487464))))) (node (node (node (node (node (lf 155659) (lf 117656804573224) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 1008900880973905964) (lf 12013887651) (lf 12013887651)) (node (lf 1477229061188665412) (lf 1008911876761583680) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 136355549855944) (lf 122054918258696) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 13490069641) (lf 963870384875814966) (lf 13490069641) (lf 13490069641)) (node (lf 792728653582860428) (lf 105560230330420) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 9150566962934502342742) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 130851816718356) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 1117004867103031372) (lf 10403094675) (lf 10403094675)) (node (lf 11437260579116744491030) (lf 1008906378532044854) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14564384981) (lf 16442933274) (lf 14564384981) (lf 14564384981)) (node (lf 3293467) (lf 8191264183819008819232) (lf 3293467) (lf 3293467))) (node (node (lf 14698111123) (lf 126450682773544) (lf 14698111123) (lf 14698111123)) (node (lf 97322144410151951708749891) (lf 1117004865827602490) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1585320401457315872) (lf 7231754255613330292744) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277145) (lf 107763548586026) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1204363) (lf 100064886702132) (lf 1204363) (lf 1204363)) (node (lf 125355869642884) (lf 8486421102795223040044) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291179273090748661770) (lf 9150539933640156676168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194287) (lf 7453178237092054122508) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731940485) (lf 109955995090955) (lf 9731940485) (lf 9731940485)) (node (lf 11879702699) (lf 1008918473160097844) (lf 11879702699) (lf 11879702699)) (node (lf 121510330671253) (lf 1035947768177016922) (lf 121510330671253) (lf 121510330671253)) (node (lf 16510730462) (lf 7453277321781414592534) (lf 16510730462) (lf 16510730462))) (node (node (lf 1220741) (lf 1008926172627337306) (lf 1220741) (lf 1220741)) (node (lf 9076626847213796245654) (lf 918834386655871030) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 1103490771363348516) (lf 1794139) (lf 1794139)) (node (lf 3522857) (lf 882806693040783396) (lf 3522857) (lf 3522857))) (node (node (lf 2214846487) (lf 1026930672914726952) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 1026940568519524410) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024035) (lf 84671522357256) (lf 6913024035) (lf 6913024035)) (node (lf 3359079) (lf 130853695766576) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4630683653) (lf 116557561364532) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652230) (lf 864791188308672564) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121509793800333) (lf 1026930673317609544) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 12349177868) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 125351036928011) (lf 1302673) (lf 1302673)) (node (lf 62125695639569) (lf 1026938369496236084) (lf 62125695639569) (lf 62125695639569)) (node (lf 122610110882003) (lf 1103490769484300296) (lf 122610110882003) (lf 122610110882003)) (node (lf 3482023) (lf 7453250302382673575962) (lf 3482023) (lf 3482023))) (node (node (lf 10805764245) (lf 94561892663336) (lf 10805764245) (lf 10805764245)) (node (lf 434221) (lf 8486529194683838267446) (lf 434221) (lf 434221)) (node (lf 990912328639266970) (lf 1103486374122078256) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3408183) (lf 7453250308979743342630) (lf 3408183) (lf 3408183))) (node (node (lf 14966579351) (lf 1008926169741606952) (lf 14966579351) (lf 14966579351)) (node (lf 7822338331541218279556) (lf 7527172407557188288576) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 7010510420318724866056) (lf 15369543845) (lf 15369543845)) (node (lf 3482023) (lf 15973417070) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319495) (lf 9060565044) (lf 319495) (lf 319495)) (node (lf 783720904639398026) (lf 117653516009524) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972615) (lf 963886875604074580) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 6494001592850987663380) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 1026926277217255488) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 1035953265466703924) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1103486372243030036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260687) (lf 7453223284083444187168) (lf 3260687) (lf 3260687))) (node (node (lf 12416458889) (lf 119852807651368) (lf 12416458889) (lf 12416458889)) (node (lf 106115691389105) (lf 954873077803057210) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690001951) (lf 16443277380) (lf 53332690001951) (lf 53332690001951)) (node (lf 3490121) (lf 7453367402570055188518) (lf 3490121) (lf 3490121))) (node (node (lf 12953329809) (lf 981879282806980652) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821735768159698950) (lf 8265096213702441074752) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 882806691161735176) (lf 131407143297191) (lf 131407143297191)) (node (lf 3187075) (lf 118760812511306) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 125353386082344) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 1080958476085575724) (lf 29139809902627) (lf 29139809902627)) (node (lf 14564270279) (lf 8855473088855513284672) (lf 14564270279) (lf 14564270279)) (node (lf 1630363545429098570) (lf 7453151215494289850380) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 352267) (lf 1008906381418037302) (lf 352267) (lf 352267)) (node (lf 96768634421388) (lf 954873077803057204) (lf 96768634421388) (lf 96768634421388)) (node (lf 1744981) (lf 8486529212276024311894) (lf 1744981) (lf 1744981)) (node (lf 206716307161176) (lf 6272631657866327261206) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013723795) (lf 981901276059746388) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 1080963973643714614) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564384969) (lf 1103486373048336416) (lf 14564384969) (lf 14564384969)) (node (lf 3277089) (lf 7305658340891777351716) (lf 3277089) (lf 3277089))) (node (node (lf 14832328853) (lf 900825483422728232) (lf 14832328853) (lf 14832328853)) (node (lf 15235326147) (lf 1035944469373550650) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179297) (lf 6051198663690790535176) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473755) (lf 118758665027626) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597587) (lf 9328607284) (lf 1597587) (lf 1597587)) (node (lf 30239724199971) (lf 8265105209906579554348) (lf 30239724199971) (lf 30239724199971)) (node (lf 927853687049044106) (lf 963880278534307912) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1974385) (lf 87970325725196) (lf 1974385) (lf 1974385))) (node (node (lf 11610988677) (lf 116553870163979) (lf 11610988677) (lf 11610988677)) (node (lf 11745452199) (lf 1080976068271767604) (lf 11745452199) (lf 11745452199)) (node (lf 9003002017000365523092) (lf 1080987063388291168) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162371) (lf 12349259798) (lf 3162371) (lf 3162371))) (node (node (lf 47832446984211) (lf 1080987064931844192) (lf 47832446984211) (lf 47832446984211)) (node (lf 136902151184567) (lf 954863183674900534) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558295504352788506) (lf 1103478676869480486) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260715) (lf 1071957877390688292) (lf 3260715) (lf 3260715))) (node (node (lf 4228112411) (lf 963882476215304232) (lf 4228112411) (lf 4228112411)) (node (lf 125907571876035) (lf 1117012562409111610) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007363) (lf 6493974564656153624584) (lf 15504007363) (lf 15504007363)) (node (lf 3539303) (lf 891820490707484740) (lf 3539303) (lf 3539303)))) (node (node (node (lf 11074084997) (lf 119855827861556) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 963870381587218484) (lf 26940786647049) (lf 26940786647049)) (node (lf 990904631520952460) (lf 8043735291414593568844) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007251) (lf 108861046964236) (lf 2007251) (lf 2007251))) (node (node (lf 1433739) (lf 126453166161978) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 1117010363385823284) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610110881943) (lf 1103463281961631756) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211529) (lf 855785094605422618) (lf 3211529) (lf 3211529))) (node (node (lf 10805764233) (lf 963864884028997672) (lf 10805764233) (lf 10805764233)) (node (lf 11732417495893935505438) (lf 900825483422728250) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832853197) (lf 134702926594110) (lf 14832853197) (lf 14832853197)) (node (lf 3277119) (lf 7453277330577507614758) (lf 3277119) (lf 3277119))) (node (node (lf 1297089471455674384) (lf 1026943867054456872) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 8412670172896167501956) (lf 8265042170506912530496) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 56631493189671) (lf 91268592222216) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424627) (lf 108864402407486) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1368199) (lf 131950724382772) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 126450682773556) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 8855419056655101018196) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 93468420816916) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731940489) (lf 918844284475113544) (lf 9731940489) (lf 9731940489)) (node (lf 3691405347) (lf 126450951569460) (lf 3691405347) (lf 3691405347)) (node (lf 66526426882133) (lf 1103500665894404116) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195157) (lf 7453232291282698944544) (lf 3195157) (lf 3195157))) (node (node (lf 828750302433935496) (lf 131948911951912) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 869299194036617376) (lf 1026930672914726970) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101321423) (lf 16443293766) (lf 15101321423) (lf 15101321423)) (node (lf 3457357) (lf 7969885243834116915238) (lf 3457357) (lf 3457357))) (node (node (lf 1335331) (lf 94565113954348) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 8855392024062220468288) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504023753) (lf 972878683709308936) (lf 15504023753) (lf 15504023753)) (node (lf 9060024331) (lf 130856380121176) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 1138821) (lf 136348502523944) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 8265006130714777223212) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502109321) (lf 9150503904843137646664) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856929895) (lf 6272568601973985820684) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1400971) (lf 1080963975187660854) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 1026930672914726964) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522516036) (lf 9150621006130030886998) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16711884985) (lf 7453223278585886048278) (lf 16711884985) (lf 16711884985))) (node (node (lf 7748434236364146507923) (lf 1117009264881107028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 8265006136212335362102) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762026697) (lf 16442982432) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162407) (lf 6494019616045590200356) (lf 3162407) (lf 3162407))) (node (node (lf 14832279693) (lf 981890277923356712) (lf 14832279693) (lf 14832279693)) (node (lf 14161633475) (lf 981902372551442490) (lf 14161633475) (lf 14161633475)) (node (lf 123709958095008) (lf 7453151213295266594824) (lf 123709958095008) (lf 123709958095008)) (node (lf 3490145) (lf 972878686393663536) (lf 3490145) (lf 3490145)))) (node (node (node (lf 872488965) (lf 109960223064116) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 8412697176895033917484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 8486484168583169130568) (lf 1679437) (lf 1679437)) (node (lf 24696987696) (lf 7453232280287582666764) (lf 24696987696) (lf 24696987696))) (node (node (lf 253969) (lf 117657073008698) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 1008922871206674484) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 1103463281693196296) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227907) (lf 111060741341206) (lf 3227907) (lf 3227907))) (node (node (lf 10256777044239291965446) (lf 1080989263955099748) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228341787) (lf 8486466144289054965814) (lf 4228341787) (lf 4228341787)) (node (lf 122610379350171) (lf 16443031590) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244337) (lf 7969876235535350530084) (lf 3244337) (lf 3244337))) (node (node (lf 10805829787) (lf 963886874261880872) (lf 10805829787) (lf 10805829787)) (node (lf 125907840344261) (lf 1080987063388209210) (lf 125907840344261) (lf 125907840344261)) (node (lf 195719848542276) (lf 87970057289736) (lf 195719848542276) (lf 195719848542276)) (node (lf 3457387) (lf 13289062470) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221601413) (lf 123154631229492) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 1035927976698888244) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 8412679180088710447180) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 82473304375316) (lf 2023603) (lf 2023603))) (node (node (lf 1695879) (lf 136348770959418) (lf 1695879) (lf 1695879)) (node (lf 132504104607917) (lf 119853881704500) (lf 132504104607917) (lf 132504104607917)) (node (lf 118211661586583) (lf 1103500665357533196) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178765) (lf 7453340374375221149722) (lf 3178765) (lf 3178765))) (node (node (lf 14563860617) (lf 1116987273641295912) (lf 14563860617) (lf 14563860617)) (node (lf 12953575599) (lf 981890277923356730) (lf 12953575599) (lf 12953575599)) (node (lf 1843421) (lf 2007224) (lf 1843421) (lf 1843421)) (node (lf 3195205) (lf 891813892429758502) (lf 3195205) (lf 3195205))) (node (node (lf 12953329823) (lf 136347495776296) (lf 12953329823) (lf 12953329823)) (node (lf 47834058006599) (lf 9150485886046581620800) (lf 47834058006599) (lf 47834058006599)) (node (lf 13208400238163494748198) (lf 6494019600652427411464) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3252619) (lf 108864805060676) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40134926016521) (lf 100064618299446) (lf 40134926016521) (lf 40134926016521)) (node (lf 24741897609229) (lf 900825483422728244) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933395) (lf 9150593983432754987092) (lf 5704933395) (lf 5704933395)) (node (lf 16712130791) (lf 12349243412) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456905) (lf 981894679258415176) (lf 11879456905) (lf 11879456905)) (node (lf 29140480991253) (lf 136347495776308) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287332425) (lf 1103489670912180246) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227927) (lf 909828290536620064) (lf 3227927) (lf 3227927))) (node (node (lf 972878685320429704) (lf 105557411708968) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115221553312) (lf 1117002666804314170) (lf 106115221553312) (lf 106115221553312)) (node (lf 14967070927) (lf 1103500669518282826) (lf 14967070927) (lf 14967070927)) (node (lf 3424597) (lf 8191327237512327004198) (lf 3424597) (lf 3424597))) (node (node (lf 87650737709102135901454371) (lf 7527091331768779194412) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8486466154191170060422) (lf 8412679173491640680512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712081637) (lf 107761266884616) (lf 16712081637) (lf 16712081637)) (lf 100064618266664)))) (node (node (node (node (lf 1138823) (lf 94567328596012) (lf 1138823) (lf 1138823)) (node (lf 125905692565637) (lf 7822320301741961707564) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 8412670170690432434248) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 82472767504396) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9887652990688889487364) (lf 105562176487482) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468971) (lf 1117002666804314164) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522401300) (lf 1008926170412744794) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577847519) (lf 91269531746326) (lf 16577847519) (lf 16577847519))) (node (node (lf 1243022085866012676) (lf 1026938371845161046) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 135802505322647) (lf 8043681236124437119030) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272265) (lf 1103478676735262756) (lf 15101272265) (lf 15101272265)) (node (lf 3309863) (lf 828759099465662500) (lf 3309863) (lf 3309863))) (node (node (lf 120956615032972) (lf 1080969471201902632) (lf 120956615032972) (lf 120956615032972)) (node (lf 55531042021443) (lf 117654858416186) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 7305586267904576503816) (lf 6913040483) (lf 6913040483)) (node (lf 3424613) (lf 108863462883376) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1409392645) (lf 112155286732811) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 9150611975841031946284) (lf 127005875364007) (lf 127005875364007)) (node (lf 182524098150412) (lf 1008916274808094792) (lf 182524098150412) (lf 182524098150412)) (node (lf 974931) (lf 828759097855049740) (lf 974931) (lf 974931))) (node (node (lf 647215) (lf 119856096297018) (lf 647215) (lf 647215)) (node (lf 62125695672361) (lf 1080980466318344244) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641372183) (lf 1103473177297993736) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 7453205266386399789082) (lf 3293443) (lf 3293443))) (node (node (lf 14429642899) (lf 131950724382826) (lf 14429642899) (lf 14429642899)) (node (lf 483381) (lf 8486484158687564480566) (lf 483381) (lf 483381)) (node (lf 120410684874907) (lf 16443064362) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473717) (lf 122056797306916) (lf 3473717) (lf 3473717))) (node (node (lf 10671579287) (lf 1117009263874179112) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 1117018059967332410) (lf 117111747289221) (lf 117111747289221)) (node (lf 195719848296484) (lf 90169080578056) (lf 195719848296484) (lf 195719848296484)) (node (lf 3342703) (lf 999910180299456586) (lf 3342703) (lf 3342703)))) (node (node (node (lf 7231862348606289805445) (lf 126452897726516) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884532267570048622602) (lf 105557411708980) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 1026932872340865100) (lf 7449862223) (lf 7449862223)) (node (lf 1108019663920054450) (lf 6125057704176870785044) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7600842271574581133446) (lf 981890280943468608) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080969475564880044) (lf 1035951066443415604) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8191327264458147414166) (lf 1103472078591655956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293453) (lf 8781559990880253329434) (lf 3293453) (lf 3293453))) (node (node (lf 14563942549) (lf 109955995041832) (lf 14563942549) (lf 14563942549)) (node (lf 864796144030826654) (lf 105560230330426) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826911) (lf 1103489673596534846) (lf 1826911) (lf 1826911)) (node (lf 3293511) (lf 1071957877524906022) (lf 3293511) (lf 3293511))) (node (node (lf 1843361) (lf 900814488306352172) (lf 1843361) (lf 1843361)) (node (lf 56630687883331) (lf 8265060184905422045248) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040911047) (lf 7305703361494888349704) (lf 16040911047) (lf 16040911047)) (node (lf 3449251) (lf 130855037943876) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205152082650513412) (lf 900819990092513334) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318390292645) (lf 981890277923356724) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 8265123247394833252438) (lf 14295916739) (lf 14295916739)) (node (lf 2023639) (lf 108861583835156) (lf 2023639) (lf 2023639))) (node (node (lf 1543675923) (lf 109960491778120) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680279) (lf 918834384642457654) (lf 34638307680279) (lf 34638307680279)) (node (lf 12691900403601495457864) (lf 1103500666028621846) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3162395) (lf 107762877497376) (lf 3162395) (lf 3162395))) (node (node (lf 10404224882845061103626) (lf 117653516009512) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 5033746499) (lf 1008918473160097850) (lf 5033746499) (lf 5033746499)) (node (lf 8265145767599913156766) (lf 16443621486) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3408215) (lf 909828291207708714) (lf 3408215) (lf 3408215))) (node (node (lf 15235063971) (lf 918828887084318764) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 8486484164185122619456) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117024664420122824) (lf 111059801817096) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 105557411561483))))))
set_option maxRecDepth 524288 in
private def p27777 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf7425985cb08a63e741fdc07107f5451615081af011a45141a8c33b03ea098439587e90e9a0d428a2c2a1035e1c7e7518dd9049a1c7a3afcec31b4a3b2c7138ec700ce0a84126808b04ea1d7a8a1d0c704c11c7e075871ea18f431c3825141811a019c15083031d4e36847518e1d049a03ac19d81f5006e098439687d70da201e289fc1b30e3d44f604580e704fa010404f513b81fe04c289cc63905c144de10a9004a26b07e4890c2b700de4482899c1f9044944c609e8116a25f0fb42715007812e401a896c06b009e0222892c06b224944ae02585f301111b9e37380c0a25314342cd50ef80ce43ba893c51f0b35449620980888d871b0c05150e9855a43a2891c363039944862f08242a23f037c07980f9034144763ac86cca2371f343d45119853641aa88bc097054e037a218c0990861445616c80dea12b030484a8132a22703cc8884435813210d2888c06f0552037a887c219221b0d0c164510b86061c7a884c0cb05c544068808434a20f02cc2285105806e028a881c32b02a20c8a880c02501bd43fe0318132a1fb0984006817e8dc31b8406047cd8fd61f3432450fb8fae1bdc86e50f98e1a073287bc063049600ec03c434d86760d3287ad0a30e6d43ce074824d052a1c7a84cc363059941de059828c8e3f018c84c87910e3e08d4006800320ed426603186d50df642623a7c7bb0e9d43c61b0826f05b943be08181ad011e0cec181817f21ba1c0e84b8702a0ff004c060907f0d6543b63c88730a103025c84050e583f64392875c1fb05151d863a88760a1d318e417146c38d860302141c055050607ec11050e78dc60302377c03900c603a403d86ef023d430604b90c0a1cb025c13f826aa1c742940e650e180c6038c04f807b21bf428c36d50dd820604c212dc33b04b5436e23c85610a591f1603787c4a1b311cc24b50d7811e096a86ac34314c142d619e8bd496bf2d7c538c343067a29c25afd0b516bd43368668a70a1a70d0453850d1867e2832867c2a704d9433619e8a86a197018c07481a7039a04c4864d0970e19431e3dd872ea18b1cc43c886dea18703cc14282dca1830804157826ca17f0aa412047258f8e1c9285ec1dd06e51f1615487c4a177077c2cd50b982c2066a85bc1dd06e942d619f8a868f171fac3c550b3a12e1cb2858c58720661a3a3eec7df0fb91ba637480c08eeb1fac3ba50af93120cfc4b6475f83ea1d7c83550ad83ca0dd2377c6ef0fd21b3a855c1f904411ca63f38728a1531f5c38d50a7839a427c852c70d21471f5c368509f80ce093484f50a180ca030484a8138a13f00e403c46d98fd21b62834d0690595426e2dc906f8c9241bc3cd5093811e019c0fa909b0ebf097438c87178fd21caa375c06721351b0e37087e70dad1b063b080c10d861baa358c7170e3e1ac436086cd0ebe424a372c6e50181424e849807c8eb71f5c3ad509d8e3e1e443af509b83ea08da84cc079000204c235ec6bd0181425e3eb86f6a12b1bdc3eb86e48d7b1af437347398d821ce2849c00507c9424602a82208de71f9c37946b580ca1ad2833c0790182419c366508f856a01bc18a8240a11b1eec382508b83ba0dda37cc36103991af635e86f9026141ce8398716a11306b409850878bde0892842c7e70e2d420e3f48700a10307ec13647598fce1d6283fc7e90dc541ee076907aa0fb0d84229907b839a030483387088d73031c16e46b58206030437086e30dca1ac435a86b90e121c0437b81cf0302158409950798df21eec38e5077826201e483ac6f320e71f9c36650718fd21bba837c7ed0f95089e04b8226a037026480d506d8d821c7a3d9c7eb0f65089e15882688447088c00d8226831302540c4506b83ea08d20c4c10d031141a6060873520cf1f9c370506580de0ad43e2c1f904811b1e36387c48d8b13a434587dd0d8a1f0c3185063803a00c4110506181ee0b8282fc0950311417631086a8a0b71a1c196814305e20c923a5c4fd206d1b2e365874a8a0b19942828698a0b3080c102865ea073157481c505789321b263bd868f0d921f8a82ac0ab08a1414e334868aa0a31f6c39ec7eb0e79413e33783db0981413633d8661065e1a62825ca09067e27aa824d01f006528f61628a3c8e8b1fb43a250478252066a822c66508f6141c2ad81290955410e2398498a0830ba411683088f9f1f3c32447778fbe1dda81fc6750d511dce3b987898fda1e2281ec7890fda1f6281dc0f905b91df63f6877c85a70b6c16980dea0730784055819c84cb0ac413250378d1640d62c290338fba1f7c3ca503189da40be2388496a05b006401783c6a05702642308391086940a623381c709b615fa811d0152046138a813c75d204b1eec37c45e387ea176e2ed85e30cbd408e33f9014a043034406b8032a03f07f40ff865ea03b01c423083f2a037118c21a501988d6037a80bc555089940560de857ea027155422850118cc219d434c500f80d603dc044500d80d6106404444e581f20db417144df89ca195426f500b8c9e40262ae869ca00f0acc13450058d1a16e4801c7db0f3b1fac3ce50018aaa1a727ffc65d0caa06fc0e083249917108c2974c6998d231d42778c8a98d313cc27c8c689ffb19b43474ffb88fe12040194ff98ac211e42954ff789e23fc27facff509e613d45e74ff5979613f45fa4ff3845a09427f8c3db080d) (q (ReplayFast.packedGroup 6 0x40471b80391ef71b34367872920e21f9c13046d181d607d41498f7b04ba1b44731500f85721a9a7e6cf051f9a37fa7e9c67f0d4d3f360b38fba8b4b00fc04f401383ea0a4c13887bb002609721cfc0b50aba066a17bc389081a0f2a009c1f505261cb485482350ce21c5437890ed00ce023c02280130432086c09085a505ee0e7c2db847520dd3e762e383ca9f331e242954f85813e000c12e46dd8206069436d86dd212e1c3c09881cd1eff0bf41b0835e8fdb027c3f686da9ef707cc01d8e6c9ec30d943834f4f808207cc7a3c09f218a0972788c1950d393bbe1c7838d0cbd3a7633f856d0d4d39e60758293007609c40f98e6d84ba1cb43f6d0a300f11fae23983a1092d1fa60ae8e6c8fcf0cfc08f47df82021bfa3ebce5b0e3a409472043218642195c19447d5a13a0f9235ac1b10d691d7e14e875e8d87022c36145e380e2178a358c0690d611bfe14e86fe84b7023c12d47d3852e4262377c1010ddd1f4604590e08f9f069c89d47cb80d644aa3e3c1a721fd1efe0d390f28f7b022c88247bb8536424a3d5c059044101f6031807c80f3018c03c407f80c601fa03dc06300f50206031808082ff02340bf423580ce08d2051c08b0145029604580a484bb023c12e4181811a06021f2c06907c9027e045809e884f024421343e380d20f8a1f3c06907cd060e04681828477019c11d423780ce08da11cc067047104ce0328132826b019409a413780ca04da098c0650261109604884248143022c0504261811e09823cfc7df0f9d1e663ef87aa8f031f7c3c047498fbe1d223b6c7df0f3d1da63f5876c8d6f1f5c35b47158fae1c52378c7d70de11b863f386e08d5f1f9c35747538fce1da23a1c7530e851c9e3a987268f2f1e643cb47838f321e0a3bdc7990ef51dc63cc87708ecf1e643b343878f8e0e1a3dbc7c70f6d1eb63e387ac8edf1f1c3b747658f8e1d923d0c7c70f411afe3f686be83ef1fb40fb47b18fda1ec23d3c7ed0f4d1d463a887be8f231e443de47878f761e1a387c7bb0e1d1ace3f486b28eaf1fa43ab47138fd21c4a324c7d50c911d563e986488e231f4432446bf8f9619221c3c755070d07de38881f680271afc00946bb8d76004a35bc6b700251ace35980128d5f1abc009470781d2018c3834e71856209b272dc0672231390608180652111373603790be8a0b19e42824265812e0992216c099085902d604980b4848301bc120442f813210ba219c099086509160378244848701bc121424780de091a136c09704d9099e04b826684d3025c134426b812e09aa255c66509550fd603883f4828b01b40a245c98cc61722258c665096112b633284ac8953199425444af8cca12ba044c06b01111a66330869887ef01c41fb43f980e20fe21f9c07107e51d3604b90ce8e370e4480e46f7809e403a060c0c10dee3d847cc871b1df63b5c3958df30e6239e40a58fa88e6306941b2874c8e5705547d4471b82a23ea2383d0e300f11b4639687d70da238da37bc0c10dee3b2c7a78f7b011a06bc19d82a103ea098439887910e0e3e4c38d814b1ce11c6e046810102fd1bde37b80c10e363b1c7a38dd9035e1cac77983630e9a39b40a58f7e8e9b03ac853472b82a23dfa38dc6f701821c6c6e68edb03ea023c14b81af06763a74130872b0fd21d3472d814b1c823bda72dc33b035e0a5c72d8e4186c60d3a6e6c2971b9a3b0c77780eb035e0cec1b18e409d3b0a5c0fa81010dfd390616181cc8e37023c14b86f701821c6c0fa8151028e39043eb872d04c20cec7684e418da237ac73a8e3781d6427a38dc0c102a23d6237bc0c10dee05547c946f781821bdc38d81551efd1d7e047833b04c21cc43c886df0dfe000404f4701852e1c0238dc71b0e3f0554768471b83ea0a5c37f81010e0b05540a48e748e0303b41b182c88dff023c0d7833b228605fa37bc1551eb10b0e047870f0e161eec3f4872f0e0243f2060c0c105863d847cc8ed71f0a3ac414a808d03ea0f7477d80ed0dee392413a825d0e621e4436f809f007e39e40b08fa88def3ea402580ef1dae0f740fa8103035a023414a806700d61bfc12e872d0fae1bdc044816d082604cc7e984b91f991bfe02580ef012609bc05a86e38aba42e21eec1671f510b0e1618ecb1e9e3dec753808d06760a840fa82610e5a1f5c37b825e85873dc47c582c31d120d341ee80ed1d7d0f7618181b3069a3afc1b190f90fae3b4403386f722760d460b08e58869b059c76842c383ea023c0338297035e0cec130872d0e561f5c3f486f70e361c2c3a6835101da0f74181906b05860d321eecead02ce3a321a8c1af04be3ab40b391231d19097e0d7806706064372060c0c11fa104e608181ad011a1b343f386ff067205fa060c0c102723d3c7a38ec31d3a023c19d81af020605fc19d808f052e1c143dd872f04c2097c0f781f304de4244788413982720c0c75b4139854204e46d28ecb1d1203ac126913e82730a8404681af06a206bc150871f1ef503067e880c102723d3c7a38dcd1d8638dc14b808f067603ac01b827504be1cc43c886df013d04e618191411d1103067e8875f1fa202340d780c11e9e3d1c6e68e9d1c6e0a5c19d806304ea097c87d872c818306bc0468067054245146f08f7b1d4e390419d81f50206038c01b82610e5a1cac3eb87e90d6e1bdc38d86e3002604e411d80c106f2) (ReplayFast.packedGroup 6 0xf761ee8eda882319fc2b686aa87bb3f447b8829b03ea0cec130872d0e5e425c846825f07ba3adc0a58fba87bb39e40808e8084f30cec130872d212e097c13c814702ba3ab213cc1af02a23bea0d7c7df1ca9060e14d81f52111047e7b88013023e3b6c0c18dff035e026c13c83dd029206621eec279053607d41a6856306a20f740e48ead02063cac37b8ef708223ef485c8fbe88230a6c04784111f7e3ed422d86b487bb09e40fa829b069a158c1a8806b07ba3ab400b802905560a6c0fa8f2b1dee0884137825d0e5a1cbc84b870f1c950f761a682ab053607d4047806701be114c37090e70e121c5c12e826f07ba0b7437c8e8c8ac70aac1b3816105ba09bc12e90ed0dbe027c01f8e8084f3059c1b582ab053607d40ad82dd04de097487686df0b4a39d20d7c1af04f2158c72286d1838a0aac1b3831706bd158e0e2806b05560a6c0fa808f00ce024c0aa80df08a63bdc0d286e90dce43b438781cd21e2097213cc2791f750f7614d808f00ce037c22986e5212e390417e8ef701be41f41af427985560a6c0fa806706ce058416e826f04f209721a6c1a5035a3a3213cc08f1b7a3c120d7c14f0326059c756419383760dac155829b03ea0d7c17e8e410dea0b7438b826f04b9047e009811f030703dc6ff411f9ee2004c0c18ed71b4a0f7408f8e27069a3afc14d80670606064c72c87cf0dea1b6438b82791f09047e1ee834d1d7e047c7608ed100960a1437180b4823f0c0c0d7829b03ea019c3e7804501fe1bd437d90710e2e41b408f825d0422396a1eec71f1d1106be72c819382c23b420c1cf7103ea060c0c981af1be609e43af41af8dfe1cac14d81af03ea3ac408186d0832707d4707819307b90b0e1569138832707d43ef90ef029e056c72a41839ee20a6c0fa808f00ce004c0c981af0e0a37cc6c48db5067643bc04982c304c236840e7872f0e2e01b42c0908d21ce060c22985270ac638040e3902901be37e4156845d1c051c167b88fd10dff07d437f90ef02021c120c9cf7103ea064c707cdf30dfe43bc0808da1028e365a0c9cf7103ea064c72486ff21de040470e81491c1d064e7b8816703263d3e7d481f51df71bfc0808e74835f06bc0d28efa8e0b1c1475b4ef3853e1b92726c0551c993b1e0e4835e9cf30cec0d7817e9c9b0a1480480b49c7b072471e4e4b839a3dfc720470b820a051218fc6d90e150c7618f831d0cbd1c462339090870f0e1c3884e3d85724062378c6f10db538ce7ec906b1fc11fa685281ce8f77119c1f9401380263eea398c1491d59004e0098fa087c309e4060435184ee3d3a060c03701c63d1a009c01301823dc414a87e901da0f847638e2703ea09d412e872d21463bcc14a8ec71c4e07d41a880ed007e3f321f0d0c507c238f401b824d034a3d821f0c29503ea0f8401b90dc87c309340d2808d01da0a543988e0f029638740818e791c660f8401e8e4b0b8e088c13787ba87c307d403380790d9a1bcc84286e10d5e1f1c375845306f212cc1f08e4ca18b43147c550cf8296383a862d0c521c2433c6c48da1007e052c6cb50cf82c23a0401f90cea1c343140fa829521ba3624867c1551c3943160fa829500ce433c8708103011a03b46c48275218a0972870c1611d0200fc72850dd81da3f32867c1f501da0a547288fcd84ea3d1a3f4cf71052a004c3f48ec71c4e3afc0fa827501ce097439690a302ce3bce6d2824d1d4700dc03c47e99ee2004c7e68e3d1de6059c6ec824d01ce1fa40a88ea28fd300dc03c86cf20e21b6408187e9023e0d1c04f401380263e82844c1010da1398e01882248da30ce484446bb8bbe0fea1cfc13320f208ea09cc13300a7409435d40139f163dc41cf86d11db6014c0788e6301c23dc400990cf02961eec1378e791e763adc11185c71fb200f409c80789ef700c41e44e639f9a3afa029cf71073e014c368c24d1bfd014e76d8f7b1ee2004c731805300aa1b42731d0cf02961eec13780b5032e43747318222a1bb39e479d47bb834a03b40fa80670526023c12e87bb0e5a1c5c2e58eb72146425c873810301021f1c22983d907fa12cc1fc8fe0a19f1cc47404f7b9ee207d4149839f1f9a369475f815d02a2396474480391c6e03fc7bd50c983ea0a4c71b86cd0e5209ce139825ca17f198434e50b98b0612dc0e790c902650e7e7d08f8b1db60a4c047804b01de03047b88fcd00ce07d40e580ed02c205541cf8dbd834a42e2009c0c11ee23f3400981611bfd004e00980ef1bfd004e07681cb03ea019c149808f217e365c08080131b7a0154862839ea18f15942b181330e060602862c1a50e5a1cbc38b9097211a1c3c8738181039e114c29385630b0238040e486a50afe380c259845d026637e426d8da0a17f072c0fa82930096055485f839f84ba09bc1cf50bf81da06940338293011e42e6396872f0e2e425c846870f21ce06947408101039e06042938563217207247f450b98b02114c75b8fe9026612cc2bf500fa01e0d7a853c38907f5427e1b481bb06bd427603c80371c8942660fa9085046a424e17e835e9cdb09d401b8e6ca123136c1fd4e4d8b960fec726508982fe431c130501d8ab21a727e6cf051f9a40747b8506b87120fd280ecfbb02ba07d4149901d0d9a1b3c394907104c23a0408080390fcd407671b8e809cc7171c22446d183ea0a4c36882711cc6))) (q (q (ReplayFast.packedGroup 6 0x3c413981bb06d21a9423380711b02044c04d849120560f44173835f056a0aac76483871cb23b7c00983051d951b9e86f809e8c17407c1378db4870f3b847628ecd0c1a1ba2139c0e300c6022c0dd846700e236041b486a5096606b408181330dea409484181810a4e40ac139835f05220aac3738fa108b23e9a139c03701c6040c0d68133204a1b4c03c824d0dea1b6404f835f04ea0ad47a440f185fa0da41c380f102ba059c139860a9b03025c15880de8c1712cc08181ad03760d7c15a82ab1c8604cc81286d31b16384471b8e38870f0da432e816b0cae054427084e302ba059c1c344918aa2067a1c3c2fd0376044c352865106be0ad415582b10aea3c446c04305811e00e407f80650c1618347618edd1c6e0c140fa86cd0d9e1abc8388121092a12441c34d819c4638947068d831c52388471390c88227044c1c2c57520bd03c617e81bb06d205441c280f11c321926155835e81e3195c32e816b02a2138c03884e108ce06ec07882ab1d510e160a8815d070a09cc705438585fa054432e816b0cae138484f82b1056a0a440dd86a502ce0d242ba83850226417a1c2c6570cba138c17382731b02385c0808e1484e7194478841018072018c1268e3703ea1b343678729210a41c4375867106161b2c139808f0b4640ac744860d1d16192408083850d5d3a267448eb90c9204042488120a1231acc367508d86d206ec17e80c906bd389e306902b1c4d422603290948e0703fc0bfc1ad02fe1c0c099507d80ba171c112507980ba00ca835c0dd0196090c00d8088a05306fc0868144a033132c809c46707f13b9e2308ee6a01b0704158835e85cb03cc05a42df85ca032416f4fe18aba02cc0d04fd18a423c1a7e6c5570d393efe325869c9f531b1c31b4f8b8a423e162ab90ba9eff167c2dc4f6188e213ac24c4f4f8f4e1e6a7a3c59f21353c2629085570b293c1e0ee8f018aae166a77dc47d09513bde19986989dcf0e441fa43cf8b6e1db43da43c5878a00741e74edb80ae110c1c583c69daf153423e84aa9da31dd43ce85b70c86125a760c47d095d3afe0a1868709cd3ac61dc84b09d5b11ec2554e97877a1722746c68702860c9273cc7930b0939d63f1868e9cdb1f6c3474e5b8cc61a7272ac5ad0b5600ca728c4f9092e0e742284e4d85a244520f1c62701bd07560f181d501bd392e09484aa9c930b5c1ba48cd82ca066a430c861067e2332722c76f0f1d387616b863a9c1f0244045843c9be702440478df29c071f743da4e01a1b637e63c687dd0d1d37ce2d086128a5f11cc2974dbd8122116437040f1812603c406f4db585ea369600c82209b43157481c80df1b13024c0ce4d79a236175218fc1cd063e027a6aac431086a0e2c8094d1580b2089267dc3e5223a01f23efc03f00ca039404f87cf0faf1bcc36b475f8cc60892398c55703411cbe01e840107ca447403d472d8ae6120c2a0472b8cfe1aa238fc51f0b311c4607b870980a24032382c36303521c1a37fc1b3060604c2374c0eb049a0a6c0fa8e6c8dc70a6c0fa8f468da3013c2b1c41b01110f867f4845b1fc10f762ac83958cca1a721c9c093033d0d361258e5a84f3156c34e41af8d021a9a0c9c56d0b2503061ca83930cbd004e7c580131db502e618180ff1cb641e409840138182064c0718e510182064c0748f71002602e40d7824b0dd234540c18ee6835f03a478281af1f75097e77783c6835f05440dd836b05563adc84987d6817303040c980e91e0a030405c8f7103ea09e47e841939db603047b88013035e038412f81931b1203941a68db483270f740c98e4501ca3bda0c9c3dd029e03840c98eac87bb059c78280e51ca1097e12f8dfe869b37ac0a881931b4109863cf878d0a55097e7dd804b055607d405b80b901c20d9c0aa82dd02da09bc12e872d212e3adc7f38103026612e48928fe0835f06bc7b880c1017209846f5814b04bd09860b08fa921de1cc20d7cf7103ea09847a781551fa207d487781ae84c337cc3ef8d9684bf07d46f98da10676097c85982608363189435341a588e614aa0c1c0f31c9905f615686a8823f07c487b9073046903067c58f710026047c1ee8edb05560a6c0fa8183034a06b40be824b03620d3477b8e4501f20dac16e826f01810d360c183e10da20d321f0c367030606940d6817d049606c415580f905ba09bc0a881f50536030470e41b187c235547888ef682fb060c0d881a5053607d404780670dc6158c1a68e2d1e0e00dc03c86cd210a1ca437582610b9605f435786a506f23c242e887111e011b7e23383fa8ac71b8c36f818303460aac14d836b0ac51b8e0c186e30dd335d478846e3834a3c1236fc183035a06940d182ab05360d9c84c86cd21ee01e401b803907c2433c70e43e186ce0aac8618e9702a23b9a0c1c29b03ea060c1f046b5881a0fd21f0c3e11ca1158e84c86cd2139060e15586b50dbe1b4c38781830496158c1b08367039a3bda0c1c29b00ce023c36f86cd0dc21b4c38790851cb60bf43748ef70dc6060c73a46e38556024c07984530df207341b0835f03921b8a37cc06d038a037a374c6df0d9a0a6c0fa872904ba09bc07982ab06ce0b72371c1970d3a345467d8d79039e040c86346df81e60aac87b856306ce35547268f2a8d6b0aac14d836b03761ad436690990496158a35ac36b055643dc2b1d0c31e75) (ReplayFast.packedGroup 6 0x23c447c88fd11f619bc238822d0b3e21fc19382e70f9a39e27d9c06f1eb53eb600a802304493ea645b8e789f1f17b44084f8d80de01b41aa83209f0741d409b46b18d6208da7bec6590cba082a7afc55103413d661bd83ff07c53d5e0f88f55854608da7a1c46907e91e462f286b48ed71a04354453b8a76417a30dd0590481109e213861b0f221daa1ccc3990cbd3b862a7842b0e593b7e07780889dbb0d0c5394ed583da165a767c19d0e623b36083905e9d97075447f4ec98f6e1e3a761cec3101e084442c4ec3842e084c3f94eb98fb61e742db4eab8c423a9e33e86a69d4b11ec343865e9d1711fc1e44d798c8a0bea49fc3a5127b16842db493b82861a1c4d688ce91ff155c2cb48d78d020d5435548cf8906150477384e691930e8c2db46418c821e842dc863d0c8a1a3482882fa8c831cfc3f082fb0c821a3245bc4f711330e9476848958f8218da3b8c7710f450f3e2d083cf0c1d21be2d0879b0f62183a431c6170b46183a417c0b30515209e1d783bb0065207e28a8ed68da31b44417881e8da31b444134841857618ca413c841103d1fd67d98df108023ee2368c81f0da20cfc43146d1903e0bb43a1881d0fea21bc33080cf0052090406880c3012600ac01380970ce208b44138895051a0bd434c85c70da217ec2e183f50cbe11bc44c86170b4635e244cc8ff1b8a3d542008f56904f1d0c40e87f5104e225633a87f4904f1f9440ac6990a46180a3fac0cf0052090440f881d0fca1d0c06880990126025c316828b051a0aec10687f51132205449d893f045a3d0c7ac860d1ebd1fd6067802904821fd449e889b1032250411686171ebd1fd644a868d0fc21c9419f882710c63fcc3fa487b8eda1f0a417c33f0fe9207e40e8093012e0a3443d882f05d2083445b88d70cda1a343ed873d103e046417d48b78e863a2c46480d100561c0c45b85fb0bda22a41f988cf1d370f6c7db4e8b802e00a42da82249bc3146c34c481f812602540ee8198903b20746f0881e9d1319f482e4e3b84fa38ea72cc22d1af1390e04c80950a8b15442a24e1f9c3e10e47594e2985ea197a40ec3411039389e30a86ac8eab1d54712c77b092d382e2118ff8935b143c2704743866626b470587431c4a207619f881c9c4b2104706886f057619b4711c68d1c433ea43f04e158126005c04b8029044a0a32437c7e5067e21ba706c093012e0a2a3f2c093012e0b5c1454743866626b443d8e0b103e369c1068e0d023220bc17482fb0e861f946ec4e0d8126025c04a819906da0a2a705c3411bc1370e04980951b8537861a3882e9bb319b434648958cda19a444a4dd78b4216e26e1c55703ca06726dac4230a5526b64d688d69b4f024c04b828c9b37005c01482209b2f04b41854d938126005c04b80290d3a360e3af828c937b1e842db49a3819e030c17148ed851a239600b80290449236e18587e78fce1a322a4c099012a120c2ba8548908f19b4423488f86fe4242423c30b0d1e1f9e36587e4867311cc24c877b0fc63ff20a3c03700f6437c3de401f828e009c06681450fce268c476888f11da009c06687e7028a41140a380d1019e007c049809506be07746d088db033a154419c4841867e209a19cc33f108e210442b885309f221ac04c8097012a108c7c683391db9223e85e89bd208a025c04a88db111e3df419c8ece91b7024c04a855703be0672447c88f09f2236c1a58884911f23941a5888e937b025c04a8ed51f060cec7d649a3812602540a8814b033123b601380cd0fce05140a389bd03ba05444d1833d11d926f601380cd0fce051404980950332052c4d189ad867e21d20a3c027019a05143f389ad0296051c4d188d6828f009c06689ad028e04640a29045116221ec04980950cda06742a88557117e230c23984f920ad26b6049809503320774451c8a3068620ba4d1c6790d311f9e0498095029a054c0cc47038cf2144434c46e9855e080412146e385521ad2104c9bd135a0e8c4d14207840e082432f46b583f2090a32bc06703e21aba305c3890d69124604884570dc110862c18e068433092c0f88218870f03cc14080b486a303e4187c1bb01bd0c1e07c81bd01bd0c1623483f884e73e3c1538fa284b306ec155836b06bd06062df8113a0061a32078c06d01e1040636387e081e301c426f40a588d21a9a04ec3070c820c3a009c6570cba06ec0b3816b02a2138408981011b4e059c0b5815d02a2197432b84e109c6423417e81bb06d21a9408980f10136124423380711b0240ac0808da3096606b408181330dea420c0c08013007e09cc6cb4013835a040c09986f50db206ec23380711b020bf41b486a5013a0c146cb8dd90e06029412c835f056a004a182c1ad020604cc37a907105fa09cc3f3870284e706b4081808b1b26366c14f84592112039c3248d94813b06ec23380711b02040c0d6808b06be0a4415a82ab013a375c6ec80e70842422204ec1330dea1b6438b808b013a027c84482750842378204ec09d01ce37846e1842303ea0972080c2fd211a03c413981bb06d219740b5865702a21384271815d0226026c248835f01c600dc17e81bb0d4a119c0388d81205605440ae816b0cae1944173865d06920a4415a82ab02023aac7538e9b1d4218341a886e30c163a42080ce571d4a040474f427385fa05ac0ae865d0cae054427084e3211a)) (q (ReplayFast.packedGroup 6 0x47e125811e9fdb23a425288fd00e201ac6fd806b1c0a133403583fd07fe37dc7d9cfad1f5f05742cd4fad804a00542538555078d3e7613e90689f1f01c40358ccb198e0ffc6624f4d804a005433286630795240606a80c505c523a648088e89e1f37fc21c8d8a91a70cfc469490191fa24041ce8f0e9203129447e83fd004a0054480858b02ca14547d88e5b079524060b28fc491d3240447e44cd80d637b2252c4cd11fa23a4252806b1bda23f40b288e8894b0ff40378f0f02ca1294475880d1eb63c9e1258f2c9e1f01c449cc165114923a678784cd05ce24c4035891109f6381426682e71262244427d88e907fa3c9c03788eb12713c9e2008fda91d31334173893111fa01c4787891109f63f8c0b288e8927324e44064f0f825223f2761c3031f9d3af6038806f1ed923f60388e7f1246133447e84011cfa3af44718e649d7b01bc735824b101923f61fe8923080223f42018e851d06162c34e4ead8d1624be35f87d8924701ac6cc44cd80d6160426689231b311d6e3ae875b204a1b9400381329247160449142538e7e1c941294923899a0b9c03589011c0a13f427b84f1122e225c492490180d605946f648178c12181c2d485c8899b13344918165125e100c48088169bcb0a848854817925e100c200892305ce01bc0118fdb102e33ee2e38d14902f205c49ccf3d04963dca497c92305ce24b427e84f70252245a496c0711fc5248e03889231cfd24ae2ac8eac924710042018e7d124624ac7d68e64925701bc735824b05ce244a491c06f1cd60b9c2e38e650496244e40b8901a06a1a4247ec025002a199433183cb19d1133673b84cd02be3f0c03888f988063eda266c06d00d605dc26683fd05ce149425288f180e222967db850788023ec2266c3fd00de01b40128021002a008c259850711d210046ab8fc51eb63abc77c8fb1099a131c07481a7079623ac2e08f2d114a197a475c025002a3e72474c0711f6d229687b86cd0de6229409b48e789661492471c5c71f592366223869c914b0bf417a46c18d820f9a44bc67f1f7122362a6869c8de3028437881208eaf00440018cfa875b00f403d83ad0eae1b3a43fc59f0b6d21f6238904e90ab0b5c1bb4805906e0cfc45247fd85d23fb2397c37b0e5d1fde038806f00d6372c194cf0f049e3d32173c0d5018a01c4037806b002a008c1738f270cea3ecc19887f70ffa14d442a82250652373c7b6880508060b8c2fe887d1f7223c243ec07100de01b40358dcf1d3e3b0c7b6480580de01ac6e78f13049e3d42194c7fd0cea01c403688050652138c43685fd125e13ac491486d90da13ac27b88f490db23e4276891a865319d43fe88050a6a2154436887d0be221fc4468329125921fe33a87fd100a21b443e85f10a6a215427b887f065223f243ec90109ee24ba436c6750ffa201429a88550bfa17d444b83291271201629a885501aa0314038806d0c5e0b8c402887d058a238c27584f711ba236427185f511ce23a242ac0d5018a01c4037806b0bf617dc6e78f6d05c6100c7a88901058a2362194c0150046089447388eb065217f41a1886c8653123c0378025002a0f2c19484f710aa24ac10a83a51e1923ae47188eb09ee17f446c48e78ce211bc06a80c50c5e0b8c40282c51062239c17482151e8d20160378f50900313c427b88071f72201229ac5351bca20047d784f109ee379c7dc8912900317c42f688009bcb172c1168faf09e213dc6f38fb9110514d66f288010be217f429a4801802a008c11280d5018a0b8c400824b049a3c926f2c5ed0bf614d2400c0c501aa0b8c0358015004608944008dbe90fb21f41628896900301ac1248de28fef3c9c1988ebd05ce3ecc06a80c500d6005401187f70bfa17ec171822510021ff4408cf3d0492092c6f24801802a008c11280c501aa0b8c037806b1ba23c547a9824f0ff91fde0378f73002a008c40085f7044a17c403587f71e7a092c70247f78fee3e3c4084ff3a1ea0b2a7c7c07100da3aec7f183030ba23f543528fee9003198406a80c500e201bc036806b004a00541718e051d763dcc7f18fa3049a1fdc400830308023f547ed86a51fde17447c783cb203a0f227f6c59f1efe19c48374fb980e201b423d84e29f5f2234116892c9d7b0b9c7f6806d1f5e3af27d9c3331e4d3ebe0388faf09723f927d7cf27066601b4173807109be23741a188489e4f0b9c8084ec3880612e447a4de79242221c11688068ffb1ff41a187f2926b09fc16e48c18afe1aaa410c33f1159206e761881b04220854410489f8aa21a72407c8c1067e21523fac33f113d14de126824b1e3d14d643f822d11f90b9e27485230a36144434b82e71f890ca61a1883685cf035c069857f0cc201c401280151f660b9c7db83290a6a0f2c7c7880707b6200229ac06b1bda01c47db8fb108022002194c06b1bda01c47db806d1d5e03540628061004a0054126824b1f2a3cb4170827f050a09bc7c08e470d3a0a6c01b80e30a9e14d429b83c71f763b4c7d88455087206b436142e79f6619d42f885f7101e3eb40128015079601ac3fa82e711fa244c49a83a51bce092c79342e7804a00541e5822d06520b9a3fac07100d637a41258f2886531744038806f00da01ac3fa83db0d4a0ca4443480f804a00541e58071100e20044028811101e23ee1ed83a51f5d0b9e037806d11ea) (ReplayFast.packedGroup 6 0xe1c1f380be845f128c34e40bf82d603fc1fe806f00d6018401280150882022c01f8dff1b9e36dc22a837f034e039405f8437078e123c28a851b02420b9c37686f30d5e08bc3e740bf807e022c07f81a701ca02fc7c744cd8a4e15fa220c3fd1e9a01ac4018d8a87cf00541fe8387004a0f9c29a83c709461bf21f3c38708821bf205fc6db0db2425c1f38133017e0f5426646fd87fa201c1c3461d89ce1492222c1a701da42221c3c0a3046201ac1c38de30a6a09940b5886d088a10822c5ce7106e911163e3829501da03540358023088a023c1368dda888b01ac6fb804706f6069c3e380ff00c20f9c36c90711f5a1acc6ed81f11b7e04841d08f8f0506362a1f3c6f507ce439a173c0ff21121b8425986ed05cd0f9e1eb8132870f08c429a826502d610841fe806b10da069c34b83870dfa240440b826f06c20a146c5831f807e039418f438780d608c46fb80a300d608c421082650a6a18e4704845d0f8e1744317869702d621b407f837b19921a741c38445097e1b7481383e6888b08c429a84e900d6381c2c5861d122620321c3c06b002a023c04580911bb6362c6ff8445070d187621080a300c20a8c2e8845d06f6011c7d787b90c391f1e037806b1b9d1bf606a80c505c10b9e17381208463028c118880885cf123c29242318842028c1328535114a100401c816b01fe0ff40378061004a00541188eff1de2128c3f788eb078e38bc77484410116038c87b81f1111e3c12118c0a30a6a108407f83fd0462128c3f786fd0dba1f1c17388e68dfb009400a83c7086e03a401c806f0dea409436c86d31f1e01e471c824b11d638d2118c55d0a6a099405184010d2e01bc7b481a701d2108401c80ff07fa035c03080250aa2156c21685251fb212cc048845506fe1f1c84486f50dfa1acc3b0823107cd22962ab880987fa1004404869c912f21241ed885e90133d346b34801891a197a29ac0a307fa14d420184011f663f6c34e8025002a15747c445358146108408c806f00d623a41ff84b91b9e37dc4528801123613f429a480187fa009400a8809112e0f1a29ac2651236249419983310d2a14d440048a588420464036806b03be05c2404c07100da137c495855f05ce24b427b84fb1261099603582651bd9133601f808b01fe069c7c780e50db61b5c84b86b70dc208bc098426584ca038c1fe8071099a22946ab8e4710071a743f7c025002a111c73a426580e201bc13288a51eb643dc4718f2c84cb1b3c47887ef084201b475780ff07fa41c436c8039004a005413284370886028472347ef8842028c0368eaf01fe01bc7ad86cf20e21b3401c83fd1f7602441bf86571e5a3b0c47546dd836a12fc09940a380e23edc36e8d9f084201c44018f9f07fa1fbc7a684211b3e00e440980ff01463af471b86cf20e22364012801504cb3b0c1e340a381d600e41fe80711d7a093471b86cd0d9e1bcc36c871311c63ce472781f1004a0054051827d086e086c2da83c8814701c401180a31b6609bc13a880904ca3c72409c07100da3ad2404c07100da3a5479880ff0dfd1fbe36e8d9f00e205ac3f7480380e235bc08c900901aa13940b583fd01ae01c401280151d7a1fbc1ce83c707923b5c2e385eb085a3ce41258813100620242118e328fdf3f8c2028fd68fd306cc6f246dd8dba01c478146dd80e201b436e87e9034e3ad23f4cd9f084203a401c83fd00e201bc0368f6d1d6a3e7c07f8e37049a0a5436687e90de616043e389231fc61fbc80e4ec3891e048236ecd9f084201c4037806d1f6e3db475a80ff0dba0d841b38ec321951b7603886dd1db201c46b780d300421a742a8905e9f13156c1e346dd80da04641fe806b011a05c403680711d6a01bc7b6803901aa034c03086dd0d9a407437982a11fda1f3a36ec06d00e23ad40378f6d01d2035406980c521ee3ce416e828521ca09bc7278f89013e43bc36e8fcea03b069c07f80e90072018436686cf0da61bcc37090710e1e1f1c09081cf0966123c2c0856505ce149273ac4a3078d1e0e26087831ce93fb68498fce9f5f425c07f87cf04561ada791c24b1e453eb604781f50d653e3e07280a09bfb1a1c195492d922213f448b46f1807e03943784923896e13c427a82e7126121b60358db6884321b40358ded084221b40b2892291fb01b40358da28f7f0c0c3df47e98fd201e2436c92d11fa21b40388e7e9b6709f405149398fc21a4247ec8fd11e124b620088fd084201c449c8e7c91fb10841fe8015004a23f41e384a3100d23f61fe8f4d201121b60b28420900f3d3434e44a58cd61a3a210c8fd094a157c0788071099a24b46d9815d100e10847f183fd00e201b443684051fae3ad425384b71215201e2af8db301e20ff4035880710da100c25a83ff1216129c6fb48078abe03c4037806d004623a42008fdb1ee63aec67d84bf1e7a092c4034db382ba16626cfc07100d637ea000c0eb049a0a5437090890d9a000403c492d80e2248c73f84031d05133603884cd1f6e100c7e148fd87fa01c434e8f4d1f1e35bc20084031fb523a60358e048843157c078807100da01ac6d98dfd0842367c25b891a894b0ff447e84a511d23fb4496840108063ebc7d68fda9f5f3fb449688fd094a23a47d74fb39e9a35a27d7c4031f5e3f0a496c8fd094a23a47f683fd00e224b42028fd71f663eda375c29b0dd5)))) (q (q (q (ReplayFast.packedGroup 6 0xe9c86c91ada0ea16fa700c66b1c0146ae30a855f22351ede3c6878f0fba1edc346863d0c2146a606e82b32349469e1628100a34b1cac2bf86aca337466c2c251a3890a439a8d0c4630861467e1ce8816a33b107c1ce8448a3371e5c3e451998abe183c30a911a919b05ac466519788c610ba8cac3a12061464e2af8584a32318543534e8d865a3a328c7c55f0d5537f6239842309ee0e8424b843b0ede1de26f2c1431bf9322e2398c8a98d7006c01883c698870d1c5154c3185d219b41844c27984e2f9a615cc2b153e2b9427b8ac0985730ac6f284fd151d30ae54a84fb156d309e27e8bc8983b10ac2244c19983a30c460c8c26983b30746158c42983b318c63b84f5183930ae27784fb1855310e62184ed1919309e63584f1184d436e2798a909cf3436c2b08e78a31b10c48c5c46308ca446a8c4c66d0cd6293a8c3c9e5068a29f28c2caa50ac22a8a8c1c95d068a250a8c0c0f305c145fe2359014a2fb032c2bf4393812a0e4a8bdc1db034203bc0b8517981ba032c1705177803602d28bac42322d945ce23586a8a2e303742bf516f871610ba8b1c55b22c545b62b08e791ff145ae2ad81290a3212c28b4c1e106e94536094914ca2cf05ec645491192221f0a8b2d01f0441458e28d91629fcb3f747f284011c0d28761a18a1ca2c704a42584953842e08544a95161842e08544ab44af8ab612ba8afc21712a14576801868aa2b7016c1e449cf8422273a8acc5190955455e1a38a2ca2ab168489b8992a2a70e74089c11312792a1e54389eea2a30e9449f8e259c4a1e8a8a7c217042a252282ac55d20a945360ee81a098270e9c1d28c12a29713dc1d28496a29301741e54ead85d23ab251ac3471469451e1d38ed0a28b084c8025143874e446688c8779092d28561a18347142945061a18bfaa27f15542c9513b8f4e1f6289cc59f0cd24012895c2e90ce21afa892c66914ad448e27c8ade9487290c1a38af6950f0d14543511b8cea1a9a88cc7a11279445635386150c1d442e334868c87330e5c1cc51058be217f462250ff89de13e46444a1d868e287287ec5c90bf20f1a87dc2bb051143e61d382e6a1e71a0435550f1995613ac64a50ef874e40ba1c8c39108c210ba876c473045d439e33f865ea1cb1a0c2f44ddba1ca376a3b6c7b50eda24f2872c343067e2d3a871c33f17152d8619f8b60a1c307946d94e798f1639e286ec4e91ded433e19e8a68a1970cf453750c994d6431e19e8a80a18b0cfc5ca50b986860cfc5ac4b63867e2d8a859c34321570cfc5ab509f94d20cf453f4bab867e2eaa84ec3431801426e17482faa133121401950958286238a728c4f91ca21a42849c55d217d42460e880dea11b18f43454e518aba1f6c3ba8e50845f168c334822ea10719f42d485e8a0eb1dec3d1505d88ca0acc82e50698cfa17a282ec26d006210d282bc14309bd310627c84fb188141461ce85c8a07b40f47fe50358fb61a32819c7db0d21380e7018862a03b1ecc7f6c7c10c613ece2d0890080bf021402f4faf86660dda60cc4f309fa306271ace3509da2b127d6c4870cbd3e3e33a81b09f133b443ed4f55866a05ba7a6c01d04493cc6232863a9e4719f43004f1d8d92127a320c2150c811c2e38581769e130cfc5e140d5804603541364f0585aa0a3a76fcedf1e070cfc1a18b529dbf299476cc33d14f53b3e2c490330d213b0e1d290309d7b03540194eb9876e1722752c77b0fc6414a1e0c3c1043e172274ac0a3106d380e70190529ceb13dc27c8c489c9f0a9c1714e3589ee13ac5484e33867e2e8a704c6750d5530c627b84f909d630c26ffc4f909d62b3a6fcc3351ab1379627b84f9153d376e53b833d14c1109e22c84269b67155c767493b890624ea1c2c1c30709367e07481ce817306cc05c47ed8cd61fb26c5c6651d490d460ef8f08843300ec10c417f85560d42081c10302fd096e14e825a8fa703b43e947d1806e1f42189c203062510861548420977f00fc7c749a18aba441a497c3331bc11f2e07787ca8f9f01943e747bd81ee44922eec0e30f7904560e18114870f17741c3492d80963b7a495c3330e051ac62e886b0924711ac15980de895f04a4257491b86860cfc450491385760dd2488c7dd0d1923fe0f288fe920308542dc48fd8cd637e47fc48f18a0612a2475c61511d30d543b548e790c217b442d48e38a1e137a46cc2131efd22961548246911f1e74391486d805a0064112431386260912406c1f90489040631b81010d21202632e8326900f41d403d4803809e42aa385c70b02f11d5e23282b30c591ac63ab86b08fdf19fc241857509b91fb6277847109891f1e07b82e28f730e9c1d289a08a6b00dc29a453b8b7e21ec3194115822a14ea37ec5b100651bb657686db867e2efa29fc5df1e8514d607187ec8883045429f905e862f070418b810d028a056482f8483070a19fc26e43298652093479144218bc2091a0d7c1af06bd0e1e329864d0cb24164154824285cf19a42cf8eb90d190996132891109e6242a132c4f909de246a117c92f0d1902fe2e88f54814701b405180bf045e23f42018eba845f02fc0518387080208bc1fe82e7201108be1fe840105ce009400a8265045e0f1a1f3c55d03410e1e03580bf00da368a173c06d1e9a33da132c06d11fa100475942318c9e192c27340bf8a6a108413280a30462) (ReplayFast.packedGroup 6 0x131435f838307ca1d743a7833f069d0bae407870b09e60184333812f0d1e1f643a2877d098a0bac174830d0b9e3ab2175c66709e61a3c3ec877d098a0bac17f866723f10bfe037806d1d3d0bae34082eb10ed04be25d881280c319fc424880f00c21c2c2af84f30cce1a3c3f087d90f5a1d1409792630d02208c33e885f0cce0c3404e864506921ab430a85d4825f199c33e885f0d02208c2af84bf1dda13cc34787d90e8a1f843d6812f069220ac177c2ed061104be35686150bb10186385880f0cfe2124279866700e201bc93180611ede3a5425285190fb2210c3be847109810186407867f0e16498c34088230cfa217c42484f30cce01bc035868f0fb21d143be812f098601846e9869f0d4637546e385cd05fe1afa097c647097a0c32030c6670e16203c33f884909e619f442f86811046225c41b868f0fb21df41ef87f100c2130c09785a705de210a2d3c67f10921c2c40784f30cfa217c93180d701a601bc28c8f770afe3bec1ce8fb885df13cc3ed87d90fc61dd43cb902f0b0e00f4074807b0d9a1abc17785a70d7d498e34088230cfa217c776c22d0fe51c2e385867510e139a6038806b00de372c0b2816b1cd23bb408e81cd81d20734852807a8e17234c33f86930cf6034c035833303ba1c2a462c33f11893ee61dc82e710b137162418dc48a07140c7dc4dc58aea139a420c6c7108124464888632926337142e88de88c231e743d98f7f0c22083412b8288922f12cc132891709d624c2930c5e724290f862af83e0a40f02cc90351c78ab6471a2d2c0e50b493bee2a68efaa4a719ec19892528d7b019435e475b80ca1d6a3eac5d10faa02fa92fc1a724451c7638e86d300f2000c11b5049809e412292ec2d5059e037a920c54b2481496e33a86a70572382292cc67d0c561aa292bc92d050d495630a8630a4a7148434c525180b60f1a927c5710b2d49360f6924483c718940f1524b88561502924d2450d521aac1b98371248f0ab4183524586b20d5c06f524383da0dd2920c56b0b2d05d60a1850f02e948fe147828d059e09b2782c0a91e09113e0498099089d48f607780b4a477007c0bb4ebd819e3af2398c1e50e6148e623e848120bd48de19f8a92a46b16b487e439b890a0e6a919c123226148c655b90d915a148be146828f05a209b2916c33d13b547ce8f984ef09f62f2a7d6c08902e13de64b1895f0742258278cc6831f5938ee7bc8e3b1e3148a604c9228a4570cfc5aa42dd8186033c16e4da581ba369235cc0d90d71369606582dc9933070482f4c87805a369262ccc8718b23262914c38b0065486690c8b6d09f62e3290cc4f92431281e1a38a06a1fb006c01890fca44f2b6c19f8baea44b26ec1168c72a44703fc099522185ae0a3a1f0c45707c1487e07481cc8b170b5c2c5828884bb183412e411180da0714088909902893e5e2ad8e5a953f2f5c1a18a9e9ebb0e8421f4def9bde3e5c1268f5c86470c8c0ac832aa32f0ad41214f9f88ce0fd2785c32b06693776331889e8a87378c7cd84011f3d061e2a8848b030e150c8cb85468a8715449018543085e061c8104185830a150a6dccf310861109e30684268a6f37746dc85371e15487623e9202a43729ec19f8b52a43313f45b342f3956e0cfc5c642f185e20bca503c33f140d485e19a813d02e1484624192029bbb48446ee42f385e600ca90ac2b7048500060338000a42718fc24b5211849e09246e2520f8d0e121c179865e92ef25dc19e834312b525de4bb895ca41b0d0c5f8520b96ee074619f8a9e833f06840cf81d120bd48265f8834318553afe0b181988643050c1904c279d7e1492605c4f916012fc66138bd717e213dc6054c27984e13ec27c8bce9e97077c2cc4ddd9e9614dc6ee4b6385ea3bba545ca8b06860cf453a4a8b96c62a2a084c1090216197a848c33d13250eb61be83ac83b7076c84852078aba113a902d05f0331480e2a885408ff30cfc3fc48cb867e232a087c10f09c5480634b8fb0a3ff075406f80a91b6547f619f8bc4a3f70cfc4c64977867e25da8fcc5cf0d7d47de1168a44a3eb0e8427b8fda98cf0d0c5f14c2f81520b541454c23984613ec2778c2e9847308c27a8c66a3e72f2427a8be2a3e329dc8f7c5a11191184e12b841f0c2547b62c9859b0ade07528f5c38907ed47a62d0860ea20311948804c59884631628f3c34712cd244e1a48912a3cb15b475543518ada0d428f1c5211ded30461d38c10a3c315bc3564c11874a3042632c4f318c9477e16983768dfb1a0c32f85af8b5e1bf28eec66d228925261a18347129145162d09144927324e42dc51db88e23ab2514c4f309f228a2700c4f31c014766335866d166124e63d08938a3af15ec353476d8eda1842801d0030d213ab63368eaca3ab1a2c801d0031bad474e31382d322d345a406f4c15874e0e9460a4f999f321e6a51aca3515a1474670491bf0afd440604c9100a2bf08548af51cd8ab647328e7c17b03353ea627b8fa88ecf1d9c3d151cd925e19548e351cb89d643ba8e4c3332179471e094851b095518462d08610a38b21ec31b4fed916e3fb28e1c5a30ce2185c8e0c22d0ba946fe81f846b1c1146f60a58151033546ee1da916aa37315ec1f584dea36f118c2bf4ec99d92183a8dac031091928861a38a20a367108c21d4a87874a2a3250eca1d150d46c606083faa35f)) (q (ReplayFast.packedGroup 6 0x28b21c2c4e902e23ee481481bf021a1a6c0d0801f0cc205e419a806d0cc61934325864f070a0dd44e7895309ba15cc169911f22260ab487286008ae715cc82f495389b6254a4e7c69b0c96193c92e905f0ae6150423084dc870b083481481bf0cc20cd403684e90c96193c1b3838509ba254c05289ce92a7198c93e8952939f3c146c0828892a7254c4e78a3a870b40a408683848f5f0464274804502f20cb40b88143061619843d78c4389f22fe61a18bf88f5f0464274804502f20cb40b881430d3613a42cd92748ee310fc3b885be8d970a1411144c5997a342c2628d228d630934358430b89d20464022817102f20c2c36587af0cca0cfc58047af8cca050c83846cb8cca2acc0a18a4c861713a408c804502f205c4365806d025a192c33086650c9e0bf419a801f0f5e2acc560814109ba19b434687d90e8a0c2c1ba86650cc62ae44b1864b0af61aa492e928718850c2e3328661158219b41a4830b05da29923d7c7af0cc219948624c438cc611ac92e8a2d844634a23d7c2e909d2046402281710d9604b4336868d0fb21d14186830b06920bf40bc81710d36192c32783470f5e137494647af8cc205e417e833506ea08a40b8801f00da071c3d787e70cca39244a6822d14591f9e33186610c011ebe326864b0bd211ac156911e8d974a242748119008a05c4036812d02f2198c330866507a2497c631814102860cd400f927d18ee31c455b8b2d0cda0ba436583f10fce0c2c1a4837524ba310a365cc73244a167c2eb830d0d961eba631c66524fa318a92fc4e9023201140b881790d36136c92f928da05246f292fc665156641c61968c6682430cfc5c4405381d201ea022c045092a014c20c8d6680a7046434d892d0341011668b8053121233f402280ff24be1bd4838812080a7345c694928d0cc6013c11281fb03de088c9458052a51b198c027822503f6088c7acc92d0dee0a2a029c41900a624260aa8d5680a713a432586650c9e138c484890d1ace35bc67e804706f603fc0298f58a517104c3de892d05154a26274926ea50f084c4f152858cc6199463889bb042a2ada8b4d25d22d141be83785b6a50710146b3528183e208de14a8236a4ff447403f527d9a2e160c6be527b88860f3293cc40d1989488e0d99222a4ef2b1493ac34317e949a60159268a4e715ec0d8527184ca24920dcc64b0c9e06f40dc84e0a4df1a6c2cd526d8c96193c0a084e1037a05c2935c64b0c9e01b403884e2a4d31a6c3318665002e026422683cca23f1a6c88f526783d2166a6b9c4b9096e35ca932c6850655470633891c0a4c7185c318524781520a3a29cc66504f10e5e1cb8539086948069008fdaa22b3b4473647b18b42108c49e8f990f36157c3d891149ef7006c7bd43bd8ab20ef4254523d88d6491a8fcc67f0afa1aaa177c22d05dd463e3318f10a2b303ac0768db6a21f3ce422e8f409deb03a477a436f83f234520ebc1d706aa1dac1b781e703c51a1e343814309c52236332888ca04f19ac2b09036a03b012c91e4ff39412276c10a89469f3311cc2d083a70b6e108c7cc493f927e13ec8ae4feb88f236d2478c71921521c4c39b910e88f711ec4784fb98d36066a358c45d0d613d6625c925e9df7038c03e4eed8c5a11ac35542b3856609b274ad2450d5539a62ac84b08fab11741bd83ff0fa9392e4ea8971042e255a6f3c21104262bb24fccde714aa08444fc4de7842a084c4ec4dd5809e4592507c03b141d374e01d807a9b8f00ac1e44bbfa03e34525b1c1a703992c763448608941f093c03c492186fe11541f2491f8cda19ac58e48f5803223d2485c33f141d23d601783c891bb00c40178b62855f08041578240919703dc15482e2870f0e1c37185c89177117c2c2489780ca019c1864893861a20dc032805290f70adc123485f83d615b42cc484781d63fcc03e45878ac2161a41bc309061a06cc09948318aa242fa216c67f0d4e15d4231842c86a718c443d85b683af075c1a9836e905707741b74813a03a183a403c5752421115e22b845f1fd51fd682c824486370c4c1fd91b100620c6c12247f1836a12dc91147d788b63d623a7c45506fe0f8a385c5830356367a0d6c1ad02651a7e5df87d70f9d17661968f8c8b9f146c80845cd83960dac8c785868b4f1dd43b144c583520732261c0eb00f9130607487cf0072201a25ec8d310e10f7e1a181dd11b90bae175884880c301841a7c34f0fea20c21a7c343067a20aa17fc45d03e21f52030c0610cfe1c2c32a82e789d20994097c55b1c950186030880f0e16199c81b406180c2203c385867f025e0b9c33e88cb0cce1a04279868f0fb612fc0da834f05fe2084325888c85ff0cfc17f43838ab604a48ac434f8eea13cc7b0834f067e21da1a7c0a306c201c4037834f0ff208b47348f6e869f0464036806b03ba05ba173c6810cfa199c490888705d20d3c34787db0fc21f643ba87ad0e8a0b9c48580a3110e24840da855f1bce0c241a486ad0c2a17642ea845b0c860e0c24c83e3204e488a173c0a311ea0b9c8b5434f814623d4038806b09d2099420e82e7814623d41ce83b905ce247a17fc8b30ac222ea175c33f116504be030870b0cfe199c33e8681025e221c1748de70fce0c32097c6810cfa0184407870b0cce13cc2b3856505d6224c17484a5108e1f643a2830d025e0d84150877d0146) (ReplayFast.packedGroup 6 0x4fe1c5927a82770e446ba837d0872109a09ac96b067e261a082c66305b2393488b809311d902ee331886d1a5202ec6ab815d1a4606dc3328663027e006401783cb0d3602ec33082d71aae05940ae859b07fa0cd417e81051a4603f409d8dd306161b343798134827f348c16b86611aae0cd417e80bb02ba041c08281b7027604fc6828cf71c82409436992831ba506de0748d16827f0b5c3308d57066a0bf405d816502ba041469180fd0d3604ec2028dd30d9a1bcc2cd830b026b04d467e413b9aae02ec086c1651af502ee168802d021a1944327813b022e070432582d70cc2348c03981b702de0cd41958243038602ec34d86650b2e179461382d1005a0434328864f0276045c0e0864b05ae19846918073036e05bc19a832b0be6090a086c0bb027e054c0868fb8827f198c4368d291a4600ec07e80bb05a200840138e4d027e00bc00c802d19fa333c36686f308c2103c6b786dd1afa118c2f98d75048602441bf86571a6d118622980630cc6198433283cb1ace18e43028d7f0b961cbc6b7846108ce17946ba8d7d1a6e06d41518490999f348c01780190cc619843328dd321ee0ff469b83cb0c0a1794647cd67060f10046b7413f81d2345c0b58d56817704fc6bd40b785fa02ec05b81b3023e358c18a8d38837319846fc413f9a4601cc01080270c96193c274830724da04fc0dc8e4c860f348c16882d709d20084013869b04de323c2cd8593060e119c6ab815119da007c6b784b919f9323e03986610cca30641fe8c8f0cc621b4328864f199e045c0a88d211a623392667c18b0fa2333c6688d318616007a647c4e90cc621b43308c8f0616485c6904d2380320b6466480890f7a106c6ab866310da1a6c0b0816702aa449c685cd7b1a03323c1858cf30972349a185c6610cca0c2c68084eb09e62b02680c30b0cc2342c942430b8cc61984185928509de32ac10a89d08617198c330866509d613cc1854c8f803e33b217fc64b0c9e138c3318d211aa235746ac8cf51aa634c41bd84b90ba20bfc5648215191d33e625c84b51a0133ae67c8d7119d635cc00f4d118cc20cd46614d0b89de2b9263bc6630cca0a348a48c73806200746c14c678d36198c33283c500ba11341c583ca98c742243ad800f07c507660ec8594988725748a7899a97f303dc543c051011128ee00d8031079528b619e833f1069254e2ab81df224d249606780c30126025c171828a893311c427784988f5f108c764852a8e9f0a7435e46ef86862382129c25305f51b2e018802f05e90356146828f01aa445a358d15d127915060ee81291fc110ae21585690a8115ce2ba8fd2898b198c36543eb8d3644a218bc3a712790b9e86f85dc8237046c56041b989c2119c27141ad8cc619843044141812e024c145881c82431f9440e411d950e2aa208dc3a7156101160148097002e024c6c1881c803f011400f8d56808b047427486610c9e49ac1738924803f1bbc022801f09d20464325864f023604840dc84e307d615ca090c01f02360db408e86650242319c08e8121003e046c1b686611886047400f811b06da49da090c6610cca048208dc11d0cc2199408d831702430504559411b8dde0114274864b0c9e046c09083eb09c5048600f81dd003e04843308bf9023a13e493b41218cca0774633411b862e007c0b386ef098a01143328cc90072273c03d86cd0de606b4206811b024106b62628039139e01ec36686f30eb21314022811d003e35bc67e874f01fe1b740d68d751afa341c29e90148237007c3308495023633dc09a922305fa1ac46af4317803e059c66486610cc61bbc27480450c9e192c27183ed0c0218bc31d84c50072273c03d86cd0de61ebc17e831719f91ebe00f8661066a21ec1b0836912a61eba4e7c0eb1a95254e36686f3244633f23d7cd471a6603ac1268e37052a43d416646ef823a007c33286611856077490645738d3603e41c985728d630da419a45738c961944330817f06da444478544c5803e07741fe8661023a1994904431781fe04d2185cc7b042a26fa08ec1df003d011600f81511aad007e274869b0b36047418584e9023201140b88661003e050c0a0cdff1589007e185811d092a007c27c8a530cda198c56e811315c1007e2748661023a19946158045023205c400f817906160c5c26283fd00da2b3c4b88cc9027e05041278661066a345c6a586ef139e341a262c6630cc2131427c8aed12e2084c4f944c58cc625a456e821313d10c5e08e830b023213a402281710cc6131418b8a2c898b13a434d8661028637fc2cd8ac4862f13a434d859b062d0e1602e8e6307950c5e2748119008a05c40bc830b070a125400f8661066a046434d86630cca06847dc8fe1015202bc81483170072331465e8e6307990e16330811d0cca30ac08c84e9008a05e419a8361061612540b8869b24f200e40d086630cca3ee47f080af2052136c1f483cd09890476185849509d20464022817102f21a6c33186610cca04743d78335003e0d840d08fb9205249bc1c285731fc202a4057831709b613141c483cc898b198c6928d6b1a2233141428225035635240fc8707049a34d218bc06d09d2198c325864f09ba0c5c6928d11198a35941418285044a03a469e83751a9207e420182931c7a34d43588d6c862f0d843318665079a0f1401883fd044a0c5c26245738cc6))) (q (q (ReplayFast.packedGroup 6 0x104659f84110a1219b459d8ba506aa0cf45fd4509967e18ac208862915a245043358c7f23f228d4493880f22d11046314862b0cda238446f888b23b22c7c2b6841107da142426f871f0df1237e315862911c2237c63b856d196e0cf45b54cb787da142482b4c778c5618a447088df0cd60cf45cb48df996e19b42b688df082215b463b471f83d21c7a63bc88b11122c7c58a8509249a1662470c5570c5218ac3368c77196e15b420888e11116222458a924d0b2d23862b688df91ae238446f8eca996f19ac5cb833f158531de314862b0cd60cf463b8411172d31de35280a3117e3b2a59fc66b0cd219b459f8c9d190615b446b8bff067a2ea2639c1c3236d0c9632a865d0649319e16b837086a7167c1a94c278316499c06f44b780de12da1dac3b51cd12f8e27790ee941f044c4fdc39d134124d61a08a6a861f0ae418746fb81da1bea476c44b2056153c22847cf866a1a5c0b847cb8192090225bc1f9096d1d8627984f917c51d3e1c483f28e1b0a4c386427f854e09fa390c2a712691c5e15787c505191c3613882ca8263022483581308df70a64372449188ba0ffc1bd86f486ff0e241bf429f8356124203fc24d0985001639090850ec21b341f2800500fd097614f825c8deb1d6c1f146dd840e09b21cfc0eb141d09fe13f82e0847711a41fd4009838a0512003c1b300ca0c0c00386e5214242a4006823a800f001c004839e8d67021c07d469f8826179483583f48bcf01ac07b80de8ac706a414b86e0853b023c14e86e4896f3bbc83c4235801a08d21cbc463072d11862f7881686ff103429f4379815206821a6c1e30c750d167ed84011c090bfe60184f917d10a6e0a48341068a297a102c4d309b24162100c59f0bad06e619f89fe830b061413b82711c31061670982751d21053e2a8818482930d0c1a3833f13f5041674084391c2102de05b8f17052e3c6a05bc293053a3c82042c031040a43f41e6404b816e012c0428cbb029205740b58151196e332c65c801f097212dc6638ccd00e204120a4c0b719860216025866105ae021419a8d0d029205a40dc414985ae19840428335009634340a78cf502923394035801f097212dc6a98d5b020b06f40824085829201ac025864b0ca208040b3816d02aa337468c8cf1010a007c25c84b70656344c68d81c9020908060258d0d040205a46ac4201829233940258d0d00d6007c0a7804b1a1a192c3288cf5064a12e425b81bb1aa6356c082c4670209056e6958cf31a4e080466f4149809605840ad8d0c80970b5c330804b05fa02ee19a8d56809702dc66480bb0536052416c856300964304146429b809e04ea0a4cd57016e33240b08ced0176072c6bd808582c20b5c33083350632007c259869b0cc219942cd8c19010a04ec2098d00823f11a408f413b8cc644ca08fd2610bce00c41fd40bb823e02ec0a4815519ca072c05d82d70292055c937815505a235640e5869b1a62348486181a0826f069c25c8136823f02dc66440bb816e332405d8d5702c2047a098c01d07e9047e1378cd519da1f7c67e40bb817618e41428281016e192c32882d7064e344449687cb08361c4408f83fd05fd02ee1408639050a02dc66487110176047e025928a8177072c34d86630c9a192c33085e90c0a449c05d8cc90836342a05dc16102ca107205bc66105ae04ec05d82811aae0cd417e8131062a02dc07486391a6e047c14d82a31a8502de05b8d16826302dc68b8d570262056467e8d570262059467681a701d204ec1a686510c960b5c3308d57066a04c40ac832b05fa00ec33180ff0f9e4094369807b07fa181431c85e51ac235fc6b7845d06750d3605d82811a7d04c605d82811a7e02ec039866105ae355c05b813b05020cd41a6837902e2063417e826f03e60dfc6878cf10262340a1bfc0bb0cc20b5c6ab80b702760a0419a834d06f2358409d81f3017601cc33082d71aae02dc0b8818d066a0bf4137837f19fe3424098c1311c810dfe67e81a9017601cc33082d71aae02dc0b8818d066a0bf409d869b06fe367c3869097026e109e2cd830a86ff06a409d81f305ae19846ab833505fa09bc2c0830b026e1bd438b825b1a0d0de617e814b063233746718ce719c203a414e811e869b02dc16b86611aae0cd417e80bb050204ec039869b023205c418c834d0b3634c21a6cd191a8234e4074829b023d02de0ef80b68677023c3a7418b8ade06c205bcd570cc20b5c0a8816b02ba0cd417e80bb050204ec05b8cef19c63364185818b19b6390408186fb067641b46738315069a3382098c6f50e2e096a05bcd570cc20b5c0a8816b066a0bf405d8281027600ec0318d311a8233fc04781f301fe02dc09886f50d660de43318665015e02cc1e68d6906f60df46b883911aed02ee05d8426840312e400f40bb8276083414680bb0d36198c330866507fa18e430285cb19aa35fc1bf8d3700de179410082af1ade0bf420084031ace35ec1e28437089a48a402d8ced1aae0c640b58cfd0d3e345a1bfc0e3049643dc8398f56836f01741e6413b86fe34a413f8c730cc61994137813b18ee01741fe83cd086e33540a3c0e3028d04ee2308d2904fe0dfc34d86630cc218bc1fe86050c72172c0db8cd51a7e11446bf8401053e04ec6b7446186fe109e66a826f0fa104fe02b86630cca04fa1bfc2851a5106de1fe8c671acd) (ReplayFast.packedGroup 6 0xef432c8e96876b14641da4d738cfe0e246a083f49ae303d48964d6d8ed648546f24d6b802e371a6b2c5a3238105ce19a817285ef01742e382f69ac7038c7514d5f87fa01f26adc1170b5d0a1e17182869a932de427c8b7e9a87194432e86dc9a8315ec0524d3d867e2e1a3c1cba3067e2b3a095c66b08f215843c14125824a04ac01948fd8d0623f2029c03d00a5346e0d3921e830f00b40c34ae981b22ba2208c58108210a6e137829a8857152c2154d0181d63bd2639c2d705112bde01b8efa8faf12d43eb45558aaa3b5257ac67f24e506fe0499268831306fc0c44aef80d641220c3c019030d2ba61ab91a895c30ff471a4ad78aaa449a37fc53d18e508d684b90a9046a1bfa221c0570716110c1e44acb81ce3e7255ec53d2035202632a8808868b2af41a2840307fe37da55ecfe31fae10146fd4aad8832268254dc2b5048d29662cf84ef1a0121ae1d384f922291f7627e85850f261e543ce87dd211a2322434c5191d6121961b28ece8eff3e2434841e983d243323b3c7671fed159e2cf91cb20ea18aa2b2c67307b6167c11685d68877156c82341e983d22b843bf8acb0aca2ab421d85610ace2b5a21dc1e915c2219421d8af70cea1dfc56585850f261dd48e68ef7157a148c8ca8a9a90cb10ec57b867521b9159e21d883115ed159621d909315ed10ee0f48ae108762bd43bf8acb09e619ac34587e30f2e16142b285670b121f84363836110ca21a43188637053241ea3bfc77f10d607a457084f91a8127be0f0837685df19c4177486b9a8207a457086910fc21f8c36387970b0a157c21d8af50cfe4954353443b93de10ec433c1dd1c91161e1998854887727bc16b886710d6161c56b85510d3a193c325843b0abe480c7988e950d4e3c14617896d83f60aca21dc1e910622bdc4468abd08762b2c69a8ae0913315dc0d8458788762b2c68d81e913de2b842b088990b0e072c70e88550d4a2ba457b85f11a160cbc4b68cc715de3ddc1168a5895d307a45708d350a722af244cc43b1596346c4f787950fba0d5452c81dd10aa3ff469e443b91322a6c21d877e913307a457085fd15ee226427c877e913327bc16b85f915d217f457b85f315de414c2cf87db0f3a3dfc2db820d073a0a3c0598aad228e2af423dc55b08f510ee6a08d4308762ba444c90328877350c21d87db20a617ac577443b9a8610ec6a48aac88771dd43b483a10876436420f880715ad35266a183dd157a22645748d478cc640226a1c1e915c213f46a0c92b15ed34f61998af69a0334048174d358cd634ce27c90369a47021c05480fa9a3707a457084f309e22bdc2fe8a9a9a27153c85f4d0f88fa0e0a0f4c1e91f162bda682c515025d07a60f4855f0ad62b5c2b68acb08f219ac4f7868d0fb61e2c296817b1a0a2af42a9856f0ae2219c43590cd24ba07941ba819d01524912682cd05155a07a42b68acb0cd613bc34787db0eea2f8c5748d098cc63f32682c1e90ad62b5c2b68acb08f219ac2af8555200219943318abd15d213bc34787db0f163b448ce852a99cb04648e74a1d8b3e1b1667286308b3319dc77b451d8b3e47020f4cf4b03d2148457b41e983d2296446b90cc83d33d2c28e86150cda07a43628af48a3b07a43448f4b1d4e147c30341e990ce21ac28e8a1d1a0a2bdc7c78e09223616640f4830e9a0b341450ec4e90a3a3aac5778d09155a287454d85210a1a145457b8acb157a3a948ca4d059a0a14740ef85949a171a5c42a4d098a3a077c2cb4d078a1a137a682ca1d153614742a985550a962af45568ad709f60e8486c877b0fc6414c7558aee9a070e9c8778d01a0ea16da50ec51f0a3a164c2a98abd227e2ab42fe8af70be617e457790f915d1165e2aa85968eff411455e451d8a3a18ec433886b0ae215bc169877e8a3b155c85d84e90a3a2bdc2af856b0ada188456b8acb15de11e468087d90efa413c28f8a9a8eff393450e451d8ada17c45658d030a262af4238851d153613a42af8aef209e1dfc3ba85f71d862ba2681c5fd1536340c2fb8ae89a072b2c6818aad0aaa42ea681c5f115de0f6c2cf866f11921e6c3d385d712da08b49298a589a0315b42528aca93df434c4f741ff83fe170c68a4cb9878a0f2c02b901691e309240f8827d01ce010447845b18b6209b20c2ccb9030a385a67bc6cb01811ee619788d706aa1ee2679c59f0c5533c63dc86aa94230cfc5084ce785da1f32672c7c30f324702671c33f140133861e884e28e070cc43814cdd89e6475266dc55b0341336611190eb0449314e7d08f3b04923dc220bc4170789305660a8c250746314a668c33f1315333e8fe8af8953b2dd419f8a9c839f069c0e74707834e1c1a666d24523f2078a663c5e110f532ee33e856f136718a435347b986e60dc491e86a884131ee410489b29973026c0c28e8f04fa3a8213ac09b04ea38ea65bc0c107e531de15a8ec6967f2a5c4d3ca8d074e2a3a104c2090f720e844d347b98f72082259dc32d217928d633e86aa8e17403c3554705849e1c12029c4050e164294029492780c6093414a90668217042c84c48fd8a1e44ba470c4f311f9237e46f88e11b5e092c77548e1849e09246d548df9dca36a41268ee2911f072474445b98f3a1cf46bc85b88e3f156485f462b874e16da208c4110cd619b43338e9d0d522cc41aa8b97067a2fca284c88f1bad)) (q (ReplayFast.packedGroup 6 0xe5675588d7188a2c841a7c5a307bd0ce619c834f07290f7e17686710f3e09843da9198869f0bac1a7832907be1fdc85a432996d61fdc5b942eb84ca03c42e682eb0652181431088e90a5630e460d8c3b18222c7c2d082ed0cda21ac8378c3308e24794614452b8c4214ac1a08e1d143d14ae295862111d219f43d88b230cda21ac61f91e5184638748d78a23042626a2295cc4d0b4211cc1d3893d0f621e6c33386810d7e0bb459243cf8b3e0bb4338906e865330d460f8c4908e6311c2118329188a188475588e90ee6157c590903d0a550ca62398c490b4619a4194861511d21dcc5908ce71cd90ca621187af0c1e157c3da88d70f3e0bb459042eb8b9a0f7c2e680f105d60ca41e78eab0abe0cf47cc8bd4879f0e9c19e8bd717aa2f4c6d78bf123e61fcc21183ce85d70bac2e64773989239d42778c3d1d3a30b22e6c0f116de2d9c5b58b77074e11cc5b984230ff22dc43108eab0b9a157c86c87730a551fe61d38a5916d219fc3d840f181e20992253c01519e20d6425392488bff005433a8cf106b2446c3148e95094f49744f740f18bfe1fe491b85ff01e2203c3fb84a70ff1203e2ff87f9100b0cfc0f440f18bfe03c43fccb7316de2d9c5b587f7874e108c7cc91ab079d17fe13285ff09791ec621183a70ff117fe3fb92370bfe1fdc078833f074e19f43d881e88ff33e6401083ce8fef2dcc5b78b6b16ee108c1d38473079e450c30a85cc8fe7185474e472f805a46d22ecd147206517365b3921909de3a745b4450396de2ddc57e8b6d0cda21aa25ecb67094f0cfc547433986722d921efc33d17990e561948b66869f0bac5b74339867a2f1a194c33d17910bae19e8bd084cb2d9419f8a8c81e30cfc54b40d38ad6164a05ec3552179028e2a5856b09d2164a038c57509c1018607c8e4e802b0d3c00a8333002a398c03080a30d32148c402406f88023da2036c03b0e0d005600a87f30ff2005600a8e1880d71f8c3cb87e10d8e008e2c286310043157c8c84015802a1544734806f069e0cb40308015101e008c01088711086208c42784f91ffa1f6c3ba90d9073a09942878849004b158469a402380e201ac281851901a6129c20e402191a639a400a869b00de0d3c19680bd00c201c403680250042008c2af88e301e2123419440bd869e39a4037832d101e02f4444890f0cda34ca05ec34f002a39a40ee806f065a018434d880f004a008401182eb091a02f4194c2f50cbe167419f88ad10ee476c45942eb80da01ac287817102320cfc456887709f20ce2037c06f069e077470f406f802a39a425e834f1f1a0184407888705d61a3c3f1879700de1464194834f1f1a221c34787db0eea01b4035816f0aa2046448c88208653072c2c4406f869e01bc036806b02ee17346f742eb901e01b403584e909e605dc1ef8848802b0e5400a40d789e6409a069c34f01ae034c036806b02e23b5c1b488c084cb01c4035841c818b092465f40bd922e49c200ac34f03ba12f400a850f24d61a7200ac34f1cd2363c17580610bb2221c132868f0fb61f84363888302ca068406280b31cb600541b386a90c2a241200ac015004a0f34037806b11be1fdc71b8e69101e0ff430085cb017a0ca4421883d10d62162194c215118902f603580bd065103161a78d8f1cd20184062836710361a7205ecdbf069e0d8403680e9007207345b180bd0e5e3a4a40dc06f00d6198c40d8cbd1a3a093468f40c5869e031435482c306e9241615d834f05ae02cc34e86630c66245449b91471209220e34e806f00d60054011875f199634e41258d2a85d739a42ec880f00da01ac70f817702de13a408c84bd0d2236443ed88830eea0baa6c8cffd0fb61dd417588219042210a175cf6105d517662ec834e8fef01bc03587f71b7636441248d949b77092c1278e669b1f0054011875f0d391fde037806b1cbe363c1268e60865301c4037806b06521fdc6ef82491b7539060f58e409cd3147c783834e9cc714841a7806d00d607ac0bb4e418a3e3c0271bc34f0046162a48cd043123115362a68ec09c6b19a430b89109c6302cc14749bd8ef2167c4de4e1f80da01ac28781769233126448c4e19814620126fccdf91e51385e29190109c2719b44884df98ba23cba6f0c24f1ba1221e335866d110d356e2ad84b0999b0d748fc4a2b999a49143954a29945228bc2778a2a996313e44f14c75967e2ae41d08aa898d3391c0738f9498c732c46208c749007117c22c8fe884e309c471846f5900631a437b892d1ab5002e631800b0de9374e0d381b31df931a66348cb3901a07e490a91970ed50cee07f833a994b0cfc5594c939966324c6528feb18c131a60278c6899bb19ac66e4d5ba1820a2a64dc65f091612240194c7d8cb2356a634c1f9210d2bde70f8eb693872fbc1a18abe8e6f13bc27c89c2867706cc19d4701809e08922ddc5a30c2e1eba204c59f0ef21e843b287ad0b76102412585d68cf70cc433d8de08d3f0154112429798d232c464d84eb18f908d61818701052e08d439b407d80fa2bdc01c8e1081e313a407882648263104c34f85e5006204c406482429247025c491430f86e20ddc0f3830e9b8f167c10a85ba9b5f19a435847cb8f9602226d4c45d0e5d367e354923d0d5536066c081989b0706640d08551193136067af81889af313b481885a7080d35de2cf88c8877b) (ReplayFast.packedGroup 6 0x30e461ec9e30682299261cc34719c530d6563834317ed30ce6188b61151130c619e8edc985b300c1a18adc985326745ad833f1505309e5fb849917d1308e15591809667026c21f4b2d82e640a40cd42e5850a0b924b9c66d12e52b5e0f58ad696532ca45998b2c965313e42798b28983f294c27c8a4c983713e42778ac498232b8c27c8abe966b19ac3368b3497af44744904847852a211a5eac6590cb6194c08b81c5838e07143554bd38afa3f4a5e6d0cb15092f1e19f834316b92d1e3368669168d2dde5d3856117352cce2778b3296eb2bd43fc80c703c217322acd0ff0ab12dce3369124907b1a9441e4b378cd22cda5b7c347068229b2504c4731b6927d68918aba93d72e045cd8feb174d27664f58341067e27624f5c9f5068e29120e4c1c9038a137a14dca0914da0d044f5414982920a6c91689dc966f19ac3368b3696cb282c4f64b4f884610f2485c90b167d2c3e52d833f161d2cfe4f8834114e52c962af8f4a9647436456c4a09867e0d1c504415f82be05941b94b218ade037a57ec23b0dbe1a9a39bc6e90e6d2a5e02a8059034129860ed81a094b3071c1954a498cb616b46b64a2b8286341a511c35b0c4e1daa4f6c9ed068229ba505c347067e282a485c347121512de6f2920f096d287e06c80c705c126de668896e8e6f26dc12144ab8e6e12aa4fec4fd18c527be1dc916a93bf26641a18968937729f419e8a66936f0aa414449b3867e2aea4d4cb8909e62e324d2d22b14f91d863b08bf509de2f9a443c68106ba221a4cec33d068629b24adc99d068625aa4a3c1eb224d250e4a1833f068e251a4a1c95b0682250a4afd15f12cd24de02b81a09247076c06f85b71a4515666328c70895726dc27989ba877f01540cc43b186862592092c559077e12ac25483b102490efe2ac847f0a5604941df84b08d3f0a2434f828a8d73012c35c4919803202bc6c1491791ae11ac47440bd865a02f2069c51f01a515a62b488fe91c70d5447146fd890a1bf248ac7451861243e059855d0339098623c82608bc703042f149058afe1c2a0ecc57103b123de33f85750d5523ae524833f15f9238e340832d1035237e77686a891a714ac25545af8cfa16bc32f48cfa2e20d7a462c57b01bd067e2ad8ed7095612040cf48c186d62082459c0fb0f3d22b67878df69153391c7dd84391f61222640e879e910f15c435548838cfe15ec4d948778d5645fc3544871993247e482f40a38a72028a36ec3570db9216646e83c8909f436c54a4329865225e2424c289051a210e07982e290831b2c65b483d8ae220ec92181e290770b6c41d47f995ea1fe241dc2d303c64782069c55701a5005600a8922904f005464d4823802a31f2187c015061d208600a8d9e824b0054092481b802a33c2085c0150215203e00a8eca8b5f00542d746fd802a1bf23fec015184d1fe600a8a2a869b00541a647f7802a45a23f9c0151ca91ee600a911e83af00540eb47b5802a3a523d7c01524b91e7e00a924483c700540f141db802a076a3b9c01524510bc600a82f08dbb00548ff460f802a474a2e6c01523bd16fe00a882682ff00540bf45b7802a39320eac01503a9155600a8da08a97005471e42d3802a0b4a06fc01501bd00ce00a80328a5700547fd42658f5247020a7c7b30f5103c6162863681a700548f640a381e220c405180d3079e0992051c0151bb6034c07885510146120c33f85750a922bd44038eab029e3a541c888cf03c21fbc0ac91de814703c46ed80a3067230642928551078a1a746b4833f167d140e16d863a867315ac47f42eb978e2f8c5e5426584ca028a069c609106203c2051c0f10146344c17580a31bb625e40788b6716de2d94530821501a62db41d389790b7e1e6c3d187a70ef6472c5b4857511ae2bf488d8eab0c2a14745b842eb81462d9c5b780f116ea376c1758d1316c90bae33a80d316da43741d38ed10f261f042c291ab0c61034e2a582eb01a62da4274847122862dca051c339014629841a383cf13f910ae1d3886b0c7a18fc71285b686732ddc5b780f116ea0ce4051842b15fa0d5446b88e90abe15ac2ba861516da48645b4866b21621a2c0e587e110820dd2215c54f16ce22a43368a610d1a0d1c3ed89fd0f3a1a74059842b16da3944321890112f110ae00a864b0c9e15ac21585551d29028e19c8b7716ce2dbc07883c516ca0e9c05188d70ad615d490c85251fb5028e5bb8b6f0a062bf433680a30a17451c73644bd842a1ff21efc6210c090f3e804864b00960e56718882f069f07ec158c26d05660ac43544339a1aa2d3a0e8c26503a10ca619f895e85d7142c0c9426586820cfc4ef41d193fa0d1c53040f183a2198480480f083a312f46ed80f105d607440788ddb05d60cfc549833f068203c4239883b13be02cc804864b04ca394454a4265802a0992175cb77002a2dac23988a914c20d1c4fe80b3201239443258b6d04cb07946d980c701b615c474a40f184ca12f400a82eb01e20ce48c68675078a0d3c194839511ee1ee400a8329072a30e42d08675134a23dc1d38661163e17c461b83cf045a21fc23784710f361fd461487a71ece2bd451591c10192183436e8f44872b0e9c3fb89a9072a2c8c197904d06aa13a463391af0426288a1cac473079e17c4625434f986a2dbc623847308460e542af91050b460d3c3d788eb1641))))) (q (q (q (ReplayFast.packedGroup 6 0x27323f5d19b0c6d1d2e156862c8df70d2471391c08d830e948d68ec280433fb40108fa88d7f157c35346b1874235e2321c3a107b635e2315cc4113fa3092286c7f305e2362a25dc79d0f6624f48ce91e885d704a4175438180d20e0425d86c08397072c2868a47067e2bea2a6cb01160e2c242158afe8a1b0d0c19e8a4480e305940a584830cfe01c226fc6430939072e0e58b5e888718c42c485850c6e22ec14c81ab20f50c5e277850a8397072c6a38149039619b45078c2885ff16840898c4b1bad044608884de83970bfc0e5850d0327155c0c942ff8cda110c0e5904505fe1a343ed87b30d120d0c19e8c2b0a9a0c5c6ee85ef13ea18ac27c8a6a8c571a246158ab50846218c2fc8c108a9b2a8427c8aa6862f19b434687db0f3a153427c83171859153619e834314c90bfe22181cb208a1a245f8866d05fe1a346ee85ef208a1a245f887d90a9a13e454086b1180915363f087ad208a153217fc66d05fe1a342d087db0f3a1afc27c862b17bd1afe8aa8a7a88871afc2218343103d1afe37d8443067a0d0c35f8ffd0fb61dd46ee85f914c61d2c56887eb15291d2e5348dfd1bb51bee22186fb03951afe22181cb0df60cf41a186bf14c51bee19e8343208a299235fc66d0a162672358c5a3225611cc5fd447b900e0e443f744438cda1a2c3ed87750fb2110c0e5847b118a377428f847321b21afc2d18a5f0bde376c1d08a79067e2d4228fd0ab14fd14566d385b7248e037a23dd0452435110e0e58c290cda1a2c3ed879d08f50c065c08b9b174e2ddc7f541cb8a3e072c358830108860c0437d84ef09f6254c54843018d6e0c044f7884e860313f427a8ac483971ac468481cb0d121d2c292893e83970c0435881cb068617bc19e8a730cda1a343f086c724c6145456f486995662a3c1ed8aba86031ac46a3874b0d6219b40e5868d0fb61dd4344851f1bba21a42f58301067a21aa180c66d0d1a1f643be87e10f5a2a845518a8d06022aaa435c52510d6108c19a8fbd23423f24535856114cd21ae55a8ac3232a2a4a434c5f90d6121964968711051d207e336833d18621454535474b9f2e1ac60e585390d620d0c3a58ac709de2ae23a5c66d0d1a1f6c3d9879d0b42044c802839d041a1bec277862b1546184c8c346fb956613d454789530d6f306c55984f3156d1ac661485390cda072c34687db0686475410686b1073a1ecc2d0833d0292184c435451f8686072a28ac8651c45126635b86fa85d7077c2ab81a1015e3f8468285151d16356a0e5c1cb0cda1a343ed877505d6110c3a5851f23e612642ab81df0336068422191f3029240a404d87690cda1a247f0837910d2207c5e58f5d17b5207e3ba8471205e207c8284869a25a3d5240fc59d118a1f3224cc66d0d1a1f6c3ba811909323c745e58a7d073a0e841a38bdb1342284a28fc55703be1a2428f8b2d023212644d2474ba436110e2ab81df02521454434819b1ab640a41e1917b1f590bae336868d0fb61e2c3ce81cb03be110c40f8993132a0bac7f0814885d747cc3ba82eb0e9526560e5855703be19b434687db0f3a1e2c221881f1326066c81486890a3e05ca4c9c66d0d1a1f6c3d987750f3a046461384990b4224f46eb83a717b6312c63e481f839619b434687db0f3a1e2c2218be90cda1a343ed879d1bae1dd44ca8a7a8887155c0ef8d050252145440f846f0336356c0bd839d127a2ff4592852c8397072c3b084430d121494344893f866a3f0a221c4430396486c4d284710bde24fc2388a85118a08ba49fc5ef05d20cfc1178b5c8a9b17e45f789930bde470c5f544438396110c2a6474b97d22fdc5e8919517c10bae3ba879d0e9624fc175474b97b247bc5e4454d8cda1d8434587db17ce2fd460184710b42339c5ac44438cda072c221876102921a2c3ed87b318c602cc5f48bf708e23942221c1cb0ec230a4336868b0fb61dd43ce8dd717c60be419f8b530d161f6c3ba850b09322f6a0e5c66d03963fd481a916b073a343c3ce878b127a15320e5c55b1cb619b434587db0f1604a42218ed71ab60e74358854d0396300a2a6d1bb13de2f846018bf71c162ff2221c51903963e5c5e78c9b1805072e2ad8e5b0cda1a2c3f187970ab604a40518c9b17ee1d2c2c480d70abe072c5fe81a10a9a110c90e4c9b8cda1a2c3ed879d0ab6168408991ef073a12bc23781491d5a441c53c4c7d94fa0d1c50948c585d22312638c8a510f618ea4c8c22d1509211e1268846931f168c673486b94ca142c531447b927a0e742d0866d131e11ec4c89137150229e44358a7a9323264c2858990931f16844c7913723e229e24c7c99123de263a4eed14f1886084c4ee4be394fa29e45f18a7a932b085417c899309322652633cbbb0a162e0a632cbd908462f9252fcbc7150923161768a5e8afb15f4462430188e219b41804c63a3aa16843588c4b841a0e7430947ed8152037a180c5a3045e0f6c2eb83010fd9075e19681d6885713e42154c499ae647aa095c4f3025502160fc8084924f19fc6a04187805e061a3a6c28f0e9a0a32478c29511e11c16075892688c317ac230456380761c1213ac2bb04e90a860768562810b006c04240078542001a42fc50d10bd184e83b8613240d24fe49f863f22a1311e7778c4580b60f3261fc65f1dde12849284acb81162b2a4fec68913f925264a491829873) (q (ReplayFast.packedGroup 6 0x205c2f786590ca604d410390fb1c691266857868d0fc21b1c3ed87750ed218bc1ce84990bde498c09a44998d1225e419f8b3312c1116e331869d136e488491a81950b150ea61d4833f068e282c9318a0c875307a493189ec841f250c0dcc53914ae263c33181b9041e3f3419f8b0c841f295c6ee81b909d2072c4c782e91e0e18ac2f7820f067e240a107c4f9195e32848768cac8373295c4c781b90b9216a4107833f1311083e336868b0fb6263c17481b90b9216743e685a90cc619646ee86530fea1a2452b881717a23f342398b79041e31745e48c5a841f11dc23a847108e619b4174868b0fb21d1444b87e30f2e1f8436387db0eea1da439e845b0752124c17d820f0b1218dc31885851c1e06ac45d849896f3327c5e48c9c88b7127c17c8f0d1e6e08b42878c8283732f440dc898f0cda1a2c3ed876914ae116c19f8903176a2de2481c5ef1311116e0e5839d17a237740dc8f050cda1a2c3ed8775205e436422d8c5518ba240c33f8bc918b62f3c3dac8830f69116e336868b0fb62f440dc876914ae116c4c7839d0cda1a2c3ed8775093e0be452b86890c0e105479e4bd1839606e4331898f1bba19b434587d90e8a1f6c3ba8a5705d21a745f1839d0b92196432d86530b5a16a4158923f0da20a240c8819717b60b3c08b8bd111bd2e965d290d917192f8e19f8b93975a43645c94b0da43217bc58684f913112f6e2d687f3015e48fa19cc33f135106e64c781b906720cfc1a38a07140213e45ed433994ae242a0dcc3390396263c1a381e50aae2fb4336868b0fb61dd43c590d119c606e45f18a05867e281219cc98f068e0ce452b898f12162f6c274847b14512f6e33690d117921a2c3f087e30d8e1e5c5038a0b16ef19f401143398672072a52bcf97246a295c68481cb18e63774136cae904d9295e331889f0bd6263c52b82e9068e0cfc5058a0521da280252bc98f068e43424c7c66304f207a452b866d17d234246ee8bf50d161f6c3f087e30eea1b1c3cb8b7717de17bc5ed8bf1157e2b645398af108e6263a5bbc689155e2a845528bc921b22ddc5554bf58d1230ac2f78bdb09f22afc5e48aba97e32f24011858515aa19fc2b08ac897df1a2c3ed87750ed21a2440b839d176a2c8e5918abe9667205c635839d166648fa5f4c1e914ae19b45f48b3f179227b433e89350d1a1f843f18e230d8e1e5c15f8cb100452fa60f481cb0cda2fa45f6c4e91e0d2fa634587db0f161dd40f2855706722fa45f5c9e10682298a5f4cbe917c630f25f4c9e7068229a25f1cc8b19ca410a52bcf970396198c91a8a5724423c442c54a578d1234245f185eb1a12198c44f866d0d161f6c3f087e30eea1eb43cb8a570bf217242ce8653156e27b48e0861523261a9a55bcab7154e2a541d0923094af19b434587e30f2e1f643a287e10f5a1f6c3ba876903d20e7452b923113da16142af91b30df629a25f3c4e91f0924d649a89e897c717e4615445b8bde2ed21c0c45b0701295e55090d91549204e52d8a4b14ae07a44098a5097b72b8c5e48ade97a30d246cb4bb5976a0aec7114bb58d120a3c04d919f087d2dde1ce84609077493c41d4b538d12181a5a6c2f516ed13d627a84fd21b50b9e1738d62821f121c08744f5958a13d454a410f8cfe043c8734b4b882a14924e1c6e9047a212230ec1590c3925f615582e292f325f44bc898109f643624d8c1011385261e4e18101130e0b145f68c651c062faa4c3d091130d209e3f9820b104d26be3f98826933f153c34e47ff970e108c5d742878c721ffa04bc0970126030c067828689bb031c8be4111822213724c2c9b11c0226ba3ffc0fb03c51fee3fd899f13321ffc221497397722e542758ba2929b25ec4b98341129925ee4be8985130610ac4bd4b438eea2c02586c2e517651ed62be87b496031e4c3e0802285cb2f245da405580aa0b924a7cb4b00462d0a4a6c9551296253418b894e95ff2c1457f8b53169a2c324c4cb01171d261e4c4898712f62604409c5a310252c065c88b9317922c02103c20705612f3e1ab92589797079c2be4b7b85da396246dc66d05da236a5a4cbb7170a2ef42158b929027185c2118812968b108c0a74b2f971217645bd49738cd625ca593cb49165e2d142158b2690c7319c5c8414f90c6053c8e146fb8b461bec1774bc99bb244ec8e1498b9316262493189868c2311c4275914284cb16843088264969b108c7014b39a1e231ea339c673167219bc5a646738ce219cc64b42618846158413049d1895627444e284eb137d2e6e15f8910916722cc1ba4b778906439a5afd25b0c59089e80382270d512006777880096a7302c58349a9935213bc27c8b98965b313460b842318752c967ea8fcb07fe3f3a0a2c14502dd2a3e060902123612a062bd84e691df026404988a911dd29ee7578fab06063d6a3f7c7ef13ad1bf678c86fd0065297e73e84011cfd04160828e7c805f00bc1e54a138aba0f12507c5ad0b91213e4278fc2918b3acc4628da293fb372c1ff8dc8902320447a98de11e29273602d83ca933b0f141a249958b8e0d124c9c295132524fe49f8dd0932703ac12682cd21ea01e2037c06f1b9d24fe7b584011edd21be4378dd680df01bc7b648f9807200dc70848c588023ad2283cfb70a0e37b2435cfc71f7618347c0484f91f237b240fd013060a446a3f7c9b50846) (ReplayFast.packedGroup 6 0x30ba24dc22301a50e4e53584f914c90c5e2da8ad716390ad61a4891484c30e9c24e424183ce1aca101ca07126907660ec87fc83070e4c53040d5898a060a069c0bd056a034c101824105aa15ac31480d48483034c10182b51c1a15ac31483168407034c1ab82b509363c1430783670a7215ac75380d501a21a14233826120d2090400d802d04061cbc6ab85ae84c3017c15a80d30936098429c856b1e0a3a9c06a8cbb0d0a18f434687e30f2e1f8436387db0f1603442af867d06ae0d242ce85b10df604b42b885bf067e25ea2b8c1e90ae2236c36546fb8c9a196c146869d015e06440cb88228d972944594894f14961ec452640d586b21e7c04980d48adb15b40ce46858cfe475a31ec66d23120cfc2a6460f81a60ad42b583571c1a3c143cf8ea708ce183c83485b10511183e15782888b7f0cfc4d4833f226e27ac431457194d2299453687b114c515b60d084af820e326224dc0d3056a098402f86890aa2126c16a82590c023a9c2bb879f012a362224dc0d3056a38342b58ea70aee0c5e782879e81a70ad4130805f0d1242dc15d82d5059e12bc30a80d3093615b433e8a350a720c5c336854d164e15c42be833f231115c6445888511221ec4440456d8d12017c13082b5216e0b3c25780d30c2a0aec77685390cce0c5a24dc49b146a18a42bc87f70e8642f224dc62d1dda119423586552405034e85b82cf1b86034a18bc91116920cfc24d8aea856b098402f82b50c2a0c5c35288ff128614e44ec890b053619b45cd87dd0b7d0dc6783815f0e610c5e30a90b705762764709890a856b017c29c82b50df60a6a15ac68900be098415a8371062d15ae34482610d950dc640e835701a7034c3044317a16e1aa439586ad143e45e43258fcd0afd0ad602f826106e212bc14d857306c207742b586a3056a15b41a3894d1452085419f8939165e28044ff863d062d15b68c4868d0fc21f8c3638797093616fc1a0882d105226a42218a6a856b154415a456b8d4e15a6325889e895f1a2402f82610ec10dc66e1856b0d5a0d5c2b4880e84c302f413082d70fca3c1485b8359069909862b682610c2a18841b884af166e27644a1868d0d0a1f840f489ed0f5a3592257c6210da218943fc80c7208a183c3ee86a512862dcc2b842618ada017c2578371104e09841a3833f140e28347f9881684c346240f485a113b22fac49a8943228a276c4f289e705da0982413d0450df71bec3eec347067e281c4ff842b14011bee0f485bf13b247744a144af80be15b42b986fb1d56157c14d87dd104e250a15ac66508fa343c15a84ae904f08541a3833f140e283440bccdd14051f760f4894323121f7237dc05f0ada0dc437d868512851bee2b98b3703d2250c37d855f0fbb2fac49a91450fba16fc68780a28df7250c2b98b370ae307a44ec89ed0d1a45143f087d913b61eb43a286fa8adb15b46e1883d11fd15b66e1856d06b2079447f856f0ae21732409c6c70ff718c45de47619e461aa224dc49b155d1bf627c80228d97017c3004685842a44e450545bf93d2278421589e28b170b4c31d457186ce18ea2b6c6ad0ade15c416990ac8a1b0cfc5be450b999635341278d2a87931a241e4449b95c610ac55f449985ae18aa1e4ce410c110f0e1d392130a150dc602f904b00be2dba15ac8dd102e0f2212fc247056a0dc211fc2b906e9082e36583988373455c55d405f8a72017c2d488130b9217bc2f583c3037231ac342874d00ae12641e38289071202a417190e9047e17a20bcc50711dd04f62b68e9d0bbe28aa030c5510df9017e7cb881302f20f0c0dc825f00be06e4340881304be0f0c44b817907760ebc04b82f100c200b409e40618372204c12f83c3112e05e41dd83af012e0bc40308d090b7e1fcc10582630b1610343b084e9028642548dc857d03b602a407d82bb186638843468669178e27d2030c25f102605e41e181b900be05e41dd83af03720f0c12f8813012e0bc4340889700c216b43f9813d827a0cac1ad8e71109101860bc83bb075e06e41e1825f10261a4404b82f1073a1a043ed87750cc6197c2378061092e261a030c1b90d02198c0bc83bb075e0f0c12f88131a121a4404b82f10cbe11bc2c5850d112e0e743ed8775030e15444d7882704c61fec40882bb05c601841bc8119093626c23fdc6910fc61e5c3f086c713160cf43fd405f812e225c72d85c90b5a194c32d865900be1fcc09e923306560644738828c8ec31d8419e89a884bf17e40bccb530372342434488130a72396c91a81790b92196432d85ab1b4e48bc0578191032e44c401941798a7248d472d86810cc60ac49178289015e463c496819704be05e431c83110ed5017e057812700bd225e4e18736902f049c49b48138786052237ec575127518ae196908a8b1710642e4450d882a17221e1c0bd03710ece1e183b30a19139e2ad914c82f305e40b781430a4912663428c6b078e0e2486082b30bd111861a281d087df1bf4019865d07de139a1d4c7e10d8e0ea4485445b8aea235a13cc9a9068228a2136c3550d02206a107d04509e906e6331827903721a240e58d0904da083c6ee8b0f08b6204c19f8aff1615116e331867d0bde118463588dd247e02bc1e3426d9a12072c3319235113e083c1368c72841f27640dcc66304f237740e5820f037219b4331868908b618bc85784990b92))) (q (q (ReplayFast.packedGroup 6 0x8b4101910b05ae1f6415a90b685cb2ee41728b0692770d2485b493994d601b42d745998b3220ae53585af86862d622ccc983066624ac2cc882b1732148c28d8b6d05e629ac2d78bb312722c1c54d87d292730d54415c92b173216642918b6d1306146c1798a6b0b5e2cec41545af8bda16bc5d8482b93062c1c1998bb3045a3d6c452882a8b330ccc4c1904d0b322c1c5d98937845a3d6c12fc8a504bd077e0ef9240926b00fc0238d8680fb038c373807c814b119c052493191ba456a48bcec3122b41d46bb49138a3a3d3c43f4903855e419414448f19e1207a23ffc6f7132916463ff8bc28b1b16442c68f4a8c271f5c4e283db135515ae1258df8894b27e44ac8945042e25d2215c8cd1a410bfe52d822d12dd044e61982ff0cc63f3417f8d470226304417f842b157e2abc02f820d12de1a443ed87e10fb21dd4392874516460e8454e85ef15e229cc05e81dd14b608b4177891304a110ae6ee82ff82262afc2158acd09de2bac25287db0eea43bc557866b05fd10ae2158ae310be30ca215c113157e13e4575842b0d222abc3ed87b30ad623c41ce81e90b42184c48548f182262afc27c877f15d515ae0898abf09f215ac575411382263e5c575411382264114566411387ba2abc089839d074645ac54e41138cd6044c0f442ff8f661e740f482ff167d1f4e1168f5a85c345e41704735926237c2378c1e31c390b0616082bf12b9084e4b2821313c90b86170879f02f9186e123867d0c350ea633483a90d19001606681c3000a00ca007c403097201ec00786cc8bc707f417a443988721bc2150c7d305421cd2227c6b7089d003e3ac86f307c6003c09944d184fa0b9a264c40f09a213242f144cb89960c12477c67522363b1c35448eb870e17ec635487d815e0a3a29dc39d0a7520be718896d105d13b6276887c8faf1f5c5e044df8b7a1dec26f47d7867e2bca3aec99d01450f962fb80a2822f3dcc7d1824d1c0902fe2e383c4802312d41ff87d70eba1e1c28040058cb2196c08b400388ba174400280bf0022000c93f83e491b7023c77948cd9c9623346f3916113e523364ea8de7147d083e344820f185509b6197826c91772a4419f8b68912317b4051419f8a36067a359c6b3181a266c15f8a1881eb03d4384488b8292221610f821d006522068fd897090c72a6419f8b70908308b4475483d88ca1ab2414c1f111e2092411b4415882a310c541821114311eb666387ac904f0d0c7fa482388e23d1a40bc84107e5203e588833f14b9136626c84d3203d1cbe7bd907c86bf0324063835e860b177c18244db89b640a20dec72f203d06ee0dd81bd1c111f7606c87dc8ffb030457e47f78c920aac3eec0c705c51d363a6828901e625f23d6d03f18ee446a3b3c0dd221100be00c802e8e630324063835f23a103e607c82e28a5714ac25646fb855640fa371ca9b10f640fa365d013060a1a9a359c6b3057a28f2359c9550582274a320c3870e9918f65af911a8c1f465c90a903e8163006c10f80b1247d0e1e2d6821d0b9102161c3808504850f7e0fc83de8b7f026c7af45b19ffe48e22d7c2150d8102b605680fa88130f6c2048ec28b2f0b1415e89f08b17257c8af821313cd155652f8d9887330e64219454d922e15fc46b45138a264132285c3a5154113161d187671aed12be23884ed22a112ae25589f3068229d2255c3471421113e5728dff158110a649e81e8864b050c474835520b60c8419292610d0d10562da89dc87bf4854371863a879f0e941d18bd88793005c01583cb089d0f0e03681ca872b01441e54393978e2f3213cc279062f13e485c90c7072509e67818ed9072506062bb924a820f15741f384af033901b629c8181062e01b41e7855d1f7e364c34e80b3072a0b544608fe1033a0f0c08382790f3e13121e1c6890b6a3f8408c84ab082901b60ee806c8483119c23486ac80e303ac6f6406d83021a242da850b06b220742a6806d069a18ec055824107bd01b60c0855d0d3a15341bb85b50446142c40e835906ae0c5c1e1806d04f2222405583e7024601c482f42798af63b844938189046101b60c083170a160d5c1ac881d0b6a088c2a686890aba1a741e18279205201b41f380ab07922222036c37702ca01b21e4cd7b0b6a2d2c06583c9089210a455e91011d4e18021e1c3770aba066c81c8555119a46f408c806d095615f4493823080db0ddc0b08361078601b22b8c5770c523a9a2a6c50b0302157434e83671aad142e0c0855d06ea142c0558fbf05861aa2285c1810aba0f9c0ce8123098b3efc35581c320be14f422644ab8956190435b4415816609bc3048aad07fa10542629008882b10544d044c599961f4466b43c9983a037a1e1c37702ca142a036ccff199634ac0368d18869f0ce435b4317869e0c5c0c0434f9b8607940c0855d0b2e493c2b7883d0b15060629c80d3041a0f241a783c3067e35242da854d0cda40140c085a1074e2e421e1cc1f0cda16ba1a7c0d3041a400c2b8833f17060d3c34887db01a608342b8879d1efe0cfc3f187970fc21b1c3ba83c9078613145c78b77171916be80285a103d116760188f4c8ae3034c2b5c20d0d221f6c3ce8dd703d10f262da834f079113162da833f169112763f187970fc21b1c3ed87691c1e110a1a7c5b501a6126c47282d7216e0d641a786a11c390d3e16b834d069e) (ReplayFast.packedGroup 6 0x11cc2b0914b09da231c2f6886087770234048852f1ff224321d9c933041e10221d7c831073721cc19f88d486b729e4192c33d14c50c8619f834316a10bc61968324856f174441442b586b21bc2159ccf707e906be57a81ae850f43ac14741d790321f4c44d41758a1a2a92068d0c9067e0ad2042cd4715ea029c8b78807014e33345118af50b8e14540ba808503ae0522042cd4701a205d405385c700be2bd415986c90bd6333451186810cc6179c1a780f30bee18e42e087d70d52483c1d98085240a30fc44083111eb615ac39a40a78d022bd40ba86c9199a0d6c05382d30291029e0ba82b30d02050c6e28af51a8e0bc42188321199a1b241ad85c3050e029c3d383ba850f0bc43408ccd02ea1b2451185eb056e0acc0a18dc506b6321c0688663050e35c46ea920502c22022143ca2302ea18ec6668af503b60a1a1adcaf50b6e0e1c05485d6864316ac1cd42f19a8e17dc178805f06aa2a2a178c5c90cb6288c2f58de5056f090c35a8a0e856705d42f580d115ea0fd4018801d189216ac2e48221199a16dc364863b056602a414541af8b6e0a3a0bacd470a9205d451180290bd6090c2fb80c3013223a43f282c31b36017c4948941120e20642118c5281a303440858175945a228a068c10b01a2033c47485ef0bf218b2085c6810bf217bc085835511d2237c15b832d0641042e1d7810b0bf217bc0ba81490b92196c44b8de482eb050c28791b9075e042c2f785f906b60d7406f862d010e10740d786810cc6134c1038149070e1d32085c17506aa0ebc08583870291042e085817506ba0d6c0a1850f2372037c04381db02e1042e340866300b2042c287868707d20bc42e1865e82eb05d42d48a4882eb121402780590e820cb40ba4741843e0522242c3bb07d2121425bc50f0d0d0eee331920f05e200cc0fc8de4875f1a0433183af07760bc43d287410b8a12da3a0c5fb076e1d041dd83af05e21e9474647a786aa05223d2c6630b82483c1d783550bf6222c1db874180be2a2a39fc05d009e1072393c1d306e906560ca83768cd7160c79f45b18b621eea18dc24701ba0c6a2ebc2b10515175615788a5051116c62fa86de8b1b078c81f454186664042295c2150422289226fd1f714dd0bfe17f8af0890f08b44fb446f842a0e9c17d873f0e821e8426f43bd867e2e72109c3bd04262b1a1dec21507790b1e2428487110a21f401942a585d219c43a287a722560c342eb846f025a3382005c22d05d219c42cf821512021e6c3d287450f4e1c9c184830d0baa080412881b3054a1864163800a89eb0a3c0278cd8805b00b447a43c3927e27f420284031ec90ee6330869d0b1a21521dac01924090d3e0bf88208673152c1ba412f97ce04bc1a7419b8672113a097c12f09e60b92097c3b5078613a40cd814f191224741a38a2f077204ba0cdc4fd117627bc27e88bb076a0f0c0e584e919222cd4563868d068e1f6c518878b0ab604bc0948d0f03ba15042378c810336459c62b43bd842228c21dcc48108fe22141de43b589d20ed419681290ab616c409743b5825213d40a484e90cd60ed44a2805f077217e410e821f0a5513d641384f48a572494295466b8cd626ec19f834316a919ae27484f30cd6053c1a18c0722a6356a4a2cc2d09e630d249cc1e301be1aa4155863a926b177c3dd911a89a3093c26846fb855a1bea482cf271bd9064e34b8192916f19d448240e39b6e038c71748958c7240fc15588ee824b0b44313863a805b00b40138125005d219645b889490af462c21746c995ea333451180de877b0ef402f43e58bfa0f92341c039126906062a781808ce72cdc339467b82262be21f7c68307dd127e20c886485cb053c107c33f087d053e2048ae52192053c571820f05ca01b433d420f88122b94864814f15c6083c2fc849e841f215c2048ae515be19a417290c900da2b742048ae51cb6156c6ee820f0d922ada24fc49f15b9215e49c840915ca127c864456589460f12204c14f15c617f4864892b029e2b8c86488570be22b7c4b48a9504da294c2fb8add0ce22b1420485650e3e2a9a0a7c14f03d1230e1a482ee829f053c172d0c910ae238a0a7c969029e2b944618add14a62f246ec8adf0fb61f843ba86c70bde2a5429c82f3185625145538ab70c620e8430a857305c9251646189399a8e2b72172c2f3158a1adc817414f91862b7449c8203128a23ac55382f30cc6294c2f685fb05ca2b7c1228a9512d21ea40a7822d07421dd42118f6920622b4481685c1169a2b124a2c93905e6230c56e8a531a262b444b484730bda2b7c2d186170ce22dec21f493991862b7449c8d47154d24e64468ad1084624e2172c8c315ba294c2f682e49273230c56e8a530bda2b7c0a78968918743240368ae51186473456282f3095e2a5486488c98666385a172c2e512d1230e864806d12562b9233dc5eb15b916fe19e843e88130bcc1d28ac515c210222b2c59f11921e6c3d389170aca0bcc33d8a52893f02f403642e5a3862b7a15ac2e5056a29aa21fc49f05ca10fc53545b183ba16c40cd443f887e0ad615a89828b5f39dc34b8e82887f10fc24fc599177110fe5d8893905cb29ac46188e30b5d0ad62d78689056a2ecc5838dd90fb61dd42f787690a722db4179921903ba351c5bf83a1093e2e9421f81190b7d0ad62d782b505ca2eda15acbb9160e)) (q (ReplayFast.packedGroup 6 0x142a2a9c92d244103666ee85391a1203643f282d71a8e18ec2fc8625216e1e7c6178e71210231ac507454d8d1219cc34687d90e8a0cfc2a680d7077a25fc8208b028a9b2c144c09041175110a629b8561085114de1de8a6712ca0bbc52743bd877a2b22298c991148d14be5b2822d13b10d761ae8a5921e5143619489bf138a26d430986b08a171f5c2858f2b1f6a3f046f586130ba2093c7ad88a51f25142e3eb8c59165a1fbc1ed8f291bd2092c1278f5b114a3e421f4c05922c9036606c80dd06ae189c8d242a1a0c6321c2464279829e1adc035813d87d24114348813d054209e227ecedf09f220aa09ec13d05421a343348392878313f417942f1843e0f0402f42a18d2213a4178410b906a29f40858a768117022c1504139811604e2221c08b08850e06045838089eb022c38244f38116224a277c08b20fd111604584448003022c00044c981161af2257c08b0cad127604590888933022c357448581161b82237c08b0dc9116e7d885c71e590f7675e8242877313241f94261874e085423786450c8e16f483a826086a320342ea42eb8fd60aec1bb42b5870e39c20f6c6011192180a0dcc8150c0104964d3808f8746142a010c021024a0522010c021011e06ec1ac903f0c720dd2047c00b00420d44092858b08b60ad437181ed07722bd4199808f090a1e8c3bd8ec305d60f740dc89b90fa62caa175c021024a07b41dc833315ea462c29c82ea83db0ccc0f680210196030c2e644859bae329c51c88d91395116e0f68675004204940c583b901860ccc2e643b9911204842c641ed8a82049401083b903da163c24c43b98cea0d4409285b50446150415a86e3066605a436888c10a6e479c4a843518be2008215ac92b0a9907060e081c31c110496849812485670d140c9c6970a0d0496092835103260acc0108125001619d429092530be2225431d86150c4e0ad48598a5115aa2a941d18912856b002c4e0880b13960764257855313710ace092802106660ee2092c021056606ec2c3800b00420494159848521662b0c8648ad5098a2a92159c021056a0acc42987e50ddd0ad619883508567049401091d1056603740658625056a23ba159c12505661a5c1a842b38a8222da0edc92d09e90496010800b07fa19d42da866115ea38542f881250a221c0c0ed81c9127216dc05484f501f5072657a91f905660722214ca5115aa259c1778a6886a340448c685cf0a220bae00583fd0b6a0f1401085f1103e141c49688a918aa313c47d8c5a804300841a190cf00430bac005802115b231bc60089b7042a24ac3608c8480430d444cb82eb137219d4005802123c6271a1f2c3c51f610d4600582eb0b6a0ff41f290e3042a1b042148bf321260d442888bdd078a47d45fd44298cea002c01091e3125631fa1f2c67500162ad453f802123c6053a175c5b500160ff421482eb07ca0d0c1ee800b0cea24bc8228bf317f613c41f28997042a146c2da83fd17ba0e8c7ed872f1e7910a61f28675125e28521f2c3e50cea24bc53f8967058a18dc3e091630f3a0e7421443e58a36116c56c400b80160f94208445b8a8242721f2c00b08b60f9405185fd244d12667c788891c1112164478eaa87cb17e41f28c3a88b70eec208845b090a2a4c2f58c370cd2127416b832922161f643a28499163e0ba4116893b061112765108a92890b10441dd85f908b7028c05e81dd00da272459e8dd915a61f643a28347146e17cc7248ca311862e9a208cad9067e2eb21ddd0b3213d002e00584110776116c1a18b5688230eec208833f117e2e9c471806c8823104422d843f08f322e41b085391a8e2e2c5be84f9093a1a42208c3bb17563424208833f174e168489b89808017002c5d7845b867e0eea21ec34714090eee0058a9315b6259c1dd840912a6053a204ca7f234e13e42798ab5208a2b0a1ddcadb0776214c471806d13de2b4a1ddc85315b62ad41dd88e314a10eee0458361109a37643f087e30d8e1e5c1dd8ac309de3904221814e877719fc13b885f029d09de3f187970fc21b1c37e400b84ee002c86788c914fd002e1a18277119214e413b899717ca148c2fd90110bea2ff41988bff042a2c5417486711046002a13bca93067e2daa13ace3b04ea09dc78f43b3850e1c020f5c6810cfa2a6c0f543af8c02181c2e3841c83d71a0433f90bd0ad219f43258655114a186c43d831b06ea0374356815102d607ac81143a98c023ae4303439b867e25ca135c3a916c909a630b8a42812319d4255408f99062cc43e989c0811b09a413580c922ed022e04583430776022e1cd808b0d1a0e6c1d983af011a0244047863f0cda10f4412885111d2235c30a855f081207a221ec39b0cda0cfc43c833f075e0e6c31f83b3011a024404788bd11a223a446b86150abe10263db853087670e6c20483b30cda209419f887888130e6c04583af08b60fa609786908767022c346839a81171f6c04587b31be61022045c3b307d21f6c3b48091011610f46a3883e87d31f6c1d9833f0ed2351c70788aa87370e6c1f44409900a23421f4c91b10660eee19e882c8767231c19f885a875f228419f883287370ebc7e8839a875f0ebc1d9839b0776214419f88bc8777150428d852312560eec19f83e887770eec3c687810eee212c41c884508f215848a584ed11cd0fa61dd878d0f021ddc45788b5114e) (ReplayFast.packedGroup 6 0x2e435581e1017a034c33180d110ee15fc06681c702e2041c46e812b026b351c02f412b8cc617140848884820f02e405e80d3004a078415d86a90c2a0364331874b0bde205c1a28a9d123e244205cc67f025e02e2071c4e90d120584256819a8173034c012867d020e036434481d10c0e02e407183670d221f84392812b05ca04d4356841d04821d2a09ac6910fc61e5c8c9412b8ca619f405a82bb041a01cc12a89b7026a38d485740e39f8602e605e81070172096411f40b981a6351c069802501b21a2433e86530c0e146406883fd001602d408380d505aa02f4368867f017206640af83490d461a843cf86910fb61f843ec878b0d8e1d1409540b981a6009406c86890cfa194c0e886071cb6034420d83fd001602d408380d505aa09fc15d820d03d619fc13785b506c205ec0c4818f02de0d9c34887e10e4a02e421891a1107902e60e980b9130a09540a388f916c607340d48e1a8173038c0ef87d11b6236746d68d8d1b56095405c41df9c5636141d68e2c83a72bdc08288ad0d061f445b18e2e83a3034c01280d90ca619f42e380b4820f034c01280d90cfa1a240838606837b128c2924107a16e03441fe800b020e034c01280d90cfa02f4368867f06921a8c350812f0d221f6c3f087d90f161b1c3a28d470a7230bc3cf812b85ca05dc19f898b02560ef45cf8b0317922e82095c8e10256107c1e8846c82ef07a429b84291fd634d4550410781a6009406c86530cfa02d40688ae9210102d634483a900bd00960698d47004a34240694025817a034c02f85c301a2034c02f9063190e366c012866303ba14e408380b510360ddc5ba835706b201548bc85e71b061eac1f481fd037a49440bb83b90a0e07420bbc17709ae1ffc0e841bd8bde143c3a5817709aa1a9a083cc87020d02d60ee80d300be321c0688871016a049c1df40b581a2034c02f8c8710e214e40ee822103f206f40cc901d016a032c0e985f90bde09aa0e9c0d3004a074c2f5890b0406276461c82771bb1074e069805f0b8e418c1fa81d1128614bc03741bd81a6017c831822103f2171c0b08165037a17ac2fc8af507ea07444a1852f078506f60b2816101a6198c34e819700be00948b285c703ba366c13588830bde22cc1b386ab09a61182083c1bd054238a2012c0d31a1219fc06985390d0219f40688d4713b22d941018c39020e07a45f581d30682299c0128a6883a7279c4f2842311c1041e21e833f05d20d1c239822f1419034e05e806d020e0d640e980d30536243c80481c30c961aaa069c10703a60d6405e806d23f22cd439382bb03be034424d8e4901a6139c2ac868f0fb61f843c586c703da19f451a86a90abe18543198c92855b082c2194107817a01b4083829a833b067476681a0820f0774083423f86da42f2083c1070d1238541ba8e490f5e3c8c0f0d1730d55041e0ee81df017a01b40688e15020e032c0f0809b01661bc415688830d0a2d1c30a868d0fb61f843b486c7047e0cfc3fd42ad966a04bc34787db0ed21e2c11f833f087e0c045dd423f95a607a45a78aa881a70a1406941e186ae02f403680d10ada15742ad81e1033207941b380d30b3a311421988a917020cfc55441e58516420414741e181a215b42ae8c9910da034a083c7af0f3e02a407d80d1020e020c66c80d283bf03446e181e503be078447f856f0f5e1b741ba41e183ca155c92741df9b86034424d81e103be0d5c87088ff01562c820efc689093607840ef81e50aae370c856883b0ec107860f285571b860d64393883b143d077e0f281df1b8623fc2b786a501be02ac1b841df855a08fa0c0c6a90a061e7a068c0d10af215dc6ee80bd00da060414d8e150f5d06060688ddd017a01b40ee85510aee0dd41bb87430f3e0a6c1bc80a902c203ea068c5690302034446b806d1bba1aac35386150aa2078472181de83c318542b884650e5a18945a3812f0d161f8419f881283bf15440368ddd0f3e0784054837902320cfc584866d05d21a343ed87e10e7a1b1c17d8631041a48845de418181a2235c0368ddd10ba077c2a7869d0c9e192c0c086ab0d4e1e7c16a882e83bf235c0368ddd14da2954176866d03d221740ef814f01a21a244468ab909f21a2c1cc8ac70cfe15cc241921108f611941c8850f0c3a129a1ccc7db0eea2ae45548471232a1f3405185a315ce17cc33e8277022503466ee88d700da0a6a053c1b50939021606c839903960214276833f1a1203442e380a71bba0d0c85980d716a913b668485f701b202141cc81cb027a03443ec877d0b8e029c6a385f90bd63e5c6ee852509da142c55544ed8a7214942858a8d154246142768aa28a17376c8fa8ede873317dc06c8a8a86bb42e40a743118d020d720ebc53112b9064652e822d12e102166a385f90bee17ac06c8d0900be06440428f971bba48d42868c190a4a1a0451186cb048606bc40882d921d21dac54f8663068a213c2e0902d062220020d7c49f125a1902042c085032317dc06c83350bd631c40c8849f00be17e42fb85eb01b2075c1cc88191f2e0a3c28682d921d22f4c0d74399920a3d6a0ebc19100be17e42fb8f5b1f2e396c76d85511e5a37b412587ef1f7506462fc8641125a17ac2fb805f0fae0e1c12280d90b9216ac19a81d70ca6196c3318ddd0152396c05783990322065c0198bd503c61a9c7cf89390af6)))) (q (q (q (ReplayFast.packedGroup 6 0x12c11180cd1af6039c694406d81a60344066869b0cc6106c4a381ed0096088c086806d01a21a6c4a380e280db198c33280d71ab201b42ac410d865a35640738d2081a7355c068869b128e034419680cd0cc6198433280d3081e35ec227810b067e01b44b940d381a20d9c06980cd0c9a192c2f4861501c6043408783fd083a057c0ac8d17199234dc6b08ced19fa0c0c260410f8cc219945a58d7a821b17cc06682bb0cc6198433284e901ce0a5c085853b0839038e388841b1af6033433086650c9e113c071839a8217156459c41018c960aac0be40f18d36449a068c66500560342069c64b01e2034c06e834e81f3192c328910281e30db46ab40e78cc61984332844f13a20c2c10a85591929034e81d804b01f103463308a8a819b034c0a180e701a60334068864b0ca20c9c1b3926481cf034406980cd0bc223a206bc6630cc2088c21540d3819a011406980d1059e0b5432587b481a7033406986630cc2088c06a88cd1a420d9c1b68a1f019a011434d864b11ee0b84079819c81ab199401540d3819a198c330804b044634a406988cc819b033433080ba819b033435c87dc819b194406682ab05523792066c0d50096050c6ab8663044634a432780d111fa021481d83eb05ba369433186610cca2334066810d0f710356068864f035a0fb425b40d18cc61984068860081a701b4331829a81a3012c33186610cca033e11180b98056233469440b58cc6198430240b187fa06b2048c3c5024a4802042c09110c6224404240a38b9624da048cddb010a028c2e5808f010a0ca42e586e3066621047ad408f8bee19d41368355019e237a042d20b0046376a030c0e704fa0b2202fc06100be0cfc458405f80c20d1c671833300be18bc33a81b906660bcc2a084e903ba17fc2af82ea80c3232402f80a306662ae4849808f07c9017e46485ed0666018419488f3184209b402f406180c224ac2f689b3194a24ac33a88c90bda1b2c1998e9a80c324ac33a88c90bda1b2c1998b6717123a6c5c7405f8dc61f4c58d402b8056008c030805f1dbd018605c80850121017e05c80911a8e017c10e821f0cc602c40118005124a02d40c387f31866034413c814300c215d41f740b58172351c09e802301620d743f086c7000a30cc05a897701a209e420480f103d212cc6fe810a81a30d0c09e833f0fc61e5c3f086c706ba30cc27e889d088502e604880b1004602e2066c4fb078102e676f83171dbe30a42ec877f073a268405ac32106b502c64a985571cb602c434480a307fa155c72d8608816300ac0488a23110e00140c58d090aae14547e68e150096075406f8a9701523362048c02302910016002864b1f9900ae01181ca800b1a040158005039501ae19e8a6c805719d4035802b0cf60244058808515d902c633a89710d0219f43eb819114ba31c47ad833505ae38740f4861504c900ae33a86810cfa1f5c035897114ba00ac4f982bf01621f0c1348632816325c43eb8799238607a2015c67500d625c433e87d7029e2b0433f8acf0d022974015866714ea02c45768ddd15b6158473c8585066e1e543a482ee816329d417684710b3e159c3aa89fb156101ae107806b016a02c40158ddd0cea34f433a867d0fae19fc71980b90c86002a05cc67522da0cfc2c840b59a8e01aa058c675218901ae03586750db501ae058806b0cea19f43eb84bd016a11c486240b58cea19fc71940b18cea1a04407406b8cea47ea015c67f0cea00ac33f8675033500ae1cd844e804b38ec13a82711c7d008e0698d09000b034c0028023004a17bc20d80b0804b034c01280d90d12181c0698025000a24b45e785a905e2022416a81e4804701ac01580d3004a036406886910fc21f8c3638797067e10fc01180d708f22eb2011c43f005602e4069802501b2008c5d0406b81a600940a780d9022602e401580bd231201ac347402b89d200140698025025e00ac05885ef035d02c606980250056017c0588da7017202f406c8663016a19642d6820705120b3c08088de8057001405c80bd01a60094331821d043e0ac47ac85ef08261b442e1810f05ea468c0194005817202f40698025000a00ac1b3836b019a087410f80d509d204bc91d810185aa0d641ab87af0afa029408840d58a72034c33180050056009406c80cd01aa0d9c05c80bd01a21a443ed87750202044c19f8d4717260ab45c2839d1151041e6c0816e820300ac15d8100819b04d4069402b800a034c0128e5b0056017c144828f088e0ad2015c689017a034c01280cd06ee087400289031c1a0d641ab83490172396c06c80d11a8e14e4738828b185e065c06f80a50056041c0ac83ae820f05c40958a8109d21a443ec87450fb61e2c344852507fa002c083833f02ee053a083c7d90e8a1f6c3c58107087d04ae27486910fb21d143ed878b1c1a1a24163852507fa002c17281078a9a05da066c0d3004a087400280b91cb60da40ca85d6805718a48414005a16e02e435581e101a6396c0688689005621dc2bf80cd06e6070c0b28005037a0edc02f80550331001606980250172034443b837302ca1aac0f0857f038e0e1c083805f0b9202c42d58004820f02e4068887706e6059435581e10afe070c06a81988057009416a82cf01721aa435581e101a602f406c857d0c5a00ac04980990e86369c2f7853f0b8e112c0bc40cd804a) (ReplayFast.packedGroup 6 0xd4001863b00b21a94000803500061cac313801506ea000402c800302822f2a00ac001011619443308de50175000602c8035000618ec352804b0d36193c00a80450a8e016401a80030c7611ac000808b0ca219841ba91270afe071c1888d11066a35146a78f5b00923432025c69b0c9e0054022854700b200d4001863b08d60004036864b202a163c313841d037e0762022c059006a000c31d846b0132011431386a50af2037c025808b0cc203e40f380ba8097000c00080350c760164352809908d601142bc862701be022c036862f0c96194433080fb06ea04fc20e83231a220cd46a88d451a9e3d6c686803d06c6264a022c41f00b200d4001863b08d6185404586630cc2199401584350b3a4174025828913aa275c466886e802b016401a864b012a070c00a84630a7a011409f893920aa4682022c04500b2005429e84631aaa1bfa022c059002a14f4325806d0c9e02b40c484e2802b01640e1808b00da000401a800300ba3324030807f008a18ec20e8015015609bc04680fb0cca00ac0b580d6811b332402e8061011601fc02280ab04de1a6c224808c80ff017401a800312da18ea030c05d0d36198c332807f0116012c1ce805d04ae00d400186650c761854015806080ff1674141844d036d0186331866113ae1db44ea405d999201fc02e808b0096000c144894280bb000c331866500ba1674030822280ff0004036808b00b202c43528003016a273c20e80cd1a6e022c00083fd006a18bc32586510cc2093414a807f0daa1ce4166836111020c8c0e540b5807200f401b8ce9031a334a058c035000618ea056c50f000101b60368cc880f70ff403d406d80021034036808b8002000c01a85f30c76198c3308665226a1ba414480b880db000401a83fd0c5e198c036822304de022c01e8d66815700041fe80350c5e022e06688471a6d01b6022800107fa00d431780cd1a6e34a413d8846800300d40428001199201b400080851992100c6b7406d800618ec1bf9282800333240008059006a000c31d84cb1af500060428001060e198c33283c51acd00060428c8f1ade198c332869b0792016401a80031af600042c7863b00da32e46ba803108aa02ac0458d288157198c2ce408b9a2e000c6a589cf00c6016401a862f049e0e7c04586d51ac21ce42a582b90e1a02b41338d3e80db345c0018d4b00b2198c332838b027e452407d8d290a96158c6b040018cca198c6bd843700b2000c3308525099e352c67e80011aea0e2c09f914919aa134469440018006352c01a863b0966198c332869b0792107c22a844d016a17840368d3703460002036c05908d600d431180ab01bd01660368cfd00b205646ab405980b235ea036c12d006a000c31d86630c961984327806d135a08c403ec5df0c0901b603680d50cc21e0a036c003006a18ec331806d0b3a01f46be84bf1add01f623486ba80db016401a80030c76198c330866500fa02c402585e10dd2047c144806d1a5a12fc69340b1800618ec30a869b0cc2199405880c501aa26fc3eb866f0b3e340c4da89d709761ea42e984bf1af9031633186610cca00ac4ea40b18006188431d407d806a000c31d86210cc2199403e802b138901f6001804b0dd20a2469486630425016634d864b0c9e13a42c98059025a13840738d2909d2192c3278059025a1384332869b0b26198401a8003183217cc331863b0446167411d841d0e7e01860db80b319b1016634d84e90b2600d4001863b0cc619843328cfd1afa0164676801f096612d460c8d6f0be611a41fd8d310b3a34a202cc14b1aad01263df8cf4806b012400186630cc21f9c2e5803500b201f46608d3b1a5e273c03086ea80fb198402c80350fce172c02480030cc602c4111869f03de33244e78d37046e018684286cd00c2020202cc04900b2033201ac0031a9600d402480599992093469b4035818a0a0c0fd875f00ba016401a8663044609bc664869b08a2198c3328cd51ace08241fe807c818b000c6a580b19992012469b87e70092012c694803b0b964a0484286cd016201fa025c04b018a32f41268d1c818b093c062404b8006330468f824b1a5d012633186610c0233242f280b10096033402480ce80c30ff430440498bc2198c0a483610446172c6bf8d6f1a520a64127803b00921b3436a87590e7224840308d75027e3352067c5e50b9617840678d6e809733246b785e1019a172c33186610c120ff402580cf8006273c6bf8da91acd012e001804b051e04fc6948d7500762f5c02440cd8006352a025c05d0275012612784c2808b011466280491979000e00186630cc21994304804b019d01b601588cc808b00f401d8d248007011400180d1065a355a001c0030452034406682bb0cc6198433282af0f8a108403680d501a6038c0808ac1159e07a422784712232046c08590771199042e28482508203192c10a810d1a41038e068869b128d034e33086630006108408082470be60354068869b196a251c33186610cca033415d864b021632ac35f87ea80db000c06880cd0d361984332894713a200ac33280cd0cc619844df897113aa27144eb8471068e450c4ab89b501661c5a001c0d101a601b434d866303da251c071840f0096088c31c83fd021e330c7ad8d531aba34841258002821f034c068866303da18e4325810d86ce1aa2071c66303da)) (q (ReplayFast.packedGroup 6 0x17dc00b85fd0d2e021401380cb01b6462c57a81b1237e119c1a682590052002c2254029950e02344e6802f0289009e03786750242150434b81810c720c3a012c08d0795005e00b80c700dd005e03785f702260f1404281dd00fa048400082d705b61fe440f8333058640fc1ac8507125a022402683b4800301bc2fe806f01a60004013806f0cea00942a087ad0d3201f40698001100e207c06c80b50bee00a481f8033238e005c3ae81e30c72088c042892d010605540668b2501c6035c252841506060d2c57b818513fd00ce0378025005240fc06c85f7044615043d6807d01a60004403881f016a122c244847d1efa005c3ae80330106078a014c06f0cea00942a080d9113220741af8938804b01bc33a80d9113200a4012903f103a030c1698648818701bc34b8025207e030c845835e818701bc33a80d9103a00a444c8938815b146c0374025911a036403785f700fa034c000880704460f1440f8085016a18e434b81930dc624b47ad80251152252c2438a26805301bc0698001004f07042bc8544800319d40008856802f01bc2fb80d3078a19d403e8029002e009c061854905ea02b404280890565036606980d8822717f403740d98a7201bc33a807d02b217f406c80c51e85036603785f7078a021406c8113056505660378e1d0c760b4447740d980de17dc1e28085016a0a3449682b2816b01bc33a80b501b2382429990be81b3034c0378675016a089c158826301b223bc352900d0912215c2a240d98a82077468540c783ba3eba053c575000501be0bb806f02e901f603e85f102e901f603e85f100dd01f62f8817680df008416b81dd06ee031c31590b71206036429c805d078a028c0be80850c7601f435286050a4a05940ac85df096615544628db90a8601bc7f280ff22b20a541f080a682fb0364089855280fb18ec03e80de818f387443382b90fca05f406380cb124505f643387e50c4a1e7a00ac0150dd905ee00a8cce82f300543eb4011802a00420bbc015151505d600a84aa82e700544b9416d802a21d20b5c01509fd057e00a850082b700545d14147802a2b3a0a1c0151561050600a8a74827f005452e413d802a2b0209dc015170d04d600a8bc4825f0054588412d802a2e52095c0151319047e00a8970823700544784113925a1bdc1d94111822229041628a1a82230af415f8c0e821f00840a7410d8e6e3d6a085c0a3000504262888af507fa411470a85b72126076c3ae41018742021207dc4a1139903e622c8303067503c6198824481df19d404640e7842e0b02071cf3d1e6a0ffc79c40df868a107404240d79ee63da41ff8f6c81ab0ec44d240238036006400e802305ea123401540018002082a069c001133d034600081c8819f000418d40cd80022162062c00119ed030600089308177000426c40b980021ff205ac001040d02c60008c46815b000454740ab8002176a051c001113d0266000831c812b000465b409180020812047c001177d023600088dc811700043fa407f80022bba036c0010211017e000905880970004060404580023bba015c0010cbd008e00d801d0b6500860008fcc803f000434e40158a7200aa005c92d0a0d000e1dd804b0046000c01080148007007c02f80231256270401191c9066624ac022800b010a0e84247804b086e15042748003232a1de43ba87650f263fc47d883c5205a17b40048c9d23d63abc2c28061897e3eda00fc0450046000c0058085125607741998b3106ee465415d87790d8e008431b801e80bf017c0308023000624ac19980a30bda0ef2030c045001602141d0848f086e008c1e283331f61017e022800b010a0e842478437004646543bc81dd06661b1c1bb82bb07ca008c00185f70bda097c7ad822d0c6e32a2025cfd1004501160ba8d47008a008401140498a0e0212001c023000601242e5808f0775000e024802300160eec042909300962b4c55283a31aee1e8c3bd805f156a40c4001405f801602140258ad30092008c1dd9093154a0cbc289850505ca1314561404b8046424c19f8ba716fa012c29c8b8a8097008c1dd80490016021448b892b172d0126011804b0be20122025c4110046012c2f68048809701141dd81dd0002008c00583bb00ba0cbc2a084e906ee0aec29c8fcd00960cfc048405d80024022005c3fd001501660a784f7092d012e0428023171621942cc40238096008c28f404b867a0d0c53440238046489a024cad5067e2ea2022cba7067e2b4a01ac3a50109007e59e85f7168100568e68c6d0bee017c637400392562b0a000c03500920054274801f0002000c34d86630c9a192c330864f1aae059c0b0863b0b36104c30084e30bd2039c37a815a806b24240004015802a35ea00fc0011aae05b46bd8d57000205b40b08155003e01242098ceb0c9e192c4d681670d36165406a866124fa33e4646401f8002355c00f86630446013c3af816100060a1c0aa80ef11ca059c37a80490c9619442a5832b0089007e6ab800102da01240008413006a35ec00f81191aae000434d816702aa109c0ad40359aae012c000816d0069012e0248d570002192c32784e90826059c0aa816101e2138c0738cde8093000449680011aae0584024869b034101266ab81670001011600080871aae05540b680030cc205cc0a08338802b00546ab403582c233ba00ac16d0003) (ReplayFast.packedGroup 6 0x8c72380711bda055c0b181691d5e39dc77c81a706ca0c7a038c24f00e9008e002826f0066146c4968ded073e093c3668015210a01c430185cb0132008c7ad40998bca0124223801e80e300146f6839f0daa1ce412780710c5e17c438682cb1f020a543748f5a8037002400280330a22006c723892d01e602644828f5b0552007c17185f10166090c2b2803101f5026600280330a3602cc00a401b800a09bc79680330a22010404c85f105b20b44050815702c605a45fc80891d5e39dc77c8fb10036007407f85a504860fdc36b8f5b1f6e0dec25740a1800a00cc288851b1bda01d44828f5b048600c451d80fa8133001413780330a3601546f68075120a3d6c30185e50092284c00f4075800a00cc28d8015086e0b9a02ac0090066055c0b181690f8e232c7578e771df20aac53d87de8067404400240199dbe0026002833303ba002200ac3c504123ec2004c021000a0ddc02e800900aa04ac37b854106c200646f68ef91c8e00dc38380151d5d0066002812b06ee002437b8ded00ea01dc031805d00aa391c77c8373055624ac00c80491f621c6c4548fbb0f220c14050837d1eb63f1c36b82a308b21d4c242829f084a068c7e284670999006602e80090256046c05f4015829a3602004c005003204ac02e801506ee0b546d383730556046c4958033015e007c0cb816f0df2002433a80a50091002681683c7071e0e3404c80088067001449580190256017400a811b020e048c06b90bf031e00cc635923e806700141bb810b003204ac1b982ab0236150402480c70d26350c01940d7851a005200cc00506ee005416a812b06e615040b18919011100561b983770556000483080050256046c02e8019078a0ddc00083731846005449580491f621c6c10488a90a563cb200cc00106e60ddc61180d700ba04ac084811b00320f1c077800482130d541b940d7800a17b40028377000245e4095892b0211031e02480c71dce035a00cc01906e6049c6c140c7a032012200bc92d1d7d005600288c9000a0ccc02e8121024a17b400a8017025a0404555806580ca031a096c005024a0ccc2f68121025a031e40f8fb6802f0174090811b156604045514015800a0ccc09280150bee17b4090854109d23ec422d91eb1f6e04b400b8acd018e1dd486c810a818f1d8c3e080c7049e18da00bc005066604942f68fd10bee053c0908fb123d63edc09680690a8213a41b0902f00ca1de43ba801715e104b6090811b10d10056002812d0236258c09089650a8213a42f6801512d50496002833300ba046c1e28fb100ba046c0928c74825b017408d8f788257232400241219256001208fc035018e3b443b1411ba39a0012089c0010c0504261fc804881f70fdc02440db9dbe26942758998817b17b4002409b8bda28ea019c0050cee012c01980aa812717d400240118b06004202cc0651f6d001602e8004802f1b1c3c98442802b40bc2d380bc800b046c04d8005096614e402c8143027a37fc8ba810a800b005c0ba80150212005419f811b02ee036c46b813f1fa618540b6800502f2168c362811e800b05dc29c80050d560d5c1ac88830f5e024c0f240db8a7204f40a1855f014e11cc08d8a0901b616ec3c781790ede17bc07d91b282130cfc0a340bd80ca021204dc10f00b30cfc00ac1770042000409a811b002a05e42d18617000204d405e812f0d8a04aa00ac11b027610fc02c9045025a220c5e7867d000204d400a867d1cb617bc001804d1686042200ac12b028200541d3821504c21ec43b881190006026c0c140598cfa046c09d8001026a10fc0a0815b02260054090812d02563ecc3ce87c1160218c402c86150d4e0e0c0ee81150875048630880148227056c21f8e5b0a72000c0b991748213040402690d881b7108c06d40fb874e0052071c4d3098e037a049c0930fd9036e08081a51c8a46ca06bc0d71f75036624c86d681af3f142948ed281030ff404040d387fa05aa068c3fd02bd03361fe83e2810b101c04240c788160212061c3d5010903061eb8084816b0f6404240ad87a60212051c40101090236201808480eb01d4042407780ee0212041c405010901be1ff808480cb0f6c042405989e20212026c4f7010900ce293848c80071544001402f8bea24d2016c00111bd009e3389040804b000431e402384924a0200bc06f02f5002e03281388003002c00083610a723b7a005c06f0bfa02142fb800106c201f4418800308e6002c6148393074a26f48a5400b804216fc000c06f0bee002c70a801704da000200bc53900ba17f40428017079e028c0018edf08e601f4010800100462a1453c891500b1008e01190310e062692011c7790f420cfc5ae8cf316a1005e2fb8c28801700040a4812104d900060378675004e0084005800100fa17dc00b80230e6217f4042881f011200941594029818a0fd2013c06f0bfa19d403e851101a2021400585f70e16009c0848148802f411400b4027818a3e7a00bc00b000201bc33a8021002e21dc0dd88cf0e15005e03785cf00de19d40008021002e47440e28e0909ba17f40059163150e04a43e7401780de002c1af85fd0bee005c240847f0012458c54380fb0f9d005e03780ad00fa17f440f8017095a058406f401780de19d400580ad06be17f42fb8a87005a00243e7871f0181002e03785410a3601bc33a85410242))) (q (q (ReplayFast.packedGroup 6 0x3ac0058f131ee63db401d8d5f0d9a1bcc0a5815d1d3e3bc425c81a70266003c07e84550ee63dc201ec005005e012402580eb000e17d40278f691e2600f46af86cf0db244f471c8051832e007a027c60f0009012e00280eb00e6002c1278f131e6a1a5c34a85f5232e090c189803d01be091479980dd00960bf418c83fb1d3212cc0d98f8300f50126002802f00e6001c00583310a46057406f85f50092093c79e8f131e6a3ba4067805301223cfa024c005000e17d4005815d02960cc407580810da61c3c3718e9f1de20d9468d402f800a01cc003800b005e010468a836f0b3a148c0ae8f691de2037c7b985f500a600447ba40418bf60012017c0070016006e002869519f617ec04781fd0035004605d86de800f001400880070bf617d46598e6b005e36642ce886d00161a54472807f00823a048c583970049010600280411ce6002c00880070bea32cc735802f1b32059c72e80ed082639fc20c8e7d06f60a542d7845502aa395c0d384b90eb60332017c0411ce603ac008802f04de002c0038295049a020436686cf0daa1ca436c87390592012473781f5067a435a024c0050bf616742fa85fd0d2a1a5c14181fb1c22089483e85dd0e7e041421b8afd0eae10b2020c00500120044017826f000e002c2fe869513461d9c1428e11069e1bec72e87c701ca366447c802c8023002400280070bfa00bc13780111ce61bec3e3884305c6366470888f901c200b6373807a8023001400380411cca00bc13785f500161a540088d9901d600ec6af86cf0daa1c4c39c80431cd61b8c3078315047a00b2021c0eb052a443410c4011800a002402080070bfa00bc04b8e6504de17d400585af0826106473f8e7d008639ac0f887d51d0e05540b380871cae397411a8e7b0a960044742404786620012021c00506621b8a020c0051cca001c2fa800b0b5e093c1248d991cd6104c20c86e91cfe39f4737829302ce055472e83311cae03b443d81a709721244743403f801225da017c009000a001c2fd85fd05be39cc1118e651292007600486b3042a165c20a4007800a16bc003801d1cfe02346cc80f5125a336c002800b0b5e007473f808d1b32001c0aa8e5701ea39740d3870901c224b470883310e2239cc034839d005e39ac14a80331cca010412482b704fa07c441480b508de2b2c38a8353043500ce2e38384805f001438480c900a21f2c04d8246803b001c6248005000e0e2400e9045005d007600280090bca39ac2f685f10b96001c00e8d9906fe3a1c1c483cb22920f1402b8e65086e384412588291eae39cc38c82df0db209bc2ee401d800a0e2438480cb0c161d3c2f690450729001e002800b0b5e39f40378e7f0d2a007419880c5000a16bc73e80831b320224065806f1cfe04c473580071ce624b470883f50b9617b44148cd91cc9007600280071ce616bc73e80831b3224b4708806f1cfe04c4735801d009e399441485cb07ea249c1fb4007800a002473e800b0b5e020c6cc892d1c22010c0378e7f026239ac03380f702ce1ef40aa90e91cba007472b8e87034e039415180330be20b8c1558e7b000e1d9c1f940078b9612cc1f888ed085e001c22c8e80806700247088ee707ea3e7c08288031b4a09bc361402b809a0062011c0050d2a07fc03685e3000a00ac00d80df01c603142d8401b8b8e402c0584017800a002c34b8e04802b185c0f4400b800a385c00580171f6d002e00480050066144438d80231eb6005428d800b01ba032c229846708d244b47e28ded05ee3ec401e801b09ea3e543908767218621ac2fb844b115231446098c5e803700cc0da81ab00b1005e00280150016032c8968ded041a00cc28d83d10146012422d83848017001400a80330a22011c05e83f90036001401985110046011c05e83f91f6e17dc7ad806702ae058c496816900aa3abc73b8e4718d23be47ca80ff007e069c14a8017001602b40618444802f001401981571d5e05a477c81631cee24b47238015009e008c28880bd1eb607bc110826f0fbe08cc11580170779002e27780c10015011e00280231eb6019c00a80330a22146c1c2859d04463ec41f9826f1f6e01241bd815702c624b40b4804f1d5e39dc7238ef9044a03fc02385a503de036202cceaf02a63be2011c005002a00cc28d8023000a1bd42f685e5070a0122011c0050dea144435a80dd07be0fe4301801b8b8e012200ac005002a17dc00d80231f2a015448280591eb5015600482df04de24b402a8e4680b3001400480150bda17dc0118f9505be0aa43748848804700140048023003600542f685f71e5a092412780651eb637b4088813100b1008e002801b002a17dc79680330a22008c566821114660184032c005003600542f68f2d057609241278f5b1bda1ba492b40618012001400a8023006614442fb8f2d00362b341088a330bda0ef428d8f950ece1d2c1fc8fc71a8e3edc2e888eb0219008e00280090066006c00a85ed0a220ef44d285f7058a3e543b3874b1f8e185c538401b800a0024019851101aa001400a85ed002f00244ad80050066144403240158036250c0048f2d003600546f6824f1f2a000416f4015800a00cc29085110a36055c0b1892d02d23abc73b8ef901fe005c1f38417002a084c01186ff0e3601847e240239f62391c7dd88a9087214ac08e401b9e5a00cc137801b1f2a) (ReplayFast.packedGroup 6 0x3e020800e805300040048029008201aa014c539004200ac0a7400f81220006004800f01260cf4537800900020b14014802c800314e4004833d001e0004010814f005e00a40498abf05fe296c57886711226017443f8615155e1e6c3d1807b01021e243a2877b0692157c8e5809d06122b3408186470a5a029a016d1c510fd00a6004805d00520e9c19240298a720062007c539001e14e42da80010c06003400580090042053c0f4893d0f3a1f0402e83c51fb63bfc02683650c6e2afa004c53900aa0024029800100b2006401680930052016a016c0010042053c01a8603009a3b442e5811f0ec61e4c3e081e900ee02142c285890c6218dc88c81ab05320e02004c539001600840a7802f0032010405e804d012e00247b94029805e013c00a8a1c803701347b94017868600b2009ca73067a0162007c0350031002e022800a801b002c0ae800b012602f402e800f1ef635ac022800d0ab6011c469400f80160114006855b02ba12c2006c00b00ba024c0b380bd00fa01142e583c50066037c2f2800f1ed200347cd804909ca0a9c137829107223f7c7c38fd903ea097430684590e661d4430f400d8016003c0498167017a01741e28df700160a5400b800f008a024c0b380bd00ba0f1406f803300e2172c075824d000e3f7c01c80790e3a1b340a89025210a3acc3f88f5704721fa47ee8f351f96119c006859d0156004c1f940178016024c02e80bd078a003c0228fda801f002c014807d017a024c02e800f041201140b383c501be179401980071f46005c7b98fef09ca02b404f817f00ee09cc7ea839102a23f9c07c801a805300a4003400f8412003c1628c1518c2040463c404780ae028a019c5df006100160008005010d00c6005804501bd00a624a8018803f001402f40078042001c172400d88ce19740718094800f001c0948019001a002c0038165003e011c247804d00160584702802301be00a408b85e5012d00a6000800b02c2381401180df00ea027c01480050bbe0282011c0331e7a093c1258fa31ee6373445280bd1475007e0188007001605940068161128609bc010808d003e065c0158e050a6a394a00dcda301063aea007c019006a0404030400d807e0034003801b0046003c0448da300de01b46db40898296002a036c06d1b9e41142478089012602642338469010102662ad904507f6429c23f84a8811338146fd84b90126034c1de8785045a1bcc09b406f82ba002a016c33f0059008e006800f0016001c00d815d1b6e052c6d180111c0a011c6e780410042024c0378de3049236fc0118e070b060b92037c06f0002002c04c809b011237d401183031b7e02c410a80908163291419e8008801f003c003401b800e002c0b08007001a006c0058093008e2292002c6fb0009002600481d6815f17dc00240ad8012268a052c0090725028e0cf8004814300244778004813f00243b3409b80121fda04cc0090fb9025e371800481230024614408f801230ca046c00913bd022e900800481130024385408780121f1a040d11b000901fe704800480f740fc00240758d2a0012039c679000901c633b800480df19d4002406d8a2e0012034c0091625019e00489a480cb00245ef406180122f8202fc00905c5016e0048a8480b30024544405580122572029c009150501460048c06809f0024523404b80122c62024c00905bd011634b80048087002450c403d8012285a01dc009162d00de0048c08805b002457d402580122d6a00ec00916b9006e002804106de36fc6f185fd003a00142fa86e90511003e0b0800a801b001400680070016003c1988005001217d42fd85fd00161a540a5815d004a3d4474f8ef105be03a40d3802d011e006c01d807b0d9e1b64074805104de010a016c0091ea20b7c13780e9007a0a1471c8037005900f60048f5105be03a43b387dd00c6006c01d807b0d9a1b3c85187290db201143fb803c808b09bc1408043813e38e201ecf6304de3d240f9829d04b63b1408a84410e96115c7ba4025800a17d42fd800b0d2a018c452836f198e022c54d82471e4a3aa46808fa7052200ec6e9807b0d9a12146de845f1f420e5c7d2401b9e262294792400f807e003c00285f5005e0024298833d09bd003e0028009007e092c2fe800d001e0d0c5b0400f800a00242fd86370f8216e4614400d800a03ac007824d001a00ec0f88d5f0d9e1b5438987390bfa17ec4db801b0012039c12680428037002410d826f0d6500462918004801b0014007824d01d6001c005800d0b02043c0a5815d01021b4c36a870f0e7217ec0088e99039e3ba2006c031001e00340034011852a088c137910c801b001412680730016000433a814b136e1a5c2fd85f502ba003468a859d003607f406f80b90022249c012400d81d6093404086d30f0e1b3484286f3052a018c79e8e991dd21fa40d38f33090a00f4259813301a2003433582370d4a18647a0403d80120d9406d40318252001a007c539001d00be00283310015003e003802f007a016c00780450062001400482bb0bf60f347188948808b0014018800b049e3c4c34a85fb00be402c1e6400f800a001c01e805b005e03ac15d800b001e093c78986950bea1034890908f0dd20c4c122910f1e6602dc02282fd06320f7474c80fd03661322007c005000e00f4017800b0d2e17d420680f100b6)) (q (ReplayFast.packedGroup 4 0x640108091000200d41e2808b009a083a001c00d00060014000833f0049000e29c8009001a006401f85cb015e01040058003005e0d44025822d1a12006c01b4003805e396c29c803f008200340048d47000601a400c8101001600042ab803b009a001c7ed85c70046127c17c8dc0800714e40058d47008200642e582fd045a0d446848e5b00063dcc0268065168a0142006c343000100260178009068e0002004c9d90a7200fc1168021000a00041a18019007a002402080428013172c04b800b0035001629c8019000200140178016800b00040028011007e167c25e822d08e200246e3879b0686019c03982a4801312f4238847508ee08b410a867105d2167c1d584932136094c2dc873b00c61c8c3a387a904a2009c41b830d09e6147410080eb212e06cc0fb845d11b500162e585b50225000601f8001001e0014020809315cd00160078005017a0292002c00d0012004c0008aeb058a002c01480051f450036007800115ce004c00a85df00122bac162800d001600a47d180070092007c08c802f010202a40b884db0331005629c800b00523814018802f0045004e0078001015e01f4573400f821e00ac00a800f015e004a015c00f015e023c00780af005e002c0148009058a18d43e487970b0a157c03f809b1f45003e00785cb0225) (ReplayFast.packedGroup 0 0x405e800301490006000834300ba000c000800501260cfc00e40058a72))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27777 : (runProg 6 (evenMask 217) (s27777,get4 s27777 0) p27777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h64 h76 h78 h84 h90 h93 h104 h116 h117 h118 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27777 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4142 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z5225 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z5629,Z1822,Z1822⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6871,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R Z166 u12 12),Z4328,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1105,(R Z5345 u90 90),Z1105,Z1105⟩,⟨(R u121 Z2119 121),Z5790,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7158 u40 40) u104 104),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4502,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1355,(R Z5421 u93 93),Z1355,Z1355⟩,⟨(R Z2267 u12 12),Z6222,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3443,Z7468,Z3443,Z3443⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z5107 u84 84) u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u1 Z1674 1),(R Z5536 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2454,Z6714,Z2454,Z2454⟩,⟨Z3719,(R (R (R Z7647 u28 28) u40 40) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4230,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5250,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1873,Z5667,Z1873,Z1873⟩,⟨(R u127 Z2856 127),Z6919,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4371 u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1146 7),(R Z5363 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,Z5820,Z2171,Z2171⟩,⟨(R u127 Z3255 127),Z7227,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4602,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1388,Z5448,Z1388,Z1388⟩,⟨(R u76 Z2287 76),(R Z6362 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3506,Z7513,Z3506,Z3506⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5127 u84 84),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1723,(R Z5556 u93 93),Z1723,Z1723⟩,⟨(R u57 Z2512 57),Z6758,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3780,(R (R Z7718 u40 40) u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4272 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),Z5304,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1955,Z5690,Z1955,Z1955⟩,⟨(R u57 Z2941 57),Z6986,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4394 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1197,(R Z5380 u90 90),Z1197,Z1197⟩,⟨Z2210,Z5986,Z2210,Z2210⟩,⟨Z3326,Z7314,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z526 76),(R Z4716 u117 117),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5485,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2342 u125 125),Z6478,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3569,(R (R Z7560 u40 40) u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z745 71),(R Z5157 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,(R Z5579 u93 93),Z1757,Z1757⟩,⟨(R u116 Z2589 116),Z6802,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3827,(R Z7758 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z88,(R Z4295 u90 90),Z88,Z88⟩,⟨Z1049,(R (R Z5328 u90 90) u93 93),Z1049,Z1049⟩,⟨(R u71 Z2016 71),Z5740,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7084,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z334,Z4440,Z334,Z334⟩,⟨(R Z1231 u84 84),(R (R Z5399 u90 90) u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2238,Z6118,Z2238,Z2238⟩,⟨Z3382,(R (R Z7391 u40 40) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5077 u84 84) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1606,(R Z5518 u93 93),Z1606,Z1606⟩,⟨Z2402,(R (R Z6582 u40 40) u104 104),Z2402,Z2402⟩,⟨Z3651,Z7599,Z3651,Z3651⟩⟩,⟨⟨(R u78 Z798 78),(R Z5197 u90 90),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1782,Z5602,Z1782,Z1782⟩,⟨(R u116 Z2646 116),Z6833,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3862,(R (R Z7818 u40 40) u104 104),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4158 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z5229 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1842 u52 52),Z5635,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 (R Z2718 u84 84) 116),(R (R Z6877 u40 40) u104 104),(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨(R Z190 u84 84),Z4338,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5349 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2126 121),Z5796,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,Z7182,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),Z4553,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R Z5425 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2273,Z6278,Z2273,Z2273⟩,⟨Z3469,Z7478,Z3469,Z3469⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1689 65),(R Z5542 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6725,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3733,(R (R Z7668 u40 40) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4257 u90 90) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,Z5268,Z917,Z917⟩,⟨Z1898,Z5672,Z1898,Z1898⟩,⟨(R u127 Z2868 127),Z6931,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4376 u93 93),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1161 71),(R Z5367 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2183,Z5829,Z2183,Z2183⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7243 u40 40) u104 104),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u78 (R u76 Z479 76) 78),Z4644,(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨Z1392,Z5464,Z1392,Z1392⟩,⟨Z2310,(R (R Z6382 u40 40) u104 104),Z2310,Z2310⟩,⟨Z3517,(R Z7524 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5134 u84 84) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1730,(R Z5561 u93 93),Z1730,Z1730⟩,⟨(R u121 Z2535 121),Z6779,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3786,(R Z7735 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4278 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z971,(R Z5315 u90 90),Z971,Z971⟩,⟨(R (R Z1971 u104 104) u118 118),Z5696,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7003,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4400 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1203,(R Z5385 u90 90),Z1203,Z1203⟩,⟨Z2217,(R (R Z6010 u40 40) u104 104),Z2217,Z2217⟩,⟨Z3337,(R (R Z7338 u40 40) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z574 76),(R Z5060 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1553,(R Z5495 u117 117),Z1553,Z1553⟩,⟨(R Z2347 u125 125),Z6502,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3575,(R (R Z7573 u40 40) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z751 71),(R Z5166 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1761,Z5588,Z1761,Z1761⟩,⟨(R Z2611 u118 118),Z6810,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3831,(R Z7763 u28 28),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4299 u90 90) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5332 u90 90) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2022 71),Z5758,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),Z7100,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4450,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),(R (R Z5404 u90 90) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z6138,Z2242,Z2242⟩,⟨Z3388,(R (R Z7406 u40 40) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5081 u84 84) u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1638,(R Z5523 u93 93),Z1638,Z1638⟩,⟨Z2429,Z6614,Z2429,Z2429⟩,⟨Z3661,(R (R Z7607 u40 40) u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u76 Z802 76),(R Z5201 u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1793,Z5611,Z1793,Z1793⟩,⟨Z2665,(R Z6841 u28 28),Z2665,Z2665⟩,⟨Z3868,(R (R Z7834 u40 40) u104 104),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4170 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,(R Z5233 u93 93),Z875,Z875⟩,⟨Z1853,Z5655,Z1853,Z1853⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6896 u40 40) u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4348,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R Z5354 u90 90),Z1129,Z1129⟩,⟨Z2140,(R Z5803 u117 117),Z2140,Z2140⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7204,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4562,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1368,(R Z5429 u93 93),Z1368,Z1368⟩,⟨(R u76 Z2278 76),Z6318,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3477,Z7495,Z3477,Z3477⟩⟩,⟨⟨(R u78 Z687 78),(R Z5116 u84 84),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1698 65),(R (R Z5547 u93 93) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2493,Z6735,Z2493,Z2493⟩,⟨Z3756,(R Z7690 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4262 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z930,Z5279,Z930,Z930⟩,⟨(R Z1921 u117 117),Z5678,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z6949 u28 28),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z292,(R Z4384 u93 93),Z292,Z292⟩,⟨(R u71 Z1169 71),(R Z5371 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2188,Z5850,Z2188,Z2188⟩,⟨Z3318,Z7259,Z3318,Z3318⟩⟩,⟨⟨(R Z514 u12 12),Z4666,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u76 Z1430 76),Z5473,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2321 u61 61),(R Z6410 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3524,Z7532,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),(R Z5141 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,(R Z5566 u93 93),Z1743,Z1743⟩,⟨(R u121 Z2548 121),Z6784,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3801,(R (R (R Z7743 u28 28) u40 40) u104 104),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4283 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5319 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5713 u117 117),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2953 121),(R (R Z7022 u40 40) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4407 u93 93) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1212,(R Z5390 u90 90),Z1212,Z1212⟩,⟨Z2223,Z6046,Z2223,Z2223⟩,⟨Z3353,(R Z7356 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z578 76),(R Z5065 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1579 u63 63),(R Z5510 u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6538 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3613,(R (R Z7583 u40 40) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u78 (R u76 Z785 76) 78),(R Z5176 u84 84),(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨Z1765,Z5592,Z1765,Z1765⟩,⟨Z2632,Z6814,Z2632,Z2632⟩,⟨Z3839,(R (R Z7782 u40 40) u104 104),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4306 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z5768,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),Z7122,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4474,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),(R Z5409 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2247,Z6174,Z2247,Z2247⟩,⟨Z3415,(R (R Z7418 u40 40) u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5086 u84 84) u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5527 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u127 Z2437 127),Z6638,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3677,(R (R Z7618 u40 40) u104 104),Z3677,Z3677⟩⟩,⟨⟨(R u1 Z814 1),(R Z5205 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,Z5615,Z1808,Z1808⟩,⟨(R u116 Z2697 116),(R Z6847 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R Z3911 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4184 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z885,Z5241,Z885,Z885⟩,⟨(R u116 Z1860 116),Z5663,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2831,Z6906,Z2831,Z2831⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4360,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5358 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5812 u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),(R (R Z7210 u40 40) u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z440,Z4590,Z440,Z440⟩,⟨Z1375,Z5440,Z1375,Z1375⟩,⟨(R u76 Z2283 76),Z6334,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3500,(R Z7502 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5120 u84 84),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u65 Z1704 65),(R Z5552 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R Z6743 u40 40) u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3763,Z7699,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4267 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z942,(R Z5288 u117 117),Z942,Z942⟩,⟨Z1931,(R Z5683 u117 117),Z1931,Z1931⟩,⟨(R u116 Z2911 116),(R (R Z6966 u40 40) u104 104),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4389 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R Z5376 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2198,Z5962,Z2198,Z2198⟩,⟨Z3322,Z7279,Z3322,Z3322⟩⟩,⟨⟨Z519,Z4698,Z519,Z519⟩,⟨(R u30 Z1455 30),Z5479,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2332,Z6434,Z2332,Z2332⟩,⟨Z3550,(R (R Z7547 u40 40) u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z736 71),(R Z5149 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1752,(R Z5570 u93 93),Z1752,Z1752⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6796 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3821,(R Z7753 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4290 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,(R (R Z5323 u90 90) u117 117),Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z5723,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),Z7062,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4422,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1224,(R Z5394 u90 90),Z1224,Z1224⟩,⟨Z2232,Z6102,Z2232,Z2232⟩,⟨Z3373,(R (R Z7378 u40 40) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5073 u84 84) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u127 Z1589 127),(R Z5514 u93 93),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2391 126),(R Z6554 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3642,(R Z7591 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u76 Z791 76),(R Z5193 u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1771,Z5598,Z1771,Z1771⟩,⟨(R Z2638 u52 52),Z6823,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3858,(R (R Z7803 u40 40) u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4315 u93 93),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u30 Z1084 30),(R Z5341 u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u57 Z2095 57),Z5776,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),Z7139,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4486,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u30 Z1305 30),(R Z5415 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2254,Z6206,Z2254,Z2254⟩,⟨Z3427,(R (R (R Z7448 u28 28) u40 40) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5103 u84 84) u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1659,(R Z5532 u93 93),Z1659,Z1659⟩,⟨(R u127 Z2443 127),Z6662,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3712,(R Z7633 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z840 65),Z5216,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1816,Z5623,Z1816,Z1816⟩,⟨(R u116 Z2704 116),Z6863,(R u116 Z2704 116),(R u116 Z2704 116)⟩,(R (R Z4134 u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4146 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z5226 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,Z5632,Z1827,Z1827⟩,⟨(R u116 (R Z2715 u84 84) 116),Z6873,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩⟩,⟨⟨(R u76 Z178 76),Z4330,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1108,(R Z5346 u90 90),Z1108,Z1108⟩,⟨(R u121 Z2121 121),Z5791,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3058 121),(R (R Z7163 u40 40) u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4524,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R Z5422 u93 93),Z1358,Z1358⟩,⟨Z2270,Z6234,Z2270,Z2270⟩,⟨Z3445,(R (R Z7469 u40 40) u104 104),Z3445,Z3445⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z5108 u84 84) u93 93),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u1 Z1675 1),(R (R Z5538 u93 93) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2461,Z6715,Z2461,Z2461⟩,⟨Z3722,(R Z7648 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4254 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5254 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1879,(R Z5668 u117 117),Z1879,Z1879⟩,⟨Z2858,Z6920,Z2858,Z2858⟩⟩,⟨⟨Z270,(R Z4372 u93 93),Z270,Z270⟩,⟨(R u7 Z1148 7),(R Z5364 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2173,Z5823,Z2173,Z2173⟩,⟨(R u127 Z3256 127),Z7232,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u78 (R u76 Z467 76) 78),Z4610,(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨Z1389,(R Z5450 u117 117),Z1389,Z1389⟩,⟨(R u76 Z2288 76),Z6366,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3509,Z7515,Z3509,Z3509⟩⟩,⟨⟨Z705,(R Z5128 u84 84),Z705,Z705⟩,⟨Z1724,(R Z5557 u93 93),Z1724,Z1724⟩,⟨(R u57 Z2518 57),(R (R Z6759 u40 40) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3782,(R (R Z7723 u40 40) u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4274 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R Z5308 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,Z5691,Z1957,Z1957⟩,⟨(R u57 Z2945 57),(R (R Z6987 u40 40) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4396 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1199,(R Z5382 u90 90),Z1199,Z1199⟩,⟨Z2212,(R Z5990 u28 28),Z2212,Z2212⟩,⟨Z3328,Z7326,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5057 u84 84) u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5488,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2344 u125 125),Z6490,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3570,(R Z7568 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z746 71),(R Z5158 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,(R (R Z5582 u93 93) u117 117),Z1758,Z1758⟩,⟨(R u116 Z2590 116),Z6807,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3828,(R (R (R Z7759 u28 28) u40 40) u104 104),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4296 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1050,(R (R Z5329 u90 90) u93 93),Z1050,Z1050⟩,⟨(R u71 Z2018 71),Z5754,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7089,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4442,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1233 u84 84),(R Z5400 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2239,Z6122,Z2239,Z2239⟩,⟨Z3384,Z7398,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5078 u84 84) u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1614,(R Z5519 u93 93),Z1614,Z1614⟩,⟨Z2403,Z6586,Z2403,Z2403⟩,⟨Z3653,(R (R Z7600 u40 40) u104 104),Z3653,Z3653⟩⟩,⟨⟨(R u78 Z799 78),(R Z5198 u90 90),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1787,Z5608,Z1787,Z1787⟩,⟨(R u116 Z2647 116),(R (R Z6834 u40 40) u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3863,(R (R Z7823 u40 40) u104 104),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4160 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,(R Z5230 u93 93),Z859,Z859⟩,⟨(R (R Z1844 u40 40) u52 52),Z5636,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2732,Z6884,Z2732,Z2732⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4340,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5350 u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),Z5799,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7187,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4554,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R Z5426 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2274,Z6294,Z2274,Z2274⟩,⟨Z3470,(R Z7491 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5112 u84 84) u93 93),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1692 65),(R Z5543 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2481,(R (R Z6726 u40 40) u104 104),Z2481,Z2481⟩,⟨Z3735,(R (R Z7673 u40 40) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4258 u90 90) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z919,Z5270,Z919,Z919⟩,⟨Z1899,Z5673,Z1899,Z1899⟩,⟨(R u127 Z2869 127),Z6938,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4379 u93 93),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u71 Z1163 71),(R Z5368 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2185,Z5841,Z2185,Z2185⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7247,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z481 76),Z4650,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1393,Z5465,Z1393,Z1393⟩,⟨(R (R Z2316 u46 46) u61 61),Z6386,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3519,(R Z7525 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z714 7),(R Z5136 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1732,(R (R Z5562 u93 93) u117 117),Z1732,Z1732⟩,⟨(R u121 Z2541 121),Z6780,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3787,(R (R (R Z7736 u28 28) u40 40) u104 104),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4279 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z973,(R Z5316 u90 90),Z973,Z973⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5698 u117 117),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2949 121),Z7010,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4402 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1205,(R (R Z5386 u90 90) u117 117),Z1205,Z1205⟩,⟨Z2220,Z6014,Z2220,Z2220⟩,⟨Z3339,Z7347,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z575 76),(R Z5062 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1554,Z5496,Z1554,Z1554⟩,⟨(R u126 Z2377 126),(R (R Z6514 u40 40) u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3579,(R Z7578 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z758,(R (R Z5168 u84 84) u117 117),Z758,Z758⟩,⟨Z1762,Z5589,Z1762,Z1762⟩,⟨Z2613,Z6811,Z2613,Z2613⟩,⟨Z3833,(R (R Z7771 u40 40) u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4300 u90 90) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5333 u90 90) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),Z5759,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3021 57),(R (R Z7102 u40 40) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4458,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),(R Z5405 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,Z6142,Z2243,Z2243⟩,⟨Z3390,Z7412,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5083 u84 84) u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1640,(R Z5524 u93 93),Z1640,Z1640⟩,⟨(R u127 Z2430 127),Z6618,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3668,Z7608,Z3668,Z3668⟩⟩,⟨⟨(R u76 Z803 76),(R Z5202 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1796,Z5612,Z1796,Z1796⟩,⟨(R u116 Z2693 116),(R Z6842 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3875,(R (R Z7836 u40 40) u104 104),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4174 u84 84) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z877,Z5238,Z877,Z877⟩,⟨(R u116 Z1854 116),(R Z5659 u117 117),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6903,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4350,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5355 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,Z5804,Z2145,Z2145⟩,⟨(R u116 Z3105 116),Z7207,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4570,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,Z5432,Z1369,Z1369⟩,⟨Z2280,Z6322,Z2280,Z2280⟩,⟨Z3489,(R (R Z7496 u40 40) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u78 Z689 78),(R Z5117 u84 84),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1700 65),(R Z5548 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6736,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3759,(R Z7691 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4263 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z932,Z5282,Z932,Z932⟩,⟨(R Z1922 u117 117),Z5680,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6953,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4386 u93 93),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u71 Z1171 71),(R Z5373 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2189,(R Z5857 u117 117),Z2189,Z2189⟩,⟨Z3319,(R (R Z7267 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z515 u12 12),Z4667,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u76 Z1439 76),Z5474,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2322,Z6414,Z2322,Z2322⟩,⟨Z3525,(R (R Z7534 u40 40) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z722 7),(R Z5142 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R Z5567 u93 93),Z1746,Z1746⟩,⟨(R Z2556 u117 117),Z6786,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3803,(R Z7747 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4284 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5320 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1977,Z5714,Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R (R Z7027 u40 40) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4414 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1217,(R Z5391 u90 90),Z1217,Z1217⟩,⟨Z2226,Z6070,Z2226,Z2226⟩,⟨Z3355,(R (R (R Z7357 u28 28) u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z579 76),(R Z5066 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1585,(R Z5511 u93 93),Z1585,Z1585⟩,⟨(R u126 Z2386 126),(R Z6542 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3620,Z7584,Z3620,Z3620⟩⟩,⟨⟨(R u78 Z787 78),(R Z5180 u84 84),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1766,Z5593,Z1766,Z1766⟩,⟨(R Z2634 u52 52),Z6815,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3840,Z7783,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z141,(R Z4307 u90 90),Z141,Z141⟩,⟨(R u30 Z1078 30),(R (R Z5337 u90 90) u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u57 Z2089 57),Z5769,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R (R Z7123 u40 40) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4476,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R Z5410 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2248,Z6178,Z2248,Z2248⟩,⟨Z3422,Z7428,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z595 76),(R Z5093 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5528 u93 93) u117 117),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2438,Z6642,Z2438,Z2438⟩,⟨Z3707,(R (R Z7623 u40 40) u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z817 1),(R Z5206 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1813,Z5617,Z1813,Z1813⟩,⟨(R u116 Z2698 116),Z6850,(R u116 Z2698 116),(R u116 Z2698 116)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4190 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,Z5242,Z887,Z887⟩,⟨(R u116 Z1864 116),Z5664,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2848,Z6908,Z2848,Z2848⟩⟩,⟨⟨Z247,Z4364,Z247,Z247⟩,⟨(R u7 Z1141 7),(R (R Z5359 u90 90) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2160 u58 58),Z5814,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3205 126),Z7216,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z450,Z4594,Z450,Z450⟩,⟨Z1376,Z5444,Z1376,Z1376⟩,⟨(R u76 Z2284 76),Z6338,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3501,Z7503,Z3501,Z3501⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5121 u84 84),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1706,(R Z5553 u93 93),Z1706,Z1706⟩,⟨(R (R Z2506 u104 104) u128 128),Z6747,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3775,(R (R Z7707 u40 40) u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4268 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,Z5292,Z943,Z943⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5685,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z6972 u28 28),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4390 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R Z5377 u90 90),Z1182,Z1182⟩,⟨Z2200,Z5970,Z2200,Z2200⟩,⟨Z3323,(R (R Z7283 u40 40) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z520 76),Z4700,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1461,Z5481,Z1461,Z1461⟩,⟨Z2334,Z6450,Z2334,Z2334⟩,⟨Z3563,(R (R Z7552 u40 40) u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z739 71),(R Z5150 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1754,(R (R Z5573 u93 93) u117 117),Z1754,Z1754⟩,⟨(R (R Z2584 u52 52) u58 58),Z6799,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3823,(R (R (R Z7754 u28 28) u40 40) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4291 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,(R Z5324 u90 90),Z1044,Z1044⟩,⟨(R u7 Z1995 7),Z5727,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),Z7076,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4432,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1228,(R Z5395 u90 90),Z1228,Z1228⟩,⟨Z2233,Z6106,Z2233,Z2233⟩,⟨Z3375,(R (R Z7383 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u127 Z1597 127),(R Z5515 u93 93),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6558 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3645,(R (R (R Z7592 u28 28) u40 40) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u78 (R u76 Z795 76) 78),(R (R Z5194 u90 90) u93 93),(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨Z1773,Z5599,Z1773,Z1773⟩,⟨(R u116 Z2642 116),(R (R Z6824 u40 40) u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3859,(R (R Z7808 u40 40) u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4316 u93 93),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u30 Z1087 30),(R Z5342 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2112 121),Z5777,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),(R (R Z7140 u40 40) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z386 u104 104),Z4490,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5418 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2256,Z6210,Z2256,Z2256⟩,⟨Z3428,Z7455,Z3428,Z3428⟩⟩,⟨⟨Z599,(R (R Z5104 u84 84) u93 93),Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z5533 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2444 127),(R (R Z6674 u40 40) u104 104),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3713,Z7637,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z843 65),(R Z5222 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1817,Z5625,Z1817,Z1817⟩,⟨(R u116 Z2706 116),(R (R Z6864 u40 40) u104 104),(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R Z4137 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4150 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z5227 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,Z5633,Z1833,Z1833⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z6874 u40 40) u104 104),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u76 Z182 76),Z4332,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1114,(R Z5347 u90 90),Z1114,Z1114⟩,⟨(R u121 Z2123 121),Z5793,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3059 121),(R (R Z7164 u40 40) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4542,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1361,(R Z5423 u93 93),Z1361,Z1361⟩,⟨Z2271,Z6262,Z2271,Z2271⟩,⟨Z3446,(R (R Z7474 u40 40) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z5109 u84 84) u93 93),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u1 Z1677 1),(R Z5539 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6716,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3725,Z7654,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4255 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5262,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1893,Z5669,Z1893,Z1893⟩,⟨(R u127 Z2859 127),Z6921,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4374 u93 93),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u7 Z1149 7),(R Z5365 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2177,Z5825,Z2177,Z2177⟩,⟨(R u127 Z3257 127),(R (R Z7233 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z470 76),Z4614,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1390,Z5452,Z1390,Z1390⟩,⟨Z2289,Z6370,Z2289,Z2289⟩,⟨Z3512,(R (R Z7517 u40 40) u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z707 7),(R Z5130 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,(R Z5559 u93 93),Z1726,Z1726⟩,⟨(R u57 Z2521 57),Z6773,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3783,(R (R Z7724 u40 40) u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4275 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R (R Z5313 u90 90) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1959,Z5693,Z1959,Z1959⟩,⟨(R u57 Z2946 57),(R Z6995 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4398 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1200,(R Z5383 u90 90),Z1200,Z1200⟩,⟨Z2213,Z5998,Z2213,Z2213⟩,⟨Z3333,(R (R Z7327 u40 40) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z545,(R Z5058 u84 84),Z545,Z545⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5490 u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2345 u125 125),(R Z6494 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3572,Z7570,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z748 71),(R Z5163 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1759,(R Z5584 u93 93),Z1759,Z1759⟩,⟨Z2596,(R Z6808 u28 28),Z2596,Z2596⟩,⟨Z3829,(R (R (R Z7760 u28 28) u40 40) u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4297 u90 90) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1070 u93 93),(R (R Z5330 u90 90) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2019 71),Z5755,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7090 u40 40) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4444,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1234 u84 84),(R Z5401 u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2240,(R Z6130 u28 28),Z2240,Z2240⟩,⟨Z3385,Z7400,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5079 u84 84) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u30 Z1620 30),(R Z5521 u93 93),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2406,Z6602,Z2406,Z2406⟩,⟨Z3656,Z7605,Z3656,Z3656⟩⟩,⟨⟨(R u78 Z800 78),(R Z5199 u90 90),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1788,Z5609,Z1788,Z1788⟩,⟨(R u116 Z2649 116),Z6835,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3864,(R (R Z7824 u40 40) u104 104),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4162 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R (R Z5231 u93 93) u117 117),Z864,Z864⟩,⟨(R u116 Z1847 116),Z5640,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2735,Z6885,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4342,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5352 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2131,Z5800,Z2131,Z2131⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7196,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4555,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R (R Z5427 u93 93) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2275 76),(R Z6310 u28 28),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3471,Z7493,Z3471,Z3471⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5113 u84 84) u93 93),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1694 65),(R Z5544 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2484,Z6733,Z2484,Z2484⟩,⟨Z3737,Z7674,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4259 u90 90) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z5272,Z926,Z926⟩,⟨Z1919,Z5674,Z1919,Z1919⟩,⟨(R Z2874 u117 117),Z6940,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z289,(R Z4382 u93 93),Z289,Z289⟩,⟨(R u71 Z1165 71),(R (R Z5369 u90 90) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2186,Z5844,Z2186,Z2186⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7251 u28 28),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z493,Z4654,Z493,Z493⟩,⟨(R u76 Z1426 76),Z5466,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6390,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3521,(R (R (R Z7526 u28 28) u40 40) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z716 7),(R Z5138 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1735,(R Z5563 u93 93),Z1735,Z1735⟩,⟨(R u121 Z2542 121),Z6781,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3789,(R Z7737 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4281 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z976,(R Z5317 u90 90),Z976,Z976⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5703 u117 117),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2951 121),Z7016,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4403 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1207,(R Z5387 u90 90),Z1207,Z1207⟩,⟨Z2221,Z6018,Z2221,Z2221⟩,⟨Z3351,(R (R Z7348 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z576 76),(R Z5063 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1574,Z5501,Z1574,Z1574⟩,⟨(R u126 Z2380 126),Z6518,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3608,Z7581,Z3608,Z3608⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R Z5170 u84 84),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1763,Z5590,Z1763,Z1763⟩,⟨Z2625,Z6812,Z2625,Z2625⟩,⟨Z3835,Z7776,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4302 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5334 u90 90) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2024 u104 104),Z5762,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3022 57),Z7112,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4464,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R Z5406 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2244,(R (R Z6150 u40 40) u104 104),Z2244,Z2244⟩,⟨Z3412,Z7416,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1649,(R Z5525 u93 93),Z1649,Z1649⟩,⟨(R u127 Z2433 127),Z6626,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3672,(R (R Z7613 u40 40) u104 104),Z3672,Z3672⟩⟩,⟨⟨Z804,(R Z5203 u90 90),Z804,Z804⟩,⟨Z1799,(R Z5613 u117 117),Z1799,Z1799⟩,⟨(R u116 Z2694 116),(R (R (R Z6843 u28 28) u40 40) u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3881,(R (R Z7843 u40 40) u104 104),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4180 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z879,Z5239,Z879,Z879⟩,⟨(R u116 Z1858 116),Z5660,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2825,Z6904,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4352,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5356 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,Z5805,Z2151,Z2151⟩,⟨(R u116 Z3106 116),Z7208,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4578,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,Z5435,Z1372,Z1372⟩,⟨(R u76 Z2281 76),Z6326,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3491,Z7497,Z3491,Z3491⟩⟩,⟨⟨(R u78 Z693 78),(R Z5118 u84 84),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1701 65),(R Z5549 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2503 u128 128),Z6737,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3760,(R (R (R Z7692 u28 28) u40 40) u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z35,(R Z4264 u90 90),Z35,Z35⟩,⟨Z938,Z5285,Z938,Z938⟩,⟨(R Z1923 u117 117),Z5681,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R Z6954 u40 40) u104 104),(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩⟩,⟨⟨Z296,(R Z4387 u93 93),Z296,Z296⟩,⟨(R u71 Z1172 71),(R Z5374 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2194,Z5860,Z2194,Z2194⟩,⟨Z3320,(R (R Z7273 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R Z517 u12 12),Z4674,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5475,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2323,Z6418,Z2323,Z2323⟩,⟨Z3545,(R (R Z7541 u40 40) u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z723 7),(R Z5146 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,(R (R Z5568 u93 93) u117 117),Z1749,Z1749⟩,⟨Z2560,Z6787,Z2560,Z2560⟩,⟨Z3805,(R Z7748 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4286 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5321 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1990 7),Z5717,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),Z7047,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4415 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,(R Z5392 u90 90),Z1222,Z1222⟩,⟨Z2228,(R (R Z6082 u40 40) u104 104),Z2228,Z2228⟩,⟨Z3357,(R Z7358 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z580 76),(R Z5067 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u127 Z1586 127),(R Z5512 u93 93),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2388 126),(R Z6546 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3627,(R Z7589 u28 28),Z3627,Z3627⟩⟩,⟨⟨(R u78 Z788 78),(R Z5181 u84 84),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1767,(R Z5594 u117 117),Z1767,Z1767⟩,⟨(R Z2635 u52 52),Z6817,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3841,(R (R Z7787 u40 40) u104 104),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z157,(R Z4308 u90 90),Z157,Z157⟩,⟨Z1079,(R (R Z5338 u90 90) u93 93),Z1079,Z1079⟩,⟨(R u57 Z2091 57),Z5771,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7131 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4478,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5412 u90 90) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2250,(R Z6194 u28 28),Z2250,Z2250⟩,⟨Z3424,(R (R Z7439 u40 40) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z596 76),(R Z5096 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5529 u93 93),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u127 Z2439 127),(R (R Z6654 u40 40) u104 104),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3708,(R (R Z7624 u40 40) u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z823 1),(R Z5208 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1814,Z5618,Z1814,Z1814⟩,⟨(R u116 Z2700 116),(R (R Z6851 u40 40) u104 104),(R u116 Z2700 116),(R u116 Z2700 116)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4192 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R Z5243 u117 117),Z897,Z897⟩,⟨(R Z1866 u104 104),Z5665,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2850 u63 63),Z6911,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z263,(R Z4369 u93 93),Z263,Z263⟩,⟨(R u7 Z1143 7),(R Z5360 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5818,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),Z7221,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z460,Z4596,Z460,Z460⟩,⟨Z1379,Z5445,Z1379,Z1379⟩,⟨Z2285,Z6350,Z2285,Z2285⟩,⟨Z3503,Z7505,Z3503,Z3503⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5122 u84 84),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1712,(R Z5554 u93 93),Z1712,Z1712⟩,⟨Z2507,Z6749,Z2507,Z2507⟩,⟨Z3776,Z7712,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4270 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z954,Z5300,Z954,Z954⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5687,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z6976,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4391 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1193,(R (R Z5378 u90 90) u117 117),Z1193,Z1193⟩,⟨Z2204,Z5974,Z2204,Z2204⟩,⟨Z3324,(R (R Z7284 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z522 76),Z4704,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5482,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2336,Z6462,Z2336,Z2336⟩,⟨Z3564,(R (R Z7557 u40 40) u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z740 71),(R Z5151 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,(R Z5574 u93 93),Z1755,Z1755⟩,⟨(R (R Z2585 u54 54) u58 58),Z6800,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3824,(R Z7755 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4292 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,(R Z5325 u90 90),Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R Z5728 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),(R (R Z7077 u40 40) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4434,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R Z5397 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2236,Z6110,Z2236,Z2236⟩,⟨Z3376,Z7384,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5075 u84 84) u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u127 Z1598 127),(R Z5516 u93 93),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6566 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3647,(R Z7593 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u78 (R u76 Z796 76) 78),(R Z5195 u90 90),(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,⟨Z1777,Z5600,Z1777,Z1777⟩,⟨(R u116 Z2643 116),(R Z6829 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3860,(R (R Z7809 u40 40) u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z164,Z4318,Z164,Z164⟩,⟨Z1088,(R Z5343 u90 90),Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z5786,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7147 u40 40) u104 104),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z387,Z4494,Z387,Z387⟩,⟨Z1341,(R Z5419 u93 93),Z1341,Z1341⟩,⟨Z2259,(R (R Z6214 u40 40) u104 104),Z2259,Z2259⟩,⟨Z3430,(R (R Z7456 u40 40) u104 104),Z3430,Z3430⟩⟩,⟨⟨Z611,(R (R Z5105 u84 84) u93 93),Z611,Z611⟩,⟨(R u1 Z1666 1),(R Z5534 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2446 127),(R (R Z6678 u40 40) u104 104),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3716,(R Z7643 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z845 65),(R Z5223 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z5626,Z1818,Z1818⟩,⟨(R u116 Z2709 116),Z6865,(R u116 Z2709 116),(R u116 Z2709 116)⟩,(R Z4138 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4154 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R Z5228 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5634 u117 117),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u116 (R Z2717 u84 84) 116),(R (R Z6875 u40 40) u104 104),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨(R u76 Z185 76),Z4334,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1123 u94 94),(R (R Z5348 u90 90) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),Z5794,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3060 121),(R (R Z7166 u40 40) u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4548,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1362 u28 28),(R Z5424 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u76 Z2272 76),(R (R Z6274 u40 40) u104 104),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3447,Z7476,Z3447,Z3447⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z5110 u84 84) u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1680,(R Z5540 u93 93),Z1680,Z1680⟩,⟨(R (R Z2477 u46 46) u64 64),Z6723,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3729,(R (R Z7662 u40 40) u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4256 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5263,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1894,Z5670,Z1894,Z1894⟩,⟨(R u127 Z2860 127),Z6926,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4375 u93 93),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u71 Z1158 71),(R Z5366 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2180,(R Z5828 u117 117),Z2180,Z2180⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7242,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u78 (R u76 Z477 76) 78),Z4624,(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨Z1391,(R Z5460 u117 117),Z1391,Z1391⟩,⟨Z2295,Z6374,Z2295,Z2295⟩,⟨Z3515,(R Z7523 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z710 7),(R Z5132 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,(R Z5560 u93 93),Z1729,Z1729⟩,⟨(R u57 Z2522 57),(R (R Z6774 u40 40) u104 104),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3784,(R (R Z7726 u40 40) u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4276 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z968 u84 84),(R Z5314 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1968,(R Z5694 u117 117),Z1968,Z1968⟩,⟨(R u57 Z2947 57),(R (R (R Z6996 u28 28) u40 40) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4399 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1201,(R Z5384 u90 90),Z1201,Z1201⟩,⟨Z2216,Z6002,Z2216,Z2216⟩,⟨Z3335,Z7337,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5059 u84 84) u93 93),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5494,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2346 u125 125),Z6498,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3574,Z7572,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z749 71),(R Z5165 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1760,Z5587,Z1760,Z1760⟩,⟨(R u116 Z2602 116),Z6809,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3830,(R (R (R Z7762 u28 28) u40 40) u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4298 u90 90) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5331 u90 90) u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2021 71),(R Z5757 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,Z7096,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),Z4446,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R Z5403 u90 90),Z1235,Z1235⟩,⟨Z2241,Z6134,Z2241,Z2241⟩,⟨Z3386,Z7405,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5080 u84 84) u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1637,(R Z5522 u93 93),Z1637,Z1637⟩,⟨Z2408,(R (R Z6610 u40 40) u104 104),Z2408,Z2408⟩,⟨Z3658,Z7606,Z3658,Z3658⟩⟩,⟨⟨(R u76 Z801 76),(R Z5200 u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1791,Z5610,Z1791,Z1791⟩,⟨Z2658,(R Z6840 u28 28),Z2658,Z2658⟩,⟨Z3866,(R (R Z7833 u40 40) u104 104),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4166 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,(R Z5232 u93 93),Z866,Z866⟩,⟨(R u116 Z1852 116),Z5644,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6895,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4344,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5353 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2136,Z5802,Z2136,Z2136⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7203,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4558,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1366 u28 28),(R Z5428 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u76 Z2277 76),Z6314,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3472,Z7494,Z3472,Z3472⟩⟩,⟨⟨(R u78 Z685 78),(R Z5115 u84 84),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1695 65),(R Z5546 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2487,Z6734,Z2487,Z2487⟩,⟨Z3738,(R (R Z7678 u40 40) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4260 u90 90) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,Z5278,Z928,Z928⟩,⟨(R Z1920 u117 117),(R Z5676 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2878,(R (R Z6941 u40 40) u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z290 78),(R Z4383 u93 93),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1167 71),(R Z5370 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2187,(R Z5847 u117 117),Z2187,Z2187⟩,⟨Z3317,(R (R (R Z7252 u28 28) u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z509,Z4662,Z509,Z509⟩,⟨Z1427,(R Z5469 u117 117),Z1427,Z1427⟩,⟨(R (R Z2320 u46 46) u61 61),Z6406,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3522,(R Z7530 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z719 7),(R Z5139 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1741,(R Z5564 u93 93),Z1741,Z1741⟩,⟨(R u121 Z2547 121),Z6782,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3792,(R Z7741 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4282 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z982,(R Z5318 u90 90),Z982,Z982⟩,⟨(R Z1975 u118 118),Z5709,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2952 121),(R (R Z7017 u40 40) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4404 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R Z5388 u90 90),Z1210,Z1210⟩,⟨Z2222,Z6030,Z2222,Z2222⟩,⟨Z3352,(R Z7353 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z577 76),(R Z5064 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1577 u63 63),(R Z5509 u93 93),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2382 126),(R Z6534 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3610,Z7582,Z3610,Z3610⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z5172 u84 84),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1764,Z5591,Z1764,Z1764⟩,⟨Z2629,(R (R Z6813 u40 40) u104 104),Z2629,Z2629⟩,⟨Z3837,(R (R Z7777 u40 40) u104 104),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4304 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R (R Z5335 u90 90) u93 93),Z1076,Z1076⟩,⟨Z2083,Z5765,Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R (R Z7113 u40 40) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4472,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1250 57),(R (R Z5408 u90 90) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2245,Z6154,Z2245,Z2245⟩,⟨Z3413,Z7417,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5085 u84 84) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1653 u94 94),(R Z5526 u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u127 Z2435 127),(R (R Z6634 u40 40) u104 104),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3675,Z7614,Z3675,Z3675⟩⟩,⟨⟨Z811,(R (R Z5204 u90 90) u117 117),Z811,Z811⟩,⟨Z1805,Z5614,Z1805,Z1805⟩,⟨(R u116 Z2695 116),(R Z6844 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨(R Z3903 u84 84),(R (R Z7845 u40 40) u104 104),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4182 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z882,Z5240,Z882,Z882⟩,⟨Z1859,Z5661,Z1859,Z1859⟩,⟨Z2826,Z6905,Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4358,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5357 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5809,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u116 Z3117 116),Z7209,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z436,Z4582,Z436,Z436⟩,⟨Z1373,Z5436,Z1373,Z1373⟩,⟨Z2282,(R (R Z6330 u40 40) u104 104),Z2282,Z2282⟩,⟨Z3498,Z7501,Z3498,Z3498⟩⟩,⟨⟨(R u78 Z696 78),(R Z5119 u84 84),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1703 65),(R Z5551 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6742,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3762,(R Z7693 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4266 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z940,Z5286,Z940,Z940⟩,⟨Z1924,Z5682,Z1924,Z1924⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z6965,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4388 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z5375 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,Z5958,Z2196,Z2196⟩,⟨Z3321,(R (R Z7278 u40 40) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R Z518 u12 12),Z4682,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u30 Z1450 30),Z5476,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2325,(R (R Z6430 u40 40) u104 104),Z2325,Z2325⟩,⟨Z3547,Z7542,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z733 71),(R Z5148 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1750,(R Z5569 u93 93),Z1750,Z1750⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6788 u40 40) u104 104),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3806,(R (R (R Z7749 u28 28) u40 40) u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4288 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R Z5322 u90 90),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z5719,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R (R Z7048 u40 40) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4416 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1223,(R (R Z5393 u90 90) u117 117),Z1223,Z1223⟩,⟨Z2230,Z6086,Z2230,Z2230⟩,⟨Z3372,Z7364,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z581 76),(R Z5071 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u127 Z1588 127),(R Z5513 u93 93),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R (R Z6550 u28 28) u40 40) u104 104),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3633,(R Z7590 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5188 u84 84) u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1770,Z5596,Z1770,Z1770⟩,⟨(R Z2637 u52 52),Z6818,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3854,(R (R Z7798 u40 40) u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z160,(R Z4314 u93 93),Z160,Z160⟩,⟨Z1082,(R Z5340 u90 90),Z1082,Z1082⟩,⟨(R u57 Z2093 57),Z5772,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3046 121),(R (R (R Z7132 u28 28) u40 40) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4484,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1296,(R (R Z5413 u90 90) u117 117),Z1296,Z1296⟩,⟨Z2253,Z6202,Z2253,Z2253⟩,⟨Z3425,(R Z7447 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5102 u84 84) u93 93),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5530 u93 93),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u127 Z2441 127),Z6658,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3710,Z7627,Z3710,Z3710⟩⟩,⟨⟨Z833,Z5211,Z833,Z833⟩,⟨Z1815,Z5619,Z1815,Z1815⟩,⟨(R u116 Z2703 116),(R (R Z6858 u40 40) u104 104),(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4200 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z909,Z5248,Z909,Z909⟩,⟨Z1871,Z5666,Z1871,Z1871⟩,⟨(R Z2851 u63 63),(R (R Z6912 u40 40) u104 104),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4370 u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1145 7),(R Z5361 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5819 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u127 Z3254 127),(R (R Z7222 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),Z4598,(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1386,Z5446,Z1386,Z1386⟩,⟨(R u76 Z2286 76),Z6358,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3505,(R Z7512 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5124 u84 84),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1720,(R (R Z5555 u93 93) u117 117),Z1720,Z1720⟩,⟨(R u57 Z2509 57),Z6757,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3778,(R (R Z7713 u40 40) u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4271 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,Z5301,Z961,Z961⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5689 u117 117),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R Z6982 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4392 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1195,(R Z5379 u90 90),Z1195,Z1195⟩,⟨Z2207,Z5978,Z2207,Z2207⟩,⟨Z3325,Z7301,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z523 76),(R Z4712 u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5483,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2339,(R (R Z6474 u40 40) u104 104),Z2339,Z2339⟩,⟨Z3568,(R (R Z7558 u40 40) u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z742 71),(R Z5155 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,(R Z5575 u93 93),Z1756,Z1756⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6801 u40 40) u104 104),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3825,(R Z7756 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z87,(R Z4294 u90 90),Z87,Z87⟩,⟨Z1047,(R (R Z5327 u90 90) u93 93),Z1047,Z1047⟩,⟨(R u7 Z1997 7),(R Z5739 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7082,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4438,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1230 u84 84),(R Z5398 u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2237,Z6114,Z2237,Z2237⟩,⟨Z3378,Z7387,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5076 u84 84) u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1600 u93 93),(R (R Z5517 u93 93) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2401,Z6570,Z2401,Z2401⟩,⟨Z3649,(R Z7596 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u78 (R u76 Z797 76) 78),(R Z5196 u90 90),(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨Z1779,Z5601,Z1779,Z1779⟩,⟨(R u116 Z2645 116),Z6832,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3861,(R (R Z7811 u40 40) u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4322,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1103,(R Z5344 u90 90),Z1103,Z1103⟩,⟨(R u121 Z2117 121),Z5789,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R Z7153 u40 40) u104 104),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4500 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1353,(R Z5420 u93 93),Z1353,Z1353⟩,⟨(R Z2266 u12 12),Z6218,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3441,(R (R Z7463 u40 40) u104 104),Z3441,Z3441⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z5106 u84 84) u93 93),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u1 Z1672 1),(R Z5535 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2449,(R (R Z6686 u40 40) u104 104),Z2449,Z2449⟩,⟨Z3718,(R Z7646 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z847 65),(R Z5224 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,Z5627,Z1820,Z1820⟩,⟨(R u116 Z2713 116),(R (R Z6869 u40 40) u104 104),(R u116 Z2713 116),(R u116 Z2713 116)⟩,(R Z4139 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27777 ok27777)
