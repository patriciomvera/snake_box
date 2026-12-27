import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s30911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (node (lf 1008911880453079184) (lf 8043645201829859950636) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9371810785588483047582) (lf 9371927890719907987540) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 6913040483)) (node (node (lf 13490069641) (lf 136352864755784) (lf 13490069641) (lf 13490069641)) (node (lf 12416589961) (lf 1117004869854134324) (lf 12416589961) (lf 12416589961)) (node (lf 12027736546106405347334) (lf 6051198665889813790732) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 58830449360938)) (node (node (lf 14026940557) (lf 136351925338170) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446959) (lf 8634103147273783115830) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724033677) (lf 101165136805910) (lf 114912724033677) (lf 114912724033677)) (lf 2023635)) (node (node (lf 6789122479188201341064) (lf 981884780365135900) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288719513) (lf 9371972915721065496640) (lf 106115288719513) (lf 106115288719513)) (node (lf 14295916691) (lf 855780692129726512) (lf 14295916691) (lf 14295916691)) (lf 3277079))) (node (node (node (lf 1204359) (lf 123155503997024) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 8486457131592242069548) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 8486511200076538052698) (lf 1597507) (lf 1597507)) (lf 55531914428452)) (node (node (lf 81000833945388945089052676) (lf 1080990361923141643) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167055019) (lf 8855446060660679245876) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933703852101) (lf 6272586616372495335436) (lf 48933703852101) (lf 48933703852101)) (lf 62129856897071)) (node (node (lf 14161191059) (lf 136352864862280) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607889) (lf 7822320309438543102010) (lf 132504104607889) (lf 132504104607889)) (node (lf 7449862223) (lf 8781505947684724785178) (lf 7449862223) (lf 7449862223)) (lf 16577781943)) (node (node (lf 981886983952621706) (lf 1026930672914726940) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 34088820228122) (lf 8486457146985404858440) (lf 34088820228122) (lf 34088820228122)) (node (lf 117112082825364) (lf 8781532989073698357310) (lf 117112082825364) (lf 117112082825364)) (lf 3227943))) (node (node (node (lf 4630618117) (lf 1035922479140667403) (lf 4630618117) (lf 4630618117)) (node (lf 15369412773) (lf 9371972904725949218860) (lf 15369412773) (lf 15369412773)) (node (lf 55531042021443) (lf 1117019166458298464) (lf 55531042021443) (lf 55531042021443)) (lf 15503777959)) (node (node (lf 385055) (lf 139648178307100) (lf 385055) (lf 385055)) (node (lf 97318390292645) (lf 8412553067204515938358) (lf 97318390292645) (lf 97318390292645)) (node (lf 50033081294923) (lf 855760900920426508) (lf 50033081294923) (lf 50033081294923)) (lf 140203907735727)) (node (node (lf 117110136283283) (lf 136354475475040) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824083) (lf 1117012566838296634) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298454544) (lf 855785095276511268) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3187075)) (node (node (lf 6375612447) (lf 1035947767908483100) (lf 6375612447) (lf 6375612447)) (node (lf 1482925) (lf 8634103157169387765832) (lf 1482925) (lf 1482925)) (lf 51683154083914) (lf 3350935))) (node (node (node (lf 188423) (lf 136351924568075) (lf 188423) (lf 188423)) (node (lf 15503581351) (lf 8043645206227906461748) (lf 15503581351) (lf 15503581351)) (node (lf 112713432342661) (lf 7453115184498247565320) (lf 112713432342661) (lf 112713432342661)) (lf 16712081637)) (node (node (lf 1695919) (lf 1144013271600185396) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 9371846809433940754486) (lf 7449468971) (lf 7449468971)) (node (lf 8634004080183119200394) (lf 720657310145576980) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7584202832)) (node (node (lf 10268893331) (lf 1026915279751708700) (lf 10268893331) (lf 10268893331)) (node (lf 531458844581576726) (lf 1117002671636152384) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 132506252353681) (lf 1071957877524906022) (lf 132506252353681) (lf 132506252353681)) (lf 3244301)) (node (node (lf 53330676293661) (lf 8264952087519248678956) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691372719) (lf 8634031101774372962380) (lf 106115691372719) (lf 106115691372719)) (lf 12913288357382577569822) (lf 3260753)))) (node (node (node (node (lf 548869) (lf 109960223064075) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 7822320301741961707564) (lf 2885984291) (lf 2885984291)) (node (lf 4362584112) (lf 1117015867118059604) (lf 4362584112) (lf 4362584112)) (lf 15772459235)) (node (node (lf 106507) (lf 136353669611531) (lf 106507) (lf 106507)) (node (lf 828759099600830600) (lf 8486457135990288580660) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15503794375) (lf 828743704692031500) (lf 15503794375) (lf 15503794375)) (lf 129207851638955)) (node (node (lf 11879587985) (lf 981890282084319296) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 9371981917422762115126) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 112713499443340) (lf 6272613645666841002010) (lf 112713499443340) (lf 112713499443340)) (lf 1728691)) (node (node (lf 828750302635262088) (lf 981886979388424220) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953526453) (lf 1117024661869035584) (lf 12953526453) (lf 12953526453)) (node (lf 14698569923) (lf 936853188446388286) (lf 14698569923) (lf 14698569923)) (lf 3244315))) (node (node (node (lf 1597579) (lf 139648178413694) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 8265123224305089069100) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 8634103167064992415834) (lf 13356277955) (lf 13356277955)) (lf 125909249589412)) (node (node (lf 774698310208405636) (lf 136355146457194) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8633913991695816810634) (lf 1117018063993864244) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912455614661) (lf 6272613637970259607564) (lf 114912455614661) (lf 114912455614661)) (lf 69826438291535)) (node (node (lf 12013756563) (lf 1008922874964869204) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 8633977048683239768122) (lf 3959857203) (lf 3959857203)) (node (lf 13893198023) (lf 855785095008075808) (lf 13893198023) (lf 13893198023)) (lf 69826438225983)) (node (node (lf 18143888236557) (lf 136352864206876) (lf 18143888236557) (lf 18143888236557)) (node (lf 12550824091) (lf 9371900862525073948744) (lf 12550824091) (lf 12550824091)) (node (lf 16510501062) (lf 936853182003937342) (lf 16510501062) (lf 16510501062)) (lf 3162411))) (node (node (node (lf 9463472261) (lf 1144008871808172043) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 9371999926323713490988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 1117019166726733924) (lf 55531042086981) (lf 55531042086981)) (lf 131407143297191)) (node (node (lf 1187979) (lf 136350985814060) (lf 1187979) (lf 1187979)) (node (lf 11611234445) (lf 7822284278442500816950) (lf 11611234445) (lf 11611234445)) (node (lf 58829979639883) (lf 909804096448970764) (lf 58829979639883) (lf 58829979639883)) (lf 140203773485263)) (node (node (lf 117110136283269) (lf 1144039659879252068) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557179412) (lf 9371972912422530613306) (lf 3557179412) (lf 3557179412)) (node (lf 123709085573321) (lf 855774095059959844) (lf 123709085573321) (lf 123709085573321)) (lf 3260675)) (node (node (lf 4228112407) (lf 1053965465221333020) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244527) (lf 8634112164368642523208) (lf 35738356244527) (lf 35738356244527)) (lf 14698561738) (lf 3162439))) (node (node (node (lf 1237127) (lf 981890277923356679) (lf 1237127) (lf 1237127)) (node (lf 1368229) (lf 7527172400960118521908) (lf 1368229) (lf 1368229)) (node (lf 125907840311429) (lf 855785093397463048) (lf 125907840311429) (lf 125907840311429)) (lf 2040037)) (node (node (lf 2214731789) (lf 954863186761908278) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 8265096208204882935862) (lf 11879702699) (lf 11879702699)) (node (lf 1679437) (lf 882806691967041556) (lf 1679437) (lf 1679437)) (lf 16175194321)) (node (node (lf 12282159251) (lf 1144008871808172060) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841239) (lf 8265096213702441074752) (lf 105015642841239) (lf 105015642841239)) (node (lf 8855446076609906966672) (lf 8781505954281794551846) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3211535)) (node (node (lf 87046201075363972919820304) (lf 6863008545114027376684) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 140200686117023) (lf 1117015866581188684) (lf 140200686117023) (lf 140200686117023)) (lf 53332689952801) (lf 3227993)))) (node (node (node (node (lf 286739) (lf 10201686044) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 1117002670293975084) (lf 12013838499) (lf 12013838499)) (node (lf 12953575601) (lf 8855464092651374805076) (lf 12953575601) (lf 12953575601)) (lf 15504007363)) (node (node (lf 1155211) (lf 136354072715354) (lf 1155211) (lf 1155211)) (node (lf 58827831894059) (lf 8412697181293080428596) (lf 58827831894059) (lf 58827831894059)) (node (lf 8486430125394151096454) (lf 7453151215494289850380) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 129207784521898)) (node (node (lf 1204243) (lf 136352327991360) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 7379562422871689527354) (lf 16174686383) (lf 16174686383)) (node (lf 5436465223) (lf 720660608680460314) (lf 5436465223) (lf 5436465223)) (lf 7986798647)) (node (node (lf 50031738707987) (lf 954868679756480540) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711688377) (lf 8265060189303468556360) (lf 16711688377) (lf 16711688377)) (node (lf 48384216547396) (lf 936857586492899398) (lf 48384216547396) (lf 48384216547396)) (lf 3244321))) (node (node (node (lf 7158066364012550996100) (lf 109960491499548) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 8855419034664868462636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624729795) (lf 1117019166055645274) (lf 13624729795) (lf 13624729795)) (lf 531485236082262054)) (node (node (lf 918828891447050372) (lf 105563317338140) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941055131685) (lf 9371999930721760002100) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614601) (lf 828753600296828940) (lf 114912455614601) (lf 114912455614601)) (lf 110621361578709332299202606)) (node (node (lf 46731190509587) (lf 136353670168660) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282405043) (lf 7822338323837052616762) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 7674701306558673305632) (lf 53331750395977) (lf 53331750395977)) (lf 69826371108926)) (node (node (lf 17594132414484) (lf 136353132675100) (lf 17594132414484) (lf 17594132414484)) (node (lf 105015911211163) (lf 8634058121173113978952) (lf 105015911211163) (lf 105015911211163)) (node (lf 16510402710) (lf 1071961172301512766) (lf 16510402710) (lf 16510402710)) (lf 3309867))) (node (node (node (lf 10000375941) (lf 1080962874132037643) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 8043600170231632674868) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681079912863791333380) (lf 1144050660095803492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16711999717)) (node (node (lf 1695889) (lf 954862087250280500) (lf 1695889) (lf 1695889)) (node (lf 792728653582860428) (lf 8486367065097252634678) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99740291233317385788735498) (lf 6125012668180596998164) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 9372026984762366017742)) (node (node (lf 7822230218758660702340) (lf 136355549216880) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170917) (lf 1117024661466382394) (lf 12148170917) (lf 12148170917)) (node (lf 132505178579145) (lf 828759099599880230) (lf 132505178579145) (lf 132505178579145)) (lf 3178761)) (node (node (lf 10805829783) (lf 136354743484444) (lf 10805829783) (lf 10805829783)) (node (lf 69823350956079) (lf 8855491107652069310536) (lf 69823350956079) (lf 69823350956079)) (lf 53332690034767) (lf 3293511))) (node (node (node (lf 1188959098322862084) (lf 918844280247222283) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1515687) (lf 8486403092794760036404) (lf 1515687) (lf 1515687)) (node (lf 8412634141899923931268) (lf 7305766411889671651336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1974473)) (node (node (lf 3288473609) (lf 1080963976328511542) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 8265123229802647207990) (lf 11745452199) (lf 11745452199)) (node (lf 44535388872717) (lf 101165002637332) (lf 44535388872717) (lf 44535388872717)) (lf 132507124760752)) (node (node (lf 84122774184073) (lf 981883680853491740) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 8412697187890150195264) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6107603027) (lf 7674701312056231444522) (lf 6107603027) (lf 6107603027)) (lf 3326223)) (node (node (lf 123708011454623) (lf 8633895976193365557292) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200551866543) (lf 1117018065604477004) (lf 140200551866543) (lf 140200551866543)) (lf 53332622835744) (lf 3211615)))) (node (node (node (node (lf 1138821) (lf 100065759813686) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 1117004869317263404) (lf 15235080355) (lf 15235080355)) (node (lf 106115691323553) (lf 1117021364676280404) (lf 106115691323553) (lf 106115691323553)) (lf 8634112179769926238370)) (node (node (lf 1155085) (lf 136354475368544) (lf 1155085) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 1117012566435643444) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 40136939708425) (lf 8781316788803793485836) (lf 40136939708425) (lf 40136939708425)) (lf 69826572574827)) (node (node (lf 1812127763) (lf 1008916277895102536) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 8412580091001303466042) (lf 106114751766673) (lf 106114751766673)) (node (lf 6375989323) (lf 828759098794573850) (lf 6375989323) (lf 6375989323)) (lf 17114783975)) (node (node (lf 120409073901723) (lf 918844280247222300) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 8855355999663247949896) (lf 1531963) (lf 1531963)) (node (lf 117112149942421) (lf 1071971072872398928) (lf 117112149942421) (lf 117112149942421)) (lf 3227941))) (node (node (node (lf 2483101701) (lf 16643227659) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 1117015864433705004) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235375299) (lf 1144050659424714842) (lf 15235375299) (lf 15235375299)) (lf 16577847527)) (node (node (lf 647185) (lf 123155503644700) (lf 647185) (lf 647185)) (node (lf 26391299309604) (lf 7379535399074901999670) (lf 26391299309604) (lf 26391299309604)) (node (lf 13490495625) (lf 792710506137124876) (lf 13490495625) (lf 13490495625)) (lf 132507192090831)) (node (node (lf 10182981046450943836164) (lf 136354072821850) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550856883) (lf 8855392020763685584954) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192777) (lf 8781587015776552484896) (lf 62128917192777) (lf 62128917192777)) (lf 17114775742)) (node (node (lf 1302559) (lf 1053958868151468060) (lf 1302559) (lf 1302559)) (node (lf 1532085) (lf 8412724213885960978504) (lf 1532085) (lf 1532085)) (node (lf 189121973354568) (lf 1071971067906162768) (lf 189121973354568) (lf 189121973354568)) (lf 3260721))) (node (node (node (lf 13221666949) (lf 136351656796214) (lf 13221666949) (lf 13221666949)) (node (lf 11745419427) (lf 7379535397975390371892) (lf 11745419427) (lf 11745419427)) (node (lf 125907840311491) (lf 1117024664687607914) (lf 125907840311491) (lf 125907840311491)) (lf 16175128777)) (node (node (lf 1302663) (lf 1035926880543096884) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 8412616117599299239990) (lf 4228259887) (lf 4228259887)) (node (lf 129206375243971) (lf 693635712381304852) (lf 129206375243971) (lf 129206375243971)) (lf 9372026984762097385646)) (node (node (lf 10256632915856606773254) (lf 900814488306286620) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 828761849185206420) (lf 8043681241621995257920) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 132505178579089) (lf 909828290939273254) (lf 132505178579089) (lf 132505178579089)) (lf 3293449)) (node (node (lf 12819095703) (lf 136355146186780) (lf 12819095703) (lf 12819095703)) (node (lf 96114251527134608856825886) (lf 9372026963314640552008) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 12913153249393756454942) (lf 3342667))) (node (node (node (lf 1188989885118226438) (lf 1008916274136809479) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1450149) (lf 9371846808334429126708) (lf 1450149) (lf 1450149)) (node (lf 1630279) (lf 8781587002582412951560) (lf 1630279) (lf 1630279)) (lf 61030076604459)) (node (node (lf 5436219409) (lf 900822190256619578) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 1117012566569861174) (lf 16040452263) (lf 16040452263)) (node (lf 43985633050636) (lf 5903651740395191353366) (lf 43985633050636) (lf 43985633050636)) (lf 811059)) (node (node (lf 101715094462601) (lf 1053941275965161500) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639157) (lf 1117015865775882304) (lf 12416639157) (lf 12416639157)) (node (lf 6107586579) (lf 855785096081817648) (lf 6107586579) (lf 6107586579)) (lf 3326229)) (node (node (lf 123708011454609) (lf 8043618180232095678508) (lf 123708011454609) (lf 123708011454609)) (node (lf 7084410014100092207262) (lf 1117024662674341964) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15101198496) (lf 3342687))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 1008911880453030032) (lf 8633941012189639344172) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 9371806279240076607646) (lf 8412724220483030745172) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 7181475939)) (node (node (lf 13490135177) (lf 1035940071326973963) (lf 13490135177) (lf 13490135177)) (node (lf 1515697) (lf 9371864822732938641460) (lf 1515697) (lf 1515697)) (node (lf 12027736546106338197510) (lf 6124985642184786214924) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 131407411962059)) (node (node (lf 10805715081) (lf 1144016570135068730) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605713) (lf 1117018064128081974) (lf 35737416605713) (lf 35737416605713)) (node (lf 114362968260804) (lf 7305766419586253045782) (lf 114362968260804) (lf 114362968260804)) (lf 2023603)) (node (node (lf 828750302635278484) (lf 136351656099868) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12416639129) (lf 1117019164310814784) (lf 12416639129) (lf 12416639129)) (node (lf 1794259) (lf 8781505959779352690736) (lf 1794259) (lf 1794259)) (lf 3293463))) (node (node (node (lf 1597575) (lf 125354527252580) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 8634031084182186917932) (lf 29140078338083) (lf 29140078338083)) (node (lf 4765294659) (lf 8855446081551400173658) (lf 4765294659) (lf 4765294659)) (lf 6778552356)) (node (node (lf 81000834017446539126980612) (lf 136354877718539) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167022243) (lf 1117015864970575924) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535120437257) (lf 828747003226963980) (lf 44535120437257) (lf 44535120437257)) (lf 69826572574767)) (node (node (lf 10403111059) (lf 1144024266716463176) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497320592) (lf 8043681238323460374586) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14027448523) (lf 7674755346455666966554) (lf 14027448523) (lf 14027448523)) (lf 2023607)) (node (node (lf 981886983751221386) (lf 1035937872303685660) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 32438948806682) (lf 8634031099575349706824) (lf 32438948806682) (lf 32438948806682)) (node (lf 14295793812) (lf 7674737351848366751806) (lf 14295793812) (lf 14295793812)) (lf 3260711))) (node (node (node (lf 2483200005) (lf 1080958476085461003) (lf 2483200005) (lf 2483200005)) (node (lf 15369281669) (lf 8634112148975479734316) (lf 15369281669) (lf 15369281669)) (node (lf 46734412161093) (lf 1117021365481586784) (lf 46734412161093) (lf 46734412161093)) (lf 131407143526599)) (node (node (lf 647199) (lf 900814493675225132) (lf 647199) (lf 647199)) (node (lf 97318390292621) (lf 8486340043499488362550) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829174317131) (lf 8781505939988143390732) (lf 58829174317131) (lf 58829174317131)) (lf 140203773485287)) (node (node (lf 99516071190661) (lf 1035953268822163556) (lf 99516071190661) (lf 99516071190661)) (node (lf 6863008549520194945170) (lf 1117015865373229114) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912858317001) (lf 936849888569327652) (lf 114912858317001) (lf 114912858317001)) (lf 3195139)) (node (node (lf 2080595991) (lf 1080983764853276700) (lf 2080595991) (lf 2080595991)) (node (lf 105565599989932) (lf 8855464086054305038408) (lf 105565599989932) (lf 105565599989932)) (lf 51683154083866) (lf 3178821))) (node (node (node (lf 319495) (lf 136351925231674) (lf 319495) (lf 319495)) (node (lf 15503646887) (lf 8265006135112823734324) (lf 15503646887) (lf 15503646887)) (node (lf 125908377215173) (lf 828743704423596040) (lf 125908377215173) (lf 125908377215173)) (lf 16175112393)) (node (node (lf 7600842271574581133446) (lf 837769596450062390) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 7822338321638029361206) (lf 4228243495) (lf 4228243495)) (node (lf 8634058124478226456714) (lf 828752501322055700) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 7584202800)) (node (node (lf 10671562903) (lf 1035922479140667420) (lf 10671562903) (lf 10671562903)) (node (lf 105015777091751) (lf 9371846814931498893376) (lf 105015777091751) (lf 105015777091751)) (node (lf 8855446076609906966728) (lf 7231979452087373643814) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3260685)) (node (node (lf 53330676293649) (lf 8412526040109193527340) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691372703) (lf 1117009269511323724) (lf 106115691372703) (lf 106115691372703)) (lf 1843297) (lf 3342673)))) (node (node (node (node (lf 155659) (lf 126452897726475) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 8043681230626878980140) (lf 2886000675) (lf 2886000675)) (node (lf 4362584096) (lf 9371954912317672259668) (lf 4362584096) (lf 4362584096)) (lf 15369789635)) (node (node (lf 221195) (lf 136353670062164) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 8855392017465150701620) (lf 1400875) (lf 1400875)) (node (lf 13893165251) (lf 7010429357724455305228) (lf 13893165251) (lf 13893165251)) (lf 130857656139978)) (node (node (lf 14027071633) (lf 1026926278358106176) (lf 14027071633) (lf 14027071633)) (node (lf 11216124826914795126800) (lf 1117021362663014454) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114362968211596) (lf 6493974574551758274586) (lf 114362968211596) (lf 114362968211596)) (lf 135255098540210)) (node (node (lf 1269787) (lf 1008908577555300380) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 1144050657679884352) (lf 12416622745) (lf 12416622745)) (node (lf 14698569875) (lf 104465953390654) (lf 14698569875) (lf 14698569875)) (lf 3277083))) (node (node (node (lf 1335443) (lf 94560953008139) (lf 1335443) (lf 1335443)) (node (lf 55528357404677) (lf 8412697176895033917484) (lf 55528357404677) (lf 55528357404677)) (node (lf 13624713411) (lf 8855464095949909688410) (lf 13624713411) (lf 13624713411)) (lf 1892455)) (node (node (lf 918813498284261508) (lf 136355549110384) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8633913990596238000266) (lf 9371972909123995729972) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13490512069) (lf 7010483400919983849484) (lf 13490512069) (lf 13490512069)) (lf 69826438291503)) (node (node (lf 14161240211) (lf 1026937273474383956) (lf 14161240211) (lf 14161240211)) (node (lf 3557187619) (lf 8855337977568157040698) (lf 3557187619) (lf 3557187619)) (node (lf 16040714443) (lf 936849888300892192) (lf 16040714443) (lf 16040714443)) (lf 69826908110942)) (node (node (lf 15944730714125) (lf 954875276826345500) (lf 15944730714125) (lf 15944730714125)) (node (lf 12550758555) (lf 8265123239698251857992) (lf 12550758555) (lf 12550758555)) (node (lf 14094483606) (lf 936853182406590526) (lf 14094483606) (lf 14094483606)) (lf 3195179))) (node (node (node (lf 10000343173) (lf 864790088797028363) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 1117024660526858284) (lf 1368103) (lf 1368103)) (node (lf 55530505150469) (lf 1117021365750022244) (lf 55530505150469) (lf 55530505150469)) (lf 135805189808295)) (node (node (lf 1187975) (lf 819754098428919860) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 8043645207327418089526) (lf 97318390243469) (lf 97318390243469)) (node (lf 99739700883462732043010058) (lf 5682272796012252938260) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 140203773485231)) (node (node (lf 810731505810817156) (lf 136354878128230) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 29140413874196) (lf 1117019163908161594) (lf 29140413874196) (lf 29140413874196)) (node (lf 132505178595529) (lf 8781505953182282924068) (lf 132505178595529) (lf 132505178595529)) (lf 3318163)) (node (node (lf 6375596055) (lf 136354475016220) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244511) (lf 8855473093253559795784) (lf 35738356244511) (lf 35738356244511)) (lf 14698561690) (lf 3211591))) (node (node (node (lf 1368199) (lf 1035933474257109003) (lf 1368199) (lf 1368199)) (node (lf 12416589991) (lf 7822320306140008218676) (lf 12416589991) (lf 12416589991)) (node (lf 125908377182341) (lf 891813890416492552) (lf 125908377182341) (lf 125908377182341)) (lf 1876169)) (node (node (lf 3288473613) (lf 981884784526180406) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 8855392018564662329398) (lf 11879702695) (lf 11879702695)) (node (lf 44535388921925) (lf 891813891221798932) (lf 44535388921925) (lf 44535388921925)) (lf 16175194289)) (node (node (lf 12282224791) (lf 900818886352863260) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322647) (lf 1117009268706017344) (lf 135802505322647) (lf 135802505322647)) (node (lf 8855446076609906933904) (lf 792726998811541546) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3244303)) (node (node (lf 10625756967207516225552) (lf 7822239236948668891180) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 105015911309487) (lf 8486529206778466173004) (lf 105015911309487) (lf 105015911309487)) (lf 53332287299617) (lf 3277145)))) (node (node (node (node (lf 548883) (lf 94568200896523) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 9371846803936382615596) (lf 15235063971) (lf 15235063971)) (node (lf 12953575585) (lf 1117018066141347924) (lf 12953575585) (lf 12953575585)) (lf 15504007331)) (node (node (lf 1269899) (lf 1035951066443415563) (lf 1269899) (lf 1269899)) (node (lf 58827831861283) (lf 8486484157588052852788) (lf 58827831861283) (lf 58827831861283)) (node (lf 1646665) (lf 7674512144379207122956) (lf 1646665) (lf 1646665)) (lf 1071985919098699946)) (node (node (lf 1543675923) (lf 1144019868669952064) (lf 1543675923) (lf 1543675923)) (node (lf 12953460909) (lf 7822284280641524072506) (lf 12953460909) (lf 12953460909)) (node (lf 6376005711) (lf 6272631660065350516762) (lf 6376005711) (lf 6376005711)) (lf 17114800375)) (node (node (lf 85231410240267290920763402) (lf 981890277923356700) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184537) (lf 8412634141893413404744) (lf 136902151184537) (lf 136902151184537)) (node (lf 48384216547348) (lf 936859785516154954) (lf 48384216547348) (lf 48384216547348)) (lf 3277089))) (node (node (node (lf 1089541) (lf 126450682527755) (lf 1089541) (lf 1089541)) (node (lf 10773348927598900822020) (lf 1117012565898772524) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161600707) (lf 9371981937213971415130) (lf 14161600707) (lf 14161600707)) (lf 16040911075)) (node (node (lf 139275) (lf 109961363914780) (lf 139275) (lf 139275)) (node (lf 26941055131661) (lf 1117024661063729204) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512009) (lf 7453232280287582666764) (lf 13490512009) (lf 13490512009)) (lf 110621361574202983892762670)) (node (node (lf 46732801187861) (lf 1144030863786229844) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550840499) (lf 1117004870256787514) (lf 12550840499) (lf 12550840499)) (node (lf 62127843418185) (lf 855771896036704288) (lf 62127843418185) (lf 62127843418185)) (lf 140204310388927)) (node (node (lf 17594132414476) (lf 1144026463994478620) (lf 17594132414476) (lf 17594132414476)) (node (lf 102816351084699) (lf 8855419050058031251528) (lf 102816351084699) (lf 102816351084699)) (node (lf 135254024700054) (lf 936856480538820676) (lf 135254024700054) (lf 135254024700054)) (lf 3178801))) (node (node (node (lf 11074117765) (lf 136351521865735) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 8855256909476329340980) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115943859833552900) (lf 1117021365884239974) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15504023753)) (node (node (lf 1302667) (lf 981883685014552628) (lf 1302667) (lf 1302667)) (node (lf 1433647) (lf 1116998272918487094) (lf 1433647) (lf 1433647)) (node (lf 120410416455883) (lf 6272586620770541846548) (lf 120410416455883) (lf 120410416455883)) (lf 9372026984762366017710)) (node (node (lf 954862087049461892) (lf 1144046256949018736) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148170901) (lf 1144050657277231162) (lf 12148170901) (lf 12148170901)) (node (lf 114912724066449) (lf 855785095410728998) (lf 114912724066449) (lf 114912724066449)) (lf 3211529)) (node (node (lf 12819112095) (lf 1144039658134208540) (lf 12819112095) (lf 12819112095)) (node (lf 69823350956063) (lf 1117021363870974024) (lf 69823350956063) (lf 69823350956063)) (lf 69825498701915) (lf 3342663))) (node (node (node (lf 9740205138888510980100) (lf 954873077803057159) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368201) (lf 8633977045384704884788) (lf 1368201) (lf 1368201)) (node (lf 8412670170696942895236) (lf 7674701293364533772296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2040009)) (node (node (lf 5435957257) (lf 136351656902710) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 8412697182392592056374) (lf 12819226795) (lf 12819226795)) (node (lf 43985633099844) (lf 1071957876316946452) (lf 43985633099844) (lf 43985633099844)) (lf 974947)) (node (node (lf 101715094462613) (lf 1008905279020367900) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076626847213796245654) (lf 8486484164185122619456) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5704933443) (lf 8781505956480817807402) (lf 5704933443) (lf 5704933443)) (lf 3178773)) (node (node (lf 106113677861009) (lf 1116992774689177644) (lf 106113677861009) (lf 106113677861009)) (node (lf 140200551866527) (lf 9371972922318135263308) (lf 140200551866527) (lf 140200551866527)) (lf 53332220182560) (lf 3244383)))) (node (node (node (node (lf 1204357) (lf 102264783069242) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 9371864818334892130348) (lf 12013887651) (lf 12013887651)) (node (lf 12953526433) (lf 1117024663211212884) (lf 12953526433) (lf 12953526433)) (lf 1876069)) (node (node (lf 42333143932933) (lf 1035953265466703883) (lf 42333143932933) (lf 42333143932933)) (node (lf 129204361732267) (lf 9371927873127721943092) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933703852103) (lf 5682272791614206427148) (lf 48933703852103) (lf 48933703852103)) (lf 62129856929871)) (node (node (lf 10134659219) (lf 1026930676404617288) (lf 10134659219) (lf 10134659219)) (node (lf 12953460881) (lf 8486367067296275890234) (lf 12953460881) (lf 12953460881)) (node (lf 7449731147) (lf 936849887898239002) (lf 7449731147) (lf 7449731147)) (lf 2089207)) (node (node (lf 120409073868947) (lf 954873077803057180) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576050203) (lf 1117004871196311624) (lf 34638576050203) (lf 34638576050203)) (node (lf 14295908548) (lf 7305793463174249873470) (lf 14295908548) (lf 14295908548)) (lf 3309861))) (node (node (node (lf 4630585349) (lf 16644136988) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436579) (lf 8486529189186280128556) (lf 125906229436579) (lf 125906229436579)) (node (lf 8338874188302428700867) (lf 8486529217773582450784) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16040911047)) (node (node (lf 253963) (lf 125354526933020) (lf 253963) (lf 253963)) (node (lf 26391299309580) (lf 7822257256844736544822) (lf 26391299309580) (lf 26391299309580)) (node (lf 14027399305) (lf 855785093665898508) (lf 14027399305) (lf 14027399305)) (lf 132507192090799)) (node (node (lf 10182981059645083369476) (lf 1026943870544150624) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12282388643) (lf 1117009268303364154) (lf 12282388643) (lf 12282388643)) (node (lf 101553310987325458780586000) (lf 828753601907441700) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17114710206)) (node (node (lf 2214846491) (lf 136353669611548) (lf 2214846491) (lf 2214846491)) (node (lf 1532077) (lf 8634085142770878251080) (lf 1532077) (lf 1532077)) (node (lf 189122443157576) (lf 1071971067906211920) (lf 189122443157576) (lf 189122443157576)) (lf 3309873))) (node (node (node (lf 13221798021) (lf 1035930175722176523) (lf 13221798021) (lf 13221798021)) (node (lf 12282290339) (lf 8855274923874838855732) (lf 12282290339) (lf 12282290339)) (node (lf 125908377182403) (lf 1144050660498456682) (lf 125908377182403) (lf 125908377182403)) (lf 1974503)) (node (node (lf 1695879) (lf 1053941279052611636) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 8486403093894271664182) (lf 7449485359) (lf 7449485359)) (node (lf 129207314784459) (lf 6272613642368306118676) (lf 129207314784459) (lf 129207314784459)) (lf 9372022478413690945710)) (node (node (lf 1252017190627065862) (lf 918828887084204060) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1499191) (lf 8412616123096857378880) (lf 1499191) (lf 1499191)) (node (lf 132506252353737) (lf 936849888703545382) (lf 132506252353737) (lf 132506252353737)) (lf 3326217)) (node (node (lf 855771900802187414) (lf 136355548889116) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 96114251522628260181950494) (lf 1144050658216755272) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 12913288357932669026334) (lf 3178833))) (node (node (node (lf 9731907717) (lf 1008916274136809483) (lf 9731907717) (lf 9731907717)) (node (lf 12416491657) (lf 8412634130898297126964) (lf 12416491657) (lf 12416491657)) (node (lf 12027628456416746422278) (lf 5534689831825006821388) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 60480320979018)) (node (node (lf 9731940489) (lf 954865385785163834) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 1117015865104793654) (lf 16040583343) (lf 16040583343)) (node (lf 114912724082885) (lf 828747003898052630) (lf 114912724082885) (lf 114912724082885)) (lf 679987)) (node (node (lf 88520954912905) (lf 136351521865756) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107974297) (lf 9371954901322555981888) (lf 101717107974297) (lf 101717107974297)) (node (lf 1745107) (lf 101166881636400) (lf 1745107) (lf 1745107)) (lf 3162391)) (node (node (lf 864779649745617040) (lf 1116994973712465964) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 9371810785588751548590) (lf 1144050658485190732) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 15101198496) (lf 3260783))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 1116998272247398444) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 8486511196778003169364) (lf 1581121) (lf 1581121)) (lf 7181492323)) (node (node (lf 7379382255801213173892) (lf 136353133191244) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1450121) (lf 8265096207105371308084) (lf 1450121) (lf 1450121)) (node (lf 13490512067) (lf 6272559594774731063308) (lf 13490512067) (lf 13490512067)) (lf 131407411962027)) (node (node (lf 11879456905) (lf 900825488791502912) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446957) (lf 9371972910223507357750) (lf 62126769446957) (lf 62126769446957)) (node (lf 936861435992506508) (lf 6051252716781923729434) (lf 936861435992506508) (lf 936861435992506508)) (lf 1859795)) (node (node (lf 828746454143238280) (lf 1144014369366392860) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622839) (lf 9371981922920320254016) (lf 16711622839) (lf 16711622839)) (node (lf 1728707) (lf 882809992917844030) (lf 1728707) (lf 1728707)) (lf 3326231))) (node (node (node (lf 1204363) (lf 128653062135914) (lf 1204363) (lf 1204363)) (node (lf 55528357404707) (lf 1117009267363840044) (lf 55528357404707) (lf 55528357404707)) (node (lf 5033730115) (lf 1117015867520712794) (lf 5033730115) (lf 5033730115)) (lf 15369789637)) (node (node (lf 81000834017453136398098442) (lf 136354878021734) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 6862972516324592599178) (lf 8486529193584326639668) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933166948361) (lf 7010456379322219577356) (lf 48933166948361) (lf 48933166948361)) (lf 69826438324327)) (node (node (lf 12013723795) (lf 136353133297740) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 8412616119798322495546) (lf 1466419) (lf 1466419)) (node (lf 14027448519) (lf 8781587012478017601562) (lf 14027448519) (lf 14027448519)) (lf 16712122552)) (node (node (lf 8043618172539877081226) (lf 1053952271081603100) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325099) (lf 8855392028460266979400) (lf 12819325099) (lf 12819325099)) (node (lf 14161600663) (lf 891817185730150462) (lf 14161600663) (lf 14161600663)) (lf 3309863))) (node (node (node (lf 4630683653) (lf 136350984929287) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 1117019162968637484) (lf 125905692565637) (lf 125905692565637)) (node (lf 55530505183301) (lf 1117024664016519264) (lf 55530505183301) (lf 55530505183301)) (lf 127008828350631)) (node (node (lf 647215) (lf 954857689203769388) (lf 647215) (lf 647215)) (node (lf 11611234469) (lf 1116994974383554614) (lf 11611234469) (lf 11611234469)) (node (lf 50032947060803) (lf 7453376395475658784780) (lf 50032947060803) (lf 50032947060803)) (lf 131407411994831)) (node (node (lf 117108257235077) (lf 1080989265095950436) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482805) (lf 9371954898024021098554) (lf 1482805) (lf 1482805)) (node (lf 123709085573325) (lf 7231979450987862016036) (lf 123709085573325) (lf 123709085573325)) (lf 3227907)) (node (node (lf 4228112411) (lf 136354072313884) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 1117018065336041544) (lf 1564735) (lf 1564735)) (lf 51683154018330) (lf 3195205))) (node (node (node (lf 581639) (lf 900825487919087680) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 8412580087702768582708) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377247941) (lf 828747002958528520) (lf 125908377247941) (lf 125908377247941)) (lf 1974501)) (node (node (lf 1187857) (lf 864791194214334518) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 8412634131997808754742) (lf 7449468967) (lf 7449468967)) (node (lf 8634058123378647646346) (lf 828753600833699860) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 62129789599792)) (node (node (lf 12282175639) (lf 1053936877918584860) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091735) (lf 1117004870659440704) (lf 105015777091735) (lf 105015777091735)) (node (lf 8265082710607389065360) (lf 7674701309857208188966) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3326221)) (node (node (lf 10625612834976808796176) (lf 8633886968994110799916) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 140200686117047) (lf 9371900864724097204300) (lf 140200686117047) (lf 140200686117047)) (lf 53332690018385) (lf 3178841)))) (node (node (node (node (lf 286731) (lf 10200776711) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 8412616112101741101100) (lf 11208532131) (lf 11208532131)) (node (lf 35738289045536) (lf 8486529211176512684116) (lf 35738289045536) (lf 35738289045536)) (lf 15369789603)) (node (node (lf 352267) (lf 1035947767908483083) (lf 352267) (lf 352267)) (node (lf 25841543503907) (lf 1117009267900710964) (lf 25841543503907) (lf 25841543503907)) (node (lf 15503777987) (lf 7231790286609372577804) (lf 15503777987) (lf 15503777987)) (lf 130857656139946)) (node (node (lf 14027202705) (lf 1035933477612863552) (lf 14027202705) (lf 14027202705)) (node (lf 11216124835161333678096) (lf 1117024661197946934) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1695823) (lf 828750302701420570) (lf 1695823) (lf 1695823)) (lf 8523800679)) (node (node (lf 50031738724379) (lf 136351924568092) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 7822338331533634011208) (lf 16711622837) (lf 16711622837)) (node (lf 1744981) (lf 1071961177267748926) (lf 1744981) (lf 1744981)) (lf 3178785))) (node (node (node (lf 1597587) (lf 100064886702108) (lf 1597587) (lf 1597587)) (node (lf 55528894275589) (lf 8486484153190006341676) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161584323) (lf 1117018066544001114) (lf 14161584323) (lf 14161584323)) (lf 61029808136231)) (node (node (lf 7527046280383705464964) (lf 139654620864638) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913991695749628042) (lf 1117019163505508404) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 110514274869385) (lf 720652912099065868) (lf 110514274869385) (lf 110514274869385)) (lf 110620845065368920025317422)) (node (node (lf 7748434236364146507923) (lf 1035944472729141332) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 1117002671233499194) (lf 3557187603) (lf 3557187603)) (node (lf 16040714439) (lf 101165807894560) (lf 16040714439) (lf 16040714439)) (lf 69826908110910)) (node (node (lf 18143888187405) (lf 1035940071326973980) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276715) (lf 8412697192288196706376) (lf 105015911276715) (lf 105015911276715)) (node (lf 16510501014) (lf 8781587032269226901566) (lf 16510501014) (lf 16510501014)) (lf 3244331))) (node (node (node (lf 11074084997) (lf 900818886352863239) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 1144050656337707052) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042021381) (lf 9371999957110039068772) (lf 55531042021381) (lf 55531042021381)) (lf 9076870067985174806694)) (node (node (lf 1302673) (lf 864790094702706740) (lf 1302673) (lf 1302673)) (node (lf 11879686285) (lf 8265006136212335362102) (lf 11879686285) (lf 11879686285)) (node (lf 99740291179273090748661770) (lf 5903651739295679725588) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140203773452495)) (node (node (lf 954846693886673028) (lf 1144040759390879846) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3557064724) (lf 9371981919621785370682) (lf 3557064724) (lf 3557064724)) (node (lf 132506252353743) (lf 828755801064947750) (lf 132506252353743) (lf 132506252353743)) (lf 3326211)) (node (node (lf 6375858207) (lf 1035953265466703900) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956091) (lf 1117019164847685704) (lf 69823350956091) (lf 69823350956091)) (lf 120410617757850) (lf 3227975))) (node (node (node (lf 1630343) (lf 136352327884864) (lf 1630343) (lf 1630343)) (node (lf 11879637129) (lf 8043681235024925491252) (lf 11879637129) (lf 11879637129)) (node (lf 8412670172896167502018) (lf 936849886690279432) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16712081609)) (node (node (lf 5435957261) (lf 1026920780799967286) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 1117009268034928694) (lf 12819243183) (lf 12819243183)) (node (lf 44535388921869) (lf 936849887495585812) (lf 44535388921869) (lf 44535388921869)) (lf 132507191877809)) (node (node (lf 6715326495144419672198) (lf 918833285130780700) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 9371900858127027437632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8855446076609772716176) (lf 936849888971980842) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3260687)) (node (node (lf 106113677910169) (lf 8043600165833586163756) (lf 106113677910169) (lf 106113677910169)) (node (lf 105015911309471) (lf 8634103159368411021388) (lf 105015911309471) (lf 105015911309471)) (lf 53332622901328) (lf 3342681)))) (node (node (node (node (lf 548899) (lf 94568201674796) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 8486421102795223040044) (lf 11476983971) (lf 11476983971)) (node (lf 106115691389105) (lf 9371972926716181774420) (lf 106115691389105) (lf 106115691389105)) (lf 15772442819)) (node (node (lf 1400971) (lf 1080987063388209159) (lf 1400971) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 8634058110177997701172) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453701) (lf 666609716570521612) (lf 44535120453701) (lf 44535120453701)) (lf 1957999)) (node (node (lf 1812111379) (lf 954873082366558280) (lf 1812111379) (lf 1812111379)) (node (lf 11879686289) (lf 8043645209526441345082) (lf 11879686289) (lf 11879686289)) (node (lf 7449747535) (lf 6493992588950267789338) (lf 7449747535) (lf 7449747535)) (lf 2040055)) (node (node (lf 85232590831888008332066826) (lf 1008911876090232860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622809) (lf 8486421118188385828936) (lf 16711622809) (lf 16711622809)) (node (lf 46734747664404) (lf 114361558040656) (lf 46734747664404) (lf 46734747664404)) (lf 3326241))) (node (node (node (lf 872488965) (lf 131948911755275) (lf 872488965) (lf 872488965)) (node (lf 12148056227) (lf 8486511174787770613804) (lf 12148056227) (lf 12148056227)) (node (lf 15235342531) (lf 1117021365078933594) (lf 15235342531) (lf 15235342531)) (lf 15504007367)) (node (node (lf 139271) (lf 116558433779740) (lf 139271) (lf 139271)) (node (lf 24741897609229) (lf 1144050656874577972) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399365) (lf 7453250294686092181516) (lf 14027399365) (lf 14027399365)) (lf 132507192090855)) (node (node (lf 46732801122309) (lf 1026940572009267290) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148170915) (lf 8265096210403906191418) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192781) (lf 855771896439357472) (lf 62128917192781) (lf 62128917192781)) (lf 17114775790)) (node (node (lf 15944663597068) (lf 1026937269984591900) (lf 15944663597068) (lf 15944663597068)) (node (lf 855786745484361882) (lf 1117012567777820744) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332287332425) (lf 8781587036667273412678) (lf 53332287332425) (lf 53332287332425)) (lf 3211569))) (node (node (node (lf 13221601413) (lf 136351521865739) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 1116992775226048564) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111478853827) (lf 1117024664419172454) (lf 117111478853827) (lf 117111478853827)) (lf 1892581)) (node (node (lf 1433739) (lf 1008905282778824756) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 7822320307239519846454) (lf 3288719403) (lf 3288719403)) (node (lf 129206509478091) (lf 6493947549655459119124) (lf 129206509478091) (lf 129206509478091)) (lf 8855513644349823500462)) (node (node (lf 954862087250813060) (lf 139654620971134) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416622741) (lf 7527172407557188288576) (lf 12416622741) (lf 12416622741)) (node (lf 132506252353741) (lf 882806693175001126) (lf 132506252353741) (lf 132506252353741)) (lf 3227913)) (node (node (lf 10671579287) (lf 1053968763756265500) (lf 10671579287) (lf 10671579287)) (node (lf 69823216705591) (lf 9371999941716876279880) (lf 69823216705591) (lf 69823216705591)) (lf 53332690034719) (lf 3195211))) (node (node (node (lf 9740205138888510980100) (lf 954873077803057163) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589989) (lf 8855337974269622157364) (lf 12416589989) (lf 12416589989)) (node (lf 8412670172895966150788) (lf 855758701897170952) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1117024664420122824)) (node (node (lf 3288604689) (lf 1144014371111813174) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 8486484158687564480566) (lf 16040452267) (lf 16040452267)) (node (lf 43985633099788) (lf 8781505944386189901844) (lf 43985633099788) (lf 43985633099788)) (lf 974931)) (node (node (lf 88520954929289) (lf 1026919677798285340) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651826838) (lf 8855419045659984740416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5704933395) (lf 7305793452179133595690) (lf 5704933395) (lf 5704933395)) (lf 3195157)) (node (node (lf 123705863905425) (lf 9371765739143089799212) (lf 123705863905425) (lf 123705863905425)) (node (lf 140200551833775) (lf 1117019165116121164) (lf 140200551833775) (lf 140200551833775)) (lf 1843408) (lf 3277151)))) (node (node (node (node (lf 1335429) (lf 116558434230356) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 8265096202707324796972) (lf 15235113123) (lf 15235113123)) (node (lf 12953460897) (lf 1144050659022061652) (lf 12953460897) (lf 12953460897)) (lf 6778798148)) (node (node (lf 42334217805837) (lf 1080989262411497483) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204227498147) (lf 8412724202890844700724) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535120453641) (lf 6051225687487578062860) (lf 44535120453641) (lf 44535120453641)) (lf 62129856929839)) (node (node (lf 10403094675) (lf 1035937875659374664) (lf 10403094675) (lf 10403094675)) (node (lf 16174817457) (lf 1116998273186922554) (lf 16174817457) (lf 16174817457)) (node (lf 6375989319) (lf 7231979445490303877146) (lf 6375989319) (lf 6375989319)) (lf 17114783927)) (node (node (lf 837756402512576650) (lf 981894675969933340) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34088820293674) (lf 8043735289215570313288) (lf 34088820293674) (lf 34088820293674)) (node (lf 14295908500) (lf 7674728344649111994430) (lf 14295908500) (lf 14295908500)) (lf 3162407))) (node (node (node (lf 1409392645) (lf 819749693805658123) (lf 1409392645) (lf 1409392645)) (node (lf 15369347237) (lf 8634103141776224976940) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 8634103170363527299168) (lf 1613893) (lf 1613893)) (lf 16040911015)) (node (node (lf 385035) (lf 131951596797980) (lf 385035) (lf 385035)) (node (lf 24741830492172) (lf 8043618185729653817398) (lf 24741830492172) (lf 24741830492172)) (node (lf 936859236700815496) (lf 936849886958714892) (lf 936859236700815496) (lf 936859236700815496)) (lf 140203907735783)) (node (node (lf 99516071190675) (lf 1035951069798908000) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388627) (lf 9371900854828492554298) (lf 12282388627) (lf 12282388627)) (node (lf 101553901283135817486237712) (lf 765702102512386084) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 140204243271870)) (node (node (lf 2214846487) (lf 1144030862041055260) (lf 2214846487) (lf 2214846487)) (node (lf 1581237) (lf 1117015866312753224) (lf 1581237) (lf 1581237)) (lf 1794139) (lf 3162431))) (node (node (node (lf 7231862348606289805445) (lf 1053944576715079738) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503515811) (lf 1116994974249336884) (lf 15503515811) (lf 15503515811)) (node (lf 117111747322053) (lf 1144050660901109872) (lf 117111747322053) (lf 117111747322053)) (lf 2040039)) (node (node (lf 1433759) (lf 1080962876816883764) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 8855337975369133785142) (lf 3154468903) (lf 3154468903)) (node (lf 129207314768067) (lf 828750302298767380) (lf 129207314768067) (lf 129207314768067)) (lf 1974385)) (node (node (lf 1252030384766599174) (lf 954857684640038940) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 34638307581975) (lf 8486403099391829803072) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085524113) (lf 101166210547750) (lf 123709085524113) (lf 123709085524113)) (lf 3178765)) (node (node (lf 1318945) (lf 139654620758044) (lf 1318945) (lf 1318945)) (node (lf 106115691405495) (lf 8043735291414593568844) (lf 106115691405495) (lf 106115691405495)) (lf 105785658228184424664121374) (lf 3211601))) (node (node (node (lf 10268778629) (lf 1008916277022687304) (lf 10268778629) (lf 10268778629)) (node (lf 1515685) (lf 8486421107193269551156) (lf 1515685) (lf 1515685)) (node (lf 98531217785703672605851654) (lf 5682263784414951669772) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 60480320978986)) (node (node (lf 10805715085) (lf 1008908581313708090) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 9371954895824997842998) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 828753600967917590) (lf 114912724082829) (lf 114912724082829)) (lf 64877763379250)) (node (node (lf 101715631349909) (lf 1144013269854748700) (lf 101715631349909) (lf 101715631349909)) (node (lf 136901614297269) (lf 8634103152771341254720) (lf 136901614297269) (lf 136901614297269)) (node (lf 14698586323) (lf 7231979457584931782704) (lf 14698586323) (lf 14698586323)) (lf 3211543)) (node (node (lf 1008894837821472912) (lf 9371783753541599313964) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 9371810785588751548574) (lf 8855419056655101018196) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 15101198496) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 7527172396562072010796) (lf 2617548835) (lf 2617548835)) (node (lf 35738356162593) (lf 8855446078252865290324) (lf 35738356162593) (lf 35738356162593)) (lf 15504023779)) (node (node (lf 1138699) (lf 1035944469373550603) (lf 1138699) (lf 1138699)) (node (lf 1515657) (lf 8412670159695316156468) (lf 1515657) (lf 1515657)) (node (lf 13893181639) (lf 6493920523659648335884) (lf 13893181639) (lf 13893181639)) (lf 131407411765419)) (node (node (lf 14026940553) (lf 954868684320047168) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446929) (lf 1117019163639726134) (lf 62126769446929) (lf 62126769446929)) (node (lf 114362968260748) (lf 6125039693076896153626) (lf 114362968260748) (lf 114362968260748)) (lf 1859763)) (node (node (lf 828750302635278472) (lf 900822184887795740) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 136901614297241) (lf 1117021363334103104) (lf 136901614297241) (lf 136901614297241)) (node (lf 1728659) (lf 891817192172601406) (lf 1728659) (lf 1728659)) (lf 3195163))) (node (node (node (lf 1335435) (lf 16644243595) (lf 1335435) (lf 1335435)) (node (lf 55528894275619) (lf 9371900847131911159852) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033746499) (lf 8486529214475047567450) (lf 5033746499) (lf 5033746499)) (lf 15369543845)) (node (node (lf 112709673787525) (lf 1144040757645852683) (lf 112709673787525) (lf 112709673787525)) (node (lf 8633859947400709554314) (lf 8634103146174271488052) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852041) (lf 693631314334793740) (lf 48933703852041) (lf 48933703852041)) (lf 61030076833839)) (node (node (lf 14161207443) (lf 981901277200597076) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 8486403096093294919738) (lf 3691421747) (lf 3691421747)) (node (lf 16040730831) (lf 828753601639006240) (lf 16040730831) (lf 16040730831)) (lf 2089087)) (node (node (lf 18143888236565) (lf 1080973869248479260) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325083) (lf 1117009269242888264) (lf 12819325083) (lf 12819325083)) (node (lf 16577519767) (lf 8781541996272953114686) (lf 16577519767) (lf 16577519767)) (lf 3326247))) (node (node (node (lf 4630814725) (lf 136350985707564) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 1117021361991925804) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042054213) (lf 1144050659827368032) (lf 55531042054213) (lf 55531042054213)) (lf 135805726941383)) (node (node (lf 81605370723245044590002182) (lf 1035922482496585772) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 7379562420672666271798) (lf 95119232770189) (lf 95119232770189)) (node (lf 58829979623499) (lf 7674755338759085572108) (lf 58829979623499) (lf 58829979623499)) (lf 131407411994799)) (node (node (lf 117110136316053) (lf 136354743910500) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557179428) (lf 1117018064396517434) (lf 3557179428) (lf 3557179428)) (node (lf 132505178595533) (lf 7674701308757696561188) (lf 132505178595533) (lf 132505178595533)) (lf 3252619)) (node (node (lf 6375596059) (lf 1144034160575987740) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244535) (lf 9371972920119112007752) (lf 35738356244535) (lf 35738356244535)) (lf 50033282596890) (lf 3342661))) (node (node (node (lf 1122439) (lf 954868679756480523) (lf 1122439) (lf 1122439)) (node (lf 12416508069) (lf 1116998272784269364) (lf 12416508069) (lf 12416508069)) (node (lf 117111747289221) (lf 828753600028393480) (lf 117111747289221) (lf 117111747289221)) (lf 16711983305)) (node (node (lf 1140957193) (lf 900819991233364022) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 1117004869988352054) (lf 7449600047) (lf 7449600047)) (node (lf 8634058124478159274122) (lf 855785094202769428) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7583957040)) (node (node (lf 100615985488019) (lf 136350984929308) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 8043735284817523802176) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855378520966094717072) (lf 855775194571587622) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3162383)) (node (node (lf 10625756950164884652048) (lf 1116991675177533484) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 140200686117039) (lf 1117012568046256204) (lf 140200686117039) (lf 140200686117039)) (lf 53332690018337) (lf 3211609)))) (node (node (node (node (lf 548875) (lf 10200776715) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 8486403088396713525292) (lf 11476967587) (lf 11476967587)) (node (lf 4362469408) (lf 8634103163766457532500) (lf 4362469408) (lf 4362469408)) (lf 15772475619)) (node (node (lf 614411) (lf 136354072313867) (lf 614411) (lf 614411)) (node (lf 58827831877675) (lf 9371900851529957670964) (lf 58827831877675) (lf 58827831877675)) (node (lf 15503843527) (lf 7305577262904345001996) (lf 15503843527) (lf 15503843527)) (lf 130857655943338)) (node (node (lf 7674638256168252833928) (lf 1080969473886650432) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953460911) (lf 1144050657008795702) (lf 12953460911) (lf 12953460911)) (node (lf 5436465227) (lf 7010483408616565243930) (lf 5436465227) (lf 5436465227)) (lf 8523800631)) (node (node (lf 50031738740763) (lf 900825483422728220) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526425) (lf 8043699260418551283784) (lf 12953526425) (lf 12953526425)) (node (lf 48933972254741) (lf 936856486981271620) (lf 48933972254741) (lf 48933972254741)) (lf 3211553))) (node (node (node (lf 1597603) (lf 105557411463179) (lf 1597603) (lf 1597603)) (node (lf 10773132750418740527108) (lf 8634058105779951190060) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235326147) (lf 9371972930014716657754) (lf 15235326147) (lf 15235326147)) (lf 531485236082262086)) (node (node (lf 918828891648401546) (lf 98966247473180) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1417261) (lf 1117021362528796724) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 738667310608580620) (lf 14027399367) (lf 14027399367)) (lf 110621361578709332567638062)) (node (node (lf 1220629) (lf 1080980469002928212) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 9371846811632964010042) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 7231979448788838760480) (lf 1712209) (lf 1712209)) (lf 69826907979838)) (node (node (lf 144131132739452940) (lf 1053954470104891420) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 105015911276699) (lf 8486484168583169130568) (lf 105015911276699) (lf 105015911276699)) (node (lf 135254024700054) (lf 104459913592894) (lf 135254024700054) (lf 135254024700054)) (lf 3260715))) (node (node (node (lf 13221568645) (lf 1035926877187244043) (lf 13221568645) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 7822239241346715402292) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926090784102505085681668) (lf 1117024664284954724) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16175128805)) (node (node (lf 1433745) (lf 900818891721736244) (lf 1433745) (lf 1433745)) (node (lf 11611185293) (lf 8412580088802280210486) (lf 11611185293) (lf 11611185293)) (node (lf 99740291233317385855918090) (lf 6051225691885624573972) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 140203773452463)) (node (node (lf 954862087250813074) (lf 136355146563690) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12416622771) (lf 1117021362931449914) (lf 12416622771) (lf 12416622771)) (node (lf 123709085556937) (lf 7231889380094826070054) (lf 123709085556937) (lf 123709085556937)) (lf 3350935)) (node (node (lf 10805829787) (lf 1053967664244621340) (lf 10805829787) (lf 10805829787)) (node (lf 69823350956087) (lf 9371981927318366765128) (lf 69823350956087) (lf 69823350956087)) (lf 120410617757850) (lf 3260743))) (node (node (node (lf 1122313) (lf 918844280247222279) (lf 1122313) (lf 1122313)) (node (lf 1450151) (lf 8412616116499787612212) (lf 1450151) (lf 1450151)) (node (lf 7822338331541218279556) (lf 7231979435594699227144) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2040049)) (node (node (lf 2214731785) (lf 1035927980054724662) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 9371900852629469298742) (lf 16040468655) (lf 16040468655)) (node (lf 42336231399437) (lf 101165002588180) (lf 42336231399437) (lf 42336231399437)) (lf 16174948529)) (node (node (lf 88520954929301) (lf 954862082686615580) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361651925158) (lf 8265123235300205346880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728595) (lf 7231979454286396899370) (lf 1728595) (lf 1728595)) (lf 3293455)) (node (node (lf 123705863954585) (lf 8486322023603420708908) (lf 123705863954585) (lf 123705863954585)) (node (lf 140200551866551) (lf 8855464088253328293964) (lf 140200551866551) (lf 140200551866551)) (lf 53332622901280) (lf 3162463)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98966248185908) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 8633995055385167888428) (lf 12013854883) (lf 12013854883)) (node (lf 106115691389089) (lf 1117019165652992084) (lf 106115691389089) (lf 106115691389089)) (lf 15772442787)) (node (node (lf 1663115) (lf 136354475016199) (lf 1663115) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 8855419039062914973748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166964805) (lf 666609716973174796) (lf 48933166964805) (lf 48933166964805)) (lf 62129856929895)) (node (node (lf 5570207763) (lf 981894680130830408) (lf 5570207763) (lf 5570207763)) (node (lf 16174686381) (lf 8265006138411358617658) (lf 16174686381) (lf 16174686381)) (node (lf 5302214727) (lf 828753601236353050) (lf 5302214727) (lf 5302214727)) (lf 16712130743)) (node (node (lf 85232590957989897410068490) (lf 136352327270428) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9150449853405433594008) (lf 8633995070778330677320) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 48384216432660) (lf 114361558089808) (lf 48384216432660) (lf 48384216432660)) (lf 3195173))) (node (node (node (lf 1409359877) (lf 16643227655) (lf 1409359877) (lf 1409359877)) (node (lf 15369281699) (lf 8634085127377715462188) (lf 15369281699) (lf 15369281699)) (node (lf 14161633475) (lf 1117024663613866074) (lf 14161633475) (lf 14161633475)) (lf 15504007335)) (node (node (lf 385041) (lf 119856968712220) (lf 385041) (lf 385041)) (node (lf 26941055082509) (lf 7084387493895012302902) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455598217) (lf 765688908372852748) (lf 114912455598217) (lf 114912455598217)) (lf 140203907735787)) (node (node (lf 10182836931262867980292) (lf 1080983767537811546) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170899) (lf 8412670162993851039802) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418129) (lf 7674755349754201849888) (lf 62127843418129) (lf 62127843418129)) (lf 140204243271870)) (node (node (lf 17594132365324) (lf 1035944469373550620) (lf 17594132365324) (lf 17594132365324)) (node (lf 1581243) (lf 9371927884122838220872) (lf 1581243) (lf 1581243)) (node (lf 1549291054346960968) (lf 8781587038866296668234) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3244337))) (node (node (node (lf 11074183301) (lf 136351522578484) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 9371765743541136310324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289283) (lf 1144050660230021222) (lf 117111747289283) (lf 117111747289283)) (lf 16712081639)) (node (node (lf 1695883) (lf 1026919681288339508) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 8043681236124437119030) (lf 3288719399) (lf 3288719399)) (node (lf 120410282221763) (lf 7010456383720266088468) (lf 120410282221763) (lf 120410282221763)) (lf 9372026984762365821102)) (node (node (lf 1237015) (lf 810742494416699420) (lf 1237015) (lf 1237015)) (node (lf 12148056213) (lf 7822320312737077985344) (lf 12148056213) (lf 12148056213)) (node (lf 123709085556881) (lf 891813892429758502) (lf 123709085556881) (lf 123709085556881)) (lf 3260681)) (node (node (lf 12819095707) (lf 136354877718556) (lf 12819095707) (lf 12819095707)) (node (lf 69823216672815) (lf 1117024662405906504) (lf 69823216672815) (lf 69823216672815)) (lf 12913288357932669026382) (lf 3244363))) (node (node (node (lf 1188989884648439812) (lf 954873081494143048) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11879620745) (lf 1117002670830846004) (lf 11879620745) (lf 11879620745)) (node (lf 8412670172896167501956) (lf 8781505937789120135176) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1925227)) (node (node (lf 5436088337) (lf 864793393237590074) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 8855419040162426601526) (lf 12819226791) (lf 12819226791)) (node (lf 42336164282380) (lf 7674755343157132083220) (lf 42336164282380) (lf 42336164282380)) (lf 811091)) (node (node (lf 101715631349911) (lf 1035926877187244060) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653868811560468630) (lf 1117012567240949824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6107586627) (lf 8781532978078582079530) (lf 6107586627) (lf 6107586627)) (lf 3227925)) (node (node (lf 123708011454617) (lf 7379535393577343860780) (lf 123708011454617) (lf 123708011454617)) (node (lf 140200551833759) (lf 1117021364139409484) (lf 140200551833759) (lf 140200551833759)) (lf 1843360) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 119856969113690) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 8412670155297269645356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 869299194036617376) (lf 8412724223781565628506) (lf 869299194036617376) (lf 869299194036617376)) (lf 6778798116)) (node (node (lf 80999653353768227677749252) (lf 136354743804004) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204361715875) (lf 8634085131775761973300) (lf 129204361715875) (lf 129204361715875)) (node (lf 48933166964745) (lf 6125012663782550487052) (lf 48933166964745) (lf 48933166964745)) (lf 69826572574823)) (node (node (lf 12013707411) (lf 1080973871933161544) (lf 12013707411) (lf 12013707411)) (node (lf 16174686353) (lf 7527172404258653405242) (lf 16174686353) (lf 16174686353)) (node (lf 7449731143) (lf 855768597501820954) (lf 7449731143) (lf 7449731143)) (lf 2023655)) (node (node (lf 981871590588432522) (lf 1008916274136809500) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 34088820293658) (lf 8412670170690432434248) (lf 34088820293658) (lf 34088820293658)) (node (lf 117112082825364) (lf 882809986475393086) (lf 117112082825364) (lf 117112082825364)) (lf 3211559))) (node (node (node (lf 2483134469) (lf 900814488306286599) (lf 2483134469) (lf 2483134469)) (node (lf 12148056197) (lf 1117018063456993324) (lf 12148056197) (lf 12148056197)) (node (lf 55530505150531) (lf 1117018066946654304) (lf 55530505150531) (lf 55530505150531)) (lf 16577781959)) (node (node (lf 385031) (lf 16644243484) (lf 385031) (lf 385031)) (node (lf 26391299260428) (lf 8264979114614571089974) (lf 26391299260428) (lf 26391299260428)) (node (lf 1663051) (lf 7231979437793722482700) (lf 1663051) (lf 1663051)) (lf 140203907735759)) (node (node (lf 117108257235091) (lf 1080987066072694880) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824099) (lf 8855419042361449857082) (lf 12550824099) (lf 12550824099)) (node (lf 101553901350691461298487312) (lf 792723700276658212) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3162371)) (node (node (lf 4228128799) (lf 1026940568519524380) (lf 4228128799) (lf 4228128799)) (node (lf 1581229) (lf 8486529204579442917448) (lf 1581229) (lf 1581229)) (lf 52232909840411) (lf 3244351))) (node (node (node (lf 73735) (lf 136351925198906) (lf 73735) (lf 73735)) (node (lf 12282355879) (lf 7379562419573154644020) (lf 12282355879) (lf 12282355879)) (node (lf 125907840344261) (lf 5460866824533992112136) (lf 125907840344261) (lf 125907840344261)) (lf 1892553)) (node (node (lf 1695903) (lf 136351522684980) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 1117002670965063734) (lf 4228243499) (lf 4228243499)) (node (lf 8043708269824413548682) (lf 7010483405318030360596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 62129856716849)) (node (node (lf 1252030385236402182) (lf 981879282806915100) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 531458844581576742) (lf 8855337980866691924032) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 132505178546321) (lf 101166210596902) (lf 132505178546321) (lf 132505178546321)) (lf 3195149)) (node (node (lf 53330676293663) (lf 7379508371979579588652) (lf 53330676293663) (lf 53330676293663)) (node (lf 140200686117051) (lf 8486457149184428113996) (lf 140200686117051) (lf 140200686117051)) (lf 12913288357932668928030) (lf 3244369))) (node (node (node (lf 10268844169) (lf 1035937872303685643) (lf 10268844169) (lf 10268844169)) (node (lf 1351817) (lf 8633995059783214399540) (lf 1351817) (lf 1351817)) (node (lf 12027736542807803314182) (lf 5903624713299868942348) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 60480320782378)) (node (node (lf 11879456909) (lf 1026922979823222842) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622125) (lf 8486529194683838267446) (lf 35737416622125) (lf 35737416622125)) (node (lf 112713566560397) (lf 855785094336987158) (lf 112713566560397) (lf 112713566560397)) (lf 2023651)) (node (node (lf 101715094446217) (lf 900819985864507420) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526455) (lf 1117018064799170624) (lf 12953526455) (lf 12953526455)) (node (lf 14295916739) (lf 7674701315354766327856) (lf 14295916739) (lf 14295916739)) (lf 3227927)) (node (node (lf 1008911880453079192) (lf 7379562415175108132908) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9371810785588751483038) (lf 1117012568583127124) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1859683) (lf 3309935))))))
set_option maxRecDepth 524288 in
private def p30911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f043f147c78f821f1a3fac7f70ffd1e6e3fb879a8fd71ff43fa47c58ffa1faa3c9c7fd0f251d0e40387428f2f201c3e2474d900e1e5a00bc74d002d1d263a480168e8b1d1400b47438e86005a717c0631c5d392e08c80611c953b7e38a87249c0f0254703473f812a1cfa162c0950589137e04b84de8163024405840ad812202b2270c09709c1139604b84e484cb01ac13242ad812a0ab2152c09505490a9e04a82a6855302541544dcf812a373a155c09505551246036849082db01a40b6408580ce0212055c091015502a604880a8815f02440574dc9812637220cfc093033d0676049819c8347024c0d14e9f82e63a7a6e0c06b1b813b7617d8e829db71c4437e4ed980d207440bb816c9c7f0744034816f1c7d01e62f584a700f13b5e30a80309dab0efc0fd42cf81fa024416780a89da701a40e8817502d91ed616c80f5080e0c223d5c7b50f551e2e045878a8f7f1dfc3df478b832e1e2c14c47af8b0617323c5c7af0f151f663e087d89da304740184ecf80d607441b3816c9d9b07440714e7d805e11d2714ce7d0531374e0278dd2818f031c36f8e2884a3018c128476d8eda031a765c10d0a4a038a72bce5701453b2618780e286230c440714ec78f921d4274ace9503d5095612a80c69c5f0b747174ec1821a1d9a3eac7cb0f9b201c3ea4767812a0ba407144e3812e138a03ac05f018e1d9c402875100ea001c718476b818e1d9c3b5880510061d443e68ec108f5139e04b84e69d8b01ac17580e29d87128c29d407980f239ec0f54ebd838a022c75e4ec1801201d275fc35d0f493af608c835d1cb13aee01a80a29d73178c2ef4eb784de1bc23b8c771018d3ad639485e087b71ca41ed4eb3818e1d9c402875100e93ac602f815a9d5f19e42684ddd8bd23772756c7550fbd3aae3b380c69c5338a41864e319c620942752c05f1d491ede3aa87b69d5303bc753c05f00f13a9601c80709cc703bc16b87a49cb7101c1864e3d8bd215023d2c05f1cb61fdc3d2824f0022001c71e4e5b80be1d643c18e6284ab396c12a4e41818e39040f54ea38efe1e22722c017018e39143a147b18fee1ec2750c1d906dd3a7e08d8e808fa71f043e94e579cae031a3b4c769018d377606385411bba1d9a74ec05f01ce027c0398e9b8eaa1d8274cc2ed07fd0a5604682949d2f0f342044e958efe1e423d7c7fd0f5d3a4e3f187c10ec939d604880ff059639d2748c1f70bf91d2e3a587e28edf1dbc0634e8f86520d22746c3711d1709c41bb4e89865e0f541cf4e8781fa3952742c329073d3a0e29380e28e9f03ec3a74e25819a034c7124e8180d207641b2816c9cff0ca41a34e7d818e39143d547a9900a1ea23d0c8030f4139ee3c8875590061d5272cc0611cb139e606f84029cef1eac3da830a9bff012c6ff475f900e1d7a715ce2b061539d602980a89ccf0234031820b1cce0a5c3cf8e73900e1eaa72dce5b0f4139c60318e669cdf06ec0d480c70142395e3b388050eb91e7607582b706151d3e048804901511d2e063874f0ee11d063ce87a50e821d2c3a887d11cad39b63b580c69caf395c03a4e6b90061f32734c7bb0615399e10582509ccb109c2414e6380e200140ac4e61813e0c243af87b5900e1ed272fc0971cbb148c0714e599cb2031a3bfc8030efd396e401876a9cb31db46fd81588f771d2c3dd4e57801211f272ac0911c491dee402877a9ca7018401c80ef1ca301c4713c0c71c4e1d42727c7fd0f15393625484709c7338e43ce4e4b83860562724c8050f391e1e40387868f9320143e44e47818e1e1c722c8070ed1106620c83fe9c871e340f34e419c4e1e320d0c09303411d1e063876b0e8e1dfc0ad4e3f823605b23c0c7810ffa1e8a71ec15900e238ee3bd8e39900a1d4271bc78f0eeb201c3ba4e358e961e92719c6030cf538c63d280c70e961dba717c20b049d38b61848e2b818e38a63d98e27900a1d9a712c05101510ff6386872c834b024c0d243fb87fa03741fd4e238d7a1cda710c45d0b35085e10b82190e15387e03f81869c3b05941b94e1b831a06c270cc10b0401385e10980309c2b15c42e14e138e1e1cba708c1e10815383e1c887249c1b1c4c39b4e0b8e163826015802d0c31381e10e82f5054d1cfe17982a48af31194281456d8ae215e422780170f86201439f45638ac603442b6435f8e1e0f3c1af4e05803600b423742c5841e0b141524ddb8862376a701c0970a5210c427347bd900a1ef2700c06d0e3e12426ffc067020605ec0424dfd8f9e37ee3fe87809bf312446fbc6350c7e1c2a6fac0d701b600c2109c21104261c2a2d5c71f0b5601b429484909be7040c0e8817503f537c637f87050b5937be287853e9bdb174c2f84deb820607440ba81fc8fdf20143f7420382de046c0a641ff840603340ff4de9940a0eec58e4de78e261c926f2c0dd0401378e20e8de182120c8a6efc53b0f92377640287da9bb7025c29484de8b6316c438085aa9bb316b42d5871f1bad091e04b842b048d375e292806d095210a42484dd580ce149425884909ba7019c08384b70109091e27d852309bd08ee123823b0061374626385c09b9f08541524dcd8e121c041c1826306e5372e26385c68a9315242ae80e29b9304ac0cf4dc78afe16040184dc5860a1b9a6e1c32f078e0e726e0c21505e209926dfc305057136f6299853917d1) (ReplayFast.packedGroup 6 0x19241324dd18ae23742787c0451e1d3ef604a82f301c53eb62528fa38b1e16da453c113023231f2451c12903491d1e03087469143082415a829491271844390870a8f570b5418487ab0529223616a820905620a5a443c6df0619213e294884e90d7075c1d882f307f10df638b837d0e49210614786991ae520ce300861e82ab04740ce414f82aa006c0a740879066022c0478089036607744208087112617f4297854f1f79021e0458089106606d40978087114e023c43585c5110e3fa4446486b9066022c0448fa3036a3eb4435489b8afa166a43fc3930e49213e2188490908321047f5889a908321fc45188a10e4a0d544278ff11081228638a88a2908322844204ff38b6a165a7f8c089011a11de11482bc88db11b400f84769fdb015427f842b08dd3fae33488a291070c9c1a3487f914621fc7ea8887011e022c7cd888d1fd63fb44414fad82663eb27f7c7070c513fb638a85831eea16a426b84d309213fae0478089088613da2f7c5d30bdd3fa62be859c9fcf1be430e4fe58afa16827dcc089011a3ee27f1c24106b13f860b28fdf8e4616ca7eec72306e13f6e2bd859e9fb3020c0c44fd7864e0f3c1b04fd58af616727e9c33106b13f4623286289f9f1c8c0b283709f9b18243454fcb89b617227e4c43d0b353f1e39181650b5917162e985c49f8b0bcc1ff4fc3887a18727e0c60d0c1600c27dfc53509e93eae2be85c89f43160c2e548a1811602341dd83c11f55216e0ee85f6810f022c04780870ade216c2e3888c90b7160c043480b8d82038a043c85b112617d4450885b11261c6c39a86bf0d821ce440580870ac2038c0eb85cb1f4222327dec4f511053eee0ee85f89f730c1415d4fb585f61b52450c8a110b6224c38d87350d2a3ed27dbc13303693ed67d886e09f6710f42814fb18a5e17d27d7c3af1f5304a40ce4fa190b6224c045808f1f36171c443856f0e3616a42fa8dd70b35216e42d8fa110d5216e045808d07be216c1de8fa887bf1c6c1ef87389f5b0ef44274fab90b63ea64278fa786520e8a7d2c20f054d3e8e04580891f3d3e86045808910663e7e0f081b29f3b180c3404f9b8ae2171a7ccc0630fa239ac71a8e6d001a09427cbc09101fa038a7cac05501553e4e27184e70856142a3e5c75f0f953e467c4847c9f1f01847328dfd02b13e360d6809e9f17183c3454f899d8e01ca7c3c04901553e1617786ed0a4e1b527c1c1231da53e060ea812303393dfe38d87369efb1bac1914f35813e3cd40f34f7b82520ccc0ce4f7983aa05cc0b64f7783920d740ac4f758b0617227b9c11d1ee3073c0ce4f6f81da010427880a29e9306740d0812b0b9137ce7a48df29daf185c76b4f6d8c86191c3854f6b81ba07ea7b4c2ed064510ce21a84330e153d9e3e9847a9c53023416f839b1c513d96216846e9ec714942484f618af6166a7afc6bf0e6938e61038ea51c72093a7aec4ab09213d6e28987f89eb303fc72a4f5780d207640714f558e361ce27a9ce9b01413d460b9814a9e9f1b2439a4f4d882a0fe27a5c6b70d1d3c1e16e820b011a018c736876f0f421ec47834f4986261d3a766c0691d993d1e30086209e4f039c7934f4581c215927a1c5bd032d3d0636c86d71e7f183c3484e218af6388279ec5eb0a753cee211847a9e731ae40714edd83b201a476e4f3783ce028479ac75f0f1d3cce21684729e6318243484f2f8eee1d82796cea71d5a14ea795ce7b03cd3ca627880a09e4f00d40384f258a0e11ba791c7511e431dec7794f1f82b637ec3a44f1d8a4a159278dc32907393c660bb81fa9e2f0cbc1cf4f15805e11c2789c4a71d4d390e3fc8e429e230bec36c4f0f8b1e04e2786c403076e1002751c15b1d46065277dcefb07f13c2e34886090c2e0922784c20b1c921ea4783c24f05320d6c1cc83f883270e640c94f0584260922781c75500e53c062968eff8852124277ec3fb07f21c6c77dc2fb0e693be6211847c9def076477ac11b02d93bce0e1811902b539de16a8e77052d3bc621484ab08e53bbe3ed853a859f014c1674eed873210141fc4eeb813e3ba63b08ee78eaa01c2772c1010a0202b2771c42908e510b6217842d0e153b860e387f89d9f1c6c39a4ecb845e1e643d64ec385ae3986075803f056e398275ec53309e53aee3bf81589d6b1e8c6fd81589cdf1c8c1bb43758e460dba1b6c36d0e060dd203cc05f00f139860448e609caf022472b4e3180c638c212ac06304a915de0748e6e8adb15dc2b64df980da37e23a0c0650e81394e0de8e528b5716ac2d64eb181e63b0a71ec5131c79396e16c8e5a9d5f023c7574eab8a423ad274ec2e31d79399628c8e649ccf022474e4e6380da3b2a403c1bd1d6120160de8e629007022475d480185ba399a038c05f00e101de02f807680e7017c03941938116064a127c063049d028e04480a2852f023414b4195811606520cbc08b032d11fe032847e88fb019423e409f8112027a266c08f099911ee032847a89070194241448180ca1202129c06304a5095e031825682b701840ad415d80c205720afc06102bd056603081588997023c26544cf811e133a050c0890141029604480a48fff14d42794299811a0a62268c08f09a11ff60bb8ece8e8b200c3a247e990061fa23ccc8030f311dde40187768ff3201475547c18f8220023fbc7c10ff11fb63e087ec8fc7)) (q (ReplayFast.packedGroup 6 0x6b479750b58bfe1872859c4db0d1542661039098a163109c2654f918452188a797c0a11e5e04e23cbc015000e3e42228c4510f2e1d4a857c7510f9211ea3e5c7cb014142b67528751049a1fe2855c06d00d242a62bd85aea14f1e5c22750a587223b7a851c70d0d3e1caa75aceb504ad42861e78e12a13f044c3a3509d8eae1f3c24e847b001201ca84dce3b02bd426616b8e308e831d0412850978e0a1c2410f5095855a0eec15350938846125c23d509185ca0942847c53b1e073c0c3ef508d809203ec042508b9bea1242844c52d0921421e21584dea10b1c7439b50838b7e065a1edc1cd05ce0f6a840c0fd015141fe2c284390e1541f616e8256a0f707240ac4ea389a63dd208cc1c30232069c75150798bf241de0ee840aa0eb17d42a4cffd0a9141ce0fc90718aae17e2837c10b0bed41b68348fa0994b14ac341843909c10da67678f551faa17dc65285f51c7e0da42bd85a90b36375c321870aa0d7131c33d506983160e7a46bc8d7117604cc49550678d7a419638c8734a0c715ec830c7230e15417e38b83850e494176223905b8c06187282cc7230b59415e38e83e50e71414e222861c9fcf074c7de4f3f89b614226c7c6010c3935b604e84f89a9f1c8c2d44cf99fce0d2266ac5d30b81334634b86050cf520561e7840a8ad3015405843a3812e025479f438987123354431438987123b7c1d18cf90712211c41d856920a6211c41d832f031a205468488a8902b336c04b8091012a3cc428386910a9e183c33a45698122024c442809d2086205444843a399aa0e2467c832f0ad20e8c6658891108e20ec44280910126027440ac18d19450e8e6658891108e035c06480970122006404a8027074622a4798868f113e1424283845d0ad60ef4376883b10ae09240c6822919a10e8e423828f199622441d1818d107515a666a884719f20cbc1c4888b0ad2353c40a8d8f11520a3c682902b115a0f1471188a50e321cdc34a867d0c06227c455889901ae03246b686530ad535b604b8091012a14146b6845f0a722202711c7110c0a1bf26c7c097012a1a442ff860f0dfa1c44452481599aa15a404b80910a0e154440a4d778e32388a6bac3c50e6d353e04b80930ade15c42e688909a0b0cbc1ea902a902b211c06a8097012a009c374868f11520a3c40a88811116035c0148019012a196c33288a50922227c23984471aee35d43168d4e8ad333541c480d7019234146c786710ad1363e1c48cd5108e341444c8d8f0ce222aa6c7c8851116025c0148019012a14d46b688a91e62227c23a84491b1d35b61478d6c9a0b2214445889901ae032401480191a0a220282ac4490c45414629986e0a0631c4468ac6010df9344e29c86e09a1714d42f64d058aca11bc29884431b1d33e642c8cd587123b7a667c2b5036932a6114834a994b15ec38d85ac993f153c2fe482d8106061a411c097012a3cc404880290032208a412c4490c39205632d826487130e241df838f1029208e28485070a9e11ca408cca919ae0e6c416441b864e0d221c4c389071e206a1c4c41b071e0e2440844c5845239fa1c4c025071e00641c4814b055e025c0488095004e024c654828f098a327c6528825102e3cc41248823193b08a464e44c5871e410c0c6881e898313042628e44994b0acc15a81ad1a1609d46824c9f8122024c63e82b3056a335413a8cce9937326c64f835d194920b60488093105a335a66dc097012215542834cd3851e32a604a8cd3195206a40d58cda9953334c0488095190a069c6544ccb812e024c665481d9022205c099881c99a3024404a8093193a344c1598d14999715f42e6482d99a20d746658cf9035a326a1c9c0d3004a05b4416838f20620e4c8218edf107621648248890905b0e4c818802501a605b406a83f9105a41548288395107518ce319870aa0ab3b7c41d832f073e0634829d043112120b601280d302da20b442c8edf20a305dc0b98cd6872740c401280d302da0e4c8288d07872a3b7a668c0910126341c66881ad193d414642c83c710d90e4e81880d3004a05b41e2839310b20f547aa88aca09f14bc3704d09851e0e8a1c9c3931dbd334e04880950126328468481ad19a54136303870aa06b1814147867c9e97025c04a8f4a9a1f180c30f4cd78122024c655ccab19ad337e0fb85f6995740d466f81ab1955335e66b8d0ea0930cbc824504b831a3a12824c18d073d411e2b58506a08b174c2e14d1f9a3e34cc0d48cc0a087025c04987aea08300d40398e9b100540fe1978348a07b0f1c205503b8d2a1a3a81cc2fd0dc940de04b80910a0d40ce2b88592a06340c4819886299af335c0d68ca4a06b069c0d48c8a995b06ac6565033804a034c1ca816ca0633b7c43140ad80aa02b2817c1650af616b2816c6a507f940ae147839ca053086c10e870aa04f023416a876ea04b04342b44f5d88523d72811c51b084e18b424150218c5a120280fcfa109cd407604785190ff1406e103822ea03317942ef501781fe0b0c056501583ae0ec40ce5013821240460e980e2a01f0ba4160900d841e0a92026c04d0109402e34f8bd69ffb01a47fe50098c061882803c4ed09d63232802c3050811400e2138517093e40067c4847a9fff16ec3f6875a9ffb01b42d84ffb8a5a1cd27fcc10b01fa324a7fbc2b105293fd601a84ed01413fc602b81509fd7) (ReplayFast.packedGroup 6 0x304c32b8c0c935f289432b8a20935b2a3c5438a8d1c661a9432b8a8892b7289c60a89578452343a04dc3bb0136255c4ad89af12ca415433289ce92c31884300865713a9256e33283bb0136256c25f896113ca274c4e88a651399258625f89b11366299432b89ac92b725844ad905a92db08a44414957897e25f44ab897912da193c532897692db12fc4bc896d12ea27962248f9d09ee0ad4688409b8cca0eec04d89e5237a04cc4f88a83142f430c5f649f18266285c51e8449083627c42ca8a3b8ade353a4f2c4bf14fe279404e91d509ee110c3318a728137199404d4a1b949a29945224a1597f629945fa409b81360eec50a8133097e286c04e89e31f6e13d40db818b0a5e07742e585f90ade164c2f5866f187d286e25f8a7d14ca430c5f8865717d5285625f8a1513c6290451f8a650cae28ea50ac4bf14362864532865714292a0e04e91c31f6d29f68618bf28137199404d4a7b8e3e4132532c6050d4a19ea4f1c44920b519fe301882515062a0432b8a7c81370eec1db84bf0cfe0e644f18a65089238cc17084f71a22027404d82091d962282532c9e3097e2a0c53e865920ba29a24f1c4bf14ca29ec4f1809d09ea14bc8e18f9f03663eec54e467f9f3a19fc53d89e30d2a027415d84f505fa45ca4e6c657139941561149054a3b3195c55451d78e4244d215ec09d057947564f28aa714fe474e22491d1813a13da8e7c1e11029473634a8ecea397148c2fa51c986921bec2ca4a7d94f629f43528e32a38f10e430c51c584420d1a8e1c18b1f414476291911ca3830fbc38e8738a37f14c42f951bd886214a427051bb9b52369424a8d9ea3732aa47ce8aaea36f0bec37851b581323e7a8d9c6e90e6946c627d85230b3615fc2be84e6a26344c42d851af8e361c2a8d6c0d109cd46ae0f0893aa353139c291850a9da3025c2cd859d08563b428d3c37f06d946967b985f6a34706347d351a189ce037c0b6519f83ae0ffa8cec12f1d1d466e2a980e281b7008c06d51998b0a00c28cbc5550be946560b285b0a3271c3c1e7872c81b7036c27351918872139a8c7c71f0b51463638f864ca31704cc74751878a560bd48c3513ba2761a028c4c7190c99461e156802f09cd461638286ff0b51460e0ea8123033d460683f84e6a2ff04cc8bec1e1036d45ee2b8859497971a643528bca918304cc46051798ae233528bbc031068245d62c3870aa23b14ac3784bd1a23a2f428b9c52f0de145c62a785f4a2df117c31444618aa61184285516d8266164a8b5c133083533c623482450c51339e6738cf30e5233c28b4c9db0266306a8b3c69f07f945960e780e2a2c704cc1a4516182660d328afc5b5135145762da8bc4a2b716d45e9515983c214e42f9515783c206c28aac7130e71454e0f08b88a2a319c4892514f839e08028a6c5930df60d228a5c2f50dad45267c085b2a11f03cc8474f3581d23cd2714c1c51c5101e60798078a21714ac88550e381d2438a869c70d21a54276079909ca28f160c7e35145888a363a443c0f9110d450e07781e6a033144c80c4f8f83963e3a873c11521cd437e01f90dea107071c841501b8072406a810c51f20413ca60768f28a0270bb48094f8d807a3e3271ec0f71c79396e07a8e5a9d5f146c7574eab839a3aaa732c0651cc9399e01a8e66a21f143c887510781fe441a874c03d21d10da638d83689fd70be47f55141820202aa7bcc1231ef1200e0738802a1ff0bcc87f4e078d0a381a6e7c2f11b9d44fe32d8671092144f63168740a2771bdc2e35139811602347d35137819e0344153802f09c144d619c836ea2671c0439251319a9e38fa897c3e5210944b62198f628f2f003c23d42538f2e094a895c70906e544a671d8072a24f040405747b585621ed2892c52b05ea1a1c36a47418f2e1d0283ec20b20f9448e38d85830b51448602b81529a2311248044cad8266237a653cca7195a344288fd11d179e1a5c5ea511d8d3e1a645e44a6f94de2e7c09989a0a237305c2248bf49dd700d47755119840e0b8c1274f8781f63e1a88bc04b023605c40a6495b92b62584224895ca22b15f42e551138e1610b4888c6130061443e21284eb0995443631d9088a2171a1c80f4eeb81ce3baa884c71b0b511b4e30a84d90d15083610682648da31b4407086d2a20f0b0c882c0550151440e735847aa123013c25c80848dfb0c9c37e47998c5a4242118c7610f3208c2871c03d21c544060978fd4a1ff0e9416250f9837a43e287ec35b10d532ce044808f196543ee2b88590994f06b40d38ca6a1f303d43a350f7837a43d6089815aa1e7072c0ad50f1876e0672877c4fb048e43b67f4846ea1d70c142074f2b837a03bc79550e9835a03a405050e7807a06ac09c50e58eee1e2206cc0d900420e9c0ce50e3835a3cda797c03d01d23cba870c7050b4120161ae88049e573cac03850df856e028a86ec5d90fee1e1286dc74b0a7d43663b887f70bb1435e103824ea1ab0a3c6e150d38d3e18ba868c69f079e0ff2676cc6319d6127467650cf83c217ca866c0f105ae432e3fc87470ea2001403850c9894e3642863c3c1029543161058e30a18708a41a64e7185ba39c2817c723205d38ae15b8e2aa183195423945778a3e0b94045803f0aed42fe38286ff0b5d42f61718ebea177196c2b550b9806a394285bc3b902a53ba677480a09e5f))) (q (q (ReplayFast.packedGroup 6 0x19f251bc57b235d28d651a8dab0bd634d251ac5e70bca34c2517cd331b5217a46d74341867e0d040184a27a3521422511c1391c6e079a510c42b09c1286e19f860d0e15285e29a86e0942b19a461b4a038da23662328c6511841279634f86e08de70ac4371467b8d3219ec379872c939f04cc8ab49b7860a17024d2c535013a13d24bcc6950dc51a0634f867f860a1b8a2e0c1e1081d138e018833f2225036e15b834c8137174c3974023804619bc55783bb0cca008c04d80db0cde380c5238c4b0452220c585857b1a9d036e33780230cca036c1dd8aaf087a312c7c88a4681b7226c04d40238cde008c33f802301b6138c4d684bf12f22ad4532865b1559036e25f80db0b8219944b18aa88b83036c5518023076e299c54c8ab50ba6380c25f90a10b8228ec52a40db80460edc4bc83bb0cca12fc83391c10d020e64719869501b61cec88e83c505fa26944ab8de914720784206468193a228fc61f8b7f18922c0c0f086050d02103c158888292fb2be44b68a3292f325e41dd84bf12ae196c50d4979876e008c70184bf0cca30b46288c3f16fe174c8508cd514762c0a33fc3bb0cfe17e48e5897880470edc0114659869626dc31044f78afa166c7f4842b00b211c2011c66501360eec2be85cb1406285401189a512fa15f42e591970316196451c82290afa2792011c09b077615f42e58a03134a026c2be83bb097e008c5b284f71409008e04d857d0b96008c1dd84bf139e28e45f484f7813a3f2427b4a1581360eec2be85cb147e28548cb8b7f13a215f42e5818b0cb230fa50acb7f13a2062c0118bf113e230fa501c18b097e279c501919712f62aa45338aa3237207840d881b3025e0ad42d0843d2011280e4bd8a670316008c5408aa313e302747cf49ef8e3e1c2a4f2d009136e0d324e9c0510a15273e2be85cb03161962011d1cb09c200bc011801f1da126de21e812f0b4119668ab812f0b39026e337809b0cb230624adc3cf0811196633786650cb226dc04d83bb238212fc4ad49b78cca273c04d8c1d097e38cc35289b6939f026c60949c986720ed24dbc65b182d1966546809b8136196470189ad09ce10dc88440db89ce10ac06d80970e760fc41f980e30ab21bc407f850a935b1c6c7af46598cde19624b2c449088e2e5a32cc659013626b232cc9650cb2026c25f8c5b186a45e44e449af8b6a111c2c849658cde026c4b289ad8bea19fe291867e934b259c4ab89d092fb255c502497989ce3e4c00f908092e71a94386872a92cb19944b2496984c6475a4b2c3bb0cb2026c25f89dd12ca25a48bc89ca92d312fc519895712d1259654c917912e5196633286588cff155427146598cb2026c1dd8965026625e425f897d134a15544d6867e934b25e44d285f5135b430c5179179146d26962fa867e92fb04cc70184bf09ca27c450b841b23a62c0419c872320fd25e662690c31491259625f8a95156247548bc9197153d19fe6149179187919b604e81b68cb319944b283bb0cfe026c3369197026612fc4bc8e330d4a430c25f86590cae28d48bc8a2c92f312fc4b48a650cae309c8bc8c3a92d330fc8bc8c2c8cdb0eec33f89691a1e41741148a130cda29324b4c66f18a1259633284bf0cde196c50a89e318a22994624467f813619fc25f8969135e25924b4c4bf0cde193c55a8a65155919fe25f89690c3619fa4b4c6650cde2aa24b2ca91155645e48cb8a9c92b7256c6094963a39a38ca330c55b0bf5026e04d871b1f420e9c39c43a9864e3b6a04dc3a90cc20ea404d84bf183a3064532864f182d198e2078663057d0ea633783a88cc706b41a643a98776026c5468c19144a255c609409b875219841d4809b13ba12fc4ec8a650c9e275a04dc09b232e198a4b0c72106e5198e1d483b70cc6258425f8661170e29943278b8292c319845c5466392c604cc1d4866312ca198420d896115f5259609989ac92c30ce44b049638752258c4b28661155d259625f8a650cc2193c55649638cc22ad24b0c5831a9e1c8c826884e87530ea41dd8963139e25e44b289d904522584223866d1349258e1d483bb136e12fc4be895712ce25a471986a50cae258a4bec97b12fa38cc352865712ed26de33789d08753026c1dd83a9136e274a4eac22922c1274e09989d313aa430c1db8a0293ab0edc5be49d3a32e04cc33789ad1885273618e86f0936f0eec1d48133097e26dc4e690c30266196420d89f514ca195c4f749cd936e04cc25f841b16062c14532865715fd26e62aa85f8936f04cc25f89b7076e26e4861866f140926e619c89b90cde196650d865920ba28424dbc9b7076e19bc5bf49b7867212fc4db89b982660d341a486f90d020a2c15a82b11f6e10240c583c5076926de3378a3e935b470c8ab43a9935a2a9c557866d14e6111c2c187151f420ea485a870a86230c7c18849b38e3e12242d449ad897e26b44d7ce33136626ba4dac1e111a926ce32c905d0cae29da4d7c9af0d4a2ab4336905d14e126be3378ab4935b12fc5558a6523b22a924aec7130e69256e71986950e6a1c4c576896d1449026e04d91bd2245026e1dd809b12b626f44b789b912ba12fc53289b7135a193c4da49ad92ae26e24adc09b12b626b43308c18935b0eec04d895b14462f8404e84bf181e13dc2228ba30cda30624adc66501360eec25f89ad12b612fc53289af12ae) (ReplayFast.packedGroup 6 0x183c34652c98c1e1b0c34652c78cba2502962c3c7081145268a485cea5871a546ba4f15803a3c52960c0f11d494afe02880b0a57b11942cd51fda3fa00c295dc6c312b94ae62c1843683d317a40f452b780be03c416a876c9cc3101c16c8e608f6f1edc752527da4fa0f94842841f03e61afa95ac57b1fc1288e08981bd14453d462bd8fd50b3601647a852b39faa01642cd52b187aa0cbc1ce4d3d8c1e34f2957c11d0242172a956c5550a051ad635a8f8aa557025417a924a970b459c4aa4ad1970a2c6c1ea8ad0a27b147c89e44518076109427784512553039c03952a78e721b42952c2f505591bd62e986f50e554a8e9238738a0df41bc2fa4cd9992a33640d48ce0a543227c423822910ad08c601f82b70462437a3dcc7930f714a7e015814aa53b0ca41a5529b805211c294cc6c7053e1a3294bd02905493cae01a8f2aa52b40a439f47b78f6e0c22720c2d91c814a4e3f485b69ea3046c7a84a218a46288274ac01b1d294a463c3878e818f0b6c06347ab84120ac43d54e95805a11c26c3c1bd1d2a056251acd5706ba361a3e3c7c70ec928be51a8a2e801f003c947c0151c613cf624d8f3ca51b148428a85ec8b9b136c2e6528b82ca061a73ec05b1cfa0922944c7050b954a1e38487030b5906562ec81950f0e1fc2942c32723894a0e6e3859aa50315ac26a8508a4ff1ae4346527d83da49ee1f1841ea4f3161c2d74e2d81f2144c716527780b632da72ec1cf0126042c72e441983a61062759c05f1d6549d60e590f4a12714748495273812a0bc407152718a2e109c23d42a9822a06ec0ca421d85520a9410e868aa4df072c0ac514b8d0e452a936c1010a4613f4055801f09bd49ae304868ca4d31adc34652679aba0d746c5526581e201ca931c75700e549861e38e84a0d3172c1979068a4bf12fc345525d8d0e138292dc229106549661c78186a4af04cc2cb52558e0e1bfc1b9509d8a224272443c2db110d461e3439186a1bf03ac86f4f8d81d23e321c3c717070d42b603190ac8983023c2604f7d85de3df2784c2dd1e11494e251803b00e51e8e3d1875700e2001c1285001a13a12746fd88070026001480040db81b6103a928c0591c0a0532927c04b01091b3e38c86cf0e6d493602c846ea497042c741480b860a103235fc6bf1015492626985c8a48f0fa41f380e2a48b020c921c1650309384e2e98e12a483033c06886d6a47f037406f86d6a47b1a346e7864ca477024404b8508a473024c04b85cca46f213c7b18502a46b05a42d6523382d20dca918c37104ce0dda8fed1f123f948be3848fdca45b1c04381812ca457183411b825b0676087a914c7070dfe0dc2913c7870ea5238e1e688e2a44b073c0d2415180b20542907d20f17152fb63918beca4470a3c7d352198d76487437851758d761a32532c4c714c935ae15884089a7f116c2bf85a09a7b1ad43464cb98e3e45d265bc097243132be6578d6b19720ad469f4caf995e0ac415b8cb6995f32bc1598d3c93d30f3c1e689e8a4430f341cf521f85d20aa2830c58320c1487617482ef0d1935e617482a4981b03346064d419af232ec15b8d409e530104794521b83aa048c0b65219885600c290bc15b00161fe2900d20113cd10de21b84dea42b1c143145213878a3f728ffd1ff149948463878fd6a41f2d4c1e38b0ea41b0f34205520b86624182904c587025947be8f091eea40f0f3455c520586e6049c3855203819e03341ff520194ba0a3c55751ff98b60a3c5a951fd8e4645d28fdc6910d760a928fcc335066e00c28f8c33b23e13b9602a8ee4a3ef284451c85b5144947d60b08180a3e7033c06886daa3e30cf401850cd80c643328f7cb1d07aa2b4a8f6c7230b0e0cf438551eb82ca3f1c2d8858509211cc639883fd1862174c62051e98e4638728f3c16506d947966a791e38e461c241b74a87950e2bb26bdcb6116d616d45bc4d2d9b1635ec2038d2c92070f1c4814ac996260f5456451e1879e0f345624fdf82d63f7a8efcb770ba62de28eec11f02421c2a8edc1d307fd47661948327157d38a61058e28a3af0f348b351d58a661b9a8e9c531088616d46d951cb8d321caa8e1c165070620b28dcc2b71dd546a6097834ca337033c0668400a2f329141148aaca2e713ac847513b8892111c5cd511188924442889c833170544462238b8ea2131a5c6d550558aae1514071504d8c0a19f2823c12f083541163ec84cc9f771c7c3858f938c2244427afc4570b413b462bd8ecb845233561a68347025e1be466a85a09cdf08d411f80309c6f123c3264aab8e462aaa449c585112536be749853a9b57343c37182b1187534d634a873c9a6744041a44c218cba308237ac6f50b8534c629a85f29a2319cc5ac4cd5887a18821c3c3870e4931361148c3d868e1be430f4979860a40141e289791c1930ee301867c8a87150c8cd4c29890e1b52613c229068d305621e8f60981f131c2794c0d81be15925f9c585235d2fb62c2870a97c30c143724b7d878a4552580c6970cfd2bfe18182ff0ed92ac634a873495570e0c70e4aa782ca39ba552c01d005e11ba54fc4c722752a762b890449513380c2d44a8795f616d456f4a839c7e376253fcc1d183240b460b4a7d94ee2a8c2da8a8c94e7250449085b51261292604880970192035c8234a418c1a08dc3144a3d8a56257251dc6050d2e)) (q (ReplayFast.packedGroup 6 0x1d5c3c9840903d538ee0628c93100a093475c8c8303721ac40e781d318be31f4645808b05c601d2402c0f326c909369b288051d72320c171824d191638ec9b348058c56201464780df1d3a3afe7ae8c8c9d3b00ec75f48059d3a2012800c4951e7520160628c93100a31ec0e88c7f192e17a464a85fb0936058c48c4e9d818a324c288880518f6075463e808b03723ae4641806303a231fc07b81d919160b8c3b687eb1cda39ac64b80df01ba124c6ee86dd192a406424090210e4e18ac36c8c98900b0314649880518fe144407b900126c920160628c930a223ae464186b1039e074c62f8c7d191603cc74e40c5a6ca031464581d303b2075c63f8c7b114e201472dcdfb100d20160628c8b192e076463d81d7114e074c63f80ef1cb64334647880518fa022c75c8c8300c606e43ab8ea519024c7c3b648058a42146464c880519214c7e75c8c8305ae4c7a866c0c51916075c63e808b03a631fc0778c9703b231ec4538eb9190606e428e90f3219a37ec64387571d4a4dba72dc493096a323401d912921e50316062935a900b10c488640c5900a31ec0e88c7f01de325c0dc8407018a07ac2f38c94818b201463d81d118fe03bc0ea8c7d0116325c75c8c8305c6018c0dc878f0f1a39cc3fc93550a3a32640628c8e9c971b8472d48059d72320c1ae82e326da392c63f80ef100a38e49b5536f84f232029b6c7831c6a3ae4641835d037242f488c80f126d7320498fc279190d1bb6376856a9c7738ec7534ebf9d72320c03181b91ca2022c63e81d503ae3afa885d02905593afe75f8c8a9e870ab427383991e85031605c80c51d72320c0dc80df0a3232442188ebf03aa31f480f910b0cee3214105931ea6d303c49b24e4b83a2073c725536783b2075c725ce4b18f54cce9998c8aa6cb1ac462f53638fd61f3a9b0c2711905392e7258c7c84d709ac644535f81e63aca766c1091d994d761378c8684db09b420f535b990e4d661418c8885cf326436f80e109120b9a75ac1c900c20d7475a8e6d1cb21e8400882569d6b002c0068eb485cf1234173535799324d562908c96a6a7043464993518a26325a776cc7f192a17ac64b85130382177a3dbc2d505621edc77682949bbb144c6ee534f892603946498107269b3a9c62f4f4d9e9a32229a5cc8904ce32029a4c677055909ee13d8c808fa31f3c3e88dfb1c6a056c9a3c01104a1485e3ef87db0efe485a129c49d04a618ac37586d8a68b019c08280e2a68706fc16c87f8a683023416f8e6c9d830b5c16e8c871d8232127c1c20705ae144403280f90a56325c648808f1f0631fc0e0933f9cda39ac99c92709f07023c2888065267249c43e88e6b1c6a39b412781cb038e0d6c63d8f8318f94c8e99c8c8701f200e403987510f924c8c64c852b24e2324299ec0f300e54cee643828119114ce624d8c94a66f0d9c64453358a3e1202999c3631911431604690c4a66332144358c7ca6534cb4994532f802a1e62996c0f905ca127489e4a2189f62882995c2b1100143fe16b8e312132082c64090ff19094ca662f827b84f6322275fcebf18f54c9e5688c88a64b099c6445323990e0b6c07c849d227a4c766418eb984e232220bcc1791703317c5a6c49f19292b465688c7f1db22d260918b0998fa2c160e38c9695a3070464b47fb8f32323a358c28719110b9e1738515092218ac64b8c950e52073435890190fd61fea567d13f192e15ac2908729039a3ae2319c6390c652b0e255910c95832b0498e864905f214b44278491005e10d4132869107ee1b6a560c52d090a44fa4fecad1169a0f1c58449f5960a2e041e38b4893d327a456783d5163127a61e783cd1581244e56883cf079a2b0a481c9e913ea0f1c4fe48f591c6240c48948e391c623d2907d1ef241d2b3656683d5162d4c7698e84310a5a44fa499cb6b132e04cc53348c1918224ca990c5a70e1541660b5905899ef4c8467b84ef19254c8627884eb19214c7e1cd8298a63b192417c852d1eaa1b6c3488435227d4c6e88d8c48a63314442f5849b0a8141060739040a62f01440a9531580b2054a781c0f3094e3c0c2a0531383ae04b229ece930a794c462158472a61f004c23d530d886e137c1a1870a91c7238c47248c19182238255fc3cd079e2afa927c107249d4c2e2c784971229481e1e79206967b2bbc59e83c716d94c2609991c899b3078470d49ef8af627ba65ac43d1fb5328604e8133036d2176147809701220254049809d196a3284263818d10b9329e6538cd8a60f119491d530588c63d82981c28f18753d067a0868ea603292422f923aa5ff0354069838907f14bf604b80950d214bee0d481e6a5f3213c7b18506868700bc0168342a5ef05840c250e188ca43847e852f58b121722979c095012e3cc211cc60d04723f4274dce9b10054bb69768a8ca5e3098c33a52ef83a63f72976c44915014b1e3e487e4927b4b1c49e4ec79d8e49c2975c4fd0202148c2b3524b9eaa3b3c2fa85f707ce0fa492552e9840e0b5c12850e38382438a973c7c90f854b962888ddf24e14b8e2808f948f9703b493884ed0f954b863af80a0a5bf099414452dd81e6494a96dc4ed211d4b660f785f6a5af04cc4d452d5939604cc60452438706490a969c8df0452251a922c38324894b462ae92cf83ea17f2247c48f0b61031e07c80c6a59b1c3c1ea872ca597) (ReplayFast.packedGroup 6 0x8400583a501c6039416e8c8300c6022c05e8111005a00ac3b6876f1c9e1fd412a90c50d66321433b8f428c97192c64783a5024631f404580bd005a18ac24884931eba12bc2598c95192e32346498e8318bd09560918c7d0376022c05e80250042002c1d280e301ca0b7464180630ee21f8c3258c8f08fa3264016872704aa18ac34f8491092612bc64b8e3d1925095616e8c8300c6048c63e808b017a0094010800b074a038c072876d1c9e192c64784d1192218dc6458127024a04440168255218a0d6c64284030732065c2de84e70d124c82325c47d19320094010800b074a038c07282dd1906048c63e808b017a18b428f873318fe06ec7cc864a8f170054241473381ca1ac47fc9339227a317a268c7330e4e11f464c851b004a008400583a501c6039416e8c8300c6048c63e808b017a325c0e384d08e6711f464c851b004a008400583a501c6039431b8c8b05ba320c031812318fa022c05e811102d2100c64b8399038e391c841447d801618dc645847d02d23c3223ec0250042002c1d280e301ca18dc64582dd1906018c0918c7d0116049c09280bd005a1c9c399870b192e071c23e8c910a3213462df876d0fd6178223ec6831ed90e9616e8c8308fa0e94642820b0a1a18dc6458063024631f40458127017a044400587d9191e14a42968c970b9e324464c81c70b7e19e43b784d10f163c1c71a8e2f077a40fc54a47d995a2324c16e8c8308fa0e94642850d00c6048c63e808b017a1f6464c852b192e32440e3933e9b0f39ac93847d98a1a048c63e80bd0fb12b4623e83a5190a1434068863719160b74641812318fa02f401285251dba323c64c87d9992e18b40e390c488fb1ac462f80f126b50e9631b8c8b074a32241b28ad0874b143416e8c8300c6048c63e808b017a1db43b78e6d0ee2393c71a8e6b0fb20e9464c8d870a52148c6478c930c5a4cbc286933908f9361e0918c7d011602f428682dd1906018c3b68e4f0ee21f641d281110056324426882ad0732420c64b44d19922143404580bd00c61dc43ec8e6d0eaa19dc7e684d10b7e325a268c50d005a006c26884cf084e10942748c8f191a11c424984ad26990e962868111005614b42958c8f192e32442df9083084e0e9231bc2dd1906018c0918c7d011602f4088802b038a18dc3228eab1c9e38a4286852d0a561dc46478c9719221f642df9083084e0e6c6c384d09c5318dc322812318fa022c05e81c505ba320c031802d024a049c76087710fb23aac72781110056325c7148c910b7e420c1cd8c85212a1a1433b870b09a2109c2d38c8e9c5331f47148f6d8b96139a714c0630cee1a1c7148c849d83325c28e8519191e324474ece9d26413aae31b8645024631f40e282dd1906018c0458127024a02f40168021004a002c3ab876d0a1a038c64b85130a3a323c7b6934f2111191601080250016039440280e30a4e324a31bc12318fa0b746418021004a002c64c863701ca20140718c930a4a148c6478c97192216fc3224d878cee42546424645a0464d8c75546379932048c63e81c505ba320c031808b017a18dc9aa876d1cda1fac7358645191e18b4325d28f090519160918c7d038a00b401080250016325c64a87291d5640642de85bf192632447b185431bb518de38f862b1932048c63e81c505ba320c0938125017a00ac385860f212a32149aa90c485bb4cdc16e44198c8a192c38543a589a20e649a442dd824e049401582650e3e18dc38540bd85a60b7464c802b017a0e9431e8264874b02f41358c8705b24cca1b5c02b1fd61a0c8f642dd85ba02f218cc3b118f90b7616d935c85830c7c36a40bd99060b8c16e8c8b190a0e9464182d7190e002c01282d3017a0b8c645802101c60b7464282e5193200ac156873f0d0a0c648f683f8817b00846418ec119260b7464282d7190e0b8c64582e5193202dc16981110056002c64b80bd0582100c20c83ff055a0d6c19e8c7f080a105434285e9240a0dac6c38c7a85830b7464282e3074a322a05ec2e5193214ac648852d191e109c64b82dd190a0b5c64382e3191602fc05e82d3022200ac36482a7055a0b041cc83b1190231f410390830f121d1401c93649d830b9464c800b0a4e3b02788c7330d0a1c2a75ac7350dfe1a2a74ec52b0d06407a453c1cd15a20d9464545d78926179428988050fc61fdc29d84e91bb612ac2de8c8d0bb201b424985e5100a071c0e081cd18fa31fc645809324a61d6c3f188a70a52404c64384890a5200ec2f28513100a494c78187510eb61b7436f87ef0fc632647588f1109d21c9c6ed85bd0bad3a0e02f85e50a2620143fc87db1d62229c2748ddb0b7a43626eec1c11bb938ee28a851f0a36324c6478c91012e398a67bc53b09d209346ed48a7900a14bc6488cf70a1e14ea126c5bd0bb106e61778e82818b03bc039400ba6ca002c0628c93094e3252005c0c519264d440628c93037238ec63f800b191607640eb8c7b114e325c2f48c9502b61e143f685ba801703146498805049a002c62f8e9d1c7631fc75c8c8300c606e4171876d0f26325c2f481eb080e4cea74ec0c51926201475c8c83011602f463e81d503ae31ec75a8c8a8017031464988051d72320c74e808b0006002c63e81d503ae31ec64591291eed3a7671d8c7f018a324c402824d1d72320c0dc8075192e0b8c16b85e91d4e)))) (q (q (q (ReplayFast.packedGroup 6 0x31fa1d2c7510f520d8c645826719021d643dd877b039206e41ad815e8373039406781b91b824d446428ff90f6a31fa1b1c0cf04ce3204072800b06c609946e082050f6e32121b5d3690eaa3a9a178c42926d2150436f8ac319310bae3ad884f0bae325a160c49f094a323c6eb8c8c855b1824314427b8c763d74886867500d710d4314406399124d849ac8c87191201ac63f93690dd21a54297800b00c60b5c143827d18be32041038e391d4a0d6c3a887590f5239243dd825104f6392c3158c8b0f6e325c642815d224a3242140d01518f909ee34a82fb1c96322a035cc9502164da4374852704f60ab464287510f520a0464182f900d50ab63588c5f0a4e3a9c252849f191a323c31d8f5c8503003c0058e491ce238bc315835b1db231ec1ae8c8b05f6105c36a86771e1109ee0058ffd255501ae005806b0c7a49cc13486d5190a320433b888c84af189c144420d88522b0a0dcc05f1b8208346428c81011a0b7c01c8e50834b069463e415d83824072092c63d0db102e631587a2801f02e4647800f017b147464b400f801e325a010c7d30eb63a9a007d31d004231fc1568c870172323c13d8c990c5a049463d80bd1912003c0778280801f072c0074021855a321c05c8c8f04f6326431681b9024a31ec005802104ae05741ad835d1e9a322a0dcc12518f6044417482ed190a322c1ae82c124dd008613d8c99055a321c0928c7b02220e6401082ed19160d741ed87bf24dd008605c8c8f04f63264316812518f6072c0dc8c7d017a008412b88051926397464887d11cc909ee1568c87024a31ec0e580bd02220bbc3228747037231f4016802b011a023c642827b19210a061408c5e85bb1a1c95242ada6d2095e0928c7b039602e464781b918fa02f4016802b001e18b464c8257011a023c6428c9105ea09ee2958687055a066c2734257824a31ec05e81cb02221d1a007cf99001e120a0dcc125031648b405c927882bb02e4647812518f6044401080250016039440280e31926148c64b8f8f1921056631e8c98817305740dc812518f602e40e58c96817300b401280210036049463d815906ba322c05e815d0c5602e412b835b0016322413d8c87082a0fe41a08e63192620148628c8510d6482213dc0bd26d202e40ae862b218a32140928c7b02b20d74645825702ba18fc31a815906b600b400d8021004a00ac005858722ee0fe41df929484af0bb41798c87190a4da486240b9a6ca02e4061815d0c56049463d80bd0222095c0ad415d805a0574248827b095e324a13dcc97100a00b40ae8491024a31ec0e5851304f612cc62f427b805a05742488493024a31ec05e811102b61d1c6fd800324c505760928c7b017a044428685290a4a325c6488c930396023c402874682b3049463d80bd0222056428685290a4a325c6488c930396023c4028e5882b34d940ac8c8726d200b416e84910c5602f40ae82579bf61e8c0dcc6411905056612b8c93004200940058159021a06e49ab4257805a0b74248862b017a201464a86b118be0bac0ae84a7190e1e0c6fd827b1c6a1d5c6418073000e095a175cc9502ba37ec253875705d50b76249815d1bf61d5c3588c5f05ba320c13d8c8705d74da4753427b804a002c0ac82eb1d8a398c71d827b19250b763588c5f02ba37ec3ab87831c6a124c05e82f105ba321c05c815885bb124c05e82dd00e50bc693282dd800e093a0aec12518f604440ae4159824a31ec03080bd022200b40ac82eb05da0ba46418c8b190a07240468ebb1cda201464984af092218ac83d82c18f0241f20acc12518f602f4088802d0042009400580e3268a03940848c5f18fe06f40ac8e591bf6022c001875718fa01cc094812b05b909ae1358c8284f7143c64c8c910c920dac16042558a52325c2df8c90824b02f4088802d024604940938c7d011609545a4827b19320bbc17d82f505f2321c6458c8519064da41cd806305e2323c64b8e9d1922420c28c8e4685e3095413d8c9905f2320c17882f5190a0bbc64382fb191638bc644835b024631f41cd9369024a0ed413e8c8105a20ac43d58f5512050bc612a827b19320be46418063024631f417d8c8b05ea32141cd820b05de321c9b48b4901c2022c05e8111005a1e7c3d08e730f0e39b414c81970a2e19dc178427b84aa09ec64382e905d6321464183a50f3e11f43158e7088fb0e943cf825504f6321c1758c8305d2321410587fb04aa09ec64382eb1906018c5a4812318fa022c05e83a526aa1da44028c9301c200b42578490874b048c63e825504f6321c1768c8b05d232141cd82eb1906082c5a480e1017a04440168e730f0e0a640cb86770cf20bc62de84e7192109ee13d8c83024631f412a82f719160bc4642839b019e002c1d28405080e31fc78c8c88874b4da43d5934a84f74da45a4825501c2048c63e808b005a325c29083a518be11f4647827b0c5612cc248427ba6d209ea23ed3690c5a09ee84c827a874b2d24031812318fa022c05e8e6d1cd61dbc71a83a5191e18b43c58798874b2d240918c7d011602f412a80e1024e0494016807505bb124c6fc407580ea3acc315803b1d7d09560918c7d160a0094010800b074a038c12a8c7f1ff211f464c8ecd190e1454072863719160b74641812318fa022c32590fe84ab11f464c9355024631f40dd864b09a2324423e8c99004a) (ReplayFast.packedGroup 6 0xd6c20a8021011a022c9984021801a31ec003810918fe06f407286b118be017c86540158d62317c01d800701ca1ac40388c5e80234c740068c7b1916072400380e50d6242f462f400d80da00447248007002a043464980e501a2033c3588c5f00420d6c391803319060c6c18a8e2f00d2321419c800d05ca0b8c64c8c8b1c0e0fbc38582530b4a323a006c03319060044724802106b638bc6428007002a0c6c034872300da042463f80e50d62317c02f8e39049e320400682750ff244d40dd831880db001c9a9801480d300cc64180111c9200841ad8e2f190a1fbc0038015021231fc0868c9301ca1ac462f900f190238e488c93530182322c9018727192e018e2f485de80674cdc010c01504d6002c007816d00221fbc0038015021231fc0868c9301ca033c3588c5f192a062464b81c120321c9c1c78275080201e46408c8b07a20f3c71c40118ea2001c00a810d19260394358801118bd00563588c5f190e005464785a50b4e325464b80210ea21f6c0198c930a26129c2f292dd05e23232019c00701ca032c06486b118be003c7538ea500e20b046408033091a385a010cc95190e008464182d70d62317c00380e500d2129c649806305821e4c05c4069802a323c64b8c950d62317c643800701ca0dac3c887df00c6324c28985e50a76150417890070dbe32346488c9925ba18ec17540638fde00546478c97192a321c0108c8305ae1ac462f800701ca017c0858c7f0382179c0ae81eb19223224202840719160d948cd87270bbe176c29084af0b7a326442786c31c050056643802119060b5c03187510f923924034806d01b2094400a847e80db018c3a887c900d2321c0108c8305ae1ac40038e49001e324c087851108f60054127835b1db23222034c6b11701018e3588c5f000e039464a849f1d4d0086007800b00424cdc0b64021800e033c0b28021191e16942d382170c820992010c00701ca1ac462f80210ea23a949a54021990e001c07286b118be1f24644817904ce320475281b90c56120428f8158800f001c23e8c9680233c4c64a4007800e324c0348021191e01b49ad8eb919060b5c3588c5f26d2003c0058075190a02540088c8d0076128c96e8eb30ea21d64047800d1c921fbc3dd8c91049e14a41ad8fbd01c6322c17a835d1932322463d88871db20f3c776401180ea321404a8007192601a40108c8f00da4d6c75c8c8305ae1ac462f936900be002c21480111cda023c64885291f7a038c64582f505ce0084647808f192214a47ae401180ea321404a800719260084647806d26b6002c031801109223ef40718c8b05ea0b9a008c7a10d62317c02f935b26d201a475c8c8305ae008464785291922023c3b48787192e40743d98007192614b464c86df061a10140708075190a002c0d28c8b018e1c9c2008fc506b60e641d8824f18fa004412a8196818f4d6c75c8c8305ae4da43588c5f00be01a40108c8f0a52324404787710fee001c64980c7192d06969ad8eb919060b5c9b486b118be017c0348021191e14a4648808f0ee21fdc64b8007192614b464c8729018f406464a4075800e324c0348021191e4d6c75c8c8305ae1ac462f936900be002c046820b218a409c736862b0f621fd43aa92dd191a10a4031884f211212446488c9901c219e436f80c705321abc20283cd1e0e322a031c6b118be4d6c249836a800f018c0108c8f0d62317c9ad936900ea18ac6eb8c8d0076001c77387d6800f12240108c8f0a4a01d431584910842120c6488c99001601b400385d71f7a32140078eaf0b7a325c0e3819f18f901d62418c91193200846478525001601b424480070bae3ef464286791d72320c105806926b60b5c0078e710f3e1e9c73987cd0f820a6435683990dba159c27484cf0b7a063c0d2400789063244047800726b63ae464182d726d2120c648808f0d62317c0348021191e149403a862b05823252003c06926b63ae464182d70d62317c9b4805f1c62001c72845d79916073464b4489804212bc64744838042323c2688021191e18ac2448c990906322c0108c8f26b64da475c8c8305ae10c429286b118be1e8c3f58ace89070084647852500da1ac462f935b1d72320c0058fbd190a12bc427862b090639c46468e4900761d4493284a519291346257884e80d3325c289852100d2324a06cc62d00d100863588c5f169a0084649935b1d72320c16b86b118be4da489e806980c63262010c47926b63ae464182d70d62317c9b4800b265a008424e851119321d0431584d1190a025417a80e300d231ec06c85d7011e20248a88c9081b3072406c8c8a89a33ae464186b118be4d6c9968c9908f200842688c8b05f618d406c8c7b1eae024c58440d985f6002c0e18c7d0126036407146359d72320c04685110d62317c24e935b05ae4da42ebc05f0ed5134675c8c830416023428886b118be12749ad82d726d2017c3b585110d62317c24e935b1d72320c16b84d1049e1e9c724875124ca00247b344d1839231ec1ad932689070f6c69e8a2088fb322445381cb18f50f6e25a83a589f6159a1b3c49d26790d8e3cd8758837f144424a8ef88043323c6418021190206fc64c932d26c900864029329193214ac64893390d62317c0109270837f0bf47c1932318bd06e61338c810eb21eec3a887a9001e0d8c64583a518f60d9c3fe81b9037e)) (q (ReplayFast.packedGroup 6 0x322c39183bf07760f0464a827d055e323408c89dd188e2e2c5a98cc7161d04668f7811915462d0c8ec906c823347bc4c581190f4637a208cce110231262e4bd8e1114cd09f66458723192a0efc1dd83c1055e262c6468c9904fa335208cc98d0232260a13ecc8d1f42062c13e4cd594ce25ec8f78e1093170f0464a8aa319161c8c1dd91d919aa262c8b18b3499ab322c39183bb23b2325466a9163139533566458723077e0f0464a83bb191a32645b48abf1f42062c7424cc783c240f2645c5831916172a553c12d1f25085e10b8aa69933277455a8b5323163072645c5830776322a13ecc99158a09f47424c9999323a249308b8a99332d4c6f491cf1319325e1e38f16992b0eec38a858319163e82649c4430a6216d42cb85f3035a13e2648c98f0b6a2652647cfa91c160672641c58319051066223925686ef10641bb4c8399061722646c5831f421c6c645cf810b59322617182df1a99321e49f890f03c222f2642cc4522a6276a641c5831f423e042d54c819b82099417c926a98ff456c6214c7d834e48324facfa11ee217e24f4c9e913e931ee8d28fa098bf1adc7674c29879a3a125c0c7030e12442a5b1c1290345240e09f8145006106ee0dd89028067042c0194319871e0c621edc52307b52d3607b93189693135c97a4b09811a4ada376c5172161175e08686ec80cf019c2eb4b058a224002568c61325312b3e01a92a8958714ac8a542a9834e0aa2558c57b25652abe08092e288c3029c2304a95a1ba43d2541c0fd1f29285e2548f1c936715ec2e4819e920703a497d48f58296053c02c889a91c707b420f48db80ae00c47f8824908b64a0a453c055085613fc23843a58a460e92443c0eb1c5521ae0eb8fbc904b0bd43438fa490131c04895480788523932402c1471fa91efe3df8aae8ffb04bc7ec47fb86021a8437147f7a24646f47d547f58b221bdc30e47bf8e2a1efc39247d98a721f5e55886e08fa31c6c39c89b30b520f9c61447c78d2a285a3e0c0690c511efe46d8395155d1ede1ca8de68f6b06342e147b384c6469a019c52700651ec6817878b9faa15ec3c5859a8f5710f46b647a7a0de159c2fa47a5826606c23d1d1011d1d1a963d18c550d4a31623d1c6990d3e314a3d0cc5718ba1a5c62d479f8112017c07390b88ddb149c376479b813a0afa3ccc6910d160bd436c478b8bea2a0c2fb47878546087a3c1c2f704c91e0630088248ee30f544fd420b9efe1a341e2820a8e831a7c3a086e08ed7160c7e547418bca428a399c041089e1f1c050472f80f21c142e641198e1e0f3c193872f0692174c7eb920d02324882366cb6b070e241a359c39522651ac62be8cd48d5f3b5c34846ad837a079a344c1970c32382400e814a8c97491c7aa46498e321b3439a4645803a00ac0a64637819e3daa31ac0591e65177e07e80ae8bb7015479945d782063f9a2bac51d0bce11ec96385b68ae71c6439c44cf9df61ce2244cddb08fe12f2241ce9f1ea912061e383d516c511fe29184de88fb12bc78e44158a32179c2ec44019f1249c21bdc0c901a608021b5c25b23d10d961478a3a86bb04848cc426d84da469a18cc1f31c3d0c361c1825f07c2479a178c5fb0a4a16c214cc3830531077e2da8539088e344c31185910be61b9c9468227045a15cc2ba81e303be0c0472242eb888a13e2173cd371a4606a466342e5823a073c0cf42c180a202aa14cc71f04c638740b287090b590a0635b8f7e84fb47bc5874275805e0a9415582f50da509ae30b807884cf1adc39b42558d763ce2129c4670b410946198837b02860d62127c33106f63f3a105c28b0739081e198837b23d1072616883bb230e141a0dcc50b0a0e10ac27341a58a5e17ea0cbc02d003e052a0bcca4b147214d450c41598a9e142a06cc60f0c1219d2065c75d0ea21ecc40192a90a660c2a063c57b2579030e751858305de3f2c36a40bd8d2e1b8205dc69524d502e63bb813880f3136c34840758a061424036c101015101a638386ff06dd00ce17d9010804304740cf401591c623d41e783d511ed00460d68e60801f03dc7ad400d8da21b642958690801729cc677400789fe02b2002d31d1912001416b8283190d0016003800f000a4d447fc4005801e1ac40198007021e00446488c7f017a323c0068c7b18be002c64180050ea21dec72484af109e18ac9a388068023146464b400598fe002c641800d18f61ac462f8033000e043c00780bd191e03940388015000a32346eb862b1cb61e8a005d34b0d62317c0198c870042001c07280cf00163a943a887590f521eec0348c850f6a004464540698042003c05e8c8f0c823702019c00f26a6001a010c00f06b6008464180c3001a31ec00380e50d621e9462f402186b6030c0068c7b000e03943588c5f264a320484d8ea4801f003c98e401184121eda007c011001a31ec00380e5019e1ac462f800f001601a4640820700da1d443d48e49049e0d6c6448021190e1edc6428033082e31fc729808b050100ce3588c5f001601a46408207000e0394067801100da1d44724824f06b61ea40108c870f6e3214128800d18f600cc43590ad038631f2036c06919021ac462f8039000e0394038406984fa3222019c00d18f6001c07286b118be023404580bb190a31f487e87a4804300440068c7b000e03943588c5f021231fc0de87a51912) (ReplayFast.packedGroup 6 0x1964145861d044210f42d08317025e0b4404c81b48d9b0efc2ea867916d615ec14d8b830d9a2dfc7e48d8e8d9b0efc1e0829b0baa199c15786791bd206345b58b8303724c145b085391f4e1b8414586950d2e49ac5c34679877e0f042ea8e290d9a0efc1dd83c10baa199c7148b13031a06e433c8e84906f14e405e4679878a17541dd83c11c520efc564915516d9199e4cb8e29132117562b88177077e06e414d83bb0baa16d433c8667231619cc6484667963623dc58883870cce2adc58c8731864e40c233cc1b902ee04641df82af1bd2265c0c68e85078a1cc439186788e630efc1578de90372265c0c68e85078a05dc08c83bb23de2e2c38d86788bab06e41e083bf055e175476f858d1bd2265c49985c48bab1634819893302660e5445841b987820efc0dc85d51a0e23322eac3bb078206e471485d502ee0464398883714b62a5c0c688dd070e325c52948379dbe0e543398837119e23542da88d0906f233c8ac88d48e630f0414d81b912ee19cc334896b1c5225d44b786f5888e363a2eac66f03730a6c1e08aad023205dc1df8a67077629744bd8aa303c2175437a8ab30e621efc4b98ab5037210361e28f5483730f041df83bb023205dc2ea86f515660a6c5568a6714ba25ec55181e11532063439887bf12e62ad44d685f10a5e181420682fd0de21a548358a81236a06e2398caa3106e10342f882fd0a5e1bc434a86b70e622ad241bc3c5079a0a0455a46f594ba25ec54c818d14ce2a8c0f085f10a7214d453b8a811c42385454645d587820efc0bb811915322a8c2e98ab50e361ce41e2898a853705dc08c83c1077e1c7c41b865d05362a8c5338a9903c21bd42e885d50ba62ad439c90670e6a0f1434a86c30f7e10341e08ab3077629740c683bf14ce078442a8853055e0c1c18086550ed22aa43af8e1b1c66131c7cf803d01451bd61e0865d07760a6c41b8119077e05dc52e8a99031a299c55181e11c2a348c54646799c2a477c39c8b8a8b8b15c40c68e150b26179c70d429b877e1974157829b1bd220dc08c8b77031a05dc5bc8e7117160efc1578de91f4e0a2c37a85c50d2a19e49658b869ce30efc32e82af053637a441b811916ee0634194871f19ae0e7a726c41b15890a6e14d865d0776393474789009c9b0a6c0bb865d106e1c7c1dd8e8f168607842058e4d16a60a648f04e4d83c2102c66bc3c50e710a6e0bb81190cba20dc1e083bb025e04cc73891011c9a335c14d4e719faa302241bc177106e19744e54837878220dc32e897a906f19741dd898d065220dc41c83bf1ce2195432f865b13a226a44ed81df1d070d2488089ba9ce319744cb4e658e3610a47fd84909cc7020c9454e2b82ca0e0c7ee4ccd8af63f5495a89030852166a597d207165d085e0a2857b0e464ad471584290e0e085c481437786ee3332730c4ab1ec1396625f8e538d863e2a727c201130b074c7aa4377834604ac01683768f632d8c0d081d71f9d0dde3918b630342460c06f8fdf03ae0ddc24845c180324a6a14dc5c11cfe3e9c17e8221051646d4168417782320f041dd83bf0f620a6c0bb89851c9e39640978fd51c96394c64a8c1d1cb704cc4ee4e59930a393c19783bf07760a6c725817702320f041a48e53956a2a644bd8e51831a3a22727c985077605dc1e08e4f08362972727c3bb02ee0f040978fd51c9b2974705ce0b131926163d883c105360eec1df811902ee2b14725898514aa260c57c818d1851392e38d87390bee295e0e984ce930b295c0978fd51309295e7478a5682ef0efc0bb455b878e412214dc29b0cb6156c0b2816b077e33ba2adc55b0b610bb61ff82ed236d156e391829b0bea16b42ad85851ec5373629285f499af06345ff81331531326666b883a85370eec08c8e4b25b205941df85f520de3ff47e385b1250e37c4292829b1b9a32640b2872301aa0ffc7458fce9b9b059439187391d9e0fd47de86911b9a1b5264cc3831931392e39183bf0bee33bc0b581d3250e3a32723c7230af62ac47ea8e3b029538e614592ca82ef05dc2fa4e31805a007c0a94e2f8e0e1c140b4812c9c3b040c76a4c999f9e47a417b83ff19323b3a3d8c7b11c5e38741dd83bf1c6238e4192832720c62ada71cce1d1faa04bc1a48e2e9c5747b4831814b1c5647c2718ce1d1faa04bc7478e2e8f631ec43048e311c3a3d8471783bf077610f47ea812f1d1e2c646c78b1a8f6338c470e8f6107823f545588e391c8e1ec43444e478dfe42ac2bd8fc11c77046c2d64e39885e009c31286189c6338747b085ff1c5e0efc1dd843d1faa181c097861d1d1e2c62717c3c1077e38747148a669c5710a495a4e298af61c5476f8f510b5938761df85f51c3a05de38a8edf02ee16c49438e2882ef17dc0bb81d119dd38a621984af0cba3d8a70ec3bf078204642fb81dd055e387270fc6c71f1538766f4899714ce2ddc5b58e17831a1e92705c1331675261652b898502662bba703c05b0c4e3bc23dcc4af22190a6e72f84311bb6380c8b8829b0d1a1b1c7b1430981ea0c243dc81ea9bb333542fa48d3924e04cc4694d3791820d22691cfd5025e386a677d06f03f617da66ac57b1bb2166a663c735195b1ce464cc5f5006617da64ac3cd20ee17da645c57122d913464988cad117d04661dd81191f423e047ba85830b5a17d42d8871f09a109f663d8fd48233))) (q (q (ReplayFast.packedGroup 6 0x2e9239ed05b17611c0621b87010d26112482d8bd28d272f045d685710d26372a380cb2913c62c92349c18d134110de21b873d25761c043498b9917262e543008a3d16aa262c534c3bf140d28f60c5895d22aa1a541e2867f1d0a281c1e08a688d271cf495d8693147a2d5c5cf8ba101963a245044a3d8d261cf45d280cb12f22822349c73d1c9e1a4c2248701086e1cf495d818b147a363c5ae4a3d8892363c64b905f15b51a4e349873c8e031cf495d8701163d1cf633a84398d86419221bc439175e394c21c8baf0e0a10dc5c78b95163e1cf45aa83bf1d16281a39ecb990d161a4434a828b0cfe281c1e08a692346266221bc4370e7a2e940658a0912f2393c5ab473d886e10e42b7873d089229bc738473d8d2610da380cb25147a2c8221bc4390cea1b0c72987050e0210dc6ed80e101be462439e826313092ebe3808f4f086d28f62248d228d271edc48d44398d2634443898a3d0cba10e45cc8b93172a18046b58a0712f22d544c5c3bd14d208a430f4439947a137c21c801f005e34644c58b9d16422e940658a09173e1a3434a867f16ae0ef44cd80b114d6092404e818d1939262e4c58bad175e44446c7498b931611242b88e2914df0f04699498b947a137c00f802d0e262f0c6b58a0d1bd22d6c50683bd134229bc0a980b1131535ae26f84390782417c9864d19947a137c01786871c1a032c39f4d118d26376c33a92c90c1e1b0c8c480cb1b9d1a4e68886931a32032c6b58b99140e2e547418b551d172e4c4198229077a29a26b5c0cb0d2635ac7388ba514123a0c5ab8ba11d1320cc11483bd14d53a0e81d867e9ce311247144e4f8e26383a714ce231b1e283c7c88a709c470e346f34d6b9ad628326f4d1cd0cfd35ae389868f0d2a383c5e1867f16b534ce6c78a71134604cc2ca4d239b1e2c9a68ccd110cea1a4e30786c30d2534466888d190e26383481486cb01960a9268cce530ce9344617980cb054a087410d8f109a1b029c2834d03816215a402982ac99231c6c6484d01974e44ec5e24cfb8e16328e7fe8ed699233ff48218cc698cb4b5c5d3458b9ffa08d473786150b1502ee14580ba8ae70e3c20f439d8e3215cc39a83c50d2a0e7437c867c97d7115c2cd444f87620682211c423089d2f7e0c58c969703144423d4b6d8b7a137a5b3c7090b412c6e1e38d6b1b852c667918ace962f499c6804a35946a340a589c70b07664a5a55bc68b0d220bd494b4aa785e62e0252dca1b22ed294e38d8e650b5d273e1fb8f54900713b440149af8a063e1a4cac09322c9264629492b89317027400249858e6a100a0aec5e902b90ffe06983b907fd25de6e385a092eb2fb48fe458b8e1616262c58589006125ce5868b89078e2d424b7c705154d25ae28a86df0a81249e70f879891fb448498a862891ef037c26f48b98ac21bc242fc25b0511203e1549227079120366e0868c8fab14ac92e47b181163b820aec50f01ee057477747a183ae3eba3a0cb9517be111c5f546ed819a037c2b546cd8c2a185c48146a58b0616b22eac8bd026623722a9cdfd1de50f2601b80ef00e10ea604682d51cd90d6e086856a862b1a943d0429b8dda1f5493841df8a0e441428141b9a57a1c147e841198c2e087a065c3bb0372077c065898d0652046474141778d6e1cd208cc1df019605dc4e5829b13ae04644e281b9078216342b88315025e13441ad89d10c0226bc1d489a9248a260a1adc1df0776032c4c681b906b60dde1108e7e86b7077c06581770232272c4e2835b087a43ec335915e86b7077c065858d07820c542688119138a15c40dc83bb131a0ca414d89d7055a18a44ec87051c463f1c4c1431583be032c0dc83bb042f3a3c4c640cb82ee077c0dc83bb01962d0c8c587a31811032e08c81df042e06e41dd8b410652458c065421783be0a6c1dd8217031a2d2c0658571037204cc2ea81e102ee0efc8198595120216d421e8b2d0cd62d1c3008449166619c45a8874116a60ea40db8ac501320e0c2858e630aa6393a10bc1b90196273c2ea40cb8baa078408c81df0776085c5ff8b3b031a0eec08c81df12620efc2ea8b3b06ee0e0c3d8816506b605dc157920d0816343467d8c1d07960f244c28201020603f4085815f01ca0c546328ca31a361dec68c803501950dde64b8aec842f06e43d183bb03be24041dd81df10c6217c2bd85d503720f047ea859b06ee0c9c56282170cb30f1470843779a6606e20efc5d5037205dc08c83c107760efc71486590d9a077c68381ff029e341c33981e1101a203c09988b911f2239c0c68376917315c42da8592901f341c82f88e8901b0c9c8b1855b11f5077e32c83c11c5217540dc86731a0e22d4459880d101e19bc45e866903be22ea366c1190d9a341c45b46cd878238a408c86cd1163341c49346cd823219cc6838917078238a4683814f037204cc32c85d503c20efc0bb81ff0b6a338232cc17707760f0432c81b88cf319a460f46599c521964333cd0711f9196632c8d07117119668c58d07125117560dc817707820eec1df85d5162e26545bc8e2923162da22eac119077e06e41e085d516ee264c7148b670cb22dc468885b5083119662ea8119077e19a45bb45d5877e19e43668b890cca19e41df8b7f077e19e43668b890782175433382af1bd206345b5829b077e2e0c300857b03720abc6f483291f4e) (ReplayFast.packedGroup 6 0x32545b0497f83ee26e22b9c1f70ae516ae2d885ab091a213a48bcbb507aa3c5c0c5911491f30cbc8b146c58d8a1b1c071448191f22b1c47c8481162123e659783c7240e2b8247ad0290555239e0f0866c916739fc59645cd887a0e7e0978fda8643036c0db418f873e42940c7839f077a2f1453b83b7077e2cb419091012539164e9538736873f0e7c68388b2873f22cc2c98de7123617341c283bb11ce0e7c46748b38b262f142e68a77187a0eec19045cd8772164e2e68d070b2517362e689048d1315ec43e45cd8b26379c1ca85931bce0e1448b85930e26063c32e88b311f215f47f4889b11ea477408e8e950b9a1a22459c987116625fa48bce230b2523e647c88e7192e063448b49998d7a16722c9c18f1242164c817899892f325e439a499da55e23d24cdc18d1b9522ce46783c70652102c1a488b3034e3a124cccb61177a26a47088b2d16c20f1c56f4995819e37924c7c0d101be07ea190c32114ed21c60ec85b28b270da40c74321845228420c7c18f076e0c8229bc9ad0c95134e18d887087e707e42fe4321864219bc1f98ba6889b03fc05743f38b262d84190866f07e6063c29b84d3089a29f44d489d5077647da4bbcffd12ed262e7fe89948b133ff42c4496f9ffa25ba4bccffd195925d67fe89748d9b3ff436649659ffa296a4aecffd1999240e7fe890280673ff4019486b9ffa21aa46dcffd11b50c467fe83108d5f3ff4357435d9ffa0d724accffd1f2521f67fe8fba84ab3ff412a464b9ffa192a43bcffd1cbd21d67fe927690e73ff47e048719ffa3b22437cffd24f921967fe9246909b3ff472e47a79ffa32da3b3cffd23f11cf67fe90548e033ff48f845439ffa150a37dcffd1cdd0d067fe834089c73ff427146c39ffa1d9a35fcffd1f2d08ee7fe823a81c73ff407140319ffa00c235ecffd1b8d134e29b83f3031e2ef453b86bd135231940f090cf22ae14bc0c5841b09a51af66808c650b2d0fce1f985938cde0c821f9c321031e24844408ffd07e5141613c86f087e73d5476783f30d7e1584967432186422e9c3db8914864314dc1908d070d79134e0db80990b2e164c819843d0ade47042828ad709b6134c26b8f6c8d7b22cc467813308361a4e82f88e68a6f0ee40c744c98cba2472225cffd0e26331a21fc61517e50c865b08321031e2f5c5de89a903c243ac1f8c3bb14210c867fe871b1d9e0c844328cac86433ff4190818f1eaa0fcc1f883c51102415483c437d86720fbc71543219d9e17d429387a683930784698418f991a063a0c8cffd0e321924951418f831e19bc0c8418f9ffa063c0c881c906fa10fc5908877173e28244d6864b0ab20c8437886950d6e4c0c5d1443f9ffa0df40e4818f032210fc22591f7165a26b429b915f176a22040c6864b0ab20c8437886b709922f4a29bcffd089626b45d5887d133e192c0c6855906421bc435b8bbb099334241de832914f9112e7fe8cdb249510fe0e4837d08960ef45e28a11087e29da225cb23130e322c1de8a5886fb0efc0e4cba70322063c596837d039235ec2258bb4839307245da444da2ba2ee2225c9ad0e3629cc4d4818d0e6a1af464b91eb15bd07262b88b6113522ef40c690cf21f614bc21e85c703923e7a1d0c60f24790df60c79197032306446f3819107220df21cfc96d11850df60c8837d173a2c845d283a114d6266c194818d16fa0e7a1d0c3c1141225e45ab437d8322063c225837d074229b48c5899c87430df41d08a75134e04cc20d891f070e2b721d0c37d0742113468388b2874313a4264818d0ae21ed47cd895d22aa1a541e286e10dc63a141d082d514be21340ae840a8993417c4bf437d878213245d98b5914160df456b83c720091326264853716be0df456e83c72092269a29bc537089a25644bc898e8a6f14dc0c68f9b097e25748aa8695078a1b841cf852f0df23ecc30e453786fa25fa264cbc316b625e4506444d831a2df478b444b96562c442258a59089a04cc4c3444d88362ae41c28de688970f044bc89f6832306445e28b2d077a29dc1df8a11087f08a4632929c886f01548404191974e06445da41c9813212fc2824191831e06445968bc517ae2f4c687822116c210dc0e48ade886f0cbc1e3902b05a3032c5084191976a063c5e28b2d03220b445e686c305250b465968191106608845eb8b6103930724149c71d0e69072634a867f0dc21b8c508852f05fa07244d48099078206347db8a76832306441498b611b860a2c9648bcc852710e456d41918ae2180456f832f1db5063e0c8866f031d06460c88b9a8523131c7194191974e063c32d8bc50892363c5e6418f886e064421f8b8f163e2e5c0c78b550cba2e5c5ca8b9317324424534418f971a19745cc8b9310e221bc5ca86971b1e1fec884883319a228ec37086e308821134503822109920a2c14982fd01f20b440c780991c2a0574148443f886e10fc2258b9d22221cf2225c43f0322112c4f18ba5098e38cc34b865d1741112e21f843703222e8c4b28d8f0cba2f2221fc437087e1a4c5cf443f96522c944f18b20832306445cd4291836626620c8c4370e022e74590887517462e944398b9f098e262c5d0871903222d5c7ce828f077e28220c8c4c720b63e74719843f08960a4c14886950d3614dc0c78dcb0df635d41cf418f831e064472245378a6e0c1c373498b99a2)) (q (ReplayFast.packedGroup 6 0x3ae2764cb471606312c1978ec89dc33b646b8c8332012314a64ec27f0929287e23685631b7a36746b88c9d1db2287c76dc443088e2fc276cc445088e2f8a76bcd0518953b265a3902b147d20a64148a249d8b36f46b54ec3855a1e9c55b4c9986f632625c2c951170a252a760c94f12022544464884112a93afe31b8de10512197c1324da59066252a6b3c01507f607fc6b34d8d81ba033475546bd8e0a4bf435e4d6790de34a2696c94103c2244268fcd2d1a9233046b38d811a3e3b0a40ccccb103120a660c902b16752086368881fa41e0c546c6481b966e12766d48c75093a369240cc819104220a440d89a7103d2e5e3818b969d772404479832f002a2324480902b129d3a2e067826486670ccc3b382751d152c5e2489089109e038452d4ac7962e34b45634eb9a3f61a2a472cd2d162e2392759c0dd019a0c8a757cc750932369269ec0dd019a0a9469e868d04ca3df41444eab86464b7a31ec63d0d19049606e80df054a0c8c346812505113a966e782889d47343c4198c529d3b1b2439d4e978e363d3a746c767235d3a2e3838e5f0ecd3a2660883150dc53a1e1528ae49d0713742e44e79961a276c61b904916a121c6381870910e139c697e89749cdf18546668df50db1397e26c86909cbb112460d4e239c463142608ca4b18b22d445868d0518b910ce21985ae96572cac6084a3d9ec210b451e4e539ec20504854842d2115393e147898c9c8b0e8c6e54e299492328a711c9d1185a2d1c7288b028c8319041444d099a122c2a70ace15117619d270ccef50b65385612086749c1346f469e884e894710a470044959c12125424c84a31b4538266ce8c6f093a366a6f2cecf0a4e2e4a6e5c60f19712e462758b90997332e44f180309b8f213c8448fcc9af7421c3cc4d75805a11ca635cc6b148d35ae5eb8b9b0a6a2ef269fc0d103bd1256638849518e534ce31e82889a4749fc26f4d0998b627645a78e5118692f466848c6697972f2c5e84cbda6be3acc0738cbc9a330ab43d38f309a2336f45fc8c1b23a63112684cd57093a356a572c00d0d192b8e5718ae4999b1a3434780971945331e02c8b28996f01642394cad9a7632c415a8d4c993b30642218bf686c700b400f814c846701dc1b1823298d7289482e8a3e9797447c5e54bd981de07aa59bcb3718da126c6354b37893e432250fcb37051e287a5e5cbcb17b132561478a24991714c45fc4c7d81c239e25eac4470fe92f465e88bd498cb21cc2bcc70120c508e6870930708ca34fc513805312ee08e405480d10202139c2bc4c29985231f47474bef9d0e41c40544bed85f21cda5efc359028605648408c9e97934c1c8708fd1027e05144394bc784823fbc5e04245a1c2119411c824512ed2e3e1dc8b8e97830e2c7f14bbb866e0cd4314845908d200c25dcc3110de1119e983823908ce4af25d4c4651fc908ee98381b9257a119411d85a28c0f181c4f74ba388b61d9a588c02d13c529b6536814c8bab175449749b592f2035c5c9490b831e2ea21dad095076922be4da88ae91773f449838b1121c121be45d91ab12150e061c0886e92f31c6c4bc496b81f225aa031c51300c52b6e07b8ba283d303dc0f4478b95b61e2a0a8c59902a1113e0eb844e976715542854bb18e363fea5d7c18f178d2a9e1d68aa68a5b15fc7af427b8a5a09ea5d6c061242d06560e38194882b070420a426d86fe09b25d5c0f52685003e0e0800e80c707040314ba38a223cf20f4c1c103d12e7e2998dc4973b0144513468982921a22326c71f0e0e19343b34b318e1610b42cc924c8b031c242c0857f0df60d62571c44715c5224e22384451661221e044888687ff03541ff464d891a193243ed0430b0621f2390c3310e420de4131837302d2224c37d4b999c0616ca129c7091ebe094a5cbc48d16f9094e19a8a0d04a61d9a52bca570e712e561c58fd8847705042bf823a882f3d5420b85fa8abb07dc0c441918aba06425c9cf551f6a3b3a2afc94911da0f3c485454b8a96157c2bd8b9293fb1c1438386ff025a076439c480f8b7e203a489c91313f92e4e7aa871b1eae16b25c7c5831f4217247c091bd0b612df638485a896bf07642d84201830a07441004b5980ae00c25aac43d23a12ac6303871f0af62ac47b0845b12c9240e4818fd4965f053c00248659eaa41cc4324b2b88862fba594d1dd02992c96018887317d92c8e1fa86c121092c8617a900c963f16242e44237848608dc018415182420542588c60b0c1a2832570c98f0bf12b7620e85f895b715ec82c4ad78c1247b2560c72324692ae60f091be94eb303470c45478ab2151c0714a6f81a2037c1004a6d9c124772535ce0923d929a65608fde94b7087434741db82d6076a1f6c04b0b410fae1f583ed01c528360a48a0c94b3119c2ce859b08ae240a233c57f0d7a240c23385a28bb7140c2ed8506947b2ac42388f60834704740d14a0d828200c2505c1f906fe282618d841e87bb0f741bf896884a308fc1284a078e0225d24fbc3051d2d278e2c2887c934314d46b649178c1e27ba47cc18f17b62b7c596898713422ef447c8917134f0f5470948f995be2cb44c389a9077a29dc47c8ba6934326a4596818f17b62684728827d176926864d48ba7077a45ac53b4987930e2ef40c78bdb16c22cb456f83d50e1e026c5da8bdf1f41261e0c78bdb165a) (q (ReplayFast.packedGroup 6 0x210213dc987002a183c1d186770c560fec0928d630e9e200415282f504f509864c380150c1e0e8c1fd843d024a1d3c00a83fb04c209ee307868d054a18dc65588be84c309ec8c7425d87720f04307823106b21c243818ab70caa094c1de807b0cba0e8c33b83fb08da0984907863d04ba0ee44c3920f07f918f6307849d9b9e18f21fec46d07720f0430787090e062adc1fd83b925b23dec7d08ddb0e8246344ac8b2b0d2a413a130c46d130e0fec76c80151b09097619b83350c56358c12e801f04c20a9406780e10ace27d426f42619a8a35bc400932b089a35f212ecd63066a18ac058864d05ba2002118c65504a60ef41dc807b0c1e0e8c1e0889304ea32dc118813d028600c4568825d1a820a243a7850b25b21cf2118c60f07fa08c41308dcf1a821272118c3fd1ad608c2449c3bd0772197432a8253241e0fec23688931b09200667f88011add224e1dc83bd0cba195476c89868e831114449844715c626ac5f28e5117b9094e1298fd48c23183c70f900d0d21094e1de865d0c2108c66a083fd051101ee76f83c100f6090411883b9077a08844c3825316f6188c6878bae84a701ec11a8253149208fc1ab89988c272d1c1478a3e89174024764448188e61bfc13a423180f608c41208d2884a701ec120825306ae08d411f83511a520f041dc82ab077a0fec32e8987241e287c64c897708e23a544f14253878201ec1208563047e08d41ab8221077a0ee41fd823104a6184c240848b193a2b543a0890a8c271af42d0425388e23a543d38615174108c61a8823f046a391203dc613149208c41ac8707177601ec1188359064a184c524825311ca1c0c392867491cb0ee41de83c10cba19544c38b7b241e20a431ad05d18fe2f5203dc23106b20cd4383861314920f041dc83bd066601ec31a86ed99763a1c346921d1d4918d61e08613149208c41ac833300f6094c1dc8707066a0ef432e863480f71d3c027807b1cdd18d690783fb122e06244ca82a51bc61276699868c824b136c26a805d014e49b4092849501c60d6e90e864085f348746a042318dda0d4c30983c107720ef471482310cd21c54683863506c6191417c86190e162ca42c18b9c85f30ff41b192370c8a0be41ad43fd8e9e493c285435b9b1a386217cca490e0a0d747438051019e39ba118c6ed077a0ee41e0823104670c54608920f1a0a0ff43718b8b060a2932118ce290dda0d4c3098a49077a0ee41fd83c11d56186c30482ad08d2116490788e5027a00c410282f9043e0a7c118823323ee27bc1fd8ed70512378c1ad8a2f177908ce1de83451a9208cc63a91171bfe0a145634233807208ca118c613149238a41dc83c10dda122c75582ad08d211641de920f11ca04f4018860905f2186c27483fb046247dc24e89ef8e9e27ba24eced705120d6c59b4231840a352424e874f050a33041188d80893b127476b835b05110be66e082f891cb18241fd81ff14e619140a68e871902046c90e88e49d571bb433a4e298dda184c45d8d2885f338a466682f915c939be940850a8ddb0ef41dc865d0caa261c1a9861314920fec1e0871f0c2218d490786ed16f6362c09e814313c621f40188a2704ba1d3c7ac82889b1729cc5ea89308ddb1c7c32a8635077a245c0a18e4515a209746a082890e9e01fc28585090dda21da6a0cf5906460434285491794e6362a308c353122e18424f7c2851a8125668dd89591b3a126c6cd4959892e12846d1468599461a1404a8ccc8c273b7c1de83b907f60f0430983590e121c0c4f788f5241e256432a89870b3a287e50f8c109b5b19541568c811d863a1c0278d6ba43a0a224f7c3b90782184c1ac87030e1227bc24585a893df0ee41e0861306b21c1c3818709156e12fc2b183bd07f619544c3920f0b3a11b476c8d9d1b7a05e44ed91d117f1184e1de83b907f639bc907861312b3158c36883151b5a35ac6de8b8918ba464c5864613877a0ee4907856307f60f0432a89870c2211b46088ed91b7a3672308c35307820ee44f781490282184c4ac86111bea035436b4e6f87720f047558e6f0cea1824156805908de2a942158ba08917213c58b843509161e62737ce6f0ac60ef41dc83fb028e36246b58dbd12a13b5e07080d115ca0c8c10a82889d5739bc1a983bd07720fec32a89171db539be1dc83bd241d35a66b48b329cbf3b646c24b85970a23cc4aa83cf122134a676f867499ff35bc6a282b5197d32ee5ad82ef1d560be41444c69a49e17f2420cc691a5233fc7958cba8daf1b5c04a83fb1152211c43188ad1156483c4204d6996ca2b9c50c90d517ed34165a58a4518a6315c6828b06992b111c5df4bc39b1e416c6294bbf9832325459d4baf888e30625d2c24105592dee5a38c5116063b5c51f4b458c2a09d613a8e5e95fb2d145bd83c715f92e863cc80e11d0d2d6e06780d10db11a163688ca30d0a03547374b578c2a3ae2177c2ef06452b6603f81f5030d2b565df8bc3175e2b648688b5a8e83188c41984490e81242e5d08ba512162d5c8688ad48e9b302460d853517c512064f48ac909021bd4489422f807201dc3a9874d045e406c1048d691b8235ca76dc46d130e158c7778ed99db23b6c6094eef9a223672764d20f1d913bb65a38c4f16fe31448eb8c48967b188c419911a95932cf456483cd079e2aea64bcc9717fe06344dd4ee78dfe) (ReplayFast.packedGroup 6 0x19944c383c1045e0aac0578495211248dc378844d00b902be2aa8561015e0172117cb1702d908564898ac90dea27a20f7cf61001a0ef41dc86710cde04920acc65b00190496907807b87f6245a02ec8c9128e24942228cfe801b0ef41dc83fb07820d1402e849302b2085404181250ce600340c481851f0201ec3688315241e31dc67a8d21006e045403b87530eea04dc0d58437198501ee1dc805d042a020c0068185024a05641e081ef046a08fc0b082ce801b017410a823325a219cc0418125077a056424983b907f60f041a2835306ae016409e80a9001a1b4418a920f18ee352c661822f056a0adc6b9921f1b0500361ad82ef1dae1e6403d800d04f908ce02e8215010604941de815907720f04339823306660d5c11a823f25ee0b3a199c3bd07720f04092805d042a020c339823302b207bc1a98059027a483c1fd835b05de3b5c3cc84b5001a1a346e7829f051237845178afb16f2310462290d1188d0b3e43a82ef1741085676f8125077a2e120f7c15900ba12e419941599dbe04940ac86d1077a0ee41fd881e82b30ee402e866b042a04941d1835703de0ff40ac82cf193d0ff611085f5095e0ff47d08f810b610ff659e8e228747049410a805d07460ff419943a3842a01741d183fd897617d21d1c353024a085402e83c107720ef47b08c7b074604f40a18bdf06b600bc30b8ed709121e621d1c6451d7e1bb42fe87050dfe12bc2d44215877a0ee41fd8125104208541d1827f00ba0d6438184b316f90e8e0928215066608fc11a805d07820ee41de83a3172a06141bd899502c2328c74343a3877a0ee402e866b024a085419982211b4a359a199c3c107720ef419941ef83de168411a823f0d79085602e82151ec20e8688b84b30b6108561de83b9078204941ab8215003a050c3768d8d0e0a1bfc77a85ac842b3d841ab8353024a01741e083b9077a0e8409e835b0c2e3b5c3cc8215199a094c6e7829f25720a246f1870b204a061c2d384bc874319140a686ed023637c21adc6850dd90bbe30b8684824b197c02e407ba43a0c8a02ecedf05de0ef41dc812500ba0f044c3824100f62f4c5e58bcd142240d459642ef9dbe0bba199c3590e0e0cd437642ef877a0ee4092805d0782261c12082ad17962d84508867f17ad0496092824100ba34a20b6c2ef02da3aba17ccf33090211b2092cedf02490bbe6cd8c6f093e367a13ec80d051109ee6cd8da11a8a32fc68e8d631a5e01942bb42538d1a373c17c8288842b1a0c0068cba824b01741de83b907f6049403d882081b311ac5d1407b87820ee4129860900f60d643848703066a0cdc6d6407b84a6182402e807b07820ee41de80d91f9a3cc43cc8b5b05de373c29382610511036602c835304a6036402e807b07820ee41de842b08de13ec10a82619bfe17f210ac60904c200343468215053e0a246f085fc801b2b0c0068259043d09863048c811ad63a1a129c05d0ce9036602e807b07820ee41de80d90cea4bf4232846b08b61d9c1ac8231141a3b5c13e8d7a824b01741de83b907f60f0412981250da20c549078da10cea18a4520860b055635cc5df91ff088609846d3923717ea2d945fc90d115cd098624b8db084a701741de83b9078207bc0a48141024a094c33a88730c51049602e8ba50ce901761dc83bd0cba017432a898680bb0ef4092865d07820ee402e8221048208fc13d833304c210f42398b4909163422130c3bd07720f0432e812500ba0884120827b066608fc130807486673b643118ec884c301741de83b9078219740928221048209ec25f826106a21c7c83f8c8284c334247118261192a3e7213dc05d06ae3f52130d20f0c46312c627867b18a1094e06a80d70dad017603d865d0772049432a825300ba10f4130827b06b21c242e48d0920b6388a13dc35300b232dc0148b1084c328842158cb708e60d6400d87090e0627d4544425d885628844fa91a11731017632a865d04a60ef41dc8125241e0f0402e825d06b21c2419285c90665097602e807b0cba094c1de83b9024a483c1fd825d1bfe17da12ec3530caa19741e083b904c209740a1806d0a12397a12ec6550c8a0aac13d80510a123b6412e427b8c8a0aac0a681210c663b02130c6550a06125476c86411eb2487c12eccff18d5017632a865d04a60ef41dc8125241e0f0404b805d0e9e09741ac832504c2148c083856704f601f43b384d7066509ee02e83bd07720f0432e81250caa094c3a7825d06b20c9413081070a461c2438188f5010a007c273920f07f63e847bd923f1d81098690783fb0a163b648de8d9b1b3a3b24414849b17a9097602e807b024a0d4c0258dff0bfa493c291813d04f5017604b807b0cba0ef41dc8125241e0fec12e8359066e0984975805d172e1d9a199cd091c4641744144261892a27d4701425d84a60ef403d865d0772049490783fb07820d4c12e852304c204f40a1827b8e3e21f48c042618a460d8c63d84e684bb12548de86411eb2142a118c14703eb37fc63441ef96ce0d62092c3a3024a08d411f83511b9505b6252849718e1049632a83bd077201ec32e89870c1e0e8c1fd83c104620d643848703066a0cdc55b825d0666135426d8b6302da01f49078125048e17e40f781f50d8a038c1ad83a082db183c130849d002a183c2f183fb04f6229c02782891d6648746f0816d1956)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbb41b940a78e460cc459189ad139e3234535918101c60c442a385070a061d3c053845700621bec42f463d9fa629ac37d45db8e460cc459189ad139e32348c086710bb6151c00c84728c6f04f41ff433382920504199431f8dde0a22118c31f04610bb60b582ec8b6715ec3858f610bfe3f0a21ac7230ce228f21ffc72306620ef4128824f02ca0ffc4ba835d006210d42d94633a0c2471c7ba458187fe162424445779d9e1ba42fa455184d2137611f823506620ef43918e7106e60dbc30a816907fe1bea245c331077a093c10381650916097c09e8587025a0ee48cf44bd8e460cc41dc8fd30c8a10dc1a884dd0dd2191439184bd012e1a0c4ba8cc713a5137612f868d0d1e3adc2ac855110ee060426bc16b217d12f6283850300a219c4799449d94d20bb224ac68f08fe3ada21bc33106e63a8421b429f9fa605040a48ca306620ee41de857d1d06283412d821f053e12241ba44738052025c064923b03be15442394275994609d4018448b84a20cc41de824f040e0ffc12d8ca312e90d466e7873f1af20d441b64489a33e172a13dc27b25f9120601884dd0d5d05de35b848102ee1bc437f8d7924d112060bb847f1dcd115630c9062889b05040a4833105de418a034c57b0b3a05040a48331077a0ee4831859b05de10bc30c825b00d219d425c8288886f0cc41b783bd1fa60ee474c835a87fb33bc2fb816b25dd01a6759921f1d3201a410f43f58e3a0fd412f836e87470484560435b86e60d4688b828886670b3c30c80310e16166491d42f99c4219d2167c45720fe01d215acca320c509f6300863084f71c1491c42018772323400ac0150cca0ef400683b904020e349074201878200341c5838d077209ec00a890111e6251c464865b0402252a13dc3bd001a0e344cb8b7f07722c745c58ad3002a196c5c18e5116ee0cbc3878d150ade41a212ecafd157e2b32119cc4b17e231246288a65185908c68f988b8845f2f4c5cd84c7176908765c391091409085651f867f16fd080658d883283df2e0c3c08b6482db027415d416188aa28320acc84f1e021a2a070cfd508d9005600683bd071a0e2c1dc83c1002a0382092c94f12a21a644aa40e1919225448028910815f34b445f407d90de102c5bf405d9a223b646d9400d801a19c402e407b810608047ec405d801a19941dc83bd07f60f04006805d00fa4b648cb807b0cde483c0ac80af0e9e11b44c3827f050a03845c78ed9197e35146be82b713e629344fd89671ca228ca070c18101c20d6438487030b5103860b885b0815f261c36e846d03de05b40c08dcd227e3b640178029197e31bc15583111e4e039c6b78d7d0eb20b541598e6880fb0174683807b001a0f041dc83bd0cca261c907807d16f60564092407d877a0ee41e0800d00f60384332920f130e02bc02e83fb0cb6060403e8235047e0d4417c923b193a01b428484d9006209fc0b0858723ea04b44ca884c80fb0ef41ac87090e061c1c19a833704ea4bf455b803109aa01f469e8311051237048ba826481c300343328159077a0ee41e0807b241e261c10a807b077a0ee44c3815900ba03846ff817107821d3c0068357241e050c1a980af09d20fec0c082f91e7e068c4ac8273050a1ba468f827b150e125c51a40e1801a19940ac83bd07720f04006807b241e01740a1835307f6261c070821596f6049653f86f51a0903860c082f902d902be1de807b001a0ee41fd83c1042a19942368987241e02bc3a7815904fe0d64384870301c223d40928ed90461038610a800d00ba02bc13f8359066e056403f807d07720f0433283bd00f6261c907846d07f60382057c3b90782003410a8665077a01ec4c3920f08da01741fd80af0cb606240c2816d14de265453a8ecd03021b6c378421580f60ef402e800d07720fec1e0813d028619942368987045e01fc32d920f042a03860c089590aca035c07085230d720874357423199fe47da117c159078201ec1de800d07720fec2368987241e05b40c082159d923b645e14181909e2c5c0178b56824b3b245ea8a7e815f0e4c1bd818080f7201402ec00d0ce20034337822f001a199409280af078201ec2aa805d0e9e013c988850680bb003402e8665024a01ec2aa8cdb077a0ee41e08159045e02bc4dc8637131e10dc283842b08e6007400d823f04ca0d6414487090e061c1c1888d3d04b901ee1de83b902b208bc0068665130e085403d422f80ba3f52092c00d0ce20174057800d0cca11b42e085810b3902be0068671001a199433780af02b200341de83b907f6261c0928215045e1554956884f12b108be4c3821507f6397a0f7c44d224e02c43788495003e4222057c5a300bb0034338800d0cde0174006866503ea07bc118800d02b2017433281ef06a60f041dc83bd130e016421e83fb015e08bc0178f150aaa2fbc97c881a845f050402c843d0f4e1e2c77a8e530dfe3ae44a7905b128d07be02e81ef03eb0d8c65b41ef80ba01640ac81ef010a03340688ef51eba16c20f7c3bd07720f040ac805d087a0d5c00681ef1e2a07d437486ef09f60a247d58dc104321a345e18e2283eb10f44c380af03ea213c69f8f5c83eb0fec40d41ef9032050402c8a0d0f4e2d5c75d40af9226363c4f4405d801a19c4006866f03de07d41de83b9001a19944c381ef1ec219141b1815907f608541de83b906ae) (ReplayFast.packedGroup 6 0x19c4034436780fa3b7c1b3807d016200341e083310dfe0dec21a8674863f2d2c4eb8e1b18610bb600682ed249e0c7a1bdc57b06f6482a1b3c07d0162003439183c106620d9c51e434f97f62f6c8a28c56843b088410082159db23402100cd71046505de77688010ded03666918eb881a7096c12f8e8681630f0464680b10ce202c462f866f0dfe034c03e83310402199409783bd042a1d340c781770b0e47a4128825b12ea17fc06c42018162317c33782010cca1d3403e80d31fa608843388ee1031d0856058866f18be1bfc4bc42018162317c33786ff0cca26b403e83bd06d23f540a392bf03fe034c19883f5139e0c440718201031e152c040810e8403034c19890630bfe0ef41b48fd5016219bc62f812f0cca1d3406c8177970645145b240d9a0a62fa44d88b3319b22f9a069c3bd016219bc62f86650e9a0d3c338818e816301f46f380b104020ef438d807d01a60364406873b044205dc1988a6b1fa604bc2c391e904a2059412d803106ba10ca0bbc0b101b20ef40698783043a1a0c6b48449191a363c40c40d98cd619d4058820100fa0ef412080d906623f4c646812f0dfe161c8f48251027a096c59240d9991a05dc12083bd040202c4069807d0dfe03640a1813d10e610fc31485850ac6085406c812f0e3610a440d85af02e20a1c59b873e887f0904237862882ef0ef410080d3042a32340bb4215932e2d945bc8b6b19262d820bbc07d04820d6438383bd01620cd40bb82850c522d8c19b87090402034c5298ed3042a0a1c8fb873f060a36f437341778e36363426740d381620ef438d8c8d01a619ac3a6821d1faa051c0bb83310b65034e0588c8d0dfe080403e80d30662418c2ff837b0e9a063c8298bf917d22fd441b8bf686f70904305860d141a3f4a069c201191a02c41de807d01a61bc43a640d38dfe15ec1de824101a6051c06cc12f0b0d034e1ac80d90b4102c6100807d077a02c41988367087e193433980d3090a19040a1813d23d2398c12d837b0061190605883670c9a19cc10080d3090a04bc1de8586890b0cc421f807d07ea1c6c7e98235047e0b146468e970dea137c39d86911c5e00c2069c64d0ce602c4198843f100a418c7ea8617104e2832058c3bd090a1934339807d0c820804646842d016220646c78811239a034a33dc3bd02ee2442326c07d090a19046f386748c831c6c120866b0c122e943268640890b1c6c03e88050af619ec6f386751faa05040a485a9104e328c2428e8c8cf718245d292f30cf508061de881f04022e4c6f28bb1232a2b8240fc07d1dbe207c1b38369139e3a5c7aa8ecf05f61cec83780e2903f3d5497f8978903710f42cb8c19182e2efc51d8c1a90332d2c4eb8c310ab62c1a408ce5d17f11bde31086f70c02165460b480d8f0635c4400c83326351e0e6258c4f1892184c51d474d97e2312c5a389d1185a184c0c68a9e8e832dfc6258b471606435451f46138c26312a39fcbcd14222c045e9473b911622944428781113d1bfe454883b10c6211c442885d112105de0bb89508de30d3c0c746ed944a2f8c04e89ba8d072bb460c8a2521aa2cea132c2650f062fb22c3c9111192249445f88e7128110b62c38b7e86ab00c497f859280fb0d5403e434f9ad2414c8a2860318a508765c48b7f043a2e0a155c951119224444928b9f124101f6155807d071a0ef41bc80150cca19c40c7838b069e29cc376434f86f200541dc871b077a295c341407d86f20054155807d0cca19c41a7842c8ddb24444a088bf15722492216c57b0e3646bc2d08f15085a1862341d1b30bf1161e61689d1168e156c58142f3928222fc3768e1085570ee403e8379002a0ef410042158ad22a9465382ab195e259a100cb931eaa037c77e407d878201f20f7cb7716d617145bc41778dda401446440d38dc219fc0bc40b196fe07bc5b5407d84e20e2c1c68379077a0ee41aa807d0192034c1c992ff1076218c42c81fb102101f61aa83b906f200541c5838d077a01f4646801f003a05dc10087350d2a02c43048fd512f2254437081790e9a085433f81ee850f25cc73c42018dfe02c475a868d05e61cea058c01f003a1b2c36482a509be1a4203ec379002a317c03e8379040101f63788379002a1cd41bc801507721bc437a838d01620d541a7828705060e2c1de86950d961b2403e843f09be161c55b873f12f2038c0ff8951209e043a2c3c587025b3a0439c407d86f2005436483b90de21bd41aa834f087e137c03e86910e0a04b4651407d86f200543658695071a0ee437880b1069e09c41c583bd252e15bc2bd8683078a1d044bc807d129624044798711065e34523a0cba50cd63d92341c6f512a21a0c464473f93fa328a37ac1a103ae1ce2378c3790e360052179c73f05e60fe401788f68ddb24041e388f28d0719fc5b2899715a62c745bb809d0d051b6e513805100da02a428180d123211b5e12083791fa604f4103825b1bea2e4a35ec70515810d9e12083791fa62e9402c866b07720d9c0a3813d154a0d4468c4367866209041bc8fd3174a19ac3048b310e3a016433292f3077a494414f845b141a35ec06880851dad00e601c83668d07063464d467b81b228da326c0590c124bcc5528e0506ba3b0a320c71b06b21c246468ab71d2e421a1b9ce9d09bd0c7e01886fb04b60c7a176c72306620ef4018825b06de)) (q (ReplayFast.packedGroup 6 0xef438f837904c625840b482070caa0f043908689086e1c7c131835b12c205ac1fa86490cbe196c07181f51bc204346a085f900b901a61de800d002a0cc41bc826312c205ac10383c11fa608d411f87211c8a032441d884710c622a40fd8cd2802b005464683c1077a003403e8069014e03640a3809b085a04f432f80b081b3005421c800c814f01a41c580a6816318d447c40a78782005400683bd1d9e3d5477e92ff03b2075c053800d06b208d411f80b080d301f41de8068816325bc65c40a78c7621c203ec07d0029026e32a800d801a0e3476f400d8772003203dc583235d0036006807b002a0f0419880a7013602c433280d9046a08fc535847303b5036600a872306620de40068fd3086e096c319814314da0d8c0a640b180f60054391809b014e0de41e0800d091605842a884bc8137029c03d8fd5013605240a0800d100a0054391823b07823884198837906660b3c01382ec81373f540a48141001a01ec00a80a7077a0cc41bc82b50402336c45688a510c621b444888990e1a0f3404d40a7877a01ec05380b1044209047518eec8163043c06c807b002a1c8c0538379001a10dc12d814306c602c45368177029b01645ce40b180f6043c00a837901b21c8c21b825b04be050c1e080a706620ef400680b10b0608720a1c637002902c61b180b100b208ca087c07b014e0c5400a833106f20f040068fd3046a090411f8a6b03b6211c44f88ab1b5622a206cc00d1c423852053c07b002a0f040068379014e1c8c245844d01b2034c12f81610162006402c80510a1619d425784d70a8502c61d1814c814f0054391833106f23f4c0878235047e39c438286851c5e06840b39313246101ee1e0800d00f602c40a1833107ea05544e789ad0346029c2ed866500f5029e006833107ea273c4d681a30e3a418c0a48357059e22ec30c8027014d068e35b8f4b0a8e2ee20aac0b102860cc41fa800d00f63f4c3328235047e273c0aa8a6b03b600a422a847282ab1adc7a585470a09050e03d83bd18be050c33286710e8204f40c784471785050e03d89ad0e3600342bd8fd502920d4c167913f0b5104f659d8aed16d62efc6e1407b878202c40068155100a01ec1989147040e094412d8dcf028604bc09e81a303a6076c41d888b10c622442e2889883b725d40188275238e10bc03a41d3936a208c4bc41a3840e096c12883310482346436b860b17e5050e10382691fa501ee64683bd02aa00344028e4b016201ec0d1812f0286076c1108287043207bc40c842d1b1e10f40e989f312ce156c51941ef83de265a10cc3bd163a2d2c5a389fb0c02187421e81d2834704f40a1812f100a0ef4725866b06a609041de930110e618a48d7843d0ade068c2ca8aed192e2daa0d1cb3b16863fcc596407b82aa0ef472580b1034601ec1108c8d03b501ee38d83bd06b20cd4132867500f6020c7ec81090511076e0ed911316fd076e40c81db106627420edc81910662d1c581855b1859068e006824117822f1c38487030e0e0cd419b845908d23b0c1aa41558162003433d823102aa068c3b58b49208605dc31e41a38462068c11082188347055411880b10cf60cc438e83bd001a3f4c0d1836307fa252c4a38d8f087a48ec12781db173a29b20edc1ff07ea3a5c0ed846104a5076e07183f703b5094e322871d06ba38ec0a6424f9b16063a0aac155046319ec38e80b1001a090445d81611fa632341b1823104671b6c31442318e3a11a466386bd029908666d2894683a70ef4006867f1b8a1a5429785030a161d3c7ac81d301520a24017821901a2094c27341d38e9e3d6402882891d1602a20b0c24111762e9430492f308b211a459483590e0e1d9c234862881630f04058415585f20032058c3bd071624441de800d06f20e2c05882f31d9e3d5436083f903a626e2058c38b06f219ea03ec3bd1c9501a6179891080bb11b40c7856314e60172006c3b900fa02c4006806902c20cc42c18723077a3dd483f81550402036412f821d89123f747c08fa082ab172427080df02aa172a100c00d0afa332c74181410df60a7a0bbc3310c8a18ca0b0c00d066241842c18fd3046a090408791c70b91043e00690431fa608fc11a872306620ef426e858b04be05a42c08fdc80d301f4058806902c219cc0874161801a0cc41de91e91cc6093c12f91da821f01f4058800d021e0f0409783bd06620ff42c3410f80fa02c400683c106623f4c1108235048208fc08786ff046625d42ff861e821f01f4058800d0aa23f4a06cc00d06ae10da034c07d0162003482f807d0162003410e833100d247a409e825b07fd01a605882ab00d2085406c8675077a01f400683c10dfe1c8c10e812f06c60804110843704be161c11885f51ec61534071816b0b61036603e80b1001a154405883bd00fa00341e0872300d20aac10e812f02ee122c1b18645066210dc1a884950dd219141b1835101b217fc38286b90d2a092c95f812f0e4612741b8811b02d6445c0a6801904aa0c4408781dd02c20d3c628417780fa00341e08215077a05dc11084371dda42d4069421d80fa02c4006905f00fa02c40068fd300d20aac2a8821c855701a403e80b1001a1c8c198824106b210dc12d8637078219a41de86650555058618f870d0c6101a603e80b1100a0d9c33988271ec219ac006857b0b3a19cc1e08161046a) (ReplayFast.packedGroup 6 0x2ab41ad89d51892090e8e4838b22c106560e98b83148a090c1828c55032a00345569179068e0d3437c812f04a332d43104243801a2ab452281d31706275c1218c4922f2198a121c25117ea003455688a508ca290412d8221048646a44bb425b84a22fd45e4894a84a3003452281d31706275c274879b22f2312433586650611088e2b7899a82d7275c11183c502d6315c0068aad0652074c5c18e111882458c1b48c16844709440b5c22302d509261dd8249078a074c5c18b4b079a09467aa8c568493092460b83bb04a20f0455642519696275c742818b031a4454618424993ae0034556918b07762d2a111c9d703a630a45c141e58e1e174c8e5419b833612020e9c1d3076e2d2c0068e8f1559074e0068aad025e3f541ad41958cca31220c0c67d0df20d220b5c00d155905460778e42823300343df410f8ec6146404780e91f1a1db40f28223051a2bfc15c407f803a4a7a033c6a70999007e1df866b00fe2b5c00f837f25e6003403f8ad70e4619a400d801d005e290408c8c6502a2019a03fc60906fe0edc332830d20ae0cc432a8e86803f0edc97983710cd619a400d837f0cca01fc00f823680ff074c539810e803f19a456b860925e61c8c00d837f001a0edc017801f0b0a0efc761862711b61684033c4d10015017608a80278b7e065200dc05d082201fc013805d07c20f941bf83b704b605ac00d86090cd619541df8ae500ce403419d401b877e009c391805d07c60f8400d80e30302183c131835083030dfc02e83e107c6009c0b58edf08e5006e0b5837f004e01741f183e107ca0edc0fc85fd01a21c8c76f800d0e7a15240838251058a006c78592b90475006e00d801f033a3e841aa847f0c2105ae1df8027076e01741f183e106a615841f94027804e01fe00683b7070e0efc03f92f301a7218c9508e7f10ad01fe0fb83bf00ba0f8c1f083e506fe0edc069816b0bfa296c29380e300fe15845ad86111a6505ae208805c81a7059402e83e303ee0f842fe831910ed0176505837f0e460924013836f01a607c402e91a7245e16bc12f852901c501761bf83b71f023e8406981f10492009c1b7800d04b6053c82b8edf141605ac12f91e30bea091c6a784311bb6017491b86c709a2339c4aa416b90ee17d2069c37f077e0924013818106de415c505841f061e034c0b5887715b9034e1bf83b7234e48a43d980d284930dfc0b281f704da061a013c00d004e0dfc1df92f3003209240128edf04b620740a592a119c50dbe39183bf076e0dbc3848707156d0dbe1bf83bf03021c8c76f83b71fba0dbc0b5826304be373c7988473a0ea19d2234c35913cd11865eb8edf072a247a22bd00b179911561c28968889b2f6c5b083cd165910fe3b889f285af0b5c86b443b841e003412444378af6116c2358964885f08a4217443584523d1a217c00d14a910b62bd859b087a031c61f800d1546032c7c88a38837f13c46ef81be81d703ac1d444238a1e13ac75843af875e228a201c669031d0ffe3bd87c90a3a4c3c87943fd803635d21fcc0cf1e890fde6758c63093233a21fac5270db1043e1a1810e87db4b4c46443e79aae14746af4375810a42441f6436788b211a43128a06867b1c8c19e433b8c120d9c1564309979a291462a8b9f17e9077e38b872480cf0edc82b860915ae077c0698b4506e21e6418482370676290410f84d305120dd427d80670bf90e360fb872d078a17e42b9852f20710e2e21e822105590db638e836c86f7316c8ff904d18ad0de63048ae486e32d14018823708d20ab21b6c3ef0b250dae30490b286cf2a94743436388b211a4380435d93b204cc60c435b982e04cc4eb4359944a04cc4b3430987c605ac1b641818cb619c41db8181063a0c24505835304be47921abc18d15310cf619e9232832f065c29643558db2296c26f802f0c2a3a1a1a9c0e304aa447452d43518d8a38da12dc00d1c8d077e06884d50a8a077a08cc33b04b6084c8148118869f183c24684d908ae10ea036c53913c9014e029806c86873b146228c8b17ad0cde82d86231b1e1efc1148a42866b015c124433389aa296a198c33b06d5080619c8200863f1b143464311a5ce108a184c1f124f50bee7568ea685f315f492442f38da61a34151803085db2d7c20142cf831a2a7215ac0f51ced0aae2b7859c853f3a5c4324241867e090214ed2c30dc108d68a38234850f032c1e1427588921652134cc151b1d09962ff821884a7180434f863084a34bc4144424f820e159a120c6170f0d08fe2bf8bea84770034782423981ee377211ac99d1fd108ce1c788e284630d0c83f421d8f4e2c7a10cd0511d7a1a5492f4207a42a166a0e9d2f3055a182423581d28403096c3c341f591a622da0f7c3391c55076e8ee88fc83b305946f841d388b615e20d1c16324b106860f681f3028101e603c829d0b123f2a0bbce9b1e4d05a616c84070611059e25f86951f9905860e58a9482834bcc0a041558bbe449c2fe414d9272131c49241499b92460c2d6414397e230b42638c4a82831b2c36480e2827b0a3c81592c30cf9043e2b18d9481b30f9c36740b18ed61c6c2c18ecf0e720bec36a8bb10a564522053c28b097e3cc204dc12f00fb2ea411c4069987e27440f08b7e80bb153c23f400d8772003200acc0908922fa2006c00d0cba0054006826300d2081c413800d0662))) (q (q (ReplayFast.packedGroup 6 0x13c40868d551a9a10ac270867701920cec3d640c985660b540328297111a081469d8875067603ac0e381cb1a2e048c67e40c18072022403281011ab6144c08580e501a20704060800f1cda1da43ed80671ce614ec63384e909da13c40828d591aaa354402784b9020d030601c81011ab6144c08580c118ce04146a882d905aa354c6a680c90fbe1f74735875f02ba49c46ac415d8202356c07280cf0d0e043486f8d3b041e3e9416e82af07620c64052410d89d213c43ea842b1aa9032608581011ab6039429d854109d213b436e810d1ab103060e081011ab6144c08580e501a2019c3ef87f30a7613a427684f11ab23554126908680cf00d40858755018900e603281011ab6144c08580e51ac200e46a881091a4e03046ac842709da14ec0ae87df0fba03243e680668183358401c8d51020a04246938065021604046ad80c1037e38f43ef87db01921fbc3558062837f00e46a881091a4e07040808d5b0a26042c07280d10d421a8c0df8d5501921f7c3f9853b0bba13a42de90868193042c73593348183319c01a8d27011204046ad810b001e1d440624039811201940808d5b02160b6c36f896b04721f7c693875502062b3c63340098006355c6af80091ab203ec63381011ab6357c08580c100723552060c513007645ca01ccd59084e03f469381c101fe354403281011ab6144c08580e50072353488183a8807301546ac80fb0202356c0608039058e189c21d403998ce00e469d40c1884e04046ad8513021642ba004c0fd1a4e070407f8d5100ca04046ad85130216039400487510eb61d543e487e30752032429d896b1a9a108427487d51ac1002607e8d27038203fc6a880650202356c289810b01ca030429d854112d613a436e8d61021a35341d480091cd60322086c7d5224a18e483f400981fa349c07d8c670216002406240c9821604046ad851308f5030607e8d2700ca04046ad851302161f7c3ed8e6b01821e5c00740c181fe354416d82d51ac2353434380c1059244da060c0fb18ce04040648d5a800704046ad8d5f0a26000c12e8d590862030465880fb01fe319c6a882db05aa04346b08d4d0fbe1f543aa80c989fe0c32060cd5f000609746ac81011ab6144c06087610eca1d543f1810d1aa20424082825f18cd03066af800304ba356421880c90182319c08281031aa2349c16d82d51ac235343ea868709d2380c86f90e91a763394957820f16b1030612e8d590202356c28983511aa204240604351821604343ef833b8eaa2b3a060c25d1ab203040808d5b0a26042c072825f0ea21d6c3f787e319ed0c660d48d1684bf349c01a810b018909760808d5b0a26042c12e87df0fba1d543e6875f04be354407f8109020a32c46938c67006a031212fc10b0202356c16c82db05aa354c6b08d4d063232c427690df1a76083c1a88d5500b62b3c63381030676097c6934351a21e16f42df844f1a2d0cee06880c9085212b401884911c02190c8ee431981f6319c6b081011ab60834186d2dd1aa9097608581011ab6039429d84ed09d632c46aa80ff1aa20b6c12e40038202356c6af85130216020465880fb01fe03f46338d51000625ac0868d611ab208342118d548007319c69381011ab6042c0728002821b042c0808d5b01ca14ec274810c8007017c3ef87db0eaa003c0018072821b376c08581011ab603942a0896b0dba358431d8ca500f62d6a040c1011ab6357c289810b01ca02240408cfd00c2072c08640818202356c6af85130216039406880cf0192020469381031d9a319c6a8803500e6423c3ad84f10fc635544b5825d841a35820a4cc67006a04046ad851302164b6a040cd5f038202240808d5b0a26042c0728081021b1fe486c87db0b7a14ec27484ed021902060ee810b0202017c63380810bf621e2085c1011ab603442498d5d094e128424d8c671aaa355c08280fb020610a41068d511962349c6b086df0bd60b6c6af810b038237e40a485a500c233f2085c1011ab635742508d55094e319c027849b1aae10a406487010682040c69385eb01a23d7431f820d020a17ec085841f1aa63dfc12e41498202356c289808901ca436c86c84e909da16f4086cddb1ab1042e06680cf01920d043808984820f10ac3ea84e108e2353433b8627111a34ea080c101020e32c46338f27021635840838c67021a05246ae4309a02a345a124c43b1a990526252849f1aaa08346ab410d9aba1d443e4810d0292355c12484b51aaa0b168498d5e8493042c6b0852f0dd20922146d04121be0abc1598d3b104a35320a4c10b1ac210c43dc410d9ab23b1c6ab84af1ab23b1c6ab8d59021635840838c67020232c410686e90c7635545ad84510c36063a085cd5d029235540868d5105b6041c633805f020232c401a80890216349c07284a5018a1d446af852103821fe20a4c10d1aa20b6c0838c6700be040465880350112042c69380e50292355c28f8d5d093e03143a887f904db07046af425fa1d233920a4c4a901a210a4700810718ce042c6938d5d021a354416d805f020232c404480e5019a357c2f385210382390c86c81a90b7a052468b425b9252078445a42498dc211820e9d1691565065639485f082d7092452289d7032a305c0068aad06b6275462481d3170605ac5a5825b08362c1c332836d18aa0c5433f425b93ae29140ca8c17001a) (ReplayFast.packedGroup 6 0x5260678cb0821b1f243bd847b0026056a031c0631abd042e27484ff1ab2143c79640639ab6144c6ae85e500c6355402c81070072042c693820319fa05240868c67095a16c2086c493021905260e5877b0fde3bcc2ec8d17025316f4172410d81e61d44753410b820e00e4085800303ba20b2085c0631aaa00e408d804080c735746ad8107092600e46af85e50a26042c693806319fa445c6338109a5ba1d6c3f181091d61018e0e080f70a26179409480630bb216f40a48d171de61e143f1810c82930474084819f0a76075c3ef8bad1aa61dfc1eb815e825303dc3f587e1021b042429d410b9ab6357c2898d5d0bca00040868cfd0216072c68b82e5039e16f40fe85d902f61fcc633875525b9042e6ad810d19fa041c779810b1bf6355c3ab92dd0966319a086c00102de07440fe410b8aa62c12084c00109d213c41608cb0820f04bc01c8edf1aba003453e8a730692106c19291e9150d019e2f38fff018901060069314807304bc2c680671ab6357402081071aae00e467e81090216319c0868919030e267c0ee85b70fca1f143bd87571de62b3c0d7410d80ce356c0818d5c8217019c6ad8d5d0082041c6ab803919fa04240308dff1a4e03dc2f581bd10f604346aa810b086208fc5c88d58821b019c6ad8d5d0082041c6ab803919fa04246ff8d270bd621ec0de80f700c210a4085c285221a35446b0896b0a2a0b6c3a5410980c2000425084a71aaa319c13f8285041a37fc69d8d511ac2349c07c851505b61b7c2f581bd110e32c47ca84e909fe436c0478d58807301046ae80671ab6000401c84a1094e3554633859902e20dd201ccd5d00ce356c0208d5f0bca24640b88c671aba019c6ad84a7008216346af85e5123216dc0b787c50072349a083c4790b6235740338d5b020635740338d5b093601042c689190b6e05c43e2909d18cd01060338e611aae38842498d5d1ab6163400082c1196201046aa84b918ce42743e281058b6e040e2f28d5e80832c1402084f10621040696e84eb084a429c3a940679ec212d403340ffa58e16e2033c0670002285c6ab80651aba016460683f90ac6159443b86dd0a1a149c6ac8d610dde45046a88cb105b603446338dff01f609fc6938cfd1a7606f444340678002019c6ab85251ec2117485d8dd681fb34ec63386ef1aa20adc0bb40679ec2357428084fb1962356403380e501f705c46e9406789f6356428b8501196632c407d8d2700ca3574274858d000203f407f849f00cd03fe6938cfd037a03a409f818704fe0a1469d8d51007e437c15b87610eba395c3bf8bab05aa3bcc6a983091a9903f621385751abd03ee6ae8f610a02117427d8cb11ab237fc072cc6701a3127c067c4270a2e42bc56740c985ea3532052c14f029604842cd40a39daa1d3a040c0012121019e8488c66806b03b429e80a0801f319c2538d5c801313c43994003801a053a000c001196203ec633805f01fe35446af80811a4e07040808d5b0bd2019c289800302160394066800f1a9a00241578ea902d21d443ab875b1aa61e4c3f183af03d638f468b83010f61003e02f81c10a260ea43aa8ea88013000465880fb18ce017c07f8d511abe020469381c10202356c2f4851300061c1c381870901ca033c10d82a516260eb468b8d530116101c72040019abe020469381011ab617a4289810b01ca0224051853b0fba1f6c3f0875f0f2600240f480a1000200fc01a800f1a76319c13b8d5105fe0292004c0c919ca02046938067019a06a400440a38202356c27880a31aa903260808d5b1abe020469385e90a26042c072803d035a041c6aa80a31b5e0282051c0670202356c06884e909da421c6ac40819abe000c06880cd019e1afc0848cb11aa2020467280fd0f12028c15782b30192353468b81c704360a940d581150325028e07e8761019a033c06886bf1962040c633803500ce04046ad80e51ede200c0518d551ab213a484340fd819a033c06886bf1962040c633810b067502060338d5f05ca345c0e380030102084406680cf01a21afc65880890206319c01a81091aa204046ad8d5f0a26042c5678cbd0ea60b6416d82d50ebe354c6b08d4d154e0eb41528687055e200c6ac4081819a033c06886bf196202240818c67006a04246a881011ab6357c289810b01ca34ec5678cbd056e1d4c16d82d50ebe35846a68803014604346ac406780061c242de85cb0202356c6af85130006033409487a1033a354c1d981cd1a9a019c65880fb01fe03f46338d511a4e2c242f484070f262f62033c0030f42354c09480cd033a0ecc6a68d5f039a04046ad851301ca02046a88109020a349c633805f00ce4d02040c003025203340ce83b31a9a02343d08d531912357c0e681011ab603940a48c670206349c2f48081080e07aa0a4c1011ab6357c289810b006a4d7a083c4f11b5e3ca2040cd5f038204046ad85e90112144c08580e50f1a1e543f787e30bba38f429d87270e521b742768d61248235643438c8901021fe40328d5681d735640478baa8193000c38387030e12033c15782b316263532060c00d02a500e63ab8ea88043143c6ac40098042345a001c1011ab6357c00185e51ab9000e6af80031aae002465880c11a4e040c01c81491ab100e60818c67006a00e40808d5b0a26042c84781091aa2040c63381011ab6144c08580d109d2)) (q (ReplayFast.packedGroup 6 0x1c43a887530f921d7c7fa8d59019214a45c08d56803b002401a8d5b0006339401e809900023574040842b00a201dc6338063159e399c2748753055e1dd409c81370b1a0d1407580c1195a0ba419180fb08ea00741db8d7881f719a433583430aba2482075c6271cf901de00480810006013c03b84ad01cb213c05ccfd5020d01de6ad80091aba0204028800319ca00f403b81390ef21fb4082407781020024215807709d2013c2c684b908dd01de6ad8009010203b40018ce5007a02843b087770272163403b4051893601446ab40819aba00246ad80ed0006339401e8d5909da02843b087650eee1f8c09c808118ce02e424d85b51aae37bc142820d1aa21b7c6b040b98012000c672803d1ab635746ac84ed0102319c027858d01321f2c6ab8429095a3c92040c4a700c500266ad8d55001212846ae40099ab635540018ce51aba3ca43b0877701da163c7878013001100d66ad80ed0006339401e8d5d006a3554250858f1e5200243b08013017100d66ae86dd1ab603b40018ce5007a00d46ac84ed0a1e02843b287e3020614fa01ac0810852357436e8d5b0006339401e80511abe179428980351e0613a46338ddb009e12b487640819ab61b746ae8d570a22000c672803d01ca349c6af85b10bca3c0c6338175010101de25c807681cb03b42f58b4d0fc21e4c13681e68193124c000805117a21bbc1d240c198ce34ec8dc8d5080ef3fb4658842b1aae000c6728001009e021423784e91aba16c40ba8d2721d23a4c56d406f89363572033c77f21ed0146249842b109e000c000805100ce356c1d2864f01c1019e29784930006003c7ea804f08dd0146249884f0856000c27d800f1faa013c860404b8112000c67280010226072c3a390f505a61df44c5875f21d2349a020c1bd000633940898061035a00f404790f70efa1dfc6fd875f0eea1e448748139026e13a4277858d1aaa013c25b846f0842357c08787488077000c1e48ce4807310ac02784b721dd00ce79087728023000404a8d5f0006339401985271a4e21ac07a81c11a2e069c2df81e725220aa2003c00319ca0004008840702d232c40f582af000e03ac3c64021a5ba3ab421140038042000c67e80391ec200340a7816f0bed000e0108d550096047468b80510006319c01d8f2300ed000e025804100720084090859b000605ec2fd40418096048408f802d0082355c29284b11bf10146090811f005a01046ab80211aaa357424984a10251012e0108d551aba0144252804a80a3055c01080671a2e0304028804b8096319a028cd270042355401c85e3000201bc04181870eae1e4c0dd8cb100a2431c72a40c180ce345c6ae80390bc63bcc3c28dfb0fda1d5c2db858d0182319c0bd8002818300045678cb11caa0f0498b406780c200846aa8d5f0396019c1728f73113603940bd8c670182356c289810881833dcc01082e5113603940bd8c67073216f40208d57000214944c590b705a600e42f1805100ae32c469d8089159e039c3a890d90f52148445080c91ac1019e6af8d5d00423554693804b18ce00ec033404b80963d8406040e58772053a041c03b0189010623c83e71aba00846aa84970072178c79d81530f9d00866ae80411aae00846ad8aaf1962020c6ac80e5008200846ad80fb0b61020e0108d5b0082355c6ae80010106319c24f80010042356c0418c67085613ec5578cb1159e1d5c3e2810d0b1a12d4926410d9aba00e42f185b6810710ac27d8247096e493427b8665074900860208d571aba0004288849b022200843ef87db0eaa05246ac808319622b3c6339117000605ec67e8d27037a0432041c4ff058100860208d571aba126c01c85e30106319c0108cb11ffe2b3a0a9c7c50b75020e0208d570222054c6ae800302f6349c56d84e9010649320a9c00d1c6105266ae849b1b0d04462cc852f0072042e89885fa808300e40888c67095a37fc2fd811118ce12b402c8001010a05c40858cd5008104460888cb1021610a402c81491ab6375c38f80410b32054c27492bd02ee0abc11d8cad1bee025410d803082a712a46eb852500b20004403864f0acd05260888cb1021610a402c814909d213b46ac80970a521e9c6ed84ab1eba010478a8ab1190505266ae84a7159e1d6c3f180e70072178c29d85131abd04466ae8aaf1ab6044463380f3094e0bec0104111955e00e42568260821700e42f180010222046c08e8cfd1a2e070c0a48cb105822abc6ad810b02b61e143f1802104c2319a010caaf1ab600041608d5d0072178c07984a70041042e24984ad18ce03cc0854149823633f408e8d170852052424984ad1632319a0a4c11b19fa047468b81c30242047c0888d5d0072178c0ad877f1bf61e443ab81bb1a4e37fc6338acf094e04a66ad85251bf1042601c85e30211041e32a8ee2804313a427f80210a75003e0078d5a819f358416d8d5080c72b3c0738f528073033c0318001007213f41604039820e00e409483a118cd04a60a98d55020e018c2578d57092632c456787510f920b146ae40cf8072033c88b8c671ab2018c0838493095e355c094814882bb0b4c071412980a200e4067811b0181033e6ac81531aaa018c0838493000233f425784bb1aae319c01d80cf24e232c43e787d3058237ec3ad84e91de6031414d8d170252349a03bc07718cd054e03184b5020d) (q (ReplayFast.packedGroup 6 0x13463380131a2e00742de803b2306020201dc0331ab2023c0038d551abe14640e08011009a319c0018ce50b1e109424984b10aea355a00ecd5d006635646af80071aaa023c28c81c1002201346338425082a1fc43e680710995004e08a81a70b7e3c3c87282a8802302dc003801118ce004c6338d5503ba000c6728d5d0312163c25285a31229004e0018ce5000e35540228d5f092601cc3ab87c51aba179c7d14011802233f4028800105b20b5416d8d531a9a358404a8edc802302fc16980331ab2001c6aa8425000633940228d5f0a320704047811321ee3c7c3be87cd0026319c0208cb1003a00446a8401d809208140198d5904ee34ec1048d4d0586405c15384e90cee1332008cd5f0066356416c82d505b6354c6a68d610022179c6ae40139bf61d5c01d4007800633940038cfd21ee37ec3ab80130792319a009c00719fa000c67290f70efe1e4404c801d016e1ab42f18013092600cc6ac8001008232c42808ee50ac6159418b8527019d00766af800719fa000c67281130066356428c81c1011e1d1c87c80ef00c5001e04c800718ce017468b809303aa3574077805f006635646af85190382023c00085e7003a05740a8405d98ce000c67280331ab2203c6af4007813200cc6ac8d5f0a32000c6728d5d0bce001c02e8d16800f013c00984930066024c0ea8123000e355c2148dd713664302003cd5f1aba179c04c80331ab214640e0808f0002019413f82851a76354407a80071c86354c16d8edd1ac1004e6ae80991abe07040018ce50bce02ac633801300ee079a009c78f0ebe004c280800319ca357c0e080990bce02ac633804f2281004e0018ce51abe070404c85e70156319c65890e909d212dc02780031062004c33489a8815700dc0628e7b228502660018ce5035a2abc6584081800633946ae858f03ba00cc6ac8cfd0306044c84680811961020e8c18d16810313bc797407781ea0142038c4e909de3e1c658404d80be12940778e27010500260018ce5035a002201ec0cb0e9d00d62de84e6806700cc65880350092357c01e8d171aba000c6728001015613f427f8d5b1aaa12842f2858f0b6e179428984a10092000405584e90006339408a87e70fca1fa43ba877b0fbe3c3c93a853b034e33f407c8d271be6354201acd5f006632c46ae84bf18ce00d46ad80711aae127c0018ce5155e35542c780ff212500f66af8033196212fc01e8d5b006a35742f28513000633947c384e909fe35542c784a1009a14ec94987de809b00f46ad8d5d006632c425f80351f0e13fc6aa84a10006339402284e90e9e1794289818b016a02cc07b80f91a4e354403b82c31cea33f46a68d3b041205842b685c6806b319c0798034807b00cc65884bf09fa357c7c3912718ce00d407882cd1aa100ce0198d27007a357a01cc58f0b7100ce25f8033015a357a019cd5d000633940008039086202646aa858f019212c46ea8081009a33f40608d170066439a060ce030c1e025c0e7884d01820c7c1509224819300e404c8d550a52000c6728d5b001213c40d58d1700ee33f46af80ed0a26012a060c4310a52380409585ac8133000c256804f01c900e66ae80031aae03046aa80391ab6126c04c40c19aae357406480e119fa000c67280c11abd03866ae800319ca00040ba8085009e35547ed930a8193124c25d8098818349d46fe90928133355c6ae8d5b00ee33f46af85e507fe1f942dd40778bea37aa026c1d102ea35740018ce50002213c042804d0b4a013c69d800d0caa167c6aa858f11a224ac1148e1d118900f625f80ad0006339401e8d5d000203a40e081ad0bce3cdc00481e709d200e43c88d551cd6424c6ab84b100ed02060018ce5000201dc27d84e9086214a4700884f013212fc6af86a51f4202042b585e3015a03048718d268183048c0ea817521e233ba056cc6701ce00d2040cd5f000633946ae8d550b1e3f545d9865714e62e9c60484a50bce319c0ba8d2680ef10c42948e01109e46f46ed85671322183c7048fa10e160ecc6414071800212bc27e85290aca032c0aa406398ce01461428d50806b35646ae80351ab6179463384a70006339401b8fff00e500d66ae800319ca319c01b80010a4600d40288565092601cc3a887c9096a00046ae8d55212611f46ab40518a46000c6728037000213a427e84fb19623554252807300c61d443a981ad03561ef43bd875f1a4e345c93a898b229e33f41698405083a104c7c08d511aa60e6414681cd07b21ca46b040358bc635740018ce518ce00dc03887570f8a00d47d68d54806b003c00083da803b000c67280370a4614946ac90031aad003e633800f1a76000436e86ef0aaa1ba46a88d6101e20b6c96087590f761e741858cb1055e02b2007c4b50006016c313801d0aaa11b42e0800e803b189c00184b501c200041ed8d590006339427485010a8a32c400e81ad0356349c68b898b039e3d241d38d5f05a6354c28c81cd0f3d0076073800319ca00dc774401388da003e78a8998801300d46a8801d18ce0024009805b0c4e003c73382af0566092201ac2790025007613f8013802634ec0018ce5003a044c67e80091ab600f40008285212235440ba82b71aba349c2f5826d1e69004e0098eeb18cd004e0608c670006339400e811319fa045468b81d5002600246ad80ed007a02640008cad0d86) (ReplayFast.packedGroup 6 0x13e0278ede815715ec1a740a98c2e0802051d3070489026e1c1833081331f44767409186e61392042c585086501de30782ee809f3d54767841707be013a032c07500ca01da041cb61060a2842032c0650cd219541db8665077611845ed8b611422115c33f40658cd201943328b2d17b61184490865502d6115c38691d7071a2d82032c66508c2020c5ed8b2d17a60ca434c89a922c602041a48ba701360192041c01f177a26a45b0844d1c2102066148b6080ef01d43348ade80eb246c6838bc480e70c9c8c990a111060d7c29081c1213101c6829844504c901ae065806b1a0e2a8a035c07314c601c4550806b13c101ce55183911dbe2a8a038c66f154501be6df80bb0cfd01ae45790ea80cf08a418282bf069a06b4875406586fe19542b183431405018e98192c32055018649890fb1271017e3338b42804f009c0c885fc80bb106c57d403b807627ca004c00d000f001c46f871511be002432e905f1196236446e88e11c1e4344466400f8ba617b2003c8df000e003c389805d0fb2235202ec8170895014e29884f8809f0fa46f387131eaa013c0288e81005b049c016910d0b5101462d892870c7644b2027c38710fe3bf2026c9e7144a11a48e4404b876e2d3a024c14d129d01160068a7680833d8c6eb806a807b182c314403980a6142201bc0370072136c13d872f04d61a3c0cd81990d7609542a38d0c807710bc581403980723dd201bc03709b600e61dc8022806f0eac3d7403394b2065a013c1f903e2036432480e280431344597401384421e6a008ca27015246b403a400f8cde2372004c66f11bd001e33988ce8007000c0658a1c800700345428c090006004459a400380060edc5b440039812000c574800d150a25b40034003880a003c59a8c090012301c182800d150a10241e28455180a000c003400f9812003c008ce7f0452001a007c00d150900263378c08800f19a4601400396d230f41148a1d1812000c00383bb1669001e574838523ae379c6054003987a08b411483270e22106c0018b35078e3c5c204840b06c20c1c0d38a2280070eec50e40018002004c00184ab1aa9000e0018ce51aba163c0038c67006635640098001006e124c08084af1ab500060038c670002355400484a51ab900260008d55000e004c0018ce51aba3f6c2c78915030a169c3928ba6800300046ad80331ab2004c1068d610a36001c6338d5d094e357c2f280108003001c00980010a4a002478e800f0acd00260008013155e32c429280331ab208346b0851b00063394274800919fa16946af8fd50b92381c010856b0bc6020c08a81ab004d008600380fc8013004c5578cb10a4a00cc6ac820d1ac2146c6af800718ce039c0018ce5006e072c02590f51a2e1df40d592e0800f004c01084ad000e349c000804f010a05d467e800319ca044c0198d590012356c287808f041a0a146b08d5105b603e43a381cb1abd008600984b3000633946aa80331ab200246ad84eb1aba163c25080210a062e32010c0031fb5002600984b1000600246eb804f017100266ae80130962001c6938033000633946aa858f001233f40ba908d0b463dd465888b5230606ac68b40099aba355413f8d3b001200f46584009800633940898061006635642128045011e00843a1877d001100860198d59084a13bc0018ce50b1e011401c84530226089c09d80210ee500e60018ce50f8600863bd8008802716c46ab80071a4e00cc6ac800319ca004c6ad80211bd6319c5e8803701e61002010c0131ab6001c69385b103a2355c0198d590002178c0108175014632c407684ed25ca124c07040218026356c0198d591aae145c6338bd10021004e2d88d57000e349c0198d590006339400985e31aba357c010803902ea319c068849f196249c455787cf1aaa1f147d14039800e349c0e880331ab2000c672800103f6486c7ea8f751a2e0ef42df81f48043001c69380010b6207448ca81fb00060ef40ef8ce5003b3f542684013800e349c2d880331ab2355c0018ce51bd6319c6ae80d1093e32c49388aaf0f9e35543e280388023001c69380331ab2000c672803701e600840398d550eb61f8c29d84e909da2a0c6584009822643cc6af4007800e002465880111aaa000400984e91f29004e00380111aaa357c6ad85e903ba004c02f806518ce355c2fd8285041a35446b086df112a19bc44b40139abe001c6ad85e901ee00cc6ac85190382023c0018ce50026390c0d38d17000e356c07b80331ab2357c28c81c1011e000c672801d213e33f200ec001000e002465880111aaa015405483bb1f01004e0038009196200446aa801319fa007401d820d1ac20b6c1708d51220e353201dc0071ab6355c03780331ab2109c73580071702356a00ec007001232c40088d5500aa02446af8d5b0bd203dc0e080331ab2000c67280010f221f7c0f381eb1bde069c18080a91a2e354416182cb0246460c10e90970b91004e0038009196200446aa8d5f1ab617a407b81c10026354400e877f0f2207ac8838c890811007600190f719c9004e0018ce51abe001c6ad85e901ee00cc6ac8519002614fc03387de8027000c67281131abe001c6ad85e901ee070418081eb0f221dfc8794011800e00246588d5f1ab617a40198d590042319c21e89ae800f00440198d59000e35546af85190382023c0018ce51aba))))) (q (q (q (ReplayFast.packedGroup 6 0x1a547e6926b216612fc1458c391f360aec8bd81ab13b903ee0ca86e081eb464c8508521079e0c9c204840b11060d7c07a81c101f503fe0c587a4819f1c3434f860110660b5c318406396d6341c483403d88b600f202dc21300b60cd42cf40218042018c0018b6b137607840678c19081600845b58063000626ec38d83c504ce26dc60d40cf80422dac031800303c226dc2058c1b078a103c7bf8d770d2a05ac82682b101fd018e0108b6b055e3d541e29005183617d48cb86710cca14bc5f186ed174e0bac6094021801a2a34157888b00c6033c21c829f02d6337c92d8c130dda0082031c06318be033e60c83b71676003454680878652103481540639836021c1db8c190e3600345468b3b0652018c1b2808b1825021e0068c1b151a0edc59d80cf0452304c0068a8d06521824335820b174e1a5404340ff8cca20cc60940879a26000a039c08700e503f60438e2c81f7021c84c40f9810e43e200bc087002d03de043876881e7021c3b740f1810e1d12077c40916c103b65ad86d107ea149c1d2892681d74b2c0b540e78e4e0022027c009009e2dc206bc669152103463348934816701843db8936805716d45ea4009805622c4004802b001a341c0fa807b088e4722004cd07001102b632e8a92809f018403d8493009d00ae03d849300c2197401540a586d2018204bc7b700c1023e194813c811b02748bf407b8196018403d808d012e19ac519808f1859025e03d8bb4811f08a4419865f02d5023603d800d153101ee339840280c330e43348c2f0cba018461982691801018661c867300c2003454d4061976e111c98489c6809346c4270401d80922444030801d001a3a3c00340219a060082038c329238a01be29a82ad087a1ffc0b386e080c30edc480401d801a04bc00e4049819601244a88061129e1994464800d000e255c4a34049801a001c02489470196232403388be80930034038804900de025c1dd807080df04bc05184d0809301844a7807b009201ba038c8c900c2253c32a8b0102d501be668808a80c301c40b5800d00de2404030894710660eec1f6406180c22494046895100de24041dd866b11922e7c059407181ae01840468951124a197c03880b2811b196c0b5806f12020eec0308665119200340038925128e0fb421a834d087a11240978fdb126101be0068007011a0184492860900de0884156843d0cca254410c80f080c3032c030406f801a0342030c06f014a0034003808f015a2544464830500de029403d800d000e18240738e7f04420ab48b7843d00c21b9c7d88a7281cf1824006800706ee3f42056c66500de02940068007011b39fc06583ec80df003400388bf015a254403780ef128d01be0568951011a24c430483bb1fa22324110806e81af19544a340ad811a24c40068007077623243328ed1128d023645f800d000e02344a389d501cd023600680070266090a03dc08d12aa03b4480807b006e254464880cb01d6232203dc08d12aa03b448080d7128e00340038827015a03cc03d83250e060d2409784371fc903ce45f892519222504944818b019627c446440ad924a02344aa8c911282035c4a38931117e02b4078c66b124103b606b8947011a2554006800701da467407840ed801a001c0768e8e81e332444a08fe5087a118c23280b3124a3dd429884bf09e503b600684d081af003400380d70afa3b2c06588c881af00340038931117e13444ea80e7012d02360068007011a240406b895101da251c45f80ef80ce039a076c08d12020eec06b895111920c140068007117e1c9c20483cf11e603b449884d122c24724110843d0cfe0ab409240ed801a08d2075c405015e43aa06bc665011a240406b80e78776232206bc947001a001c114834d001a001c11486b109a102360068007019602344a88665011f0fb473f408d93ee2322045c65502d50226540897b013a279a043c00d010e035c073808b011244040da4087811a032c04388430cde023a043c08d0196204c04680cb011e0e1c41e87b70cba21248688086811b03b40478089011a3ee423b80ea81db00340478fb901d9039e073882f019620ac047866f1f7220d206bc0e701160224417884b1f6e219a047c08f1072022c04481b5025e3fa406b408f9072022c044888f036a04bc0478fd51111023e045808f1f35035e4448fb701ad03b6337885081d719bc334889c81cf429406b83b72272218206bc00d10a9035669a86e0812f001c74780a4812b025404b80d501ae3d02032c06514ed017602e806a81cb26c45b281e117d1038e2d884a30b5903861ab8a5c81b30e8c0a540d19cfe001a067ca8d1cfe2cea064ce970c9500960128e948023119c11f807d08ca051444d8010818b003455940c18af616a205fc25b120d016e02d823a8057379c7ea857b1ec2120c52940258056009452c83fc817707b40d140b985aa08247fb40a5920219cc05c405788ca01f40dc8057014902e605c88ff0cd2240205cc00d000e02cc05c82292186188c097843d088e168c47d40b9816a240205bc00d072d029605285a2816b032c059865d118e363c05a843d1ec2231205ac4471b1e197446340b3816a02cc23040b5924219a405b83bf11860ef400380b500e902de48286930806248c32e90d1123902d61148833099102ce337892080e70f3c4ad840b060e01ca056c5b51571) (ReplayFast.packedGroup 6 0x2b4059809b14b102ce030807b012e30dc4e28083009e30a45a080b3185a019c08840b3812e27140418bff22c20884984843d015a07643144061812e2244004897900c1025e0568097009e02b41c3807b01662bdc4c080830cd22bcc32e806715ea27b48eb83bb157902ce056808300f60c9c05989c322c62ff420d812f0d661672059c04f016601cc04140b3812e02b2041c00d015a2a641c3808280f700343378a990cca02b43378c2d1122271403d809b12ba2ffc09991c9088e019203dc66f009e01ec0308af9016618ac07a40b3809e01ec0308665185a2be407c816a80f7419c0048665015a1edc616872700f605ac8a2919717cd013e067800d14c22ddc32e804e815b007406880ad126e19bc00e40ad801a033c0038909015a23ac089801c815b417c00e40a3888e0112027c0cf16e621a4004866f0cd2417c5ba804f16e22b2c4b680a28107294406b80cf001a29841e7866f015a2a5a03ec0f901e9002603e866f001101f60048665185a045c03e8b41010600347688a988107003454c89c517fe0eec4ea8a3280fb003454c8e7f00fa30b4114811680fb1994004c07d0106002461b8b3f019e2dd44e181e1241a02ca004c0cf00fa00340048b1513262984194811d1d1d0026041807d0012262407383cd138a19748b389c081cf01f40418009138a018403e808301ce002600480fd00c2043c6f38669072a24d2087c9b7022d03f60f0920d136e032c4fc400983c203f400480fb8816043c29c80fa81fb078407e920d168103f60f0806100f614e45a0903d01fa1c7457c40fd83c20a74205408380fa033c5b7805f0106307c6128c230012475c61040838cd2309203ec08301fa19e404180fd00fa308c0678b6f001a01ac089c073001102b68b380ac81af002406b4083810601f407e80cf001a047c0898a60823f033c1938113083604768b1812f1faa018a089ce11078a0f3c8aa806080fb020c03e80cf15962bc40898af6822f032c51940fd810630dc06780fd16ed044e4db83bb13d904461dd8a3281fb30940f083bb21d628ca041c9c500fa26040068971019e264c4e180730012020a03ec0cf00fa018408880fd138a264c08983bb12be115434089c082270f1407e80cf132604441dd900512bd03f6088807d019e03f408983bb1401044e088811300fa03f41dd8a28822701f408880fd022e0eec519861b0225045e0f08061077628cc515871708160f141c28455226a28b4125870d04a503f603080cf001a03f403589b714c103f60678117189a03f44db86810ca2307a08bcb77136e3092088c00d152e0eec5188a15189a30aa087c673008901f6393807d016630da03ec10f00fa3092087c111021d044e3348a2a81cf039c04141118e4e01ec29c83ef077604440f089c512be383418286950dc9044687591551465043e0678b7701ce03f63348b70819f42941df83b7019e30dc5a080fd0cca30b207eca33001a131454c40cf9466003454c80cf01fa30b400f8c350caa05ac1b283b7168103f611488331cfe05ac1ee8b40819f0efc85280cf185a003454c8c4d1465033e852801d0cd60edc852804515f219540b580cf168203f4030810d19be3092086c71b0fb103f634f92cc81e73a447b0852f0f55033e07980cf214a30b41df80fc8213451403240fda14a25f2079d0a50cca30da067c00d214a2a62041c669137d01f6073867880f3076c002407589420112032c671008b003402290a500f201f45ae807d1346033c041807d00ca01d46268a0f077630a459340cf808a01f4334865d031e2f3a041c07d00f229c2040c5631b3101f6065806500ea020407e807d24b6284a03ec075021220fc07e8083008a03e4337846100fa1a7c37191670ff60c1c06783d31c6a03ca07cc70d0c021bf48c9841b079e4844205895b022e1aac35480f8821301d492d80fd810600340408a7913be0114337868108c1020e04190a50089028e34f870d0e5a1b8439581cd04fa1b8c17180fc810727fc0328075001a496c52f40818806011203ec6010d3e1c34317851d214501e632e804480cb19a4022c04500ca26a2039d0d100e50196032807917b60434040407980ca01e45de918b06d22e9a03cc18f00fa2f4c3048065021a2d840848461110226dc508808300e22e6c678807881070424086846116c226dc50881e100fa2f4c0c78065176a462c70d8ba7025e028c087407d821a2d84084846100fa2ef44db82d080fb01941949163174e19dc0c78349025e01f45cd8c910b3a088c5da4065965a0fc40868b6102121184033808315be0d148e08064810704240868461077628440419285021204342308b61136e2ef41939163174e019c03a81b9040e2e6c21e91d112b602441178c9117b504361de8a77135204445d381331d1e0432088c3bd14ee0edc3d18b2c821f01c45cd410d876e2cb2084c00d14ee199403a8109142208a44d489d5069a2e9c09783470df20942084c3bb05a2003453b866500ea08a445941079cfe2d3a082c21712f503be852801d1a0e07cc077800d01920efc42b889f254230f2080cb4704522972077c0ef03423b3a077c6690039024615683050dba1014080867f0dce1a547e6865502d61a7c335842b17b603bc1a183c519220242080cde90202040e33f869f011504060808b9f17f50406156843d060a18247e88c1d0cfe)) (q (ReplayFast.packedGroup 6 0x2ee06582930dd6034c1db86650cde02ec1c0801c81a7032c00691c10785030e0a781ff10de235c67040bb801a034a03dc66f00f6317c008409b801a0f0a03dc0cb001a01ec33b92010cb605ac302871b013501ee03d865b02d6181460a86650c3a014203dc0bb0cca0144262807a8177032c3328051144a15dc338804523ee10644b340a186520c9c562407b80f62b1204dc7350d2a19f202bca8104522862025c4c701190106072840b16c900e682d80108067121c8ca402f805e00ca008c0cb00722e1c523804b18b22764008805100ce0462008c66b00222fdc5238039170e012c62c830523aa0112008c9d9001a01040258c59148e00e45c387bf00ce014400880568097291c00680810f7d010600687bf0136291c020803913b2316c5c38c290095026e60c804100722e1c4ec800d0f7e275402886650caa316418a90eb17c2077429789b70bf6310a040c66500db3134028404b87762d3a01cc0cb001a1efc523803900a208a41db810680730edc00687bf00720d747478b4e8073199400e89d9076e2d3c523804118b2031c5fb809d01e6310c7df84bf1f5600e2020c06d170e012c00687bf13b20e6402080cb021e291a029c44500a501b604091c100d9020600687bf13b22c2c040916b1831020658583691886032c00687bf148e01ec0408a4680f70c9c613805080db2d3c036807b0102032c523408193b226dc3328c5880f700343df8b4f065201440658c27148d01b66218369008300343df89d92316306201ccc430012316c4ec89a716160b3c60c902f003900665258a470d322932005cab500f62aca000c66b0caa007c1bf831d0e46164c18a86d100160dfc137827900021f02005c3430101000613782850506195422f804500020c4c00c8313063a0edc1c48625050a0a0c32a845f008a1164232830f063629cc05d84d30016371c064833301da2cda005c313008a0c7417e800b166e42247bf8e88801714bc2eb8f7f0015006618d86550cca119421e8019183600e487d80088073199432a80c308223dfc1b583b7182100660b5845f008a119421e8019144a000c010806d1839006617e90fb0012030c37180a11efe0dac18a400b862a1b84608400189260cf400080c702ca026c555880924aa002c1b18629046e0034718924280170064014908b1fc1000633280c7092600e4020800d029e0004249866902d613440058ceb07ee155c31686270c4a33cc14480ed1f0a273c0a04041801a053c676866909a100e64278039206e140c283862706ce0a24883922a8073213c0208dd7047a00e2050c4111ed1013e02780a081cf1dac00440cd8f5e0022059cfe5001102c625f80a58b920022046d115001100ae015804480d3110c022406188d22efc90081331c9e0d72028c9d101ae018402880f9168d014607380d7011a077403480611826274402889b901b502364e88061182604cc07a808c80d327440308c130266032c51f8405187e01a4068406181d6251a028c05118a2032c51f8947011a313c039900500c22c0a046cb4700a2314461489d080a3007405880cd00d2274402880a517e230fc5bf800d1552023406587f7147e050c06885cd23a1023605880cd13a230fc5bf80b3189e19641404051801a2aa4609805113a2003455480a517e2033461f80b116fe023451f40dba61219c410a40cd913e25e2052c89f12f2227c05280cd1c4215f417c889b047e4acc012871b191a448c2718490819b304c058806913a2003455480ff1f4102960068aa901622dfc61f89d100d20334609813301a228fc1dd80a4816702c405940d181b645f2066c0b100d227440068aa916fe032c7ea8a3f025e0c82052c009016200345548b4713a201a40528e17025e3f5460940b193a20edc5a380b1187e0da407e40b181a20edc5a3800d15520efc51f80cd0162043e7ea8c8d025e002494e818d199e3e9a068cbf1077e28fc4e8809d003a0edc5a380cd189e00345548cdf187e03447df8c13097e04cc7ba85c5001103f60068aa901f3462c60940cd98be312c1db8b47001a2aa44e88677019a00240c69223077e28fa066c89f0a6e03344d6871b001a160c1ef905720ce323c3d78231203d03d60db80db077628fa068cc4f17e2034407a84bf1f5503d60068aa90ffe10f48ce8fe481a3313c5f885350012063407a8d6d01a103d621e80f5013a034207ac39f036902c64e8800d1552304c2f1813301ea01a41db8b470b8a00243b580b11896184c1ce40f5982600345548133147e313c0d8818b01ea0edc5a385c501ef3e8400440f5936e2dfa075d02f160615ec402859d208e2aa2073c3b716fd035e0068aa881672dfc05989d1136e03460658a3e816700345548c3f06d23d5460983c5200a28fc028c9d123160eec5a3402d8f6e19cc7678de70e2617d4028802d025902b66488008812f025c1a640a593a201a470d8b46812f106c01d40919c02191c2948fcc81070eec55d407b8d321efa030c3c503dd013e3af80f680271a5434f80ea8013002404b807b138a020c0098af9064e458c5ff8c37009e01cc0524013812e013c03089c5010601ec0568c29168230dc5f380b3185a034461a83bb14660c14009809081a3025c0278061138a020c03d8c29168230dc34c83bb0cfe28ca067c533008902ce04b804f138a020c03d8c3700ce045a056c0971122) (ReplayFast.packedGroup 6 0x3d842bd80e2807b07dc74882f1049e061a01ac0c1003900c618a8a02805f00d408d804f0af600f40a28f6108b600bc979860900620d0412082a3146e29ec12c866506f100be0278035007a0514063811b01820044017860d10e6024c025402f809e00d401e8f6108b6058c0a28171018e046c08880c10af6014c049834112ca28dc53d85a713661994270802f0a560c5408583431b6a31e40228db880a70304008804f006a00f47b0845b028a05c40a380c7023604bc088857b00960cfc50d83bb146e29ec2d3856902d60234075807f00a6024453289dc80a7014c5404091898e02746648c61008a331203fc0c1149a299450c404b9ec2116c060857b12061e9c442883b0012131c5aa80cb108d00f608d921b1dee3bd41dc80dd00fe052c23582ad1fde0ed201ac04f0af6032c01e803508ca2f24156921b1dea389406f8f6d0a1100d601e80cb001a195401a804b0786199466f804b001a032c1e1804f0726058c0b88e3f01823d840888343087a013c2bd8091020a1c6c73285a8820b31f420f82fd020902467b08111009e15ec24884d30b52095c20f871b0121012e08880c1009e486c77a80df0f1602345b68665021100d632a800d007a032c0278e3f025e044424181731d3e3de477a92bf00fe037406f878b181a023433282a506f200d402541058dce2fe45258d6d13b5012e06080110222013c1a186d5020a3dfc173804b0249008e0118a668277430c02841118cbe19ac2bd859b018205ac21e811101833f542bd859b009e1c5468380c10ce616b477a80df0cba3bfa09cc04518d9013e006804e80b3430c74789fa809f3f547b0902f00b100fe09c816a803700fc00d40438276279a00dcab313ce2ad400d89f714cd006e1cc800b156a006c03580ab009e2a3200dc39900162ad44bd801b14aa0f54021403f93ce0e6403d803e82770da401f401380264ac2053ca8d14fa01a42c8406f80de08844d280a7057904a60348128801f03cc007413980220c548264137906605aa055c3bd01562ad2098c69f02d5015e5408057068d04b6079802123ed04ae2b88021144904a607990fa8247131c71981290246204460d840b0bce43ea094c6970ffe05ac32f80ec824f195418a412597f22fa457381e517f504262b183430212364a091cdd11835048666f8116823f131c00840fd8cb603f208ec98320962b1208ac11513f5046674789fb166619b44c64117a14a0072050c0a10691045604e8b3282272c348518b0e8223363c028410da14a0432087ce5b15690436006910119be1342009c28b00264b32084cd970b7e346a083c05100ae00ec20d89e71ada25ea07cc43f1499038607080a480f7008c5338cdf0039002e005807a80eb194c0284043956a1c3c39681071ca20edc52e40238046216c02180f91565010e065807501122a044f3897b10a600dc3328ab500a204240d981b70816062c08a83c5038a0f341e783d114ba29544e4840f05160c0c15e86710086089407691d1097e130406641098196008c332805100ea022454081dd0cc203b40d284f8820f2ad4559869500161a7c0b580e11f1501d606589e7004601d455980f903ba0c142fd852f0dcd03e606590eb13cd01d68cb802392f601ac07c8a5d00ea041c8ab812f0212031401b8ab50046174c54e85c305562a32011c02301b20292011c0e100450426035897b019626dc4f3410792f601ac06589e713e22a0207fc0e1019901d60c580f70196279c4bd806b03c201d48758ab280eb25ec0f08037156a17bc6f686650ce2196c028807501fb363c0b540f992f601ac0f080cb13ce03e49068ab481f30e6403581e1006e00fc5598a8110160c140b6839b13e1011624f804481eb14e402240f38b6a0112075c5bd09c900262e7800881c3136c00440d98b060022048c2f71e19016602c80d8809302446e3402f8a460122014c029005d026601b809881af4bf417940ab80d602ac2e980e681572acc0358e21008a14e4851816b0dc2004c055871f0af640a442b8903003900fe06b803f01ce2acc03580e101cb043402240e182d601947108a8d14ba00fc03588331b1e08ac112844101c2163c2e2897a81c33884546857114ba16f433b84e910a640cc4bd80e10f6a04c47cd85d1208a005a06bc65f008a1c6455987d900d5013e52e876b00120b3c4bd403f9566297400880d70d2a1a5c005816b0e3200fc897873714aa0f14197902a807f035c55980110d3a1a6c157920114ba01ac274885314ce0c1415c82bb007e40144db90eb0796078c02740d7855e48040088a5d00f64134069c39d02d502ee689804480f74804008807b0022480432a80e480f719dc005904d02d50196335805080a7106c5734041887a3fcc0224039983a2bb41ea8b3a806f02ec03d8039006e010406980d700a6019206bc66f0cca035a069c00d0cde2a02029c00d0aee010403580bb00f600e401b80cb00a619bc04440418cca032c05d807b007200dc33780510082042450c896d15cd010632d866f02d500e63378665008210f40288c5f00710106767800d017601ec35b80230d2a1adc37480110aee03ac1e2800901a61994281805105220102076c445008903ae32d866505023dfc34a86e90cde05ac075826900a103ae00880cb001a196c02883371c6610f425f86710a060852072cc3b00a1034e05d83b700f5))) (q (q (ReplayFast.packedGroup 6 0x89c9228b0d12e6370c962903d02460ad2013c001001a00dc5598329184e019200ac037002a22ac4bc8c44802b009c0088015015a00cc028802f001a2a0401f8000806700040068033150200fe7478025007500ce008808b015a131c6684015804e004401b803320b6009400a403380a219540b586970cd60d0c370402781960004019803f024228e401384c500a1009e019803f0242009451c8be91396027496a8026807f0034090806a806700041cc809a8003032c0028000804f1c6c00686091a0601e2000c0cb006e00345a88b3314ba27ec000802700be2634036806f023e2692013c0011666032c4fd800d10c600dc5a8898d022a00cc3358051020220cc3cd816b060a009c58e4033819e35b427a843d01da12fc263805100223cc41568b211f9900060068a5d01962ccc01b80ad16a227ec02f898d134210f44db8b1d006639341a6811906fe0f9408081dd0002107a019c12f0166382a018c07502d500be2638962805311243c087ff1cb205aa00bc0cb000b00940148017000a0edc017866500a200dc0188a4d183a27544ee4031864e0d1403e8a05126632a2017c66500a200944f9898313aa2bb200cc34b044219ac02082ac800b001400b8b0d004a00a48b4841a802f00140148345004a005c1ac808103a5005e1db8339002e259c5028019005e28e400e86591f9d00be0128029000a0edc00b8a2512ce292c332919701b500661c1801c802f47040028029002e006401288ab1836276c62e89d500a2007419c872302ca0e0c14c8ad91fba05ac04283eb078a40b401991951b8e004200bc0170033199409d401793b62e246228c8501a10016017800506fa0072002c3b7002e00bc19c8029068a00640188029069a005c01783390e4600a41a28025044208a4054805125e6182415681db12ea10f41b3805523921bb40024031876e005c01783390dba00a41a280110032430c0288127069a1bcc0c04019804a134449981650706484c8024017802e47040174017804a00a41ac8a25108a0d145268019009a0d241a6914d087a011c37c832b065a088415680510146110432f801702d61f4c851909321a500be01483b7005e00c44f98a4d00e62812018c02f00520d140128031006a106c587403180520edc0178031007e010c0128aed13aa0142021c10315a500fe1a2802500e624cc20d403193ba260c0398996805f0edc018802f13e6260c57d89b715a500be0148025005e00a419383b7006200fc4cb89cb060a0c9c38d8409184e0f14028866b01ea035201fc02522c60082018cf55078a00c4802884712f100c6436897880331b7400c8030807b01a46b6403b97c604cc4d84035821e3072018c011005200945128359006205ac4b388450732458c8e4834d209a0cac196804719a20edc2128a0501e21eb414a80b905be1022018c03113e60ce41318aab003900c60128029005f0d6420d4029801a0edc01140258196009411080c1005e01442bd800d00b61c7c09b4025819603040888025005214bc0068031006a00ec52580f5147100ee017800d0182044401280290a5e00c401a806d00d603d455940359d22045a018c0c1005e013c60a80cb1faa04bc02886230076106c0114029818200bc0288f61087a03f2012c00d006203040178051022215ec01f8029006a3d84959843d004a13ec82d803d00220da42a2809500ee296434887990e3e40a2014c0c1008600fc018801d018200a4017805102223d8421e850109f6416c00886b525f20a1c022918525f90116088802f1ec200942bd92b314b20a8c3574043807e00a40608031005e0144088804f006a3d847ea843d0a0213ec02183bf076e25fc2ac838920b6004435a86cd25f21a2c2eb825516be08ca021c121007b032c0888a4914b203042168f61087a3f540178051009e15ec82d80110d9a1a44151821b146e00f201fc0c1008600fc54040439ec210f4060803f0196022427c403f805e3d8421e8fd5025e030467c8050807b014482d801101c2188c01d803d1c2627745a9904b156900c6018800d006a00fc060802f019600dc38d8fd5025e04447b08025087a15ec959805120b6004481b8a5919f60cfc02c8042807f00d4088802f00623d84012843d0af64acc006802901823f54028804f0092416c008903714b21b3401f817f04e20a0c120920f07f635fc6398d651a8e36a496080450ea2368c72481590c564ba201fcd95007e035c120910d04e604e46c84049806a3a440188fd5025e3d8421e800d0052030401780510222013c1c78d4301964a8482d8a590022185c02483b7139a486401e910d05da3622024c097015500f601d805101f208a408083d5156900c67b0800d087a03040178051009e032c7ea812f020e188a017cfd51ec2189c33280c7006200bc9434031805e37640178df1146e0304017803d009e04442b183430096181c0b58f6108b604bc0068049062a1b44018805d1b7205f40118d390836179c08940498af604442d680490b61012e05b81ff015e34aa01fc3fb241e362201ec0c1003a0e3c017928701820444017801d007a0d0c2b18df10af628dc01f818703da29ec7b0845b027e0444060857b226216ac7808dc7014a26cc18a8db71a4a16fc6dd403f818200bc088801d1be228dc7b0845b027e05140258df50b62123c1398dc7043e0a2c01f404b8222) (ReplayFast.packedGroup 5 0x2634705800f1666009c650803d03ba02848e1801c801f004459d801500be00240118b53068a0404157866b01ea195400780e7005d008e1a280110202005402f80090e3619ac07a87d6802b048400c4011865200441a48019021a4b52008c345002213447474011868a00cc00880351d1d0046011803306520e6400a8a25006200e48158029002100c60048023144a00cc1948399003200c41a44015804600cc00483990032462c4b380151d1e00c673f812f0452491402880f5003e00c200ac0092316260c1ea801480671c6c00487350d2a00cc028866b017500ce011871b00321ce41e28f1b05163a140c5905700020e640198011259203fc0b5812b0e620472019c71b0e720f14742818b1e361cd434a8399068a19dc301808f1c6601845df8967097e171406640318caa00be00486dd02d60c544f2837a8053002460e801315d9009e02f8535166500260048019003a19c43328029004e337c02880a3001a00641df8a7d1f2247da014c019077e00340288a8d189a2892013c0090ce219940108050801300641db80c516a2002460d4023877e0062010c0a30fe900660068017050d0056387801502621cb200ac70f0e5a1a5434c92b11c720042000c023077e0002004d18b13b500060068015006e00045598a810f8e3b3a000c00100520064008800906ca0a3c06940098032004400a8029004e000401285e3004600dc3938a19144a05e41ac80090b8a036404c40198002009401383290032458c5124019800200540128329004204cc94e822900320142014c037004a45a47478000804f00a401389b0805300dc4ed40278002009400a80230a6a26ec4b3883b003a0e3c013801101de032450483c51d0a062c07b81290ffa00a2013c0870001008e012802700460004194800d006619ac02880cb00ad00a62b8929d22f609d4110843d00a200c41568010804f009c01080cb1449009e0008015004600bc0138535006600c401480108063303c263844919a200c2014c07100520142017c001005e008e00680228067003400a85e3004e00cc5408a8d014e04a4034856f01621ffa019c001002a178c3938027006e0d0c01980110076002402080cb0259010603181c91375002609480f300d234c4685859724ae1ffc27c8591038203a409a84bf098617842b787f100121d7c0c59223013d00ee5f180f3007e02f4045403380020ca4019803b069100fe02882150fe900ce00a8027000201c400a8037004e08543ff8e590ce9009e0068001006e2acc013802f8e3603dc0c58cd71d09009e00a800d006e2acc0008329069204bc1cc8b89068e2fe40128c1b02520074013866b00a2)) (q (ReplayFast.packedGroup 4 0x23b401088e88053028c6c7400f801e02fa013c00f018500060168000804702d4000401f801e157a00ecd070001006e82f80008033003c4874017801e243200ac8b50017002c00980011a0e24aa005c00d00023b7c1c280010016000c00b80151a0e001a00bc001005a2a3c000802d15de00040168016802b003c00080631a0e01f4474400b801e000400a806303c2178c0058d07001e00040068a8f03fe053c4608cdd070a106c577400b8002002c33980e4801700542f1800d003200043378385070e002a00cc00100322a2c5758d070baa106a00cc001006e2a3c57780179a0e0c9c69b4015801a0014007806303c2005c40a8014802f003c03181e10bc6005c00c400b801e002a00cc001001e018c906840b16720f1419c83851f9e002e2ea800a802f003c000806303c203ea00ac00f00c62bac52780671852020c4f540138cd20002008c6730001003e8528000801700340ff8c87029e3372004c65d000100163378001804a032c00780090dba003400580010036001452e400b801a032c002800b001e002436e80510196001452e8a8d00364bb46c7816b0cbe01ec53e803e8017032c006800f14ba002436e800b156a006400f801314a9003e00c800f0022005c1df89fa801f0abc002800f00222cec8b0898c801f004400a80091676) (q (ReplayFast.packedGroup 3 0xc477800f000a01f4003400f803a000c4a6400b804a24b2002c0090006007400b4003804a000c00a80050022004c00e8007125e251405192571179000e01280150022004c00d801d0042000c39380110026006c00e8007003e00744b680228007005400880030016178c017400b804a004c00e80268007009400e80290016000c07a800f0be500560028011002a03cc00c802d005200be009801d127600044a4402d80220054009801b003a1c9c014801f803e459a00cc0130036007400388f1127e000400c8952802b007400a400b804a00040054007803a001a00cc94500fa006200ac0250029002e00589bc8043) (ReplayFast.packedGroup 1 0x8800d002600240018001003a002a000c003000a00744a18001000600ac49e4005803600740018943003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30911 : (runProg 6 (evenMask 217) (s30911,get4 s30911 0) p30911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h60 h61 h64 h78 h84 h94 h107 h108 h111 h116
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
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
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s30911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z808 u78 78),Z5239,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1604,Z5767,Z1604,Z1604⟩,(R u57 Z2509 57)⟩,⟨⟨(R u84 Z186 84),(R Z4508 u60 60),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1013 84),(R Z5371 u60 60),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1790 u43 43),Z6887,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z364 71),(R (R Z4824 u12 12) u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1191,Z5495,Z1191,Z1191⟩,⟨Z1963,(R (R Z7253 u28 28) u108 108),Z1963,Z1963⟩,(R u121 Z2956 121)⟩,⟨⟨Z593,(R Z4958 u78 78),Z593,Z593⟩,⟨Z1426,Z5642,Z1426,Z1426⟩,⟨(R u121 Z2119 121),(R Z7701 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4024 u12 12),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,Z5272,Z864,Z864⟩,⟨Z1659,Z5818,Z1659,Z1659⟩,(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨⟨Z269,Z4699,Z269,Z269⟩,⟨Z1064,Z5400,Z1064,Z1064⟩,⟨Z1829,Z6920,Z1829,Z1829⟩,Z2832⟩,⟨⟨(R u65 Z422 65),(R (R Z4847 u12 12) u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1228,Z5522,Z1228,Z1228⟩,⟨(R u7 Z1997 7),Z7369,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z649 u78 78),(R Z4996 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5667,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7775,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4235,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z905 84),Z5302,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1720,(R Z5845 u60 60),Z1720,Z1720⟩,(R u116 Z2649 116)⟩,⟨⟨(R u7 Z314 7),(R (R Z4750 u12 12) u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1103,Z5425,Z1103,Z1103⟩,⟨Z1873,(R Z7005 u108 108),Z1873,Z1873⟩,Z2860⟩,⟨⟨Z476,(R (R Z4887 u12 12) u60 60),Z476,Z476⟩,⟨(R u121 Z1280 121),(R Z5564 u60 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2055,(R Z7522 u28 28),Z2055,Z2055⟩,Z3318⟩,⟨⟨(R u7 Z714 7),(R Z5031 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5694,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4415 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z950 84),Z5344,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1751,Z6725,Z1751,Z1751⟩,(R u116 Z2703 116)⟩,⟨⟨(R u71 Z332 71),(R Z4798 u12 12),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),Z5453,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1920,(R Z7078 u108 108),Z1920,Z1920⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u107 Z523 107),(R Z4931 u78 78),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5596 u60 60),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2076,(R Z7596 u28 28),Z2076,Z2076⟩,Z3375⟩,⟨⟨Z774,Z5201,Z774,Z774⟩,⟨Z1584,Z5713,Z1584,Z1584⟩,(R Z2427 u43 43),Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3927,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z5248,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5772 u60 60),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2538 121)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4583 u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1017 84),Z5377,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u107 Z1799 107),(R Z6891 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2764⟩,⟨⟨(R u71 Z368 71),(R Z4830 u12 12),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1203 u20 20),Z5502,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7295,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z598 u108 108),(R Z4971 u78 78),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1431 84),(R Z5650 u60 60),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2126 121),(R Z7736 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4048 u12 12),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,Z5285,Z882,Z882⟩,⟨(R u65 Z1689 65),Z5824,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2611 u118 118) u122 122)⟩,⟨⟨(R Z294 u78 78),(R Z4716 u60 60),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1073,(R Z5406 u60 60),Z1073,Z1073⟩,⟨Z1845,Z6934,Z1845,Z1845⟩,Z2842⟩,⟨⟨(R u65 Z430 65),(R Z4861 u12 12),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),Z5528,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2016 71),(R Z7444 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3231⟩,⟨⟨Z654,(R (R Z5000 u60 60) u78 78),Z654,Z654⟩,⟨(R u94 Z1479 94),Z5671,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u111 111),(R Z7787 u108 108),(R (R (R u107 Z2236 107) u108 108) u111 111),(R (R (R u107 Z2236 107) u108 108) u111 111)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4251,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z915,Z5309,Z915,Z915⟩,⟨Z1729,(R Z5855 u60 60),Z1729,Z1729⟩,Z2658⟩,⟨⟨(R u71 Z318 71),(R (R Z4782 u12 12) u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 Z1110 94),Z5433,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1885,(R Z7023 u108 108),Z1885,Z1885⟩,Z2865⟩,⟨⟨Z486,(R Z4893 u12 12),Z486,Z486⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5576,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2061,(R Z7535 u108 108),Z2061,Z2061⟩,Z3323⟩,⟨⟨(R u7 Z722 7),(R Z5038 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1555,Z5698,Z1555,Z1555⟩,(R (R (R Z2342 u110 110) u111 111) u125 125),Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4437,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5352,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1757,(R Z6839 u28 28),Z1757,Z1757⟩,(R u116 (R u84 Z2707 84) 116)⟩,⟨⟨(R u7 Z336 7),(R Z4803 u12 12),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),Z5466,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1924,(R Z7129 u28 28),Z1924,Z1924⟩,(R u116 Z2910 116)⟩,⟨⟨(R u107 Z535 107),(R Z4936 u78 78),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1379,Z5610,Z1379,Z1379⟩,⟨Z2080,Z7604,Z2080,Z2080⟩,Z3384⟩,⟨⟨Z782,Z5208,Z782,Z782⟩,⟨Z1589,(R Z5736 u60 60),Z1589,Z1589⟩,Z2463,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3976 u12 12) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z5256 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u94 Z1634 94),Z5776,(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R u121 Z2547 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4644 u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1038,Z5391,Z1038,Z1038⟩,⟨Z1814,Z6895,Z1814,Z1814⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z387,(R (R Z4836 u12 12) u60 60),Z387,Z387⟩,⟨(R u84 Z1215 84),Z5509,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1984 7),(R Z7303 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3033 57)⟩,⟨⟨Z618,(R Z4981 u78 78),Z618,Z618⟩,⟨(R u84 Z1438 84),Z5656,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7749 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4076 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z887 u20 20),Z5289,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1698 65),(R Z5830 u60 60),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2635 u52 52) u179 179)⟩,⟨⟨(R Z298 u78 78),(R (R Z4738 u12 12) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1077,Z5414,Z1077,Z1077⟩,⟨Z1851,(R Z6961 u28 28),Z1851,Z1851⟩,Z2850⟩,⟨⟨Z447,(R (R Z4866 u12 12) u60 60),Z447,Z447⟩,⟨(R u121 Z1265 121),Z5532,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2041,Z7456,Z2041,Z2041⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5010 u60 60) u78 78),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1487,Z5683,Z1487,Z1487⟩,⟨(R (R (R u107 Z2240 107) u108 108) u111 111),(R Z7793 u108 108),(R (R (R u107 Z2240 107) u108 108) u111 111),(R (R (R u107 Z2240 107) u108 108) u111 111)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4303,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),Z5319,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1735,(R Z5862 u60 60),Z1735,Z1735⟩,(R u116 Z2694 116)⟩,⟨⟨(R u71 Z322 71),(R Z4789 u12 12),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1125 u118 118),Z5438,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1897,Z7055,Z1897,Z1897⟩,Z2872⟩,⟨⟨Z490,(R (R Z4901 u12 12) u60 60),Z490,Z490⟩,⟨(R u94 Z1319 94),(R Z5584 u60 60),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2068,(R Z7578 u28 28),Z2068,Z2068⟩,Z3351⟩,⟨⟨(R u71 Z736 71),(R (R Z5045 u60 60) u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1562,Z5702,Z1562,Z1562⟩,Z2403,Z3649⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4471,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5358,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1761,Z6849,Z1761,Z1761⟩,(R u116 (R u84 Z2711 84) 116)⟩,⟨⟨(R u7 Z340 7),(R Z4810 u12 12),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),Z5481,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1937,(R (R Z7134 u28 28) u111 111),Z1937,Z1937⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z574,(R Z4944 u78 78),Z574,Z574⟩,⟨Z1390,Z5626,Z1390,Z1390⟩,⟨(R u57 Z2089 57),Z7655,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3390⟩,⟨⟨Z794,Z5218,Z794,Z794⟩,⟨Z1594,(R Z5741 u60 60),Z1594,Z1594⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3992 u12 12),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R Z5266 u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1640,(R Z5784 u60 60),Z1640,Z1640⟩,Z2556⟩,⟨⟨Z247,(R Z4668 u60 60),Z247,Z247⟩,⟨Z1049,(R Z5395 u60 60),Z1049,Z1049⟩,⟨Z1822,Z6900,Z1822,Z1822⟩,Z2827⟩,⟨⟨(R u1 Z398 1),(R Z4842 u12 12),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,Z5515,Z1222,Z1222⟩,⟨(R u7 Z1992 7),(R Z7343 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3055 121)⟩,⟨⟨Z641,(R Z4991 u78 78),Z641,Z641⟩,⟨Z1447,Z5660,Z1447,Z1447⟩,⟨Z2171,(R Z7762 u28 28),Z2171,Z2171⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4115 u60 60) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,(R Z5296 u60 60),Z897,Z897⟩,⟨(R u65 Z1704 65),(R Z5837 u60 60),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 Z2644 116)⟩,⟨⟨(R u7 Z306 7),(R (R Z4744 u12 12) u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5419,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1860 116),(R Z6988 u108 108),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2854⟩,⟨⟨(R Z462 u12 12),(R (R Z4881 u12 12) u60 60),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1274 121),Z5548,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2047,Z7482,Z2047,Z2047⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨Z705,(R Z5017 u78 78),Z705,Z705⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5687,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R (R Z2266 u12 12) u43 43) u60 60),(R Z7845 u108 108),(R (R (R Z2266 u12 12) u43 43) u60 60),(R (R (R Z2266 u12 12) u43 43) u60 60)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4364 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z944 84),Z5328,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1744,(R Z5869 u60 60),Z1744,Z1744⟩,(R u116 Z2698 116)⟩,⟨⟨(R u71 Z327 71),(R Z4794 u12 12),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),Z5448,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1903,(R Z7064 u108 108),Z1903,Z1903⟩,Z2876⟩,⟨⟨(R Z514 u12 12),(R Z4925 u78 78),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1338 u122 122),Z5590,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2072,(R Z7591 u28 28),Z2072,Z2072⟩,Z3357⟩,⟨⟨(R u71 Z748 71),(R (R Z5052 u60 60) u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1577,Z5706,Z1577,Z1577⟩,(R Z2423 u43 43),Z3670⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4485,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5362,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1765,Z6877,Z1765,Z1765⟩,Z2735⟩,⟨⟨(R u7 Z344 7),(R Z4814 u12 12),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R Z5486 u60 60),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7173,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u57 Z2946 57)⟩,⟨⟨Z580,(R Z4948 u78 78),Z580,Z580⟩,⟨(R u84 Z1422 84),(R Z5636 u60 60),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2102 57),(R Z7688 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3420⟩,⟨⟨Z804,Z5227,Z804,Z804⟩,⟨Z1600,(R Z5750 u60 60),Z1600,Z1600⟩,(R (R (R Z2504 u110 110) u111 111) u128 128),Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z810 u78 78),Z5243,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1605,Z5768,Z1605,Z1605⟩,(R u57 Z2512 57)⟩,⟨⟨(R u84 Z187 84),Z4535,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5372,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1791 u43 43),Z6888,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2757⟩,⟨⟨(R u71 Z365 71),(R Z4825 u12 12),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1196,(R Z5497 u60 60),Z1196,Z1196⟩,⟨(R (R Z1971 u110 110) u118 118),Z7258,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z595 u108 108),(R (R Z4964 u60 60) u78 78),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1428 84),(R Z5645 u60 60),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7704,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4028 u12 12),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z869,Z5273,Z869,Z869⟩,⟨(R u1 Z1663 1),Z5820,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨Z270,(R Z4703 u60 60),Z270,Z270⟩,⟨Z1067,(R Z5401 u60 60),Z1067,Z1067⟩,⟨Z1831,(R Z6922 u28 28),Z1831,Z1831⟩,Z2834⟩,⟨⟨(R u65 Z424 65),(R Z4848 u12 12),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1232,Z5524,Z1232,Z1232⟩,⟨(R u71 Z2007 71),Z7383,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R Z650 u78 78),(R Z4997 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5668,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7777,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4243,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z906 84),Z5303,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1723,(R Z5848 u60 60),Z1723,Z1723⟩,Z2651⟩,⟨⟨(R u7 Z315 7),(R Z4772 u12 12),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1105,Z5426,Z1105,Z1105⟩,⟨Z1874,Z7008,Z1874,Z1874⟩,Z2862⟩,⟨⟨Z480,(R Z4889 u12 12),Z480,Z480⟩,⟨Z1282,(R Z5570 u60 60),Z1282,Z1282⟩,⟨Z2057,(R Z7526 u28 28),Z2057,Z2057⟩,Z3319⟩,⟨⟨(R u7 Z716 7),(R Z5033 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u94 (R Z1547 u78 78) 94),Z5695,(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4416 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z952 84),Z5345,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1752,(R Z6738 u28 28),Z1752,Z1752⟩,(R u116 Z2704 116)⟩,⟨⟨(R u71 Z333 71),(R Z4799 u12 12),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),Z5454,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1921,(R Z7085 u28 28),Z1921,Z1921⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u107 Z526 107),(R Z4932 u78 78),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1372,Z5597,Z1372,Z1372⟩,⟨Z2077,Z7597,Z2077,Z2077⟩,Z3376⟩,⟨⟨Z778,Z5202,Z778,Z778⟩,⟨Z1585,(R Z5715 u60 60),Z1585,Z1585⟩,Z2454,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3955,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z5250,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5773,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2541 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4584 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z5379,Z1023,Z1023⟩,⟨(R u107 Z1802 107),Z6892,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u71 Z369 71),(R Z4832 u12 12),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1205 u20 20),(R Z5504 u60 60),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7296,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z599,(R Z4972 u78 78),Z599,Z599⟩,⟨(R u84 Z1434 84),(R Z5652 u60 60),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2128 121),(R (R Z7737 u28 28) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4055 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,Z5286,Z883,Z883⟩,⟨(R u65 Z1692 65),Z5825,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2613⟩,⟨⟨(R Z295 u78 78),(R Z4724 u60 60),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1074,Z5407,Z1074,Z1074⟩,⟨(R u116 Z1847 116),Z6937,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2843⟩,⟨⟨(R u65 Z431 65),(R Z4862 u12 12),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),Z5529,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2019 71),(R Z7448 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z657,(R Z5002 u78 78),Z657,Z657⟩,⟨(R u94 Z1481 94),Z5680,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R (R u107 Z2237 107) u108 108) u111 111),(R Z7788 u111 111),(R (R (R u107 Z2237 107) u108 108) u111 111),(R (R (R u107 Z2237 107) u108 108) u111 111)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4263,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R Z5310 u60 60),Z917,Z917⟩,⟨Z1731,(R Z5858 u60 60),Z1731,Z1731⟩,Z2659⟩,⟨⟨(R u71 Z319 71),(R Z4784 u12 12),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,Z5435,Z1114,Z1114⟩,⟨Z1893,Z7037,Z1893,Z1893⟩,Z2866⟩,⟨⟨(R Z487 u78 78),(R (R Z4896 u12 12) u60 60),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5579 u60 60),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2062,Z7538,Z2062,Z2062⟩,Z3326⟩,⟨⟨(R u7 Z723 7),(R (R Z5040 u60 60) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1556,Z5699,Z1556,Z1556⟩,(R (R (R Z2344 u110 110) u111 111) u125 125),Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4451,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1001 84),Z5353,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1758,(R Z6841 u28 28),Z1758,Z1758⟩,(R u116 (R u84 Z2708 84) 116)⟩,⟨⟨(R u7 Z337 7),(R Z4805 u12 12),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),Z5470,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1925,(R Z7130 u28 28),Z1925,Z1925⟩,(R u116 Z2911 116)⟩,⟨⟨(R u107 Z538 107),(R Z4940 u78 78),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1386,(R Z5615 u60 60),Z1386,Z1386⟩,⟨Z2081,(R Z7639 u108 108),Z2081,Z2081⟩,Z3385⟩,⟨⟨(R Z783 u12 12),Z5212,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1590,Z5738,Z1590,Z1590⟩,Z2472,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3983 u12 12),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),Z5257,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u94 Z1635 94),(R Z5777 u60 60),(R u94 Z1635 94),(R u94 Z1635 94)⟩,(R u121 Z2548 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4655,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1041,Z5392,Z1041,Z1041⟩,⟨Z1818,Z6896,Z1818,Z1818⟩,(R Z2771 u125 125)⟩,⟨⟨(R u1 Z389 1),(R Z4837 u12 12),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1219 84),Z5511,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1986 7),Z7308,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3045 121)⟩,⟨⟨Z620,(R Z4983 u78 78),Z620,Z620⟩,⟨Z1439,Z5657,Z1439,Z1439⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7754 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3472⟩⟩,⟨⟨⟨Z35,(R Z4103 u78 78),Z35,Z35⟩,⟨(R Z888 u20 20),(R Z5290 u60 60),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1700 65),Z5831,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 Z2640 116)⟩,⟨⟨(R u7 Z302 7),(R (R Z4739 u12 12) u78 78),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1079,(R Z5415 u60 60),Z1079,Z1079⟩,⟨(R u116 Z1854 116),Z6965,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2851⟩,⟨⟨Z459,(R Z4867 u12 12),Z459,Z459⟩,⟨(R u121 Z1268 121),(R Z5540 u60 60),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2042,(R Z7457 u108 108),Z2042,Z2042⟩,Z3255⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5011 u78 78),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1490,Z5684,Z1490,Z1490⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7808 u108 108),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4305 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z941 u20 20),Z5324,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1737,(R Z5864 u60 60),Z1737,Z1737⟩,(R u116 Z2695 116)⟩,⟨⟨(R u71 Z324 71),(R Z4791 u12 12),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1129,(R Z5441 u60 60),Z1129,Z1129⟩,⟨Z1899,Z7056,Z1899,Z1899⟩,Z2873⟩,⟨⟨(R Z491 u78 78),(R Z4902 u12 12),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u94 Z1320 94),(R Z5586 u60 60),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2069,(R Z7588 u28 28),Z2069,Z2069⟩,Z3352⟩,⟨⟨(R u71 Z739 71),(R Z5046 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1563,(R Z5703 u60 60),Z1563,Z1563⟩,Z2404,Z3651⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4473,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5359,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1762,Z6851,Z1762,Z1762⟩,(R u116 (R u84 Z2712 84) 116)⟩,⟨⟨(R u7 Z341 7),(R (R Z4811 u12 12) u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),Z5482,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7136 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u57 Z2939 57)⟩,⟨⟨Z575,(R Z4945 u78 78),Z575,Z575⟩,⟨Z1391,Z5627,Z1391,Z1391⟩,⟨(R u57 Z2091 57),Z7659,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3412⟩,⟨⟨Z801,(R Z5220 u60 60),Z801,Z801⟩,⟨Z1595,Z5742,Z1595,Z1595⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3996 u12 12),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z5267,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u94 Z1644 94),(R Z5786 u60 60),(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2560⟩,⟨⟨Z265,Z4675,Z265,Z265⟩,⟨Z1053,Z5396,Z1053,Z1053⟩,⟨Z1823,Z6901,Z1823,Z1823⟩,Z2828⟩,⟨⟨(R u65 Z415 65),(R Z4843 u12 12),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1225 84),Z5516,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1993 7),(R Z7357 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨Z644,(R Z4992 u78 78),Z644,Z644⟩,⟨Z1461,(R Z5661 u60 60),Z1461,Z1461⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7769,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4116 u60 60) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z899,Z5298,Z899,Z899⟩,⟨Z1706,Z5838,Z1706,Z1706⟩,(R u116 Z2645 116)⟩,⟨⟨(R u7 Z308 7),(R (R Z4745 u12 12) u78 78),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5421,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1863 116),(R Z6992 u28 28),(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2855⟩,⟨⟨(R Z464 u12 12),(R Z4883 u12 12),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5549 u60 60),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2052,(R Z7491 u28 28),Z2052,Z2052⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u7 Z707 7),(R (R Z5019 u60 60) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5689,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R (R Z2267 u12 12) u43 43) u60 60),(R Z7847 u111 111),(R (R (R Z2267 u12 12) u43 43) u60 60),(R (R (R Z2267 u12 12) u43 43) u60 60)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4403,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z945 84),Z5337,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1746,(R Z5871 u60 60),Z1746,Z1746⟩,(R u116 (R u84 Z2699 84) 116)⟩,⟨⟨(R u71 Z329 71),(R Z4795 u12 12),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),Z5449,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1905,Z7070,Z1905,Z1905⟩,Z2877⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4926 u78 78),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1341,Z5592,Z1341,Z1341⟩,⟨Z2073,(R Z7592 u28 28),Z2073,Z2073⟩,Z3359⟩,⟨⟨(R Z754 u111 111),(R (R Z5054 u60 60) u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1579,(R Z5707 u60 60),Z1579,Z1579⟩,(R Z2424 u43 43),Z3689⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4487,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1010 84),Z5367,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1787 u43 43),Z6884,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z361 71),(R Z4816 u12 12),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),(R Z5492 u60 60),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1951,(R Z7178 u28 28),Z1951,Z1951⟩,(R u57 Z2947 57)⟩,⟨⟨Z583,(R (R Z4950 u60 60) u78 78),Z583,Z583⟩,⟨Z1423,Z5637,Z1423,Z1423⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z7693 u28 28) u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3422⟩,⟨⟨(R Z805 u78 78),(R Z5233 u60 60),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1601,(R Z5752 u60 60),Z1601,Z1601⟩,(R (R (R Z2505 u108 108) u111 111) u128 128),Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R Z5245 u60 60),Z811,Z811⟩,⟨Z1606,Z5769,Z1606,Z1606⟩,(R u57 Z2518 57)⟩,⟨⟨Z189,(R Z4548 u60 60),Z189,Z189⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5375,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u107 Z1793 107),Z6889,(R u107 Z1793 107),(R u107 Z1793 107)⟩,Z2758⟩,⟨⟨(R u71 Z366 71),(R Z4826 u12 12),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1197,Z5498,Z1197,Z1197⟩,⟨(R Z1973 u118 118),Z7293,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z596 u108 108),(R Z4965 u78 78),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1429 84),Z5646,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7733 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4036 u12 12),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z871,(R Z5275 u60 60),Z871,Z871⟩,⟨(R u1 Z1666 1),(R Z5821 u60 60),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 Z2589 116)⟩,⟨⟨Z271,(R Z4704 u60 60),Z271,Z271⟩,⟨Z1070,Z5403,Z1070,Z1070⟩,⟨Z1833,Z6923,Z1833,Z1833⟩,Z2836⟩,⟨⟨(R u65 Z427 65),(R (R Z4857 u12 12) u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,Z5526,Z1235,Z1235⟩,⟨(R u71 Z2010 71),Z7391,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,⟨⟨Z651,(R Z4998 u78 78),Z651,Z651⟩,⟨(R u94 Z1475 94),Z5669,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u107 Z2230 107),(R Z7778 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4245 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z909,(R Z5305 u60 60),Z909,Z909⟩,⟨Z1724,(R Z5850 u60 60),Z1724,Z1724⟩,Z2655⟩,⟨⟨(R u7 Z316 7),(R Z4774 u12 12),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u94 Z1107 94),(R Z5429 u60 60),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1876,Z7016,Z1876,Z1876⟩,Z2863⟩,⟨⟨Z481,(R Z4891 u12 12),Z481,Z481⟩,⟨Z1288,Z5571,Z1288,Z1288⟩,⟨Z2058,Z7531,Z2058,Z2058⟩,Z3321⟩,⟨⟨(R u7 Z719 7),(R (R Z5034 u60 60) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,(R Z5696 u60 60),Z1553,Z1553⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4424,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,Z5346,Z969,Z969⟩,⟨Z1755,(R Z6769 u28 28),Z1755,Z1755⟩,(R u116 (R u84 Z2705 84) 116)⟩,⟨⟨Z334,(R Z4800 u12 12),Z334,Z334⟩,⟨(R u7 Z1148 7),Z5458,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1922,(R Z7097 u28 28),Z1922,Z1922⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u107 Z529 107),(R Z4933 u78 78),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1373,(R Z5606 u60 60),Z1373,Z1373⟩,⟨Z2078,Z7600,Z2078,Z2078⟩,Z3380⟩,⟨⟨(R Z779 u12 12),Z5204,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1586,Z5716,Z1586,Z1586⟩,Z2459,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3973 u12 12) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z5252,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5774,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R u121 Z2542 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4631,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1024,(R Z5380 u60 60),Z1024,Z1024⟩,⟨(R u107 Z1805 107),Z6893,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u71 Z370 71),(R Z4833 u12 12),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1207 u20 20),(R Z5506 u60 60),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1977,(R Z7297 u28 28),Z1977,Z1977⟩,(R u57 Z3029 57)⟩,⟨⟨Z609,(R (R Z4977 u60 60) u78 78),Z609,Z609⟩,⟨(R u84 Z1435 84),Z5653,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2136,(R Z7740 u28 28),Z2136,Z2136⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4064 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z5287,Z884,Z884⟩,⟨(R u65 Z1694 65),(R Z5826 u60 60),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2632⟩,⟨⟨Z296,(R Z4732 u60 60),Z296,Z296⟩,⟨Z1075,(R Z5410 u60 60),Z1075,Z1075⟩,⟨Z1848,(R Z6942 u108 108),Z1848,Z1848⟩,Z2848⟩,⟨⟨Z436,(R Z4863 u12 12),Z436,Z436⟩,⟨(R u57 Z1245 57),(R Z5530 u60 60),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2022 71),(R (R Z7449 u28 28) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨Z663,(R Z5007 u78 78),Z663,Z663⟩,⟨Z1484,Z5681,Z1484,Z1484⟩,⟨(R (R (R u107 Z2238 107) u108 108) u111 111),Z7790,(R (R (R u107 Z2238 107) u108 108) u111 111),(R (R (R u107 Z2238 107) u108 108) u111 111)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4265,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z935,(R Z5312 u60 60),Z935,Z935⟩,⟨Z1732,Z5859,Z1732,Z1732⟩,Z2665⟩,⟨⟨(R u71 Z320 71),(R Z4786 u12 12),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u94 Z1116 94),Z5436,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1894,Z7053,Z1894,Z1894⟩,Z2868⟩,⟨⟨(R Z488 u78 78),(R Z4897 u12 12),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5580,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2064,(R Z7568 u28 28),Z2064,Z2064⟩,Z3327⟩,⟨⟨(R u7 Z725 7),(R Z5042 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1557,(R Z5700 u60 60),Z1557,Z1557⟩,(R (R Z2346 u110 110) u125 125),Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4464 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1002 84),Z5355,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1759,(R Z6843 u28 28),Z1759,Z1759⟩,(R u116 Z2709 116)⟩,⟨⟨(R u7 Z338 7),(R Z4807 u12 12),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),(R Z5471 u60 60),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1928,(R Z7132 u28 28),Z1928,Z1928⟩,Z2914⟩,⟨⟨Z540,(R Z4941 u78 78),Z540,Z540⟩,⟨Z1388,Z5616,Z1388,Z1388⟩,⟨Z2082,(R Z7647 u28 28),Z2082,Z2082⟩,Z3386⟩,⟨⟨Z790,Z5214,Z790,Z790⟩,⟨Z1591,Z5739,Z1591,Z1591⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3984 u12 12),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z5263,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1637,Z5778,Z1637,Z1637⟩,(R u121 Z2550 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4661,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,Z5393,Z1044,Z1044⟩,⟨Z1819,(R Z6897 u108 108),Z1819,Z1819⟩,Z2825⟩,⟨⟨(R u1 Z392 1),(R Z4839 u12 12),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1220 84),Z5513,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1987 7),Z7309,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z621,(R Z4984 u78 78),Z621,Z621⟩,⟨(R u84 Z1440 84),Z5658,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z7759 u28 28) u108 108),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4111 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z892 84),Z5293,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1701 65),(R Z5833 u60 60),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 Z2642 116)⟩,⟨⟨(R u7 Z303 7),(R (R Z4741 u12 12) u78 78),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1082,(R Z5417 u60 60),Z1082,Z1082⟩,⟨(R u116 Z1856 116),Z6976,(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2852⟩,⟨⟨Z460,(R Z4877 u12 12),Z460,Z460⟩,⟨(R u121 Z1270 121),Z5544,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2044,(R Z7458 u111 111),Z2044,Z2044⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5015 u78 78),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1499 u125 125),(R Z5685 u60 60),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2253,Z7826,Z2253,Z2253⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4307 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z942 u20 20),(R Z5325 u60 60),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1740,(R Z5866 u60 60),Z1740,Z1740⟩,(R u116 (R u84 Z2696 84) 116)⟩,⟨⟨(R u71 Z325 71),(R Z4792 u12 12),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),Z5444,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1900,Z7057,Z1900,Z1900⟩,Z2874⟩,⟨⟨(R Z492 u78 78),(R (R Z4903 u12 12) u60 60),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u94 Z1326 94),Z5587,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2070,(R Z7589 u28 28),Z2070,Z2070⟩,Z3353⟩,⟨⟨(R u71 Z742 71),(R Z5047 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1566,Z5704,Z1566,Z1566⟩,Z2405,Z3663⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4475,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1007 84),Z5360,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1763,(R Z6852 u108 108),Z1763,Z1763⟩,(R u116 Z2713 116)⟩,⟨⟨(R u7 Z342 7),(R Z4812 u12 12),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),Z5483,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7144,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u57 Z2940 57)⟩,⟨⟨Z577,(R Z4946 u78 78),Z577,Z577⟩,⟨Z1392,Z5629,Z1392,Z1392⟩,⟨(R u57 Z2093 57),Z7660,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3413⟩,⟨⟨Z802,Z5221,Z802,Z802⟩,⟨Z1597,(R Z5745 u60 60),Z1597,Z1597⟩,(R (R (R (R Z2501 u108 108) u110 110) u111 111) u128 128),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4012 u12 12),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z5270,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u94 Z1646 94),(R Z5788 u60 60),(R u94 Z1646 94),(R u94 Z1646 94)⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨Z267,Z4683,Z267,Z267⟩,⟨Z1056,Z5397,Z1056,Z1056⟩,⟨Z1825,Z6918,Z1825,Z1825⟩,Z2829⟩,⟨⟨(R u65 Z418 65),(R Z4844 u12 12),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1226 84),(R Z5519 u60 60),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1995 7),Z7362,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3057 121)⟩,⟨⟨(R Z646 u78 78),(R Z4994 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5664,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7771,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4195,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z903 84),Z5299,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1712,Z5839,Z1712,Z1712⟩,(R u116 Z2646 116)⟩,⟨⟨(R u7 Z309 7),(R (R Z4748 u12 12) u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5423,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z1866 u108 108),(R Z6996 u28 28),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2856⟩,⟨⟨Z469,(R Z4884 u12 12),Z469,Z469⟩,⟨(R u121 Z1277 121),Z5550,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2053,(R Z7508 u108 108),Z2053,Z2053⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u7 Z710 7),(R Z5020 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z5691 u60 60),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,Z2295,Z3606⟩⟩,⟨⟨⟨Z87,Z4408,Z87,Z87⟩,⟨(R u84 Z947 84),(R Z5338 u60 60),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1749,(R Z5872 u60 60),Z1749,Z1749⟩,(R u116 (R u84 Z2701 84) 116)⟩,⟨⟨(R u71 Z330 71),(R Z4796 u12 12),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),Z5451,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1914,(R Z7072 u28 28),Z1914,Z1914⟩,Z2878⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4927 u78 78),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1358,Z5593,Z1358,Z1358⟩,⟨Z2074,(R (R Z7593 u28 28) u108 108),Z2074,Z2074⟩,Z3372⟩,⟨⟨Z758,(R (R Z5056 u60 60) u78 78),Z758,Z758⟩,⟨Z1580,Z5709,Z1580,Z1580⟩,Z2425,Z3690⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4488,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5368,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1788,Z6885,Z1788,Z1788⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z362 71),(R Z4819 u12 12),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z5493,Z1182,Z1182⟩,⟨Z1954,(R Z7217 u28 28),Z1954,Z1954⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z584,(R Z4951 u78 78),Z584,Z584⟩,⟨Z1424,Z5639,Z1424,Z1424⟩,⟨(R u121 Z2115 121),Z7697,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3424⟩,⟨⟨(R Z806 u78 78),Z5234,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1602,Z5765,Z1602,Z1602⟩,(R (R (R Z2506 u108 108) u110 110) u128 128),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z5247,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1614,Z5771,Z1614,Z1614⟩,(R u121 Z2535 121)⟩,⟨⟨Z194,Z4571,Z194,Z194⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5376,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u107 Z1796 107),Z6890,(R u107 Z1796 107),(R u107 Z1796 107)⟩,Z2761⟩,⟨⟨(R u71 Z367 71),(R Z4828 u12 12),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1202,(R Z5501 u60 60),Z1202,Z1202⟩,⟨(R (R Z1974 u110 110) u118 118),Z7294,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z597 u108 108),(R Z4967 u78 78),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1430,(R Z5648 u60 60),Z1430,Z1430⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7734 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4044 u12 12) u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z873,Z5276,Z873,Z873⟩,⟨(R u1 Z1672 1),Z5823,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u116 Z2602 116)⟩,⟨⟨Z286,Z4707,Z286,Z286⟩,⟨Z1072,Z5404,Z1072,Z1072⟩,⟨Z1836,(R Z6928 u108 108),Z1836,Z1836⟩,Z2838⟩,⟨⟨(R u65 Z428 65),(R Z4860 u12 12),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),Z5527,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2013 71),(R Z7413 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3211⟩,⟨⟨Z653,(R Z4999 u78 78),Z653,Z653⟩,⟨(R u94 Z1476 94),(R Z5670 u60 60),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u107 Z2235 107),Z7781,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4248 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z910,(R Z5308 u60 60),Z910,Z910⟩,⟨Z1726,(R Z5852 u60 60),Z1726,Z1726⟩,Z2656⟩,⟨⟨(R u7 Z317 7),(R Z4779 u12 12),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1108,Z5431,Z1108,Z1108⟩,⟨Z1879,Z7022,Z1879,Z1879⟩,Z2864⟩,⟨⟨Z482,(R (R Z4892 u12 12) u60 60),Z482,Z482⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5575 u60 60),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2059,Z7534,Z2059,Z2059⟩,Z3322⟩,⟨⟨(R u7 Z720 7),(R Z5035 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1554,Z5697,Z1554,Z1554⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4431,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z998 84),(R Z5350 u60 60),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1756,(R Z6808 u28 28),Z1756,Z1756⟩,(R u116 Z2706 116)⟩,⟨⟨(R u7 Z335 7),(R Z4801 u12 12),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R Z5462 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1923,(R Z7128 u28 28),Z1923,Z1923⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z531,(R (R Z4935 u60 60) u78 78),Z531,Z531⟩,⟨Z1375,Z5609,Z1375,Z1375⟩,⟨Z2079,(R Z7601 u108 108),Z2079,Z2079⟩,Z3382⟩,⟨⟨(R Z780 u12 12),(R Z5206 u60 60),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1588,(R Z5730 u60 60),Z1588,Z1588⟩,Z2461,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3975 u12 12) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),Z5253,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5775,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2544 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4643 u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,Z5381,Z1032,Z1032⟩,⟨(R u107 Z1808 107),Z6894,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z386,(R Z4835 u12 12),Z386,Z386⟩,⟨(R u84 Z1213 84),(R Z5508 u60 60),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1981 7),Z7298,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3031 57)⟩,⟨⟨Z615,(R Z4979 u78 78),Z615,Z615⟩,⟨(R u84 Z1437 84),Z5655,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2151,(R Z7743 u28 28),Z2151,Z2151⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4071 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z885 u20 20),Z5288,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1695 65),Z5827,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2634 u52 52) u179 179)⟩,⟨⟨(R Z297 u78 78),(R (R Z4735 u12 12) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1076,(R Z5413 u60 60),Z1076,Z1076⟩,⟨(R u116 Z1850 116),(R Z6955 u108 108),(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2849⟩,⟨⟨Z440,(R Z4865 u12 12),Z440,Z440⟩,⟨(R u57 Z1248 57),Z5531,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2030,Z7453,Z2030,Z2030⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z5008 u78 78),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1485,Z5682,Z1485,Z1485⟩,⟨(R (R u107 Z2239 107) u108 108),(R (R Z7791 u108 108) u111 111),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4295,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z938 u20 20),Z5317,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1734,(R Z5860 u60 60),Z1734,Z1734⟩,(R u116 Z2693 116)⟩,⟨⟨(R u71 Z321 71),(R Z4787 u12 12),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u94 Z1119 94),Z5437,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1895,Z7054,Z1895,Z1895⟩,Z2869⟩,⟨⟨(R Z489 u78 78),(R (R Z4899 u12 12) u60 60),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u94 Z1315 94),(R Z5582 u60 60),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2067,Z7570,Z2067,Z2067⟩,Z3328⟩,⟨⟨(R u71 Z733 71),(R Z5043 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1560,Z5701,Z1560,Z1560⟩,(R (R Z2347 u111 111) u125 125),Z3647⟩⟩,⟨⟨⟨Z141,Z4469,Z141,Z141⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5357,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1760,Z6848,Z1760,Z1760⟩,(R u116 (R u84 Z2710 84) 116)⟩,⟨⟨(R u7 Z339 7),(R Z4808 u12 12),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),Z5472,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1931,(R (R Z7133 u28 28) u108 108),Z1931,Z1931⟩,(R u116 Z2923 116)⟩,⟨⟨Z573,(R Z4942 u78 78),Z573,Z573⟩,⟨Z1389,Z5625,Z1389,Z1389⟩,⟨Z2083,Z7652,Z2083,Z2083⟩,Z3388⟩,⟨⟨Z791,Z5217,Z791,Z791⟩,⟨Z1592,Z5740,Z1592,Z1592⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3988 u12 12),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z5264,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1638,(R Z5781 u60 60),Z1638,Z1638⟩,(R u121 Z2551 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4665 u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,Z5394,Z1046,Z1046⟩,⟨Z1820,(R Z6898 u111 111),Z1820,Z1820⟩,Z2826⟩,⟨⟨(R u1 Z396 1),(R Z4841 u12 12),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1221 84),Z5514,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1990 7),(R Z7322 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3048 121)⟩,⟨⟨Z625,(R (R Z4989 u60 60) u78 78),Z625,Z625⟩,⟨Z1443,Z5659,Z1443,Z1443⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z7760 u28 28) u111 111),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4113 u60 60) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z894 84),Z5294,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1703 65),(R Z5835 u60 60),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 Z2643 116)⟩,⟨⟨(R u7 Z305 7),(R (R Z4743 u12 12) u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1088,Z5418,Z1088,Z1088⟩,⟨Z1857,(R Z6978 u108 108),Z1857,Z1857⟩,Z2853⟩,⟨⟨(R Z461 u12 12),(R Z4880 u12 12),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1271 121),Z5545,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2046,Z7474,Z2046,Z2046⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5016 u78 78),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5686,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R (R Z2264 u12 12) u43 43),Z7836,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4308 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,Z5326,Z943,Z943⟩,⟨Z1743,(R Z5868 u60 60),Z1743,Z1743⟩,(R u116 Z2697 116)⟩,⟨⟨(R u71 Z326 71),(R Z4793 u12 12),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),Z5446,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1902,Z7059,Z1902,Z1902⟩,Z2875⟩,⟨⟨Z493,(R Z4921 u78 78),Z493,Z493⟩,⟨(R u94 Z1331 94),Z5588,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2071,(R Z7590 u28 28),Z2071,Z2071⟩,Z3355⟩,⟨⟨(R u71 Z745 71),(R (R Z5049 u60 60) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1571,(R Z5705 u60 60),Z1571,Z1571⟩,(R Z2422 u43 43),Z3665⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4476,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1008 84),(R Z5361 u60 60),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1764,Z6855,Z1764,Z1764⟩,Z2719⟩,⟨⟨(R u7 Z343 7),(R Z4813 u12 12),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),Z5485,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7158,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u57 Z2945 57)⟩,⟨⟨Z578,(R Z4947 u78 78),Z578,Z578⟩,⟨Z1393,(R Z5630 u60 60),Z1393,Z1393⟩,⟨(R u57 Z2100 57),Z7666,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3415⟩,⟨⟨Z803,Z5223,Z803,Z803⟩,⟨Z1598,(R Z5748 u60 60),Z1598,Z1598⟩,(R (R (R (R Z2503 u108 108) u110 110) u111 111) u128 128),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4020 u12 12),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,Z5271,Z859,Z859⟩,⟨(R Z1657 u128 128),Z5817,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨Z268,(R Z4688 u60 60),Z268,Z268⟩,⟨Z1062,Z5399,Z1062,Z1062⟩,⟨Z1827,Z6919,Z1827,Z1827⟩,Z2830⟩,⟨⟨(R u65 Z421 65),(R Z4846 u12 12),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1227 84),Z5521,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1996 7),(R Z7366 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R Z647 u78 78),(R Z4995 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5666,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z7772 u108 108),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4205,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z904 84),(R Z5301 u60 60),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1718,(R Z5841 u60 60),Z1718,Z1718⟩,(R u116 Z2647 116)⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4749 u12 12) u60 60) u78 78),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5424,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1871,Z7001,Z1871,Z1871⟩,Z2859⟩,⟨⟨Z470,(R Z4886 u12 12),Z470,Z470⟩,⟨(R u121 Z1279 121),Z5563,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2054,(R Z7518 u108 108),Z2054,Z2054⟩,Z3317⟩,⟨⟨(R u7 Z713 7),(R Z5030 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5693,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,Z2310,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4414 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z948 84),Z5340,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1750,Z6713,Z1750,Z1750⟩,(R u116 (R u84 Z2702 84) 116)⟩,⟨⟨(R u71 Z331 71),(R (R Z4797 u12 12) u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R Z5452 u60 60),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1919,Z7073,Z1919,Z1919⟩,Z2888⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4929 u78 78),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5595,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2075,(R (R Z7594 u28 28) u111 111),Z2075,Z2075⟩,Z3373⟩,⟨⟨Z768,Z5196,Z768,Z768⟩,⟨Z1583,Z5712,Z1583,Z1583⟩,(R Z2426 u43 43),Z3691⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4495,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5369,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1789 u43 43),Z6886,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z363 71),(R Z4820 u12 12),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1184,Z5494,Z1184,Z1184⟩,⟨Z1957,(R Z7248 u28 28),Z1957,Z1957⟩,(R u121 Z2955 121)⟩,⟨⟨Z586,(R Z4954 u78 78),Z586,Z586⟩,⟨(R u84 Z1425 84),(R Z5641 u60 60),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2117 121),Z7700,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3425⟩,⟨⟨(R Z807 u78 78),Z5235,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1603,(R Z5766 u60 60),Z1603,Z1603⟩,Z2507,Z3824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30911 ok30911)
