import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s38396 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227943) (lf 8781623031379431981064) (lf 90117)) (node (lf 846763051944411276) (lf 9150359763266782461976) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2039989) (lf 105565330604086) (lf 2039989) (lf 2039989)) (node (lf 122610245099727) (lf 1130514567211335702) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 13490004101) (lf 3408215) (lf 130851816718356) (lf 13490004101)) (node (lf 15235113123) (lf 963864888726962220) (lf 15235113123) (lf 15235113123)) (node (lf 6778560579) (lf 1053967664244621370) (lf 6778560579) (lf 6778560579)) (node (lf 1108016365720846502) (lf 1103475378334548006) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11879456909) (lf 1035911486239457304) (lf 999887084515278880) (lf 11879456909)) (node (lf 1053937981860438154) (lf 1053967667600113764) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15906513093) (lf 125358687682646) (lf 15906513093) (lf 15906513093)) (node (lf 1085498367919390896) (lf 16443277380) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7895918115861830975622) (lf 12885426183) (lf 8781650082664010203198) (lf 7895918115861830975622)) (node (lf 132504104607919) (lf 125355869110316) (lf 132504104607919) (lf 132504104607919)) (node (lf 729157) (lf 1130525561388253192) (lf 729157) (lf 729157)) (node (lf 17249018049) (lf 7674521149379438624776) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1138823) (lf 3260721) (lf 6272640659568023879692) (lf 1138823)) (node (lf 14966595743) (lf 1035911484024504344) (lf 14966595743) (lf 14966595743)) (node (lf 12684992669) (lf 1035951071812173878) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564909264) (lf 1103486372645683226) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 9887652990688889487364) (lf 3441003) (lf 765694404723032086) (lf 9887652990688889487364)) (node (lf 12148121765) (lf 12080873524) (lf 12148121765) (lf 12148121765)) (node (lf 56630687883331) (lf 8634040102376557953088) (lf 56630687883331) (lf 56630687883331)) (node (lf 9224444023324234301610) (lf 16443031590) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403094675) (lf 136349911933048) (lf 936838887815823396) (lf 10403094675)) (node (lf 103915460059277) (lf 9150395803058917769260) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 16107913328) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 16845979722) (lf 2023651) (lf 2023651))) (node (node (lf 10330573015638421454856) (lf 1035945568885194763) (lf 999917870841004102) (lf 10330573015638421454856)) (node (lf 3557187603) (lf 1080962874132086836) (lf 3557187603) (lf 3557187603)) (node (lf 1108007568621101266) (lf 1130500272888872972) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3350935) (lf 87970057289736) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3473723) (lf 5903633724897170210836) (lf 1409392645)) (node (lf 123705863954589) (lf 9150485864056349065240) (lf 123705863954589) (lf 123705863954589)) (node (lf 105565935485086) (lf 136351656640566) (lf 105565935485086) (lf 105565935485086)) (node (lf 15369789635) (lf 1103486373048336416) (lf 15369789635) (lf 15369789635))) (node (node (lf 385055) (lf 3424633) (lf 1071939182068809750) (lf 385055)) (node (lf 10847144912192639614982) (lf 126454307012666) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166948361) (lf 9150611986836148224064) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856929839) (lf 1130534359763107882) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 86321931657363) (lf 1116991672695062580) (lf 8191291208715307974694) (lf 86321931657363)) (node (lf 3154468903) (lf 963864884029112364) (lf 3154468903) (lf 3154468903)) (node (lf 1513271052884099088) (lf 136354743648356) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8121147447) (lf 16443621486) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563877013) (lf 1117018061242564708) (lf 14563877013) (lf 14563877013)) (node (lf 12685058227) (lf 123159933517876) (lf 12685058227) (lf 12685058227)) (node (lf 66526426767385) (lf 1103473178103300116) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 8191102041038283653128) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3342663) (lf 6494019607249497178132) (lf 1105927)) (node (lf 8265006124671624741008) (lf 8486529178191163850776) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 17248559265) (lf 1035945568885194810) (lf 17248559265) (lf 17248559265)) (node (lf 1099008066820260004) (lf 1130496975964553252) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1695903) (lf 1105931) (lf 8191102054232423186464) (lf 1695903)) (node (lf 1450121) (lf 1080973872201597000) (lf 1450121) (lf 1450121)) (node (lf 12175328513094792527882) (lf 1117015866312949832) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8855513644349823500462) (lf 138001460543550) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 47830836387863) (lf 12214951990) (lf 7969876242132420296752) (lf 47830836387863)) (node (lf 1450033) (lf 8634040091381441675308) (lf 1450033) (lf 1450033)) (node (lf 132505178546321) (lf 1130493675550572552) (lf 132505178546321) (lf 132505178546321)) (node (lf 17249018073) (lf 5903624711100845686792) (lf 17249018073) (lf 17249018073))) (node (node (lf 981871590655615114) (lf 1026906487148806168) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819292311) (lf 864791188308705334) (lf 12819292311) (lf 12819292311)) (node (lf 122610245066955) (lf 1103512760522489876) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162395) (lf 104462731952136) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548871) (lf 3162411) (lf 6051207673089068548108) (lf 548871)) (node (lf 2214846487) (lf 8633886957998994522136) (lf 2214846487) (lf 2214846487)) (node (lf 1116998272919437464) (lf 109963377180726) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1008928926708908190) (lf 1130525562327777302) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 7379382255801213173892) (lf 3318163) (lf 720658408449245206) (lf 7379382255801213173892)) (node (lf 55528894275619) (lf 1116987276057837612) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907571876035) (lf 1080990361923141690) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846502) (lf 1130507971215212582) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14026940553) (lf 1116976279532273688) (lf 8191327234213792120864) (lf 14026940553)) (node (lf 26941055131685) (lf 1080990364876013670) (lf 26941055131685) (lf 26941055131685)) (node (lf 129756332376260) (lf 128657222615126) (lf 129756332376260) (lf 129756332376260)) (node (lf 974947) (lf 138002668585030) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 1026930675263766600) (lf 7969903274725300846660) (lf 1253401)) (node (lf 106114751766673) (lf 131952938975276) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531272257321074708) (lf 1130484879725854732) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 1157561459784024256) (lf 8781325793804024987656) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1204363) (lf 3391797) (lf 7969759128750899150860) (lf 1204363)) (node (lf 12819095703) (lf 7379562404179991855128) (lf 12819095703) (lf 12819095703)) (node (lf 35738356244527) (lf 15033876534) (lf 35738356244527) (lf 35738356244527)) (node (lf 1153045214162190496) (lf 1130514567479771162) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 10537279629) (lf 3285391) (lf 855766397270605846) (lf 10537279629)) (node (lf 15369412773) (lf 963870386285101110) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821732469624815622) (lf 1080983770222166080) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726117) (lf 1103478677137915946) (lf 15906726117) (lf 15906726117))) (node (node (lf 12013723795) (lf 94567328596012) (lf 118758262374436) (lf 12013723795)) (node (lf 130304007577741) (lf 7379517379178834346028) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 1080992568462671978) (lf 14027448523) (lf 14027448523)) (node (lf 2056403) (lf 1130525566220091472) (lf 2056403) (lf 2056403))) (node (node (lf 10268893333) (lf 128657491320938) (lf 114362765934666) (lf 10268893333)) (node (lf 3959840787) (lf 8412580087702768582708) (lf 3959840787) (lf 3959840787)) (node (lf 1108007568621101206) (lf 137998105100300) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3547567) (lf 738665110377365512) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3309887) (lf 8191029990041315360788) (lf 4630683653)) (node (lf 106113677893785) (lf 8486466127796380549144) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738356162593) (lf 1026926274868150330) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 137999447277600) (lf 15504007331) (lf 15504007331))) (node (node (lf 1187979) (lf 3539321) (lf 118757322850326) (lf 1187979)) (node (lf 12282355879) (lf 900825489059938368) (lf 12282355879) (lf 12282355879)) (node (lf 12101460473106039078920) (lf 8855491103254022799424) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 61030076833839) (lf 138000521019440) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 99516339658901) (lf 12080701492) (lf 7010555475006696325162) (lf 99516339658901)) (node (lf 7449468967) (lf 1080958476085575724) (lf 7449468967) (lf 7449468967)) (node (lf 15101206735) (lf 136354877866086) (lf 15101206735) (lf 15101206735)) (node (lf 16712130791) (lf 5903588682303826657288) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563877001) (lf 15435874315) (lf 14563877001) (lf 14563877001)) (node (lf 12148056213) (lf 1035951071677956148) (lf 12148056213) (lf 12148056213)) (node (lf 136903762043081) (lf 1103478675661520916) (lf 136903762043081) (lf 136903762043081)) (node (lf 3293455) (lf 7453250292487068925960) (lf 3293455) (lf 3293455)))) (node (node (node (lf 581639) (lf 3260747) (lf 7674701299961603538964) (lf 581639)) (node (lf 2885984291) (lf 125354526933016) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 15034171450) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 1130507971080994852) (lf 1892455) (lf 1892455))) (node (node (lf 1140957193) (lf 774702701744422923) (lf 96767761055776) (lf 1140957193)) (node (lf 58827026571307) (lf 123159664885846) (lf 58827026571307) (lf 58827026571307)) (node (lf 15772278987) (lf 128656283091016) (lf 15772278987) (lf 15772278987)) (node (lf 1974385) (lf 1130522266477199422) (lf 1974385) (lf 1974385))) (node (node (lf 84022336846697872777953286) (lf 14630207499) (lf 118759067680816) (lf 84022336846697872777953286)) (node (lf 62126769446957) (lf 123159933452332) (lf 62126769446957) (lf 62126769446957)) (node (lf 680003) (lf 1103478674856214536) (lf 680003) (lf 680003)) (node (lf 2105595) (lf 7674512142180183867400) (lf 2105595) (lf 2105595))) (node (node (lf 88521223397517) (lf 1116978479696379928) (lf 88521223397517) (lf 88521223397517)) (node (lf 1499317) (lf 1026920777309962294) (lf 1499317) (lf 1499317)) (node (lf 1126021967331868826) (lf 1130491477466808342) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293467) (lf 8191237149027105013768) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 548883) (lf 3309867) (lf 82472767504396) (lf 548883)) (node (lf 4228112411) (lf 1008906382290108440) (lf 4228112411) (lf 4228112411)) (node (lf 1414164371814629402) (lf 8855401025763917086774) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 141302345490649) (lf 1130534358420930582) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 614411) (lf 3391845) (lf 6272631657866327261206) (lf 614411)) (node (lf 10773132750418740527108) (lf 864790094971142196) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907571875973) (lf 16107044922) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630363545429098570) (lf 1103492970520854566) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7674638256168252833928) (lf 98966516621364) (lf 7969759141945038684196) (lf 7674638256168252833928)) (node (lf 1351106279510458404) (lf 16107405424) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129756332327052) (lf 1835226) (lf 129756332327052) (lf 129756332327052)) (node (lf 679987) (lf 138003608223814) (lf 679987) (lf 679987))) (node (node (lf 18143619768329) (lf 13422362631) (lf 8191327254005001420868) (lf 18143619768329)) (node (lf 16174817457) (lf 1008906384169156660) (lf 16174817457) (lf 16174817457)) (node (lf 48934106488855) (lf 1130491476795719692) (lf 48934106488855) (lf 48934106488855)) (node (lf 3219847) (lf 84671522357256) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3522869) (lf 96766418878476) (lf 1597587)) (node (lf 1318945) (lf 8486367048604578218008) (lf 1318945) (lf 1318945)) (node (lf 34638576148527) (lf 9150611981338590085174) (lf 34638576148527) (lf 34638576148527)) (node (lf 6778806339) (lf 16845586458) (lf 6778806339) (lf 6778806339))) (node (node (lf 11610988677) (lf 3457393) (lf 7674728322658879438870) (lf 11610988677)) (node (lf 125906229436549) (lf 1053942378832674870) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 1035951072483262528) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974509) (lf 138000118366250) (lf 1974509) (lf 1974509))) (node (node (lf 7748434236364146507923) (lf 1053936880133685292) (lf 7674728331454972461094) (lf 7748434236364146507923)) (node (lf 8707709976289488486540) (lf 8412535047308448284716) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714443) (lf 16644833400) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 16443441240) (lf 1728691) (lf 1728691))) (node (node (lf 119307817394327) (lf 1785995) (lf 122060286967896) (lf 119307817394327)) (node (lf 12282388643) (lf 981894682009731124) (lf 12282388643) (lf 12282388643)) (node (lf 8120901719) (lf 16442818572) (lf 8120901719) (lf 8120901719)) (node (lf 3227913) (lf 90169080578056) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 7969714097152671875092) (lf 13221568645)) (node (lf 123708011454621) (lf 117657945423896) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575613) (lf 1116998268757737530) (lf 12953575613) (lf 12953575613)) (node (lf 1876069) (lf 1130522264463933472) (lf 1876069) (lf 1876069))) (node (node (lf 1695889) (lf 3383707) (lf 10335338522) (lf 1695889)) (node (lf 8486322024707295297670) (lf 1026926278626541632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118761216090308) (lf 136352327729216) (lf 118761216090308) (lf 118761216090308)) (node (lf 132507192090831) (lf 1103500667773452336) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 810733705035423890) (lf 123157517230134) (lf 104465013653546) (lf 810733705035423890)) (node (lf 12819243183) (lf 8486367059599694495788) (lf 12819243183) (lf 12819243183)) (node (lf 15101206729) (lf 1130480481410842632) (lf 15101206729) (lf 15101206729)) (node (lf 16577781943) (lf 6493884492663606050824) (lf 16577781943) (lf 16577781943))) (node (node (lf 1270031589404983306) (lf 1117024658043895920) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 34638307581975) (lf 125356405981236) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622395033) (lf 1103489670777962516) (lf 123709622395033) (lf 123709622395033)) (node (lf 3211543) (lf 7453277314084833198088) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1122313) (lf 3244369) (lf 882786895523250196) (lf 1122313)) (node (lf 6644097059) (lf 8855491081263790243864) (lf 6644097059) (lf 6644097059)) (node (lf 14161584323) (lf 1785914) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 1130514568150859812) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 2214731785) (lf 83566776221707) (lf 8781505950983259668512) (lf 2214731785)) (node (lf 90068884478223274941366282) (lf 14362574934) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 1026943874704900182) (lf 129207314800843) (lf 129207314800843)) (node (lf 202317723467824) (lf 1103512763341062206) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 87421443301523) (lf 136347495383051) (lf 12751257662) (lf 87421443301523)) (node (lf 11216124826914795126800) (lf 1026943871886327852) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134467) (lf 1103489669972656136) (lf 14430134467) (lf 14430134467)) (node (lf 2105581) (lf 5903633718300100444168) (lf 2105581) (lf 2105581))) (node (node (lf 103914386186381) (lf 7084324427007554584600) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953510041) (lf 7896071254737473241142) (lf 12953510041) (lf 12953510041)) (node (lf 1576312102153994270) (lf 1130496975025029142) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3277089) (lf 999873890375745544) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1138821) (lf 3522861) (lf 87970325725196) (lf 1138821)) (node (lf 6375858207) (lf 900803493190123544) (lf 6375858207) (lf 6375858207)) (node (lf 12953559213) (lf 1026940574022533174) (lf 12953559213) (lf 12953559213)) (node (lf 141302345441489) (lf 1103473178505953306) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1663115) (lf 3359079) (lf 90170020102166) (lf 1663115)) (node (lf 11611185315) (lf 1035926880811532340) (lf 11611185315) (lf 11611185315)) (node (lf 56629748359235) (lf 109964048269376) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407411962027) (lf 1103500667102363686) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1812127763) (lf 109961632866376) (lf 96768029491236) (lf 1812127763)) (node (lf 97318390292645) (lf 7896017206044386557996) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 15436824678) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 1130517869235929162) (lf 2007267) (lf 2007267))) (node (node (lf 48929945329673) (lf 123159664713814) (lf 972888576092618822) (lf 48929945329673)) (node (lf 1466419) (lf 864790088797077556) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 1130494775330652172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3285391) (lf 7453205256490795139080) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3522871) (lf 972854491232124940) (lf 872488965)) (node (lf 1297054836638023696) (lf 105563317338136) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 11732412989545260630046) (lf 126456051843126) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181459523) (lf 1103473178908606496) (lf 7181459523) (lf 7181459523))) (node (node (lf 253969) (lf 3539315) (lf 936831191234428950) (lf 253969)) (node (lf 56628540137507) (lf 117658213859386) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120453641) (lf 15033958464) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941677) (lf 1130522265135022122) (lf 1941677) (lf 1941677))) (node (node (lf 1677893637) (lf 11543085063) (lf 972868784883286054) (lf 1677893637)) (node (lf 3288719403) (lf 9150404810258172526636) (lf 3288719403) (lf 3288719403)) (node (lf 62127843434569) (lf 8855491123045232099428) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007221) (lf 16443490398) (lf 2007221) (lf 2007221))) (node (node (lf 88520954912905) (lf 1080989263955099748) (lf 88520954912905) (lf 88520954912905)) (node (lf 169328347856932) (lf 1008923976355463220) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526426882073) (lf 1130485979774369812) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195149) (lf 747672309632122888) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 6493992585651732906004) (lf 11074183301)) (node (lf 7084274890716363292816) (lf 1035951069798907928) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953559201) (lf 1080973869248479290) (lf 12953559201) (lf 12953559201)) (node (lf 1603336999258325028) (lf 1130534359092019232) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1302663) (lf 100064618266635) (lf 7969732118148251156512) (lf 1302663)) (node (lf 1368201) (lf 1116998271174115392) (lf 1368201) (lf 1368201)) (node (lf 118761216090248) (lf 9150548940839411433544) (lf 118761216090248) (lf 118761216090248)) (node (lf 131407411994831) (lf 16845766704) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1237015) (lf 1116992772206690358) (lf 118758665027626) (lf 1237015)) (node (lf 16040452267) (lf 109962706092076) (lf 16040452267) (lf 16040452267)) (node (lf 15101206673) (lf 1130485978969063432) (lf 15101206673) (lf 15101206673)) (node (lf 25233924214) (lf 7969624018563054534664) (lf 25233924214) (lf 25233924214))) (node (node (lf 120407194837147) (lf 774704908015599640) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437512784544503578646) (lf 128654940913716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867454570648) (lf 1130517865612050452) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3326231) (lf 7231979435594699227144) (lf 3326231) (lf 3326231)))) (node (node (node (lf 79791760533807327459983364) (lf 3473749) (lf 111060607123476) (lf 79791760533807327459983364)) (node (lf 12013838499) (lf 136349643374616) (lf 12013838499) (lf 12013838499)) (node (lf 1017928978064244931) (lf 131956428636218) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 13208400238163494748198) (lf 16443015204) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 5436088337) (lf 963853892201398296) (lf 8191237162221244547104) (lf 5436088337)) (node (lf 129204227498147) (lf 125359359230052) (lf 129204227498147) (lf 129204227498147)) (node (lf 15906513099) (lf 15034138710) (lf 15906513099) (lf 15906513099)) (node (lf 132507057660081) (lf 1130517868833275972) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118209782161559) (lf 475147) (lf 114361960628286) (lf 118209782161559)) (node (lf 11879702701) (lf 15033794604) (lf 11879702701) (lf 11879702701)) (node (lf 729171) (lf 1130517864806744072) (lf 729171) (lf 729171)) (node (lf 1941693) (lf 6493929528659879837704) (lf 1941693) (lf 1941693))) (node (node (lf 103914386137229) (lf 1008900884731887640) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581237) (lf 8486367065097252634678) (lf 1581237) (lf 1581237)) (node (lf 123710025195727) (lf 1103489670912180246) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227941) (lf 8191291192222633558024) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 122054918258696) (lf 155653)) (node (lf 846764701413179532) (lf 94568200896536) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1581209) (lf 1008916279908171830) (lf 1581209) (lf 1581209)) (node (lf 122610245099679) (lf 1130517865746268182) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 10268844169) (lf 3162463) (lf 7010456384819777716246) (lf 10268844169)) (node (lf 8338730055520019054755) (lf 123156846313516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6778593349) (lf 1080989262411497530) (lf 6778593349) (lf 6778593349)) (node (lf 130857387704486) (lf 1130496976098770982) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 14026940557) (lf 1035911486507892760) (lf 10737991712) (lf 14026940557)) (node (lf 1053936882281627786) (lf 1117018062383415396) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14027366541) (lf 8634112172065223917654) (lf 14027366541) (lf 14027366541)) (node (lf 9445818464107209818288) (lf 16845930564) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7896026202252887867526) (lf 12886007872) (lf 130854635290686) (lf 7896026202252887867526)) (node (lf 12953460909) (lf 8634112148975479734316) (lf 12953460909) (lf 12953460909)) (node (lf 729109) (lf 16442785800) (lf 729109) (lf 729109)) (node (lf 17248952545) (lf 7969669054559328321544) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1204359) (lf 3309873) (lf 747674508655378444) (lf 1204359)) (node (lf 10671579287) (lf 1053925882802421784) (lf 10671579287) (lf 10671579287)) (node (lf 864795044384964764) (lf 1053965470321688630) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1013431976446263456) (lf 1130507970409906202) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1206988890263601156) (lf 3457387) (lf 792716002487304214) (lf 1206988890263601156)) (node (lf 11611185285) (lf 100066027585590) (lf 11611185285) (lf 11611185285)) (node (lf 56630687948871) (lf 8855401031261475225664) (lf 56630687948871) (lf 56630687948871)) (node (lf 9224435015574619766954) (lf 16845684774) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 12013707411) (lf 136349911810059) (lf 999889283538534436) (lf 12013707411)) (node (lf 103915728511141) (lf 98967589650476) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989319) (lf 16644784248) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 1130534361910591562) (lf 2023635) (lf 2023635))) (node (node (lf 10330573015638421438472) (lf 1117010364392734806) (lf 14496235590) (lf 10330573015638421438472)) (node (lf 3959873587) (lf 12080070708) (lf 3959873587) (lf 3959873587)) (node (lf 999917878962176150) (lf 1103486371706159116) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3449251) (lf 6272631650169745866760) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 6493929535256949604372) (lf 2483134469)) (node (lf 106113677910169) (lf 109961363914776) (lf 106113677910169) (lf 106113677910169)) (node (lf 864796144030826654) (lf 900825483422728250) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789603) (lf 1130507970812559392) (lf 15369789603) (lf 15369789603))) (node (node (lf 647199) (lf 3449251) (lf 8191291199919214952470) (lf 647199)) (node (lf 10847144912193109417990) (lf 128653330300986) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933703852041) (lf 125357211287616) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856897103) (lf 1130507971886301232) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 99516071190675) (lf 1116991671687872523) (lf 114360350015526) (lf 99516071190675)) (node (lf 4228243499) (lf 119858310627372) (lf 4228243499) (lf 4228243499)) (node (lf 12396716465226540187664) (lf 8855491124144743727206) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7986798679) (lf 16846274670) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780617) (lf 1053968763756265483) (lf 10805780617) (lf 10805780617)) (node (lf 12148170917) (lf 1080983769416859700) (lf 12148170917) (lf 12148170917)) (node (lf 123709622509769) (lf 1130494775867523092) (lf 123709622509769) (lf 123709622509769)) (node (lf 3211535) (lf 91268592222216) (lf 3211535) (lf 3211535)))) (node (node (node (lf 73735) (lf 3457353) (lf 93468420816916) (lf 73735)) (node (lf 8265006124671490523280) (lf 8634103130781108699160) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 141300197630113) (lf 1053959967663112250) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099004218327990436) (lf 1103478676735262756) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1695919) (lf 85772108619800) (lf 91270202834976) (lf 1695919)) (node (lf 96768164659336) (lf 1117002669220626504) (lf 96768164659336) (lf 96768164659336)) (node (lf 1486246156383641610) (lf 15034024008) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1080995317913600174) (lf 1130514569895690302) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 47832447000599) (lf 109960223064122) (lf 107763951239216) (lf 47832447000599)) (node (lf 35737416622125) (lf 8855401020266358947884) (lf 35737416622125) (lf 35737416622125)) (node (lf 132506252353681) (lf 1103473177297993736) (lf 132506252353681) (lf 132506252353681)) (node (lf 1153058410315284696) (lf 7010429355525432049672) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 981870491076804746) (lf 1035913686403563544) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12282290327) (lf 963870381587251254) (lf 12282290327) (lf 12282290327)) (node (lf 122610245066907) (lf 1130534358286712852) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 8781505937789120135176) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286731) (lf 3195179) (lf 6272568601973985820684) (lf 286731)) (node (lf 4228128799) (lf 98966247473176) (lf 4228128799) (lf 4228128799)) (node (lf 34638576115755) (lf 1008923976489680950) (lf 34638576115755) (lf 34638576115755)) (node (lf 1008928926440472734) (lf 16442900502) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 106507) (lf 3342687) (lf 7969714098252183502870) (lf 106507)) (node (lf 55528894341157) (lf 11544002604) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543875) (lf 15435874362) (lf 15369543875) (lf 15369543875)) (node (lf 1925227) (lf 1103489671985922086) (lf 1925227) (lf 1925227))) (node (node (lf 11879587985) (lf 1116976278524854283) (lf 118757993938976) (lf 11879587985)) (node (lf 26941055131661) (lf 15436316774) (lf 26941055131661) (lf 26941055131661)) (node (lf 114362766885004) (lf 131955757547606) (lf 114362766885004) (lf 114362766885004)) (node (lf 974899) (lf 134704670638150) (lf 974899) (lf 974899))) (node (node (lf 18143619768341) (lf 1053952273028038728) (lf 7969930296323065118788) (lf 18143619768341)) (node (lf 132504104607917) (lf 136350985551916) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761367) (lf 1103464381473275916) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 693629114103578632) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3424565) (lf 93467883945996) (lf 1335435)) (node (lf 14966579351) (lf 7896071238244798824472) (lf 14966579351) (lf 14966579351)) (node (lf 35738356244511) (lf 8486529194683838267446) (lf 35738356244511) (lf 35738356244511)) (node (lf 1859683) (lf 1130517866014703642) (lf 1859683) (lf 1859683))) (node (node (lf 11611021453) (lf 3309935) (lf 8191210135125922136086) (lf 11611021453)) (node (lf 15369281669) (lf 123157517402166) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821735768226848774) (lf 1117012567241195584) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941739) (lf 1130500274902138922) (lf 1941739) (lf 1941739))) (node (node (lf 14161207443) (lf 900814492534374444) (lf 93469628776486) (lf 14161207443)) (node (lf 6936768500368374268044) (lf 7896026213243641315372) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966989007) (lf 1117021365481701482) (lf 14966989007) (lf 14966989007)) (node (lf 2056371) (lf 16443375696) (lf 2056371) (lf 2056371))) (node (node (lf 119307280507029) (lf 136354072559627) (lf 118760812511306) (lf 119307280507029)) (node (lf 92484965266054652776169490) (lf 8855301945472603127860) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1108007568553951382) (lf 1130514566540247052) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3383707) (lf 7453223270889304653832) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 82473304375316) (lf 4630814725)) (node (lf 123705863938201) (lf 8634040080386325397528) (lf 123705863938201) (lf 123705863938201)) (node (lf 175926223028272) (lf 1035933474257109050) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442819) (lf 1130514567882424352) (lf 15772442819) (lf 15772442819))) (node (node (lf 1187975) (lf 3187075) (lf 122055857782806) (lf 1187975)) (node (lf 15503581351) (lf 963875883843240000) (lf 15503581351) (lf 15503581351)) (node (lf 114912455598217) (lf 9150639008433912496192) (lf 114912455598217) (lf 114912455598217)) (node (lf 110620845065368920025317422) (lf 1130514568956166192) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99516339626117) (lf 12080021515) (lf 7969786166841337839658) (lf 99516339626117)) (node (lf 7449600047) (lf 1116987273641410604) (lf 7449600047) (lf 7449600047)) (node (lf 16174948559) (lf 131957099724906) (lf 16174948559) (lf 16174948559)) (node (lf 16712130775) (lf 6051162634893771505672) (lf 16712130775) (lf 16712130775))) (node (node (lf 7969714099905612644488) (lf 1080992560946429963) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9002857884217955877012) (lf 1080987067951743028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441666201) (lf 1130500273425743892) (lf 119311441666201) (lf 119311441666201)) (node (lf 3326223) (lf 7969759126551875895304) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1122439) (lf 3342667) (lf 7969849205141493235732) (lf 1122439)) (node (lf 3422855203) (lf 8634112137980363456536) (lf 3422855203) (lf 3422855203)) (node (lf 5033730115) (lf 126458467762234) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365607) (lf 1130511269615927332) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 2214731789) (lf 810731504870522904) (lf 7231979448788838760480) (lf 2214731789)) (node (lf 58827831877675) (lf 1026938373254447190) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698504387) (lf 131954818023496) (lf 14698504387) (lf 14698504387)) (node (lf 62129856716849) (lf 1130525565012131902) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84023517438318590189256710) (lf 14630871098) (lf 107764890763326) (lf 84023517438318590189256710)) (node (lf 62125695672337) (lf 1053962171115716652) (lf 62125695672337) (lf 62125695672337)) (node (lf 679955) (lf 1130500272620437512) (lf 679955) (lf 679955)) (node (lf 2056429) (lf 7969660047360073564168) (lf 2056429) (lf 2056429))) (node (node (lf 103914654638235) (lf 10470227992) (lf 103914654638235) (lf 103914654638235)) (node (lf 12282405017) (lf 1080963973643714614) (lf 12282405017) (lf 12282405017)) (node (lf 1126021967331803290) (lf 1130493676490096662) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3178785) (lf 107761266884616) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548899) (lf 3391789) (lf 6493974566855176880140) (lf 548899)) (node (lf 6375596059) (lf 9150404799263056248856) (lf 6375596059) (lf 6375596059)) (node (lf 1414164371814563866) (lf 9150548930943806783542) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025179297) (lf 1130491477735243802) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1155211) (lf 3424613) (lf 6493992586751244533782) (lf 1155211)) (node (lf 10773348927599370608674) (lf 900818891990171700) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15369543813) (lf 16643981370) (lf 15369543813) (lf 15369543813)) (node (lf 1630363545429098538) (lf 1130514568285077542) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1204243) (lf 100066027552775) (lf 93469494558756) (lf 1204243)) (node (lf 1351106279510458380) (lf 16644276344) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1695823) (lf 15302606948) (lf 1695823) (lf 1695823)) (node (lf 1666396739890462770) (lf 2007110) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 48930482233367) (lf 13422878792) (lf 118760409858116) (lf 48930482233367)) (node (lf 16174686353) (lf 8855256909476329340980) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 1103472078054785036) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 6051252706886319079432) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597603) (lf 3359031) (lf 104463000387596) (lf 1597603)) (node (lf 35736342749209) (lf 8633941001194523066392) (lf 35736342749209) (lf 35736342749209)) (node (lf 34638576148511) (lf 125356540198966) (lf 34638576148511) (lf 34638576148511)) (node (lf 6778806307) (lf 1130534358689366042) (lf 6778806307) (lf 6778806307))) (node (node (lf 11611119757) (lf 3482023) (lf 7969876227838769135638) (lf 11611119757)) (node (lf 8412526040113556504708) (lf 1080963976596946998) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 1053965470992777280) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177901) (lf 1130514568553513002) (lf 16175177901) (lf 16175177901))) (node (node (lf 1220629) (lf 1116987274648551468) (lf 7969876236634862157862) (lf 1220629)) (node (lf 8707709974640019669132) (lf 8486322023603420708908) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845519) (lf 8634112179761805312100) (lf 16040845519) (lf 16040845519)) (node (lf 9224480056518695862450) (lf 16846094424) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893321) (lf 126458870685798) (lf 130856380121176) (lf 10268893321)) (node (lf 12282388627) (lf 1008916279773954100) (lf 12282388627) (lf 12282388627)) (node (lf 5973401625) (lf 16845471756) (lf 5973401625) (lf 5973401625)) (node (lf 3293449) (lf 6272640657369000624136) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3473729) (lf 8191075026037589147668) (lf 10000375941)) (node (lf 123705863905425) (lf 1053962169773539352) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953575601) (lf 12885426234) (lf 12953575601) (lf 12953575601)) (node (lf 55531981545509) (lf 1130525562998865952) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1302667) (lf 83571943604235) (lf 114359544709146) (lf 1302667)) (node (lf 11879637157) (lf 1035933477881299008) (lf 11879637157) (lf 11879637157)) (node (lf 972891882211803272) (lf 1008923977697640520) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 132507192090799) (lf 1130522265537675312) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 810731505810817156) (lf 1035927978913873974) (lf 7969876238833885413418) (lf 810731505810817156)) (node (lf 16040468655) (lf 9150449846254446313516) (lf 16040468655) (lf 16040468655)) (node (lf 16174948553) (lf 1103463281693196296) (lf 16174948553) (lf 16174948553)) (node (lf 16577650871) (lf 7231754255613330292744) (lf 16577650871) (lf 16577650871))) (node (node (lf 1270046982769172490) (lf 16644104312) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 65424633159703) (lf 8634112153373526245428) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930329) (lf 137998641971220) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227927) (lf 7674638242969750470664) (lf 3227927) (lf 3227927)))) (node (node (node (lf 40133852209157) (lf 3342673) (lf 107762072190996) (lf 40133852209157)) (node (lf 3422904355) (lf 128653061865496) (lf 3422904355) (lf 3422904355)) (node (lf 15235326147) (lf 125359358771258) (lf 15235326147) (lf 15235326147)) (node (lf 65427854647335) (lf 1103500666968145956) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 3288473609) (lf 864774695634010119) (lf 882793492593016864) (lf 3288473609)) (node (lf 90068884532267569981440010) (lf 15034171548) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314768067) (lf 1053965472469172310) (lf 129207314768067) (lf 129207314768067)) (node (lf 141303419363537) (lf 1130534361105285182) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 100615582834835) (lf 136348770959418) (lf 7969903271426765963326) (lf 100615582834835)) (node (lf 91882494649641645491191824) (lf 1035951071141085228) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430134419) (lf 134699301781512) (lf 14430134419) (lf 14430134419)) (node (lf 2105533) (lf 6051207670890045292552) (lf 2105533) (lf 2105533))) (node (node (lf 88521223348365) (lf 7379472332187444281368) (lf 88521223348365) (lf 88521223348365)) (node (lf 1499289) (lf 981890284097372214) (lf 1499289) (lf 1499289)) (node (lf 192420910841886) (lf 1130500273559961622) (lf 192420910841886) (lf 192420910841886)) (node (lf 3326241) (lf 9127378952) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 7010501415318493364236) (lf 1204357)) (node (lf 10805829787) (lf 119856968450072) (lf 10805829787) (lf 10805829787)) (node (lf 12953559197) (lf 1080983769551077430) (lf 12953559197) (lf 12953559197)) (node (lf 123709622460577) (lf 1130494776270176282) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1155085) (lf 3457383) (lf 8191102048734865047574) (lf 1155085)) (node (lf 12148056227) (lf 1053941279321047092) (lf 12148056227) (lf 12148056227)) (node (lf 47834058006599) (lf 1008923977160769600) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411765419) (lf 1130522264866586662) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3422740499) (lf 117658214260822) (lf 104464611000356) (lf 3422740499)) (node (lf 103915728511147) (lf 1008905284120641580) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449747535) (lf 1080992568060018794) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 1130522267282505802) (lf 2007251) (lf 2007251))) (node (node (lf 48930482233353) (lf 123159664312331) (lf 13556596806) (lf 48930482233353)) (node (lf 3691421747) (lf 119858847498292) (lf 3691421747) (lf 3691421747)) (node (lf 103367511405016791359471638) (lf 1103475376589717516) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293443) (lf 7674566185375712411656) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 9395814412) (lf 1409359877)) (node (lf 10625612834976808763408) (lf 7896107267041817853976) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 864796144030826654) (lf 128655075131446) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181459491) (lf 1130494776672829472) (lf 7181459491) (lf 7181459491))) (node (node (lf 385041) (lf 3252619) (lf 972859988790263830) (lf 385041)) (node (lf 56628540203047) (lf 14631010362) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 8486529200181396406336) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 1130525563669954602) (lf 1957999) (lf 1957999))) (node (node (lf 3556974613) (lf 819754097288069172) (lf 999890383050162214) (lf 3556974613)) (node (lf 3288719399) (lf 100067101294636) (lf 3288719399) (lf 3288719399)) (node (lf 62127843385361) (lf 128658162139236) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023543) (lf 16846143582) (lf 2023543) (lf 2023543))) (node (node (lf 10805780629) (lf 1080989262411497483) (lf 10805780629) (lf 10805780629)) (node (lf 169328347856916) (lf 8855401024664405458996) (lf 169328347856916) (lf 169328347856916)) (node (lf 8120901705) (lf 1103469879568367636) (lf 8120901705) (lf 8120901705)) (node (lf 3244301) (lf 7453232278088559411208) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 747678906701889556) (lf 13221666949)) (node (lf 8264866511433774596240) (lf 1080987066072694808) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115557105825) (lf 13422362682) (lf 106115557105825) (lf 106115557105825)) (node (lf 195719848296484) (lf 1103473179177041956) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1433735) (lf 117656804573195) (lf 90170691190816) (lf 1433735)) (node (lf 1450149) (lf 12886179904) (lf 1450149) (lf 1450149)) (node (lf 972891882211803272) (lf 117661166649416) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 131407411994799) (lf 1103512762401538096) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 30238247673875) (lf 1116992771199516683) (lf 7969849220534656024624) (lf 30238247673875)) (node (lf 12819226791) (lf 1008923975818592300) (lf 12819226791) (lf 12819226791)) (node (lf 16174948497) (lf 1130488177992351752) (lf 16174948497) (lf 16174948497)) (node (lf 206716307161176) (lf 8190984947447971807240) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 120407060603027) (lf 819740904289386520) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437512780695877238806) (lf 9150666023434607001652) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1117012018962432152) (lf 1103500665894404116) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3408153) (lf 855758700689211400) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740205138888510980100) (lf 3490133) (lf 114359142055956) (lf 9740205138888510980100)) (node (lf 15235063971) (lf 810742501396086828) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 136354475212858) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 16845668388) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5436219409) (lf 123155503964184) (lf 107762877497376) (lf 5436219409)) (node (lf 129204361715875) (lf 126458870857830) (lf 129204361715875) (lf 129204361715875)) (node (lf 14027415693) (lf 8486529212276024311894) (lf 14027415693) (lf 14027415693)) (node (lf 141303419117745) (lf 1103500669115629636) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 118209782145171) (lf 963875882702389312) (lf 8781587032269226901566) (lf 118209782145171)) (node (lf 106114751783085) (lf 8634103141776224976940) (lf 106114751783085) (lf 106114751783085)) (node (lf 5973368901) (lf 1103500665089097736) (lf 5973368901) (lf 5973368901)) (node (lf 1153058959936815292) (lf 7010438362724686807048) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 720662262378037388) (lf 8412490000317058220056) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953493657) (lf 8633941017687197483062) (lf 12953493657) (lf 12953493657)) (node (lf 123710025195679) (lf 134700241305622) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309861) (lf 114358336749576) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 130851011411976) (lf 286725)) (node (lf 1302559) (lf 810731499703140376) (lf 1302559) (lf 1302559)) (node (lf 2040001) (lf 8486403093894271664182) (lf 2040001) (lf 2040001)) (node (lf 1008928926708973774) (lf 1103500666028621846) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 13490069641) (lf 3244383) (lf 693636810684973078) (lf 13490069641)) (node (lf 1351717) (lf 1026915283510263852) (lf 1351717) (lf 1351717)) (node (lf 6778560517) (lf 15301640250) (lf 6778560517) (lf 6778560517)) (node (lf 135255434215590) (lf 1130500274633703462) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 10805715081) (lf 1053925884748972056) (lf 8191291205416773091360) (lf 10805715081)) (node (lf 1053937981793255562) (lf 15302099044) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15906513037) (lf 9150621006130030886998) (lf 15906513037) (lf 15906513037)) (node (lf 1153054011731607728) (lf 1130534361507938372) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7896026205551489900678) (lf 12885426187) (lf 999906875724578884) (lf 7896026205551489900678)) (node (lf 11879686289) (lf 126455380754476) (lf 11879686289) (lf 11879686289)) (node (lf 5973254165) (lf 16845438984) (lf 5973254165) (lf 5973254165)) (node (lf 17248952513) (lf 8191029983444245594120) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1335431) (lf 3195187) (lf 8191102043237306908684) (lf 1335431)) (node (lf 12819095707) (lf 1080947480969297944) (lf 12819095707) (lf 12819095707)) (node (lf 1564735) (lf 1080987068085960758) (lf 1564735) (lf 1564735)) (node (lf 1153045214564909216) (lf 1130511268944838682) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 9731940485) (lf 3539307) (lf 7674638250666331865110) (lf 9731940485)) (node (lf 15369347237) (lf 864791194482769974) (lf 15369347237) (lf 15369347237)) (node (lf 98530627489893313900199942) (lf 117660629778496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444022773874507946) (lf 1103512761730449446) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14161191059) (lf 1277959) (lf 11006427172) (lf 14161191059)) (node (lf 97318390243469) (lf 819749694074175532) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 15302656100) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 1103500669920936016) (lf 2023603) (lf 2023603))) (node (node (lf 88520954929301) (lf 14362402902) (lf 14898937926) (lf 88520954929301)) (node (lf 3691405347) (lf 7896071253637961613364) (lf 3691405347) (lf 3691405347)) (node (lf 9076798002144061571222) (lf 1130507969470382092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3482023) (lf 6493992579054663139336) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3244351) (lf 675621312663830548) (lf 4630618117)) (node (lf 123705863954585) (lf 1008923974476415000) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015575691422) (lf 119859652853818) (lf 105015575691422) (lf 105015575691422)) (node (lf 15772475619) (lf 1103489671583268896) (lf 15772475619) (lf 15772475619))) (node (node (lf 647215) (lf 3473785) (lf 114359276273686) (lf 647215)) (node (lf 12282290339) (lf 131951865233466) (lf 12282290339) (lf 12282290339)) (node (lf 12101460473106039095364) (lf 8634112159970596012096) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 62129856897071) (lf 1130511270421233712) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516339626131) (lf 1116991672963498036) (lf 8191327237512327004198) (lf 99516339626131)) (node (lf 7449468971) (lf 1035922479140782124) (lf 7449468971) (lf 7449468971)) (node (lf 1513271052884049936) (lf 128658296356966) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 7986798647) (lf 5460866824533992112136) (lf 7986798647) (lf 7986798647))) (node (node (lf 119307817394313) (lf 1117019160485757030) (lf 119307817394313) (lf 119307817394313)) (node (lf 12148170901) (lf 14631206964) (lf 12148170901) (lf 12148170901)) (node (lf 136904298930391) (lf 1103475377126588436) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244303) (lf 6494019600652427411464) (lf 3244303) (lf 3244303)))) (node (node (node (lf 188423) (lf 3162443) (lf 96766955749396) (lf 188423)) (node (lf 1335331) (lf 8855464059666025971736) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595480224) (lf 1080981565829988410) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9003074083391570215076) (lf 1130500274499485732) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7600842271574581133446) (lf 85772108652568) (lf 93469226123296) (lf 7600842271574581133446)) (node (lf 1400875) (lf 13423050824) (lf 1400875) (lf 1400875)) (node (lf 12175328513094792527882) (lf 125357748158536) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1080995317645164718) (lf 1130517868430622782) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 47832446984211) (lf 117656804573242) (lf 972874282441424944) (lf 47832446984211)) (node (lf 62126769446959) (lf 9150548925446248644652) (lf 62126769446959) (lf 62126769446959)) (node (lf 8855446076609906933904) (lf 1130494775062216712) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056427) (lf 7231790284410349322248) (lf 2056427) (lf 2056427))) (node (node (lf 981871590588432522) (lf 1053928084913078296) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015642742935) (lf 119858981716022) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 1130488178931875862) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 7453367386077380771848) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548875) (lf 3244331) (lf 6493929530858903093260) (lf 548875)) (node (lf 6375612447) (lf 7084369463003828371480) (lf 6375612447) (lf 6375612447)) (node (lf 34638576050203) (lf 8412679167994082541622) (lf 34638576050203) (lf 34638576050203)) (node (lf 1004422578034032798) (lf 16845553686) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 221195) (lf 3514795) (lf 8191075027137100775446) (lf 221195)) (node (lf 55528357404677) (lf 819754098697355316) (lf 55528357404677) (lf 55528357404677)) (node (lf 15369576645) (lf 1080992560946430010) (lf 15369576645) (lf 15369576645)) (node (lf 61030076801067) (lf 1130511269750145062) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 14027071633) (lf 10201653272) (lf 130852622024736) (lf 14027071633)) (node (lf 24741897609229) (lf 1080992563899269226) (lf 24741897609229) (lf 24741897609229)) (node (lf 129756332376204) (lf 128657894621290) (lf 129756332376204) (lf 129756332376204)) (node (lf 811091) (lf 138003205521478) (lf 811091) (lf 811091))) (node (node (lf 13745439023113) (lf 1080973870792310856) (lf 8191291225207982391364) (lf 13745439023113)) (node (lf 132503030833297) (lf 7084369478396991160372) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 1130485979237498892) (lf 52232775721031) (lf 52232775721031)) (node (lf 3187075) (lf 7453178234893030866952) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3473717) (lf 7010555458514021908492) (lf 1597579)) (node (lf 14966841503) (lf 1008911879848329240) (lf 14966841503) (lf 14966841503)) (node (lf 35738356211759) (lf 8634103147273783115830) (lf 35738356211759) (lf 35738356211759)) (node (lf 6913040483) (lf 1130525562596212762) (lf 6913040483) (lf 6913040483))) (node (node (lf 95118293049477) (lf 3408241) (lf 104463671476246) (lf 95118293049477)) (node (lf 125906229502117) (lf 1026920781068402742) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 14631305280) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726061) (lf 1130507971483648042) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013756563) (lf 1026915282369413164) (lf 7969849215037097885734) (lf 12013756563)) (node (lf 8707709976289488486564) (lf 981884785868062764) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040730831) (lf 15705309290) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 16846028880) (lf 1859795) (lf 1859795))) (node (node (lf 88520954929289) (lf 1785863) (lf 118761215164496) (lf 88520954929289)) (node (lf 12148170915) (lf 9150449850652492824628) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 1130517865075179532) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 7674584199774221926408) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 6125039689778361270292) (lf 9463472261)) (node (lf 106113677893777) (lf 8855401009271242670104) (lf 106113677893777) (lf 106113677893777)) (node (lf 175926223028256) (lf 1053947873035026490) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442787) (lf 1130517866417356832) (lf 15772442787) (lf 15772442787))) (node (node (lf 1302673) (lf 3219847) (lf 130851950936086) (lf 1302673)) (node (lf 15503646887) (lf 119859653607488) (lf 15503646887) (lf 15503646887)) (node (lf 119310502109321) (lf 128655746220096) (lf 119310502109321) (lf 119310502109321)) (node (lf 13503516619794991923246) (lf 1103496269726875696) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6641530511650192507012) (lf 900819990092513334) (lf 96768432144426) (lf 6641530511650192507012)) (node (lf 11879702699) (lf 11543199788) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573321) (lf 136355146301546) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130743) (lf 6124949611188743929864) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 1117021358502264843) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 1117015864970772532) (lf 1499191) (lf 1499191)) (node (lf 136903762043033) (lf 1103486372243030036) (lf 136903762043033) (lf 136903762043033)) (node (lf 3195157) (lf 93467615510536) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1237127) (lf 3178833) (lf 104463537258516) (lf 1237127)) (node (lf 2886000675) (lf 9150620972045170425880) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 128657491050554) (lf 5033746499) (lf 5033746499)) (node (lf 56631493189671) (lf 137999715713060) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 3288473613) (lf 819738704125280280) (lf 7674701306558673305632) (lf 3288473613)) (node (lf 58827831894059) (lf 1035945572509204566) (lf 58827831894059) (lf 58827831894059)) (node (lf 15772246211) (lf 136352864600136) (lf 15772246211) (lf 15772246211)) (node (lf 202317723713616) (lf 16443228222) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 84023517546408279848181766) (lf 128649974464523) (lf 8781532989073698357310) (lf 84023517546408279848181766)) (node (lf 62126769446929) (lf 1080983768879988780) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839151171) (lf 1103486371437723656) (lf 5839151171) (lf 5839151171)) (node (lf 2056381) (lf 8191020976244990836744) (lf 2056381) (lf 2056381))) (node (node (lf 86322065875085) (lf 6715389545532692463640) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711606453) (lf 12214288438) (lf 16711606453) (lf 16711606453)) (node (lf 1126020317460381850) (lf 1103473178237517846) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211553) (lf 936823494653034504) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 7969714092754625363980) (lf 77978150488493595035746308)) (node (lf 4228112407) (lf 100065759117336) (lf 4228112407) (lf 4228112407)) (node (lf 1414162721943142426) (lf 117659958689846) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 141302345490641) (lf 1103472078994309146) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1269899) (lf 3457381) (lf 738672806958759958) (lf 1269899)) (node (lf 10773348923200854310916) (lf 123157383184436) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026930679425286276) (lf 7896107289032050409536) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1630361895557480490) (lf 1103496269055787046) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1543675923) (lf 100066028216374) (lf 7010555471708161441828) (lf 1543675923)) (node (lf 1351104630041640972) (lf 6715425585324827770924) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465227) (lf 1053968771272491110) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 2056262) (lf 2023669) (lf 2023669))) (node (node (lf 48929945346057) (lf 13422362635) (lf 122058944790596) (lf 48929945346057)) (node (lf 132504104607889) (lf 9150404814656219037748) (lf 132504104607889) (lf 132504104607889)) (node (lf 65426780905495) (lf 1130493675819008012) (lf 65426780905495) (lf 65426780905495)) (node (lf 3252619) (lf 6125039683181291503624) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 7674728317161321299980) (lf 7158066364012550996100)) (node (lf 35736342700049) (lf 8855301930079440338968) (lf 35736342700049) (lf 35736342700049)) (node (lf 11732417495893935505438) (lf 8634112154473037873206) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7181492323) (lf 1103472079396962336) (lf 7181492323) (lf 7181492323))) (node (node (lf 6346382602072256233604) (lf 3359091) (lf 8191237156723686408214) (lf 6346382602072256233604)) (node (lf 1368103) (lf 12215091254) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 1080987068757049408) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941733) (lf 1130517867088445482) (lf 1941733) (lf 1941733))) (node (node (lf 1677893651) (lf 1116987273641295883) (lf 107763280150566) (lf 1677893651)) (node (lf 8707709976289488437388) (lf 8633895976193365557292) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071978771065200842) (lf 8855473108646722584676) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2040053) (lf 1103512765085892696) (lf 2040053) (lf 2040053))) (node (node (lf 119307280507017) (lf 136354475335800) (lf 119307280507017) (lf 119307280507017)) (node (lf 819754100241744018) (lf 9150485879449511854132) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 66526426882121) (lf 1130534357749841932) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326217) (lf 6494001586253917896712) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 87970862596116) (lf 11074117765)) (node (lf 123708011454617) (lf 14630977560) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575585) (lf 119860189790266) (lf 12953575585) (lf 12953575585)) (node (lf 195719848542276) (lf 16442982432) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1433739) (lf 10470088715) (lf 118757591285786) (lf 1433739)) (node (lf 1368229) (lf 1053947876390813760) (lf 1368229) (lf 1368229)) (node (lf 114362699776136) (lf 8412679177889687191624) (lf 114362699776136) (lf 114362699776136)) (node (lf 132507192058063) (lf 1130525564072607792) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 810733704834072708) (lf 1080963973643681799) (lf 11409080362) (lf 810733704834072708)) (node (lf 11745452199) (lf 105564659515436) (lf 11745452199) (lf 11745452199)) (node (lf 14027399313) (lf 1130484879457419272) (lf 14027399313) (lf 14027399313)) (node (lf 2039929) (lf 630578719320277000) (lf 2039929) (lf 2039929))) (node (node (lf 10404224882845061103626) (lf 16643981323) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11437260579116744491030) (lf 9150620987438333214772) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1117015867454570696) (lf 1130514567077117972) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3277079) (lf 7969786148149640167432) (lf 3277079) (lf 3277079)))) (node (node (node (lf 40133852274697) (lf 3375445) (lf 972858889278636052) (lf 40133852274697)) (node (lf 11208532131) (lf 9150666008041444212760) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 126458870415418) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219142) (lf 1103503965503078436) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 5435957257) (lf 864774695634010123) (lf 7674728328156437577760) (lf 5435957257)) (node (lf 96218878664867) (lf 136354072854648) (lf 96218878664867) (lf 96218878664867)) (node (lf 8634058124478159274122) (lf 1080987070233444438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 141303419363505) (lf 134703328313412) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 118207768879251) (lf 475143) (lf 111063425695806) (lf 118207768879251)) (node (lf 11216124835161333678096) (lf 1080987067414872108) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698569923) (lf 137997836664840) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 6124994647185017716744) (lf 2007277) (lf 2007277))) (node (node (lf 103914654638229) (lf 7895981166252251250712) (lf 103914654638229) (lf 103914654638229)) (node (lf 2039991) (lf 1008911881861595190) (lf 2039991) (lf 2039991)) (node (lf 1576312102153994270) (lf 1103486372377247766) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3178789) (lf 8191264170624869285896) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 7969732107153134878732) (lf 1335429)) (node (lf 10805829783) (lf 123155503333400) (lf 10805829783) (lf 10805829783)) (node (lf 12685058221) (lf 14631223350) (lf 12685058221) (lf 12685058221)) (node (lf 141302345441441) (lf 1130496975293464602) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 9887652990688889487364) (lf 3359083) (lf 91269531746326) (lf 9887652990688889487364)) (node (lf 15369281699) (lf 1080962877085319220) (lf 15369281699) (lf 15369281699)) (node (lf 56630151028807) (lf 8412679173491640680512) (lf 56630151028807) (lf 56630151028807)) (node (lf 9224444023324234498250) (lf 1103503965637296166) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 5570224147) (lf 15033663627) (lf 882795691616272420) (lf 5570224147)) (node (lf 97318390292621) (lf 8486313016404165951532) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 15705260138) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 1130525565817438282) (lf 2007219) (lf 2007219))) (node (node (lf 10330573015638421454868) (lf 1026938371845161046) (lf 999913472794427462) (lf 10330573015638421454868)) (node (lf 3959857203) (lf 123157382381620) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 1130496974353940492) (lf 119311441748119) (lf 119311441748119)) (node (lf 3318163) (lf 7969714090555602108424) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 118756651761676) (lf 2483101701)) (node (lf 88521357631641) (lf 1008916277894905880) (lf 88521357631641) (lf 88521357631641)) (node (lf 105565935550638) (lf 9150666024534118629430) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504023779) (lf 1130496975696117792) (lf 15504023779) (lf 15504023779))) (node (node (lf 647185) (lf 3375481) (lf 999881586957139990) (lf 647185)) (node (lf 10846928735012479320070) (lf 15033663546) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852101) (lf 8634103152771341254720) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856929895) (lf 16443064362) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3556941829) (lf 900818890580885556) (lf 11140644902) (lf 3556941829)) (node (lf 4228259887) (lf 864785690750566444) (lf 4228259887) (lf 4228259887)) (node (lf 1513254010252492816) (lf 9150666049822886068324) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147495) (lf 1103512765488545886) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268876937) (lf 1117018060974129252) (lf 10268876937) (lf 10268876937)) (node (lf 1387137825643986964) (lf 9150548929844295155764) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973286937) (lf 1130491477332590612) (lf 5973286937) (lf 5973286937)) (node (lf 3260685) (lf 7674593206973476683784) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221798021) (lf 3227975) (lf 8191102047635353419796) (lf 13221798021)) (node (lf 8265006124671624773784) (lf 1117015863091724312) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953460897) (lf 123159664312378) (lf 12953460897) (lf 12953460897)) (node (lf 125909316706469) (lf 1130494776941264932) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695879) (lf 15033491467) (lf 747685503771656224) (lf 1695879)) (node (lf 11879620745) (lf 119860190478408) (lf 11879620745) (lf 11879620745)) (node (lf 1663051) (lf 123159933681736) (lf 1663051) (lf 1663051)) (node (lf 1080995317913796814) (lf 1130534360165761072) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 47830433718291) (lf 12214255623) (lf 104465416306736) (lf 47830433718291)) (node (lf 16040452263) (lf 8412679162496524402732) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353737) (lf 1103469878763061256) (lf 132506252353737) (lf 132506252353737)) (node (lf 25233924184) (lf 76974940848136) (lf 25233924184) (lf 25233924184))) (node (node (lf 120407194820755) (lf 85772107989016) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437512784544503480342) (lf 131953475846196) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9150593986187843141784) (lf 16442884116) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3490073) (lf 7969849198544423469064) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740205143287027277830) (lf 3539285) (lf 118757188632596) (lf 9740205143287027277830)) (node (lf 11476983971) (lf 819749700650844204) (lf 11476983971) (lf 11476983971)) (node (lf 4899512387) (lf 1835066) (lf 4899512387) (lf 4899512387)) (node (lf 135805726941351) (lf 1103512761596231716) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9731940489) (lf 1026904286984699928) (lf 936836688792567840) (lf 9731940489)) (node (lf 783720904639398026) (lf 136354475507832) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15906463941) (lf 8634103164865969160278) (lf 15906463941) (lf 15906463941)) (node (lf 1153054011731837136) (lf 1130522266879852612) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 118209782210711) (lf 123158188318784) (lf 8191327250706466537534) (lf 118209782210711)) (node (lf 12953460911) (lf 8855464070661142249516) (lf 12953460911) (lf 12953460911)) (node (lf 680005) (lf 1130522262853320712) (lf 680005) (lf 680005)) (node (lf 17249018097) (lf 7231799291609604079624) (lf 17249018097) (lf 17249018097))) (node (node (lf 846764701413228692) (lf 8486276976612030644248) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 16711688373) (lf 8855301946572114755638) (lf 16711688373) (lf 16711688373)) (node (lf 123710025162959) (lf 137998776188950) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162407) (lf 8191327221019652587528) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548869) (lf 3326247) (lf 81373255860236) (lf 548869)) (node (lf 2214846491) (lf 7896017195049270280216) (lf 2214846491) (lf 2214846491)) (node (lf 2039961) (lf 8855337975369133785142) (lf 2039961) (lf 2039961)) (node (lf 1008928926708973726) (lf 1130522263792844822) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 13490135177) (lf 3277151) (lf 8191048005539336503318) (lf 13490135177)) (node (lf 55528357404707) (lf 1080958479038808108) (lf 55528357404707) (lf 55528357404707)) (node (lf 13490495683) (lf 1053968763756265530) (lf 13490495683) (lf 13490495683)) (node (lf 135255904018598) (lf 1103486373450989606) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 11879456905) (lf 1080947480969019403) (lf 114359947362336) (lf 11879456905)) (node (lf 1417261) (lf 1053968767111741542) (lf 1417261) (lf 1417261)) (node (lf 15906414733) (lf 126458199326806) (lf 15906414733) (lf 15906414733)) (node (lf 1153054011597390000) (lf 138002265882694) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7896026205551422750854) (lf 123158725189704) (lf 13153910852) (lf 7896026205551422750854)) (node (lf 16174686381) (lf 128654404042796) (lf 16174686381) (lf 16174686381)) (node (lf 565269) (lf 1130534357481406472) (lf 565269) (lf 565269)) (node (lf 17248821441) (lf 82472499068936) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597575) (lf 3375413) (lf 7010528436916257636364) (lf 1597575)) (node (lf 14966579355) (lf 10201022488) (lf 14966579355) (lf 14966579355)) (node (lf 35738356244535) (lf 1117015865104990262) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214564843680) (lf 137999044624410) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 95118293082253) (lf 3244399) (lf 7969786155846221561878) (lf 95118293082253)) (node (lf 12148056197) (lf 900819991501799478) (lf 12148056197) (lf 12148056197)) (node (lf 98531217785703672605851654) (lf 123159933616192) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177963) (lf 1130534359494672422) (lf 16175177963) (lf 16175177963))) (node (node (lf 10403111059) (lf 1277963) (lf 114360215797796) (lf 10403111059)) (node (lf 103915728511117) (lf 7084369473998944649260) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 15436873830) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 1130522267685158992) (lf 2056419) (lf 2056419))) (node (node (lf 84122774184073) (lf 126458467762187) (lf 15972810822) (lf 84122774184073)) (node (lf 3691405331) (lf 1008911881727377460) (lf 3691405331) (lf 3691405331)) (node (lf 1108004270019068054) (lf 134699570216972) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3514795) (lf 7010501413119470108680) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3277119) (lf 7969669061156398088212) (lf 2483200005)) (node (lf 88521223381137) (lf 8412679151501408124952) (lf 88521223381137) (lf 88521223381137)) (node (lf 1581121) (lf 123158187737146) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 134700912394272) (lf 15504007363) (lf 15504007363))) (node (node (lf 81605370723245044590002182) (lf 3506553) (lf 8191327228716233981974) (lf 81605370723245044590002182)) (node (lf 15503515811) (lf 1278010) (lf 15503515811) (lf 15503515811)) (node (lf 12101460469257547055112) (lf 126456722931776) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 61030076833871) (lf 134701986136112) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 86321931657349) (lf 12080021511) (lf 118758396592166) (lf 86321931657349)) (node (lf 4228243495) (lf 1053936877918699564) (lf 4228243495) (lf 4228243495)) (node (lf 14027448521) (lf 131956831289446) (lf 14027448521) (lf 14027448521)) (node (lf 7986667575) (lf 5534653800828964536328) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563942553) (lf 15436144742) (lf 14563942553) (lf 14563942553)) (node (lf 12685058197) (lf 1026943872423198772) (lf 12685058197) (lf 12685058197)) (node (lf 123709622509721) (lf 1130496974890811412) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260687) (lf 765686708141637640) (lf 3260687) (lf 3260687)))) (node (node (node (lf 319495) (lf 3195211) (lf 7231979442191768993812) (lf 319495)) (node (lf 2617548835) (lf 9150611964845915668504) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 14362001466) (lf 1597507) (lf 1597507)) (node (lf 1099008066820014244) (lf 1103486373316771876) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1187857) (lf 774702707851493400) (lf 7010555469509138186272) (lf 1187857)) (node (lf 32438747504683) (lf 119861130002518) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698537163) (lf 126457259802696) (lf 14698537163) (lf 14698537163)) (node (lf 1076488969238724782) (lf 1103500668712976446) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 47832447049751) (lf 14630838330) (lf 11811733552) (lf 47832447049751)) (node (lf 35737416605713) (lf 117659287601196) (lf 35737416605713) (lf 35737416605713)) (node (lf 712787) (lf 1130496974085505032) (lf 712787) (lf 712787)) (node (lf 2056411) (lf 666607516339306504) (lf 2056411) (lf 2056411))) (node (node (lf 88521223397525) (lf 1080949682677350424) (lf 88521223397525) (lf 88521223397525)) (node (lf 9076653868811560468630) (lf 123157516599350) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868874) (lf 1103469879702585366) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3277083) (lf 7674728314962298044424) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286739) (lf 3260715) (lf 7969669056758351577100) (lf 286739)) (node (lf 2080595991) (lf 7896026202248525037592) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371814629418) (lf 8486466144289054965814) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025179345) (lf 1103512760656707606) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 352267) (lf 3375461) (lf 87970996813846) (lf 352267)) (node (lf 55528894275589) (lf 98966515957812) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490495621) (lf 15704342586) (lf 13490495621) (lf 13490495621)) (node (lf 61030076604459) (lf 137999849930790) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14027202705) (lf 98966516588596) (lf 7010528450110397169700) (lf 14027202705)) (node (lf 26941055082509) (lf 15704752234) (lf 26941055082509) (lf 26941055082509)) (node (lf 129755929673868) (lf 136354476015736) (lf 129755929673868) (lf 129755929673868)) (node (lf 811059) (lf 134705073340486) (lf 811059) (lf 811059))) (node (node (lf 48929945346069) (lf 1117002667811340360) (lf 114362363281476) (lf 48929945346069)) (node (lf 12953460881) (lf 7896026217641687826484) (lf 12953460881) (lf 12953460881)) (node (lf 52232775720983) (lf 1130488178260787212) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 7969687068957837836296) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3506485) (lf 7969786150348663422988) (lf 1335443)) (node (lf 8191210140627843104918) (lf 8412580072309605793816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356211743) (lf 8855464076158700388406) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181475939) (lf 16442933274) (lf 7181475939) (lf 7181475939))) (node (node (lf 10537246853) (lf 3441009) (lf 882787995034877974) (lf 10537246853)) (node (lf 125905692565637) (lf 1035927980323160118) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 1026943873228505152) (lf 1646665) (lf 1646665)) (node (lf 16175177957) (lf 1130511270018580522) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161240211) (lf 1053936877918584843) (lf 104464745218086) (lf 14161240211)) (node (lf 8707655931444491223180) (lf 1008906383632285740) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972619) (lf 16107962480) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 1130534362313244752) (lf 1859763) (lf 1859763))) (node (node (lf 10805780631) (lf 1785991) (lf 122059750096976) (lf 10805780631)) (node (lf 12148170899) (lf 105565196386356) (lf 12148170899) (lf 12148170899)) (node (lf 5973401673) (lf 1130525561656688652) (lf 5973401673) (lf 5973401673)) (node (lf 3211529) (lf 7969732104954111623176) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 720657308937617428) (lf 10000343173)) (node (lf 123705863938193) (lf 9150548914451132366872) (lf 123705863938193) (lf 123705863938193)) (node (lf 175926222913568) (lf 1080969471201902650) (lf 175926222913568) (lf 175926222913568)) (node (lf 8634112179769926238370) (lf 1103500666699710496) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1433745) (lf 3416479) (lf 8191210137324945391642) (lf 1433745)) (node (lf 127005875298467) (lf 123158188490816) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311039013001) (lf 131954281152576) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507192090855) (lf 1130517867491098672) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 702645114753925252) (lf 963870384875814966) (lf 7969849217236121141290) (lf 702645114753925252)) (node (lf 11879702695) (lf 7896071249239915102252) (lf 11879702695) (lf 11879702695)) (node (lf 132505178595529) (lf 136355548954736) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577781975) (lf 6272523563778688778248) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404224882845061103626) (lf 1117021359777448042) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 30239992635415) (lf 15033860148) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930377) (lf 1130507970007253012) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162391) (lf 7231916385199915925512) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3211601) (lf 8781505944386189901844) (lf 1368199)) (node (lf 3422871587) (lf 126454038577176) (lf 3422871587) (lf 3422871587)) (node (lf 13624713411) (lf 131956025983034) (lf 13624713411) (lf 13624713411)) (node (lf 65428391780391) (lf 1103492970386636836) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 5435957261) (lf 83571943882776) (lf 104464342564896) (lf 5435957261)) (node (lf 90067113590792198824411146) (lf 1080981568782991446) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15772377291) (lf 14631485526) (lf 15772377291) (lf 15772377291)) (node (lf 202317723713584) (lf 16845881406) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 84023517546408279781031942) (lf 136348502523962) (lf 972881979022819390) (lf 84023517546408279781031942)) (node (lf 11215908654132681342992) (lf 14631141420) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698602707) (lf 1130507969201946632) (lf 14698602707) (lf 14698602707)) (node (lf 2105589) (lf 81372987424776) (lf 2105589) (lf 2105589))) (node (node (lf 103914386186389) (lf 774702702684110872) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581239) (lf 7379562420672666271798) (lf 1581239) (lf 1581239)) (node (lf 1826911) (lf 1130494776001740822) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 972852292208869384) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 8191075021639542636556) (lf 1106053)) (node (lf 6375596055) (lf 864774695634288664) (lf 6375596055) (lf 6375596055)) (node (lf 12953559221) (lf 123159933534262) (lf 12953559221) (lf 12953559221)) (node (lf 123710025113761) (lf 1130493676758532122) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1400971) (lf 3539301) (lf 7969732112650693017622) (lf 1400971)) (node (lf 10773348927598900822020) (lf 1026919681556774964) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 47833655337027) (lf 1008916280579260480) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407546245347) (lf 1130517866820010022) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1812111379) (lf 100066027552779) (lf 7969786163542802956324) (lf 1812111379)) (node (lf 1351106279510409228) (lf 7379508371979579588652) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465223) (lf 1080990369036763238) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 138004682096710) (lf 2056437) (lf 2056437))) (node (node (lf 18143619751945) (lf 119861129830486) (lf 130855037943876) (lf 18143619751945)) (node (lf 8855301943827497320592) (lf 100067638165556) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 103367511432038939215151174) (lf 1103473177566429196) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260675) (lf 720650711867850760) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3424567) (lf 7969876222341210996748) (lf 1089541)) (node (lf 10625612834976808763408) (lf 9150449835259330035736) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 11732417495893667069982) (lf 8855473083357955145782) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6913024067) (lf 1130493677161185312) (lf 6913024067) (lf 6913024067))) (node (node (lf 139271) (lf 3391859) (lf 107762206408726) (lf 139271)) (node (lf 30239724199971) (lf 109961632350266) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933703852103) (lf 1117015865776078912) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676909) (lf 1103500667370799146) (lf 15906676909) (lf 15906676909))) (node (node (lf 3556941843) (lf 1116987274916986924) (lf 936839987327451174) (lf 3556941843)) (node (lf 1433647) (lf 8855256905078282829868) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 126459138850916) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 1130534362850115672) (lf 2007269) (lf 2007269))) (node (node (lf 14563877015) (lf 1835143) (lf 14563877015) (lf 14563877015)) (node (lf 1482805) (lf 109963242962996) (lf 1482805) (lf 1482805)) (node (lf 48934106505241) (lf 1103464382010146836) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178765) (lf 7231871349203642138632) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 6272631656766815633428) (lf 13221601413)) (node (lf 123708011454609) (lf 1026943870544150552) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953559217) (lf 1035937872303685690) (lf 12953559217) (lf 12953559217)) (node (lf 195719848542244) (lf 16845635616) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1695883) (lf 94567060045835) (lf 6125057710773940551712) (lf 1695883)) (node (lf 1450151) (lf 1080969474155085888) (lf 1450151) (lf 1450151)) (node (lf 118760746287240) (lf 8634040106774604464200) (lf 118760746287240) (lf 118760746287240)) (node (lf 132507192058031) (lf 16443113520) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 810733705035423876) (lf 1080963975187660854) (lf 114360618450986) (lf 810733705035423876)) (node (lf 12819226795) (lf 7896107278036934131756) (lf 12819226795) (lf 12819226795)) (node (lf 16175079633) (lf 1103464381204840456) (lf 16175079633) (lf 16175079633)) (node (lf 206716307161176) (lf 7453115184498247565320) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 87421711769747) (lf 16644137080) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437512784544503578662) (lf 126455917625396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008925627905540248) (lf 1103496267847827476) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3293463) (lf 96766150443016) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9739988966106397196292) (lf 3391829) (lf 9932685332) (lf 9739988966106397196292)) (node (lf 11476967587) (lf 131951596797976) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 128657893703738) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219110) (lf 1130525563267301412) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 3288604689) (lf 900803497418096664) (lf 7969876233336327274528) (lf 3288604689)) (node (lf 129204361732267) (lf 1786012) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027415749) (lf 1117015867252473942) (lf 14027415749) (lf 14027415749)) (node (lf 132507191877809) (lf 138001863196740) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118208171548823) (lf 1105978) (lf 7969930293024530235454) (lf 118208171548823)) (node (lf 11216124835161333661712) (lf 1117015864433901612) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14698569875) (lf 1130514566271811592) (lf 14698569875) (lf 14698569875)) (node (lf 2007229) (lf 6272568599774962565128) (lf 2007229) (lf 2007229))) (node (node (lf 103914654638221) (lf 981879286967664664) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711606425) (lf 8412580088802280210486) (lf 16711606425) (lf 16711606425)) (node (lf 123710025195735) (lf 1130507970141470742) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195173) (lf 111059801817096) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 90169349013516) (lf 1597573)) (node (lf 12819112095) (lf 1026904284635545624) (lf 12819112095) (lf 12819112095)) (node (lf 12685058205) (lf 1026943872557416502) (lf 12685058205) (lf 12685058205)) (node (lf 141302345375905) (lf 1130500273828397082) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1206973497100812292) (lf 3391851) (lf 6494019608349008805910) (lf 1206973497100812292)) (node (lf 125905692565667) (lf 1116991674104348724) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 8486466149786613104704) (lf 56630687899719) (lf 56630687899719)) (node (lf 9224444023324234498218) (lf 1130525563401519142) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10134659219) (lf 126454307283046) (lf 7674728330355460833316) (lf 10134659219)) (node (lf 95119232770189) (lf 8855247897879028072492) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 1117024663613931632) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 16443326538) (lf 2056439) (lf 2056439))) (node (node (lf 10330573011789929414664) (lf 1035945571099918422) (lf 13959299142) (lf 10330573011789929414664)) (node (lf 3557187619) (lf 1035926877187293236) (lf 3557187619) (lf 3557187619)) (node (lf 122610110881943) (lf 1103478675124649996) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326211) (lf 8191075019440519381000) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 122055186694156) (lf 4630585349)) (node (lf 106113677910173) (lf 8633977029991542095896) (lf 106113677910173) (lf 106113677910173)) (node (lf 105565935550622) (lf 131953610063926) (lf 105565935550622) (lf 105565935550622)) (node (lf 15772459235) (lf 1130500274231050272) (lf 15772459235) (lf 15772459235))) (node (node (lf 385035) (lf 3408249) (lf 10066903062) (lf 385035)) (node (lf 10847144907794593103878) (lf 125354795368506) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 8855464081656258527296) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856929871) (lf 16845717546) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10182836929063844724740) (lf 963869285364187188) (lf 111061815083046) (lf 10182836929063844724740)) (node (lf 7449485359) (lf 900814488306401324) (lf 7449485359) (lf 7449485359)) (node (lf 12396716465226540187664) (lf 131956697071716) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121147479) (lf 1130534363252768862) (lf 8121147479) (lf 8121147479))) (node (node (lf 119307280490633) (lf 1117018059967332363) (lf 119307280490633) (lf 119307280490633)) (node (lf 169328347742228) (lf 117659824472116) (lf 169328347742228) (lf 169328347742228)) (node (lf 8120901657) (lf 1103472078591655956) (lf 8120901657) (lf 8120901657)) (node (lf 3293453) (lf 7969741112153366380552) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7231862348606289805445) (lf 3293511) (lf 91269397528596) (lf 7231862348606289805445)) (node (lf 8265006124671624773776) (lf 15033630744) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 17248559281) (lf 1026938369496236090) (lf 17248559281) (lf 17248559281)) (node (lf 1099008066820260036) (lf 1103475378200330276) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1433759) (lf 126452897726475) (lf 7674593220167616217120) (lf 1433759)) (node (lf 1351817) (lf 123158725361736) (lf 1351817) (lf 1351817)) (node (lf 1486230763019452426) (lf 14631370824) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1080995317913796782) (lf 1130511271360757822) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 30238650343447) (lf 12214919222) (lf 7674728336952530599984) (lf 30238650343447)) (node (lf 16040583343) (lf 8486466138791496826924) (lf 16040583343) (lf 16040583343)) (node (lf 123709085524113) (lf 1130491476527284232) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130777) (lf 5534689829625983565832) (lf 16712130777) (lf 16712130777))) (node (node (lf 711654513434574986) (lf 900805697582202904) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12819292327) (lf 136351522422836) (lf 12819292327) (lf 12819292327)) (node (lf 1117015867454455960) (lf 16845537300) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3522841) (lf 8191210127429340741640) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10268778629) (lf 3359063) (lf 122055723565076) (lf 10268778629)) (node (lf 12013887651) (lf 900814493943660588) (lf 12013887651) (lf 12013887651)) (node (lf 55530236715075) (lf 1035953265466703930) (lf 55530236715075) (lf 55530236715075)) (node (lf 135255904018658) (lf 1130534359360454692) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 10805715085) (lf 1026904284635267083) (lf 972865486348402720) (lf 10805715085)) (node (lf 8633859947400709554314) (lf 1835164) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13624713357) (lf 8855464093750886432854) (lf 13624713357) (lf 13624713357)) (node (lf 1153054011731837104) (lf 1130525565414785092) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 6715326495144419672198) (lf 1116998269764829248) (lf 118760007204926) (lf 6715326495144419672198)) (node (lf 16174686383) (lf 9150611975841031946284) (lf 16174686383) (lf 16174686383)) (node (lf 679957) (lf 1103503963624030216) (lf 679957) (lf 679957)) (node (lf 17249018081) (lf 675614715594063880) (lf 17249018081) (lf 17249018081))) (node (node (lf 846764701413228684) (lf 8633850929201975492632) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1482905) (lf 9150449851752004452406) (lf 1482905) (lf 1482905)) (node (lf 123710025162911) (lf 1103492969447112726) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211559) (lf 118756383326216) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p38396 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1da43818f27259a4b0c3fe88010f1a1e5440d87c5259e1bac7848e2b1e52149410980c6a59f1d946a18c8905d60dc2966c08f067e1d9474b8e1b1d3e146c37582131a86322406382eb0f92208c1b852c780ce01a47474f27867e1d9c79392438dd6345a793c7671d2e3c249618525259902de07e8093095e00241148f431db20cfc3b380b7017a03dc07d8f2724864b1c74b8f0925864b36402879d10be129c255846d0b163c64297860ca58f1d9c8ea8e56a48708a40368767248614ac8ea80e506ae38f2921c22900da3ad474b8f0906ae111407283cd0a5e0b0c78c880508da1e7442f84a69e4f03ec07b80b7009a024c19f8765258a490c79392c71d6a3a5c1ab92cb857e4b261328304a58f021c114806d0e521c7c26785a107c20612962c0f7258a490e9218e52a58b03dc05b833f1e4e4b0c9218e3aa58709b415f4f2781f603dc05e80b7100a1e7442f8f2724863922793c4af094e12ac234858d1e4e132c2678efc9e4f393477c88831e4d4b0623684a6a57f1a3c27152bd88da164c25652bb805e0c1295cc0670eca0af491e82651d560d5c182523ba4f638fa1adc095247500261ad8009040a4ade22092b587de1112958c6eb1e5900267a192b100120d6c9338345011e0d6c16a83df05b210f42228447045a08a495a92b9256e36446c68d9524c6354295cce3f1cca35ac9318df2a56f023c18580ed252d4ad629392b38a4a3c42958c00924e64abe9238ebea55b1f4c0b452ab8ece146c2938eb523aa3aea954c077000605a21b9c373018d4a9e04e836f0f724a96466881c80130b5400452a3a53e031a8fbd1f7018d4a8645d87d2a53f1f4c94ec8bb0f8947de3e391f702d10dce3e4837310471e74411529b841e084c7045299800e129a94bc33f247201940348dfca52b1a3c7005293811a023c70e529181f603cc6bc528f87be1112946ce1d041e37c2917c09303e648ba945c8cb0f9d498e032803d01e20644919c077018e39ae91987ac80130d6c004806f0e4e1c7c1ef867f05a12dae45487e6801300bc92e80330eda1dac1ad809325120cb47a187670eca0b1421e8445088e0384102822d0452087c27a82d9001239ac6f98deb1c020c243478b6a9cd71d94032928b0d1e2e1c2908e6b061239ea735ce3f1ad606440789262801300246f84d619cd6358425a8e6ca5170d140478ecb1ce2392c78e830901ee149c91c40099c7a3aac70e8ebb1d6603dc19f808d0232149c00452898eca09f418252878cd212b2942c45325070f7c21e52818b42060293fc33b00ce031c91c87c5088e1e5421e8801079a0af292ad23d088e0f3421e5245a4aa1ff2918c767246248e479788b1248949f61078168a4f707a4936527986de47f415e527791961ff293ac8cd0fc549ce3b6876b0eca0cc419a809706ae49c613b830490d3232c42c4799919a1f0a004c1d10fc61f9c3c887990f8621a4063800909bd498e032808f0eca498c06382e705d2323a927d24f0f9149be06392330fd549b63b3926b812a0782934c78d0f5a01da933c21f08aa1102932c0c724c71f04930c78d24bf1fac11c525d844a48b2920c11f02fd127607b924100ce08dc3f587ef0f1a1e543e087fd0f62031c15f807d093a3c5a92dc7d51152200a92cc16900ee495e3e7925591961eb2929c8d11169491e3b28097248d47d604c91f4a4a31f5c136924f857a49363ce8804a4970944313489f919e227a924c805018e1e743e4523b8ece48ea923c357060149168ea8f3ea4870f8422a843ca48308143b38207041238cc708923f812a48ea91ec26d057948ee09381e4a4730dbc91bc0c7246b206c919c8cb0f8148c607d836f10361e343e080c70a2e3c5a917c053016922c62918f168f4b1e94458522d8ece20e604a81e4887f154437e443d887e037c21e47a98f5220e290ad21510751e9e3d388c6a45702a428852298e7a1d5a906d20d1075489e1ce92258eb6488e1dd9221917e20a646788288f4723043d188510895487e20f877aa43b1d0c24f8596a43708b422080e30c15486639a877d0ec5213613c80348f571eac4265217889a0f64426883391a220ca90ac8d1104d484e1cd83baa423021c26c520f82c60f623eec7a70fb9483646888bca4171cd43b1487f84a218a2415c8d110fd0e56461882a87030e541c080e4a41302a412781fea40f1c9c38c91cca40b0d5c17e520386da08d4227520186aa0bfa8ffc6ab09de14228fec7fd1196206a8fdc4190ef547e625b8ff2837301ac08281b9011147de45487d484f7035c06e803484f309e413d8732a3eb14bc27a51f38e9618120e2c06b021a07142678088a3e31bf4383835323df14cc07251ed8e421cb42d251eb820a08740d6825a9107041403581c5099a0222131c8cb1105097613180cd04b947a630b852b0ac9479e3b28c8ea3cb116c8f1c10b072d478629e91df90b24776465886ca3b70d4c37245a98b521c8c2d151d98c3e1dea8ebc6150ef5181e39c82a90ccd181630380e10c09475611086170a5618228e9c06b0212132c04451d188421dea8e7c7290e36473620d877aa3970d6418051c984fa0bf28e3c7590cae471645f8891919e22428e1c125025e07f28e0c54d0abe03928dfc73f0b721d6a67ac5b119e946f63a0875aa3770da437851b98746109c20751b784fa0d5416851b586d20c42262c49f0989) (ReplayFast.packedGroup 6 0xce403192fb246d4c3e1b58065261e38f47298e490672148c91b530f80ca3afc19c92371e764bee291851f1aea4bec783530d8e4e1c7c342530b8a463a3a967c229259d4a4607e9290a613048492e5307888a0fc422053058e4e1c7c3b292b701c24c0e34286e6a5fb01b411492fca6031d9436f86e70dd2144c1b952ff86c202da97ec3e102fd4abe0e18455020a09626cad2af1b2a367297dd2d31bfa00e497cc19100ed49fe04b83570eca0c04182830704ca49fa97bd2d325eb00e404f52ed9e0648f2975c8bb10014b866f88dc71ace4b160c68168a56303cc0768d50a55f0c3c1858e60a51b1fbc92ac8bb0f61345603392ea99931a3c7494c358a4a3a3a4e1c065018e4a7c0b747918ece162c2c9860d1d3d02de05b92c486cf03ec06340b7816e0d9c7a18ed900121dac3b487270e3e1bfc3408f2125621e445c2927309f63452453c8d110751e46958879119161e561758ebe8f2302643b3876506ae0c1401984f501c24ada3c6c10d0c360982365c46f0a2119be045830f014102de05b8e0d00123a8c004871f0e4e3d0c76c83670cde10f41e680b70d960194344808f067e09b491e87ff0f22202c178876b0ed21d9437f880906d23c543388d428d973d0c3b2878d0d963acc749809706ae0c04182926708820c1c1328e4b040a08b411280f71e3a38a4293808d24fd1b2e032843d079a3d0c19f87670eca1c9c38f80990d1230d4071835709ea3a0c75880310a4a19c492e8cc513860b0c94688010f2a1f1445380c706da1b2a61ac7650ece0264394871f0882038411684f50b5600cc1828cc91d051e363b387651c0237c404c8357060a110401980e109e919be1b380b70ece1d94337878d1c0237c404c92548f1b19bc1b380b71db200247a187670eca1c9c38f878d01321a2461a8e8324ab0d5c182803309ea0fbc0708444986b1d943b3809900ca0cfc97983ef08aa4954071835709ea3ac471e803108ce149433880f70412497461a8a6b02c612b442e929325c149563b2876701321ca438f844501c208b427a85ab00660c14664ceb11d7619c42c98d028f1b1d947598e93012e0d5c180830524ce0c1c01782651c9649741f780f7041238a4222808d045a49fc2938f1c8cdf023c05b8ed900123d0c22a8ea31c1a395c10480f70cde149478a436b81ee03cc6af43679db21e3407b836708aa395a1b3c78d258a4abc1368f430d1e019c0488ed9067e1dac3b48765087a0f3491e87ff0f22202c178836706d61bfc664478d9e864abc34792ed258a14840488ed9067e19bc1028209041e1e341858e571b6649ec71848098eca33323c6c26d00ce0bc4404880b0f1a1e4440d87ff24aa0dba979c40325e30fcc21e466f84da019c19f876524fe031c18487c50f2a2004961923d0cde0f341e7843d080a0fe45ec8d4d07724bbe9108758a55f4abc75f927301260c1c97692c51e8614840488ed90eca0d5c1829267005e099492e92ef24fe03dc72b52ef8412083c70952ed816e38326cac3091b2906e602781b8a5d700ec03b5223a4461d62974ce930ce23c1a05bc0b725894b8e46687b8a46f48dc1b852c580123a8a05bd2c5016d4b4e78484fb1b514b167a192b18ce23c5294ece1b24a719c4713488f8e26494c44752818d7a347202ac055016947ae047806704da4b0c1788f278ffe23344054f03a53a20026d6c067258502de3b580090e3e1c9c3448f431db21da405b87031a2b4ac479340b7a5a602dc004871f0e4e1a247a184fb1e421d9c3b28d14816f4b4c00492c70e3e1c9c344822906b63d0c76c833f24e602dc6d692c5011e36646c78d91258603dc10392489b5b14949628da8816f02dc1148ed91e861d9c6d692e30a36149c2928f0923aa3c426d6c35b00da1d9c394871f01ce03ec07980ed1b5a35448ea81ad1e0602248f5801b0c364a02971d27325a6002438f87270d123b647a1876b0ed24b8c3818b85061636b43758f26a5c74b1c114835b067e1d9c8ea92c5011e36646c78daf25c64b0a973c20725cb031c04f92d18f82232c3db52918126013405a4f278ece345a781c06d0eda3c0c04481ad034e07f2781c76d0f3b01340278200816f02dc93992471d7e08a41ad80b724e612bc004871f0e4e1a247a18ed9067e1e747938f0325224b161858b84a5234b1c6cc8da91aa24b0c29292989e4f1d9c07b80f301da36446a891d501024b123cecf2701f603b46d640b7895e002438f87270d1208a41ad8ed91e8602dc968879d25223c9a3cec4fb067e1d9c3b292c10f3a03cc68a8d76a58314842928f068f3b4b1c3b387650f3a3454783479da5ca4b0c40292990f3a35dc42f92c0a5cb1d9c3b28e931a2b1a3c68a52dd90c21e8606387a10f954a663fe88050f1a1e743d6885f25314b4600492d1258e1c7c39386891e863b6419f8e831d62359c29280f325ba13ec759846d094e216442f878d0f3a1eb4402807b000a0afa971c80104264b863ca92df8f8a031a96ec76b0ed21c0c92152d184524b42921c76724863ad296dc0c70f821f143c687950f5a217494cd29900f502de004822906b63d0c76c80b71e064b4a96cc0c7094e1f1496bc8bb10b94b5618f8300a5a708a475f92d186ae4b3e1f084449e0712bc19f8f2709964b1c78a8f031d46149423492c3094e4b36402888910bd3c9e04792c70e3e1c9c344833f0ed6)) (q (ReplayFast.packedGroup 6 0x395a13ad34926da0734173821b044a081404882750d1e3ab471e834b05aa498c7304275879a4db4031937104ea19a495e82d51cd94dce16a8e7e84eb038406f80d90eca0b4437382751cfd4dc6048934926da086c112820501c2037c3b293730dce02449a480630cd24af47708e4926e23ac29b9cef31cb23b049b8c34324c54dbe25a84a6a6db0d6c706536b81e20dac71f536981be034c3b2923d057a4b269648e3ca4b3018c9548889100a0af4007800524b14aa603187b30fae4aa29b3c52711613c0e78182c2817f02fc1ad82250e561c7c15a936587ce4d8e3b38c1ca6c3031c21b87c71152211a9aec205032208da05fc0bf039a0b9c10d822506b6018c3b687691bd237dc078834726c211949ad8449130a0d6c10d8de9044a37dc22482271c124d741029239060e4ca46f882eb18a54d861ad82271c124d741128df7068e086c6f480f1040a037c0319361018e1f0446587b726c64bd46c65269a4d21f029b1c35b044e38249ae82251bee0d1c10d8de901e2081403180df26c2031c3e088cb0f5a078c6dc803b032e01da9b0c08f011637c49a78d8ca6bb148c6fe40bf8436089406f806307a24c7472180f1032201dc3d687af119623343e087cf0f724d7405f833b06823b0c7569329269e0c1c04e8da4a6bb089410d8e430322089c775820500c64d746e7811502d6164c770535f8a3e031a9aec2250436390c07882271dd6081403181e31b4a022c063851f0a32148c97b8ee2a6b73b0c1e88df2a6b308243b3809503ca044c0b49261a4c21f3a9abc119041e023c20683d1039e4d0495087e48f33005406387990f1d20464448810a4e31d947328eab012e49c29aac3530dcd4d4e9a98e32a66b09dc99a5353881a3b029a8c34d1d0521864258860a69f024c3b2831d06014b4696880c6a69b1f0c06347cd86a61bf209fc03b00c603c403c87cd027d4c9e07880e91c764c9c6cc534b9d5610347615349812e2a6a9a3d333089d4cd63b2809706320c0a946c18d2669394694682369c0f3944703534580c603a404e8079268749543dd5341823205a299fc35108810bbe04782eea67b0d341824a9b8eca2a6a41ec8cf10794cee03180f1041208dc0b49339a5421fba99bc8a9101d07863b680950ece078491681210406026c1ad8d891b724cd60cb8de8864b024c080832500a94cce46088508f431e844394a9b84fa0d5418249e5953604ec4f25331896a3892995c8890f354c9625c8e6b818e39ac03c4e519ca237a40cd8d589ca306540c98d5e9c0f381c72881911af94c8637b86e28f4f1e9c43d530588a610f2460c8c311811f263e480c69cf7388c1ad8df690ef233c43b4931873a0eea173c2e7264239ec71889311ddd4a26761876d0ece1da43b2844708ca086c0f2927b005e04846d28dcf011603b4020809d0f72233440e836f066e0ce4939c3051d5924c61ad876d0ed21dac992893124e64c14232821b24f64cac19a493192621db4395871f0ed60f9c164928905aa0cb4939532592621db4395871f0ed649cc99683e705924c92996c44726474c8c8f353058eca4c8c62652738eca2e1a498c76d0ed61d9404b8093066224c273dd32105ce39ec70f9273016e4c6c9825273a5f649cc049931b0eda1dac992d28905aa0cb2990c2e726424c6c3b28b87070611041128e30a64338c48f3872b0e3e1d941ad82d707ce3bbc99093238eca4c8c2138ccca6471d9461d483b88961eae3d5883aa6430e0c5c342e785ce479a98fd22107714bce37486de9cf74c6c11292b685cf0b9c98d8307248e1d9495b92f324ce4b3c1128e131bca38749908d5b032229ca173c2e71cf64c947114a09873a0ee2173ce7b264620ec4688827060e0f341d18a09265a4ca475682e7263e3a24997c2d505ae39a41848ec2a63f0f34996830726523ab4047835b1bee4c7c184830d1d8636941708d6f265e0814113821b1dd6390c931851f0a461464969d2d31dc54cbe080835b1bee02543b3876503ca49ec01180311c860824931851301ca13d41a98ee30a423bca994c0950eca4ca298fc095060e1d9473483b905be0b6c6b78ec3263e36941858ead04ee0c0a98fc0f3263a0d6c6fb81e31b9e04540c68d150f9a4c7a996d31b044a1112504c3a3079a39ec991883b11a2209c18387651c46491c98d843d088a3874114821f1bca384c97983f908a64c8470f8d5b061206441dc8a08a6530c0c180802f01be48b2991ce7b26454c961ad93249cf738c421287170e4e1dac3b29329084e333499583f917b2198469d828b1cf54cae04a876d0ece1da43b282db08ca086c0f082511a594ca61ad842526494c9e10d927aa64b1c5c39587270e3e1dac3b28c3b07ce0fd41f482d5059a35345ec86611a8a1cf469d828b0c5a471a991c76508220e8c1ce8c3b07d22f62990c2e105be387c1848e1686b7088c1ad531f83c604fc6e741e3812a1d9c0f1531d812a1d9c01c803b1b4a373c0f1c12103da078a98dc35f06a202da917c0ff245d36260c8818d1b7a49ec6c447cd8f9a23343d753199c3a1a3c71453178e0e1b8a98ac7270e3e1d9498153138a5a0392988c33906763a0a987c5330c114bee92383610ed21dac3b280b706be499c96792b701c20814112822d0dce1b8c94986e90e0e14dc98682d9059a0dac21e844706ee207c45d87b1261e37c46ac8de91c12) (q (ReplayFast.packedGroup 6 0xde1608191017e00dc0b282d11c450596102803702ca0644078834724b1059601b816485a3046499d4037858200dc74487bd1b3202fc70d82c1032203c410280df01a61d9411b82d10fe210c420688a91d062084180934f060e0dbc74247bd817e386c04682c1032203c410280df01a61d9411b82d10fe210344548e830f7a0c0418382e980720272168c119011a0b4201bc231017e0644078820501be018c3b6876907a2388c0468119006e07fc993823708ca1fbc3f8934f117622a475687b10fa61f1c1a0816b018e0ba403c849b1dc10ba601e82db1cd100de05f83d11c46023493980f102b2081406680d300c64aa49468ee525ea00dc01c803d007e36947348edf016a0c9418384ff26b63b8c19d851524710b0622382c1264e0ba297ac0bf1c460464046819101e2038406980630ece1d9403c87ad11961e2c00a846709ea3b8c2368ee0a51b4aa40c892f5007200fc9468da4a5eb03c4102806300f24ab63d888bb0fde08e2939c0df01a61d94132826d24e54aa69548ee5255a3b7c25a8ee0a55b02fc7118119011a08c40ac822f032203c41028063255a05ac3e788cb0f6e140c97a8da4a55b1d9c2c592ad0c094c9e05f83cd087a0f44711811904620564117819101e20814031876704721fbc45d87b10fa649a40b5858b0c0a4aa477292ad8c1e3ba42c88ee0a55312e4770528d8a063b7a934c1911cef03c461ac06300f90ba622382c1079a10f40c880f1017e081470d8e89011a046421382d1839e1f8c46687ed04710b060c880f1017e081403182d103c6386c04693410f9e1f5446588a90f5a1f1c16080c705d239744cdc03d00ed0ba607880cd01a6018c03b80370072366419280b51d0a0c7c98842c181c2037c393871f0eca30d49818ea683c7064407880bf040a39b40f18e1f0582385c99a82e91c390b060c880f1017e081407080df00c61d94133925925520d244448e33100a0b020f1c2051cda078c0c880f100c64d043e788cb0f5a266c6d0803900ed39b60c880f1067649624cdc063032208149a087d51152200c3e788cb0f5a03c407080df0eca266c92c80770692001401e8c5d05830b046dec6690dcd317676093351cfd266e0c8820501e20ba61a0925885a305943b68231017e07fc0f1c063032208140f193410f9e232c3d687d51152200c0c880f1040a038406f80630eca496403b833b06820d24002803d24e20b049a786690dce3b020f1c19101e202fc10280df24b20cec1a08e1f269e38720b2c0bf032208140318e1b011a04649a087d311761f940e840bf8e561c7c1ad8225017e4d949b6821b044e0d6c9a4816504ea38dc0f142758e3e1da4394808f011602446ce8eb31d6213ec2c985ab0c4e266a0f1c165269202fc9b6821b044e08941ad820500c6078c7568e3d01e2064416880c70f8a09d445d800325590b469a480e101be1c7c3b487650e520d2c19e8ec11d561b8c37b86270b563ac42c98cf884eb4db410d93491c7a064407882e883c74db410d822506b6081403182d104ea4a340c88e4303c60d0c01c80c70f82232c3db809d06164dc213ac2d1017e4db4112820500c609d4001931d02d20d0c95142d1843601c4078836b01d20b4471f4275843601c413a936b044a09d417682050953018c91942ed86860ce4761427582ca4db40e682e70436089c112835b040a038406f80630e3e1da43b2872904ea0b4417480c706860d141768ef30dc61bdc31385ab1dc2164c62e42e980c649a20f1cd9103c636f2168c1cd05ce086c07080df0eca03c407a8e4d1b2213ec7368e4a84eb0734173820500c603a413a82e9246509d60748165017e4db4112820500c602743dd87b9117623343e987c302da031c2c983431dc105969a4936d0436089c112820500c63bac7298ebb01e2023c1a18165018e1f0446587eb26ba112416b8ed482cb4d241138ebb011e4db410d8e530322038406f80d30ece1d949938f1d09ea3c4423785170a4a3bfc7948f3f007e12d427d86e31b5e1bdc9a2830b1da902fe9b680bf0436089c112820501c2037c06c80d300c61d9c3b283cd04ea3a7c7758e53269203c40c88ebb011e0d0c16a8e77007a09a493180770f5a232c42c878b264e3c7427a8f110066119c23782d1002a3bfc3348165096a12a2993c51d1e2109d69b680bf0436089410280e101be034c03187670eca09d49938e891c76064498592f926ea3a0c9948305060e00cc27a8e9301224de446687b9013a36649a78e8508920cf491c53798f861fb4063842d046d4dd605f92f926164db410d8e3b032208947449327040a018c047834324654be601c803b1b32078c6e1427584ea38de2918f1484eb4db410d822500c609d442c88cb0f5a38dc01e937525f2390a9bace37007a09d442c88cb0f5a4d249b6821b00c64dd471e92f981e24be29bbc34b1d814dd613a885d11761f1410d820500c601c40478343018e03c41b5937185ae38fa736c68f2642396271bc27510ba22ec3e2821b044a081403182d51cc239a471b808f068603c40634d6188920dd213ad36d04ea4dc416a80e101a6018c03887670eca39c427a8e6d08ce11bc2c98d61094939869a482d51cc14dc69b68063044a0f3413a928726924dc475f528781c2037c06c80d30ece1d9477184f51dc200cc2338593250e0b429b8c08f26da086c102834324c6) (ReplayFast.packedGroup 6 0x1db49a48e37066213ec24e86e9017e4a4c10280630672494c1168eef248e11247138e290a3a0dca929c037017e4d24949820500c63c4478e851d246d491e3b4876d04621d9c2328eef089210346224e3784621db43b492fb08ca3bbc2248b54967b11242068b3c893b38dc37480bf006e4d24949820500c6127492482d5248d4926176833d1d59491e06392370f82232c40d8d611d5a0c24734449d806e02fc9a49293040a018c9418447246a0ce424e80c6a46b00dc918d3491d7d47f69a48ebf0672031c3e088cb103635841ba8eef088e4a0a77fd2931c3a3b7e13684309d1b03cc07a8e3f0dee393201bc0e101be1d9401b8985a61a1b9a24ed23506e90bce2068c688453148c7704055870e0c0201bc03704520154160c2c106920d2c74442c19d4e0d1c77940559e86127401b822900aa02fc1608e9f1dd638b44c28ebb081a4acc4c28ebb04da02fc716808d040a038406980630ece1d9406387c30f8a233445d880b10ba0bcc3478f1d09ea3c44233846f0ce24dbc77f4985817e38b4046820501c2037c06980630ece1d94182803304ca13d478e8521086219c478842c1893a00dc10e82290eda1d9c3b48e8d08ca0b044c28edf1c763a248fe8e849dbf3b7c3b4876d0452087423280df01a61d9c3b2826504ce49cc18292711c7a47f62248cac9dbf149c1028063011a031c3e288bb10021da43b68229043a119421882bd0ce20f347708e0783c6090a4c2c7690eda00dc114821d08ca149c05f820501be034c3b28e1b1c46384c70f8e1d08920c144c282651c0d0b063b4876d006e08a410e8e8d08ca149c05f8205011e0b0470d8e231c26387c13684491c0d3a36293849d017e081407080d300c61d9c3b28e8d05ce386c76f92932632031c27a87c5253a389c233846f1176389442e936e9dbf02fc10280df01a6018c3b28305269e09946c7808b24a610c2746c527093a0814031808d1ca7031c3e38e499152221c2f942c18a4e12741028063011a031c3e288bb10021f0c46688670fc61f0446587b7006e08a407080d30ece1d9416084f51c9211bc29b84fb1d1a394c97b4e8d811a3a346cc803f013d394e03186712585392602a8037043a1da431382290a4e0814031808d018e1f04465886d1c92103463e4e499dca3b84636c4b90a790b060468527040a2114771868f058121163b387d7881a31c221bc7670eca10dc721449d806e087411480bf01be1d9c3b280f101e603a407a8e131c86396471f8d911c9a4d3c27d8e3d086f392c206868f18d900de01b8e0c8863492415f42c189ca056600881d080ab00dc1158e0c806f1cac38f8159006e0154160849d084a0f9c21883d11dbe0d1c2128159017e081403187d7045e394c13382bd100222ec42284368faf088472b47bd8a4a3922218c03700aa0b0424e83d102b21cac38f842507ce3b7c1a3806301e61f5c3de843123fa3cfa218c4311dbd47f6046834723fa3aec2068beca3fb081407080df01a61d9c3b28305060200cc18384f52472148478e47bd80c60d1c1e880f30fae3b7c04680bf040a037c06987bd17da47f42939360a3fb1d949189353060e0c023ebc0e101be1d9437386e30cd21ba43eb82c29dbf02fc7184e5381be2fb4206927108ba300224ec49d1ddd381e1a4806301e6031c3e087c5119622ec40d880106ea0afc35e8808916f0cec07080df0eca1b9c37186690dd20afc3ebd1fd06e9127606f8037133612741608055017e03843b292671c261f5c45b833b06820d2471f8e3d1cb2491c1c586e2916f038406f80d300c61d942298e3f01e622dc72c86e70dc619a43748375103e22ec40082bf25864b2245bc6bb016d0b0601b80bf01be0b044cd88b71c46499c709499b844208b472148b781be00dc160849d088e1f5c7774821919e22dc38947d780aa00dc07080df0eca499c21e83cd0f7a0cec1a083491c7e38f472c9247070e1b8a3dec063023208149b4880511121f5c0b785931c91127677592671ca50b0602a81590e561c7c21283e7058110c61e8834702b208140318071044210c4703849d268110c61108119011a081403187671c9210c4726860f0c0a162c0b7849d8faa22a4401936888630884102806301ea145c06387c5117620049b442d19c5a088470942c187a24d8a02ac03702b2037c395871f1c76499c1f38e8900aa078e3b39363084e31c202ac0371c76088474f930b01be499c74480bf1c36023410280e101a6018c3b281e31d4e1b8c37480551d060c04183824307163a14079833d06e5090e3b38cac80ab00dc71d80df24ce3a2405f8e1b081a314c06f80371c76499c744834301c21d940f18ea70dc61ba41108e9f261608fc02a845d1d09015605f8e1b011a081406680d300c603cc1b9830706160c246cc80551cb9078e01b8e3b0442037c0ac92671d121cac38f83e7017e386c39481e31d0610345f68c530486289c0b185ab18cd078e01b8e3b04423a7c06f92671d120d2c98580bf1c36023410280d300c61d9c3b28301060e32b422e8e8501e648e201bc03705823a8c116819101e2018c0f182d10fde1fc445d88a90f621f4c40087c7104201dc0c8820500c6000c0b5819108623b542c98ec88863001400080f1040a038406f80630eca0cec1ba80c7057e1ba436186e309390b460c880f1040a08ea0f1c1e3079a4c120b2c0631335)))) (q (q (ReplayFast.packedGroup 6 0x3b0475a84fb257e47542a881ff06a638f42328eab08922b2274dc08d00c6031c3e288bb10ba00dc3b3846d1e6e4b54071860d0c12162c25284bb09723a6c3078e96a5ab025c3e188cd0f1e1f0446587f50f5a0234031876506020c14183801d005e099413b8e5d007a005403b8291022e06241db81531b853cde236809700c6031c3e288bb10ba00dc3b387650ce212b42c5860d01c60c1413284309cff018c97b4c5d806e1d9c2368c5d097612e479b8f2f0a56183c3044c5d812e00dc03187670eca129403d858b007200f43068db51cfe038c96a4a9b8f8a22ec40087c111961eb4760809715363a9c21282c1006e018c3b28c5d069a099c0b28305057a0624012802f079a0f440bf8e10a6630f4492c532f8a3a145c75988b11e314cb619e83471d094c9e3b4876b0eca0d6437192730e0d4b2e03187651d1e3ac404b8359259505be75988b102dd4c16393871f0eca0d4c98152fb82320f444e152f78ce210c297ac34d269d4b6e22984409e0b02643b387651e094a1623781010a213c16294810f250a13d23dec0631e2e1ef478252d38d7a2c2a168c67105a14b26031923ca583495440652bf813214c43b3876509ea009c954d2a90dc54ace28a806308da4aca95ec063256712e425352aba47a1ff494c9287919619a440d92870dbd2cf607980e91b4124a601b852d0eca1b8c37b9273167a24a4072806f262924a6765876d0ed624a2939c765012e0c1401292729253024c6d58331061624a259ececb1d6610943b687690ed604340818e4b08ca36ac198830b16794aa604c9282a4e71db43b58765012e0c0418280e504ee49ca94bc4a500f24a362c5818903014a1e3748374a50b009c072524fa49e031a941c55b01c949ce0818334a46b025c3b28359060a00cc3b3853109e93986334843082df018c3b28eb31e32025c54d835901ea05ba458c52d0e4e1c7c3b2809715360d64981416f860a12e47498277068e39c405fc0c7007a398201bc76501be038405f816f01e603a407a80371c3e363c71584fb264222c201bc76718e200dc10f9235081a3bba929c7650dc63b2437b8f08a48f3cfc2c98e109d1b1ca438f85ab0ece37c475d8d918b2633ba21bc0f51e5900de0b780f301e200dc71f928502de03c40748d9101ea393427d8037269238f474684371cb13a360b780f101c2037c3b28e8d0dc51f2e3e580c69de7202475683451de517d63b38c71081a37c475d85930be93c560638e618f82232c3d6807a9caf12e40c68078988b06340b5499b80c606440b5416f806e0b5c0b748b1806e4d2405f884785ce4c64719480986864dda3dec03f096a01ea21ac86d0a7d0dce206801103a905be0b78ed88453164c633416f817e00dc9a49293040a038406f80d300c61d9c3b2816f0dce19a4114833d06e608741108435018e1f1445d885d0f7a3cec70692bd0b263c84256846709e91ef605f803726924a4c19e820500c6031c3e188cd0fc6389c7588dfd081a04640ea44359e2a148c79d437386e6395a168c06325b508a61b98e57043e3bba0b7c373017e00dc9a49293040a018c0049249045205bc01b9349001249241b980bf0eda1da416887bd086a384c71e8465081a314a21ac0bf006e4d2494980092492081403180c70f8e22a4423821d02de10d44048df1081a3792404c0bf006e4d2494980092492081403180c70f8e22a4423816f086a1f04465881b0f5a08741b982d10eda1dac4048e6105aa00f4196836f00ee36540c6922f1b8d202605f803726924a4c102840d05ce0bac94b42d1817e00dc9a49293040a018c72c8ec104423cfc45880c70f82232c40d937306120dba0b7c037269200249248373017e4a4c1028063101205bc7198e5926a608741108e111e7e046445880c70f8623343f181d482df018c05f803706e600249a4924910124a4c10280e101a61d9c3b28c4502de1a3c3de80c70f8a22ec42e88451c260b44714821d09ea3794713846708de164c99884a48f7b1ef4293899aa3fb1d9c638416fa526081438f87291c7a3874955821d0442031c6f88ebb0f8a046445d87d31d62164c2d5816f084e319a622d293040a0b9c99683cd188a38f4955821d044237c475d81191386164c7584c45881a479a4cdc52504423c42404d34925260814114c99b1c86388c7798ead1dd608741148df7018e04643e188cd10ce4afc1028229018e1f1445d885d250e0f3477087958b26270a1b9c03701c2037c3b283730dc600243ca84491ddd1e561b9803701c21d9406f86e300121da43b6823108ca47f43ca9349249202fc3b3924710124d4c6224809817e00dc9a49293040a018c4045247817e00dc9a49293040a018c7798809a4721d9435f8ccc8f2b0da4404836918a600dc9a48794a3fb1da43b68231006e03843b280df06e61b8c004846523fa333c9a48449265e3ab28fec037269203843b280df06e61b8c00492490ed21db41188465017e1dac66791fd013607fc1988a86a3fb112477991fd0a36148429292d2a3fb02fc01b93492526081403192369c6f4b0478b851d1e4512763e080c686e70dcc91a830b0ed21dac01b87070dd202fc9a49293040a018c78a91fd1b66147427d8f2086e71da43b580370e0e127437480bf26924a4c10280630eda38dc19884fb06e63aec7588eb3045a1474924923686e71da43b580370e0e) (q (ReplayFast.packedGroup 6 0x18c3b4876b0eca4cb40638ef7270b19a49c1c7070dbd4dfe29880e30972004404680630eca4d9617680c70f823bdc465866910da4e1a75cc5310022023401b80631d563ab419e80c70f864e14466858b0b2616343f18df126fe3ae29a9cf1726a314b478453398a6614b47945321818e4e343e152db8126026428652bda67208ea940c46d09bd3c360ea800300f50dce06387c3119a1f8c43383729e0708441098eea80230b5c0084ef78f8a22ec42e87c3119a1f8c95992bd26fa3b8a008c03725b6004254dcf03018d26be1a0923c82b31d941a9932080233bbc008803702b2144c4d79305153631563b38513006e18240e6876d1c6e3c2427d84f723aa183c2a881ff1dee3c342608adc95371d9c28980370c1207342928e371e5e3c1427b860f0aa20d34762935318a926be28989af26ce3cfc292838c935f144c9824159802200dc3b3815915363a5c0878c71135e26c4072840d26a12a6e108808d00c6056498282c1018e00dc3b387270e3e1a241c682f30f8623343f18211011a2a6c2fac40d03a50566008815905820154393871f0d123a8c3b382f30422023403180c70f86233443387e31e5e2a6c2948f2106e70dcc26f4159802214b479640118bea0044744815925024c147a18ee126831d9c393871f0ce24a363448d18a5030234299852f1dc23d0c771867108da4e3c9594c6d90b631ae4668866802300442fac5130a2e146c9828f16802305640089305058217d2443c097069a03922fac767006e18342c59305011a084403180c70f8a22ec42e82d10f82232c4368e8f25f637f42cf936485a3018c25c9390802308440ac808d00c614cc16080c70f82232c436801118da3a3a008c08d0422018c06387c3119a219c3e088cb0f6e14bc07180d70eca004425c93611e0e138c26f868f000e17d2008c08d0422018c06387c3119a219c3e088cb0f5a1c7c29987270d1214bc06e80111e0e4d0426f4011811a084403180c70f8a22ec42e87c3119a1f8c3e088cb0f5a00dc3b382d1081a075463581130022000c08c8671094a01e49468e1085a302341088063018e0b4454d41599dde221c0ac8037260a0e363b387270e3e1d9478b86891a3231c468e89af0d7a10346908eb1069a0e326d4c063018e1f0446587ad00f60014218438d8eca025c180838d01c9221e0ac8ee102b2018c443805581c6035c3b387270e3e1d9478b868918e2347468c840d0d7a3ac402a8d20910f084428980e301ae02343b285311e0e3a3c1a380c70f821f0c46588cd0f6e1f8c43384df000e0dcc2faceb125ea0c046d48307014105663b387270e3e4e0c982868902b23a247a182f38ce234620acd383260a0b0425c8517011a00dc03187670eca084406387c50f8e22ec454885d110e4e442c5815902160bcc04c84f5004e00c4072834d0bea06bc0c042f38f8a22ec42e87c3119a219c38f87270d12145c04682f3257a4a0426f92e89b333a0c97a8d98a503145c38f87270d120bcc3e188cd10ce023426f8f2285e71d9c2508d1882b3145c25c93050f8a22ec42e87c3119a219c3f187c1119621b410887670eca0bcc0ac809909ea119c29f92812579056625c8517011a056495e92e909ca1af42a142f38a6e1da4313876705e62a6a0acc08d02b14e4625284ab08ce11b49b892e91e454e0e9c18eeea71f216c9c6c8cd10ce137a9c5cda525ea3ab29c1c4b90a2e0234031821127060b049c4c0c70f82232c436853ca70f1b7c3748542a70b018c3e187c5119a22ec3f1885d26fa12929c1c5310422145c29b808d00c61dac9c180c706860d1c74192f50a194e0e29884b90a2e14dc01b806300e21d9c3e187c5119a22ec3f1885d26fa12942c5938126fe136466f53819e76164c706537f81ba4dfc0db8180a6ff0844046811303a14df6108808d002211b40ea840d02dd4dee01b92daa6f30d7c01b92b6a5b70d4496d5377818e4a7c0b553758ed21dac3b2931786be4c5a9b9c0930a194c0e3b39372866f1c9c38f8765066e4c0a99dc0c70f821f1446588bb0f5a217499d84a4a6e73b948ea8e42a3bf12e428b806323be0cdc1af83591d5a3a241369373094a119c23693711dc54dce3b2885910be232c444886d100a150c15f86e90cd21b721f2c3e50889477e28b87650dc61b9c374866923bd4dc63b3876526df026427a51df8956477c2a14e9ba6da02340318e9b1d961bac91b536d867e0d2474252439d563a0c338924290df00e404f87b9119a21bc636536b80de0d3c07253699d824bd46da4efd8ed21dac3b285370a363c5c77cc35d262d2ade04c87670eca14bc27a846f08ce00c401380370c12103417284250eda1da43b593051df213ec8ea860f0aae15441988465156e3b1462c8b3f06d2310a762c4bb096a3bf255bc76d039a07fc76284b5156d3be61a1808d006e018c74b8ef904da00fc25a807b0f5a232c3c587fd002a48f408b8119079a376470181a902fd4d9678684c30a793c6e2ab870692531d9c01b85130c12103410880630a3a145c71b935d1e32475430789291c963c6c1a9819b1d961124728807c9cc3018c73052fb8422023497d53618a663c5a9aec4bb09723c6c3078f18a69f1bac29f534180c64cee003807a9dbf4ba476f52f78a5614cc79752d581321d9c3b2852f09ea11bc01b8609084a07343b687691d623abc2928517096a) (ReplayFast.packedGroup 6 0x5be289932680fb3b3c755835924e500260088009016e4de4004c00702de02340318009002201f49a49249018e1f0c46687e324623bbc04685f480fb0dcc03e88451dc102fe6648ea680fb0dcc770807d00221da43b581e3017e3a9a0f1c373000e05bc046806300fa0b0400480110ece1da43b5876509ca078c78b8d1d0d7a1bfc69044e586e63ac20f1c097018e1f04465881b0eca2a6c21883cd04ca078c181830706dd0dce751800700fa05bc160871f0e4e1a243b382f3000e0dcc0468063018e1f0c46688670f82232c3d687bd09ee4a0479143738e3e1c9c34487671d2e0bcc797407d80fa0cde4228eee80fb001c0b7807d26a200442728ebe82df084410393031e0501f603e816f00220bb4004808d00c6031c3e188cd0fc60cdc2fa8e88866f1f1445d88010f82232c40d852d00c61d9491e92c3079a19a436e86e906ea078c777416f800e3cb203ec009011a018c03e852d11620cdc7568211018e39a43e184b5119a3abc3f1886709ee4df426f816e80fb002400387651d2e3ad47728347012e0d64182830104220994183807c817f1bfc3b387651a3a1c9c38f8d210d7a4a32004c0111db1001e00887690ed614dc00385130a2e3bf438385170a363c5c3b28513261a1b72003c009000e14dc00887690ed61c0c05f407d811a018c06387c51176200491c82bd079a078a003c011000e3b22004c0070a6e00dc004835f088a0f7c0088ec926ea00dc1af8445079a023403185331d1e3c4419d821324fe031c9768eb08013001c29b8011011a018c004807d26920f9492485330a623c0c7838ee106e63ac203ec00700fa0844770407d800e3b8429b80110ed21dac383807c89cb00dc993407d811a018c0038009067a031c3e188cd0fc601f43b286dd09ca10340ea800f1cc23a3a272c007001201f43b286e306b23afa03ec08d00c61d9406b80e30a663c0c7478ee1068e031c3e087c5119622ec40d880100fa19a436f86e9246e0dd418381e306020f3491e8eb080fb3a3c03192c3259500260088ec8800f14dc00887670e4e1c7c3b4876b000e1c0c03e80091e861a246de82f31d0901f629b80110ed21dac003870300fa4d2427280bf9b7a3d0a03ec53700221da43b580070e0602fc0468063058201f406382111e8636f4761407d858214dc3b4876b0e0612e401b87670f821f1446588bb0f5a217440082d10b16183462e8dbd248e01b403e4dbd8dd6397203ec58b006e018c753924700f601f40028189057a0f340c24c5d8e3e1c9c34487671d0a0bcc76e4007817e14dc00887690ed61d9498b80110a6e02fc1f280370ece001c1088f030c1a162c8ef43e58ed21dac3b28ef8800f02fc25c8011011a00dc031876507ca0bb406387c10f861f1446588cd11761eb43f1885d100231742068e891b5248f403d807d0cd20f3400381890dce129406d858b02c606146fb43e580220f946de932d06763a226dec3e5017e12e404680630eca031c734923506b236f477b4e69811a018c06387c5117620043e188cd0fc61f04465881b0f5a1d947418ead1b5201ec3348003000a1b740ea82bd0dd2109c1ba43e580223b0c755923506b24e1a05fc53700221d9c3b4876b0eca02fc9a483e500121c0c2728e6904223c0c7a18ead0a5e1bac771868f1a3539a600880bf26920f9400484e51de612e40468063018e1f04465886d269e3d0a62ec08d00c63c32272c767269631c21f2c0bf01c600dc29984e51e060f9494d44e5817e038c01b928f09c91ec676a85931be5139629880e30972004404680630eca4d9429880bf2692004404680631d5a3aac759833d08da4c8205fc4b90a6e00443b4876b017e1c0c3d884e504223d0c72e86eb18ba3b0a72ec7671a4131760318e851d7219c494c44e5802202fc05b8011017e1ec427284b900221ec462e88451d1131760468da90ce23d0a3d8d36d1e8513963b5876d00221d9407180d70a6e02fc3d88301060a09dc19a8307011a018c06387c10f8a232c45d87ad10da21742728e5d0a6a3a6c62e8f229cbb12e427f853f0dd61ef23d8c71f0e4e1a243b4876b0e06490c76044e59d0a49c476e82671cfd02fe07184b9002200dc03187650a6602fc06082131e063a7c76a8441088a111c1e684e525563aea272c0e301ae1d94182830104ca0c1c93c40bf8a66038c008808d006e018c05f8445079a139474f8ed50676031c9768f3a89cb00443d882e509ca4c441a08e8489cb1ec401b80e3017e11141e68441088e14c425c8011011a018c06387c5117621744008e5d09ca4b2474944e5811a018c06387c5117621743e188cd10ce11b495984e50cd24c0417591fc9cbb038c0318ecb08da12942c992cf1be51ec60718037017e1104223853101ae12e4008808d00c61d947348305060200bc1328277060e3cec769833b1d26397401e807b0f5a1ec446588bb10b2207c95983770cd24bca769c0e301ba0044046803700c63b2c938846d007a01ec3d688cb10b21e2c25280150b16164c2c681171be63b4c6e581ab03013cee3b280e301ae12e401b8441088e39a4180830700c6031c3e288bb100248e475cc03701c611141e680d725723a12734c0630eca3aac741833b018e36a494387c0817f14cc79d853101c6035c25c8011011a018c3b2937f1d720c1413b93871d123b0c734833b017d4e1e29b8011011a))) (q (ReplayFast.packedGroup 6 0x1f4004809909ea00c4233846f245a3894719929d096a149425389c910ba22ec3e280c701d210dc27d8d8e80131c7c1b987270d120b040ea800705ce00dc39587291c6e0024168835b0fc60f9c2d5834d0f2a023c6da868f25d23c746cc8e009b6b1d9c04a803703ca044c1ad800700fa38449238ea707a2270c4b5c0f101d22ada168c71f0e4e1a2400380371c5638cc70d8847021e19c404b834d138e0392004c3731c6e001c03e82c103aa0b9c01b80630ece1cac38f80f5001202541ad81e50fc60f9c0898121069a1e544b5808f018e1f1445d885d0fa60b446c885932529002607a8e37000e38cc70d8e290ce200223f1c76d0ece1f8a423c007108d075616b81d492cf001c17380371c5638cc782931883ab001c0ea8daf01c6035c17380370ece1d944b393531c4e079401783051d621a3c7838f051e1136be07180d7000e0b9c01b87670eca14ac97b852f1c563c640f2868f005e0c1475a49678e3e0dcc393868903aa038c00380370e52259c7828f2f1c563a5c794867106b6380c2d58d998b26341a4b3c00700fa0dcc16080e301ae0b9c01b87670e561c7c3b28d9906b607941f3802f0226048418281d301e203a43ca8ab70d1e392c93d8daa8f2b1c7c393868912ce1e526ccc51301c6035c00382e70eca38cc70d8e292632024497a83051b1e09940748e7e83ab0b5c0ea438d8d1e3c820eac007071a075403e8373058236620eac0e301ae001c17393610a5e07543478f069b3303d428980e301ae00dc03187670eca33241ad81e5005e044c09083051d623a3c6fe8dd3011e0f440c691f683a7144c00382e700c6074c04780c70f8a22ec3e98d910d1e3a4c7008c551ba936460318e111bc6315475341d38a26038c06b806300e2074c7418df101220f44063929f25c133260038e2697cb12e407a851301c6035c031800903a638046ea808f00760634735438d86e60e3416b80bf81c61d9406b8767006e079401783050242044c1ad800705ce1cac38f83e717ca14bc05f8c5d842a384470084358d1e37c205fc80901ea144c00382e700c610d44b3808f018e1f1445d87d3017e018c3388e111bc631561e892c4886b1c7c393868901ea144c0048e93086a38025f2c35b01c61d9406b8767006e07940178305101212e407a8513000e018c03e8e8d011e4e2255bce5924f636d24b5c71f0e4e1a2479f8e9f1c1219c421a49679d8219c474147959d0637c421ac3d118710e3607a8513000e0b9c0318e3306960e349a49293263214bc03e8e531c590e360038e330ece1c9c38f868905e6386a1b9c007006e1db43b3835302b210dc21a8e231dca025493681e5004604841c680071cf6388c3b38095006e07940908dcf031a4c7403185130a6214cc7718eeb1dc211b41b94435886a05644b3876506a61b8c3ca930492cf1dac96d4795806e0e4c9b5443582b2001c3b3871f0e5214cc3ca84351c564ce41ad89671c051e56003853300fa144c06b8159086e0d4c03181d5011e0d0c06387c111961eb43ca49678b56364221ac2d7086922c62c98c44886b001c299807d0a62144c06b8159086e0d4c01b876711623a4c0e98e291e3a0d1c04784349163001c299807d0a26035c1a980370ece1d94433835b03ca00bc18288b1068624a61a38e82916311b404884b902b210dc03180c70f8a22ec42e93810949219e0038e308fc7025493681e5004604841c6c38d01c91ef62c98c451bb11e56003803700c61d9c713835b03ca37f40908dd30beb00ec272c18d00ed10d61ad81e51c02044c1e88794871b0404085820286e712e42c98079066f12940f1c8690f59056629681588177001c01b87670eca388c75680950175075600380370ece1d9471380bb1d61074e00380370ece1d947148eb301774aec0f2407d842a0864704835b1c59004604884b900c61d9400480c70cd21f0436f88cb0dd210d2004c06301224b749594007800e03c40798009002238fc05b805586be499a008d37b00130cdc00380f31db2001c074938b2462001c0748d9900124da401b801126820e32008c0090ece1c9c38f868905e60152004c00701e6002429681591d9200242968159000e03cc01b80e7167a024c3b380f500fa3b0c206896701ca0d7474284fb1d9602f405c808d00c611b40088e0717ca4d6c2018185143605fc2c58075022612940ea927510b5004601b80090a5a056400380f501e601f4761840d0ece039c59e809312ce03941ae8e85017202ec0468063079a48f40e98804801310dc003c011000e02dc9bc80078ece078c3eb800909ca4d9c0038f4306e63baa272c1e3001200dc2fa84e500de0d7495f87bd1dc2147477147bd8eca144c37180370ece10344b5928289cb1394770884503c5074e44487e903a513962fa84e503c6002428981cd006e1db43b3851d0a461ef47758ee30c12475427d84f70c1e15440ff8ec515b91ef600485230a3a001c008840d0f7a2adc49447bd85ca1db43b3876b1e3a13ec1988daf06162d0a2fac1e3000e3b9478480110012144c1f280070a3a148c78c8ab71e5113960048513000e004401b8ecf09ca0d7492992bf0a3a3b2a272c0111d86078c7648009000e004428e85231d962adc76a41e38012001c0f193671e86149462a8f108487112412143738a4a31520f1c009002200dc0b78ead1d62148c99792d51d75) (q (ReplayFast.packedGroup 6 0x75600382e726920dcc03187c111961eb40ea868f0bea371a0eac7c111961eb403185f51bc5074e03c8007006e1d9c3b58cc906b6074c10a820b00fa37a48ea927b0a19074e004801100f20b046648767012a00dc0f28121086e0d6c59e80110582002403c8cc903a607542908f4283ab4ca40488767012a00dc0f28121022610dc1ad8063018e1f043e288cb11761eb43e98d9103aa078497c8def09ca370a0f0c09100c6031c3e288bb10021f04465881b0f6e0c1c00382e706e21af421882c3000a099c1e880a11bd60c7c6c641d580c637cc6e58c551d09074e3b38095006e0794090811306b625ac6c740798022002400382e703a64d24423835b086e075462e88470ece025401b81e502420d6c4048e3700c60b440f08eb31c023754047803b031a031c3e088cb0f5a01e425c935d1b5e18220f0c767012a00dc0f2811306b6202400382e700c61c7c394809106e6031c3e288bb0fa60e3430686090b16169c30981e102d50e3640480630122031c3e088cb0fd61eb400382e706b60dcc3b38095006e0794090852b1b5e0e34437868f1b122adc224823685a3211c3b38095006e0794090811306b638dc00382e700c60b4404880c70f8a22ec3e98373086a1a3c9238c451bc510d60318dc711623aea1b9c4351c210b460318eb31c02375478e808f031a164c9bb41d59d963aac3478edc83a70044003886706b6074c03e87e3017e36ba0e9c00900220b044338767012a00dc0f28121022600bc38f835b086e38dc39481d303aa183430485a70c26170c30785c703c2290c25c935d1e5e3a5c0488f3712d5075600882c10012219c04a835b086e1d9c01b81e5005e044c09081d31c6e018c3ca80c70f8a22ec3e9879100220024160886706b61e543b38095006e0794089872b0e3e0f9c21b8e3703aa0b44994830706e51e56394871f0b561c9c34480911e46380478e92e90b2626821b9c71f0e4e1a240318db5247219c4645842715350b46765935b1be61ec404889c283ab219c04a835b086e1d9c01b81e5005e044c09081d31c6e018c0ea879505a2023c76f41d38eca038c18281d28207025c00380630eca038c182826508620afc03e9299097236ba008c009000e00dc3b3801117ca0dcc03783e506ba389c04a926d03ca0394090810286e72f940088cc906b61f8c004801117ca332404a835b006e49b421b876703ca008c0908d9906b2044c99680631ba618342c58db91d0637bc6e18e93011e06340b587cf0faa232c45487ad0f8e031c395871f07ce00243b687670ed214541b98e0723aa11926e9c00900222f94664809506b600dc93684370ece079401181211b320d6499680631b723a0c97c8def1b863a7c047818d261648ca6dcc00917ca332404a835b006e10dc3b381e502424cb44b34d99806e1da43b587650dc60394081870692cf37f44b38dd282071db40814be58022002401b876d0ece219c04a926d03ca008c0908be507ca0d740728103821a040c1014be58022219c1ad87e3001210dc3b38095006e0794090932d262a0d640ea8b3d9d2638046ea896787a2063492c47e3800e00dc3b3871f0e520854105807d1bd2183430486130b4d10de01b80f101e648ec59e41d588da1474048932d0ece025401b81e50242044c1ad8063018e1f043e187c51196233445d87ad0f1e1f4c40081d5086e1e466f78dc30f22311221bc767012a00dc0f2812102260d6c031826d002a00ec6dc83d1247907563b38095006e0794090835b1b8e37c40ea8e8280230024003803700c61d9c3b280d701c6144c2968533086e01f4008835b03ca00bc090830505da1f8c7838dfd1ba6024401d818d24651f8e00480e30eca035c3b3803700220794017830505da04841ad80070a6601f429687e30cd2259a176c2ed24923aaa4b3cbe51e591f8e3b4876b0eca4e0a1c6c43700c6371c6f88eb50076395a1b9c4371d2e380c6ec81d5831a3452008c0070a6601f429684370a26038c70f8e291c56389c19e80108013001c173803700c61d9c3b283730012388c73d8f43012a079498e80310242373c0c681d5011e0d143478ee309ea3b8428985290a5e10dc7728eeb0972085c73541d5801202ec1a68eac80130dcc01b87670ed61d940ea800926920d3c3f18967108e14dc04c84f5250a4daa004c1d5000e00dc3b3876500120e3404c84f51c4e00c40f2438d80120dcc16081d5000e0b9c01b8767199202541ad81e50fc6044c090834d1b1e0e341ad8eb31be208544b54d8f80c638447608ea7042a0f449288d9092d71d9c04a803703ca0484089835b000e0b9c03180910a421a3c7418dc71be206341e881690faa22a43e380c701e203a471e927b1b390b46003807d0ece025401b81e50242044c1ad80631d823cfc6c8808f26ce1f5445487c712d6031a004c37305820754003803700c61d9c3b280090c1a162c168809909ea00cc0188467245a38cc70d929d0a4a12b442f8889100a4cf4003806325863872168c1d50ece00dc004860d0b1618241b982c1000e0b9c38f872905a20d6c3f185a7069a183c2e385c30c2610dc0f08d8f148612e49ae868f1d69363e01b81e106b6018c7088ea71cb20f449ac42d19c6e001c0318e331c3638a4423867108da4cd42568e1710be099c4448805057d002638f83730e4e1a2416081d5000e00dc03187670eca) (ReplayFast.packedGroup 6 0x34521b9c7830e0d06b6036821d035a05fa1b3c41d06b71ae419643438b921d2c3b14337867a03dc224836e85e74a9440542ed8d721422173c61b04b90b46304860b0ade17b2160d3370fcd090e44488488453212c43540c791961f82008c52d0a190026132800906b6001c0088d771dc63b2c70082d905be4cb40328e931ce20f4413382bd100a22243df80c7043649ec6d581e5811603b418780430139031e00482650022001c6bb82d91d260b7c73882671dc64cb41ad8e0100ca0f4415e87fd1196206c395871f07ce3b2c0e682e70eda1da42328e4b01ee11245f0836f05d60c1c9948eb280230d6c04a876d0e2e1d9c395871f0ed6031c03582d905be0f9c1148243043649ec08281c324da079419a81e700364ca41e58089002238341608d9505a2111c128928901221d9c10a82ed2472144c28f86091d3e0f4459642ed81da36ca168c7170e3e1da413084090b9e1d8a160c011045202447428dcb1b423994755935b008e0c3413382bd100a22243df80a284873bbc3b4876d08ca0d6c395871f07ce381a0eac01526562012063c0070eda1da46b78d6b018e11941218d5e818f024410d926d03ce49ec1ad80070ece35ac6ac92b11aa2355419e8065042a0104160809d0f7223343e181d5018e35e428f91d51b010b06003830706164ca46b342bf822a062c0b440b7812a089c05b42758eca4cf2132c2e103a508a603280671bdd078610e80e48013002416c81d3800e36120b7c097239500260048e3082b301448e9400980123bba03ec3590dcd0026004807d1e861c9c38f87690ed61bfc34087670eca397468e86bd1a31040e03382be80fb00243b6876b0eca074c04b835906020c140128277066a040c07f807d0eca074c1ac815880fb039429687270e3e1da43b587650e0e01f2081c1d306b21d9404b830504ca0c041838009265a084404681031d263b2c7258067089203dc91c88b702dd040e004876503a60d64081815981c22612081c76b0eda1d9404b835906020c1413b833504ca0094183932d04220234003816f020614cc07280fd045235aa081c7690eda11949968211011a1d9c0f0822901fa03942968627258e05640818e3a82b30234108932d02b21f1445d88010ed21dac3b29385057d08a60038d651abe0dac03384492471078600387670ed235ac07e80e50a5a189c68841d58a2a0d9a0e9c8451d7d05660ac8ecf1c9a3ca407b935e82b3145406380fb01f238fa081c449194d030e02180bf81d64b9a05dc06726ad02e62e88628816f043c050c52b01c9002600482e10e3e1c9c34480070ece35946c382f31ae9002600492f50ed605642864079a5a2028201bc37f01c900260038009006e0b8403c407d8d0a1b7a03cc0070ece1f5c6b74037800e0b846b3401180220d0c1a08e88802324a4756400985c2356a003c009000e02dc9bc800680134dec003c007006e018c3b38765001200447118ec31cf602541ad81e5086e00bc0188113024201e477184f51dc2038c28985310a5214bc05d83051de63d0c775808f042e0b440634079800e004473d8e230ece025401b81e50242373c0c68009086e4c74173809100f23a249a48ead05da1a3c7a1807d0952085c1048eeb1c8614cc8ea83e480fb147477040798122001c0088e7b1c461d9c04a803703ca04846e7818d001210dc98e8d150f5e23343dc80790412390c93d809f1b4901e600480111d86001c73d8e230ece025401b81e50242373c0c684371a2a1eb446587cf0f820cec048811300c6031c0b585130a3e162c3068eea80230024003803700c61d9c008807900de4d2417680bf020602e4061820b00fa14bc306860926e21f8c2c5846708de0d6c2cf8e1f1c4e38cc7098ec50c2e1294715885923ba0b02081c7650ece026400380370ed21dac0e98f171d92389c0f2803109ea14a40818f0883a71d943b38099006e018c38f872903aa074c93681e5086e00c4089812109ea144c294852f0b56078411482d1018e023c0458df11d76367493d827485a3018c3e087c5119622ec43687d30582380c3de8f28858312e49a7422980c63b047088de31e5e023c01d818d2649078600382e71daa37cc3d88dcb1d563b3c114803b031a023c25c82eb268a2d9c0598da083a7001c01b80630ece387c6f292931c6603cc29280c70f8a22ec42e81d326e2119c2378e25096a12942c585930c1a38b20eac007006e018c1ad8e1f252638cc0798525018e1f043e288cb11761eb442e81d326e200c4233846f1c4a00fc25a929683a7001c7198e1f0ed21dac2948e2b02071c0c6de40bf80de1d94298835d25520f9203cc7670022001c01b806300f202e4061807d0a5e18349b887e30b16119c237835b0b3e38947138ec5007e0cdc03d407980124cb43b380110132001c01b80791d92389c74780f306b60794090896680f3002400880790eca1d9c04c80370e561c7c394810306b607941f3803109ea02fc294852f1c063a5c79485ab07a2164c60a4103a65a01e400380631c66387c70d929d0a4a03cc77f810326e211bc71284b51b524a6400582be8207001c7198525253a386c3b3871f0e4e1a244d3810280f3001c01b853126e200c49168e308023001c173801103a64d24423835b18ba01e4783801103a64d244238767012a00dc0f28121001210dc1ad880900c602440ea8e37018d))))) (q (q (q (ReplayFast.packedGroup 6 0xd461a8843a9d7f04b441c4ebb8f1e1eba75cc06526ed3ad602e80349d671dfc9054eb181a2033c37142f386720dbc17982ee9d5f0ce4134830905e13ab61118127030d3aae10492a302d93a9e112835708753a8e1ca88509d3f02cc1014e9b86a2111274bc53323b53a4e31686569d1f1e043bd4e8d8ade17a20abc12103bd05460ab801b02a13a2632a862b0d39228632a886511413a163be877a9d070ef473fc70f0cb139ee35787069ce3482c39086609cdb20c41dc4e6b89de36f2734c70f0ca93996045808f1c01398615683ca9cbb1d4c2d54e598f0a0e4437f4e578216188411091f09ca71e0c3bd4e518f0615743144417882e1dea726c55123fd392e27785ec9c87092c3114e3f907e0e544984e3d8156143271dc63f0d3938de27785e69c63190c01a4e2d8ef21dcc37e4e2b810e136a712c3570881388e45f875a9c3f1cdc38b4e178f0a1dea709c6430c8200d2708ce030c4d382639f875b1c0f4ccc2264e03849e09040724e0186d20c4a6fec39d082937de048808f1be5230646088a09be718bc34a4df180ce217c96b924d1bdf4b7c00581028fdb1de42844237846e1fb404e46cb8d964dba6f5cdef041e37aa6f7cdef2106085c8674def842a084410c9086881b04342064deb842608448554de9894e078c03d40a1844204340504de58c8a1a726f1c4b5097645826ecc6011bab15bc2f34dd38446049c0ef4dcf8d72143a6e5c6450dc5371e2e886229b8708541e881689b7b15bc2fb85e683cf048410d81e703bd31763548c5c9b73077c935812f0bcd226644c87fe9b6b023403383470422493a14bc7f9052e1e4a6d9c0b303fd36be01e807a9b2b1b9462a86e288cf19342334329865236526d2c553072d36861a883969b33087c12c4d958d620e5a6c8c7fb0f35363e92281029b1b0f4408a880b24b605a2231c3f30875116e231845b0ef5362629584cf0ac9361e08f81a7029d36161338165248a0af26c0c7ad0a3212726bec4570ef535e63da8d779036150a6b7c21d1add35d6115817e9adf11740d782588deb1ac437a877a9ad71aac3514d678c7e197a44dc7b7013d078603681e08df700e444d46f98df61be43bd4d658c5a1962206c61704bd073e2068211039d33261168cc8916309a417888b10529358637286e31abf19143514d5b88d212926acc6d101c9355611c809f0fdb4b8c3f64d51916a125268ac53312cd33261af91ee98bb18fc351429789020a5a62ac6450d09311635386a28f7f0c343df489b913601da5f2c39d081d2cf624a86b50a192cb61dc8829109e112a55bd2ad00ed2a6e01782b2935f1a8c31f864d0565269e1e689c284f309e415949a1a48a202a4cdd25500f5261639c8735081125ae3cf882692cf0d7c37243738aa20dca494c6ad06590cbe08f817e86570cbc3bc832a91a3154c38348cf86be1102466c6ab0ef5232e92a807691871ea438948bb8d5a0cc245cd25700ed22de960807a8f7f010c13482f110221efc04e48b588e611c439948b384261272404c07724ae2022458c7f9101922ae19d88a981da010c187889291470f2444ec05902a5226e3d78899a5c6027a44ad2cd094d224e04592a680f3022c03c443180ce10c2446c0671535222e0349298911308249314883867a358243dc34725f504fe08b813e857f082415f48738412266a437c2091cd90ba604582e890d70d048f54867898647e203dc06300f501de0318076839f02340e742bd80ce0af2051c08b01450bc604782f083a302340e844a780d2129a04ec08b0139138604884e0894b01a425244ad80d212b2255c06909550b0e03382c282d701940b5416d80ca05b20b4c06502d1137e04884de89c70244271409f8116027a1a1c735068520de461883690cb230c4494813919e204a3c9c8bb0f251fe645d87f8893b232c24e478b91961e2a42bc8cb10c9215642b88549087215c421483190ae20c240cc85710311f7e42b87de90c7223443d485d9166228a42cc8b31135212e4598862909322cc44a479f91a21e7a423c8d1113921164688898904b212c445481b909621ca40bc88911551fee44487fa8fe322a43f843ab919a0eaa3c7c8cd0f1d1fde46687f68e2722e4389479f916a1c4a1d5c825075500563cf80148f371e6c00a47978f2e00523c9c79300291e3e3c780148f171e2c00a44f581e2018c27a480b80ce26ba404c11900ca49f2402c21f255d200698d92b68ffb025c90047e7812e48123f1c10d23d1198639b866087971ce41e5469f8eca1a7a182c09706090bf604b82fc85ff025c17f4301812e0c023f0c09723910c0e04b83028bd31d9c2f446a38eca1a8a2f5c7670bd517b63b385ec8bcf1d9c2f3417f80da05fa0c2c06d0309061e0368186811301ac04440b5812602d20c1c06d0305060603681808cbf1cdc32f46678e6e199a331c7370cc5199639b86648d431d9435046a58eca1a9234ec7650d39077e04a81de84eb025c13a47d78e9248623eac05111051f4e03791b68f9f001c6c047c7800e35f23e2c0071aed1f0e0038d748f83001c6b547bd800e35923dcc0071abd1ec60038d588f2b001c6aa4791800e356a3b4c0071add1d8e282877a8e2f1ad43bd44e580da087427245f5823e054a27ace5100ed13960d7817e834b087403681a52481119e3258034886f0c5421ac82d07cb22cc40b438d81e6) (ReplayFast.packedGroup 6 0x3aae1e883471d554a962c585d4a53f1ae40598510a3df0f44226517d8382177a8a2c1c704c131b663684dea1b303640118838a137036c06c908d88a2110a7fec82907713e16316865490eb47bc3ae45c98516196a1f6c4051ffa0fb495288750b92261c06c80cb03120984011801721b241c4884818b254e25460358f6e90eb45147c2909b01b2101406592a5031209847fe85ad07da14dc0358951211a261c0cb84d508f626643a3856710ea1622846c0dd01b201b48464de9802600146f4508d8c1642327c2c0d901ba01b403591450c163e128a2d2a512a2058c4cc495187ea254284dc0d907da0374305909aa21301b40358f86a1b301b425c90bf0322440a838c06b1f413d9e357865e9ecb3d9425c84bf20e13d960358f6709623d920afc15f02b61e6284dc06b234a414e25c9002a0931adc3bd4ffda0a60fb484d904900d63ff425c91a0a1370fb429b9001130d414e1f68537080e426c800c06b09b12cb61cd8b2c9fe339b47494fdf80d640043388fee87db3fc482983ed1fbd426e84d88fa9fbf037406c806d0c163f7c3045097a12e3ebc0c890d8a18f23ec4cc85b7130d426e2de8986a0a7037406c874b0c153fc620283ed00de426c8a2806d218e414c7f880db01b2032c2038261221206441fa88ed07a2110c8be509b87da414c84d8405080e3fc403680d901960984846819b11f5426e82983ed1fe206549524ff180da01ac7fe8f850b223fc26e5c6851b961a1a829c06d07da16a44d2504981ba0364036860b0c121d2c7efc56f0b4d0fb6952818907da3f7c7b6806d2092414c0cb818d211d414e95283ed1fbe06247b68ff920924a6482a504983123fe40358f6f03123db40358fa100da01ac0c58f869ff3008c00b83c702a53f7e06e80d90c121d9c39a8761080a1dec06d86b101961ae41cb806f00d6100494f82e29edb036406582610836096a1fec0dd01961ac42b243ed87da4a940c4806b0f9e1cd406e80cb0046005c3b083fd1fbe3fe47b68565029e054c358921e9fbf0624011801720924a9c7ef504980da432a7efc18d0322414a7b6c06d00d63e147b68f9e87fb062406c80cb07f90fb6952818901ba036406585c90c160fb495583fd880a09821f6c0d901ba182c0c48023002e41240a983fd07da3f7a824c06d00d641247c28f6d83163db2824c06d2552065c8244fdf81b20374305909b0312036c0368023002e110c4a88fdf2552065c95390489fbf01b40358f8507a23f7a955c06d00d63e7c84692a9831203640658023002e06340c8840504c2414c953c40102a5426e0c480d9019601bc036806b0046005c7e0909b031a064482e90e102a60ff413052a5880e23ea951c77b253f005c01286b50d720aca74fc4211d3d4a7641483baa5370d84171529980da4a5e0c88197209549b693688e292a7058c4a95295867610c2445c88b0205485e1078211242d4a3e096812303f94a36133899b8692040a438c53d133621c2026c04d01fa0222944c6d90c8a19fa943c0d1019e1b9a942c46909fe3f9a941c5e310714a0607f81e901691c1606580c908de016c01a47018e021dc4382527f89ce376293ec1ef02ad49ee054850c908f211c413425784ae1564313527989ba1a42939ca9702762782938c7830aae18a2936c13b121d49ae45f88910ca9498e3a987329d071e1c8fd4879890621e42c4870d0e2219648ee83ba90f321e443e884910623a0a929c48324a318bc32a524f89de143a924c63d0cbd39a673483baa48f1dc4274850c914318bc4508690a4871af431a86909abf108435c80b3066112262448491006922be04c80971abd219643288aea48318bc32b8e6d9cda225a91ec093012e1adc1568332a4770a841954d8f9b1e01ea43ac8751056166259ec099012600b400c8b3d0a1548c606b80d50132025c39087490d49483e04c80950bd548161a0849ca3d3026404b8c5d012600b400c86ab23d14806357877a8d4b1a8c35286a70dc947f61548660a3f3172c2d251ef917e20a449851eb8b7e04ec91251b78d6246da8f4c50f0a1a154424a51df8cae4776424882ca3ab024c04a82009223106c04980951221474e3a785a6a397035c0698099012a3cec30585eaa3930e545045115a0660c3488d502d861a0c24816501ba0360c2c88a51b78132024c2ab850ca2c318bc32b491184a207fa472c8e502762442867c747241d42ae418887ca0431074810508785d61054349908390ba21023d4c3d90f521d62810c2a106653d0e41e88348f531ea446444178e72105a79fc02901a6061c4d88f3b8132025479bc56f0bd93cbe39c921e9e5b024c04a824b03fd3ca62a886289e47024c04a81fe9e431c2438685969e3b09fc14087329e33023c19c87c89e2f019c133878a9e2314842368671095912ae33884aa9e1b046475c4f099d1a4dba28fc0910a3e1272783c34704324b7a782c0ed01ee3d22781c26705213bfe11281de89fb13f43bd4efd821608840724ef9869a0c6477bc27705f93bce8d991470ce2468a775c65b1dcb47143ac4ee380da16a2770c62f0cb13b7e02e8d509dbb23043494ed98dde3ace3d288c487bb381c8de42298e963aca00ac22900290f561ea870b07b93b5619c833b20413ace2e28eb29da7232c3dd4ecfa6860272765c6b50cbd3b260748ec58072027a761c09706ae0392760c6ab0d3d)) (q (ReplayFast.packedGroup 6 0x1dec343862507fa3d226d6c4bb1b593d260358f4910ce3e3c83f8fec9f1f12ec7fd4f49a58a41fc6d6c4b923591a1e132877b01b6036406581bb08ba098431086f908af1ae41cb40c38d0e26dc85780c308ae12e425d8dad235a12bc25a84bb1df63d2400391930a021dec76a8f8e9f27008c00b841d084205327c7c06d05b644a488590c91f1700f47b9c0f10322082455b4f2584da10c26d6c687136e42bc0618457097636b476a80db01b201bc036910b228e43248b480f103220824437833b26620f34846917e9e1f0a2c1df8de3a3ba196a6d6c4af096a12ec77d8f491bc636b277dd1211df5378e25d84b5000e036c037806d00c200943bd8501232242cc8998de30c2e13e4079833b21ee462410486b90d56141428e82ff206e3c3c8a94dad897612d425c8007095e3c948c591050ef5115e85780c320fe42bc22b91a289870d046d64457818613044db8687215e130c30b8f49000e440c8c38f1308ae14043bd8f73213645c27b9c06d217e08240c880f100de3d5695f913c88af01b485f8209032203c4789806f227a001c06d80cb0046005c1e6886f22ce0fcc7aa85010ef60f1c22b814d08420e5a7aac06d217e01bc89e86f7234e0d2492c4f0f807243ca4bfc9d106d225fa261cf49000e468478784c1098646148ce86251daa42c27a4cf4920fe18548d24f49897212ec8d8861523593d1e10a9330818742bc03580c31fe601ac786cfff00d612dc7fd4ed58376008c00b83c703ea05326bdc671120120763fb881c9127224c7f94d738d661dea061d0af00d6030c7ff41f98196005c0fc40c3818601ac7f98d7180d6224e2598fea82ab01ac6bd8d73096635c2061c9b70d0e42bc88086170c2a3d242578023002e13dc28185012242475c1e3889301860b6c7a3867302aa036c012842103de0bf40358f0501b60364037806d03120fcc21d8f551daa3e0c7df8f8f1f9602ec7ee40c38d0e26dc857910109ee140c28084af2242224c7a491d7078e155c30b80db01b2032c01180171e1a49f47a38397063610840a680db01b206241f9843b01863d56037806d00d63dfc7dc8f8b1f8e02ec7ed40c380de01ac0308fc31f423fdc7ae8fb11f223f841a380c29e8f01ac7eb4f0d80de01ac94d40c3812214740614ed580de01b40358f871f863e847fb8f910b220cec10480910a3a3c32449c6171e923b547a388929e93037406c806d0e521c7c3b385a70c193d1e1e48023002e475c20d840302993b5603588d723ae115c7eb48d780d609943e04893888e0d8444984190669224e891806b1e0a036c0368061004a0bf446b8ed51e8e224c7d48f731f5e3e4c7d582091e92147493748938086224a7a4c193041208ea7a3c06f00d60cec19c8fb29dab01ac782806f00da01847aa8f491eae3d1c76a82090a3a48e2891c0db00d6009418382fd22463d2c1848f4ea35f1d048c6d2ef2425448e185830f1f45448601380170e6e1252880c06b200542c6280877aa15f26dc03590af2162183c80150f3861601e2858d0af00d6400c34389b7215e42c4257861121e612c40e09100a23b4414339510180d644048828feaa20301ac0e98672a1fb008c00b873902a543e67fc877aa1e742bc85ac06b1ff53c867908674a16301ac7f990af936e1a1c85784b5097e001c03690b50c1e186c30c90bd22023c3c0e081911ff21dec24190b0a16b01b40118017233a42e40e0861302a643f41e480f1032208248619120a15f1a1c0e08687136e43e430786130c2243cc85a90aea1631ad447e50af81e2001c257806d0046005c7fc81530e720f243bd9105216212e48579123223942c6078806d2162447c891c2092185441601380170d6a1252879c007095e009c00b921f21e612e487a50f9800e12bc0138017224646bc25c9105243e463430d90f8a20b187430c9104a35f009c00b9185220212540e0861d0d6a19ca891d0b500da008c00b80f1235e42f40e0820902a60f248619122a35f12bc25c91af0c3246540038027002e487e24a86b5038219ca861d2ad02c942d600384af00da009c0118017031242d424a8153029e1cdc35a921f0c3a18643089105032242f425c90c2a20b441425c9100a16b01b485a84b9230a42bc30992a8a16b42d48c690b10c26064487a50b58c1e186c85a819121f14b2e95c90faa56f03dc0af52b1896a464a955c8bf1052484a83fd2ab233d1a1e83b806b0f2a12bc06e80cb00de01b44a884b9096a12ec95b907d20f641cc82f904b20fe183c46e856507fa13dc2819079200e1474343803901d226cc33892b1210109c6138826f0f3d4b263ab92c78f3e22f2962c06b1ffd4b0e7b6877aa58306ec95c52958c7a19828afc72d0e42169a898c06f050a40d603582e28ce7008c00b81531e5e053a0afc33b00c24d343e492950f1e4934339866d0236047415e879f02be22f43ab89089157070406c80cb00de43d4898914504b611740f9915f088e22ac81a48898122222295fc34726614aee25a84bb232646b48d884f70d0e46aa95cd1451eda385a958c6f70de641943bd833b25324ac482a529980c24a64104923298db20a41df468788da147406e80d90cd2182c2c58c6d09591a0e34387210d05451606c80cb22894ade01380170e6e12546e852b1838e3db2957c3ed0ba907e60fc80b4a557130c8d152a9832243ca953c4ef0d39) (q (ReplayFast.packedGroup 6 0x12bc3948523133a037406583fd0aca01bc03580610046005c7b781c125823e847e189970dee1bcc7eb833b0ef60f1c0af814d1eba07bc0458045017e3e424cbc06f00d61a0c802867113651f661e980030ec701ac7f984f99fd612c47fd407980060f4c0aa806b00f23fcc0358feb00d613e430d8fa089f312c485a4079800601ac03c8ff283f318643b1415f9f2607e203cc0c30bde08c400187d90ee2189c035815f0a0a01e47a2415f8006030c036806b02be164c7c3415f895e05540e083d30006030c723815f0bb6008c00b814f0bde08c43ec87710c4e036428284f903fe36f441c48e1846201ac03088e10f963c140758f5091c30cec76a44ad8a46037406d806b10c212b433486710dca40123ecc0c30e5205541e980031c8e26743bd86190fb201b40358f7d09623e023ecc0c307a6000c0aa899d0e521f64723877b0c32265c01181c1002e054c1e4814f0f061e1c3b08523041a16b406d80cb00d614444708509253e0e5c4e18fe7250a3eb47e9826700964ada4e1c4b11fd5265e0358f651ed11ca62f7806d00d61ca438f87670f6216ac2c98996933b01ac01180170e72354c0e0815282bf01ac39a85c50efe3fac0e984830e2e267203cc00302aa01ac011801700f2174c20081531edd01e61e9800300d63fac075808b0186055400187d9041a44242c985230b5a01ac0308469008a01e416d8fd71ede0cec0e087cb02be21844e14079808a12c40758e470a46083406d806b00c200946c18ffb03a63ec430c877b0d721aac17f8fcd06820c3403c4ed586823f12723c06b1ede07047fc47d9800619ce037806b1f85000e3ec803f000605540618ed51df619cc30d86191c8e0834078806d1af642fa723c007209e391c0e090f88ce712bc76a800302aa41dc00381c122fa1d843394efb8fb212fc001919e90df0f444374ed58fb200fc25f800302aa030c257806d217e467c10b8951220603c46bdc191156d254630d83fc91571abc92447d987a6000c8c3456b918a1d72001c4b9096a0f4c8c784b507a61bec0aa84b507a615ac30d8003032243ea2b5c003031212e425a800707a60554257806d20e615ac0c890b68ad743f406c80cb0ad622ac87a911f1daa098423083c9254515ae87e80dd019615941fe92ca800705541e984b500060704839400381860f4c25a84b90df6164c10b85230ad6463c469806f00c244d400191630dee1a0c6bd91968ad70f4c25a84b901ba032c25780c302aa148c37d85930ad615948c7456b91f2085c2d685c512121d7445f88770b1215ac0b587958be220943ec46fb80da42da1e9c155018617bc25780270046005c1e99105038212540a983c90cc2070439386fb223a1d842ed43d382aa3ea43ca8efb12a241ec281861b200e0f4c82a4efb80da412a3cacefb018601b43ca859320951e567d480c31df612bc3ca815480e70cec079806100064b7c0c4807325ae057c4e1c4ad001e0ae44e14d7d88be35f23cac95100d61e54291912101ba032c037806d00c241ec82f904b0a0213dc2818565042e41e4803809108da00e40748faf1e22420437b90650676000c94c8189257241527d7c0e9012201bc82f80db00c2009442d92d718d64b8c96f84e105d20d04345830705fe418a7d4cefb00d612e47b747a18f42150277dcefb20ed3c2e13382bc9df701ac3e18155018617bc25780270046005c88281c1092a44740a987610792176c37d866091370bac8dc487d8f4e1d7237dc06d0e5a1c842d543d383220f4a2c7c87d10620efa2c6c73f0eb50f4e07886fa82ab3d240368fa907a612ec86484af018605547d4800711360f4c25a84bb0b1e3bec2f78ee3232641f48b485010b1a3ebc8ec81912215163e037914687a701bc89e806d217e05548b380c302aa3ea444d80070bde0f4c0ca819120ea3c2c87f858d1f9647621e9c33b1f5203cc061821702aa226c2f78ee324b24cc41e683d3079e3ecc2c788f9080e0ffc4d19223127d3ece00390751e1645bc2c68fb30ef63f2e28086869f67036c06c878708853ebe2918061042e164c46d800381e60cec24e8eb90f5a000c03b489b8bde3b8c7d7806f00da01847d98f8f22d2451c86484f70a0603cc19d82172356226c81e4fb38bde3b8c7d7806f00da01848b290bb22721a1c0798217067613dc28191992072226e28f803911353ebe25790c7133216d420389b49f5301ac7ff80c30bde3b8c7d98f0d80d63fca444c0dd01b6009c9b89267001116363b98ed50c49055603581551ede055483b84bb20f9055606181551e9216343b985ef1dc612bc06e80cb00de01b416d8ed50c4a159437b8683111212ec8a390c92366164c338899e91131a1c27b806f00da469c892913d217e440c8cd8527069222222c6c7730bde3b8c25780dd019601b40358ed50c4a159437b858d1fde3dfc2c789988b1b01bc34185ef1dc601b4035858d1f063efc7ef8593133d16362c6899882ab05547a4461f80d636b478641558186055422f876f04ca12bc06e80db019601b437c856505b60e5c30f83071f5e3f2c7c784bb0a06442c86491291f5240f27e5c0c30bde3b8c0358fff1f67030c2c689a49f5f01ac7f986870a0601b48819125217e40ec7d4c0f1032200f476781648d0f461c26091a282ab12bc343912102aa3e3c78584c11de93e3e25a84bb23251a1e13285ef095e) (ReplayFast.packedGroup 6 0xfb423180c5017a08dc97180c31eb9118e27d820900de01ac2318f4d1ea20cec07b861e88c701bc0358061056e3f0a228c04908d201bc035806108a2164c24d8f5b056e3f02228c209022a01bc035816b0fa24b8c0618f4d1ea23d6c19d8523095907e60c481c712a241c408a860f03f211a4024820900d613ec22880bd0a4635547ad445180de01ac03084511f6a0adc7a8445184120454037806b01ee35547a68d711eb507e6104806f00d63edc7e78fe9067603dc2c985231d71057e05d8073018221cc4a881d5038e0624001815f03f214740358fa100d63f5c037806b1f8603dc104811500d6018419d91f707a23f820fcc06b1fed057e05d8073018221cc4a881d5038e0624001811501b601bc0358061004a07e47cc8fbb1fca3f441048469009203dc19d823725c61e3c0af82671f923eac17e8307063e02747ab41f981b603640fc845108c512b610480f71d7107e605d897d00e60304439895103aa071c0c48003095e07e425683fd0a1d12b64be8951038e0624035860f0c3212b410482171f3d12b64d9877b01b601ac0128dcf0aae1aac17f8fa100de01ac7e1846d0a3a01ac03082b711c23d6c2c984ac93671dd428741f98a3a0454037806b1366183c0fc8d7f1aba358c6b48d71842e164c07b833b1d7126ce0359071041235c44d980f71fad35c6037806b1fae0cec7e149b3895e147475c858b133b164c957497d81b60364983800892a3237c048806b09f63fda46fc08b119701ac7ae48b98c321dea11bc7d1046e4d32439c0c10ec51e5617788111e31187e08a92a51d710e363f787eb2542127411bc49b02d5075606080730176000c0ea876283df03ac11b41d580d6360c0f786f7200a01bc341806b022a01bc03082db1f863fac7d8867108d2012413388df03aa4a320f7c4af01ba032c2b2838d0c1e18642e386b903dd0e3606d80cb08060e5a0f7c26501b6032c0358d7d0ef60e5c210891b0b26400a060c073038e02ec25a861f0f2a030428190fa81831e5403981c700de438c3ca80bb000600ec039811503de071c0c48061203203a406082db21b507be3ca861f00e6071c05d800303de03a4079901283df12bc0e38189022a037406590e9071a1eb494581ef10e622e480b86e90c1e1592439c38d0f5e4b8c01d8873013922e61c6833b0f66208c1b8901910e70c1c08a838d0f5a4a2c6e18025061643bc3f390e48f2b187c05d84b500060624039879501e200ec45c84af022a07bc43983ed25491e5610480f10076062408a860f119635543ca81ef207d22a6104811524c222a2465c0f10a0622e4454c1ef23291e5607888b88c3f02ec001861f00e5126610480f1022a0e3419d87ad24aa4a2c93b8873093e126c6f740c18116099c0608165092e3aea060c267011603a40b287ad251649dc78b816b09320304081461f838e12e44ce910680e702ec30f80bb000622a403984bb133a442a039c00300e6185c05d88a9031a045446582170a46164c3ca81ee919702ec25d91b080e702ec03989b511960fb2039c0bb119601ac001813300da22a40c688fb039608c425780dd01963d2425d92b109ee23742b287550972001c0378027002e451c8d5851d08da4aec4d9849f1de61cf424a86f70de61d5c70f916911921164039885512fa085422648cb8bde164c7718998915302ec30f8003258a063c05d85911152232c4a8861704963b8c48d4951933201b42d485ef07da16ec4da48cb80da23e42d4861711f522a60c78591026601b403581cb11f216a447d85f71ae2140c86c813303f6238a37cc7230e620f9a15bc0410116045410480c301d61eec3db92a10f26127415b816888af164c47c41ef842e164c0b540bb83de3c3400180bb22ce115c0018f0d1df6232c0c6806f207644f41c687af25c63b2222bc4af08ae44840018f0d03de01ac3e1825f0df119be1878267067622a433784470f761fe49758f03057a0edc1e6840884b70364065801704b2096c05a85071d051be60e380bb1196063446986f908aa4514309818d00de018489e919f22ce469419d80f5071a085c6c046f9919601bc89e919f22ce45c419d80f51e8d115e0f78f0d00d61f0c2578f130d0e097c194440d86d2113a12fc0dd0196071c4a8861b2572159205dc25f1e2602ea12fc45d04bd0ca68c384bf233d097e06d80cb0d62115a05dc45d00d61f0c25780db01b2032c037806d00460ca483f86f90176097c12c840d0aae06248f2831b07e6077c21d8deb227a42fc8aa8d8d22e102ee21080ba8df3037406591d90df2159205dd07f08ba01ac3e180db01b2032c037806d004a0e5c37c855703d63db40c483f305fa10ec89e90bf22aa434405d917086530ca422e806b0f86036c06c80cb004a071c8a282590c3a1dec21082fd05b601b485f912522aa40ec0c6830d11cd0ca622e806b0f860ca47898ed51df50ca606d80cb06513bee83f85030d0d3b5606c80cb038e451412c861d1da707dc3bd41ef83de440a723c215257d35ee0cb803b09eb082427a499d841203c401d8d7a932f036401181f103bd07be0f78209119701b485f47d99da6030a1e9c06f206907be7868003032e03c401d81ef11961fba0f7cf0d0006065c078823882bf023c136878e82ab0104061c0eb013d02fe358866080f31d4c1f34003818605541e9800300f21f64786806b1fd6)))) (q (q (ReplayFast.packedGroup 6 0x269e98f875c934714c4371499d827627aa4cdcc6d117d26662b98732932f15cc0bd8e5c92fb3a8c22749518e6a3a12470c7830c4d237e09d8a2291bb009406d830491af1cd474748d381be0982468cdfd242a2822465c49f0ce922a61c18334911715542478510911320c41dd4883a55646f2157c493055e1992439c48d09a921c641e91b890cf0a9433347fd89063baa3f9c2a50cc10d5604381ca84fb09f41aa83048baf101c2eb47ef870a0cd23e7c3590dc51f163a08b968f8703d443847bda05a406a3d8c0671e0d126639f849888af14dc22b46879f1e1a1a255c52509551e46077809e8e531ac4468471f81ee220a09fc197027d030e30e80c28dbf042c6b742bf80ca0afa174c0e905d10dae04680911c52389c0478e1d2692386c91a8e330e4e1c7c36f4027804a1d9406d830500460364916929300da01ac3d8879102321f0c013876701ba4dbc3e2851d11ae01bc3de833b0e521f3c306858b041e0024933836b134e11123f0c6a91c7504be113812e8fb3107491e47d186aa1f823dcc2e10e011d8e33884ac8df702340478dfc8de714cc1ac80e48dbf19c434489c88dbb0a2c18a461f803600c424a461991821d6a2eec72f0d09173631f86a90cc116563788eb30eb9150607984ac89f314c41ac869b0dc112b66f4888a893714cc1168608893316c42b3859a892f277c2dd89e888c7043c085862288af12e4194445188a23fec4338ffe88a336b483f4077807201da097c12f25050ff692d816c87db099c1a382bc871b013c6c34157844e055a189c64900690a5e3c2870284bf09f43fe407781d23b3c03b423b824e4bf211bc6ab0c9613b434e41f988421e0c6b941d58dba038c36f40c18fee1ffa05ec057016902ee024829680e71cf4316926b0eb101069638758800f19c44cd400380da02ec0038003221212ec8644003800e02ec0019109095e12d40ea806d00d61ec4020825f211d000e060807300da001c05d8003026612bc11880bd096a12e40ea81f904064314036806b0f620374065806f07fa15943bd86f3213a43343418671123d07e625a806d0082140c85b40c1800e02ec036806b018212d47c340c1800e02ec00180bd00da12e4862877700da01ac3d884af04be1bec847806d0a0600ec07881970fb24042039c007000601cc06080bc83ab01b48908df88183183c30d806d0182057c10690ca82bf01b484740c18c3601b4847819701e200ec55b40bd80da01ac0038f8680e7001c88480bb000e010603684b92189001e05d815f096a12e4020918f02be001c05e8073095e030412f861b0e6a177a060c0bd0006057c0c688d3017612d40208073022a12bc06e80cb00de01840ea80c10aca162c2ef83ed21f644d410b852301e2126475c916306921bdc8cb41d58006057c0c680bb096a0104039860f21f603c4454415f808202f40398003017612bc035815f031608dc0ea823b0a6e186c6ae81f8856f1c6c38a85aa847701043b141d5895e177c11b84af00d61cd427c853703f103060ea85dc808301042578073000603040af818d0475096e2f4936e847708dc89081f8846f01ac44487b883f301ac7fd825f1f41075622b83ec82bf02f448640c1817a000c0c5890c8083000c060818b017a234c07c8209017612e4037806b00823d747e184ff1fee07547eb815f008e0b6c7d841d583160cec11b415f817611b403584b900de3f0c001818b041203e405e88d3022a3f5c16d8fb11e2e497a020c0411aa9030605d84b9095e02f403980c102be41c47b680c311124484035877b0a0e3d720afc0c1017612e42579121017a01cc035815f11123d7412d850704a23b520afc4b920e105563ff82bc818302ec05e80730182000a061c4612289030602084af224212e4882802701ba026c0ea9371018203bc045851701b60364065806f00d6018401290711f86187430984fd20a6116410b82590842027c17e87b7240a3f32060c4af0bbe1d849619070817b000c05d80730182055405e80c302be026c0eac537095e4414286415f818201bc0358fc300e603040e39071095e02f4039815f000602ec0608155018614dc882850d0ba6171c28b897d224206242d6811500d607542c981f9046e02440468ff51f1a18444cb877a846f03e4104811500c20e3411c41f98176000c08a80730b5a062406080bd0186145c0af85c70ba607542ca80f90412071c19d8349068207e43f9823883f302ec07c85170006206c2a081f902661bbc45688130626248474f893283f33b643ab41d581f2082403088db134607540b5415f8176000c03980c1017a030c28b81c7031216b408a806102be162c2e69071041203e40b588dd136a07569508eab1d721fbc19d823b0f461d720afc0bb00e612bc4ce89988187057c0e38189008201bc03580c31f2a0824075c0eb1aa9030e03580611f4201040458115041203ac0fc80c282bf42d403585031eb9055603980bd09ee03040e381890006045405d806f00d6018427f88df02be07547de8f9b041203ac0aa81f98f764b8c950823702d6031424b82b683ab000c02080c100e6071c0c480ef20e208246aa415f8182232a05ec0c100e6071c0c48003022a02ec037806b00c20754439895102be41c410481f909f602f47db8fcf1ea60cec07b815525c608da05ec4af09f6082408a806b00c211a402484510bde) (q (ReplayFast.packedGroup 6 0x1e42828c223024e05fa47bcf6b11ed411e01381ff0406025492e81212612016c0048f8388de00d27b5cf8320a23dac0c890469f3b04540b54f839f3a3e0c0cb908a9f3b062c0c68f9ca4bb00cc01787671072497407092c7a6e200228aac0cd22a940d681a85eca58b0d7c37352c383ae07f410e8130a55b4ab45c552c19926109c62052bf8c7e1abc3f086a304ee4a9295dc4eb0a114ae60ec85e8a56f1d449428732a563109c64752af98a60bac66652ad9a9a0bac64952ab8ea62662954c6af0c7e1a8c55b92a58d461b4c17e52a38cc21cbc320864307964a6e0a28034a5330eb41d78034a50b0ec494252938bfe2382942c3b300694a0e7c385931fe5496692c8ff4a4fb076c2f6526f83b208f40fe460583ae050411e81fa89374984698407989361824302822b00f149ae64988d117bd499e059850c992f32dc2dd8c96a4c316ec671525f884e289a6dac2671b69048e09181250e65496e06880e104c135a6110860a848f091c6b45259844207f2924c39d07362f9a91ec26103f51fce31f86ad0fe548de2bb85e8a46b17fc0be85aa9d071ab43b28e82a44329542de8cde99b316c42df8a4a8b5f16bc2de85b319b146168c2850ca43f16047cf52058b7616fc4f95195805246524fac5b10b7e27d2520c74f0d0116be52085af149d2d965b285b31401378e6f183b8a3ef169c6ba85a0a3cb12d40cf51c58e8230fa495c003125546c617284dd0d2946ae06780cd0885469e28382008d2318bc34851a58aba13628d0d01b0ead46762e184d6a337170c268519988f601ca8cbc5d11ca13ca62e18f28a32b00640a991d491971af446551918b8639428c5c5512313021c2e884daa30b14bc365517d8bde492a8b7c74922cf1dfc2e7920aa2cb1dfc2e78f28a2ab0344306488f911e3a4a8a9c24b228b154405c513d8aa2136289cc5590a92039289ac4ff04013f267e48656a2671d3c39983138c8e0c4a83fc64920fd44962d88cf88ad715ac32b4e6d9cda3b824b5c28b073625aa21bc39b086d448e14d82a70069448635885108f6f215c3db456b909215aa88fc2a707951e5619c8794a23b03ec375833f246d3e663a08f98a2130e4c2b08700a20b1d5c8e29160948b16fc2d88a44a20313746f94fe99fd203927e9c3bb1fa616624b5c74712d63bea87fc0af040542368468d2ea1fb0e6c09d83baa1f707340fe4a9b80b22a6a21bc28b086d43e63178692a1ef0e6c87ac28b2481214e1b491bb10a6112a879c39705c5361e2a38d86a1d304ec1458878a1cb0e6c7f850db8e0e0b7426a50d983fa07fc868c05302a5432e068860a90a71e9442950c78256060a85dc57108f1198e1548662a16b15c439950b389ba11ec28442b182960ac41e550b180ae0802857c4890cbd426e1b486eea11b1af46935081918a216433b507f858e1a1283cc2690f2620341774fed84ee3fb283ac6af252941c63578666a0c704ec520505f80a20b8a829c2ab0ccd413e1b48fa8a07f122c3324ce199c2297251ec5bb0b7e28f276ecedd0eb110de21b83b8a077123432f47a78f4e1622670c5bd19c121f643e858897672f342dd8bb2980716ec6015039994a326490e8cc6a06f14ac2738508a06b14bc305502d800623da669d02d0b6216ec669502d99c216bc67b501b8e821cf461c50198c86197a80bc2a90795404e31a86bd0d2540163a0873f171d400e342867f05961b8a7fec2db08c93c8e06480d304c23c8a7fbc7410e7e2fc24bfc97f12653fd60fe820101fe098270ece1d0a1d3fbe1b4844a9fdb0d3417f4fe9849a11927f3c751059a18f43404fe58d5e25424dac6b513693f4e41488809fa30da41458b2c9c4f389c1df4fcfa38e22fc3878ffc9f970a2c77585c91f931c2c7364fbb902622fa7dbc17f0b553ed635d86fe8d131d443248732859f1cb439182cf0d113ece8e287569f63190c14e86609eaf3d5c7704faf858e19241414fad85162de27d5c5310e013b8e3578ee29f531e8c3ac4f9f9dca494278cc3611e313e6e02e84949f330e6c9644f938aa64a7a7c7cb3b16ce058c5014f8d8b5a13627c0c7150e3219fa7bec7cd1d093da624f85b51ed13db616d87069ed31d6c46288590ce93d96316873d238d3d761cd87450f3d3d6e1c987069c63199c33084931c613d5e8ee83be8f9b1f343834f53a6aa1c1a7a6c28b1c7738ec8de4f4987364c7c3ad4f478726039214bc391052d3d162ab86269e3308c42274f178aae1882788c5570df900de1c980369e1b1d3c2d04f078e7a1d62782c28b1df70e6c1dc4ee38efa1bf276cc68305a61c0276ac285252933c62d88cf09d9f0a2c1df4ec985ae1bfa75cc7f905210e2e1c587069d570d841964ea3859a1a1223bc4770c9d14a629485310e053a3e3a7867e9d0b14c437349878006261a71dc39b263d38ce29485649c5324c41dd839b17d122a620c88a89337266c3ad4e27a4421d7270ed36f0a52144270dc003131d262e001898a9bf300bc018830501c64dba4efc0df01c2277a6f7c1cd1bf937ae018801f02a536b60178838877b0e6c1de4d8d891a4a7a6c3c55501c9360639a877f0ef535fe2b880349ae74d1c3ad4d718f0618826b7c387066935a611e80e4808318d439e80409abb48545f24d558a620d644ef4ab7850209dc33049df860a00cc9b746198e7a186492149b5891a49224d9c10d0ac9) (ReplayFast.packedGroup 6 0x4ce21cfc39f07752c7658e8b9f05d62f4a99cc06500d23dfa99bc7670ef54cd692985bb1f653d4e3228f52a6671ffc97181e48ccf1ad433353318aae1422997c09706b20432682cd050b6629b223cc4eb08f14cb63a7907f261200d23b1c5250ec54cae074807aa653082c07c87caa14f0d64182483ba372109c41d49c19d661bc24a2c9c1126e0a2c4a24fd59faa066c0c890a69fab3f547bc5275a4ea07427eac1931fa94c9e20d81fea64b3c7417e5321903614f2253c46d0a3a129a98fc3a30821077e11381dea63b08ac0c242f384d20c24179531b806600c41da88b4a57b082495e8168a473023c19c830924714c66028815901121334314531788421ab46c053138efe18a2845cff5043a07f2093c127211537c60278152802706140c180cd00360222006cdf1094e00340098430a623019403383da9f3b1de4383456da5421e4c2b68f9ca61b06a47e7c11f03053f2609d929c8e133f3c3848fc89f9f3f3c3ac530b80ba0aca984c6470d094c1e39887250b4927e62df89f896cb27d45b2486590ca1952952c65f09ee4a92982c6450d014c0e27985e6a22f18bc424885d222e195a980c05d1f05150619d8540814302842d052fd8436077a78ac0631e294afe28e846d09490a0618082fd05021a723e7c69b0f9d4aa6954884e9e931d0495f8f48a5f703cc03d52f38e7e489a214c42908954afe14282e2a5570aec33b497792be109c4bb48958a4a099c44a52a9907a4a4e1ce84108b2f159c2cb526b896a463a927c6ef1d673acc3ac503b8c7e1aa481d524b831a062c7d0523d873a1e7a90dc03d0f85485e07a80f9034147f628b87c2a26b01b48644ebb9d7601ea1ebc3a3084e0f5a88bd0f9050a0b9419650c380de01b43a892f30e5e0f9a81bc06f0d0540a678e83049ea71a9c88b4ea38166373a158c41f05613a163c3924a855f1ae41574d558d363552711c6ab249d0a7e35b829e8cdf03a43374d6f840e485a4cbc0f1218522563388895000d25f64be893087130e241bd80e4930f013c04448f78cbe3ec424448e1883a1dea455c73f1c45043608693128c0b381c3ac45fd86a63bf2169cf530df905d631e91fc82e3015c02d81fa8107037c07086e280ab1cdc3578055083e0aa433083f907fe1c9c3978e5305623c8c4c392a280ab1abc02a842101660a946b74055810605c4088805482e31abc3c185570f9a1bf4455865f0a1218fc74240558d5e020c2ab91b70f061c1c1c988f70f9a015497c8fb1091600d40b885db02ea17f44cb840882e31abc3c1870707261f3437e824b028223848f8853303ae18140b884ff25f64aa437392950c7a0b4c34248f78f061884314824123e105d6701929301c9020e041805525f2177c0ba802300d601b406580d902a6098470d8003147a23da0bac08300aa4be43578fb102ea199c32f872d0e5e1c843208d111d463db401a9237206e182c11584092436334a7b6c095013217b2751c5df1e76457c01a817b081138b63438ffe82eb020c2ef805525f21abc7d8848b02ea3a8c396863f0c7a19742048d11246e076c2f684ff09ce3db430580df04421b9c7164f6d82f6457a751c0831a221abc7d892f900aa122c0ba857703b617b427384ef09ee48dc7b68ea308113db6357866100521cdc20490290c16037c37382db0e01334e16a83e685a34a149554175806a4b9c04a80930192034c91e4083930e4be43578fb10106197c39687270e5e19046888175006a09ec04a809901a60b449074083a5f21abc7d8848b01061cb43978d1102ea3e0c01a80950bd905d60a0923703b604c42f6817502e2139c3054c0385c21142041c6af01060254049809901a614349678d108daf1b54747457386fe1b5c3804083a5f21abc7d8848b006a198495f8737226a1dcc2b9857703b617b427f84f709ce1f3404145738ae60a141f98cd3180634c22b9c773050a49ac2b985031ed915ce0a0817525f615cc0fd81c70b4d49ae3b681cd025a4aac24d926aa26b4be43578fb1091600d40a08d110aee076c89a85eca5f71c8c3928130a4d7300c93552f98d5e124c82952bf8d5e3ec431f865f0cc2124c95f84ff09ee13a472c8111010702647c1860501ca091c1c980829cb30dfc369870080ab1abc39b841b0f0a0e4472c92070ef61c1c32f850309ee411c02a80089d471d4475152f7998e18d466652f5858a0a0a935d2ad24d519f633e8732888308b42204dd98bce17b46ec822701c94bce3a886848223000c4c9408381060442601cbc51c763072321cc03184d0a7e321829f0cc1234e06788d2a5db086c41c52e9840607fc090889ca5cf016c0a952e1876620e2960d2c119a14b7604a883901b200d285ac75321694b6e9438702a223107c10181ff028a4442188c2eb06214b562fb926303d61892968c5b10b763252931c5f71d19211e4238692a2970c2422551498b8e17dc31251178d9e1a7a4ccc74f1331444604a8034a21f1f44341502f828e017a6d6cdad05f91ef63de9149204e0c3c8874f8381323e0a7d5c54b1f5540a63b39262a03b40748a5902f061a445a80ed01d06120c3c814501da03a0c2c8885263a50a498a967cf370bd64b36295860a9c5b026435786671c6213dc0ed8e2d03fd4b2e2138b96a46f076c91b52638ade498a964c34d06a61a7a92ec34d05f9422e11181808f23017432f4045808a))) (q (ReplayFast.packedGroup 6 0x22fc45e88c710ee20ac3ee90170266052452f81630ace12640cf8589096a26d4671526f91561ad43a7875118520e6c39d8cf90b6222ac775c75b117e20a476a83b891571d3c67c85b111561d44614874f19f234947758bcf271a297c2b38d110b623d345bc926f08f602cc7118d2d0c5e3e62937c42110ee22443a78cf90ace1c8c2c49251026634b493786b91c6e4e465e9860aa71b0e6c7e488bf237d3bae3a78cf90b621d4461491bd1a4a3444391874f19f21d44614873b0e4a22fc448938d1dd6458423d8d2d23fe392c71b852b03b2182a9c6c41f0ace16c414283cb026621f43298821074631f29bdc4ef1ad5499e35c9266a60b1adc1529294a54b146410c849c9c2f106c70b511988361192889d113229a0c3488c5113861e0c2c889525f86a61bdc1cb525783aa1b9429886a2a24f13a433e4d799af23c926d4c6ad0669002e0058da882d7449c0b55245a5f6001415e468987a20af233ec6ab1bc919ee33d867c859f0ec41678688a463146c1a592dea3e712c46ad514387a20fb2893d2571869441e06f8304a1a7191434d86809d6b03d478a42c3a48a0b0a45ac8b51d69424e1158180801f003c15e4f2581ea01ea6c7c30906e111d6297847499c3023c792400b8002002c6c747e788421f9a51eca3d19c14106359838726f140366638c8b084e30e27e1cc331986109c6424fad96aa2cec2138b4c9f43285492f8a389f2346f46194f5b832a06640cd904096ef2ddc186830920192dde804830b212527e64fc8b769eab05f43a985a494f7276409d8a7a82db06440b64f479e8231ae78986711d41138663584e099bb44441994c0388de125254cc7490d9e4c12446c2450c4521ee4f1813b15310ca639a877d0eca1a9c194877a90f3267455045d797222cbc1458c1e865321ec3be85d724160ca43078407080216b443c487b8efa0ca435385cd0c7e3ec415282db254a1bfa43ccd25179e338c43d8aff10f210847d6487b94be04ec5e746098c12472c07248098212261a368cc67182a109c65245d78652155c3a587230a56175a194c1110d4e1df437e86d10f9a1c1c194920b24623bf43a587232626175e8f9860b044e392a194c3290bae47fc66f45d78d4e1df437e86d10f9a1c1c088937b0bae089c7a345d7a6f60ca42eb938d19bd175e19485d719b90ca63be86a70e0e0b8443d888d0652202425c8f86911b1df435387070dfa300c7aa937b0da21f34088822b0b3e4e44072487b82221a9c3be86fd0e0e0ca47aa937b101212e443d8fe10726332243dc77d0d4e0ca440484b90e0e21ec1e882d71f8521ee08886a70efa1bf436887cd0e0e0ca47aa937b1dfa202425c8fa1041203e428b839305ae47c47e182271f220d1c046887b093e2232404c1110d4e1df437e86d10f9a1c1c7aa937b1dfa3fec88380f11eb647c4664822b044e45e486290d30322450c16d9127007a20228a1c70707a20b5c8a14f5b8efa1a9c7ad5391a2aa4e343054f5586524e444e1918f096a3fea4e1c4b913850ca608886a70efa1bf436887cd0e0e4e447f9832926f63d547a3537b803200b49bd84949eab467c9c88ff301ea1a9c3be8707040a08ac1168221217e45c4881819105ae3d529c8c6a70efa4e3e1708706a71b1a9c3be8707022217ec1c991f08baf13bc79b85d6a717007401984948beb016c2fa51978496465a9c4c099012e31129c3c369107505d635a8174a70b46f490691b8a043024c04b9020a7070aa483a40218126025401081fb123b46dc48e5111803200ac9c140218042024c0168029003200ac0a7911102a54e0e1c382b2a7031dcc7915059861a0c2c82c51d18d5a22ba7d2c6b923a13d46392872f0cfd3d3e175883a9ac33584350497385d625ca7a5cf4f1f4a3d2c1848f509f4b0c2c1868fa49f8b1ad494a4fa385b21a122eec7250bb9105e3c284168d4b035c06a8099012e1a927a7cf4f1f460c3c7e24e318d6a38c29bfc03300620ed24a8c6b312a122269288f9f112e1c2c44448dd86660cd446e888683bf00c42ba85ed03be179a9becfb324a13fa62108fe88713139c2fc85e686f71ae41bd83892272139c286537b812e026462e5379883a0a8419653759b062f6e9ba8f2a97ab1cd439c8bd517b54dde3b787750e0d4dd625c8f12a6e31ce4476813b12753b3607a80f31d994dae9b58680a5df1d049778efaa6db1c3c1dc4fe987123fa29b4c3870e514d9e1288624a6cb3c042598f129db70d2419d8edaa6c30cec081535f8a321f0a9aec4d70a0613629adc62d1eb92c0e39b87351605395e3b782450bfe1892302c7410c09028672b87150e3602829a5c76f0eea395c38a871b2695136e040848f09b54d6638a871b044208742d24a598b7e29629abc13b153d4d5609987770e7247544724a5b8b7e296a9a9c7150e36168429584d89caf1c5438d806d0b4d2ef63b78775177917f62fe86fc977b15741b98e571ca1293e5de813b149d4d462df8a46a69747c42d04bd5827629d2536ca6d02762f522afc76f0abe094c31453498ea20f9a9a3c39d05d6105276ec6350d7a3b729a2c4272372112c755c2e51d5517861b0911688eb11d42f0936ea687048c01a41578bda055c2f3534185161c220b2c0f302c94cf615286b70cc10b4616880348bfb14cc2fe53398d5e1bf25e9c5330a5e37925a8cb51198a0bac6254b9f80c6) (q (ReplayFast.packedGroup 6 0x510e39e9442a88b1e0c2ab8e7aa87b50f408854438d7a493aa20c42101661ae419a543f83823a7aa1ec9b70ba20444035913c9c1316c4704543b863a0e5aa1cc78328690f761e883dca86f173c4db4dcb81ba036c03787491b9550d635988e09de701bc77950818c5a4202a19d2a70e5a38daa18c47b0b1142c602d90b0a4d71cfc3a0894e88af115c7fd926b233d50be9ec918293871a7435183592649115e22b89c31fe550b62468ecaa8570a1479054298d7e14e43765175a30645d4347915096b716c45ad488d8b8e2232a13c7750ede1bf2a12c27d0659508e3b78620a657464c8d184b123594b6639f932aa16b1acc1b94cf790660f5a292c4690a490b4685a82d0948b33dc522452580d2149496c54218ece1ccc9a7c5770aea00d2886c6b914b9440e28d934ea1c74434881867121c5507e31482210c41507631f8de59bca4f2276ec759117e227c92783090d250bce39e86bd1e0e158c7b2924f118a0bcc3d280fb0dd9158e39e8edc866f158c381400f87a20cdc19e800f103d506e136834105e13f5e7eb86eb1ff55066356864d05f21a7a0b5c19502d5505e2bb813087fb08541e883fd0d111bce04b86f291670234459476381d21d8a9fcc0cd01c21592914d3f9158d230691488c120254d0e035804f26853a360ee86031d19304e2b785a4953b16c45df4a13953a279a507cc13142616c45074c138b6616fc6095059a0b2401aa0ac4872575504e047833925bd50463c185570e0e1434080940ca81f1c943978680a81b1434a05c0bd0a110c8e3b9877920ea0c8c383540988f64e461529390a80f108458952f585f2193497a540585f20a0aa01c4ef0cf950060e692a8a53b1aec953470b8e164a72906cdfd241a1d5a9ffc78b0fea0a52954d2a908994f46152838720e21bfc14f85cd1cf6140c9e853fd8bfe3d527afc1931ebd3e763b98f9c9cbb108472e8af69bcb1b6c6f253fb85320a8c01a53f9a7ea2b6a9f9c4af00f539769fc93fb0b8e108420e8879083a1084550842127f24fec2d693f30bee2b1c91387411cba2ad29f9c42127e62c4a9abd35713d14fee9fc84210b454b2e9658ba2a7f3108457f53f7a25e21ac8a8531f884e4c7a9fac42715694fce210822915fd415682a924b211d42be1ce924087671cbc1d990aea7e313bc2864e5d8ade10847468dd31cb9168e2fb85a2a75317dc78b539785b20f9a304c379070a18222d1c56f1d1a374c2d15395867222c297ed2630bee4bf431353678e5e1c9439587311e3a09f48538680a663146c3e1532b8e82305298bc74f27511a261a3868882db08240b641df89d6077a984c78726cd219e35c8866a3e7145c8f952d58d724e5292fc74f272d043e087925ea5471ac499852a18eca4c5a72bc5c71cad48fe01c932a8abf17442af52358e9e4c223e7c5310f9d414e26790529acf1aa46b3511d844648fa823c41f254537662b78dd880f314cc03c4f698a3644726e1c73f1ed128ee3b6904691171dcc96a484d8ea648d22d7ca3b0b5d095e3c38256814b0294445405980b22132404c1bd1011003e95092eb001e370a761c2251d854fbe2f291f49e2f1e0c78b53ed86ca1b1437753eb8d763f9a9f4c3610a6e1bc20f8c1f10a194e662138186a403058c9cc49518e6e48021fbc42112a1061e1d190ce830306041fb8186a7cf13749f2c5510a114f8e29986e2a1f704cc87d4867891a219a9f0c7490c7a4a5416a86849d733ae43dd416182c205743cc50498e6e41229efc2511e8b1e0c7a253dd892a015c28653db85163fc29eccd491a9e1af46a653d78d6a13ac245850e9b7336e42f553d59bb213c407293d38c064ae29e8d0a706554f3e2ec855d0bb54f3631f80551ecf12347b3415789de055c2bb814f00b6014c71153cb8b7e29429e4c6a30d3a42461ac86e4947716ec2df85b1147517f62fe8706a017016c24a4b77a1222ddc80553c787e60fa40a853c5821609829e1c5a7023e47da1edc16307b54f061d188209d671cf475986eca77f1e94416536d85162244414936d0cad4ad69bd872d1c9531162338c4488830d7c11692b506be11027acc19103263d629dec209047113d60c884f4a777167c98e4de3873a378a790c48d0ccd21163a1882b108a3c8284fc05b1bd61252848c09b16ee4244187909ea7730074017814ea76f00bc0198e3109294ed60a5814506254ece02d8d50a763015c6a853af884e32629d6c1ff00a607f26bfc2eb202504960928d7ea1071a4c841840ea7570ebc0c152c78e724a649638732a753172c2d353a78d4613fc19953a58bf64ae2953c6ab254d4e8e7d9865aa74300cc17e830306b208da9cfc64d26f5414e0df880891ef1ac4729478591ee3ec4709848920a50e2e3c286b3071535663698d58a73b107494c83caa737052c1e553998eba06743ee88c6a72f191c33f5113870e1acc78d5031a0622f143a08c1d0e160fcc52a85bf0eba3f2445f50318e820fa460e4e61883a3982815c6b911c12a7609d8a9c99ef16fc67b501fa22640c480f8309205533de2d98cf694bb15442884a45948a297241cc227107133861a08ce0a72b1d9c4704435886a0ee2470c73911c14e4e35e86eca7231adc33242c1858207427c9c47b1f2549be0a08e9ea02f1aac3a787231c9638dc0ec9390915749bc5e7841f11561d3c67c85b10ea230a439d87250eb6) (ReplayFast.packedGroup 6 0x22fc414815f127e04ec2a2c93112c915060ca85ad01ba110c4c18111136e170c13188c910aa002c000943d0046005c0a9854107d247bc4a74541888603740008111032a26dc2e18017287a008c0a983630e7a04cc2d6898304c6231c3ee81a31192215445f8877117a002c0018163094b38242b3834704e2162415e844f007e0f7693b87ad25f50d8e4cf83e912a5098e3ad858d0e7a267a0afc00b0002110c0ca85ad13060fa41ee894e8197145c252400b936e00040ca943d01b201bc005878d0c1e19cc0c890dd02be4382005c00100160644339400d86ca510a005c1950002002c1ea943d000601bc01180cb02be098c0c6800d21be4134451921b21ad00360378613228241740f9800d2049098e037806b1f2a184c7e0415f832a000400581110b86260c22180dd0b5a000c10b8593133e1cf43ad88bf117a21dc419815f027624fc1f4894f07ae25920afc5f1110a4b5c6ad84a50ad21622065c06f00d644dc7dc90dd031a416c0f99023001b00e43e1400b80de01ac005800d0a2e14647dc913b0322184c86e400d80de01ac7de91370322148c86f86132281002ea1e80d900de1e34307800b0322437429190e0801701bc0358fc10a463ee2000c06f00da4274221811101ba06542d68001001626dc2e1899f0b1a1cfc2b388bd105612642918598801726dc000800d001603744c18443022206542d680030b86267c2c6873f117a20ac24c85411ae5002e4c18443022203740ca85ad000608d411989b70016170c1a3833b133e1e8c2c6400d8002110c08880dd032a16b4036806b1efe032c4db85c3133e163439f8567119222f43ef882b033e166409985230019032e221811101ba06542d6943d01b2032c036806b03423dc43ef82611192170c2c6899e801b01b40358d571efe00041ea80031306009c06d80cb004a08c411a8233001a33841a3833b06923ddc7bd8f791f121f9c37a943b04050006036806b1f0e0654088898302be26dc1198235287a01b4011819700020d8c01e8263208a228c84a42638b86098a1b1c195022226dc2e1800300f61ebc3da87f710360d8c131943d00da008c00b90451146054c84a83b71e050d8e0888195136e170c22185ad13061cf43ad88c50f4a000c036855104c642e428d909b0a89098e25189a48003065422185ad13061cf43ad88c910aa1d54a1e800300da0004131836311aa4044045866f1e2a0d1c22548d580da42621b1c00304c601ec3d792e3287a260c03680231146401c16d808b013a410c1b18f1484c750f40368023007a00e480388a3201100060ca84430b5a260c39e875b1192215445f887711aa098c000803f11c606542d6800300c24cec2b3858884c7065408889b70b86110c2d6873d0eb622f4415800300f61eb4131891f1e2a236c2b385f30b31247e0ca84430b5a260c39e875b11922154471c3470676112a46ac3d5287a000c01380db019601b40118dfb208a3fe445181ed212a421401e808d1e2a0cec1a083492146428486086f52875057e22181950b5a1cf43ad88c70fba50f400180d9019601b40ce81a10076057c84482610f1a184c46a415f888606542d6873d0eb6231c3ee819d034200eca1e800301b201b40af878d23fa431246ad0b926be42f2221c44302210f56088819507aa04440ca88d5286e248246ad43d11c6246c06e891f01b2032c12c806d237e22f4495926d11aa0fa448a8163211d24ae48d943d11c646fc45f8877032a1d542ec8567022216b4035890d8b1211ec2a884d491ab50f44718983046608d42b3874311aa01bc036806b00c204e409a926d032e062c1f48f7f1eea245425184a104e20aec3cc40dd81ba0442221c195286e274a06ec9b701ba06542e789d281bb03740ca8003134a264c1eac5c3136d0376001899301ba10948618977130503760ca85ad130616344648855117a20ac41988bf10ee1cfc3aa8669287a000c06d80d900da01ac48680dd0886257c0b190cf1ef60f5485487110b32148c2a0844a81bb50f4486806f0d06162c2d680dd01b601ac1f48751129236549e7813b09aa159ca184195a88e06546e589d301b601bc34180dd1b2a1d3ca1e892b126716c42df88f892571d3c3a8943d00da24344af89a510cb058c8644591855217320cac9c700064694499892b10ca036c33480dd0dca50f406c80cb00de01b48718ef304c208a40ca8591213a19c486645918b2226920cac06d00d63fcc0ca90be9257036c33480dd0dca01b40358933125644d40cd8f86926750f4486492b832606447df4865931224aca1e800301b6032c036806b131e24244de8865126626dc4dc839712fe3f52432c06b0006263c26c853709ae11ec316806f10ca0b8c14282a11282378c4b7486586c20e1c4e888650de124ce4de862d00d6000c4c784d901b6032c03789331b4a0b8a499c9bd126601ac001898f09b2135c23d8983050a196444b8855081a154c4e8498b80da01ac7ad8f71031e3d824c4c06b23320442495d43d00061cf47ef9447131a1d644648855289a40b44c4898b05b60a94a27892a931701bc03585cd05c651244c5544f930601b403583691faa1032a26c06b09b2512e2a889b6a8930d84a215447800646964db8993137301ac8d2498d800601ac4c689b92333123426b514b884e452c8dc4fdf80d6466426b81109f7f01bc0358fdf1f7d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24cc5f78933275e310a499cc5b084e302222fc42708bd24ae17590f892434e648dc8b5705d6335a00ac01509bd247e1bc838501c9246e10e8184923303440708258922b0e7487a4025804a0802487c8eb071524369f4929e92133bec909828502662402482c8c9050a04cc42a890081bb1d1c06e49019d3e3c64a20438b88420e2a083c107011123f6828908a91f7140c31448f9a7720f2a379cf170bfa18a2000c0010de523be000942091db00049a742d180020b4202cc00100b123ae00093fa8c13000430443b380020eca473c00127a9238e0008ec28bfb00042fe4037800200da46dc00118892366000939c91ab00049db412580020492465c0011c210c4e0008312916b0004899488f80024ed2443c001258d22160008d5890ff000445a487380024c021bdc00106f521160008fe88fd3000495b47e78002384a3f2c00126591f7e000932e8f4700045de410d800204323c2c0010f09091e00082468ec700046ec46738002411a337c0011f0519ae00092988c6f000489c45f180024a122f0c0011b0d16e600091228b1b00047184489800212222b4c001110d15160008efc8a83000470145058002332205bc001016d0e06000838089eb00048f840e580020392252c001238100d600080348943485478244678c5a1d0c447445f85d6420a221c44b087f0b941b08d5e887718bc9be857d2781105e0a48e9e8817174c125931287ab503405a801f23e90f4e2138b2c8757092c74f438b8d7202cc19941a38f4a178437741958166080209cd2c901b304041cb406fa7ba47fa036c001269e4c0c01a406b8002119a030c6ab0a19009e356877a804b4bb4101402383e6054200bc00102964a6a001c783087d000600184050001002e31a88ca800700040118017287a000c1fc81528007018401280030002002c20d80d9004e080c2838d7c80c3000422e80d8804b0364000845d01b2000422980d900020e0c001800b0836080c27f87370e7211eca1e806b07de0184012806d0272242447388fd1f9623aa036cdbb1c820f449b84025802e1ce406c80010706009439b82b3088e01bc03581a28007000c000800b08360364a1e8447004e01bc0358023002e0fe422e845307de0b6c0a984d509ae14dc2d68203032a141427d8d7d00c201b41e881a39c72358c72d803d09e901b600080d908ba114c00b943d00460fe40a9800300d61354005841b040613ec01385051afa01842238e411b9a35ec6b6406180de01b403580611bfe379c6db8dfb1aae37d4048851d01e200ec0cb820b24660d1c6f6419581b200041c8836112b216544ab40db8f0e21fa005c00107f2002ca1e902d01b200040d189b708be1174794400b81b2000400b8023287a05340d1806d00d649b40ca80db08ba002a0cac9b70b8606520d1c921287a068c00083ef24d60e2c476893311d60e6c93692248717248400083ef0346245448d938d121d0d8e1a48762857711a444a42638b72480206dc00100da01ac22e8f6a81b3000ca2581a304c6000c00080d907de24ec3a082bb117a20ac800840311d626dc00087870e8216b42e1893f0ace058c487917d0b3103661b1800107de000406d80d9136e24543c38251088a44621b1c00304c601bc03590010b5a3d2215dc06b1f1a1d6a131c2bb137a44c413142bb800601ac43942638006068c00083ef12b201bc03580250ca20aec131903709aa0b8c985892124ce1f3c6af42bb800201ac01284d507a60e2c9854263938a43944a041a387f20002001ce1b0002000c20183ef07f240b44a6893d0b7e1d0409d922712c50656001891882bf04ec913415d8ace4f020adc6b1082d04e60c8818b1aa503760b1839b1fa5002e7ad8f5f13150006a1e8001001623ba065c2850b99002ea1e8001019623ac00588f90ace110c0ca85ad01ba240439e875b117e20a4504839d050a208431a862d120a173447e40cb800250f400588f90ace032c22181950b5a260c06e89010e7a1d6c4648855117a20cc45f883d0006036c06c806b076e0fa447688ef08760f5c21393c1263e1134336813f1fb504460e6931e81970004a1e800b11f2110c0ca85ad01ba240439e875b117e21dc3aa811100d6159c48685d881871af484d400ba87a000408881950b8623ea000c111032a26dc2e180dd0272267c00585ad0886260c13188bf1052030c000818b02ba0fa44a782bb079e0f440ad873d032208cc11a88c910aa20f4a1e800301b60364035802312ca10ec8dc84111ec63f6c22581d1114619c433687e50fd23e9c41092d71046363c2b480cb1d6505762a2893e82730004061818b032a16b406e8443022226dc2e18263117e21dc03585671219030e000815f02ba058c221873f0a8206542d680dd130604444db85c304c6232442a88c70fba22fc43b88bd07aa002c001802700d601842b381a3031a04ec09c84a50e72107c1b1863704e21a243ff83ab0be21e3c2508f9701861dec2c680db00d600941cc840b07963f1c18286ad1ded17c61f488d887571a243ff83ab00da01ac410866b0cda17c231bc0dd022206544db85c3130616b42218e0704c517c694188448b1b18dc41044a59306000c0ca85ad0886002c06e8111136e170c13188bd117e21dc46387dd119221540af800102c6068c09d894883471cfc25281a282bf06542d680dd088604444db85c304c6) (ReplayFast.packedGroup 6 0x336a3f6c7671e7615bc45a450b87fe142c3aa89530b760fe471887ed187628542418f748fdb1d043ab88bf119226dc42a87ed170d26de44892528a4b1d9c20f8f230e721ccc323888f079623f44b785b8862b0c547dd87568a170fa4285413fa1aa41f4885813f1ffd142e1fc83ff095e19a42858525167630ec3aa8a0f18020a3696c87571192215446387dd118a1e9445f881306d239948dd909b0a361b0450a8bed12ba30cc60a831126fa10342259203051a0a1c2c3848104163ad40b0819e8a4b4b6429289f50eae22f4419894196aa2d34501939916cd149696c852519b21d5c46488550fdb3334300c3692562112a292d2d913121d5c45f8525198632940aec62f02ba314a292c7571192215445e882b118a1e9445f88131b1e0da42278e652376426c6338a271b2a08cc07c86c102c64df429284988a17142c3a78601139630743a7850b0c02170c703907f060610f439c87410fda1d5c799917f117e3f0c7d688910aa2310c8cd82df05c23d6c049901c8fdb1d3c4e5907f06061fb42df8a528fdb10f42df8fa1143627dc17591508c03344420f8f230e9e41fc4e28e110c02400c23c872f111e26dc1e581db0b711f0e5b48d0d05d631a2285c3f91ebe0ffc25786690aa2276c96c875911922154542850b154a29f41b4844b27ea2a8a285d2d90eb2232442a88bd10662ac44a08ad508f61d6446287a5117e227c448843d22c218bc142804b1ec2137428587ed252223e41818f710a2a1f0c7e68fe10d1e3b747d64f619c2637ca4a0c98912822b1a558c7591192215445e88331f3e2b544c489411585276e2a885c3233611ec7b089db18662ac47bad251109223142df875c9ec31d047b08cc31f3e2b527b0c7410eb222f441988c50f4a22fc448874f1eea3e7c32a862b1d1e1a1435d82b51ec13dd621e89e11f8616fc8bf4f718dda46a4347915692831d047a69385084e0f5c4a0844a9ed73e8c26a4f6187ae426c5a34f5f8cd2083e5558acf157a1d0421383a30eb222fc45e883d106646e498f820f07ad3d6e23d8487091e195401a862b13313d2601a85b91e913d366c784271502061c4ec4f49858e0a0c0b78680958b170c3a78ac49e1b0b2c04193e31f6d11e632384870aea11e2562d3c30e5a15c4092934315892c362e18f0c939717dc70849bb939637dc4dd466383b6498a244c72f075a0ebc244866296030aa47904ac580b64672542caad16022a145758ad1157e16c46c74a8795662c345438ad711362b12794c5b115d53c362b785f71e1909563c38255228929362d885bf14993c6e2d88aa8977316c45dc4f198e461cb4801420f89860f64107811924ea1ffa03ec55324ce0e1c6af87011f5601f25f4ca091df62fa2605c5b118153c46a1282e29bf71cf46fd4a118b7e2842781c08709a93bf635885530e523cbc16986fd01c214c474d80089de716fc5344ec38b7e29ba759d2872211390644d8c7c9c6336546194a578b7e295a70bc6af0e6e385a70dcc01194a314c0c38a389c274abc5aa4e11938a15bc91b8fb69c13107c1ff8e070796052c09293c29c0f1cc41d791f691f30eb447c4e038cce124c3394dff883a1acc82082a1070e1f4c19a82e307fe01326fdc73f0e82303a6f3c6b327a1376615294409a7335f44414cbf8eaa01544a44cb5907a21548a54c8397b22c7c5d58d8f17412df669c8c2f16fa320c6c78cbe98f3020c2224b759a5232d46128b751b1e31e26e5ce3b050a3f126d2c6bb132536566618d3b170232146c7c2eb2709361e3a0839b23d535f62bf8f989ab71d544a446418c82356a6bdd2e107cd358e06883969ab7122c7654d598246053a6abc24704050f7e1ef82e29aa712348c541738be200d40b9814112dd338e3c391cc85570aac14e803499c34a547d882ab006933562468cc98aa21342622c41f1ca5310e2e184d89827116c3134c038bf6189a5dec5b119352d5e3578510965b156c2a580e4938f264c35889c7282129263c19112940f16c49a849d38b7e16c452449d18f06264c35885571efa50424e3c6bb24f127162b793d285030a0435049bd819a432a4dcc6a70d9e1bf22b0c54f0ac203924dbc0171fe9269628493b10a19267e2d88cd493271e0c3588f10931f1e0c4a7460380ba417a03cc5ff0c0601e24c6c5b10b7e281a4c5c387216926262d893ca930748dc86c497f8c5218942fd84a492ef1dcc313496f83b6505a189c31311dd25962ab944124ce4a7c02e8c0292c715c445a495f8242053a4acd21317b1255e150944092a72524676494f8d623c6a4a6c5f7182525260888ae4881f13746de41119812044462d8ce5081e338a21dc4211b65103e3c1840f176e1d040af8a430496337c21d914919b510ee2d892f31e9a04cc74f8b5882bf16fc0af440f8f06337c3b386b11e5d0fee3b388f687571e1c1289118822333b4572811118b633946048bb70e820e8c9119341026604ec5ac8a430756338a088cced15ca103c1fd840f18b6337c6048c99093616c449e8cdb117e498c41e8110881f316c66f840f19ca107c39c876718121d043ab88bf19c61e1c466843b19d1103e62d8933081e33aa4a0c36910d5103e6048c99074646f445f88c9107a2154207844b05ca0d841b48d5f16b10fee2df83fb148524fe88e81fc927b1d643a08c0892771b6436d80e480c3125423780609267)) (q (ReplayFast.packedGroup 6 0xbcc0af42b1856219ca179c6b117ea2fcc0c3c7670255057e0948a0d1fee2e340af8be082531b542578ff70eae23143d28859117e227c0948187193e328c31a86bd2486510c9c986750a2a4afc07d91e0830f16d40948ff716021d5c45f81871976159c31793c11895061e3ab88bf0c6a124450b81870ace4f0462441878eae231442c86350d7a19dc03387a52726510c07d85630d8e22f4419910505e648e42198186942f1d5c45f85672782313a508ca2b1b0e2e9240ec635166a158c35e9443272609a476e80fb06de207414944918c6a28d4517856716a104a62da8b01025104ae39c8c44825312444c585b50f063fdc3ab88bf113e04ac31a8129193a4df423d87290d624a8c4e3899306fe0b5c7978531262904a67fb85b5025618d43ab88bf0252159c9e08a1682571d5c45f889f19764df423d8a108253058c31a8ff70eae22fc44f89c70e72107c5168183030a4c34094812b258528b670688f689231d542ec840916be0aa4357860709222d8c8648a2d12f619cc5654a2d82c628b25b1c2a9017e1cbc3578607076e12bc0c28ead261a087409f83cb09960b847ce4b5f9fee1d5c45f889116be11ec9288cae96bf1d542ec855309a123e647c875696bb2d7444d8c5e91fb23f45bd4b51a7820bca59fc16304c6067c11982351e291b1e31a86c7094619d259ac6350d924aaa562c757118e1f7445e882b02c6098c2cd819f046a11a44a44abf981a4d0459549f3910e4942490c8bd106622fc41e8d8f124227ca558cb3f01863162542cb6311363192538c7a510b2296c0058b7c94b72d740618cfe94af22fc41e8b5f1136318221fc563087e510a529ca6119f64e6463f4a4d92122f62525cd0314d64e646434a4795662aa40058aae94234a8c5a8910093a71e9442c86bd0016426c54049a393c22bac5689399157d25be6178c2b185a002c606494f8ece233219bc783066d235607d9102911b1c749b3402b805623522c6c6410b191dae2ab91208adb17fc44642758eda1dac19a8275066505860328160823b04742b6494980c63aea473c56f11cd235600e88d492830cec922492b93a63412005c743001523f68a58c8091f322fc44f88910c5e4944465d161110f11ec3f7c2850f870e2c8d88ea28de727fc59a8b6127322d1a23fc47f0c62195236ac0c10b6b1d5420440c187fe03022b9c6b901561fba285c8b90a21083e8b88fe1096a45aa064c33501920cca081c38b288203261bc830481830fe406483e90542107439c866902061ae481086d5018248d42ee874f079641fc34280170e4e2b141074479860e02cc81e80431d72028a060c0c90542107436a85dd07960fa47e79305060e0edc334847925b210f44c480c108f6142a23cc0c90542107408186d50bba0f2c3aa85d91316154423c857305ea22aa2b9c30527721f0c933447981920fa496c85ad0eae23143d287550bb2262c150838b06ce2c441b086ef0d761a0a081c0c9260a0a8436a86b9204215cc91a86f307d21d544a48307076e19a421e84790b7603068a3917f2252464c133834700960a44060810288f3107415084790daa4c1491a86f30d72221c47c85df11560ccc05885b49157429c34148878542510475183790f87268c34145b5883a1ae439c85b50d051bce35c841d0e721254058805b06664d9c1e5457387d24c143aa89490542107418383b70b5e176c894914704ce15cc8c986f300960f2c1488fcf0fea432493b8689087a45fa2b9c7550b5e176c15083e9260a252423d92d90ae6142c00d8031261a2362379c04b0e720edc1d79367078a060c8ac907d2192023c134811500ca0a443fa847d0f151b56150865384fa0b5c1b345b59d6202240e988b908ad15ce0c192d90a1617042da8a471f3e292a285c43d2192451c8bf83d11f864df461d44798d660e1c788804d066903260ba83e901910c062ab86b1236e1bca069c5fd1e2d03261ff83f90a1603243c183011326253c35d836125b226243ab88bf113e38c40698bed187624ac59d40d38aae262471892d90eae22f441988bf113e204c069894108f615f489092a30136137418b86910ca64f0464743018f061d3c2ab86b1132646dc4a785730daa00dc2ff8f451196087410d94111e1215c42d540d3a5b21d5c45e88331c624df45398c8f1a124e6466640c98a1619a43aa820f019229142ec92d9087a1d5c8bf88bf1f86224445580d3110e2522069c0210aa615cc18091590f8611e4069866b078a0f0c040888f891e1496057805e81a7107c292872d0aee16e49cd8f48819300843aa843d0192034c2ef894922fe3f0c3ae88bf1122221e9298d2c8daf1ce49d9911f1aa1034e21e874f0042154c06987310e5e1b5c7b58261890e123c44340d38aa61d3c83f80d3002e223c2438f6a81a71d3c20f83cb11fa0a9c76c82d50d0a1f94396896f25864c3c2d540c98e9e1ce42d68a1114ae1d04703907f1c120a1415391c70c5618bc4778d0c8043032406982610041276e885844922fd142e1ff850a939733d45ba450b87d2142c4e583f9238a293461f8757117a20cc4ed4a0f8c5e3e7c4fbc57d0f3d276e53b8ccf1a164e6464849cb87f2142c8e28759117e20f43a789f7150e283c4e589da941f16fc2c08a711f3e29924fbca5b16e9276e68d8ca9183631bc6c78b6c936f0634864450b87d2142a45ac5bb0b62) (q (ReplayFast.packedGroup 6 0x20ac46288590c6a1b1c6e1849f008248743648679093209bc10b82bd1c92200a177cdfb0eae22fc3aa805505dd0e9614985b5018237ec3ab88c510b222fc44f8015001a1adc6ff83a505520a3452343a5980a301ca21901306cf0d841729378852716d40608dfb0eae22f441588c510b222fc44880150eaa00342ed82931ab6494c6068c2b0ace48742f78f17183d0a4e6fd8d5b266a25ba0c2cc051652030c6034015801a002c8de88bf118a20f400a85b5018206141498367150a295c3d280c316cd0d9e8de88bd1056231442c82b9191646f445e88331b1e4e644fe427384e6166a15cc5670e821242149d1bd118a1e944908ab118ad06162da81850552002c8de88c910aa22fc43b883d083a1adc9a281870c0e198423d872f1cc204cc2c4856715710a363ec86b71c05061e3ec86b70552380a0c2c5b50182005400587410eaa00342ed8d5b266a06140c38a6105e633ea0c3cd5b237a29c44624185876e46f446282a1030a0ae417983a4830b44a4a20847905ae01f61339146802b002c3aa800d0b6a00540c2805500f906168de88bd10661d0400681851ab64cd44d14185802a16d4060800b237a22f44158833118a216445f883d0e82003465f933514a619cc5ae418383060614017910680fb0aa405f862b237a22f441988bf113e271c7a68abc802b16d400591bd1192215445f883d0eaa00342ed841d05421acc1c39345066a01343e394410e72107447b8abc801b002c03e85b5018237ec3ab88c50f4a061c0068015155e29f4135c0c31565005600681870b6a03046fd8757118a01f420e86b916022abc5598367155900360c3800b0b6a030403e8293160237ec3ab88c50f4a0584006801482c3304460780c3165500566178b31018630aa006cdfb0eae23143d28859117e227c45e84af220a18bc9be8df709021214507826b0b0e003400a828d186d005636380c312aa2fac17583a9002a1a52006c75711922154462885913da2cdc5998b2524061b1c00683a912920582149c5b5030e03046fd8757117e227c03e82a103420e2c09482e5185e404c61541619192215446387dd240605840cf41878b6a03046fd8757117e01f40c3829305df227c5578635138e2aaa149c07d0b6a0304580841f1bf61ce41498c1f07f63062149c5530d621d5c45f889f26fa11ec28484dd0d22135435d87b8830f37ec1db8755060e0a844c58387208217643e99129228e45a4133833b057a1ffc3fb8293052212149be4129a20a18bc443937c80fb04a452881290016061c03e82ef160203048de88c50f4a0e945768aef01862a021d2c41d0d722bbc5768aeb06cf1af40d142ef801604a40c380c100fa2c0417741a185521f6435b81a085df46f446287a505de33fc67d843f14b50bbe8de88c50f4a22fc44f883d117a1d04882862f26fa0a1423d87c3150a283c1d18c6101862d0210ec2910ff6217a03ec1871602061c094807d237a22fc575889f0c5e0874574407d96020304094800b237a22fc41e82ef00fa2d72177d1bd117e227c3a0875526fa11ec35885530a12137434884d10d76264c2ec42638746283a0c3c129237a22fc41490fd177d04a600585b5018204a40c3826316020ae68de88c50f4a1d044f389e313c2030c2b19443220a27641728361050a0d9a131c567160246f445f874104c60ae45304263a37a22fc3a086352782287c31a91bd118a1e9445f889f0e8244149be847b0fde289406189ee830f061c5808567237a22fc3a089dd07464f04020862f14c1061e8de88bf0e82061c48182ef04c62982177c567057318bc9e08a20830f159c3a091bd117e18d49e086b1143a061c50d42638d5e0aa40d0c489056104a62da84af02522c0400580c11392098c8de88bd1066294a094c1a10b6a12bc580812884c7159c8de88bf0e8218bc9be84851042161c1d383a5158904a63a0800b237a231442c88bf113e2cd409489bb1a7e1d040b191bd117a20ac2b385990932148c46387dd26fa12142c38b3e8343002c25791bd118e1f742da874102c622f441585670b32126429185ef027e20cc9cc80c104c62b0209fc163034204fc9d590c884c71d040b1800b237a22f441585670b3217bc24c852310664e642da88c70fba12bc31a8041073204fc55e91bd117e227c10ec98b138d04fe0b183b7083e068486481851d5a4c3410e83cb05be04fa0d0c6e90eaa17649e7878302c6189c118824104c606840c2803b218a485c6bc415f93f6226c50f412982c646f445e88332732231c3ee88c50f4a21643a08635166a1b1c06185630d7a510c9c9867706da019c15c879505de08cc40682630342495401d8f2480173fdc3aa8757117e2244094843317de494c5528bf702be2fbc5f88ff70eae231442c875517f2002c02a8bfc88671d540af87551fee1d5c45f81290bb623143d28859112210cc64a8c9f24a6327450883b705521b54651881d22511b56154897b0d5e02fc39782b1159510ce7fb8757025222f441588c510b210cc5188a290ce7159c248c6350082127c33c83cf093110ce09487550bb60bce0b1801284e747942c44013a19206149868013043a41f47ff8197221504a63aa812902bf0304204412982522fc42b384af1fee1d5c46287a510b22fe431a86c70082057c5fe85630d7a510c9c9833904e619dc07d82bd2642201a0afc129154a) (ReplayFast.packedGroup 6 0x28520afc889172d002e14381a10e82002c1778759117e20a441e815f0b76280c44d8583242628645808a0482bf002c0d0828705de1d043ac88bf107a22442c0925102bd0bce5d28b4f21ee32720d0c00b0eaa068414382f310ce125a179c2870342002c3a08759117e27843178f9f0af64f044ee42bd8e821d6445f8829057a484a0d0c00b0b6a0a1c17981a10b76290a179c28714d21d0414942ef850e28e215ec5851f3d0a4e3ac88bf113e0a363178f9f110e471a09fc39b027d0a1e2df800a84df1d9ca1c426b968e1804646421d80aa154c6c64187885e49920b0c99126424ca2060d29f0cde499a010c90d2881003623d81331cd1002e0068c3b001a00840b0800b0b6a03043ae8a7d154a23143d2826b155d002e0058021030e058410e82338d5e3ec43c18557236e4be4a08898f132619043e683930a6200d40728e8d26dd08760068161030e1e0c010800b0eba22fc4488aad183a155c92885f724c64bf423d8f4500364a043b54161801a08742da80c10016397415081610d6e00845578ab311823aaca214161801a08742da80c10042002c1db83070b161d7445f88c5112221643d28aaf155a1cf431a925122c2058461f421d8b6a061c006878325aa30720c3c00d1556008600681870182008410e91a1117e227c61f8bed167635fc61c421d830e030400682a1051a468445f889f203604a46194021801a061c010841f0e724d8c47b41a3982e02cc35c927f0ae6271446e4187801a2e5c5f68a15027621d2010cc29001b003458781a3001a00843a08757119221540c38d4b0c022e1a0c3c21d030e087415080c1001639740d1800d00421d043ab88c910aa22fc41e88911a761ae4a20934506c232344e08537253e11ec7c28d44843b068c00687410eae232442a88bf105229320d1c00d199900860068b0f001a0084696841f0e7223dc21e93231ddd00860108741001a1d5c4648855117e20f44148bd907360ee40d1821d229643f4511421da1fa27fa0d1cbd921fa28ca010c741001a1d5c4648855117e20f40058e5d0d6600842da873905424d1469691e711ed00860068ad5070e255c2da400d8e8200842da80c103461d5c46287a5001a08745888b0b01862a2a006c1a30b6a0304010800d0d6e2c4458588c106ce510a10ec1a30b6a0304010800b159e2b5c5698acd081e18620d1c00d0b6a0aa40608021017e18ac0c291bd117e227c4e38afe830b219c6ff40bb850a3bec5484021801a1d040058757117e231441e889f0f4a02ec2da80c1030e00840c181851b7a498c26e81cd24864c7c645418596de030c68c41839c822de2010c00d004202ec2da81871922363c5c440bb804200342da80c1030e333c6638e131181008600686af0b6a0aa405f87270e5e04ac01082b0801b00343a080bb0eae22fc41e8cc31702226c64240bb801a02ec3a0800b0b1618bc0c191bd026a44149be88bf118a21643d28185018215f49e081a31922030c64541a3968a05845a44185a37a22fc3a0937d026a18bc2be93c11745060e31787410eae4df445f857d2782314a09fc3a3173102ee05d8b0501761d0400585b501824cd457f8d5b0f063acc2e1855d2322507c12c40bb801a38c400685b501821d043ab88bf1122494c6ad80bb0f063bf205dc7410eae22fc44f889124a211ec05d88c910aa1ac42a9850909ba1a4435d870106c2112c2138c7c81771ac42a9850909ba3d82006c00d0176030409f8d3f1a6e10fc582413f81760a84006838728822c1205dc00d237a22fc4148bd121fa29a2006d1bd118a002c72e8741266a44149be813f018200346ad80bb0d7200520b0c04b0d7a158c9c9867504d208748f9413f826a00345504135a37a22f43a0839b141d02ee25788bf113e2314150841d070e410435982e50fa6445c6f982e30d7611ac3dc84cf228e22548d1401596224b4c0d1400d8e8223e2005c00d001630ea006c00b1a1216d4006800b14e61d540b18b010bb6004a006c5b5018237ec00587571192215445f8015001a04d405d81850eaa176c6fd8757117e232442a82f3026b20f46818b6119fa18b42b5914b18c502ee00585b5018237ec3ab88bf0ace02ec5358a630c5a4f0451140bb801616d40608dfb002a12bc00683b7027e37ec3ab88bd10664e646408dfb0eae22f441581630932159c2cc852300d222fc41993991192215446387dd118a1e9444886f3149632344b68f851eca4fb420683692376426c9018485050e2cfc119844b246204d405d413f8b6a03046fd800b0eae22f4415883302c612642b385990a4617bc0069399095e231c3ee813f158500363ab800d117d00562da80c10016058400a8d0319ae060c67e4015801616d40608161002a061651f8a6b14c6060e2418072802b002c2da80c102c21d542ed8dfb0eae005445e88332732058c0c14161801634240058a73001616d406082a11bf61d5c00a8161117a20ac419939902c612640c2818395860a841c58183219106163aa85d9161e12bc35c80b3071629743e9818303aa133484e9011219a0d8c7c341619bf61d5c45f87552082262c3e985d9228e060c86483cf19e6159c0b1882114d618b45314015917e37ec006ccc5194232f4316856727823132005c00b001a00542da80c11bf61d5c46287a505260e9417781851bf61d5c46287a502c230e42b38757117a)))) (q (q (ReplayFast.packedGroup 6 0x15bc79d93d7043a171c12586630bee3a7c23c8e430e9e156402c88dc843b39743b390490eaa1e220a1c7410eb2232442a88bf105224245e24015817604d4094800b043a094c3a08759117a1ce435c8e5d051a10f42e388c5160a48a41ea8f9f141e487c058858707320e8c00a906b1576050c3f6428d9cba0aba129c21d160a1d04207421d8252002c1ff87410eb2232442a88bf105224241498bd0826b04a405d800b043a04d41298a830e821d6445f883d11362af209ac00b085e04d210ec00b017604d4358874102521d644648855117e20f43aa8e5d043a0a3409f82ad268a07040dd927115790a360058129026a02ec3aa821d1cba1ac4914860504620a343a087591192215445f883d152a0a1c55e428d8b8e49c2143c3a525dd098e04b8093066504d605d800b051a04d412987410eb222f457c8263157904d6143841f0016052405d813502520a343a08759117e20f424887410eb222f445f889122c20a141e58399141d0a1e00580bb02520a3409a87410eb222fc41e8287092331cc44d8b70850f1d0490f828684a71ac4129428d8e8204a43ac88c910aa02ec005828d0922171c93893a9046211342138aba8923002c05d8129051a397435882af8e821d644648855117e20f44488af9157a0e948b0428d8e821d644648855117e20a409a890905260ffc5e3412980160ffc094413f855a1ae41e5813f0e5e40fa09fc2ad0fb20f2c46c872f055d04a609486b50e821d6445f8829175e3bec90982850b0615fc7cc929525ed04a60948baf16aa4d04661412995b6002c05d812901663974125820302661d0409f9223175d04a63aa812901760a346538e5d0ece1e24824428d851a1d04568840f9f3e487c2c3888315410a3614680b30e82330c1ead3351f3e356c23d910c851b1d043ac88bf113e0a3465742338c5e232c7cf4129817604a41ea840f04662b3a207c00b085e0f5609486b10176002c2078acf04a7171c938855727523c5c12983d52309103e05d8741001604d43ac813f117a283c657412982520e9c3aa81290016103c56741298176002c56d8741026a1d6445f8caf113e22443aa812924a23e4c64b41358b8e04d2242c5c71b7a17dc27d8e42882f1acc04b809319ba0cc20f7c03903dd0f3e1258416874b0a149a240bb80160ffc05d41879bee1a446f9834520f102ee05d818715390d8e3a08759117e20a415cc5832425061e3a08759117e20a49098583017504d612592708177061c5508187026a1ad41d280bb00160624977828506c6121424492950e821d6445f882924264bbc1e784330571122635a85d1091a154452e929109a512163a08759117e20a490992ef060e4c141e7c137008e1d043ac88bd10660e6c98886510afe3e6402086390c7627249ff42b98e821d6445e882b118a21645778ae105722c221b1c187026a0f3c1d24187874a04d43a080bb0eb2232442a88c50f4a002c0c4875506c611ac6a9848519062c8c4a3894b176e103484d8369237650a4360844b01f2061a242c135074a0d8c3aa800b08d64c1423ccbdd087e2f5a235d19700a90d8e00581350d6a19443a080bb0eb222fc414818907364bbc909828506c604dc2bf8f99008218e431d92950e821d6445f882924264bbc02388bd10660e6c98889c90f361fec14a8d8f086632221b1c75500160e943a08759117e20a4909813306c6015409a44338e821d6445e883307364c444648855118a1e9445f88131cca103484d8369237603e436086bf030e3ea21d2c3a5152a0e9421981350e8202ec3ac88c525de0a1423589cb0d6a3c8494a8adf13a62bea235c7410eb222fc4149213117a4c142358afa874b10cc09a80bb08f20e945e5843f260a2f2223cc1350d6a1d0405d87591192215445f882925de24241428479252a2dcc6c78c7488f31d043ac88bf1052484c45e846b8c6a15fc7ae4433826a10cc54a87410eb222fc41492ef24260a1405f862b1af910ce09a800b085f1d54207c2f300a90e965ce8d8f16350af67908054826b002c09a8a9d0e821d6445f8829057a484c6788133074a0d8c79443a58b76267a09ac3a5026a2a5c3a08759117e18bc9be857d27822a3a09ac13516090e961d28bd1074a1d043ac88bd07f7098c5d143a58e8202ec3ac88bf105204d44648855121238c2143c1350e821d6445e82631739059e217816707b1057644f87c2822300dc38140bb85de0574143811100161d043ac88bf1052354c1d286b501764a521d2c7410eb222f441588c510b20e921e7c00b074e0ea648e86af0c8250444c9898f0a6200dc9b782450bf63d121d3c7831bcd05760ae811115a105760888acb0e821d640ae88be874b2b2456582b915a50bce2a9848d1e05044600583ff00160a1c08887411aa64b443ab88bf10521ad409f82f30082331c5d787411dd50bce2bf856724262e92088c00b050e0bcc3aa83630e824b443ab88bf112204449298cc286cf089c27a42f3826605243a08759117e20a41b3921305e62ea42b3862f027e20821b3c7411052227c9098ba9174a16c40944363849617441aa8ead03fa1dcc8a24287977a1d040058757117e20a41438c9b0ace1ad462393c10c6a32c41b183ff174d0d8e76a8efa85df0ffc00542878e822ef43ab88bf193632bc2b3862f2782311a005c00b050e29ca0d0cbd902664632005c2870016) (q (ReplayFast.packedGroup 6 0x10f43ca841f0922002c96086748f2b28f42ef843d0ea748a48bf4111910a0442382cfc309061b52379d11522a11b5680692c11f423f0c7c2901b0b823eca364c7050a191936a0f82590c51068e32681a28d8f4b241cb46c1a45210f4107427b83aa002c21e827a8cdf19bc28644b3887a48a48b59171092e083c259905322fd126624c93f68d3316bc8bf46979aa2125439083ce8d0f388c57946779c66143a33ac5df147a45fa13dd2c1285d068e035827b012e068a339d20f11da17a2331c4870d5613b49f246438bb645fa31cc0d701aa002c37186388c7710f47d0917e867300b419c46398132025c21e89cf258245d2303d08d1a59040e15081028c0317548bf4497a2e2125c8bc45f78c960f3e9d083ce8baf31f465c8427185116d606780d10dc909ee0ea806b0d321a5c06a827a8b0b0d4c1cb44bda65612f48c784b7230d12f625e84b3233d15ee7f09179097245c210ec6ab1ad6087434e456b92e624da29cc61d11c114d62a886ab0a2113d6274853489a71e242484499a2a245741859032892f12c48b544918eca2332244cfe122e212ec8bf44858e4a381a240c0e31ac510be33593a1085d11e67a986cf221d11ae06f80cd072d10fe87390f10dd643b2219c789119910be39783cf0cd5103e49d868287ab192c1e742fd85fa094a168c6a505a109ee32581a304f61b921e7c4ed1ad50ea62df8a5e874b1af469b4399a06a17a219cc1250fca1d3c15e83239e1a497a18ccd471d2634fa179d01b0eb105ae19583350d5a40a208cc11902d5060e3b283ab0f82060c97f42f1a0fa26dc7ff42efa52e41520afc15f1c590af63b2864505590abe3a78c54855b26644b18034852748142de8a00851b403c7ac9014850f492c7c3426b892a11bc286401380263ffa129d2570d3d08761ac82fc83471a7c350809900d5068602d8d58802741f40c68012830f0c647f6418386be31e20afc68711250526133933326c1050e8d991690dd646b2018c05b201600c40a7413f8ea6171c0bc894c8253224444f925121661a4205dd44107160d34814405989d6076c01a4015a882357c94f926704ee21cc91b8df88017002c00a8c3a8017005400581290176171c02c85a31839016609480bb002a016409f86b50c8225846708663183904fe0a1800b002a04fc0c4901b0eb222fc46288c910261e9442a815e828704a4005824b0176397474f814702823cb402c87e72722122c14f8034827f04a400580bb0b8e00549d48c1c81770bbc00a8143154a0164094800b031202ec24481491566245c78d8aa9122629f4553873f06d216549278d731f5214e429d86c1027d0526005814300b204a41d480bb802a050c02c8129001602ec78d875d118a354c9828859148e2a9a05dc015028630743b380590e6e04a42ab88f706464b643ac88bd15522a345518aaf0ace02ea0a1c05902520054005814302924b643ac88c910aa23143d288bf1026002c00a818902bf300461f8b3b1cca0da484d91bb081a112c36086bf01f2082c4ae92648293002c09480590eaa11aa0a1c24b1d3e10840998141028e3cb43f392d90eb222fc4148143171e24c45f141438b62159ca04887c80b30bbc02c80151865016600580150252016455a8c1d0b8e092c2fb888b090a390c10185510266356c241815e80b304a400a800b0286016445f889124a211ec241918b1ab5050e00a814302921cfc5544149802a04a40a186b9060e18bc3ac8f9f238e22fc45e847b009620a444f8587090612045078a8d122624c455383a127ce061a0a1d2d9052504d62ae8e2a8253002c1ff8129002a002c3aa81351556190c5fa89b505e63084612843f28860da45974135802a1d7445f8829026a0054094875d117e20a435a828517222f9c92489310afe4a540208c20827f082c9324135972228245f3412980160ffc00a8129183e2e442eb8708825300540948aab183e2e4460584210e120a140d141298eba22fc44f88911556307c31789f30ad504761428708817718d491e40598eb21cfc55f9004802b002c1ff811d00b200545ec8129161e194405d87410eb222fc4148efb050a232442a826b0eaa0af205dc7410eb222fc4148efb1192215441e914b01750476177800b0312005402c812917b24bbc3a087591192215445f883d11fa1d043ac88bf107a22f4419839b24464bbc023931126820a244978b47084e4c7c8dc83d71f520f646b7833905e221ac406862d023a48f2094c0151999016602c8015161d02ee3a087591192215445f883d25de0e6c9118047084e46e49ca844a80b300543a0800b084201643ac88bf105220f405d80b30402073498f8e9f049631da05dc1330292256202cc0150e82002c659824b079e068474f40158e82002c05d81290eb2231446487a510aa005409f80590b8e04d454591bb081a14dc11886230bee2bda09ac135002a04fc3a08759117e20f4543413f80160ffc05d80590016171c1258015026a1d040948759117e20f44148189027e222c242926304060734099931f24262e8a09fcd2116de10cc5e2405982521d043ac88bf002a20f40c1401580160ffc00a80bb0d7239743a081290eb2232442a88bf107a2a841438ac6802b005405d8e5d001601640a4813e80b304a43a087591192215445f8829121202cc00580bb002a1cdc35c8e5d026a050c3b389c524fe) (ReplayFast.packedGroup 6 0x41a48379067007e4cc2009c013028a052c1e383c5079219143b2800707fe10041fc87390d56124445787890aa2198c00b82c705060bec2b8843d005200943f28fcf00621334285861d0c22103c0f6822e80631aac45781330c8a332423d8685081e1c8c39d93a5006210f48bf92c10da21d6c2b387a68063262469140298d56033405492090a1a13bc6d64013800e004c04083ff0e721d943228d590e46257c72580290aa22bca014c73907fe1d943228007002602046ac872312be392c3a783f9080200a4266843d245201848bf40298e720ffc3b28645000e004c0408d590e46257c725874f05b20b840428401005200c43418d5505d901864c48af4805302d429a85d909a1009632282c705060bec8794013880200941fc83c7000e1ce43b28012804b0fe421e83c7079219143b2800708020ffc39c802500b606840a7895f0e9e1aac014811f00c215cc9d382f709b2176429c902b0c2208bc072893b09e901861ff81570d561ce43b2864503421d3c39d8723277210041e383c507920fe410e869f09d20b8c248836108d61b1c3c4860d08c616b49148af50eb622f4464883310aa112c70d402589aa001a009c5510865001e20083f9002609ec3ca8007083e100400983ff07f2009402682df00c2080c10083cb0482093c75f808900a2388a030c04d029620244a9808900c246ac3828496804b1e54003840100260fe41ff807d004a254c20f843d08f61b542bd84890a06186c101402587f21004009895307fe009203ec0070802004c1fc83c9029605144a9807d201600ac23984ed0d5608dc6b593c90b6a1f4c29682e30182161203ec40100260ffc1fc8025887a1c1410740078802004c1ff83f9076e00944a9807d009a0b8416f82d9087a027423d80510daa02248b8911b2066457489785b504ce4ccc0039182813b10f4914911b20da40cc8ae912f22d6012418780ed04ce0a443fc87bb013901f61fc840100260094360879507fe11ec4a9843d0daa3f84836857b0912186c877819713c627a403989e080631ab49bc402588020ffc1fc8953006212ca009c79507fe100400982df05b2009420f807d014602ee2ee83ca80fb107c026807d04060f2c8ea8241049e24eca07407d809a013c0dc8809028a022415786290ee248ac01586c8804b004c16c82df05c20ffc026840107f2009405d807d083a1fb491d407d87f210041ff801305c20b7c16c8025001602ec960843d00fa0f2c1d7940f01063ac412c817f02be27a203ec3f908020ffc00982e105be0b64012828d00a201f2146c01305be02ec1fc840107fe1e5417082d9004a002c960843d19da0134146800b14f216f4321428d80164b0421e8ced05de48d43bc85111c3a498c2d18dd30c36057e83690ad031643ba05dc3f908020ffc00982e105be0b6401280a3809e01f60448eb10d0500960268025005b10746d440258eca1ce4012802d0e621c94a0786db264a0134334843d0d1648a424c402d8eca013439c83cb0ef200b40288696805b00b421e82af24521a62016c43d0d1619a43a792290a1e434c24c40258eca1ce402783c510121a5c4a982af0979004e39c83c1083e0094150801307961cc439587250176009415083c1083e004c1e587250f2a475494494411d3e090448f4013804a0a8418380130f2a0f0420f83ff08020fe439c83b7078a052c0a2900b006600b432394410d7202cc0608275055a0b5c8ec88b90b5e3f3c31d9097051a010c05187bb0ff201f414840258a02004c1e0841f0f2a0ffc20083f90e721ee400592c1087a254c3b4815f004a19ec36b40258e721e541e0841f002614043dc83f90802002c960843d0ed247541ff87310e4a0ebc3e385db004a19ac1919234804b015c87f80250c3a13f46de47c7890a1a623dcc0130a020f0420f8645079e043c88f84948cf71d3c2ed84508a03004c1e083ff08020fe439c83c9078a052c0a2900b00560ce42ed85af0a02002c21e92c122fd14061ff840107821ce40a58145078a0f24009802b20160ce42ed85af0f8e11c41fc8953046e114433d87e682bf140c28091d90405043e1d783ad0e5e107c8ea821d09de1ee2009c01307821e5420083f902be002c087415f883e100439c87650d5a254c22b88b902bd15c632282c72809004e1fc801300161004087c43d12a64b0410740138782107c1ff840107f21ce408791d50ae20a6c15382d507860af415785af002618ea2b8c41f07964754292842e821f10041e089530f2a0ffc3fd87ef078a0f24322876507f21ce43a787330ae2043c16391e9002d043e171810f14811fee200845712a51fb644683ca8f83247c171418d96ee06347a5469f8c8a1d943e8867b0d3d0f061e0879507fe10041fc87ed0ff62b8c53c85bd09ee48a421e917f0f82176a3f6c3f9087a10041e087ed15c51fee1fc840107822b8c914843d0af51fbe2ed815e85df0bbc53a8a3714020da48b143c188020fe44a983ff087a48a42dd864307f210044a9843d245216ec00586c10d561e543b287390fde0f048bf88b90af51fbe3a786450eca1ce436b8d51083a007410e84f70af51b061fc84010d82254a3f6d229041d1f9e171810f0d050abe15785da8fb3419c7ec819721d51f066de8af48a171aac28542ef8906299a143c2ef050e3dba3dcc41f085e015c012479588020fe43c483ff0e72))) (q (ReplayFast.packedGroup 6 0x3db2018d31f014646e2003c3e9010600c400393830309020e1fc8401000e00c415485cd00164b0405f872f0d5e3ec49c1843d060602944e88082814b0aa415880930de624da041c3f9080200c415485cd00164b0421e83ff160219d2018c3f90106001c01884012582002c3538765025648a2041c083000e00c41fc843d014a100458940a58d621e0c09587690aae4e3a041c00700621e0c1fc800b0eca50d4003803107f2002c35387650256020c23c8ab5158e2c145458b0b1e0e3d9445f8cb51191020e018800708020fe404180a504de32aa052c031000e02ec3b286a70256029205dc3f90802020c6608b5317fe31441d18031000e332c31782eb1b4a420a052c08307f2100456c40838062001c1fc800b0eca1a9c0958ada80630fe42008031001634c2018c3f90bae100469880070062410417283f907fe32e463e8a5f18521d049c291b9074620fc41e8837109e0f640c9844c80632bfc00386a70eca10041fc83ff1e5e4e040418031147a29142a98e59014a343a018c3f908020ffc0418007087a2bfc96086a70eca3cbc9c080311a1e154c72c84af0d161ba427780bb22ee45cc28a84e310ae21b429f80f501f63f74170915a8177154c35384ef0a1a176405488e6814b13bc93d88e68107001c1ff84791a4a020c52c858100e5020e692800707f211e404140a385ca073495a4083a0361d6c4648855117e20f465c8b791a4e30a40418c7c8063001c23c80308107452c7b2405f89ee3a22018c3f90802254c21e83ff0e0a19d2009d287066d001e1fc843d080200c400592c1002605d400340318b22001a00bd27f09de4f22009d3d9002d001e00983f9000e002c20093d9087a4b0400bc1d52305001e0038401002e00c46918b131a6213bc2a892668063005c356841d0542004c1fc901b0eb222fc46288bd1192224441e87a510aa00c404180a300be4d1455a8c33004211ec7c240a39986028c31689f71f09020e6488ccf268a30fa02fcc8500e611ec0108ac68063331c64593451871005e2008013000e0fe400b80312582275c6498b8b1a9e3344620885306d214dc691883b05ca47fc95a937b091e076c03540318026001c1fc901b0eb222fc45e88c9112220f442a803100be02940418fc300e61aac277847b27ca175a052c31917123244667914b187d020e041862d00e615f43cf80a308960da459d93c11699028e62983a31801020e6618fef1701017e6638b851a8e40347f740318026406c3ac88bf1a26346431680730afa31c49e08c1c802f005c57a8afd0d5613bc2a8940d019e16d41404017802e2c14585807315fe11ec7264017a0361d6445f88c9112220f442a8b05195a307455d8b0b1d26452c5454013800e004c02f8031002e0a84081838b0aa2499c16387cf0d05005e20083f9002600c402f83ff00164b0421e80170e721e242ec8a451dd23e92014c27d1155009605984872219005e02f841d0542004c20083f90e9e41fc01483cb004a18e400b40298e9e0ffc39883af0bba3c347a84025800e004c02f82a1083a00942e1865308020fe43c4874f07fe1a14341872d01060cbc2d592d5261d00963a7907f07fe00942428f3f07960e34014401787fe1ce41e2814b028a0ce400b405f87f21004009800b1716324c6a78cd118824ab49c3403187f21004009802d80162c4a014c74f2786135c02d8124804b474c2d4915f1d1e14cc78c4013800e0fe4009802d083e475401282a1079610f4398872525120a843229441071602cc13082d721a6373a012c02d08020ffc39c805f05360f0c009841f23aa0a9c15e80a30bb216b416d82df050a19143b28007095e0fe41e7821d0aa212442dc84ef0c3a184410181fd2386026c05484ff039a075c399893b0e763b0417280251f5a0c549604025887a009401880a50052347a052c75b117e20f42098a1b0b0e1f62051c73900be00b420f82df07f2001c2008491227a1e2202fc007005a004c322805e80fb4e94072405f883e0f2c1d783ad079e4754087803501021492016c05f0d5a001c1508013083a0f2c39292890e620fe421e91d10c8a1d9420083ff0e7200b405185d9117201f416c826109a9028e016805f000e10741fc84010e72170c269402d80be0a84003807d05ae0b649ae802c80fb017c1508013083a02ea030c6451d821f44340405f813a1b6c322805f1dee4dec57b405f800e0184355840107fe004c02f85d9014622bc32285ad013a1b6436d83f900fa0b8c15a87d126f62bd496c875b157632b460e8cf71179028e94884cd14b901f62a886ab08d616148f18139014a143421784ef079618344bb405f8c8a1d3c83f8685043a0b5416c807d091e135427d805e80fb1aac4578739085e0af2030c09d0db60fe421e80130c8a1d943348007095e0ffc20086ab079e22bc05180cd00fa0b7c16d8ef724524dec030912d20d6456c7ee914f00760f7426140cd8c8a0b1c16c821d09ae13dc26c407d800e004c1fc807d0aa21f9c94884cb0d0d01f63b28645079e1aac45780a307f210f420083ff09b619ac1e5877300fa02143268a450ea501f635582e302721434277807c81470ffc39c874f1c0e266483f86850b7200d416c848f26ba017a04ec645221e3b0203ec6ab05c64b248f186291a2100a60148a78806345b47f1918122f601249af4029887e065c7eb40259ec6) (q (ReplayFast.packedGroup 6 0x661938755000e0064204407f856609dc4d74019828e0c9c005818b0ca20ce400c84ef23d217dc02f85490ab201fc322867d064217ec49d407f828e1944193800b0316017c29b8e6b1ab61d74462884b00fe10f41b1917e80ff017c2a491e909de1aac3078e3706321cb46f2863680bf13bc355806e80330064193800b000e017c14b875d118a1e9429b86ed0d76027200cc18b028e092c00c86290ee60c8c19c8327001619446ad85f7092a12f200cc3270316002c0a3805f0ca20ce46ad8007052e1d7446287a51096191412580190a6e1bb435d867d1d8213ec03f80710906132203fc2e5000e0a5c2ca875d117e224423f88c5109620f41678189031606dc0e08b9f03f607343fe84830caa1324386870f0c6600f40b2887d082a1eb44b48b9b026e1e2a00cc1470b8e194419c8d5b064e062c005805f04961aac03f87730c4e17dc5e9860d01be089c0b88019092901fe3288d5b02e2062c1af814680bf001c02f91c50eae22fc5e1936d16d9017e32883391ab6051c0c5832700161aac3ae88bf118a22443d2807f022a14dc37686bb028611ec02f41438906464a08ac24b2216062431191ad0a76114416c82e1036606f48a3814322d2432483e853312ce04548bf89db07a24af203fc327000e194419c8d5b059e1d74462884b028e062c12585c700fe14dc21e836321de45c40e48fe1036e12d48568f8b27450d8e368900d0906131203fc6510672356c3ae88bf11220c9c005817108f63e142fb843d201a125403f857a86bf092c1918327001619442fb849486af1aac27785f90bf6143405480e51bca1cb403581db1c950ce60a385510ba2484214bcb6d26822f0a051c0a30d39051e0038146851b13b401a4147864e1d542048357028e062c193875500160ce43ac835f051a13bc79d927f138a375479b860903b6510424d829711d50d7e60b836317810a364648855117e20a45de8bb91212302a0a3c357064e002c0c59261010e0cdc27781470c8a405c83f821c828f062c19382cf066e0d0445f882906be002c2778f3703b6472c7729261051a005c142814700d50d7e5dc8c0b1e0a2d6a1abc32700161d940c587550f120ad47d283571e61051e0a3888e829f02cc1838189029e0d5e0e3943e866f2da49a08bc0864f001c06d406da46e01b214bc4ed090e192c85d410d81661aac454841b021a4ba2124c6ab09d214b428440178d56005a11fc12125cd036e328818b01b60c9c14b823f0836092435c80b3070622a46af828505ca0d0445f889122c22f6463681330402073419b43418eb20ce63a08c28866f224441e916117b231b46fe88de847f106c1249195021b093411f86b901660e0c4548d5f05ee03942748ea324ce151c08682371f350a5e0c5832701661ae414b432f803a03220f7c189037a0704885917f207a3ffc10581ee864f036c15a4225845a08944c14323828e43fa190c6ab09de4a9c18c893b27910c6627781d90bd5036e0c582fb01b50c5612880b3264e089c35c891106f617946af83ab06ae04aa17dc0b30d72094414bc41b08064ba445440db8316194414b85ad01b60bbe2a882c18b76356a14bc29705821d7445f88bd26da2cec3a0839b141e0bea160c2970f8a2f643ab88bd07f62e5a14bc29705de1d7446287a5117e4db441e882903161e1c3559207062a062c3c386ab239e106c1288e851c6e14dc5a182c1084a0eac18c83610de2471218cc3ab06c227045c442ef83161e1c35592070f8a1d5c46287a505de0c5618c87870836124412883151ffa39e218ac787083612441d582e11b06094472a8403062a036c9dd8f8b1c150c66116844506ae0d7c76043158f0e106c248860f1e610bbe0c587870d56473c903829704a2106c74282571c6e14dc2a48bc313821bb41b086bb07563b0434e88e309f607fa14bc18b04a23d142ab86b107220a5c22083aa858324c487d9292856b0ad45e74175853205d20c5c0070581052e1b0898e81ef1d043ac88bd106622fc41e91af084e0f5c8dc814b0c0a3ea4a0d818b01ee203c3f893bc85830bbc5508ab5062a1d043ac88c910aa22f441988bf107a4bbc14291af07360c1c00586ab0d162b6c5638031268a397455d8ae723724c7c1eb81672836045c16042fd8162125202bd1b70aae1e0c35584ef05fa47fc286805701560c9c1908703256a236c0ee8884859f1d0416787c4862b001c5508ab5080621e48d742fd8d7213bc4a7871b0e32179c2f692a7044e1b4c4428b2d1c790bee9a08b8685df2a84176d34115150b3e9a08b3a859302c42478e22858b2ebc9a08b54856b4d045bc42b1962a058c58c42af93ea281c9a0898c826b174409a42a18d520a82156c78718250aa63b289c2854f47546ab4279800e09e2036d20f00d90a86071941c85370ec41d9407d92220e2403e4291a3ba1722146ce931a4d05c60e48456803300641238170850702b4817427b8a621502137d11d1af505be181816f059d098627792a7279214cc0708db8845f0d04458420f844e03920d0c783266d06162dd85bf148505fe3c3933682eb0be49d3415f8d5e0dca0abc80b1e4e506a0a7cfff00ee40f20a5c74107461ea20a2c8c3273104ae31b850c824b22042cd410f858a0b2417e410390e220d2066c035024a047c2d240bba0b2415a041c0832711029649d8ec0814714cc9e440838e5a) (ReplayFast.packedGroup 6 0x164275847711d6076c091874b0731045657f80b30d72472c09684210e6a04bc08a93f9259a48dc0b88677054e23ac2b9417181661ae406484210ece13dc2f387230e623b7c1978d50822b0324210929f24ce187c23784e711d6125408a838b288215cc858821b0ad104be57f80c9239604b43b38735138a15bc93f874b123e357ca208f1d20520a8c0678565253e187c06040ad8e9204b4056827d0d0a192401440ada39604b41fa800715fe02b491b812f26fe243a097caff07ea04b4056923723961d2439a812f02e20a8c189417187162bfa056c171015a04be14c8fae815b472c3a48735025e191c0ca81db006a23ac056832b06f24f8c16b8682832b1cb42108db30bda357c110829e825f10843b3873311de04bc05682a321621e749d6832b050608849e241718e92001c21087670e6a1cbc0b883b503b6048c0ca41718e9241fa096c3f515fe1cd43f991cb03461d24322928902e24dec356800708421d9c17b82f9025a23bc15182c8825b0ed4096928f0246091c92c42c98842006c05683b5066a1ccc2a2812f03fd05c60d1864523962bfc2178171070a0c820d1caff03460b240b8842f85460a6403641718d5a108419a8929015a05c2164d1cb15fe0e14164872d09de50cc190852d24cd0b262f392b909e2247a0d1c6ad15fe108405984ef1c46499c051852b0e5a068c16489b30c9604521fbc7350efa10bc2198aff07ee1d9c688443396d21ac499b442f95fe10845bc42698c820aac2c641ef885e032435b8737000e4c146f382a510ce47ec219844503de0fd4003815110f210f4914906c83df03240a88e5d0b9a0c1c32885db0b5e468c894907d00d207bc4728443142621ec4f280470b1a023c1348619052a044c2368d90888b10cc39b86b7085e47ec20382a50b9a111222bc3f3001511161f9800b280d110e509935710f6158c4f2401189d200443f0443f831201da219c7370d6e1dec217c72726790a7e273891e816f499c05b85e681931fcc05984210d6e0a9414f80c8883f277c916406b80d6070220ec41d026624c44138829114e213c2218be4883b02cc2108e9f040208c4a0042ef8e6e0bba20bc7671c3d104e939801926ad103e96080191f8509de457893a82631cb43978130831b1cf48408f068177063413b80ba881330f406d8c2e8803357449843ff873a0ffc87d908687ff0bac423893087f72edc5048c5a87d31d6439e8ce6879f0ea469843cb81ea03c487643c786763c2a1e1c20303fe04846f843c1864e002a1d9c54f052d0bee1fc82fa84c31aac13043b1891a0152150cc5d05423bda178c28b05e10ebe21e8008875b0a2c6b2438da60a18fc35a937b254e13bc13082f70712499a199c28b073a39b2178c0071729066617b8332831f0bc40c781991f0d07be0f78a6d093e293a1c4c52d0dc90dee1c18dd886c700bc00d82b286bf05e48e943578ad6273a1a0c4f7259d0ce6125926e866f14b49e4432382824a7a177c7650d52338a167c6af1f624be4320803482e71abc7d892f90c8205ca160c6bb056a181a153c4eb054d0ad631f92a6855f122c24985f0854f15d495d92cd0bcd09ae3598421049602cc2ab832304d61daa14bc6a7110a1bf213bd00720b20c3c83041758c8a05d20f7d063176901666af80b328823a8c13b8201054601620e5c3b103dd068e35582970346072a057c48f015e388a14bc6ab002e068e72581db03450a061458466847f454c57a4227910217bc2cb41fb96b20a2c5db41f790c616220f7c29925e9072e71b92a726f6392c4de8227000107063558e3709de028a0c5c75517664c5c5e4417592761a020b8c2f900d905962aa8494829f025c0498330804f1d9401341478162123c886414381be038437340839eda0e24072407f8d720a64439937311d500660c5807f016610841838019064e002c3aa8651000e0e1c20b94411abe0a1417282f7087a020c2ab85530a960d0445f8409107a091c15381ff026607346368bb3173a07bc9658412810701fc00c818b064e002c1c38d5f24ce1a6c380407f803201fc2a9855724c20c9c005801900fe154c23c86511ab6155c3aa8341118a212c2ad85370316050c04184ef028e1b4c3b1843d06c618020a3c4ef01061aac95382810d421cb41bf87d30bda076c03580af0c06388a0a1c007003201fc2ab833682230904127811080ff1d54193807f01ef001c204407f80fe00640c5824b24e216b4193800700160b3c3ab88bf232e1a2c32885f700be2f149b68b43058a03dc59d4115892a402c87f41118d561dcc0fb850d013213a4088407f800e0ad200cc18b00fe00640a383270016194408a82ef013b47a4003929f24ce13a40a082410139050605984211d3e08fc0ff4115828e0c9c00591e9031601fc21080190ca2092c1918e9f028201ac177811480ff01fc00381470ca200641578327001639ac2df8a5480ff051c00c865105de006432882c103160c9c0058147003216b412586290ee63cb4721832306ae001c3558651010e050c0a7807f231213fc0b2414f803216b40a383270016062c12586290ee60c8c3318f2d1c860d5c0438143006a01ac8c4814f02cb20e40ff414f8d5604e427f82e3058e028a0a1c141127e072a00cc007064e1d54204818b0032051c1258e9f037a053a08ac4210d564a7c0ba80c0813b150448f82f71abd))))) (q (q (q (ReplayFast.packedGroup 6 0x14cc9f086e68027155c3c1801300aa0ec40d18f208027004c83a855704361abc3c1802d03e20e9c97c80b4805b004c00487830aae3d1410d86af20ea143429782d2802700247a28557236e086c35787370f0602fc3b680130a1a1dac8c2846f08ea14bc32e805d1806263c16983810fd200b2009c5570d5e1e0c00940bf80123d142ab821b0d5e1cdc3c181a1230a004e192870680131e0c35780130c361c1c16d800880271abc3c18f170c2e46dc2fe400984361abc39b878320ea002473880bf0ba6186c30987270e0e0ab4009891905a5004e00480bf0e4e1e0c3578e711fca08a430d80130ba6246c7719075043607d40f5813102be0b3a009c3f50013004c2ab8009038e35c2009c55720ea086c35787830026057c2fe40138aae1e0c99c40098aae1e0c99c800920e2004c08590750436050c1d8825880270e44004c01304361abc39b878308aa11640d0855712a21c9c004866509fe14a4365415f81aa035c37340138d5e1e0c37f907502be086c35780550026050c12c421b8f06155c73d838704361abc3b2873708b61e0c2ab8491000e0444211421b8c7e3d9c39b878309223d14a228007070e0e4419493cd084506ae0d585f483e3040496d41ed85e230c20edc557002907063c18014837f001c5c9417586a61bd40ba86e2834f001c505414d809a0f0a090c12125b9014e029812103da05320d1c6af21b5045621080b3022a0e2a00fc033003e0aca0cac0f31d5e00f445b418ba7323d0c44d41798bb229147984173934248fa0b7c0cf06a64daa0b5c7b709bd05962a8801482b714cc07240db823e013c0d380da82a706fc4c3412d861e01da06dc00702a50166031820d0a32504c92a8e768063377c6ee877a802b05940b580db00b231f40ad8427002a05bc44d883d109e1134118816b05d620ec018812d0d6a0d841d18aff0efa1bfc38386bb08be18ac32f850314763cbc5e7412d82d60594018817301b7001c5e5403180b20f3406d8031001604b20b9c0070efa1ac463e8059002a05bc175883b06c2226c420885d02d62f1c7da90f882df05ac0b28059079a036c018800b15fe34346948bd91a561d9c358877d1e5d05ae06d8cb9006234b40b58c7d00b2005444d883f072a3c14692416b82ca34bc06d8cb901b62bfc00a8307006201641e6843d0d6a31f47d883031a5a109c35a889b05d620fc41d839506c22824142830f1e42199c81380550a061df4383416598fa0054018805902b60da441d82eb1a59056e06d8cb880631aac00a8307006234442778d250c7e02b662e8ab7043900c6688805901b6005463e8cb9006220fc1ca8f050315016661480ad1a5e34448e58aff002a0c1c0b586ab0bee13bc02c815b059a1914670937b043a007413f816f015214340b28e2282df500c36c86450ea21aac13b8321045608b41f3415b9a22056c0b540a389de1aac95381c101464f2438d85eb0a5a07c4248415b802a0c1c0038c7d179e349c1ce93db02b634920b5c01501b632e46968c7d06d20bac0b58d270ac60fd4698416b87ea00541838d1118fa34b41758767000e05ac39b86b5252a05bc16d914c82b7056c2e640ad9a220fd4003816b000e472c35880db002a0c1c57f80550c823ec497c8173279a02b41d882cf0aa63c847b3829b006a076c91b8b570e42139c169877324b2047c9178cd3044a4b1499f870082d700546988d2526822f3a06dc3ef01b5056e27782a081b705ac1938d2501b626d41fc816b0eaa2f3c24d8dcb1851036e57f8d1102f21d9c0ad8e1707de036a0bcc19507de05e20cac16b032a1d0468882c1002a001c5e781a30eb24bbc46287a504360c243778d2e843734bc69685631a4d068e68891cb15fe01641344195832a0fbc0038b90832b0fbc68882c10d6a1cdc3b38aff08361c5c0b58be7184a068c0ca801518460bac2b18c3883472f9c57f841b002a18ac31f8c2308c20ffa0cac4ef2036005c9bd80a30bd6302c17281cd241905e60b583271a49036e0b580db1a4905ae0038bcf02d634c457f8d110ece1cdc20d87810e2d05ae692816b15fe106c688876711ae34c20b8c311239220520b5c015051610143558c7b215e34aa00ac17107de005205bc0b31c46016427787670d724a9ca0c86a10e5a1cbc38c872105ee392c05b887f02d505c600a8aff16f20dec0b88d25064e34c20b8c4050029045610082e51bdd005600a8b79032a05c400c811482e300546988cb918fa00545bc8aff032a34440d188bf105205e40b8818b800e2f3a0bccd11079e160c2c0912507d624c4039856f02f2062a0d1c75d1e0e16b41e78d27224a15bc1af419595fe03246924171873a1d7443a8905134d04be4988827114e0e74210838b28820b941b0841512fa07341188db2822b309c57f8cb718f60454096c00717990456213841c806b23b493e8034815b26d402a4015802a2de202cc1db0aee392a00acd1107ee472c056812d000e2bfc21087670e6a032435c80b3022a0164a0a929f24ce139c097891f28820a6447580150c9e076c30582010e96048a097caff016610840ec89c51b6608046b4823d246e4b9a02ccaff0166472c00384210a8e016406f81d9138a36cc1008d69047a37ac91b88eb02a60e2c00e830480b3151c2f0891f1abe510417a80590682121c0ed88ea80b3510415188ed019210843b387351d46) (ReplayFast.packedGroup 6 0x54139865101221e1c20d8417019502460fa800a80af33b40488d5b07de001c5db8ae519da024402b8d5b030a232442a88c50f4a339467588bf105222449a08709050a32640068b5880df01344c3820280af02446728ced00320244676806f02c2005453f805715b905866768091002a01bc6728265148609ac5ac406f830a22fc00386a719ca0c1c00a936d1762155c27785f700dd024604883cd0ca2086c139409180aa024467582b919da30241b487410eb2493c4e088c90a3621542068fef085a058215ccb5919da001c0488c0905721d043ac8bb7235e04cc464885512020e3456e42b9850a0a949778b16812333b400383e9117e20a400a8c0905723264354863f05de0f5c94a809115b90f5e1428e3b15250ae61eb82b917610fa649e8cec87af39ac45a40ed81da0c3c1b74367812e02646b5422fa70a452c11783d683c3496c0f0420f841e0d9a179c18505e50aae1558fc487bb03ec28c8320879f1c84a1643c9a2963bea1e3c2cd07e6049c9a441858eba06141f98988830b1d6439e8185078e349a0c2c3c9030a02fa1e4c75d07e60ea20c2c75d027e2c340c243c78eb21cf43ae8ec3027e02fa121c20b0a3603e421c8243064103ae227844b062e082c075415586b60552045c08b24c90ec604592a4874f022c2544399811648c21cac08b0f310e060458f1486f7022c7b4437381161e821b5c08b0f610d7e045879686b7022c3c7435381161e2a1a0c08b0f950cbe045934c8653022c24e432581164b7a190c08b0f910c56045879a8627022c3c94311811610c2139c007176d09961328007149207ea132c007176e06240c2813b1c4d08f696493d882630a2c8ef8efa80071a9c0014115822a1eac48040d3886a46d2065c23d1a4604c42028cad0196337c0698d1319aa0052098c23d1a46032c0988cde817f08f4691874d019602fc66f423d862208f46898265019650ac66f42658196337c11e8d131a2240c43ac88bf10520efc09d8d5314a908f611e934116dd08f611e8d1301922bda11ec02d04c9004628184f700224f22065c0cb1a46101c13940cb84e60fcc0038bc506261d5460e800b047a4bbc0658d128627100c139c007178a295409d82731a460c4c43a8c7084e7295418a8cef000e2f1409d856706260fd460e839b0e8e058c87e8fc9105e1f6c440886304e50c561148d1086270c4c52a85c10b6e348c688822919dd0c4e2dd84071a4509960698cac847b006469140d384ca1ac400a855715ee26c411e8d2301a6102c66f922114aa001c5248bc521d22dba11ec00704ca00543c18af7178a4d045b79369070e08f2132c00704ca348c6908bc515ee022c384828526822dbc4d68015206251043ac8361117e23244e08fa9249e224444f88550a6e0d2c28d8233089e347407c820b013a06249324265888e001c5e28265002a173c203822907ea29546778c1d18e210f42d9842722fd0c460038bc484cb337c2418311050a0a2c5b78af70d721084a208d1104ca3602188cde318e10c2e2ce90c6860b0c14186830f1d510c1672f830b1cc50c0e3b7877708ca261217ad0d902a10bc645183c9153506de0db9050841f14ac10740498116012213ec133022909262dd8bb6811f1aac27482490d39022e003808f0116252c3ae89790b060bc2047c8bf000e20f4047894a81231e1c051408f8df625e2045c08b124d023652480148117275400a87350efe02349508fa50122022c047876706d602cc6ce827d1b550236046800705e9034e2e7877f1ca2157406942f5880e252c17a813b05e225e217ac08b011e23d447488f10df621041f286dd1c0223fc004890684fb37e413e408d880a248c046801505ea2734741871b13560c5471b42f5800e250c17a89bf1bee229442186fb12e10bd6064808d926a0bd44e6800712860234413840307de242c87e895a811b0234453934712e10bd649a80150116023c17789bf000e0fbc4a1843712b50bc671f86fa85a7375c6e486eb1bc10b4604b809901aa035c6b0428d81320a32167c5c30029056e110815a8593378c51342c192364c74312429185223c12159d1dd1f090ab65058401144d0a9e4989213164902d605a8e5d06b50a860038bdc853f100c005415d850a057212ac8b5002a262412a8456853745845ec40278842009a14cc98b00290a4e1b9855d0b9e0b8426c4283850610141fa843c8507280c20287350efe0edc1fa82831f4a3e840a8887920d90a0e7d08eee84ff292450141f18d9e07c2008c6a9002109f63b3841e84ef03bc762426188e212520ccc6ad0331096636c912682c326540b042478eca0b4211ec0c912c90896257829282cf1d1c0b3421b981207d60fa8ce4842300f41ee83c683eb0fd46768ae500aa33ac1db80c907de07d47f38fc50d760a1464c8b5907f64efc84d41f580aa33ac1f488bf118a232441e87a510aa316c37d8c9916b2339c1b491bb2136103436286c30896058607c816083e31df454c86a71d910126145862f073a0bac50488d11cda20b4413804907ca217445386dd06221a4c34a8be501da0d2c290821125c90036010800d120107b66c181a39e2612d478041a1940204ec590415f8b1e16220a1c1ed167104c62e780148147028c13040bfa2ce005202ac009002900b61f7832680271e44330400980123d142ab821b0d5e1e0c0098ee30f9a)) (q (ReplayFast.packedGroup 6 0x10e19d82c325f500de1708d8300e201d401b805700861cd40d18f1326ea12ec2818f311b6210fc2ed4075806e015c39b8739060e01d400f82dd1f3607b203ac07500f20b8401b80571b62140c0f64079806e015c170937480eb01e41838f13006e015c03a84b5012e3c02015c0570e6e1dd47958d8309623c0430f802b00a219ba04bc0370056497203cce79061a3af201bc037012e1dd438c80990d461ddc04984af0e6e1cd416b82e105b63a846c18ebd1b6239e41318357061a05cc49683cd078100de06a803705c2028402187770ede1dd439c8e551b06027c0cb8e0b0062049c03c40a185c2010c0508e551b0600f47b989971c16081c0938e2e80f3047c17a40378216035438c87150ede1cd43ba82d708ba03dc0738079048200dc96480d10a8101e608587150e3a4f1446981e1043e0f9a01bc2d70e321c5434280d901aa0b5c073824105c212bc0508d8300f200f4374803706fe15842898f2b01ea35e206cc0d505ae039c22e82e1095e010c0508d8301c2090407280d90f1a184c7958f390a32486a073c73508ba03dc08587150e3a1b7c6cc83e681cb1c643ba92c90086035439a845d01ee038408587150ede150412080d181a24a241cb82531c4a03a2070c73502f1035e3bb876f0eea1ce46c18e551e62065c0c880310356382a068c0e101a20eca06ac08701aa035c00a40d984aa3cc206bc54d0ba2136206ac4030e321dd400a855f0ba21e8c06a80d70d8e115a06bc0150ede247c122914481ab00542e887a30abe100c3b7873501aa0de448f824512fe08fa06ac7190e2a1cd43ba846b072e36842c286c702de4f641f992c11de1028e7238dcc813f064403ac2e11b05010e02187190e2a0b5c342404380ea010c39b87770ede1cd43ba873908a611747768e5507060fbc05082d705c2100c0a18ea11b0629e41e881971c1600c408f905105e901e639a81d527b23d0203ac0150b161ddc3b7877501420b5c750826700ea06241f985c71cae3cc41a885831dda00c41fe81a91c1501d61708d8305b60b5c021807901aa1c6439a87750e3629e407b80750b863cc49a993fd0336476c3e08e551e8208f48f140758e6a03dc17082d70142010c38d884d0e6a29e46c1805700ea03dc1e6803d1d421c5438e87770ede1dd499f8eed07ce0fb40bd87ff25c6027c0188583032e3cc472a878d26e9027e39c90d1013e36c2021c07901ae039438c876f0086028c68b404380f2035c07282f3118a1e9438c87752592094c07380d91b620b5c75083610dde1bc407780a10086226494640e781ca1cdc69b40e58e3201e406b877525921a2c2c587150e3603947a083890dca3a5c2988513056e3c4c2d08f1f08da039c270885a81b30c7406c40e79e263cac95f91f3095e4dd47808051036a041a072c2d718d5036638c8775005a04e206bc0790e6e1ce40ea8f4101ae061c1a68e7901ca039c1e083cd030a22fc448889f02022f6414582d707de0b847508d8306923c2c3ff92e305d236c418e80d8820318b417287750e721af434a925117ba137423d828b0a1e0c745c440e79a761af469f40e583aa3d0439b80e501ce34ca072c1871cf20d3417287750782061445f88c51192224444f87a510aa03949288df308f61374287831d02020fbc1cb40e59052224439c8bd91a860a2c5c18b070706003466240d780f207547a080d51d7a035c6a2873701ca039e1d28d3481cb1ce4072868d0782061445f88910cae0a14928847b113e1f0c5c29341163903969698b0881af1cdc3bb876f0eea1ce406b86350d7a34fc5ee83c1030a22fc448889f26da49447498b8908f60a143e183f3278e21e401840d79d7a1cdc69d83c1030a22fc44880e701ca035c93f8d1c81cb0f0439c8bd926820f3475e834f02ae3a8206bc0e501ae04046d840e7961e271468e40d7868a039407387bf1d25035638c8775012e026406a80d71e761a8c75e8f1f0dc23d0434789a880f30b8403c80a185b639e203cc2d702320e441c9837f0e3a1ddc3b787750e721c6c4c283cd1d42360c0b08f310b0600c40a8919501424d2ca1380791ea9028679886f701423d0472a834901e2066c6c241618722046416b8735130a3a840338d83079a162c0b086f71e820d24785880725d621840bb85df0c1e186c79c8e550a4e0834078832482ef12bc2558f1282c30b3c0f341198722046437b8993002904661f9839302ee05840f385cb02324d2a0f3d37500ad05dea13871900161a94442856d002904660bb82050eea1dbc3e6858b0e6e1c5439a871b095e172c8fc9359087a083c2078e211ada3b9c6fa83cb023105861c387370e6a1ce488889451cf103a61c386ad05a20fcc0fd80e905ae1c7438c86ad25921c543bb873907ce047c86c8385044607d2074c2d1079a1c6496487150e3a07cc2a081e70a2605841298ef905ae0f9c06d8eed1b0639e47508db11c5e03a46da41fb87e60e1c35682d10e324b243bb8e9f0482093c2a0816104a60c7410082d703eb1c5438e83e704de239c09341618e2a4a220aec2f7259222ea048c6b9016613ac243850e80af001c5db809100ae00542028229080e336c5218c0921fa0e6c413883302b90456099811482bb24cc867409187ea015e0038bb719da015c0488ae519ca0f040c288bf112233a4928847b0c5e001c384815d03f502465728ced00ae) (q (ReplayFast.packedGroup 6 0x3cc2031c0050eee1ce40a68878807700143bb876f0eea018c01d81bd006100ee00287770ede1dd439c814d007600c2049c03b00b1018e0318005012606cc0de83548127008c00287770ede1dd4029807b81b600c2031c023000a1ce40e480591be2047c02940598ede1dd43bb803080a7001401b87150e3a11049cb8302808706f46ed403b800a1ce40de81508047005400280370eee1dbc3ba87390c4e189408484cf0392054c16f804d00de4c6419a8f450a1e1f3c04f8a7b0061007e0438005800a076c002803726ed00160028023035e06ec20183f30312360c06a801f007600dc7668dc11b6e10f4051403b800a008c0e380398b063cc2011c01f01c2015c00280150ede02e2002c0371b060354011800505c61cdc39a8739050a39540cb8a7914161c2453440058046001401b801f1b063b3407080d701aa1cdc39c80970072375c0a8832305e100e639b87770ede1dd439c86eb1caa00c47508f4102a22274178919525d2047c18f80a71c163af4437819100b23bb42828f388047007c79580d50e321c5434280d7000a1bac01b801f1b063b3403180e101aa1cd401180e700f61eb43d99277104600e47528e7d0676099c10883cd01ee111c22a80ed1de203bc1d8914305a63cf470793bb0b063cd201cc0371d9a01ec3d792e30f5a031c01c8e5b00760794074403b9cb64d5401d81e51b2e03fc0f48e19022e010c74081950d160752021c35902b63a7410981d080771cdc39a873924e64d5c0c6887a807300dc766807b0f66208c3d680630e6e1cd439c833b007200ec0218d931b7e014c93993571eca21ea029c0ff012649dc06381e91c2a045c0298e5f06b213e40ad8e6f1cea084c28f40538e6a202c0e783cd1cce115407b4043867600dc766873504220f3407b844706de0c1c184804304a20052021c7370e6a1dd439c8413200e371407f84f9281500ee03d87af25c609da01cc07b0f5e4b8c3d6927704ee1ce40a881f30e6a364c1338211079a03dc22a80ee80471ddc3b787750e723a847a080390f5a48fc03d8db10076008c01840398676018c01c8f390a320ec445983291dda38bc10b823b1c1500e693b87770ede1dd41108d150a663bb401c8031007601ec3d9882300860f3440590911d79010e110833b0e6e1cd439c80f70826111c126836f00020c1c75e836304da35d43448e0a807300dc39b87150e3a1ddc3b787350eea1ce40a8889d05e207cc8ca811f0662334c1ac884501ed001607987350e722f7401b801f1b063b3407080d701aa1cdc3bb876f00720cec021844707de100c23283750812109440f839b24aa4bac6d7807b000a00ec01f9361077a1d14413883307b249a471a8dbb1c8a05440a082f0807300dc7668e951c72031407a803f0072014c7458d97031213fc61a8e910f6a14546bb40f580f61eb43d9928b10461c7c74392f10e6a1ce45ee8985079a0f846f6820903220afc0b68a7902d216c439f811b24490316223840300a601ec3d987b51046206c1ba80c50a85014e39b8739007600e401e8dc11b2e396c0a8805308760bc2079c037003e360c76680e101ae035439b87350e72010c22383ef0806115420480f3060e03d4743833d06ea207c92a923f00f600ec07440f58e6e1ce419d8375103e49549758daf247e01ec002803b01de36fc6e6836307a213946db40f3806e3b343bb876f0eea0ddc40f925525d648fc03d8005007603a401880ef8e7205440d281f31b161a246d140e98e72365c0118dc0808700dc06a804305c5039e39c803b007200f46df80a11b25010e06a8ea1006e007c6c18ecd01c2035c19d804306e2207c92a92eb186a25040c480e68087035c6c180e10e6e1ce4183836317ba0a143bb876f0eea010c9779341185e0fcc4518a65027600c2021c7350e722f7439b8d3d01d203bc97d80430f5a04c493b863326c103be01d803f1e1d03a639b87351a7a1ce45ee862d1d2604c444b8c3d10620fcc5ea83be81cf0f344c240e5827629da070cd83003e2f6a04bc09701ab007c79582d501aa0c1c3e880d9806e3b5c73c83091d79035616a80371b06035406c87d307be0f8c01b801f1d9a018c76b8e791dda382c01e833d042a0dec7a084f903ce3c7c25785150701036600f937501aa0b546c180370e321dd476b8e7901ca3d041ae925680eb1cdc39a873900ea330206acd83006e007c06a80d70cd21ddc3ba8f2b1e264dd407082d501b1039601e92fb0f6a206c46a40d5806e007c6c18ecd058e035c33487370e723cac7898f8126ea038428b86bb08f64c2c6f48e79007a4bec3d687af10d21fdc2538f1f09fe035475e901f032a228414a40e1a6ea135402b40d9866a39e427f803d25f63c7c0f192b281af00dc76b40d58d36097a04fc037060a367c6c983091b35007e00a8551003e03546c18e79013e3cc206acd8301a216b400f8057006e3b5c73c81a30a06035c0968db081a31cd430d80d10362177a068c7350fc6186c15b85d4814306ec011409f80ae00dc3bb87350eea130425d8ef51d8e140c19a8da7061e01dc0c48224812f00dc171407585162eb200fc07505aa1c5438c868509ee00dc39b8739012e07547898f1f1b063b5c7508f411db6147423680f30ce212b42578f9b0a06007c6d8830702d60ba204bc7190eea0cdc34e407582ca01d203cc5050c4a005203ac1ed00ad) (ReplayFast.packedGroup 6 0x36e00382c480cb2d540038b23003206144648855118a1e940018b8900ca0db422780f90de101960018019030a22fc41e88c910aa2d341ce80bf105224c409b83cd11220194384828f051224e45c480a902aa0c544088313118a1e9444f839501b6038407386ed031a14545c286910ea20b345c38eaf00c244ac34d913e81cf000c0c288bf10522d34498813712721c2414782891122019418a881106be2dac5c4883d0d7e3abc0e88dfc81c31bbc1cc86f081b724e41ce80bf06a61fac226813b047102fe215844d040e1042054c3650851019631885870ca9000e06d8065169a03840328003000e20a44488b2312622e1c2c3925080cb001c00a80e126da000c5ec86b10aae36940944003802a00642ab85f70006194402f80be8007157435380650b86039c7a280a9000617ec06540a9a2aa02a49f84003a36e000a073d1b70aba1e0c120824f052d0196353855d0eca0194088927081c322fc0c2801881b70bb406cc0071541000e442800281af24440ec807d094a178c74240d5a6f6032a068c185007503360fb882e818f402c973863f00cd022630182e304c20222062c42125d1017602e861f0d7219ba05cc0cb0ece01d2013d16f1a0d00060008026814f00040ba40a380022692050c001048d027e0008490812f000415e40938002338a044c00104f1021e00081f8810b00041544081800223da03dc001276501e6000931a80eb00047d2407180023b4a033c001024501960008e5280c7000445c40598002475a029c0f710f22a8449888311192061458940518e8e0f6a027cc9317be35045c589151a99011e09d870b1335010e152803b808600dc01d80150002002c20d86b502fe032a021c5cd006d00ee01b85cd161e001c01b8fc500ae16ec55a8b0b0c6a34e45504037803200dc02b800719862f442dd800b0d163e4445f88bd119220a441e883310aa2fa4714804718661d041178c84806f00dc2018327007330cc6c38a68806f0fe41938bd0806317ec0ee867280572824498828504f9008e142801c803f001c1f8810c803b0454097400f8906015a002c00717a10006002800f0b5a1c543bb876f0eea1c6c00085a70b0601ea000c005003a021c0008f81001e1cd449582d91e8d007600785ad0002001439b87150e6a1c6c00e801f00a2056424a81b3046e3e042d382d904aa3d1c6a4401f80ae4d94007401d80ae003c78984b71e55003e00080370ede1dd437f800f1e62001416f8005099a12bc0008f41000a3c4c7808e7905b20aec750400f801e001403887770ede1dd439c8f31036a013478982df0056414c0688031040621e2007cf31001e000400280370ede1dd437f801d003e12bc00a8613000200dc7a08e0b1dae3cac7898e5500ca082419f88d501f6145c40d8340803f000401b800500ae3d047058ed71e563c4c19f851b00ca1bac07d84b11e021f5472a820906e50076084860f1b11003e78980011f020adc00282d91e8e341c70585931e71000600282df001e001400e80370ede1dd42678707099a072400080230e321c5439a87391ed6007c0d080d909f2142200fc00f000a007426780010e6a072426680230e724a7c9ab401d807200060008f31002a000400e8005001e133c266877500b21ce406d8151003e07cc288401f8ede014c313401d800a072402140018b5a003c00280370eee1cd43ba8739003a007c19a805902a20f0c042803b148a2d94120809f0fbe0004a11403b801e00143bb8739010a0b646f8811f005e05448ca83c31bd6013c3ba8037066a16b438a871d0e6a03349ac850500020f9c04f8985075627e200fc7350046007453c80050eee1dbc3ba87390062028406d8e550326382a00ec01f001f00143bb876f0eea00ec0de8031007600140338775006e1ddc031833505b203f40a78307036607240c4801d0ede160c7278ed11c0a3a6400780791dcd019e16f800480c7001401d81bd0392007402b80230e6e1cd4031806716fe120c01c876f1ba223ec00a4067803a001401d81bd0eee018c94881fd08060fcc011803700ce36fc6e48dbb00ea0c242248dc51d4e3732033c01d000a00ec0de877700c64a440fe840307e607240118e7900ea160c01b8ed1012e0c247538eb680c7001401d81bd0392007401187770406018c03380810b0639ca040c777000a00ec0de801d0406008c58180630e6a1ce41458a9e80cf00dc6df8dc9061e401a031c735151100ee00e8023000a1ddc39a8739029a4d5c049401d8046001401b87770e6a1dd439c810503860b7c0dc8089009a0074028833500b2068404f835905fe1a6c2874023800a00dc3bb876f0eea1ce401181c305be018c0dc804d066a36c476b8e7900620c3c01d4063800a008c0e1808105b2018c01b87190e2a1dbc3ba8f3901461c1c0538f3100ce3bb4342896703aa1f5404740a78ede16b431083a88147001438a871b038a3cc42d0898880cf086400282df006e0b647988ed71cf23a843ea84cf067a019c1338f011e563c4c02580fb0a320f74234832f249a0d6c8a18f0b0226382c1e681ac80c700dc3bb8775000a008c16f81050442000419681c300c603642df8a0280c73cc40118613002900ee501813b1645008e3bb8739004600ec099806310f207f402981270b3e00e2031c01f00c5025e01b8ee71da2112472740638076160c00280630392)))) (q (q (ReplayFast.packedGroup 6 0x2ae00c8007080a1e1c052841b05f601141d5822d1002013e70f804e8153003c0014019880a0062052c405005502860038016813f020404640578962015a04ec4b500ad025e25c8056812712fc02b40918b7a015a047c49f00ad02362f580ca811717b4065408389ce032a03fc1d9019501f627980ca80ef15d406540738ade032a036c767019501ae228805680d3128444d406585163d5c767847b105a1dac1f2809b02960c5a031c7470289000e0018d40809f000c027405f800629e2029c0031a91012e00192c0808f000c956404380063142020c003175900ee0018b528073000c66840378006353a01ac003192500ce0018c40805b000c5a5402b80062c4a012c0031a9900661be838f0031007e0018b8a8033000c003801901962c4c20d807d04a215bc2bb90d901ae176a00cc003000e032c589841b00fa100c12893090aee178c86c401780062f7a009c5e90195003691b80ca8017108435c80b328824a7c2b983870ced000e009801710ce015c00685c1054a034445f887710520324183800b000604ec02383bb073e1c441d08589009611f414a87f5124a0d4a006c013002e032400689ea802f00340018a69001a002c0018ef3027621d4642400d802600341f98016801b0fcc009801f006e00540a383390019004e00a80250016004c016828500324bbc5f64019804a004c01682850016282441888c9004a0bcc3ae863d0b760062009c0250012002c0c288bf1052004c648893107e60392009c3ef0056061445e882b117e227c41480250012002c6298b55141224c456d828502763c847e28a39019615fc2c18cc7027e35fc81c8ccd0bde004a015c02b12ea00cc5a6402b830a232442a88c50f4a212c45f883d10520094005839d141224c405f80a9050a04ec09e8f211f8a015c2dd802b0b0e15fc01a840d213646ec07c851b074e022c03484c6806b2e140208b86805700940c288bf1052002c498813b00560fcc5014033879a061446288c90f4a215484d91bb081a3fbc1a58242805b3c8401d4025804a000c0168fc3006e005400f800b170200e46198cc3232e1d048278d3e805b000c012800b080600e2012c3f30006002c012813b14d100960c288bf001620a449880031909007e0018b048017002c06c401790ce010a005c007003e2f7401280c91646005400582ef175e00ac00b903b049100ae31f8185118a032c3d2929d2135005e00380c916462e5c8de88c910aa4b2c7f7400b802a001c00f8bdd004a002c2df81a707e60a7a005c00717b20324591875d117e231444f87a501961ad43b380931746002c5d78d7f21364fac5eb4013a46e483c06486a90c7e0bbc3c2801300da00cc14e9019055600ec157806b002e043c15a84ef06321c8c2f588cf07ce0fcc09340258006001200fc003002a0024002401b8c8a0d9c06780df05ee029200cd42d00ad00362a88025001a01fc94f400d849601cc1c54003800600640c288bf112200d492980568007007c00c8709030a22fc448801b076e232442a88c50f4a20f44148003001a00ac49883f313c900ae0018019030a22fc4488829107a23143d288c910aa007c00d870915860036015800c8037007c08e801907e6006a010c6b90a1a0bf4284401b806a1944010801b005a077c02f402d803e0edc00c8185117e20a455d88791261006e00180650d720b440168021002a156401a801f00321d540e5801b00a60bdc31b806300ee020627780ca80c71d9435c8e5d02fa17fc19a8063260e47b40588097014101de3aa8003003200d40328021002a007c016801b076e14dc0a88057030a231442583070b5e176c0408dcf08f60564264903d20fa0b8c1f1818f00ed020601a8057009a140c716405380ae0cac058804d016a140c3f7401b80061ae42a483b70eaa0de400d831b1ac213bc0298aba8037000c35c85490eca0164001837903961ae416880cb09de006ca198e6b1c6e17ac77f91db0e620f1a010c0030d720194168802d003e00640c288bf107a20a43aa8421016600ac00081990f12008404e86370c2a0c646374035806a0fcc00c4073816610840ff86b90aa2371c012850d01824fbc34d9418801b0a14a208387070632340068c4c806b007c00c8185117e20f44148003010200ac5138421076e465444f889102761c2c11980cb191e02bc04884ef00e600d2040c0810032061445f8829003e24c45634081933a007a039c2f9273d007e0038019030a22fc448801f05360a1444f8bd9000618bc928847b0f862a82032c08d0005016e0408014803f001c00f8aa080630f54475401b80361ae427788ed006204ac0558082803f000c3b2801f00420a8404380148043000c00c81cb030a23143d288bf11221ba4001876500ea02cc21086b90eaa0b443c48065050a5104010819906c21bbc37886bb0a6e02dc11b92470a82080c0ff805b0241019605984210d72195c32d862b08f6057494f80210a1e023c2a0863705460a340eb81fe803f001c00c8185117e224400186b90ca210641c1814f01b25104142801f0535011620d809e800700b400380db00ca000c00c83cd030a4d0445f88c511922f74448881310b21e9442a91bb21363fbc206820b01f20d2c28d93411746251c192832f06420d0497592e3102e206c29e80450d9a1cf431680731d2612c41f68678808b494417580451c01) (q (ReplayFast.packedGroup 6 0x305201cc01d187d00d6013801d0071009e1cd8027006a00cc03e81630e8e159c2d98fc90fb620d4440819d033e433c02885990b36083407883470a460d0441285f2804f484c413804d0b66024400a8579004a02fc013935b0e4250b46804057a42620bc3ee8163033a08d41cd88271066433c216816700a21d1c415883104e21c4c06e859b0a4619b4188404da42620a4427882f10c60f3403680150136009402685890ace2bc4685807516ce0da406b844a809b0054909847b0afa015c054800f00ba0054012809b1a163404026866706d2319c14283d280bb20bc3ee88271056058c3a3859b013a067a02bc015004a026c9098827079a0624160809f010a1c844328015004a341c765935b1a01013668081ef16cd01062bf857d05660eea019c0250029005e41a8837105220f442883c880131354004400381de071c0428007002e01cc07380bf02a2000c3ea803190f200ae83d801f9ede025c83b4003810a03bc0e3801700e602fc073801d0cd203dc00482d905c20b7c40280030055005e07780150c36005c94f801e805744bc819911b02924572014d16b22f2024c7f0401f802a0074010801f002e03bc30d8085017e03d40e380eb001200a402682e105be00ac064917900ae45c2015c021203e03048b5401f81de0054309802b049e090400f402b812a0264046401f8c8a021449d867e802f0054127824101de186c04280bf01ea00cc59e801f002e24ec030401fa71601d4059805d04e9005e00e80ef0066007c0728016803f021400a80f5017e03bc0e38007213e186c309801d003e03e404182010a1a038c165876d00f21a14396825a803f021400a80bf01ea187c9c580ef0faa0904916801f04be0bfc1a68088803f07ac042801501ea02fc30f8241245a016c077861b167a1f5412781c7003a02840158231003e0b5c01880a70d05007e003938b2616427c0e6801d000e007c05d80c1008211344278829017a2c8a041c085002a03d405f938b003a03bc30d8b3d0a82001c30f81c7213e0ed407c80b10eda020c05140f98ef2469a058c0b10402039627f80e481ef071c026800881eb1ad407040bd82760a9a00fc0211416030c51387bd255200ea00bc0ff003e02f2004c009002d0316787828b02760b22005c0b30282031400540cb8456032a079d2cb00a503be042809f01db026c00a40eb810a41fa00bc017231d01ee84f83c500f5032600780c88007000c91440e980063332000c1f10001039e00182e681cb000c1d740e1a7c2000206fc2930001036e141800081b3000c23540d780061b42068c00315b5033e1a180008197060400040c980063f0a061c0031f4103060018fac817f459c00040b7a2ca000205ad16f000102c66c08000815f1f5c00040ada4320002055c003084502a62e78000814b174c00040a18b8a000204fd20b0001026e3bf800081171d7c00040878e9a0002042c749000102060018bfa80ff000c479407d80063292039c00304b901c60018a2e80cf000c519405f800628e202cc0031755014e0018bae809f000c518404b800632ea023c003164d01160018b8c8087000c5fb404180062d5201dc00313e100e60018c00806f000c663403580062602019c7610001009e0008229004d00c60018480805f101c000402b80021dfc9dd891b0c4d00961148000802700041fa8407036e4eec0094021800610f200fc50700e100761fa800080370e741cd8bec80330a04534400980123fac02b8ff2802f467c04e8ffa8013024c04b91868007006400a4001802a00640158007002e0074001863f00021aac04080ac8007000400180590002000c01a839d003a1aac0198a091fe2209c02988a70ea2191416680811ad6087404282e5005e01cc4688be5039a109404f86f907e6424a000c01d00121aac1688765000e00d40198017019200041ce80030f12007c1428a091fe2209c02988a70ea2191412c801b0a8210ec74f81cd00ce37f41728030803f02cc06484210d56066404092670256154403f8020803b001c01a8025003e005c064839d00064904142801d0071007e0128007006a00dc00f82eb002e0e7401d8039009e034a01dc02500a635fc44f88ad018600e201bc009006d00ce0048037014200d401d8033009600e400f93871fa20b9402380030102317201dc039009600d420e80a0805b0b9432280d48013005400380170012000c3c18045007620b442480430056017c2ab802d05160eb47708040808700ac03680870012000c3c1801f0aae0ccc1d68041804a26e4029403b8012000c01d8a0900560a2c02f801e807700ec0048003008a00ac02f802d051601041dc88971cfd010640c88550012000c1458ecf027604f40a580ea8077001c0208043073a011400a80090f06000c015806d010e155c01d828b141239b44168025109226e41d68052808b0284015804500ef005402fc06d010d011603b801f00aa000c00a800f08f601142ae805f02763b3c41683e500fa0d8418b809b224101f63c1872880ef11ec142866700060166145801e808b11ec004813501510086040809f0eca011402c802080df040c9cc404f850a0a2c7e280028033100c00c404580ee01f404540138616004a00cc0a50f0e011400c80ab1d0a0fbc20d8251015e001c20287870162095c2a8806f0306013a058c0ab27bd02be20282fb0055) (ReplayFast.packedGroup 5 0x2441cd801e804700140118027004200640148005005a18b42b3802f12d60a64501402d8382033c0178a50805300140e080cf004e00843a2801d003200b487e88271066035c0e080cf00fa0e6c00e802f07b233e44c580df1f1e1a9c63380691a11009e0108005038200340178019004e033c0148a691a0200b609d87450736159c0b18fc90fb620d4440819f033a433c02885990b3603c4251836b24aa4fcc01e803f019a0ef2014ca690b663402013c0290122009a014c00d005e29a2013c0190042003401380331a01009e3a2839b0ace058c0478fc90249008600e800d004230ca011c5ad03820c0400a4021800a008435880df00290086007802f00320314002801d002a292459d401fa1fa42ac00780410b11006600a802f0032054400280130aae263c1708030803300bc505801d000a01540e08013236e1ac44c985570602263c3e6808b05c203cc0108769005201e49ee827b0021004e00a8005038202a41804011804a00240e986270c3e01ec8498286801b0154002c02f000e00140088013002a026c00681ef1416280c1b4801d142a006414285cd14e63d3c513401987a6289a009c00500bd004600a800d000a001c5058025002629a452880110ace289c501839d06d20064145817114de034c0168a72802701c4513839d002200ec9ed804f016a003c0624011860e036a006ca77000b001c002813b001a0074079400d802200540128189001a0f340118163079a00848564011802a00945df400d803a2e5a002c015000e0034002809b01722a82002c005001a001c5d0800d000a001c58f801d037e00440198bba80230e8c02c856700de062c03182e517b218ac06a4005800e00340028015004a00442d98bbe802302fc04380a9004a41f498690c9172e058c5df4005803a004c06c8e9b000e00440068005001a062400780f322d6427c8364013802200340028091001a001c00e80110312009c84f906520fa00540098025003e412a013c00f001a41cc8b18033000e007498690b7003f007c1b482b0803f001c00e804502c601f2008c007002200541e780be8023062400e800d004e00d400a802516462efc5cb836902c600e45ec85cd0022007c16d907b261a429201cc3691e9e2e8a00fc5370eca359c2e682df00d6007c0458deb018d00466b386a90c7e03840084035801a014a013c00d0541008e04d8013058100360198027007200d40138015013600740068ab500da01d459d836912fa2fb2006c027006a005402685b3003a2ad411889610ace062405b802318661ad413480e1003630e47e4800d0e86023c1134023801e03140af8bed00462cea026c027003a))) (q (ReplayFast.packedGroup 3 0x1d2004c005002a00240768557003e0c044c780a505c221ec0a8802a8013000c05780150aae00944c780a51e8a0b840a8800903a6187c02d80cb050e09fc18380aa801703440118003000a00040028021003200bc00e800b005204ec01380470102019400a4029803200ec0338a2700fe030c17580490559002e076802f14924da40054027873643f4418803300fa159c3a387130c5e03a2011c01f006d0086010802f00e100860028015003e012c0428021015e006409d800301423d1403e85ef0ace037400e8042804316b4056401f804e008c0108019003e009c01180190042003c1488005005e09fc00a401f8276) (q (ReplayFast.packedGroup 2 0x29a2000c005001201dc00f8005015e16b4000800f0032002c00a80a5004a007400b8a0316762d9c09d856700ad005e00d828b1cda323c5398c3b1a12109c00b90ce803f007401780090032007c69b8c3914de003c87e8091027620b4417884910c601b42c4870d004219641458b84802303b4008402181da) (ReplayFast.packedGroup 0 0x98007001a0054000801f000a02bc0018085014a155c4c782e10022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38396 : (runProg 6 (evenMask 217) (s38396,get4 s38396 0) p38396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h63 h64 h84 h92 h93 h99 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s38396 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,Z6880,(R u1 Z4 1)⟩,⟨(R Z703 u110 110),Z4782,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5442 u63 63) u127 127),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2438,Z6212,Z2438,Z2438⟩⟩,⟨⟨(R u84 Z183 84),Z3718,(R (R Z7172 u52 52) u116 116),(R u84 Z183 84)⟩,⟨(R u65 Z856 65),(R Z4928 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u42 Z1720 42),(R Z5573 u93 93),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R Z2661 u116 116),Z6402,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4030,(R Z7471 u99 99),(R u71 Z363 71)⟩,⟨(R Z1073 u93 93),(R Z5043 u14 14),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u102 Z1962 102),(R (R Z5806 u63 63) u127 127),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2927 u116 116),(R (R Z6622 u52 52) u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z541,(R (R Z4465 u63 63) u127 127),Z7795,Z541⟩,⟨Z1217,(R (R Z5302 u63 63) u127 127),Z1217,Z1217⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6020,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u126 Z3303 126),Z6759,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3548,Z6959,(R u65 Z24 65)⟩,⟨(R u71 Z740 71),(R Z4821 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1546 126),(R Z5489 u48 48),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2501 u110 110),Z6258,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R Z270 u38 38),Z3805,(R Z7231 u99 99),(R Z270 u38 38)⟩,⟨(R u84 Z901 84),(R (R (R Z4951 u14 14) u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1779,Z5621,Z1779,Z1779⟩,⟨Z2769,(R (R Z6442 u52 52) u116 116),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z418 65),(R Z4114 u14 14),(R Z7547 u99 99),(R u65 Z418 65)⟩,⟨Z1110,Z5206,Z1110,Z1110⟩,⟨(R u7 Z1993 7),(R (R (R Z5836 u45 45) u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R (R Z6668 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z571 u28 28),Z4603,(R Z7827 u99 99),(R Z571 u28 28)⟩,⟨(R u57 Z1245 57),(R Z5337 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2236 u99 99),Z6060,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3328,(R (R Z6791 u52 52) u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3594,Z7038,(R u1 Z40 1)⟩,⟨Z788,Z4847,Z788,Z788⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5508 u63 63) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u121 Z2541 121),Z6314,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3860,(R Z7277 u99 99),(R u7 Z314 7)⟩,⟨(R Z941 u20 20),(R (R Z4974 u14 14) u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1833,Z5641,Z1833,Z1833⟩,⟨Z2829,Z6492,Z2829,Z2829⟩⟩,⟨⟨Z467,Z4306,Z7624,Z467⟩,⟨(R u7 Z1141 7),(R Z5226 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2054 u38 38) u48 48),(R (R Z5862 u63 63) u127 127),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u57 Z3022 57),(R (R Z6710 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u92 Z588 92),Z4688,(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R u92 Z1315 92),(R (R Z5390 u45 45) u48 48),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2262,Z6118,Z2262,Z2262⟩,⟨Z3382,Z6815,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3651,Z7107,Z88⟩,⟨Z809,Z4889,Z809,Z809⟩,⟨(R u92 Z1651 92),(R Z5554 u93 93),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R Z2608 u116 116),Z6356,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z3971 u63 63) u127 127),Z7420,(R u71 Z331 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4999 u14 14),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R Z1894 u38 38),(R Z5691 u48 48),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2874,(R Z6576 u99 99),Z2874,Z2874⟩⟩,⟨⟨Z500,(R (R Z4368 u63 63) u127 127),Z7708,Z500⟩,⟨Z1182,Z5281,Z1182,Z1182⟩,⟨Z2075,Z5976,Z2075,Z2075⟩,⟨(R u92 Z3116 92),Z6733,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4745 u14 14),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u92 Z1373 92),(R Z5418 u93 93),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2332,Z6166,Z2332,Z2332⟩,⟨Z3441,(R (R Z6854 u52 52) u116 116),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3517,Z6903,(R u1 Z11 1)⟩,⟨(R u7 Z710 7),Z4795,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u92 Z1443 92),(R (R Z5453 u63 63) u127 127),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R Z2451 u127 127),Z6224,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z189,Z3756,(R Z7195 u99 99),Z189⟩,⟨Z873,(R Z4935 u14 14),Z873,Z873⟩,⟨Z1741,(R Z5578 u93 93),Z1741,Z1741⟩,⟨(R Z2665 u99 99),Z6416,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z367 71),Z4042,Z7483,(R u71 Z367 71)⟩,⟨Z1077,(R Z5048 u14 14),Z1077,Z1077⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z5813 u63 63) u127 127),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u57 Z2939 57),(R Z6636 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z546,Z4490,Z7804,Z546⟩,⟨Z1222,(R (R Z5311 u63 63) u127 127),Z1222,Z1222⟩,⟨(R (R u42 Z2160 42) u58 58),Z6032,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R Z3315 u127 127),Z6763,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3564,Z6978,(R u65 Z28 65)⟩,⟨(R u71 Z748 71),Z4826,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1555,(R (R (R Z5493 u48 48) u63 63) u127 127),Z1555,Z1555⟩,⟨(R Z2506 u110 110),Z6272,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u102 Z288 102),Z3823,(R Z7258 u99 99),(R u102 Z288 102)⟩,⟨(R u84 Z905 84),(R Z4957 u14 14),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1789,(R Z5629 u45 45),Z1789,Z1789⟩,⟨(R u126 Z2803 126),Z6450,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4200 u93 93),(R (R Z7562 u52 52) u116 116),(R u65 Z427 65)⟩,⟨Z1118,Z5210,Z1118,Z1118⟩,⟨(R u71 Z2007 71),(R Z5847 u48 48),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2959 121),Z6680,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u92 Z575 92),(R Z4636 u45 45),(R (R Z7835 u52 52) u116 116),(R u92 Z575 92)⟩,⟨(R u57 Z1254 57),Z5346,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2240 u99 99),(R Z6076 u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3339,(R Z6799 u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3611,Z7050,(R u1 Z44 1)⟩,⟨Z796,Z4871,Z796,Z796⟩,⟨Z1614,(R Z5515 u93 93),Z1614,Z1614⟩,⟨(R u121 Z2548 121),(R Z6324 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3864,(R (R Z7288 u52 52) u116 116),(R u71 Z318 71)⟩,⟨(R u84 Z948 84),(R Z4979 u14 14),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1844 u52 52),Z5647,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2838,(R Z6508 u99 99),Z2838,Z2838⟩⟩,⟨⟨Z478,(R (R Z4310 u63 63) u127 127),Z7634,Z478⟩,⟨(R u7 Z1148 7),(R Z5232 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z2058 102),(R (R Z5868 u63 63) u127 127),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z3046 121),Z6716,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u92 Z592 92),(R (R Z4707 u63 63) u127 127),(R u92 Z592 92),(R u92 Z592 92)⟩,⟨(R u92 Z1328 92),(R Z5398 u48 48),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2276,Z6126,Z2276,Z2276⟩,⟨Z3388,Z6823,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3666,Z7140,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z817 1),(R (R Z4893 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),(R (R (R Z5559 u45 45) u48 48) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6368,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z335 7),Z3983,(R (R Z7442 u52 52) u116 116),(R u7 Z335 7)⟩,⟨Z1027,(R (R Z5022 u14 14) u48 48),Z1027,Z1027⟩,⟨(R u102 Z1900 102),(R (R Z5704 u63 63) u127 127),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2878,Z6588,Z2878,Z2878⟩⟩,⟨⟨Z514,(R (R Z4391 u45 45) u93 93),(R (R Z7728 u52 52) u116 116),Z514⟩,⟨Z1197,(R (R Z5285 u45 45) u48 48),Z1197,Z1197⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5986,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u126 Z3195 126),Z6743,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z680,(R Z4749 u14 14),Z680,Z680⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5425 u93 93),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R Z2344 u110 110),Z6176,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3447,Z6860,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3524,(R (R Z6915 u52 52) u116 116),(R u1 Z16 1)⟩,⟨(R u7 Z719 7),(R Z4806 u48 48),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5478,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2486,Z6232,Z2486,Z2486⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3776,Z7203,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z885 u20 20),(R Z4939 u14 14),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1754,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1754,Z1754⟩,⟨(R (R Z2740 u54 54) u61 61),Z6426,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z386,(R Z4060 u14 14),Z7508,Z386⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5055 u14 14) u63 63) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R (R (R Z5822 u45 45) u48 48) u63 63) u127 127),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u57 Z2947 57),(R Z6644 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z551,(R (R Z4509 u63 63) u127 127),Z7812,Z551⟩,⟨(R u84 Z1226 84),(R Z5320 u48 48),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2198,Z6044,Z2198,Z2198⟩,⟨Z3320,(R (R Z6777 u52 52) u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R (R Z6990 u52 52) u116 116),(R u65 Z32 65)⟩,⟨Z758,Z4833,Z758,Z758⟩,⟨Z1564,Z5497,Z1564,Z1564⟩,⟨(R u57 Z2515 57),(R (R Z6288 u52 52) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u102 Z292 102),Z3829,Z7267,(R u102 Z292 102)⟩,⟨Z910,(R Z4962 u14 14),Z910,Z910⟩,⟨Z1819,(R Z5633 u48 48),Z1819,Z1819⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6468 u99 99),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z436,Z4240,Z7607,Z436⟩,⟨Z1126,Z5216,Z1126,Z1126⟩,⟨(R u71 Z2019 71),(R (R (R Z5852 u48 48) u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),(R (R Z6694 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z579,(R (R (R Z4648 u45 45) u63 63) u127 127),(R (R Z7849 u52 52) u116 116),Z579⟩,⟨(R u121 Z1276 121),(R Z5355 u45 45),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u42 Z2245 42),(R (R Z6094 u52 52) u116 116),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3353,(R (R Z6804 u52 52) u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,Z7078,(R u65 Z65 65)⟩,⟨Z800,(R (R Z4875 u63 63) u127 127),Z800,Z800⟩,⟨(R u92 Z1633 92),(R Z5519 u93 93),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2560,Z6336,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z322 71),Z3881,(R (R (R Z7381 u52 52) u99 99) u116 116),(R u71 Z322 71)⟩,⟨Z969,(R Z4985 u14 14),Z969,Z969⟩,⟨(R (R Z1865 u99 99) u116 116),(R (R Z5652 u63 63) u127 127),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨Z2854,Z6518,Z2854,Z2854⟩⟩,⟨⟨(R Z489 u106 106),(R Z4342 u48 48),(R (R Z7658 u52 52) u116 116),(R Z489 u106 106)⟩,⟨(R u71 Z1163 71),Z5242,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z2067 102),Z5956,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z3059 121),Z6720,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z4722,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1358,(R (R Z5407 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2286,Z6138,Z2286,Z2286⟩,⟨Z3424,Z6833,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z141,Z3691,(R Z7145 u99 99),Z141⟩,⟨(R u1 Z827 1),Z4898,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5565 u45 45) u63 63) u93 93) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z6380,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z339 7),(R Z3995 u93 93),Z7460,(R u7 Z339 7)⟩,⟨Z1046,(R (R (R Z5028 u14 14) u63 63) u127 127),Z1046,Z1046⟩,⟨Z1911,(R Z5796 u48 48),Z1911,Z1911⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6598,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z520,(R Z4415 u93 93),(R (R (R Z7780 u52 52) u99 99) u116 116),Z520⟩,⟨(R Z1205 u20 20),(R Z5292 u48 48),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2123 121),Z5998,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3201 126),Z6749,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z686,Z4771,Z686,Z686⟩,⟨(R u92 Z1426 92),Z5434,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R (R Z2423 u45 45) u48 48),Z6188,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3472,(R Z6866 u99 99),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3534,(R (R Z6944 u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R u7 Z725 7),(R Z4814 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1541 126),(R Z5482 u45 45),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2497,Z6242,Z2497,Z2497⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3784,(R (R Z7213 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z891 84),(R Z4947 u14 14),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1768,(R (R Z5597 u63 63) u127 127),Z1768,Z1768⟩,⟨Z2758,Z6434,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z398 1),(R Z4074 u14 14),(R (R Z7520 u52 52) u116 116),(R u1 Z398 1)⟩,⟨Z1103,Z5199,Z1103,Z1103⟩,⟨(R u7 Z1986 7),(R (R (R Z5831 u45 45) u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z6656,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z561,(R Z4594 u48 48),(R Z7819 u99 99),Z561⟩,⟨Z1235,(R Z5327 u93 93),Z1235,Z1235⟩,⟨Z2212,Z6052,Z2212,Z2212⟩,⟨Z3324,Z6787,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,(R Z7018 u99 99),(R u1 Z36 1)⟩,⟨(R (R Z780 u14 14) u48 48),(R (R Z4837 u63 63) u127 127),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R Z1579 u63 63),(R (R Z5502 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2524 57),Z6298,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3841,(R Z7273 u99 99),(R u7 Z304 7)⟩,⟨Z932,(R (R Z4970 u14 14) u93 93),Z932,Z932⟩,⟨Z1825,(R (R (R Z5637 u48 48) u63 63) u127 127),Z1825,Z1825⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6480,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u42 Z455 42),(R (R Z4249 u63 63) u127 127),(R Z7614 u99 99),(R u42 Z455 42)⟩,⟨(R u7 Z1132 7),Z5220,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2036,Z5857,Z2036,Z2036⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6702 u52 52) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z583,Z4682,Z583,Z583⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5383 u48 48),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2252,Z6104,Z2252,Z2252⟩,⟨Z3373,(R Z6811 u99 99),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,Z7084,(R u65 Z69 65)⟩,⟨Z805,(R Z4884 u48 48),Z805,Z805⟩,⟨(R u92 Z1644 92),(R Z5529 u93 93),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6348,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z327 71),Z3915,Z7407,(R u71 Z327 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4989 u14 14),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R (R Z1869 u99 99) u116 116),Z5678,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2863,(R (R Z6528 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨Z493,Z4362,(R (R Z7683 u52 52) u116 116),Z493⟩,⟨(R u71 Z1171 71),(R (R Z5257 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z2071 102),Z5964,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6727,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z629,(R Z4734 u14 14),Z629,Z629⟩,⟨(R Z1364 u28 28),(R (R Z5414 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2291 u106 106),Z6152,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3430,Z6848,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z163,Z3712,(R (R Z7161 u52 52) u116 116),Z163⟩,⟨(R u65 Z845 65),(R (R Z4903 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1706 u99 99),(R (R Z5569 u48 48) u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2637 u52 52),(R (R Z6394 u52 52) u116 116),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z343 7),Z4014,Z7465,(R u7 Z343 7)⟩,⟨Z1056,(R (R Z5036 u14 14) u48 48),Z1056,Z1056⟩,⟨(R u102 Z1953 102),(R (R (R Z5801 u48 48) u63 63) u127 127),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2920,Z6612,Z2920,Z2920⟩⟩,⟨⟨Z529,(R (R (R Z4419 u63 63) u93 93) u127 127),(R (R Z7789 u52 52) u116 116),Z529⟩,⟨(R u84 Z1209 84),(R (R (R Z5297 u48 48) u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u46 (R u42 Z2137 42) 46),Z6012,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R u126 Z3208 126),Z6753,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z695,(R Z4777 u48 48),Z695,Z695⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5438,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2429,Z6202,Z2429,Z2429⟩,⟨Z3491,Z6875,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R (R Z6881 u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R Z704 u110 110),(R (R Z4783 u63 63) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5447 u48 48),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2440,Z6216,Z2440,Z2440⟩⟩,⟨⟨(R u84 Z184 84),Z3750,Z7179,(R u84 Z184 84)⟩,⟨Z859,(R (R Z4930 u14 14) u48 48),Z859,Z859⟩,⟨(R u42 Z1726 42),(R Z5574 u93 93),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6404,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4032,(R (R (R Z7472 u52 52) u99 99) u116 116),(R u71 Z364 71)⟩,⟨(R Z1074 u93 93),(R Z5045 u14 14),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u102 Z1963 102),Z5807,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2928,(R (R Z6624 u52 52) u116 116),Z2928,Z2928⟩⟩,⟨⟨Z543,(R (R Z4466 u63 63) u127 127),(R (R Z7796 u52 52) u116 116),Z543⟩,⟨(R u84 Z1219 84),Z5303,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z6022 u52 52) u116 116),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u126 Z3304 126),Z6760,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3550,(R Z6964 u99 99),(R u65 Z25 65)⟩,⟨(R u71 Z742 71),(R Z4822 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1547 u93 93),(R Z5490 u48 48),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2502 u110 110),Z6260,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3806,(R Z7241 u99 99),(R (R Z272 u14 14) u38 38)⟩,⟨(R u84 Z902 84),(R (R Z4952 u14 14) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1782,Z5622,Z1782,Z1782⟩,⟨Z2770,(R (R Z6444 u52 52) u116 116),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z421 65),(R Z4115 u14 14),(R Z7549 u99 99),(R u65 Z421 65)⟩,⟨Z1113,(R (R Z5207 u63 63) u127 127),Z1113,Z1113⟩,⟨(R u7 Z1995 7),(R (R (R Z5837 u45 45) u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z6672,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z572 u28 28),Z4614,(R (R (R Z7828 u52 52) u99 99) u116 116),(R Z572 u28 28)⟩,⟨(R u57 Z1248 57),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2237 u99 99),Z6066,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3333,Z6794,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,Z7042,(R u1 Z41 1)⟩,⟨Z790,(R (R Z4848 u63 63) u127 127),Z790,Z790⟩,⟨(R Z1604 u127 127),(R Z5509 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2542 121),Z6316,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3861,Z7284,(R u7 Z315 7)⟩,⟨(R Z942 u20 20),(R (R Z4975 u14 14) u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1836,(R (R Z5642 u63 63) u127 127),Z1836,Z1836⟩,⟨Z2831,Z6500,Z2831,Z2831⟩⟩,⟨⟨Z469,Z4307,(R (R Z7625 u52 52) u116 116),Z469⟩,⟨(R u7 Z1143 7),(R (R Z5227 u45 45) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2055 u48 48),Z5863,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3032 57),(R (R Z6712 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u92 Z589 92),Z4695,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u92 Z1316 92),(R Z5394 u45 45),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2273,Z6120,Z2273,Z2273⟩,⟨Z3384,(R (R Z6816 u52 52) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3656,(R (R Z7116 u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z810,Z4890,Z810,Z810⟩,⟨Z1652,(R Z5555 u93 93),Z1652,Z1652⟩,⟨(R Z2610 u116 116),Z6358,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z3974 u14 14),(R (R Z7421 u52 52) u116 116),(R u71 Z332 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5000 u14 14),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1895 u38 38) u45 45),(R (R (R Z5692 u48 48) u63 63) u127 127),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R Z2875 u127 127),Z6580,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z503,(R Z4374 u93 93),(R (R Z7710 u52 52) u116 116),Z503⟩,⟨Z1184,Z5282,Z1184,Z1184⟩,⟨Z2076,Z5978,Z2076,Z2076⟩,⟨(R Z3118 u116 116),Z6739,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4746 u14 14),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u92 Z1375 92),(R Z5422 u93 93),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2334,Z6168,Z2334,Z2334⟩,⟨Z3443,Z6855,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3519,Z6905,(R u1 Z13 1)⟩,⟨(R u7 Z713 7),(R (R Z4798 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1458,(R Z5474 u48 48),Z1458,Z1458⟩,⟨(R Z2452 u127 127),(R (R Z6226 u52 52) u116 116),(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3757,Z7198,(R u7 (R u1 Z195 1) 7)⟩,⟨Z882,(R (R (R Z4936 u14 14) u63 63) u127 127),Z882,Z882⟩,⟨(R u102 Z1744 102),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2719,Z6418,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z368 71),Z4043,(R (R Z7484 u52 52) u116 116),(R u71 Z368 71)⟩,⟨Z1079,(R (R (R Z5050 u14 14) u63 63) u127 127),Z1079,Z1079⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z5815 u63 63) u127 127),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z2941 57),(R Z6638 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z547,Z4498,Z7808,Z547⟩,⟨Z1223,(R (R Z5312 u63 63) u127 127),Z1223,Z1223⟩,⟨Z2189,Z6034,Z2189,Z2189⟩,⟨Z3317,(R Z6772 u99 99),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3566,(R (R Z6980 u52 52) u116 116),(R u65 Z29 65)⟩,⟨(R u71 Z749 71),Z4829,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1556,Z5494,Z1556,Z1556⟩,⟨Z2507,Z6276,Z2507,Z2507⟩⟩,⟨⟨(R u102 Z289 102),Z3824,Z7262,(R u102 Z289 102)⟩,⟨(R u84 Z906 84),(R (R Z4959 u14 14) u48 48),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1790,(R Z5630 u45 45),Z1790,Z1790⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6452,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4206,(R (R Z7576 u52 52) u116 116),(R u65 Z428 65)⟩,⟨Z1123,Z5213,Z1123,Z1123⟩,⟨(R u71 Z2012 71),(R Z5848 u48 48),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2960 121),(R (R Z6682 u52 52) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z576,(R Z4643 u45 45),(R (R Z7838 u52 52) u116 116),Z576⟩,⟨Z1256,Z5349,Z1256,Z1256⟩,⟨(R Z2241 u99 99),Z6080,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3341,Z6800,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R (R Z7051 u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z797,Z4872,Z797,Z797⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5516 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z6328,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3866,(R (R Z7290 u52 52) u116 116),(R u71 Z319 71)⟩,⟨(R u84 Z950 84),(R Z4982 u14 14),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1857,Z5648,Z1857,Z1857⟩,⟨Z2848,Z6512,Z2848,Z2848⟩⟩,⟨⟨Z483,(R (R Z4311 u63 63) u127 127),Z7639,Z483⟩,⟨(R u7 Z1149 7),(R Z5233 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z2059 102),(R (R Z5870 u63 63) u127 127),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z3047 121),Z6717,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z594,Z4711,Z594,Z594⟩,⟨Z1339,(R Z5400 u48 48),Z1339,Z1339⟩,⟨Z2277,Z6128,Z2277,Z2277⟩,⟨Z3390,Z6825,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3670,Z7141,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z819 1),Z4894,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1666 1),(R (R Z5561 u45 45) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2626,Z6372,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z336 7),Z3986,Z7453,(R u7 Z336 7)⟩,⟨Z1032,(R Z5023 u14 14),Z1032,Z1032⟩,⟨(R u102 Z1902 102),(R (R Z5706 u63 63) u127 127),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2888,Z6592,Z2888,Z2888⟩⟩,⟨⟨Z515,(R (R Z4392 u45 45) u93 93),(R (R Z7774 u52 52) u116 116),Z515⟩,⟨Z1198,(R Z5288 u45 45),Z1198,Z1198⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5988,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u126 Z3197 126),Z6744,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z681,(R (R (R Z4750 u14 14) u63 63) u127 127),Z681,Z681⟩,⟨(R u92 Z1423 92),(R Z5428 u93 93),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R Z2345 u110 110),Z6180,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3469,(R (R Z6861 u52 52) u116 116),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3528,Z6935,(R u1 Z17 1)⟩,⟨(R u7 Z720 7),Z4811,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5479,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2487,Z6236,Z2487,Z2487⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3778,Z7204,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z886 u20 20),(R Z4940 u14 14),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u102 Z1757 102),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6428,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z387,(R Z4061 u14 14),(R (R Z7510 u52 52) u116 116),Z387⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5056 u14 14) u63 63) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1977,(R (R (R Z5827 u45 45) u63 63) u127 127),Z1977,Z1977⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z6646 u52 52) u99 99) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z553,(R (R Z4510 u63 63) u127 127),(R (R Z7813 u52 52) u116 116),Z553⟩,⟨(R u84 Z1227 84),Z5324,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2207,Z6046,Z2207,Z2207⟩,⟨Z3321,Z6779,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3572,(R (R Z7007 u52 52) u116 116),(R u65 Z33 65)⟩,⟨Z764,Z4834,Z764,Z764⟩,⟨Z1565,(R (R Z5498 u63 63) u127 127),Z1565,Z1565⟩,⟨(R u57 Z2516 57),Z6292,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u102 Z293 102),Z3830,Z7268,(R u102 Z293 102)⟩,⟨Z915,(R Z4963 u14 14),Z915,Z915⟩,⟨Z1820,(R Z5634 u48 48),Z1820,Z1820⟩,⟨(R u126 Z2813 126),Z6472,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z440,Z4246,Z7608,Z440⟩,⟨Z1127,Z5217,Z1127,Z1127⟩,⟨(R u71 Z2023 71),Z5853,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2964 121),(R (R Z6696 u52 52) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u92 Z580 92),(R Z4654 u48 48),(R (R Z7851 u52 52) u116 116),(R u92 Z580 92)⟩,⟨(R u121 Z1277 121),(R Z5356 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u42 Z2246 42),(R (R Z6096 u52 52) u116 116),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3357,Z6806,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,Z7079,(R u65 Z66 65)⟩,⟨Z802,(R Z4879 u45 45),Z802,Z802⟩,⟨(R u92 Z1637 92),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2570,Z6340,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z324 71),Z3895,(R (R Z7390 u52 52) u116 116),(R u71 Z324 71)⟩,⟨(R u84 Z997 84),(R Z4986 u14 14),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1866 u99 99),(R Z5673 u48 48),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2855,Z6520,Z2855,Z2855⟩⟩,⟨⟨(R Z490 u106 106),Z4350,Z7663,(R Z490 u106 106)⟩,⟨(R u71 Z1165 71),Z5245,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z2068 102),Z5958,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z3060 121),Z6723,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R (R Z4730 u63 63) u127 127),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨Z1361,Z5408,Z1361,Z1361⟩,⟨Z2287,(R Z6144 u99 99),Z2287,Z2287⟩,⟨Z3425,Z6834,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z156,Z3696,(R (R Z7150 u52 52) u116 116),Z156⟩,⟨(R u1 Z828 1),(R (R Z4900 u63 63) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1695 65),(R (R Z5566 u48 48) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2633,Z6386,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z340 7),Z3997,(R Z7461 u99 99),(R u7 Z340 7)⟩,⟨Z1049,(R (R (R Z5029 u14 14) u45 45) u48 48),Z1049,Z1049⟩,⟨Z1914,(R Z5798 u48 48),Z1914,Z1914⟩,⟨Z2912,Z6600,Z2912,Z2912⟩⟩,⟨⟨Z522,(R Z4416 u93 93),Z7783,Z522⟩,⟨Z1206,(R Z5293 u48 48),Z1206,Z1206⟩,⟨(R u121 Z2125 121),(R Z6002 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3203 126),Z6750,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z689,Z4772,Z689,Z689⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5435 u45 45),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R (R (R Z2425 u45 45) u48 48) u63 63),Z6192,(R (R (R Z2425 u45 45) u48 48) u63 63),(R (R (R Z2425 u45 45) u48 48) u63 63)⟩,⟨Z3475,(R (R (R Z6867 u52 52) u99 99) u116 116),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,Z6950,(R u65 Z21 65)⟩,⟨(R u71 Z733 71),(R (R Z4818 u45 45) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1542 126),(R Z5485 u45 45),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2498,Z6244,Z2498,Z2498⟩⟩,⟨⟨Z247,Z3789,Z7224,Z247⟩,⟨(R u84 Z892 84),(R Z4948 u14 14),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1770,(R Z5618 u48 48),Z1770,Z1770⟩,⟨Z2761,Z6436,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z401 1),(R Z4086 u14 14),(R (R Z7537 u52 52) u116 116),(R u1 Z401 1)⟩,⟨Z1104,(R Z5201 u48 48),Z1104,Z1104⟩,⟨(R u7 Z1987 7),(R Z5832 u45 45),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),Z6660,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z564,(R Z4595 u48 48),(R (R (R Z7821 u52 52) u99 99) u116 116),Z564⟩,⟨(R u57 Z1239 57),(R (R Z5332 u45 45) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2213,Z6054,Z2213,Z2213⟩,⟨Z3325,Z6788,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R (R (R Z7020 u52 52) u99 99) u116 116),(R u1 Z37 1)⟩,⟨(R Z783 u48 48),Z4840,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R Z1600 u93 93),(R (R Z5505 u63 63) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2525 57),Z6300,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z305 7),Z3854,(R Z7274 u99 99),(R u7 Z305 7)⟩,⟨Z935,(R (R (R Z4971 u14 14) u45 45) u93 93),Z935,Z935⟩,⟨Z1827,Z5638,Z1827,Z1827⟩,⟨Z2825,Z6484,Z2825,Z2825⟩⟩,⟨⟨(R u42 Z456 42),Z4254,(R Z7615 u99 99),(R u42 Z456 42)⟩,⟨(R u7 Z1135 7),(R (R Z5221 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2049,(R (R Z5859 u63 63) u127 127),Z2049,Z2049⟩,⟨Z3018,(R (R Z6704 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u92 Z584 92),Z4683,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5387,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u42 Z2256 42),Z6110,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3375,Z6812,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R Z7100 u99 99),(R u65 Z70 65)⟩,⟨Z806,(R Z4886 u48 48),Z806,Z806⟩,⟨Z1646,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1646,Z1646⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6350,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z328 71),Z3939,(R (R Z7409 u52 52) u116 116),(R u71 Z328 71)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R (R Z4990 u14 14) u63 63) u127 127),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R Z1870 u116 116),(R (R Z5679 u63 63) u127 127),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2864,Z6530,Z2864,Z2864⟩⟩,⟨⟨Z496,Z4363,Z7701,Z496⟩,⟨(R u71 Z1172 71),(R Z5278 u48 48),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u102 Z2072 102),Z5968,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6728,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z632,(R Z4736 u14 14),Z632,Z632⟩,⟨(R Z1365 u28 28),Z5415,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2292 u106 106),Z6154,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3433,(R Z6849 u99 99),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3713,(R (R Z7165 u52 52) u116 116),(R Z164 u20 20)⟩,⟨(R u65 Z847 65),(R Z4921 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,(R (R Z5570 u48 48) u93 93),Z1712,Z1712⟩,⟨Z2652,(R (R Z6396 u52 52) u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z344 7),(R Z4022 u48 48),(R (R Z7466 u52 52) u116 116),(R u7 Z344 7)⟩,⟨Z1062,(R (R Z5037 u14 14) u48 48),Z1062,Z1062⟩,⟨(R u102 Z1954 102),Z5802,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2924,Z6614,Z2924,Z2924⟩⟩,⟨⟨Z535,Z4436,Z7790,Z535⟩,⟨Z1210,Z5299,Z1210,Z1210⟩,⟨(R u42 Z2138 42),Z6014,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6755,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z700 u110 110),Z4778,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u92 Z1432 92),Z5439,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2431,(R Z6206 u99 99),Z2431,Z2431⟩,⟨Z3495,(R (R Z6876 u52 52) u116 116),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R (R Z6883 u52 52) u116 116),(R u1 Z6 1)⟩,⟨Z705,(R Z4785 u93 93),Z705,Z705⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5449,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R Z2448 u127 127),Z6218,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u84 Z186 84),Z3753,(R Z7181 u99 99),(R u84 Z186 84)⟩,⟨Z864,(R Z4931 u14 14),Z864,Z864⟩,⟨(R u42 Z1732 42),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6408,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4034,Z7480,(R u71 Z365 71)⟩,⟨(R Z1075 u93 93),(R (R (R Z5046 u14 14) u63 63) u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u102 Z1966 102),Z5809,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2929 u116 116),Z6628,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z544,(R (R Z4467 u63 63) u127 127),(R Z7800 u99 99),Z544⟩,⟨(R u84 Z1220 84),(R (R Z5306 u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u42 Z2151 42),(R (R Z6024 u52 52) u116 116),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u126 Z3305 126),Z6761,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3555,Z6968,(R u65 Z26 65)⟩,⟨(R u71 Z745 71),(R Z4823 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1553,(R Z5491 u48 48),Z1553,Z1553⟩,⟨(R Z2503 u110 110),Z6264,(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨(R u102 Z286 102),Z3809,Z7243,(R u102 Z286 102)⟩,⟨(R u84 Z903 84),(R Z4953 u14 14),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1787,(R (R Z5624 u63 63) u127 127),Z1787,Z1787⟩,⟨Z2771,Z6446,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4117 u14 14) u63 63) u127 127),(R (R (R Z7550 u52 52) u99 99) u116 116),(R u65 Z422 65)⟩,⟨Z1114,(R Z5208 u93 93),Z1114,Z1114⟩,⟨(R u7 Z1996 7),(R (R (R Z5842 u48 48) u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z6674,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z573,(R (R Z4618 u63 63) u127 127),(R (R (R Z7830 u52 52) u99 99) u116 116),Z573⟩,⟨(R u57 Z1250 57),Z5343,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2238,Z6068,Z2238,Z2238⟩,⟨Z3335,Z6795,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3609,(R Z7046 u99 99),(R u1 Z42 1)⟩,⟨Z791,(R Z4869 u48 48),Z791,Z791⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5513 u45 45) u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2544 121),Z6318,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3862,(R (R Z7285 u52 52) u116 116),(R u7 Z316 7)⟩,⟨(R u84 Z945 84),(R (R Z4976 u14 14) u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1839 u52 52),Z5643,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2832,Z6504,Z2832,Z2832⟩⟩,⟨⟨Z472,Z4308,Z7627,Z472⟩,⟨(R u7 Z1145 7),(R Z5230 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2056 u38 38) u48 48),(R (R Z5865 u63 63) u127 127),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u57 Z3033 57),Z6713,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z590,Z4702,Z590,Z590⟩,⟨(R u92 Z1317 92),(R (R (R Z5396 u45 45) u63 63) u127 127),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2274,Z6122,Z2274,Z2274⟩,⟨Z3385,Z6818,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3661,(R (R Z7126 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z811,Z4891,Z811,Z811⟩,⟨Z1656,(R Z5556 u93 93),Z1656,Z1656⟩,⟨Z2611,Z6360,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z333 71),(R Z3976 u14 14),(R (R Z7432 u52 52) u116 116),(R u71 Z333 71)⟩,⟨Z1023,(R (R (R Z5001 u14 14) u63 63) u127 127),Z1023,Z1023⟩,⟨(R Z1897 u45 45),(R (R Z5697 u63 63) u127 127),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R Z2876 u127 127),Z6584,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z509,(R Z4386 u93 93),(R Z7714 u99 99),Z509⟩,⟨Z1191,Z5283,Z1191,Z1191⟩,⟨Z2081,Z5980,Z2081,Z2081⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6740,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4747 u14 14),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1384,(R (R Z5423 u45 45) u93 93),Z1384,Z1384⟩,⟨Z2336,Z6172,Z2336,Z2336⟩,⟨Z3445,Z6857,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3521,Z6906,(R u1 Z14 1)⟩,⟨(R u7 Z714 7),Z4800,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1461,Z5475,Z1461,Z1461⟩,⟨(R Z2453 u127 127),(R (R Z6228 u52 52) u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3763,Z7199,(R u7 (R u1 Z205 1) 7)⟩,⟨Z883,(R Z4937 u14 14),Z883,Z883⟩,⟨(R u102 Z1750 102),(R Z5581 u93 93),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2732,Z6420,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4046 u63 63) u127 127),(R (R Z7488 u52 52) u116 116),(R u71 Z369 71)⟩,⟨Z1082,(R Z5051 u14 14),Z1082,Z1082⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z5819 u45 45) u48 48),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u57 Z2945 57),(R Z6640 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z548,Z4502,Z7809,Z548⟩,⟨Z1224,Z5314,Z1224,Z1224⟩,⟨Z2194,Z6036,Z2194,Z2194⟩,⟨Z3318,Z6773,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3568,Z6983,(R u65 Z30 65)⟩,⟨(R u71 Z751 71),(R Z4831 u48 48),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1558,Z5495,Z1558,Z1558⟩,⟨(R u57 Z2509 57),Z6284,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z290,Z3827,(R (R Z7263 u52 52) u116 116),Z290⟩,⟨Z908,(R Z4960 u14 14),Z908,Z908⟩,⟨Z1791,(R (R (R Z5631 u45 45) u63 63) u127 127),Z1791,Z1791⟩,⟨(R u126 Z2807 126),Z6460,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4232,Z7601,(R u65 Z430 65)⟩,⟨Z1124,(R Z5214 u45 45),Z1124,Z1124⟩,⟨(R u71 Z2013 71),(R (R (R Z5849 u48 48) u63 63) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),(R (R Z6684 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z577,(R (R (R Z4645 u45 45) u63 63) u127 127),(R (R Z7844 u52 52) u116 116),Z577⟩,⟨(R u121 Z1270 121),Z5350,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,Z6084,Z2242,Z2242⟩,⟨Z3351,Z6801,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,Z7069,(R u65 Z62 65)⟩,⟨Z798,Z4873,Z798,Z798⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5517 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),Z6332,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3868,(R (R Z7292 u52 52) u116 116),(R u71 Z320 71)⟩,⟨(R u84 Z952 84),(R (R Z4983 u14 14) u45 45),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1859,(R (R Z5649 u63 63) u127 127),Z1859,Z1859⟩,⟨(R Z2851 u63 63),Z6514,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z487,Z4322,(R (R Z7641 u52 52) u116 116),Z487⟩,⟨(R u71 Z1158 71),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2061,(R (R Z5871 u63 63) u127 127),Z2061,Z2061⟩,⟨(R u121 Z3048 121),Z6718,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,Z4715,Z599,Z599⟩,⟨Z1341,(R Z5401 u48 48),Z1341,Z1341⟩,⟨Z2278,Z6134,Z2278,Z2278⟩,⟨Z3413,(R (R Z6827 u52 52) u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3689,(R (R Z7143 u52 52) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z823 1),Z4896,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R (R Z5562 u45 45) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2629,(R Z6376 u99 99),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z337 7),Z3990,Z7456,(R u7 Z337 7)⟩,⟨Z1038,(R Z5024 u14 14),Z1038,Z1038⟩,⟨(R u102 Z1903 102),(R (R Z5707 u63 63) u127 127),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6594 u52 52) u116 116),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z518,(R Z4407 u93 93),Z7775,Z518⟩,⟨Z1202,(R Z5289 u45 45),Z1202,Z1202⟩,⟨(R u57 Z2097 57),Z5994,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3199 126),Z6745,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z683,Z4769,Z683,Z683⟩,⟨(R u92 Z1424 92),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R Z2346 u110 110),Z6182,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3470,(R Z6864 u99 99),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,Z6942,(R u1 Z18 1)⟩,⟨(R u7 Z722 7),(R (R Z4812 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5480 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2488,Z6238,Z2488,Z2488⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3780,(R Z7208 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z887 u20 20),(R (R Z4945 u14 14) u48 48),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1762 u106 106),Z5589,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6430,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4062 u14 14),Z7513,(R u1 Z389 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5193,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R Z5828 u45 45),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),(R (R (R Z6648 u52 52) u99 99) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z555,(R (R Z4511 u63 63) u127 127),(R (R Z7815 u52 52) u116 116),Z555⟩,⟨Z1228,Z5325,Z1228,Z1228⟩,⟨Z2209,Z6048,Z2209,Z2209⟩,⟨Z3322,Z6780,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,Z7011,(R u65 Z34 65)⟩,⟨Z775,Z4835,Z775,Z775⟩,⟨(R Z1577 u63 63),Z5499,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u57 Z2518 57),Z6294,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z294,Z3833,Z7269,Z294⟩,⟨Z917,(R (R (R Z4965 u14 14) u63 63) u127 127),Z917,Z917⟩,⟨Z1822,(R Z5635 u48 48),Z1822,Z1822⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6476,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u42 Z444 42),Z4247,(R (R Z7610 u52 52) u116 116),(R u42 Z444 42)⟩,⟨Z1128,Z5218,Z1128,Z1128⟩,⟨(R Z2024 u99 99),Z5854,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6698,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z581,(R Z4666 u48 48),Z581,Z581⟩,⟨(R Z1282 u93 93),Z5361,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2250,Z6100,Z2250,Z2250⟩,⟨Z3359,Z6807,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R (R Z7080 u52 52) u116 116),(R u65 Z67 65)⟩,⟨Z803,(R (R (R Z4882 u45 45) u63 63) u127 127),Z803,Z803⟩,⟨(R u92 Z1638 92),(R (R Z5524 u45 45) u93 93),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6342 u52 52) u116 116),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3899 u14 14),(R (R Z7393 u52 52) u116 116),(R u71 Z325 71)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4987 u14 14),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R (R Z1867 u99 99) u116 116),Z5674,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2857,Z6524,Z2857,Z2857⟩⟩,⟨⟨(R Z491 u106 106),Z4357,(R (R (R Z7671 u52 52) u99 99) u116 116),(R Z491 u106 106)⟩,⟨(R u71 Z1167 71),(R (R Z5246 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z2069 102),Z5960,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3071,(R Z6724 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4731 u63 63) u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1362 u28 28),Z5410,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2289 u106 106),Z6148,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3427,Z6835,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z159,Z3707,(R Z7154 u99 99),Z159⟩,⟨(R u65 Z840 65),Z4901,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R (R Z5567 u48 48) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u52 52),Z6390,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z341 7),Z3999,Z7463,(R u7 Z341 7)⟩,⟨Z1050,(R (R Z5034 u14 14) u45 45),Z1050,Z1050⟩,⟨Z1923,(R Z5799 u48 48),Z1923,Z1923⟩,⟨Z2913,(R Z6602 u99 99),Z2913,Z2913⟩⟩,⟨⟨Z523,(R (R (R Z4417 u63 63) u93 93) u127 127),(R (R Z7785 u52 52) u116 116),Z523⟩,⟨(R Z1207 u20 20),(R Z5295 u48 48),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2126 121),(R Z6004 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),Z6751,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z690,Z4775,Z690,Z690⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5436 u48 48),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R (R Z2427 u45 45) u63 63),Z6198,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3488,Z6871,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,Z6955,(R u65 Z22 65)⟩,⟨(R u71 Z736 71),(R (R Z4819 u48 48) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1544 126),(R (R (R Z5487 u45 45) u63 63) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2499,Z6248,Z2499,Z2499⟩⟩,⟨⟨(R Z268 u14 14),Z3801,(R (R Z7225 u52 52) u116 116),(R Z268 u14 14)⟩,⟨(R u84 Z894 84),(R Z4949 u14 14),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1771,Z5619,Z1771,Z1771⟩,⟨Z2766,Z6438,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4096 u14 14) u48 48),(R Z7539 u99 99),(R u1 Z402 1)⟩,⟨Z1105,Z5203,Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R (R (R Z5834 u45 45) u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),Z6664,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z569 u28 28),Z4598,(R Z7824 u99 99),(R Z569 u28 28)⟩,⟨(R u57 Z1242 57),(R (R Z5333 u48 48) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,Z6056,Z2219,Z2219⟩,⟨Z3326,Z6789,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R (R Z7032 u52 52) u116 116),(R u1 Z38 1)⟩,⟨Z785,(R Z4842 u48 48),Z785,Z785⟩,⟨(R (R Z1601 u93 93) u127 127),Z5506,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 Z2535 121),Z6304,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3858,(R Z7275 u99 99),(R u7 Z306 7)⟩,⟨(R Z938 u20 20),(R (R (R Z4972 u14 14) u48 48) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1829,Z5639,Z1829,Z1829⟩,⟨Z2826,(R (R Z6486 u52 52) u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u42 Z460 42),Z4266,(R (R (R Z7616 u52 52) u99 99) u116 116),(R u42 Z460 42)⟩,⟨(R u7 Z1137 7),(R Z5222 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2052 u38 38) u48 48),Z5860,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u57 Z3020 57),Z6706,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u92 Z586 92),Z4686,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5388,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u42 Z2257 42),Z6112,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3376,Z6813,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,Z7104,(R u65 Z71 65)⟩,⟨Z807,(R Z4887 u48 48),Z807,Z807⟩,⟨(R u92 Z1649 92),(R (R Z5552 u48 48) u93 93),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2596,Z6352,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z329 71),(R Z3947 u48 48),(R Z7416 u99 99),(R u71 Z329 71)⟩,⟨(R u84 Z1008 84),(R (R Z4994 u14 14) u45 45),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1871,(R (R Z5680 u45 45) u48 48),Z1871,Z1871⟩,⟨(R Z2872 u127 127),Z6532,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z497,(R (R Z4365 u63 63) u127 127),(R (R Z7703 u52 52) u116 116),Z497⟩,⟨(R u71 Z1174 71),Z5279,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2073,Z5970,Z2073,Z2073⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6729 u52 52) u116 116),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z638,(R (R Z4737 u14 14) u93 93),Z638,Z638⟩,⟨(R Z1366 u28 28),(R (R Z5416 u63 63) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2293,(R (R Z6162 u52 52) u116 116),Z2293,Z2293⟩,⟨Z3437,Z6852,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3715,(R (R Z7168 u52 52) u116 116),(R Z166 u20 20)⟩,⟨(R u65 Z849 65),(R Z4922 u14 14),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u42 Z1714 42),(R (R (R (R Z5571 u48 48) u63 63) u93 93) u127 127),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨Z2657,Z6398,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z361 71),Z4026,(R Z7469 u99 99),(R u71 Z361 71)⟩,⟨(R Z1070 u93 93),(R (R Z5040 u14 14) u48 48),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u102 Z1956 102),Z5803,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2925 u116 116),Z6616,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z538,(R Z4442 u48 48),Z7791,Z538⟩,⟨(R u84 Z1213 84),Z5300,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6016,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u126 Z3301 126),Z6756,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z701 u110 110),Z4779,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u92 Z1433 92),Z5440,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2432,(R Z6208 u99 99),Z2432,Z2432⟩,⟨Z3498,Z6878,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3506,(R (R Z6899 u52 52) u116 116),(R u1 Z7 1)⟩,⟨(R u7 Z707 7),Z4790,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5451,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R Z2450 u127 127),Z6220,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u84 Z187 84),Z3754,Z7185,(R u84 Z187 84)⟩,⟨Z871,(R Z4934 u14 14),Z871,Z871⟩,⟨(R u102 Z1739 102),(R Z5577 u93 93),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6414,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4039,(R (R Z7481 u52 52) u116 116),(R u71 Z366 71)⟩,⟨Z1076,(R Z5047 u14 14),Z1076,Z1076⟩,⟨(R u102 Z1969 102),(R (R Z5810 u63 63) u127 127),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2930 u116 116),(R Z6632 u99 99),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z545,(R Z4486 u48 48),(R (R (R Z7801 u52 52) u99 99) u116 116),Z545⟩,⟨(R u84 Z1221 84),(R (R Z5309 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6028,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u126 Z3306 126),(R (R Z6762 u52 52) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3563,Z6973,(R u65 Z27 65)⟩,⟨(R u71 Z746 71),(R (R (R Z4825 u63 63) u93 93) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1554,(R Z5492 u48 48),Z1554,Z1554⟩,⟨(R Z2504 u110 110),(R Z6268 u99 99),(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨Z287,Z3821,Z7244,Z287⟩,⟨(R u84 Z904 84),(R Z4954 u14 14),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1788,(R (R Z5625 u45 45) u48 48),Z1788,Z1788⟩,⟨(R u126 Z2800 126),Z6448,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4119 u14 14) u63 63) u127 127),(R (R Z7559 u52 52) u116 116),(R u65 Z424 65)⟩,⟨Z1116,Z5209,Z1116,Z1116⟩,⟨(R u7 Z1997 7),(R (R (R Z5846 u48 48) u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),Z6676,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z574,(R Z4631 u45 45),(R (R (R Z7832 u52 52) u99 99) u116 116),Z574⟩,⟨(R u57 Z1251 57),(R Z5345 u48 48),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2239 u99 99),(R Z6074 u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3337,Z6797,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3610,Z7049,(R u1 Z43 1)⟩,⟨Z795,Z4870,Z795,Z795⟩,⟨Z1606,(R (R Z5514 u48 48) u93 93),Z1606,Z1606⟩,⟨(R u121 Z2547 121),(R Z6322 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3863,Z7287,(R u7 Z317 7)⟩,⟨(R u84 Z947 84),(R (R (R (R Z4978 u14 14) u63 63) u93 93) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1842 u52 52),(R (R Z5646 u63 63) u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2837,(R Z6506 u99 99),Z2837,Z2837⟩⟩,⟨⟨Z477,(R (R Z4309 u63 63) u127 127),(R (R Z7628 u52 52) u116 116),Z477⟩,⟨(R u7 Z1146 7),(R Z5231 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z2057 102),(R (R Z5867 u63 63) u127 127),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 Z3034 57),Z6714,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u92 Z591 92),(R (R Z4706 u63 63) u127 127),(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R u92 Z1326 92),(R Z5397 u48 48),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2275,Z6124,Z2275,Z2275⟩,⟨Z3386,(R Z6822 u99 99),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3663,Z7137,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z814 1),Z4892,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1659,Z1659⟩,⟨(R Z2612 u116 116),Z6366,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z334,Z3982,Z7435,Z334⟩,⟨Z1025,(R (R Z5021 u14 14) u45 45),Z1025,Z1025⟩,⟨(R u102 Z1899 102),(R (R Z5701 u63 63) u127 127),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2877 u127 127),Z6586,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z512,(R (R Z4390 u45 45) u93 93),(R (R (R Z7716 u52 52) u99 99) u116 116),Z512⟩,⟨Z1196,(R (R Z5284 u63 63) u127 127),Z1196,Z1196⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5984,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6741 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z679,(R Z4748 u14 14),Z679,Z679⟩,⟨Z1393,(R (R Z5424 u48 48) u93 93),Z1393,Z1393⟩,⟨(R Z2342 u110 110),Z6174,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3446,Z6858,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3522,Z6913,(R u1 Z15 1)⟩,⟨(R u7 Z716 7),Z4804,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5476,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2485,Z6230,Z2485,Z2485⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3775,(R (R Z7200 u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z884,(R (R Z4938 u14 14) u93 93),Z884,Z884⟩,⟨(R u102 Z1751 102),(R (R (R Z5583 u63 63) u93 93) u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2735,(R Z6424 u99 99),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z370 71),(R Z4058 u14 14),Z7503,(R u71 Z370 71)⟩,⟨Z1088,(R (R (R Z5053 u14 14) u63 63) u127 127),Z1088,Z1088⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5821 u45 45) u48 48),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z2946 57),(R Z6642 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z550,Z4506,(R (R Z7810 u52 52) u116 116),Z550⟩,⟨(R u84 Z1225 84),Z5318,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2196,Z6040,Z2196,Z2196⟩,⟨Z3319,Z6775,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,Z6988,(R u65 Z31 65)⟩,⟨Z754,Z4832,Z754,Z754⟩,⟨Z1559,Z5496,Z1559,Z1559⟩,⟨(R u57 Z2512 57),(R (R Z6286 u52 52) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u102 Z291 102),Z3828,(R Z7265 u99 99),(R u102 Z291 102)⟩,⟨Z909,(R Z4961 u14 14),Z909,Z909⟩,⟨Z1818,(R Z5632 u48 48),Z1818,Z1818⟩,⟨(R u126 Z2809 126),Z6464,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4239,(R (R Z7603 u52 52) u116 116),(R u65 Z431 65)⟩,⟨Z1125,(R Z5215 u48 48),Z1125,Z1125⟩,⟨(R u71 Z2018 71),(R (R (R Z5851 u48 48) u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),Z6688,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u92 Z578 92),(R (R (R Z4646 u45 45) u63 63) u127 127),(R (R Z7846 u52 52) u116 116),(R u92 Z578 92)⟩,⟨(R u121 Z1271 121),(R (R Z5351 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2244 42),Z6092,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3352,Z6802,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R Z7075 u99 99),(R u65 Z63 65)⟩,⟨Z799,Z4874,Z799,Z799⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5518 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2556,Z6334,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z321 71),Z3875,Z7367,(R u71 Z321 71)⟩,⟨Z958,(R (R Z4984 u14 14) u48 48),Z958,Z958⟩,⟨Z1862,(R (R Z5651 u63 63) u127 127),Z1862,Z1862⟩,⟨Z2852,Z6516,Z2852,Z2852⟩⟩,⟨⟨(R Z488 u106 106),Z4334,Z7656,(R Z488 u106 106)⟩,⟨(R u71 Z1161 71),Z5238,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2062,(R (R Z5872 u63 63) u127 127),Z2062,Z2062⟩,⟨(R u121 Z3058 121),Z6719,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4716,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1355,(R (R (R Z5402 u48 48) u63 63) u127 127),Z1355,Z1355⟩,⟨Z2285,Z6136,Z2285,Z2285⟩,⟨Z3422,Z6831,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3690,Z7144,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z825 1),(R (R Z4897 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),(R (R Z5563 u45 45) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2631,Z6378,Z2631,Z2631⟩⟩,⟨⟨(R u7 Z338 7),(R Z3994 u93 93),(R (R Z7459 u52 52) u116 116),(R u7 Z338 7)⟩,⟨Z1044,(R Z5026 u14 14),Z1044,Z1044⟩,⟨(R u102 Z1905 102),(R (R (R Z5795 u45 45) u63 63) u127 127),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6596 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z519,(R Z4414 u93 93),(R Z7778 u99 99),Z519⟩,⟨(R Z1203 u20 20),(R (R (R Z5291 u45 45) u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2121 121),Z5996,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3200 126),(R (R Z6746 u52 52) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z684,(R Z4770 u93 93),Z684,Z684⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5431,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2401,Z6184,Z2401,Z2401⟩,⟨Z3471,(R Z6865 u99 99),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,Z6943,(R u65 Z19 65)⟩,⟨(R u7 Z723 7),(R Z4813 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1539 126),(R (R Z5481 u45 45) u48 48),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2489,Z6240,Z2489,Z2489⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3783,Z7211,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z888 u20 20),(R Z4946 u14 14),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1767,(R Z5591 u48 48),Z1767,Z1767⟩,⟨Z2746,Z6432,Z2746,Z2746⟩⟩,⟨⟨(R u1 Z392 1),(R Z4063 u14 14),Z7518,(R u1 Z392 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5196,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R Z5829 u45 45),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2950 121),(R Z6652 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z557,(R Z4590 u45 45),(R (R Z7817 u52 52) u116 116),Z557⟩,⟨Z1232,(R (R Z5326 u63 63) u127 127),Z1232,Z1232⟩,⟨Z2210,Z6050,Z2210,Z2210⟩,⟨Z3323,(R Z6786 u99 99),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z7012,Z35⟩,⟨(R Z779 u14 14),Z4836,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1578 u63 63),Z5500,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u57 Z2521 57),Z6296,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z303 7),Z3835,(R (R Z7270 u52 52) u116 116),(R u7 Z303 7)⟩,⟨Z928,(R (R Z4967 u14 14) u93 93),Z928,Z928⟩,⟨Z1823,(R Z5636 u48 48),Z1823,Z1823⟩,⟨(R u126 Z2816 126),Z6478,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u42 Z450 42),Z4248,(R Z7613 u99 99),(R u42 Z450 42)⟩,⟨Z1129,Z5219,Z1129,Z1129⟩,⟨Z2030,(R (R Z5856 u63 63) u127 127),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6700,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u92 Z582 92),(R (R (R Z4670 u48 48) u63 63) u127 127),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨Z1288,(R (R Z5362 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2251,Z6102,Z2251,Z2251⟩,⟨Z3372,Z6810,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,Z7083,(R u65 Z68 65)⟩,⟨Z804,(R Z4883 u48 48),Z804,Z804⟩,⟨(R u92 Z1643 92),(R Z5527 u93 93),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6344 u52 52) u116 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z326 71),Z3907,Z7398,(R u71 Z326 71)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4988 u14 14),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R (R Z1868 u99 99) u116 116),Z5676,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2858,(R (R Z6526 u52 52) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R Z492 u106 106),Z4358,(R (R Z7680 u52 52) u116 116),(R Z492 u106 106)⟩,⟨(R u71 Z1169 71),Z5249,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z2070 102),Z5962,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6725,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z626,(R (R Z4732 u63 63) u127 127),Z626,Z626⟩,⟨(R Z1363 u28 28),(R (R Z5411 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2290 u106 106),Z6150,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3428,(R (R Z6837 u52 52) u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3708,(R (R (R Z7156 u52 52) u99 99) u116 116),(R Z162 u20 20)⟩,⟨(R u65 Z843 65),(R (R Z4902 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R (R Z5568 u48 48) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u52 52),Z6392,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z342 7),Z4002,Z7464,(R u7 Z342 7)⟩,⟨Z1053,(R (R (R (R Z5035 u14 14) u45 45) u63 63) u127 127),Z1053,Z1053⟩,⟨(R u102 Z1951 102),(R Z5800 u48 48),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2914,(R Z6604 u99 99),Z2914,Z2914⟩⟩,⟨⟨Z526,(R (R (R Z4418 u63 63) u93 93) u127 127),Z7787,Z526⟩,⟨(R Z1208 u20 20),(R Z5296 u48 48),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u121 Z2128 121),Z6008,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3206 126),Z6752,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z692,(R Z4776 u45 45),Z692,Z692⟩,⟨(R u92 Z1430 92),Z5437,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2428,Z6200,Z2428,Z2428⟩,⟨Z3489,(R (R Z6872 u52 52) u116 116),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R (R Z6957 u52 52) u116 116),(R u65 Z23 65)⟩,⟨(R u71 Z739 71),(R Z4820 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1545 126),(R Z5488 u48 48),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2500,Z6252,Z2500,Z2500⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3803,Z7227,(R (R Z269 u14 14) u38 38)⟩,⟨Z897,(R Z4950 u14 14),Z897,Z897⟩,⟨Z1773,Z5620,Z1773,Z1773⟩,⟨Z2767,Z6440,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z415 65),(R Z4102 u14 14),Z7541,(R u65 Z415 65)⟩,⟨Z1108,Z5205,Z1108,Z1108⟩,⟨(R u7 Z1992 7),(R Z5835 u45 45),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),(R (R Z6666 u52 52) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z570 u28 28),Z4602,(R (R (R Z7825 u52 52) u99 99) u116 116),(R Z570 u28 28)⟩,⟨(R u57 Z1244 57),(R Z5335 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2222,Z6058,Z2222,Z2222⟩,⟨Z3327,Z6790,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,(R (R Z7034 u52 52) u116 116),(R u1 Z39 1)⟩,⟨Z787,Z4845,Z787,Z787⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5507 u63 63) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u121 Z2538 121),Z6308,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3859,(R (R (R Z7276 u52 52) u99 99) u116 116),(R u7 Z309 7)⟩,⟨(R Z940 u20 20),(R (R Z4973 u14 14) u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1831,Z5640,Z1831,Z1831⟩,⟨Z2828,(R (R Z6488 u52 52) u116 116),Z2828,Z2828⟩⟩,⟨⟨(R Z461 u14 14),Z4278,(R (R Z7621 u52 52) u116 116),(R Z461 u14 14)⟩,⟨(R u7 Z1139 7),(R Z5223 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u38 38),(R (R Z5861 u63 63) u127 127),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z3021 57),Z6708,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z587,Z4687,Z587,Z587⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5389 u63 63) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u42 Z2258 42),Z6114,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3378,Z6814,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z87,Z3649,(R (R Z7105 u52 52) u116 116),Z87⟩,⟨Z808,(R (R (R Z4888 u48 48) u63 63) u127 127),Z808,Z808⟩,⟨(R u92 Z1650 92),(R Z5553 u93 93),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R Z2607 u116 116),Z6354,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3955,Z7418,(R u71 Z330 71)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z4995 u14 14) u48 48),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R (R Z5686 u45 45) u63 63) u127 127),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R Z2873 u127 127),Z6572,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z499,(R (R Z4366 u63 63) u127 127),Z7707,Z499⟩,⟨(R u71 Z1175 71),Z5280,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2074,Z5972,Z2074,Z2074⟩,⟨(R u92 Z3107 92),Z6731,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4739 u14 14),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u92 Z1372 92),(R (R Z5417 u63 63) u127 127),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R Z2294 u106 106),(R (R Z6164 u52 52) u116 116),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3439,Z6853,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3716,(R (R Z7170 u52 52) u116 116),(R u84 Z181 84)⟩,⟨(R u65 Z854 65),(R Z4925 u14 14),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1715,(R Z5572 u93 93),Z1715,Z1715⟩,⟨(R (R Z2660 u99 99) u116 116),Z6400,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4027,(R Z7470 u99 99),(R u71 Z362 71)⟩,⟨Z1072,(R (R (R (R Z5041 u14 14) u48 48) u63 63) u127 127),Z1072,Z1072⟩,⟨(R u102 Z1957 102),Z5804,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2926 u116 116),Z6620,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z540,Z4462,(R (R Z7792 u52 52) u116 116),Z540⟩,⟨(R u84 Z1215 84),Z5301,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6018,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u126 Z3302 126),(R Z6757 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z702 u110 110),Z4780,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5441,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2434,Z6210,Z2434,Z2434⟩,⟨Z3500,(R (R Z6879 u52 52) u116 116),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38396 ok38396)
