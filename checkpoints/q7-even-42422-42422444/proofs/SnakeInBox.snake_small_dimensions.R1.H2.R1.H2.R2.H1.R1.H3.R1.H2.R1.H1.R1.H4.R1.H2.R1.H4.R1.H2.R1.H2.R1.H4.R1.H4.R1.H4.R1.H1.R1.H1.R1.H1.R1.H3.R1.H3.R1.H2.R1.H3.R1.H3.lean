import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s9216 : Store4 := (node (node (node (node (node (lf 1106053) (lf 16577781943) (lf 1106053) (lf 1106053)) (node (lf 1946329101) (lf 85765799641116) (lf 1946329101) (lf 1946329101)) (node (lf 434221) (lf 954873077803057196) (lf 434221) (lf 434221)) (node (lf 123709622509781) (lf 96766150443016) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 1368199) (lf 3457321) (lf 1368199) (lf 1368199)) (node (lf 10805813393) (lf 954848888547131420) (lf 10805813393) (lf 10805813393)) (node (lf 15235326147) (lf 109955995090996) (lf 15235326147) (lf 15235326147)) (lf 69825498701911)) (node (node (lf 1695879) (lf 3457381) (lf 1695879) (lf 1695879)) (node (lf 819750800901554310) (lf 5100699688) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 182524098150412) (lf 7516815412) (lf 182524098150412) (lf 182524098150412)) (lf 195719848296484)) (node (node (lf 1220629) (lf 9060122664) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 116553870114860) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 105560632983610) (lf 14698569923) (lf 14698569923)) (lf 2023651))) (node (node (node (lf 1335431) (lf 25233924184) (lf 1335431) (lf 1335431)) (node (lf 87971467526284) (lf 85768618213404) (lf 87971467526284) (lf 87971467526284)) (node (lf 69823216705591) (lf 963886874261880876) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272277) (lf 12349374500) (lf 15101272277) (lf 15101272277))) (node (node (lf 1400971) (lf 3195211) (lf 1400971) (lf 1400971)) (node (lf 123708011454621) (lf 1144000075715264540) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042054213) (lf 123151745237044) (lf 55531042054213) (lf 55531042054213)) (lf 140202833862863)) (node (node (lf 7600842271574581133446) (lf 3482023) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 22542605918217) (lf 7516618792) (lf 22542605918217) (lf 22542605918217)) (node (lf 1827023) (lf 1144030862041055284) (lf 1827023) (lf 1827023)) (lf 1957999)) (node (node (lf 14429905047) (lf 3892740103) (lf 14429905047) (lf 14429905047)) (node (lf 3557072917) (lf 7516618796) (lf 3557072917) (lf 3557072917)) (node (lf 1531270608053633044) (lf 126450682921018) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2023543))) (node (node (node (lf 7158066364012550996100) (lf 1720444884563509310) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819095707) (lf 85767007666204) (lf 12819095707) (lf 12819095707)) (node (lf 1144019320927797406) (lf 1008923970718318636) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15101272265)) (node (node (lf 79174300680324) (lf 3391829) (lf 79174300680324) (lf 79174300680324)) (node (lf 29140078370853) (lf 5100634152) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 136347495383092) (lf 127008023060679) (lf 127008023060679)) (lf 1585320401457315872)) (node (node (lf 1187981) (lf 3473785) (lf 1187981) (lf 1187981)) (node (lf 95668988559498) (lf 116553870164008) (lf 95668988559498) (lf 95668988559498)) (node (lf 13826064528) (lf 123152819290164) (lf 13826064528) (lf 13826064528)) (lf 17114718383)) (node (node (lf 972878685320429716) (lf 105562176487476) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953526455) (lf 105557411708972) (lf 12953526455) (lf 12953526455)) (node (lf 9076770979996205891734) (lf 1008923970718318650) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8523800663))) (node (node (node (lf 13221601413) (lf 140203706269886) (lf 13221601413) (lf 13221601413)) (node (lf 10625612834976808796176) (lf 85768618278940) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115624206496) (lf 963870381587218484) (lf 106115624206496) (lf 106115624206496)) (lf 122060489244826)) (node (node (lf 1302673) (lf 3408225) (lf 1302673) (lf 1302673)) (node (lf 1351842) (lf 6711246888) (lf 1351842) (lf 1351842)) (node (lf 14698537163) (lf 954873077803057204) (lf 14698537163) (lf 14698537163)) (lf 6913040483)) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 3892740140) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 954868679756480570) (lf 5839167571) (lf 5839167571)) (lf 974947)) (node (node (lf 120407060603027) (lf 85764860084252) (lf 120407060603027) (lf 120407060603027)) (node (lf 483373) (lf 6711361580) (lf 483373) (lf 483373)) (node (lf 66526963769431) (lf 1117019159478976570) (lf 66526963769431) (lf 66526963769431)) (lf 16712130743)))) (node (node (node (node (lf 1204357) (lf 16577650871) (lf 1204357) (lf 1204357)) (node (lf 88521223397525) (lf 900805692213264412) (lf 88521223397525) (lf 88521223397525)) (node (lf 434205) (lf 116553870311468) (lf 434205) (lf 434205)) (node (lf 14564384981) (lf 12349145096) (lf 14564384981) (lf 14564384981))) (node (node (lf 614411) (lf 3391797) (lf 614411) (lf 614411)) (node (lf 12953329821) (lf 963856087936090140) (lf 12953329821) (lf 12953329821)) (node (lf 1613893) (lf 5100748852) (lf 1613893) (lf 1613893)) (lf 69825364451415)) (node (node (lf 1433759) (lf 3506533) (lf 1433759) (lf 1433759)) (node (lf 1035923583015338118) (lf 116553870114856) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 139646433067060) (lf 5302214727) (lf 5302214727)) (lf 1108016365720846502)) (node (node (lf 10537312389) (lf 9060171816) (lf 10537312389) (lf 10537312389)) (node (lf 62125695672361) (lf 117653515960364) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569875) (lf 1144019866924613690) (lf 14698569875) (lf 14698569875)) (lf 2023635))) (node (node (node (lf 1335443) (lf 16712122552) (lf 1335443) (lf 1335443)) (node (lf 6375612447) (lf 1144000075715149852) (lf 6375612447) (lf 6375612447)) (node (lf 140200686117047) (lf 1008922871206674476) (lf 140200686117047) (lf 140200686117047)) (node (lf 14564368585) (lf 96768163708966) (lf 14564368585) (lf 14564368585))) (node (node (lf 1663115) (lf 3391821) (lf 1663115) (lf 1663115)) (node (lf 15101075617) (lf 3490021416) (lf 15101075617) (lf 15101075617)) (node (lf 55531042086981) (lf 6711361588) (lf 55531042086981) (lf 55531042086981)) (lf 140202699612375)) (node (node (lf 3288604689) (lf 3375481) (lf 3288604689) (lf 3288604689)) (node (lf 26940786663433) (lf 139646432870440) (lf 26940786663433) (lf 26940786663433)) (node (lf 1958095) (lf 1035945568885194804) (lf 1958095) (lf 1958095)) (lf 69826572574823)) (node (node (lf 7896026205551422750854) (lf 9060171828) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1387137825643986964) (lf 136347495333932) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 118761551708308) (lf 963886874261880890) (lf 118761551708308) (lf 118761551708308)) (lf 8523817079))) (node (node (node (lf 9463472261) (lf 140204310257855) (lf 9463472261) (lf 9463472261)) (node (lf 14966579351) (lf 954848888547082268) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 123152013983788) (lf 1581121) (lf 1581121)) (lf 16711950553)) (node (node (lf 81605370723245044590002182) (lf 3424597) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 55528357437477) (lf 116553870049320) (lf 55528357437477) (lf 55528357437477)) (node (lf 1477229061188665412) (lf 139646432919604) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 193520556769312)) (node (node (lf 11879456905) (lf 3506553) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 123151745237032) (lf 7449485359) (lf 7449485359)) (node (lf 15034073232) (lf 1144037459110920244) (lf 15034073232) (lf 15034073232)) (lf 24696987758)) (node (node (lf 972878685320429704) (lf 105562176487482) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 16711688377) (lf 109955995090988) (lf 16711688377) (lf 16711688377)) (node (lf 1777753) (lf 1035945568885194810) (lf 1777753) (lf 1777753)) (lf 17114800375))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (node (lf 10805829789) (lf 1035913683047710748) (lf 10805829789) (lf 10805829789)) (node (lf 106115221553312) (lf 1035927976698888244) (lf 106115221553312) (lf 106115221553312)) (lf 120410617757850)) (node (node (lf 1695889) (lf 3490145) (lf 1695889) (lf 1695889)) (node (lf 11074289796) (lf 139646432804904) (lf 11074289796) (lf 11074289796)) (node (lf 14698504387) (lf 1035937872303685684) (lf 14698504387) (lf 14698504387)) (lf 1892579)) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 105557411659820) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 963875879145439290) (lf 14430150867) (lf 14430150867)) (lf 974931)) (node (node (lf 711654513434574986) (lf 85765396955164) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 483357) (lf 136347495383084) (lf 483357) (lf 483357)) (node (lf 66526963769429) (lf 1144040757645852730) (lf 66526963769429) (lf 66526963769429)) (lf 17114783975)))) (node (node (node (node (lf 1335429) (lf 25233924214) (lf 1335429) (lf 1335429)) (node (lf 87971467575444) (lf 85767007600668) (lf 87971467575444) (lf 87971467575444)) (node (lf 368669) (lf 7516815404) (lf 368669) (lf 368669)) (node (lf 14564384969) (lf 91270471270436) (lf 14564384969) (lf 14564384969))) (node (node (lf 1155211) (lf 3211591) (lf 1155211) (lf 1155211)) (node (lf 15100813469) (lf 1008892084880883740) (lf 15100813469) (lf 15100813469)) (node (lf 46734412161093) (lf 116553870164020) (lf 46734412161093) (lf 46734412161093)) (lf 123710025195727)) (node (node (lf 1695903) (lf 3375473) (lf 1695903) (lf 1695903)) (node (lf 1035927981531652230) (lf 123151745187880) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449862223) (lf 1035944469373550644) (lf 7449862223) (lf 7449862223)) (lf 1663147)) (node (node (lf 14295474325) (lf 9328558124) (lf 14295474325) (lf 14295474325)) (node (lf 11879694480) (lf 123151745187884) (lf 11879694480) (lf 11879694480)) (node (lf 1531272257522516036) (lf 1035937872303685690) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2023603))) (node (node (node (lf 1597587) (lf 16711876792) (lf 1597587) (lf 1597587)) (node (lf 10805829787) (lf 819740897712701468) (lf 10805829787) (lf 10805829787)) (node (lf 140200686117039) (lf 116555749425196) (lf 140200686117039) (lf 140200686117039)) (node (lf 16711885013) (lf 12349390886) (lf 16711885013) (lf 16711885013))) (node (node (lf 1155085) (lf 3457357) (lf 1155085) (lf 1155085)) (node (lf 11476983971) (lf 3892674600) (lf 11476983971) (lf 11476983971)) (node (lf 109964384813188) (lf 126450682773556) (lf 109964384813188) (lf 109964384813188)) (lf 8265145767599913156766)) (node (node (lf 9731940489) (lf 3408249) (lf 9731940489) (lf 9731940489)) (node (lf 26940786647049) (lf 963870381587218472) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972619) (lf 123152013983796) (lf 14966972619) (lf 14966972619)) (lf 17114718439)) (node (node (lf 12416360585) (lf 3892740107) (lf 12416360585) (lf 12416360585)) (node (lf 9076653869361651925142) (lf 139646432870444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112082825364) (lf 1008922871206674490) (lf 117112082825364) (lf 117112082825364)) (lf 8121147479))) (node (node (node (lf 10000343173) (lf 140204243271902) (lf 10000343173) (lf 10000343173)) (node (lf 14966841503) (lf 963856087936040988) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389105) (lf 1144037459110920236) (lf 106115691389105) (lf 106115691389105)) (lf 16711885001)) (node (node (lf 1187979) (lf 3473749) (lf 1187979) (lf 1187979)) (node (lf 55528894308389) (lf 117653515894824) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 1035933474257109044) (lf 1663051) (lf 1663051)) (lf 123709958062240)) (node (node (lf 1187977) (lf 3187075) (lf 1187977) (lf 1187977)) (node (lf 11879702699) (lf 6711361576) (lf 11879702699) (lf 11879702699)) (node (lf 123159128375440) (lf 139646433263668) (lf 123159128375440) (lf 123159128375440)) (lf 202317723713584)) (node (node (lf 972878685320413320) (lf 126452897726522) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 532539) (lf 5100748844) (lf 532539) (lf 532539)) (node (lf 53332287348821) (lf 1035947767908483130) (lf 53332287348821) (lf 53332287348821)) (lf 16712130791))) (node (node (node (lf 1122439) (lf 3162383) (lf 1122439) (lf 1122439)) (node (lf 106113677910173) (lf 1144000075715215388) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033746499) (lf 1144014369366392884) (lf 5033746499) (lf 5033746499)) (lf 1826911)) (node (node (lf 1433739) (lf 3514795) (lf 1433739) (lf 1433739)) (node (lf 1351812) (lf 3892740136) (lf 1351812) (lf 1351812)) (node (lf 981897982089117834) (lf 109958679560244) (lf 981897982089117834) (lf 981897982089117834)) (lf 195719848542276)) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 109955995041836) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 1008911876090232890) (lf 14698586323) (lf 14698586323)) (lf 811091)) (node (node (lf 981871590588432522) (lf 85768618180636) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 532533) (lf 139646432919596) (lf 532533) (lf 532533)) (node (lf 66526426865737) (lf 90169080578056) (lf 66526426865737) (lf 66526426865737)) (lf 17114783959)))) (node (node (node (node (lf 1597573) (lf 206716307161176) (lf 1597573) (lf 1597573)) (node (lf 87971467575436) (lf 954848888547016732) (lf 87971467575436) (lf 87971467575436)) (node (lf 1564735) (lf 139646433067052) (lf 1564735) (lf 1564735)) (node (lf 123709622493385) (lf 96768029491236) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 1269899) (lf 3457353) (lf 1269899) (lf 1269899)) (node (lf 123705863938193) (lf 1035913683047759900) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505183301) (lf 117653516009524) (lf 55530505183301) (lf 55530505183301)) (lf 140202833862875)) (node (node (lf 1695919) (lf 3457393) (lf 1695919) (lf 1695919)) (node (lf 26940786663461) (lf 6711312424) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695947) (lf 116555749425204) (lf 1695947) (lf 1695947)) (lf 130857051963562)) (node (node (lf 954848892909928580) (lf 9328607276) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 100067571941522) (lf 6711312428) (lf 100067571941522) (lf 100067571941522)) (node (lf 1531272257522515988) (lf 117653516156986) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 135255098540210))) (node (node (node (lf 1597603) (lf 1720444884563640414) (lf 1597603) (lf 1597603)) (node (lf 10671579287) (lf 85765799706652) (lf 10671579287) (lf 10671579287)) (node (lf 140200686117023) (lf 1144030862041055276) (lf 140200686117023) (lf 140200686117023)) (node (lf 136904298930377) (lf 12349472816) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 86321394720901) (lf 3375445) (lf 86321394720901) (lf 86321394720901)) (node (lf 8338730055520019054755) (lf 109955994976296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 7516667956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 193520556818520)) (node (node (lf 11879456909) (lf 3449251) (lf 11879456909) (lf 11879456909)) (node (lf 1333091880732508196) (lf 5100748840) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 15034073288) (lf 1035951066443415604) (lf 15034073288) (lf 15034073288)) (lf 17114718415)) (node (node (lf 972865490509791368) (lf 9328607284) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9076626847213796245654) (lf 1144014369366392876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118761551593620) (lf 1035944469373550650) (lf 118761551593620) (lf 118761551593620)) (lf 8121147447))) (node (node (node (lf 10000375941) (lf 140204243271870) (lf 10000375941) (lf 10000375941)) (node (lf 1318945) (lf 1008892084880834588) (lf 1318945) (lf 1318945)) (node (lf 106115624272032) (lf 139646433263660) (lf 106115624272032) (lf 106115624272032)) (lf 122060489244874)) (node (node (lf 1187975) (lf 3490133) (lf 1187975) (lf 1187975)) (node (lf 55528894341157) (lf 123151745122344) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175256455500754599946) (lf 109956263641140) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1859683)) (node (node (lf 1450129) (lf 3219847) (lf 1450129) (lf 1450129)) (node (lf 12819243183) (lf 123152013983784) (lf 12819243183) (lf 12819243183)) (node (lf 15034024080) (lf 1144040757645852724) (lf 15034024080) (lf 15034024080)) (lf 24696987696)) (node (node (lf 120407194837147) (lf 126453166161978) (lf 120407194837147) (lf 120407194837147)) (node (lf 483381) (lf 116553870164012) (lf 483381) (lf 483381)) (node (lf 66526426882133) (lf 1035951066443415610) (lf 66526426882133) (lf 66526426882133)) (lf 16712130775))) (node (node (node (lf 1237127) (lf 3178785) (lf 1237127) (lf 1237127)) (node (lf 123705863954589) (lf 864776894657544220) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161584323) (lf 105557411708980) (lf 14161584323) (lf 14161584323)) (lf 69825498701915)) (node (node (lf 1433735) (lf 3391845) (lf 1433735) (lf 1433735)) (node (lf 1368103) (lf 109955995041832) (lf 1368103) (lf 1368103)) (node (lf 182524098199620) (lf 116553870311476) (lf 182524098199620) (lf 182524098199620)) (lf 195719848542244)) (node (node (lf 14161207443) (lf 3441023) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 5100699692) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 1035933474257109050) (lf 14430134419) (lf 14430134419)) (lf 811059)) (node (node (lf 1286173) (lf 85765396987932) (lf 1286173) (lf 1286173)) (node (lf 532525) (lf 109956263641132) (lf 532525) (lf 532525)) (node (lf 66526963769417) (lf 91268592222216) (lf 66526963769417) (lf 66526963769417)) (lf 16577781975)))))
set_option maxRecDepth 524288 in
private def p9216 : Prog := (q (q (ReplayFast.packedGroup 6 0xbc2064c389071a03241c140c7835604ba05bc2c5069a02cc17240b1816e02c418940c1815206d205fc1e7013d003e00780c0814302fc0e44093824a063a018c03102ae0df2018c031019603241c34031870a03341c54013802600c2035c389071e031c1c6405f822e062403a81b500de05ac078809300be01aa006c00f001a028208fc145035d037e06f80ac81eb06940a3819681db01a403940c5829a0312074c13b032d013611f8231038203a40b4404180ca072a01bc041006e054a015c10f021a0122013c0270056066a018c04d0061039e0548088812303d416c407980f2066203ec09100f9012e07c804a818701a407380ed01ba030a077c2f701ee0b82043c1fb01fa021a073c20301dd0286073811e8137028404d420781ee098a0fdc26b01ea09c20ccc1630331070e0ff81c283f304041a141f7824e04d20acc159037d07d60bc817b061107ce1658101057507c6080834882b304f40ac41e982020d4a0efc31702020d5206ac129066d02560718094809f07bc0f68318808f035402780e48077011c01d80e4836301940d84095812a095205bc0b7016a0ada0eac105053902c605882d68397062c0b5411b8236090a0cac103032906c60518088834704ac0f3419582020a220c7c1e7031d034609580d080b302a402c41198146046204dc09b0091064e1268208831f0934127418d831a03dc08182a0831b0a4c07d8324830307ac0f7831c81b70cac07d82988053036c014416d80ca05b20b3c0b302cd0596142828902560a1a0adc15b02ca09fc05a828882cb02c4059829882b709e413e80b704f500fe01f803701c90566128820881af035c12a4151806e01040a8415786fe031c1c0408781ee09ca02cc0870112016403e415583f60852075c1df01d5050e09381bc826f04a40f34017810e021400b8030826b02cc0e0411b845a059201ec03d023603dc132411d840a081c128411b84ce00f607c811a804b0094013803c8237040413741178302056a01ec0a9010d00d60518116804700f401a80e48037050c08e801b044a008a084c05702a5035e10e824a814b07041c98204812b075410d8250811f03140e3405d811e0174035407b809e00c2022c1f303f2011403d80f501ee03e416d80f901ee03ec079809504fd025e09b811a80f701ec079804503f207cc04b8103020202541404097808a01ec07981f903e60b64082828f012b028c08b811b043e021203dc07b01fe03f416c407b863e0404178404583ee07cc0f4806100f604240228095012e040c07e829f06b60d8403281cb06b2035c052835c81af05640d0822f0722083a052c07b03e604240228095012e03f41b081cb02060a7c0f480a5026a06740ab40978212011418f80ff05b102561b180fd066501160fc81f301e6025c05181170236035c0888039008a025409a820d032a05520bac33302020bf204bc0f3021201840fb81f302ea040c15182a9031e0a9404b818d0541063e079819282eb03cc084806103ee07cc199832702ea0c9404b8193065105d6079818c821305d40798109031b0634106410982ea03cc07b80fb00c207e40fb81f303460a7414a828d052604240c782970327064c10641a382ea03cc07c80f700c207e40fb81f30146045c08d810701ae044404a813505ca0b8c170818f05d905d607c80f701ea0b6a04bc18f02ea06840ac81070462045c11c80970361059e0dc81be82b305640ba8166831f05640c7407b83f207dc0f981f500f603dc07d80f500c20cd41ab834b05360c6c07980a300ca042408b811b068a035c0ac8111012a04d41a7818f82ea07c40b3823304bd04d60c981b480f707d4196810301fa0a9c1af80f3026a07d40fb837303e60dec03081e90146019408b836f020e05640b38235045e089c1c8807b042104d60fa827504ee05cc11d832d06ee040c07e82a706be028c079822880f707dc1b981f306f6078c0ce81a303420dd41bb8199032e01ec09a81b5031e0d941b48125027d08ee11e837902f605e41b78373030608ea11ec17303ee0dcc0ba836f047a019411d423d83c605aa11dc32d02060a9a114c1b5023604dc08b42078436075a0f3c231047e06f40ee816481db080c076415b82b605aa053c0a9022d027e1268206811b029c04f8048810707f410b407b80b20234041807a826f035c04a8228825f07f410a412180a200c208fc121023e079a00dc01b025d008e0118136845709641154237847a08ea116c23d046d089e124822c82e30924113413d84920902062c02b027900c601280308183008406040c38042030a056c021018900a601480ac80d7007c035407b804e01ea098c13102e108a602b8149009108961128257045108860558118843f035c10f40cf84aa033c1288249044109560f58204839307240e1423184b208c2123c0a9023107c60f881a10421087e0488110843b097412d8398817b052c02440b981ee0a0204cc0fb05f9012e07b82ec8067012c04c8033043a087a002c0b9000a02f210ec2550439086e10d824680a7014c072407d804e01f2077c06901dd0e660f5821084470964111439785f203dc173424f83d6081a0c1c15b030601940b542458512040c1734233849e08ca0abc20f03a6096c12e8244829f053c01d815681a305640b240ad815a03421cac205037e0e4e126823f84b208fa1c8c25d04b5) (ReplayFast.packedGroup 6 0x84c00680090202011c05b80b501ee056401b82f705ea07640344009809e08141288253043608dc004800b01f209b4134809d00660ca2008c03d021a007c10a8079015a078c0f281e1032e071409c80af005600440178063013500660008067002a046401d8108802b00e401281a7006a007c10c807903c60794056810d01ea009c0318048801b0574053800d02d90026004834080170b9416f808705c100261a88087068d000602580cb0002002c0048101019a019c00d810104aa094c11b825102e20934115823f003a0adc00a8019055d0076033810104aa093411f80f7016a0704093801905e5006e045810101a603740808255049a08fc05a80d90382040c0308123024e01c41414009801600040f580cb003600b400e800905810076033825504a608dc1288171049a08ac11f801d058a005400c82be803b019c12a824d047e07ac059816703ee0e540db8019003900b6049800a803b0cec19e820101c6025405080ce80370954129823704a205c4126822b047e0b7c04982e5002a0b740338019831601d200ac0150035002e0008255049a032c00581010032040412a824d047e03dc05a81c105ee04ac17a400b84aa093411f81eb005a002c00e82c100b60b0a00ec255049a03e411f8135064a04ac06b400b805a002c12a824d009a02cc046801c805b002c12a824d047e07ac16f82e105560204046805a80170954126823f01a2002c080810300bd002e12a824d005a0b7c170827f0016021c047402d847e01ea005c255049a08c411f82df05c202f4040800b05c5000604b804b00020954128821b013e01da000c0730002032c12a824d045600b4033401b82fe06bc093819f034204fc00d8132805b060c03281b1014600b4009808500ba01bc0c580c3007d0006000809903be02940f881f9010e07a2052c315060e021c18740998002032c04c810101ae04040f58255049a03e411f805b0649027e07181d681330954126823f03d603bc02d8073819a0b7a02dc0bf025602c40e040018002024c0f9804d84aa093406880c10032040416182c1034605cc03982c8803308fc15882ab056604ac02640018032016c0c48001013204040ea40998312000404c405b8032077c02d80a5013e04d40f8812b03f102961778307061e07bc09580a4813f04f412882050202060200ec23f020200740e0409981320a2a00cc0190127019c045c1890001006612a824d047e07ac00c80e5020204d4045812b001300241a0408b83d600241a3401d803a035419f401d83ee03fa00cc019072e0954126808b047e07ac0c8801d020e091c070811d061a0ba418280b502560702045c23f0116020417f817d026d022e1708301016a027c0e040818256024c0e080b505b9006600c8255049a08fc06d810100f704d4082818d02560a4200cc255049a08fc122818d0032017e0ad81650381006612a824d045601ec095808b01020502006c00d003204b2000c065000202a402f40ab815a0322054c01300da039a00cc0630031002e07880ab001501d60788065014606c40098074802f02a400b40d785be03e419140d380f60a12033c06701ad023e082810305c901ee082810305bd011e03d80d301f2011a03dc2d105aa0b4c04382ce808f0ae415882b300d20ad2003c1a903c2084c123804700f6001c04740298376073401481c2806f0dac01b836681a707b4074402783c6009c0f081a7032e00440e280ae813b02740bb817b06e1027e09381290605022e11f8231037a07740b4404d813e0132019c1d3036606bc0eb811f01a6022c019406982ee01a2043c17b010d01de07c8101065d00e601c807681d307bc16640d781ae09fc07c828e817305240a580b881cb040407c832a81bb040c080827881a3034413c810104f5034608181050555012e02581748197034419580f905cd024606580fd01220b6a06bc10501f60b62068c0f702020be2060c2b902020b1a04dc09b0111010e021803901c902ee0188096813b0dac0bc836c80ef027403b8016812f025c07b81010559025e15e80f90555006600c8088804303c4010408d81e20644000407383d600740838073048d000605480250002030200ec01d01ad00ae01e802a80930234024805101110006000809680af000402b402b800200aa04dc00101350236000808c80930004024409f83ba0342043c12b017e07640ed811b037901a60d1809e807f00fc07c80f705b900fe1798101064100de0d181928023000403480e9002100d60d382148043042c01a401f839a0552000c001040e098200ec19d018100060a88001006d0026071811c800300fc043801f022a008400e8001001202ec018403f807e0884043407381c2047200fc191010e007c00e80ab00e5036e0ca80da8187049c0a040b783ea0c440bb830a816302c405b40b9842a0442038c18702dd01a60b181610021019e08181010171016e05980b505d900560dc8142801706140348071002a002c0af805b01ba030a00ac06900e203b400a8066805306ec01440dd83fe03aa02fc0ab00bd02b606e80ac817f04ac0bd80be814f05740204097812e029a049c17d012500a60e68029038d045e07b82fa81ff04ac19c40eb830a04c206cc23f044603ac0df40d1825606f205ec17701a1015e02b80d9017903f606580f901fe0c7a066c0f705e9032e07e810101ee)) (q (ReplayFast.packedGroup 3 0x604880050002019c01080030002073c0e681d101be001c0158013022a015405d40078006019c08c80230086015a001c00100ce002c00380090426000c086810f001a02e40d6400d8002019c005800700120434007800d012d003e0dd80290386003c062400d814602b4006801080130004033800b000e000c00f821503c607f40044013812e004605680ab00a601aa004c0ad012e019c06580a3001202d41c4800d822a00c4009806d01110026033807f02260024020814e8007043c02c80510242005c001807c800f046410b80830432010c01d81ad000e0162005c00100ce005400c80cb018e01fc08980a30022) (ReplayFast.packedGroup 0 0x24400280010005001607980450415000e00182eb01f20cc2001c101022d)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9216 : (runProg 5 (evenMask 217) (s9216,get4 s9216 0) p9216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h84 h90 h93 h104 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u120 := (R u126 (R u118 (R u117 Z2800 117) 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2803 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2806 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2807 117) 118) 126)
  have good : Claims4 f s9216 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z3059 121),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u30 Z669 30),(R (R Z4923 u86 86) u93 93),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5248 u86 86),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2269,(R (R Z6837 u52 52) u116 116),Z2269,Z2269⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z3512,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u76 Z795 76),(R Z4969 u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1695 65),(R (R Z5328 u90 90) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2407⟩,⟨⟨(R u71 Z329 71),Z3780,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z964 u84 84),(R (R (R Z5077 u84 84) u90 90) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z5370 u90 90) u102 102) u120 120),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨⟨Z440,(R (R Z4126 u84 84) u90 90),Z440,Z440⟩,⟨Z1182,(R (R Z5198 u86 86) u90 90),Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R (R Z5518 u93 93) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2955 121)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R Z4931 u86 86) u114 114),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1566,(R Z5268 u86 86),Z1566,Z1566⟩,⟨(R u76 Z2281 76),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3663,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z800,(R Z4978 u93 93),Z800,Z800⟩,⟨Z1726,(R (R Z5333 u90 90) u93 93),Z1726,Z1726⟩,Z2435⟩,⟨⟨(R u71 Z333 71),Z3830,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z973,(R (R (R Z5085 u84 84) u90 90) u120 120),Z973,Z973⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5381 u90 90),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z2825⟩,⟨⟨(R u76 Z529 76),(R (R Z4257 u90 90) u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u30 Z1305 30),(R (R (R Z5205 u86 86) u90 90) u120 120),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5537 u93 93) u102 102),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3018⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3234 u61 61) u64 64),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z745 71),(R (R Z4941 u90 90) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1605 u93 93),(R Z5278 u86 86),(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u76 Z2286 76)⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3708,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z875,(R (R (R Z5062 u84 84) u86 86) u102 102),Z875,Z875⟩,⟨Z1799,(R (R Z5338 u90 90) u93 93),Z1799,Z1799⟩,(R (R Z2477 u46 46) u64 64)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3862,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5105 u84 84) u93 93),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R Z5400 u90 90) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,(R u117 Z2866 117)⟩,⟨⟨(R u76 Z595 76),(R Z4262 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u76 Z1426 76),(R (R Z5222 u86 86) u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2239,(R Z5552 u93 93),Z2239,Z2239⟩,(R u57 Z3030 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3261 u125 125) u128 128),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z779 u12 12),(R (R Z4946 u90 90) u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5318 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R (R Z2344 u110 110) u125 125)⟩,⟨⟨(R u71 Z320 71),Z3759,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R (R Z5067 u84 84) u86 86) u114 114),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114)⟩,⟨(R u117 Z1911 117),(R Z5353 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2509 57)⟩,⟨⟨(R u65 Z418 65),Z3875,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),(R (R (R Z5194 u86 86) u90 90) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),(R Z5511 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2939 57)⟩,⟨⟨Z632,(R (R Z4904 u84 84) u86 86),Z632,Z632⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R (R Z5229 u86 86) u93 93) u114 114),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2248,(R Z5579 u93 93),Z2248,Z2248⟩,(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3060 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z679,(R Z4925 u86 86),Z679,Z679⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5258 u86 86) u102 102),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u76 Z2272 76),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u76 Z2272 76),(R u76 Z2272 76)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3564,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u76 Z796 76),(R Z4970 u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1712,(R (R (R Z5329 u90 90) u93 93) u102 102),Z1712,Z1712⟩,Z2413⟩,⟨⟨(R u71 Z330 71),Z3782,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z966 u84 84),(R (R Z5078 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),(R (R Z5372 u90 90) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2661 u116 116)⟩,⟨⟨(R u76 Z477 76),(R (R Z4134 u84 84) u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1195,(R (R Z5199 u86 86) u90 90),Z1195,Z1195⟩,⟨(R u121 Z2128 121),(R Z5520 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2956 121)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3119 u116 116) u122 122) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z714 7),(R Z4936 u86 86),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1586,(R Z5270 u86 86),Z1586,Z1586⟩,⟨(R u76 Z2283 76),(R (R Z7586 u52 52) u116 116),(R u76 Z2283 76),(R u76 Z2283 76)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3672,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u76 Z803 76),(R (R (R Z5057 u84 84) u86 86) u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1729,(R (R (R Z5334 u90 90) u93 93) u114 114),Z1729,Z1729⟩,Z2439⟩,⟨⟨(R u7 Z342 7),Z3858,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z976,(R (R Z5087 u84 84) u90 90),Z976,Z976⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5385 u90 90),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z2830⟩,⟨⟨Z545,(R (R Z4258 u90 90) u93 93),Z545,Z545⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5206 u86 86) u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5542 u93 93),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u57 Z3019 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3256,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z749 71),(R Z4942 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,(R (R Z5292 u86 86) u114 114),Z1606,Z1606⟩,(R u76 Z2287 76)⟩,⟨⟨(R u7 Z317 7),Z3710,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z877,(R (R Z5063 u84 84) u86 86),Z877,Z877⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z5339 u90 90) u93 93),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨⟨(R u71 Z366 71),Z3863,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R (R Z5108 u84 84) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),(R Z5402 u90 90),(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,⟨⟨(R u76 Z597 76),(R Z4370 u93 93),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u76 Z1439 76),(R (R Z5223 u86 86) u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2242,(R Z5554 u93 93),Z2242,Z2242⟩,(R u121 Z3045 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3335,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u76 Z785 76),(R Z4947 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5322 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R (R Z2346 u110 110) u125 125)⟩,⟨⟨(R u71 Z322 71),Z3762,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5072 u84 84) u86 86),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u117 Z1914 117),(R Z5358 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 (R u117 Z2544 117) 121)⟩,⟨⟨(R u65 Z421 65),Z3880,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),(R (R Z5195 u86 86) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),(R Z5512 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z646 u93 93),(R (R Z4905 u84 84) u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5233 u86 86) u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2254,(R Z5580 u93 93),Z2254,Z2254⟩,(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R Z4926 u86 86) u102 102),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R (R Z5265 u86 86) u102 102) u120 120),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u76 Z2277 76),(R (R Z7499 u52 52) u116 116),(R u76 Z2277 76),(R u76 Z2277 76)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3644,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u76 Z797 76),(R Z4972 u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1723,(R (R Z5330 u90 90) u93 93),Z1723,Z1723⟩,Z2429⟩,⟨⟨(R u71 Z331 71),Z3826,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z968 u84 84),(R (R Z5081 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1997 7),(R Z5377 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u118 (R u117 Z2755 117) 118)⟩,⟨⟨(R u76 Z479 76),(R (R Z4192 u86 86) u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R Z5201 u86 86) u90 90),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5527 u93 93),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z2957 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3123 u116 116) u122 122) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z733 71),(R Z4937 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1588,(R (R Z5274 u86 86) u120 120),Z1588,Z1588⟩,⟨(R u76 Z2284 76),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩⟩,⟨⟨Z247,Z3675,Z247,Z247⟩,⟨(R u65 Z849 65),(R (R (R Z5059 u84 84) u86 86) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R Z5335 u90 90) u93 93),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,Z2449⟩,⟨⟨(R u71 Z361 71),Z3859,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z982,(R Z5093 u84 84),Z982,Z982⟩,⟨(R u71 Z2018 71),(R (R Z5397 u90 90) u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u117 Z2862 117)⟩,⟨⟨(R u76 Z586 76),(R (R Z4259 u90 90) u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1390,(R (R Z5207 u86 86) u90 90),Z1390,Z1390⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5544 u93 93),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u57 Z3021 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3258 u125 125) u128 128),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z751 71),(R Z4943 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1637,(R Z5297 u86 86),Z1637,Z1637⟩,(R u76 Z2288 76)⟩,⟨⟨(R u71 Z318 71),Z3712,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z879,(R (R Z5064 u84 84) u86 86),Z879,Z879⟩,⟨Z1871,(R Z5347 u90 90),Z1871,Z1871⟩,(R (R Z2503 u110 110) u128 128)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z3866,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1158 71),(R (R (R Z5109 u84 84) u93 93) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u104 Z2081 104) u120 120),(R (R Z5407 u90 90) u114 114),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u76 Z598 76),(R Z4402 u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R (R Z5224 u86 86) u93 93) u102 102),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2243,(R Z5561 u93 93),Z2243,Z2243⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3382,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z787,(R Z4951 u90 90),Z787,Z787⟩,⟨(R u1 Z1672 1),(R Z5326 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2401⟩,⟨⟨(R u71 Z325 71),Z3763,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114)⟩,⟨(R Z1919 u102 102),(R (R Z5360 u90 90) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨⟨(R u65 Z424 65),Z3881,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),(R (R Z5196 u86 86) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),(R Z5514 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z651 u93 93),(R (R Z4915 u84 84) u114 114),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5234 u86 86) u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2256,(R (R Z6804 u52 52) u116 116),Z2256,Z2256⟩,(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3094 u28 28) u58 58) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z702 u94 94) u110 110),(R Z4927 u86 86),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1553,(R (R Z5267 u86 86) u102 102),Z1553,Z1553⟩,⟨Z2279,(R (R Z7520 u52 52) u116 116),Z2279,Z2279⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3656,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z799,(R Z4974 u93 93),Z799,Z799⟩,⟨Z1724,(R (R Z5331 u90 90) u93 93),Z1724,Z1724⟩,Z2430⟩,⟨⟨(R u71 Z332 71),Z3829,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z971,(R (R (R Z5082 u84 84) u90 90) u114 114),Z971,Z971⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5379 u90 90) u120 120),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R Z491 u90 90),(R (R Z4200 u86 86) u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5202 u86 86) u90 90) u114 114),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5533 u93 93) u102 102),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3232 u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z742 71),(R (R Z4938 u90 90) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1589,(R Z5276 u86 86),Z1589,Z1589⟩,⟨Z2285,(R (R (R Z7695 u28 28) u52 52) u116 116),Z2285,Z2285⟩⟩,⟨⟨Z284,Z3707,Z284,Z284⟩,⟨Z859,(R (R Z5061 u84 84) u86 86),Z859,Z859⟩,⟨Z1791,(R (R (R Z5337 u90 90) u93 93) u120 120),Z1791,Z1791⟩,(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨⟨(R u71 Z363 71),Z3861,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5104 u84 84) u93 93) u102 102),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R Z5398 u90 90),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,(R u117 Z2865 117)⟩,⟨⟨(R u76 Z594 76),(R (R Z4260 u90 90) u93 93),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1391,(R Z5221 u86 86),Z1391,Z1391⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5546 u93 93),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u57 Z3022 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3259 u125 125) u128 128),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z758,(R Z4945 u90 90),Z758,Z758⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5302 u86 86) u114 114),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R (R Z2342 u110 110) u125 125)⟩,⟨⟨(R u71 Z319 71),Z3713,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z882,(R (R Z5066 u84 84) u86 86),Z882,Z882⟩,⟨(R Z1897 u53 53),(R (R Z5352 u90 90) u102 102),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z2507⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z3868,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1163 71),(R (R Z5172 u84 84) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),(R Z5411 u90 90),(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,⟨⟨Z629,(R Z4404 u93 93),Z629,Z629⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5225 u86 86) u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2245,(R Z5567 u93 93),Z2245,Z2245⟩,(R u121 Z3047 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3469,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z788,(R Z4966 u93 93),Z788,Z788⟩,⟨(R u65 Z1694 65),(R (R Z5327 u90 90) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2404⟩,⟨⟨(R u71 Z328 71),Z3776,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z917,(R (R Z5076 u84 84) u90 90),Z917,Z917⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5363 u90 90) u102 102),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨⟨(R u65 Z428 65),Z3883,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),(R (R (R Z5197 u86 86) u90 90) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),(R Z5516 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2946 57)⟩,⟨⟨Z652,(R (R Z4921 u86 86) u90 90),Z652,Z652⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5247 u86 86) u102 102),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2259,(R (R Z6816 u52 52) u116 116),Z2259,Z2259⟩,(R u121 Z3058 121)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9216 ok9216)
