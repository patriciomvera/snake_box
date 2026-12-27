import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s22820 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109960223457352) (lf 90117) (lf 90117)) (node (lf 11611185315) (lf 1026915279752134700) (lf 11611185315) (lf 11611185315)) (node (lf 127008023044291) (lf 111059801817096) (lf 127008023044291) (lf 127008023044291)) (lf 8523800663)) (node (node (lf 614411) (lf 810731500105793560) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 1035927976698970166) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 828750302432985110) (lf 7449862223) (lf 7449862223)) (lf 3227943)) (node (node (lf 14161207443) (lf 126455917625396) (lf 14161207443) (lf 14161207443)) (node (lf 169328347742228) (lf 112158642372672) (lf 169328347742228) (lf 169328347742228)) (node (lf 9076798001593970114710) (lf 855771897110446112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3506533)) (node (node (lf 10404368998033136959498) (lf 125358956118106) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015844192430) (lf 1026940568519573594) (lf 105015844192430) (lf 105015844192430)) (node (lf 57731273252903) (lf 1071971072872398928) (lf 57731273252903) (lf 57731273252903)) (lf 15301959780))) (node (node (node (lf 1597575) (lf 981902375571374166) (lf 1597575) (lf 1597575)) (node (lf 30239724199971) (lf 8486340042399976734772) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729796874249) (lf 7010483400919983849484) (lf 57729796874249) (lf 57729796874249)) (lf 1720444884563509310)) (node (node (lf 918828891447050372) (lf 981868287690801176) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449468971) (lf 1026920777310273590) (lf 7449468971) (lf 7449468971)) (node (lf 14027448525) (lf 104463671476246) (lf 14027448525) (lf 14027448525)) (lf 3408183)) (node (node (lf 810731505810817156) (lf 109963645616186) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091751) (lf 7896125307828606435400) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034775) (lf 107763145932836) (lf 53332690034775) (lf 53332690034775)) (lf 3506553)) (node (node (lf 2080595991) (lf 7527082324569524437036) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 125352782266468) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 12751536190) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1026915282369413164))) (node (node (node (lf 10000343173) (lf 1035953267681312868) (lf 10000343173) (lf 10000343173)) (node (lf 12416508069) (lf 7896161325630509187124) (lf 12416508069) (lf 12416508069)) (node (lf 120410416455883) (lf 891789699013197836) (lf 120410416455883) (lf 120410416455883)) (lf 3227913)) (node (node (lf 7600842271574581133446) (lf 8412697165899917639704) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416622125) (lf 102262634971194) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698602707) (lf 7674593216869081333786) (lf 14698602707) (lf 14698602707)) (lf 3195205)) (node (node (lf 100615985504407) (lf 15435874368) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653868811560468630) (lf 109959619477576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332689952801) (lf 909828291207708714) (lf 53332689952801) (lf 53332689952801)) (lf 819738698689216519)) (node (node (lf 8191210140627843104918) (lf 7379535393577343860780) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840311491) (lf 8781343808202534502408) (lf 125907840311491) (lf 125907840311491)) (node (lf 630829) (lf 122059750096976) (lf 630829) (lf 630829)) (lf 900819990092513334))) (node (node (node (lf 1368199) (lf 119856968712216) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 7379535399074901999670) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 891813891221798932) (lf 112713566560397) (lf 112713566560397)) (lf 3195157)) (node (node (lf 11879456905) (lf 119858310889516) (lf 11879456905) (lf 11879456905)) (node (lf 3557187619) (lf 102262635233338) (lf 3557187619) (lf 3557187619)) (node (lf 1761367) (lf 7010501426313609642016) (lf 1761367) (lf 1761367)) (lf 3490133)) (node (node (lf 1261025489527685140) (lf 125358016593996) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 104466155454618) (lf 8043744303011894837332) (lf 104466155454618) (lf 104466155454618)) (node (lf 7047258211) (lf 891817192172601406) (lf 7047258211) (lf 7047258211)) (lf 12482723851)) (node (node (lf 3422871587) (lf 900814491527741484) (lf 3422871587) (lf 3422871587)) (node (lf 8412670172895966150788) (lf 855785093397463048) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 811059) (lf 981886982677020730)))) (node (node (node (node (lf 155659) (lf 981896874993221643) (lf 155659) (lf 155659)) (node (lf 125906229436579) (lf 1026915281496997932) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489772093574) (lf 130851011411976) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 7986667575)) (node (node (lf 1663115) (lf 810731504266543128) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 900819989488533558) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 90170020102166) (lf 16040730831) (lf 16040730831)) (lf 3309867)) (node (node (lf 1220629) (lf 12214337590) (lf 1220629) (lf 1220629)) (node (lf 101167217918116) (lf 116556688949312) (lf 101167217918116) (lf 101167217918116)) (node (lf 1558297154224275482) (lf 108862389141536) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309935)) (node (node (lf 120409073901723) (lf 15301640288) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356162593) (lf 1026940569861783642) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214755541699262988326) (lf 122058139566174) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 983051))) (node (node (node (lf 1335443) (lf 117656804851798) (lf 1335443) (lf 1335443)) (node (lf 10847144912192639614982) (lf 98962489475124) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455614661) (lf 93467883945996) (lf 114912455614661) (lf 114912455614661)) (lf 3219847)) (node (node (lf 1187975) (lf 83571339952152) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 1026920778652483638) (lf 11879702699) (lf 11879702699)) (node (lf 14027432081) (lf 108861718052886) (lf 14027432081) (lf 14027432081)) (lf 3391803)) (node (node (lf 954862087049461892) (lf 12483035194) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669479) (lf 954873080219074632) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825498701903) (lf 130852890460196) (lf 69825498701903) (lf 69825498701903)) (lf 3416479)) (node (node (lf 6375596055) (lf 8486313016404165951532) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 81372987424776) (lf 15235375299) (lf 15235375299)) (node (lf 66527500738633) (lf 8781541999571487998020) (lf 66527500738633) (lf 66527500738633)) (lf 98960341893127))) (node (node (node (lf 11074117765) (lf 125352782102539) (lf 11074117765) (lf 11074117765)) (node (lf 12416508041) (lf 963869282746941492) (lf 12416508041) (lf 12416508041)) (node (lf 14698520779) (lf 130851279847436) (lf 14698520779) (lf 14698520779)) (lf 3178765)) (node (node (lf 3288473613) (lf 83571340214296) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 900822186498523194) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 7453250302382673575962) (lf 14698569875) (lf 14698569875)) (lf 3293511)) (node (node (lf 118209782145171) (lf 116561655005256) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622745) (lf 963882476886474828) (lf 12416622745) (lf 12416622745)) (node (lf 193520556703776) (lf 11409358890) (lf 193520556703776) (lf 193520556703776)) (lf 963853892201398296)) (node (node (lf 53330676293657) (lf 837764096744439852) (lf 53330676293657) (lf 53330676293657)) (node (lf 112713432342661) (lf 7674566185375712411656) (lf 112713432342661) (lf 112713432342661)) (lf 1648378493358686254) (lf 981884780365135883))) (node (node (node (lf 9740205138888510980100) (lf 10201530392) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745468587) (lf 8043618185729653817398) (lf 11745468587) (lf 11745468587)) (node (lf 114362968260748) (lf 108861583835156) (lf 114362968260748) (lf 114362968260748)) (lf 3277079)) (node (node (lf 14027202705) (lf 11543707692) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 1035930177333149754) (lf 12550840499) (lf 12550840499)) (node (lf 12618104422856248672326) (lf 91270202834976) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3490135)) (node (node (lf 101715094462613) (lf 119860995244116) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564735) (lf 1026937271729553492) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 104465953521726) (lf 7047258149) (lf 7047258149)) (lf 1138752)) (node (node (lf 12013838499) (lf 918828888426643500) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 12349145096) (lf 56630687899719) (lf 56630687899719)) (lf 2023635) (lf 1026922976333217803)))) (node (node (node (node (lf 548899) (lf 112159246712908) (lf 548899) (lf 548899)) (node (lf 12148056197) (lf 819754094670823476) (lf 12148056197) (lf 12148056197)) (node (lf 57729259987013) (lf 7305586270103599759372) (lf 57729259987013) (lf 57729259987013)) (lf 135805122822326)) (node (node (lf 95117487743109) (lf 8412535036313332006936) (lf 95117487743109) (lf 95117487743109)) (node (lf 792728653582860428) (lf 918834387998048310) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 7453250300183650320406) (lf 14966972615) (lf 14966972615)) (lf 3244337)) (node (node (lf 83418980840614172431630340) (lf 117659958689846) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101167217803412) (lf 125351037239360) (lf 101167217803412) (lf 101167217803412)) (node (lf 122610245001371) (lf 122056528871456) (lf 122610245001371) (lf 122610245001371)) (lf 3391859)) (node (node (lf 981886983952621706) (lf 126459138850916) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4765294659) (lf 119855224127578) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941383) (lf 107764890763326) (lf 135805726941383) (lf 135805726941383)) (lf 819749693805658123))) (node (node (node (lf 872488965) (lf 119855828107354) (lf 872488965) (lf 872488965)) (node (lf 12282290339) (lf 7527172400960118521908) (lf 12282290339) (lf 12282290339)) (node (lf 936859236700815496) (lf 855785093665898508) (lf 936859236700815496) (lf 936859236700815496)) (lf 3318163)) (node (node (lf 1302667) (lf 8412634115505134338072) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 900822184887844922) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 6125039693076896153626) (lf 5839167571) (lf 5839167571)) (lf 3309887)) (node (node (lf 30238650343447) (lf 12483280954) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322663) (lf 963880279876485192) (lf 135802505322663) (lf 135802505322663)) (node (lf 105784551419033653416149022) (lf 999900283486847014) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3441023)) (node (node (lf 12819112095) (lf 7379517379178834346028) (lf 12819112095) (lf 12819112095)) (node (lf 46734412161093) (lf 7010438362724686807048) (lf 46734412161093) (lf 46734412161093)) (node (lf 15235375275) (lf 130855037943876) (lf 15235375275) (lf 15235375275)) (lf 963869285364187188))) (node (node (node (lf 13221798021) (lf 94568200896536) (lf 13221798021) (lf 13221798021)) (node (lf 12416589961) (lf 1026919677798645812) (lf 12416589961) (lf 12416589961)) (node (lf 8043708269824413548682) (lf 828750302298767380) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3293453)) (node (node (lf 3288604689) (lf 98967589650476) (lf 3288604689) (lf 3288604689)) (node (lf 1450159) (lf 918836585008037946) (lf 1450159) (lf 1450159)) (node (lf 1531270608053633044) (lf 855785094605422618) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195211)) (node (node (lf 7896026202252887867526) (lf 125357748158536) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1414164371814629418) (lf 1026932871938179148) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789635) (lf 104465416306736) (lf 15369789635) (lf 15369789635)) (lf 83571944439832)) (node (node (lf 88521290481808) (lf 954857684640202796) (lf 88521290481808) (lf 88521290481808)) (node (lf 125908377247941) (lf 90169080578056) (lf 125908377247941) (lf 125908377247941)) (lf 16040911023) (lf 100064887291958))) (node (node (node (lf 10268844169) (lf 7379472332187444281368) (lf 10268844169) (lf 10268844169)) (node (lf 11745452195) (lf 837769594302578742) (lf 11745452195) (lf 11745452195)) (node (lf 5436465223) (lf 5903651740395191353366) (lf 5436465223) (lf 5436465223)) (lf 3195163)) (node (node (lf 5570207763) (lf 12080119860) (lf 5570207763) (lf 5570207763)) (node (lf 12282388643) (lf 1026930672914726976) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068487) (lf 96767761055776) (lf 135804653068487) (lf 135804653068487)) (lf 3211615)) (node (node (lf 6789122479188201341064) (lf 14228062292) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823350956087) (lf 981902374564741206) (lf 69823350956087) (lf 69823350956087)) (node (lf 125909316706469) (lf 13154844740) (lf 125909316706469) (lf 125909316706469)) (lf 14227767307)) (node (node (lf 15235080355) (lf 8412670155297269645356) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768226848774) (lf 7305766411889671651336) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1728691) (lf 117656804573248)))) (node (node (node (node (lf 1204357) (lf 1035944471588290644) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 7896044232040197341236) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259986953) (lf 828747003226963980) (lf 57729259986953) (lf 57729259986953)) (lf 25233924200)) (node (node (lf 774698310208405636) (lf 8412553050711841521688) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719403) (lf 963870383869182006) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 12349259798) (lf 1712209) (lf 1712209)) (lf 3424565)) (node (node (lf 99516071190661) (lf 126456051843126) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512784544503578662) (lf 125352379449408) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060489179290) (lf 93469494558756) (lf 122060489179290) (lf 122060489179290)) (lf 3408249)) (node (node (lf 2214846491) (lf 15436071014) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 126451891093600) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846502) (lf 111063425695806) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 918828887084204043))) (node (node (node (lf 1409392645) (lf 8053850119) (lf 1409392645) (lf 1409392645)) (node (lf 15503646887) (lf 7896125296833490157620) (lf 15503646887) (lf 15503646887)) (node (lf 114362699776136) (lf 7305793435686459179020) (lf 114362699776136) (lf 114362699776136)) (lf 3547567)) (node (node (lf 1695879) (lf 963853889584152600) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 981886979388473402) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 7305631313796454940698) (lf 14430150867) (lf 14430150867)) (lf 3440961)) (node (node (lf 84023517546408279848181766) (lf 14362001472) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651925158) (lf 109959216627784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610177982622) (lf 108862791794726) (lf 122610177982622) (lf 122610177982622)) (lf 9060679691)) (node (node (lf 14966579355) (lf 819749696624312364) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342723) (lf 6125012661583527231496) (lf 112713432342723) (lf 112713432342723)) (node (lf 15168258218) (lf 122059079008326) (lf 15168258218) (lf 15168258218)) (lf 1026919677798285323))) (node (node (node (lf 319495) (lf 10201071640) (lf 319495) (lf 319495)) (node (lf 101166211170440) (lf 1026919679140855860) (lf 101166211170440) (lf 101166211170440)) (node (lf 5167996941) (lf 93468420816916) (lf 5167996941) (lf 5167996941)) (lf 3260687)) (node (node (lf 10805715085) (lf 109962706092076) (lf 10805715085) (lf 10805715085)) (node (lf 1450129) (lf 8486466146488078221370) (lf 1450129) (lf 1450129)) (node (lf 14295908500) (lf 8781587012478017601562) (lf 14295908500) (lf 14295908500)) (lf 3211601)) (node (node (lf 18143619768341) (lf 116561923440716) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911276715) (lf 1026932873683042380) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504007331) (lf 114361021104176) (lf 15504007331) (lf 15504007331)) (lf 12080021515)) (node (node (lf 88521290481808) (lf 94566053576748) (lf 88521290481808) (lf 88521290481808)) (node (lf 8412670172896167502018) (lf 8781397851398063046664) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1712305) (lf 954865381221548043))) (node (node (node (lf 1138699) (lf 774702705234247704) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 963870381587300406) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 7305604289999667413014) (lf 6375989323) (lf 6375989323)) (lf 3178785)) (node (node (lf 12013707411) (lf 117659824472116) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 112156629106752) (lf 1482805) (lf 1482805)) (node (lf 999917328870719638) (lf 999900283084193824) (lf 999917328870719638) (lf 999917328870719638)) (lf 3440993)) (node (node (lf 828750302635278472) (lf 125358687682646) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 96111964126363120197550110) (lf 1026938371241181270) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369535652) (lf 108864000032838) (lf 15369535652) (lf 15369535652)) (lf 14630871130)) (node (node (lf 1351717) (lf 963864886311043116) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 855758702970912776) (lf 118211393167559) (lf 118211393167559)) (lf 8121147495) (lf 9329164352))))) (node (node (node (node (node (lf 155653) (lf 109960223506504) (lf 155653) (lf 155653)) (node (lf 12148056227) (lf 94566053838892) (lf 12148056227) (lf 12148056227)) (node (lf 7896134315035445444742) (lf 114358336749576) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8523800631)) (node (node (lf 1155211) (lf 810731502253277208) (lf 1155211) (lf 1155211)) (node (lf 3288703013) (lf 100063611715638) (lf 3288703013) (lf 3288703013)) (node (lf 14027448523) (lf 7010483406417541988374) (lf 14027448523) (lf 14027448523)) (lf 3260711)) (node (node (lf 12013756563) (lf 12080578612) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740181) (lf 963886874261880896) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794139) (lf 8781505950983259668512) (lf 1794139) (lf 1794139)) (lf 3359079)) (node (node (lf 85232590957989897410068490) (lf 126458467762266) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015844192414) (lf 1035947767908532314) (lf 105015844192414) (lf 105015844192414)) (node (lf 61029808136231) (lf 14899675230) (lf 61029808136231) (lf 61029808136231)) (lf 15435874315))) (node (node (node (lf 1204363) (lf 117656804655190) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 837768494790950964) (lf 56628540203047) (lf 56628540203047)) (node (lf 12101532530700077023300) (lf 87970325725196) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 1720444884026638398)) (node (node (lf 253963) (lf 83569326686232) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 100063611977782) (lf 4228243495) (lf 4228243495)) (node (lf 14027448521) (lf 8191210135125922136086) (lf 14027448521) (lf 14027448521)) (lf 3424567)) (node (node (lf 954846693886673028) (lf 112162668904506) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015777091735) (lf 918844281589432392) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690034767) (lf 108862657576996) (lf 53332690034767) (lf 53332690034767)) (lf 3539321)) (node (node (lf 4228112411) (lf 7822230229749414133804) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 126452293894246) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755045) (lf 130854635290686) (lf 66527500755045) (lf 66527500755045)) (lf 94567329103916))) (node (node (node (lf 11074084997) (lf 125353386246244) (lf 11074084997) (lf 11074084997)) (node (lf 11208532105) (lf 954862083492184116) (lf 11208532105) (lf 11208532105)) (node (lf 13893214411) (lf 8781541968785162420236) (lf 13893214411) (lf 13893214411)) (lf 3260681)) (node (node (lf 1187857) (lf 981868290106933272) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 102263037624378) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134467) (lf 8191102050933888303130) (lf 14430134467) (lf 14430134467)) (lf 3162439)) (node (node (lf 118208171548823) (lf 983104) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639157) (lf 8412670172889455689804) (lf 12416639157) (lf 12416639157)) (node (lf 193520556818512) (lf 12349423658) (lf 193520556818512) (lf 193520556818512)) (lf 900803497418096664)) (node (node (lf 1318945) (lf 7822257251347178405932) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 828750301493461000) (lf 125908377182403) (lf 125908377182403)) (node (lf 1957999) (lf 13959495760) (lf 1957999) (lf 1957999)) (lf 918834384642424843))) (node (node (node (lf 1630343) (lf 10201333784) (lf 1630343) (lf 1630343)) (node (lf 10994466657705893576714) (lf 7527109351664846848054) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912724033677) (lf 909828289731313684) (lf 114912724033677) (lf 114912724033677)) (lf 3162391)) (node (node (lf 14026940553) (lf 11543511084) (lf 14026940553) (lf 14026940553)) (node (lf 3557187603) (lf 102263037886522) (lf 3557187603) (lf 3557187603)) (node (lf 52232641470487) (lf 90170691190816) (lf 52232641470487) (lf 52232641470487)) (lf 3539285)) (node (node (lf 1261025489527685128) (lf 126457528238156) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 104466155389082) (lf 963886874932985940) (lf 104466155389082) (lf 104466155389082)) (node (lf 6778806341) (lf 936853188446388286) (lf 6778806341) (lf 6778806341)) (lf 12483387450)) (node (node (lf 6644097059) (lf 900814491930394668) (lf 6644097059) (lf 6644097059)) (node (lf 8412670172896167501956) (lf 882806691161735176) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 679987) (lf 102261024309255)))) (node (node (node (node (lf 286731) (lf 112156629106699) (lf 286731) (lf 286731)) (node (lf 12148121765) (lf 1035922480349102124) (lf 12148121765) (lf 12148121765)) (node (lf 8486466157489704943750) (lf 81373255860236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16577781975)) (node (node (lf 9887652990688889487364) (lf 6863008534118911098904) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292621) (lf 7822338321638029361206) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 738672809240461334) (lf 13893198023) (lf 13893198023)) (lf 3326251)) (node (node (lf 46732801122323) (lf 109963377180726) (lf 46732801122323) (lf 46732801122323)) (node (lf 101167217918100) (lf 117654187327552) (lf 101167217918100) (lf 101167217918100)) (node (lf 1558295504352788506) (lf 8191246169420499304480) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3342703)) (node (node (lf 120409073868947) (lf 15435874400) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028272) (lf 1026940570264436826) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143526599) (lf 1071978769453793374) (lf 131407143526599) (lf 131407143526599)) (lf 1138808))) (node (node (node (lf 1597587) (lf 117656804900950) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109417990) (lf 1026919677798383668) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 110514274869385) (lf 765688909446594572) (lf 110514274869385) (lf 110514274869385)) (lf 3227907)) (node (node (lf 1302673) (lf 8412616101106624823320) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 1026920779055136822) (lf 11879702695) (lf 11879702695)) (node (lf 14027399313) (lf 891795196571336726) (lf 14027399313) (lf 14027399313)) (lf 3440955)) (node (node (lf 954862087250813060) (lf 125356808634426) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135802102669463) (lf 954873080621727816) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825498701855) (lf 792724800862027814) (lf 69825498701855) (lf 69825498701855)) (lf 3359103)) (node (node (lf 6375858207) (lf 810742499382820908) (lf 6375858207) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 666607518621007880) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040878283) (lf 111063828348996) (lf 16040878283) (lf 16040878283)) (lf 98960341893131))) (node (node (node (lf 13221601413) (lf 126452897874022) (lf 13221601413) (lf 13221601413)) (node (lf 12416589989) (lf 963869284760207412) (lf 12416589989) (lf 12416589989)) (node (lf 13893198019) (lf 828744804740546580) (lf 13893198019) (lf 13893198019)) (lf 3195149)) (node (node (lf 2214731785) (lf 1026904285978066968) (lf 2214731785) (lf 2214731785)) (node (lf 1369129474381430800) (lf 900822188511789114) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1744981) (lf 828759098794573850) (lf 1744981) (lf 1744981)) (lf 3342663)) (node (node (lf 118209782210711) (lf 117661166649416) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717040857240) (lf 8412679180088710447180) (lf 101717040857240) (lf 101717040857240)) (node (lf 6913040483) (lf 12349472816) (lf 6913040483) (lf 6913040483)) (lf 1026904286984699928)) (node (node (lf 53330676293649) (lf 837764097147093036) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377215173) (lf 87970057289736) (lf 125908377215173) (lf 125908377215173)) (lf 1958119) (lf 100062001020935))) (node (node (node (lf 9740205143287027277830) (lf 10201579544) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 102815948431523) (lf 837769592691966006) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713499443340) (lf 114359142055956) (lf 112713499443340) (lf 112713499443340)) (lf 3293463)) (node (node (lf 7674638256168252833928) (lf 11543756844) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148170915) (lf 102263038083130) (lf 12148170915) (lf 12148170915)) (node (lf 12618104422856248672278) (lf 8191102054232423186464) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3359067)) (node (node (lf 101715094462601) (lf 14227865684) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356244535) (lf 1035944470984310868) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731139018789) (lf 1071961177267748926) (lf 57731139018789) (lf 57731139018789)) (lf 13422362631)) (node (node (lf 15235063971) (lf 8412634126500250615852) (lf 15235063971) (lf 15235063971)) (node (lf 56630687883331) (lf 999900281473581064) (lf 56630687883331) (lf 56630687883331)) (lf 2023603) (lf 102263910547514)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112158642372619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 8412535051706494795828) (lf 15369412773) (lf 15369412773)) (node (lf 40136939708425) (lf 82472767504396) (lf 40136939708425) (lf 40136939708425)) (lf 206716307161192)) (node (node (lf 112709673787525) (lf 819738703521300504) (lf 112709673787525) (lf 112709673787525)) (node (lf 96768634470540) (lf 954863185017077814) (lf 96768634470540) (lf 96768634470540)) (node (lf 16040714439) (lf 7010555464011580047382) (lf 16040714439) (lf 16040714439)) (lf 3309873)) (node (node (lf 99516071190675) (lf 119858981978166) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 8053850176) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 10738270240) (lf 120410684874907) (lf 120410684874907)) (lf 3424627)) (node (node (lf 981886983751221386) (lf 15301804132) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5033730115) (lf 1035953265466703968) (lf 5033730115) (lf 5033730115)) (node (lf 131407143297191) (lf 7674737351848366751806) (lf 131407143297191) (lf 131407143297191)) (lf 837764092583575563))) (node (node (node (lf 1409359877) (lf 119855828156506) (lf 1409359877) (lf 1409359877)) (node (lf 15503515811) (lf 8412616116499787612212) (lf 15503515811) (lf 15503515811)) (node (lf 936859236700815496) (lf 12349177868) (lf 936859236700815496) (lf 936859236700815496)) (lf 3326211)) (node (node (lf 1433739) (lf 918817894920978456) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 918836583665762362) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 6272613645666841002010) (lf 6107603027) (lf 6107603027)) (lf 3350935)) (node (node (lf 47832447000599) (lf 13422362688) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322647) (lf 981894676372734024) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245099727) (lf 7305766428382346068006) (lf 122610245099727) (lf 122610245099727)) (lf 3506559)) (node (node (lf 14966595743) (lf 7527091331768779194412) (lf 14966595743) (lf 14966595743)) (node (lf 55531042054213) (lf 82472499068936) (lf 55531042054213) (lf 55531042054213)) (node (lf 15973761226) (lf 111063962566726) (lf 15973761226) (lf 15973761226)) (lf 981883680853491723))) (node (node (node (lf 1105927) (lf 98966247473176) (lf 1105927) (lf 1105927)) (node (lf 828759099600830600) (lf 1035926877187604532) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1679437) (lf 87970862596116) (lf 1679437) (lf 1679437)) (lf 3162383)) (node (node (lf 5436088337) (lf 100067101294636) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 918836586618650682) (lf 11879686289) (lf 11879686289)) (node (lf 186922681532436) (lf 12349292570) (lf 186922681532436) (lf 186922681532436)) (lf 3293515)) (node (node (lf 7896026205551489900678) (lf 126457259802696) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1414164371814629402) (lf 112158239883340) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789603) (lf 107763951239216) (lf 15369789603) (lf 15369789603)) (lf 83571339624459)) (node (node (lf 88521290481808) (lf 94564442964012) (lf 88521290481808) (lf 88521290481808)) (node (lf 117111747289221) (lf 738665112659066888) (lf 117111747289221) (lf 117111747289221)) (lf 1958097) (lf 900822189115768890))) (node (node (node (lf 13490069641) (lf 7527046284777389129752) (lf 13490069641) (lf 13490069641)) (node (lf 12550791339) (lf 900819985864589366) (lf 12550791339) (lf 12550791339)) (node (lf 6376005711) (lf 6125012669280108625942) (lf 6376005711) (lf 6376005711)) (lf 3244315)) (node (node (lf 1812127763) (lf 109963242962996) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 109959216431168) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068439) (lf 792721502327144480) (lf 135804653068439) (lf 135804653068439)) (lf 3318163)) (node (node (lf 720660063086346376) (lf 14228111444) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823350956079) (lf 1026938369496318038) (lf 69823350956079) (lf 69823350956079)) (node (lf 15369781444) (lf 936857586492899398) (lf 15369781444) (lf 15369781444)) (lf 14362402902)) (node (node (lf 12013887651) (lf 954857687056285740) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 7674701293364533772296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 135255098540210) (lf 119855827861568)))) (node (node (node (node (lf 1335429) (lf 116557293224020) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 8043618184630142189620) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874309) (lf 7305604284502109274124) (lf 57729796874309) (lf 57729796874309)) (lf 69826438225983)) (node (node (lf 918813498284261508) (lf 837753101628162072) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288719399) (lf 963870384271835190) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 999900282413105174) (lf 53331750395977) (lf 53331750395977)) (lf 3506485)) (node (node (lf 117108257235077) (lf 12214796342) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512784544503578646) (lf 125352782102592) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410617757850) (lf 96768029491236) (lf 120410617757850) (lf 120410617757850)) (lf 3424633)) (node (node (lf 2214846487) (lf 1032312) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 126452293746784) (lf 13624713411) (lf 13624713411)) (node (lf 1071983720075411622) (lf 114361960628286) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 918828891312324652))) (node (node (node (lf 2483200005) (lf 9060679776) (lf 2483200005) (lf 2483200005)) (node (lf 127005875298467) (lf 918833286473154612) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 107761535320076) (lf 1663051) (lf 1663051)) (lf 3383707)) (node (node (lf 1433759) (lf 8412679151501408124952) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 102261024358458) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 7453205266386399789082) (lf 14698586323) (lf 14698586323)) (lf 3506497)) (node (node (lf 84023517546408279781031942) (lf 14630469696) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 109959619280968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610177917086) (lf 122056931524646) (lf 122610177917086) (lf 122610177917086)) (lf 10201653272)) (node (node (lf 12819095703) (lf 819749698234925100) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853827) (lf 6272586614173472079880) (lf 117111478853827) (lf 117111478853827)) (node (lf 130857051963562) (lf 13288407110) (lf 130857051963562) (lf 130857051963562)) (lf 98964502642699))) (node (node (node (lf 581639) (lf 109961363914776) (lf 581639) (lf 581639)) (node (lf 101166882275464) (lf 1026919679543509044) (lf 101166882275464) (lf 101166882275464)) (node (lf 5167947789) (lf 828759098391920660) (lf 5167947789) (lf 5167947789)) (lf 3293455)) (node (node (lf 11879456909) (lf 112161729380396) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 963872583295090746) (lf 1466419) (lf 1466419)) (node (lf 117112082825364) (lf 122056126218266) (lf 117112082825364) (lf 117112082825364)) (lf 3375445)) (node (node (lf 13745439023113) (lf 117661435084876) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911211163) (lf 1035940072535146572) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859779) (lf 122057602613296) (lf 1859779) (lf 1859779)) (lf 12214919222)) (node (node (lf 10805772432) (lf 94566456229932) (lf 10805772432) (lf 10805772432)) (node (lf 7822338331541218279556) (lf 7010555456314998652936) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15973613744) (lf 963872583899070522))) (node (node (node (lf 106507) (lf 774702706844860440) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 981884780365217846) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 7453178242589612261398) (lf 7449731147) (lf 7449731147)) (lf 3244321)) (node (node (lf 14161191059) (lf 119858847760436) (lf 14161191059) (lf 14161191059)) (node (lf 29140480991253) (lf 1026932871938015296) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951382) (lf 101165808025632) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3490145)) (node (node (lf 828750302635262088) (lf 126458199326806) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 96114251522628260181950494) (lf 1035945570093285462) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1892455) (lf 13557497930) (lf 1892455) (lf 1892455)) (lf 1106016)) (node (node (lf 55528894275619) (lf 963864886713696300) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007486189767) (lf 107761266884616) (lf 127007486189767) (lf 127007486189767)) (lf 8121147479) (lf 963880280480464968))))) (node (node (node (node (node (lf 286725) (lf 963882479503720524) (lf 286725) (lf 286725)) (node (lf 15369281699) (lf 94566456492076) (lf 15369281699) (lf 15369281699)) (node (lf 8486430125394151096454) (lf 122054918258696) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7986798679)) (node (node (lf 1269899) (lf 8412526029114077249560) (lf 1269899) (lf 1269899)) (node (lf 3288702989) (lf 100064014368822) (lf 3288702989) (lf 3288702989)) (node (lf 14027448519) (lf 87970996813846) (lf 14027448519) (lf 14027448519)) (lf 3309863)) (node (node (lf 14161240211) (lf 12080627764) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 116554675683392) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909840411) (lf 107762877497376) (lf 52232909840411) (lf 52232909840411)) (lf 3457383)) (node (node (lf 102815008776339) (lf 14630715482) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015844126878) (lf 119854821277786) (lf 105015844126878) (lf 105015844126878)) (node (lf 65427854647335) (lf 1507432) (lf 65427854647335) (lf 65427854647335)) (lf 15436177510))) (node (node (node (lf 1335435) (lf 1026938371845161046) (lf 1335435) (lf 1335435)) (node (lf 10846928735012479320070) (lf 963869282075672628) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12101532526851584983048) (lf 6272631652368769122316) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 3187075)) (node (node (lf 81605370723245044590002182) (lf 1026904284635594776) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 100064014630966) (lf 7449468967) (lf 7449468967)) (node (lf 14027432137) (lf 855766399552307222) (lf 14027432137) (lf 14027432137)) (lf 3522871)) (node (node (lf 954862087250813074) (lf 116560715481146) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 135802505339063) (lf 8412634141893413404744) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825498701915) (lf 122056797306916) (lf 69825498701915) (lf 69825498701915)) (lf 3187075)) (node (node (lf 6375596059) (lf 7896017206044386557996) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 76974940848136) (lf 15235342531) (lf 15235342531)) (node (lf 57731273498697) (lf 7453376426261984362564) (lf 57731273498697) (lf 57731273498697)) (lf 819754091852234763))) (node (node (node (lf 13221568645) (lf 125353654681700) (lf 13221568645) (lf 13221568645)) (node (lf 12416589991) (lf 954862085505450036) (lf 12416589991) (lf 12416589991)) (node (lf 120410282221763) (lf 122055186694156) (lf 120410282221763) (lf 120410282221763)) (lf 3293449)) (node (node (lf 1140957193) (lf 1026904284635856920) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 7527172404258653405242) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134419) (lf 6494019610548032061466) (lf 14430134419) (lf 14430134419)) (lf 3211591)) (node (node (lf 118209782161559) (lf 1032256) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107974297) (lf 954875279242330188) (lf 101717107974297) (lf 101717107974297)) (node (lf 193520556818464) (lf 104465013653546) (lf 193520556818464) (lf 193520556818464)) (lf 918817895927611416)) (node (node (lf 53330676293663) (lf 7896044227642150830124) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111747322053) (lf 7010483398720960593928) (lf 117111747322053) (lf 117111747322053)) (node (lf 69826438291535) (lf 14899019870) (lf 69826438291535) (lf 69826438291535)) (lf 954863182198259723))) (node (node (node (lf 1122313) (lf 125354526933016) (lf 1122313) (lf 1122313)) (node (lf 10994520702000933650442) (lf 7822257256844736544822) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114362968260804) (lf 12349243412) (lf 114362968260804) (lf 114362968260804)) (lf 3211543)) (node (node (lf 11879587985) (lf 125355869110316) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 1026922977675739194) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 738678306798600224) (lf 47834326425623) (lf 47834326425623)) (lf 3359063)) (node (node (lf 1261025489527668744) (lf 13691191372) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 102816283967642) (lf 981901273442500692) (lf 102816283967642) (lf 102816283967642)) (node (lf 6778806309) (lf 12752191550) (lf 6778806309) (lf 6778806309)) (lf 1105984)) (node (node (lf 11208532131) (lf 7822338316140471222316) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 891813890416492552) (lf 1630279) (lf 1630279)) (lf 1666396739890462770) (lf 102261024309259)))) (node (node (node (node (lf 548875) (lf 1026932871938015243) (lf 548875) (lf 548875)) (node (lf 11611185285) (lf 94566456688684) (lf 11611185285) (lf 11611185285)) (node (lf 1646665) (lf 5903633720499123699724) (lf 1646665) (lf 1646665)) (lf 16577781943)) (node (node (lf 9887797105876965343236) (lf 819738699360550936) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318390243469) (lf 918834385984782390) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 7010510428015306260502) (lf 14966972619) (lf 14966972619)) (lf 3178801)) (node (node (lf 46732801155093) (lf 112162400469046) (lf 46732801155093) (lf 46732801155093)) (node (lf 828761849185206420) (lf 117656200593472) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610245066955) (lf 891800694129475616) (lf 122610245066955) (lf 122610245066955)) (lf 3482023)) (node (node (lf 837756402512576650) (lf 983136) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 175926223028256) (lf 1035947769116541018) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407143526567) (lf 7305793463174249873470) (lf 131407143526567) (lf 131407143526567)) (lf 1106046))) (node (node (node (lf 1597603) (lf 117656200593419) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 1035926877187342388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614601) (lf 7305703363693911605260) (lf 114912455614601) (lf 114912455614601)) (lf 3252619)) (node (node (lf 1433745) (lf 900803496411463704) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 1035927978309894198) (lf 12819243183) (lf 12819243183)) (node (lf 941365585509941392) (lf 122055857782806) (lf 941365585509941392) (lf 941365585509941392)) (lf 3522875)) (node (node (lf 1237015) (lf 126456320278586) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 8043744296414825070664) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364451415) (lf 855785095410728998) (lf 69825364451415) (lf 69825364451415)) (lf 3383707)) (node (node (lf 10805829787) (lf 6863008545114027376684) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 5903633718300100444168) (lf 1613893) (lf 1613893)) (node (lf 16040878251) (lf 114362363281476) (lf 16040878251) (lf 16040878251)) (lf 918833285130780683))) (node (node (node (lf 11074183301) (lf 126452897923174) (lf 11074183301) (lf 11074183301)) (node (lf 11879620745) (lf 981883681256456244) (lf 11879620745) (lf 11879620745)) (node (lf 14698537163) (lf 82473304375316) (lf 14698537163) (lf 14698537163)) (lf 3244301)) (node (node (lf 3288473609) (lf 1026904286380720152) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 7822338323837052616762) (lf 11879702701) (lf 11879702701)) (node (lf 186922681647172) (lf 7305703371390492999706) (lf 186922681647172) (lf 186922681647172)) (lf 3457353)) (node (node (lf 6715326495144419672198) (lf 119860189937736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1531963) (lf 963882478497087564) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 999900284157935664) (lf 15504023779) (lf 15504023779)) (lf 1035911486239457304)) (node (node (lf 10625612834976808763408) (lf 900814488306450476) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 117111478853765) (lf 8191075019440519381000) (lf 117111478853765) (lf 117111478853765)) (lf 1958095) (lf 1026920777309929483))) (node (node (node (lf 10268778629) (lf 6641602569237720039448) (lf 10268778629) (lf 10268778629)) (node (lf 11611234467) (lf 8412553067204515938358) (lf 11611234467) (lf 11611234467)) (node (lf 114362968211596) (lf 122055723565076) (lf 114362968211596) (lf 114362968211596)) (lf 3326231)) (node (node (lf 1204243) (lf 100067638165556) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 918844280247222336) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419007622332438) (lf 747685506053357600) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3391835)) (node (node (lf 101715631349909) (lf 125358553464916) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738356244511) (lf 8412697199984778100822) (lf 35738356244511) (lf 35738356244511)) (node (lf 6778560549) (lf 891820490707484740) (lf 6778560549) (lf 6778560549)) (lf 13690830855)) (node (node (lf 11476983971) (lf 918828890037256236) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 101164197412872) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1859795) (lf 109960223064128)))) (node (node (node (node (lf 1106053) (lf 116557293027412) (lf 1106053) (lf 1106053)) (node (lf 15369281669) (lf 819754096684089396) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874311) (lf 6125012663782550487052) (lf 57729796874311) (lf 57729796874311)) (lf 206716307161192)) (node (node (lf 112711552868493) (lf 837753097870065688) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119165653132) (lf 963870382258569270) (lf 95119165653132) (lf 95119165653132)) (node (lf 16040845519) (lf 96767089967126) (lf 16040845519) (lf 16040845519)) (lf 3375413)) (node (node (lf 117108257235091) (lf 12214599734) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307581975) (lf 8456503360) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244874) (lf 130852622024736) (lf 122060489244874) (lf 122060489244874)) (lf 3252619)) (node (node (lf 8043618172539877081226) (lf 15301853284) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033746499) (lf 125352379449440) (lf 5033746499) (lf 5033746499)) (node (lf 135805189808295) (lf 108864402407486) (lf 135805189808295) (lf 135805189808295)) (lf 900814492534374444))) (node (node (node (lf 2483101701) (lf 119855223881739) (lf 2483101701) (lf 2483101701)) (node (lf 12282355879) (lf 900818889574252596) (lf 12282355879) (lf 12282355879)) (node (lf 110514207752328) (lf 101164465848332) (lf 110514207752328) (lf 110514207752328)) (lf 3449251)) (node (node (lf 1695883) (lf 954846691940007960) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 954865381221597242) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 828750302701420570) (lf 6107619411) (lf 6107619411)) (lf 3375425)) (node (node (lf 84022336846697872777953286) (lf 13690830912) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135801968320663) (lf 981894678385999944) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245099679) (lf 8191210143922015158310) (lf 122610245099679) (lf 122610245099679)) (lf 3539327)) (node (node (lf 10671579287) (lf 7822239236948668891180) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021381) (lf 675614717875765256) (lf 55531042021381) (lf 55531042021381)) (node (lf 15973761194) (lf 909835983359918150) (lf 15973761194) (lf 15973761194)) (lf 98962489376775))) (node (node (node (lf 73735) (lf 100065759117336) (lf 73735) (lf 73735)) (node (lf 101166882275492) (lf 98964503003188) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388921925) (lf 720657311219318804) (lf 44535388921925) (lf 44535388921925)) (lf 3211535)) (node (node (lf 5436219409) (lf 102266124582956) (lf 5436219409) (lf 5436219409)) (node (lf 1450157) (lf 954865382027067450) (lf 1450157) (lf 1450157)) (node (lf 117112149942421) (lf 8191246166121964421146) (lf 117112149942421) (lf 117112149942421)) (lf 3342667)) (node (node (lf 7896026205551422750854) (lf 13422755912) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414164371814563866) (lf 8486529206778466173004) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1892579) (lf 108863462883376) (lf 1892579) (lf 1892579)) (lf 11543085067)) (node (node (lf 10805821592) (lf 1026915279751872556) (lf 10805821592) (lf 10805821592)) (node (lf 125907840311429) (lf 7305658325498614562824) (lf 125907840311429) (lf 125907840311429)) (lf 1958065) (lf 900822184887795723))) (node (node (node (lf 13490135177) (lf 7822194189957278826520) (lf 13490135177) (lf 13490135177)) (node (lf 12550758563) (lf 918834384642506806) (lf 12550758563) (lf 12550758563)) (node (lf 7449747535) (lf 6272586621870053474326) (lf 7449747535) (lf 7449747535)) (lf 3277083)) (node (node (lf 10134659219) (lf 112162266251316) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 109959619084352) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 855785095008075808) (lf 135804116066455) (lf 135804116066455)) (lf 3375457)) (node (node (lf 828750302635278484) (lf 119861129461846) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 69823350956063) (lf 1035945568885276758) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369781412) (lf 13289062470) (lf 15369781412) (lf 15369781412)) (lf 14630469639)) (node (node (lf 15235113123) (lf 954857687458938924) (lf 15235113123) (lf 15235113123)) (node (lf 118210990497987) (lf 104462731952136) (lf 118210990497987) (lf 118210990497987)) (lf 2023543) (lf 126452897726528)))) (node (node (node (node (lf 1597573) (lf 116557293273172) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 837768493180338228) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 7453178237092054122508) (lf 44535120437257) (lf 44535120437257)) (lf 1720444884563640414)) (node (node (lf 7527046280383705464964) (lf 837753102030815256) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 981884780768084022) (lf 4228259887) (lf 4228259887)) (node (lf 53331750395921) (lf 101165136936982) (lf 53331750395921) (lf 53331750395921)) (lf 3522869)) (node (node (lf 117110136316053) (lf 12214845494) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512784544503480342) (lf 126452293746752) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 999919527894007962) (lf 855785095276511268) (lf 999919527894007962) (lf 999919527894007962)) (lf 3449251)) (node (node (lf 4228128799) (lf 810742495222071340) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 8456700000) (lf 14161584323) (lf 14161584323)) (node (lf 1108012517094375590) (lf 936853183077679166) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 981879282806915083))) (node (node (node (lf 4630683653) (lf 8053850123) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 8486421107193269551156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 7453376395475658784780) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3178761)) (node (node (lf 1695903) (lf 963853891597418520) (lf 1695903) (lf 1695903)) (node (lf 8781505959783715651750) (lf 1026922976333267002) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916739) (lf 6272640667264605274138) (lf 14295916739) (lf 14295916739)) (lf 3522881)) (node (node (lf 100615582834835) (lf 786496) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 1026930674659786824) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609909481630) (lf 11140923430) (lf 122609909481630) (lf 122609909481630)) (lf 10201686040)) (node (node (lf 14966579351) (lf 819749698637578284) (lf 14966579351) (lf 14966579351)) (node (lf 125907571876035) (lf 7305604282303086018568) (lf 125907571876035) (lf 125907571876035)) (node (lf 827469) (lf 1071965570348154950) (lf 827469) (lf 827469)) (lf 837769590141796363))) (node (node (node (lf 1122439) (lf 112160387203096) (lf 1122439) (lf 1122439)) (node (lf 101166882259080) (lf 1035926878798266420) (lf 101166882259080) (lf 101166882259080)) (node (lf 114912724082885) (lf 96766955749396) (lf 114912724082885) (lf 114912724082885)) (lf 3326223)) (node (node (lf 14026940557) (lf 116559775957036) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 981886979791339578) (lf 3691421747) (lf 3691421747)) (node (lf 117112082825364) (lf 10335617050) (lf 117112082825364) (lf 117112082825364)) (lf 3391829)) (node (node (lf 18143619768329) (lf 119860458373196) (lf 18143619768329) (lf 18143619768329)) (node (lf 102816351084699) (lf 1035940072937799756) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859747) (lf 11812012080) (lf 1859747) (lf 1859747)) (lf 12214255627)) (node (node (lf 2617548835) (lf 7527172396562072010796) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 96766150443016) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 974931) (lf 963872580610506763))) (node (node (node (lf 221195) (lf 774702707247513624) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 100062001102902) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 8781343815899115896854) (lf 6375989319) (lf 6375989319)) (lf 3277089)) (node (node (lf 10403111059) (lf 12080382004) (lf 10403111059) (lf 10403111059)) (node (lf 169328347856932) (lf 1035940071326974016) (lf 169328347856932) (lf 169328347856932)) (node (lf 1108003719927611542) (lf 7305766425083811184672) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3514795)) (node (node (lf 1269787) (lf 14362280022) (lf 1269787) (lf 1269787)) (node (lf 105015911309487) (lf 1035945570495938646) (lf 105015911309487) (lf 105015911309487)) (node (lf 61029942616135) (lf 13960151120) (lf 61029942616135) (lf 61029942616135)) (lf 15301640199)) (node (node (lf 55528894341157) (lf 8412697176895033917484) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023060679) (lf 108860778528776) (lf 127008023060679) (lf 127008023060679)) (lf 8121147447) (lf 109960223260744))))) (node (node (node (node (node (lf 548869) (lf 963882476215304203) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 1026915281094344748) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466154191170060422) (lf 9127657480) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7986798647)) (node (node (lf 1400971) (lf 8486313005409049673752) (lf 1400971) (lf 1400971)) (node (lf 3020201997) (lf 8412616117599299239990) (lf 3020201997) (lf 3020201997)) (node (lf 14966989007) (lf 720658410730946582) (lf 14966989007) (lf 14966989007)) (lf 3195179)) (node (node (lf 7748434236364146507923) (lf 102266795671606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 1026937269984591936) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558297154224275530) (lf 7674737335355692335136) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3285391)) (node (node (lf 120407194820755) (lf 14630764634) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015575691422) (lf 8486529214475047567450) (lf 105015575691422) (lf 105015575691422)) (node (lf 108203214782563847118798886) (lf 15973417070) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 1106040))) (node (node (node (lf 1597579) (lf 1035945571099918422) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 981883680853590068) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12101532530700077006856) (lf 90169349013516) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 3195139)) (node (node (lf 1187979) (lf 83570937298968) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 8486529194683838267446) (lf 7449600047) (lf 7449600047)) (node (lf 114912724066449) (lf 7305793441184017317910) (lf 114912724066449) (lf 114912724066449)) (lf 3359035)) (node (node (lf 7822230218758660702340) (lf 119859250413626) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107859607) (lf 918844283200045128) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701911) (lf 11006705700) (lf 69825498701911) (lf 69825498701911)) (lf 3219847)) (node (node (lf 4228112407) (lf 8412526040109193527340) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 828743704423596040) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755017) (lf 108864805060676) (lf 66527500755017) (lf 66527500755017)) (lf 837768490630152203))) (node (node (node (lf 10000375941) (lf 125352782102535) (lf 10000375941) (lf 10000375941)) (node (lf 11879637129) (lf 8043744285419708792884) (lf 11879637129) (lf 11879637129)) (node (lf 13758980291) (lf 9396092940) (lf 13758980291) (lf 13758980291)) (lf 3326217)) (node (node (lf 2214731789) (lf 83570937561112) (lf 2214731789) (lf 2214731789)) (node (lf 1369121227842879504) (lf 8043681238323460374586) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698569923) (lf 828755800259641370) (lf 14698569923) (lf 14698569923)) (lf 3227975)) (node (node (lf 100615985488019) (lf 112163608428616) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639129) (lf 954875279644983372) (lf 12416639129) (lf 12416639129)) (node (lf 1585320401457250336) (lf 122057199960106) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 954846692946640920)) (node (node (lf 53328528744465) (lf 837764095133827116) (lf 53328528744465) (lf 53328528744465)) (node (lf 125907840344261) (lf 7305631303900850290696) (lf 125907840344261) (lf 125907840344261)) (node (lf 69826438291503) (lf 15972810856) (lf 69826438291503) (lf 69826438291503)) (lf 963870384875814966))) (node (node (node (lf 9739988966106397196292) (lf 126454038577176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102816082665643) (lf 7896044233139708969014) (lf 102816082665643) (lf 102816082665643)) (node (lf 936861435992506508) (lf 101165002719252) (lf 936861435992506508) (lf 936861435992506508)) (lf 3227927)) (node (node (lf 14027071633) (lf 126455380754476) (lf 14027071633) (lf 14027071633)) (node (lf 12282405043) (lf 1026922978078392378) (lf 12282405043) (lf 12282405043)) (node (lf 52232641372183) (lf 7010510433512864399392) (lf 52232641372183) (lf 52232641372183)) (lf 3424599)) (node (node (lf 84122774184073) (lf 13691240524) (lf 84122774184073) (lf 84122774184073)) (node (lf 855786745484361882) (lf 1026937269984690260) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047258181) (lf 999903583229689918) (lf 7047258181) (lf 7047258181)) (lf 524299)) (node (node (lf 11476967587) (lf 8043699245025388494892) (lf 11476967587) (lf 11476967587)) (node (lf 47833655337027) (lf 936849886690279432) (lf 47833655337027) (lf 47833655337027)) (lf 2023651) (lf 102263910301754)))) (node (node (node (node (lf 286739) (lf 1026932874555457612) (lf 286739) (lf 286739)) (node (lf 15369347237) (lf 819754092523339828) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453701) (lf 6493929530858903093260) (lf 44535120453701) (lf 44535120453701)) (lf 16577650871)) (node (node (lf 81000834017446539126980612) (lf 819738701508034584) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768634470564) (lf 918834387595395126) (lf 96768634470564) (lf 96768634470564)) (node (lf 16040714443) (lf 91269531746326) (lf 16040714443) (lf 16040714443)) (lf 3211569)) (node (node (lf 10182981044251920580612) (lf 116560447045686) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 99517749035156) (lf 119854821228608) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610245066907) (lf 114359947362336) (lf 122610245066907) (lf 122610245066907)) (lf 3359091)) (node (node (lf 981871590588432522) (lf 1032288) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 175926222913568) (lf 1035947769519194202) (lf 175926222913568) (lf 175926222913568)) (node (lf 127008828350631) (lf 7674728344649111994430) (lf 127008828350631) (lf 127008828350631)) (lf 810742494416699403))) (node (node (node (lf 7158066364012550996100) (lf 1026940568519524363) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745419427) (lf 98964502741044) (lf 11745419427) (lf 11745419427)) (node (lf 114912455598217) (lf 96766418878476) (lf 114912455598217) (lf 114912455598217)) (lf 3260675)) (node (node (lf 1695889) (lf 900803496814116888) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 100064014827574) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 10067181590) (lf 1728595) (lf 1728595)) (lf 3244351)) (node (node (lf 30238247673875) (lf 12483231802) (lf 30238247673875) (lf 30238247673875)) (node (lf 100617327796375) (lf 963880277863219272) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451359) (lf 12349390886) (lf 69825364451359) (lf 69825364451359)) (lf 3408255)) (node (node (lf 10805829783) (lf 819749694476828716) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021443) (lf 828744803935240200) (lf 55531042021443) (lf 55531042021443)) (node (lf 16040681643) (lf 13154189380) (lf 16040681643) (lf 16040681643)) (lf 954862082686615563))) (node (node (node (lf 13221666949) (lf 9060728952) (lf 13221666949) (lf 13221666949)) (node (lf 12416491657) (lf 981883683269722164) (lf 12416491657) (lf 12416491657)) (node (lf 14698504387) (lf 675621314945531924) (lf 14698504387) (lf 14698504387)) (lf 3260685)) (node (node (lf 5435957257) (lf 83571340410904) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 7896125300132025040954) (lf 11879702701) (lf 11879702701)) (node (lf 186922681647124) (lf 7453277323980437848090) (lf 186922681647124) (lf 186922681647124)) (lf 3490121)) (node (node (lf 7895918115861830975622) (lf 13422559304) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638576050203) (lf 8412697194487219961932) (lf 34638576050203) (lf 34638576050203)) (node (lf 1876195) (lf 101166881767472) (lf 1876195) (lf 1876195)) (lf 83571944390680)) (node (node (lf 10625756950164884619280) (lf 918828887084367916) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907571875973) (lf 720650714149552136) (lf 125907571875973) (lf 125907571875973)) (lf 1958063) (lf 1026920779927552054))) (node (node (node (lf 13490004101) (lf 6715389545532692463640) (lf 13490004101) (lf 13490004101)) (node (lf 12550774955) (lf 8486340043499488362550) (lf 12550774955) (lf 12550774955)) (node (lf 5436465227) (lf 9932963860) (lf 5436465227) (lf 5436465227)) (lf 3490073)) (node (node (lf 1543675923) (lf 102266661453876) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 954873077803057216) (lf 12550856883) (lf 12550856883)) (node (lf 12618104422856248573974) (lf 7010555469509138186272) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3440987)) (node (node (lf 101715094446217) (lf 126458065109076) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823350956091) (lf 8486484176279750525014) (lf 69823350956091) (lf 69823350956091)) (node (lf 13134550210374361710628) (lf 936856486981271620) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 13690830859)) (node (node (lf 12013854883) (lf 918828890439909420) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 7231979435594699227144) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1859763) (lf 112159246352448)))) (node (node (node (node (lf 1138821) (lf 1026937269984591883) (lf 1138821) (lf 1138821)) (node (lf 125906229502117) (lf 7822257255745224917044) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 6272586616372495335436) (lf 44535120453641) (lf 44535120453641)) (lf 25233924214)) (node (node (lf 112711552835717) (lf 7527109335172172431384) (lf 112711552835717) (lf 112711552835717)) (node (lf 96768634421388) (lf 8412679167994082541622) (lf 96768634421388) (lf 96768634421388)) (node (lf 8781650092566125297862) (lf 792716004769005590) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3391797)) (node (node (lf 117110136283283) (lf 125356540198966) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437260579116744491030) (lf 1035953265466703936) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122060489244826) (lf 7453250307880231714852) (lf 122060489244826) (lf 122060489244826)) (lf 3375481)) (node (node (lf 1302559) (lf 15436021862) (lf 1302559) (lf 1302559)) (node (lf 5570617411) (lf 125352782102624) (lf 5570617411) (lf 5570617411)) (node (lf 1108016365720846534) (lf 891817186803892286) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 918828891043889196))) (node (node (node (lf 4630585349) (lf 126452897726560) (lf 4630585349) (lf 4630585349)) (node (lf 15503581351) (lf 7822338320538517733428) (lf 15503581351) (lf 15503581351)) (node (lf 114362699792520) (lf 104463000387596) (lf 114362699792520) (lf 114362699792520)) (lf 3514795)) (node (node (lf 1302663) (lf 8043744270026546003992) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 963872580610555962) (lf 12819226791) (lf 12819226791)) (node (lf 5839151123) (lf 7010483408616565243930) (lf 5839151123) (lf 5839151123)) (lf 3408193)) (node (node (lf 84023517438318590189256710) (lf 14227767360) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7010591510958326464662) (lf 1026930672914923592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610177982670) (lf 855775195645329446) (lf 122610177982670) (lf 122610177982670)) (lf 9060220939)) (node (node (lf 12819095707) (lf 8043600165833586163756) (lf 12819095707) (lf 12819095707)) (node (lf 97926681079912863791333380) (lf 5903651732698609958920) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15973564586) (lf 114362497499206) (lf 15973564586) (lf 15973564586)) (lf 98962489376779))) (node (node (node (lf 188423) (lf 102264782405656) (lf 188423) (lf 188423)) (node (lf 96768164659336) (lf 8486529193584326639668) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388921869) (lf 7453250299084138692628) (lf 44535388921869) (lf 44535388921869)) (lf 3244303)) (node (node (lf 9731940489) (lf 11543248940) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 954865384040333370) (lf 11879686289) (lf 11879686289)) (node (lf 14295908548) (lf 8781541976481743814682) (lf 14295908548) (lf 14295908548)) (lf 3178833)) (node (node (lf 1253401) (lf 13422805064) (lf 1253401) (lf 1253401)) (node (lf 1414162721943142426) (lf 1026932873280389196) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007363) (lf 891809490222497840) (lf 15504007363) (lf 15504007363)) (lf 12080701492)) (node (node (lf 10805821584) (lf 1035922479140831276) (lf 10805821584) (lf 10805821584)) (node (lf 125908377182341) (lf 91268592222216) (lf 125908377182341) (lf 125908377182341)) (lf 16040730801) (lf 918836583665713163))) (node (node (node (lf 7379382255801213173892) (lf 7895981166252251250712) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6862972516324592599178) (lf 954863182198341686) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 7010456384819777716246) (lf 5302214727) (lf 5302214727)) (lf 3293467)) (node (node (lf 10403094675) (lf 116560312827956) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 963882476215304256) (lf 12550824083) (lf 12550824083)) (node (lf 1108007568553951430) (lf 12349341728) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3408225)) (node (node (lf 828746454143238280) (lf 14362083414) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 69823216705591) (lf 117655798022230) (lf 69823216705591) (lf 69823216705591)) (node (lf 125909249589412) (lf 999907981276201030) (lf 125909249589412) (lf 125909249589412)) (lf 14630469643)) (node (node (lf 8338730055520019054755) (lf 963864884700430380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007083520195) (lf 8191210127429340741640) (lf 127007083520195) (lf 127007083520195)) (lf 8523817079) (lf 9060728896)))) (node (node (node (node (lf 1204359) (lf 116556688949259) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 8412553066105004310580) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 8781343810401557757964) (lf 57729259970569) (lf 57729259970569)) (lf 1720444884563640382)) (node (node (lf 918828891648401546) (lf 954846689523925016) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449485359) (lf 981884782378696758) (lf 7449485359) (lf 7449485359)) (node (lf 12396576851988690042896) (lf 7305766419586253045782) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3359031)) (node (node (lf 117110136283269) (lf 12482773050) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957927) (lf 8456699968) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 104464611000356) (lf 1826911) (lf 1826911)) (lf 3473785)) (node (node (lf 6375612447) (lf 7379508371979579588652) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 1035953267077333092) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720617126) (lf 122058542137406) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1026915279751708683))) (node (node (node (lf 9463472261) (lf 9060728928) (lf 9463472261) (lf 9463472261)) (node (lf 11879637157) (lf 918833288486420532) (lf 11879637157) (lf 11879637157)) (node (lf 12175202411205714526218) (lf 108861046964236) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3211529)) (node (node (lf 1695919) (lf 981868288093667352) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 1035930175722225722) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 7231871359099246788634) (lf 14295916691) (lf 14295916691)) (lf 3547567)) (node (node (lf 118207768879251) (lf 15301640256) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 1035937873914544200) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1004422578034032798) (lf 96768432144426) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 810731499300257803)) (node (node (lf 14966841503) (lf 837764092986343468) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 7453178234893030866952) (lf 117111747289283) (lf 117111747289283)) (node (lf 827437) (lf 13556842570) (lf 827437) (lf 827437)) (lf 100064886784054))) (node (node (node (lf 1237127) (lf 117657945423896) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 98964503199796) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 855785094202769428) (lf 114912724082829) (lf 114912724082829)) (lf 3178773)) (node (node (lf 10805715081) (lf 117659287601196) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 1035930175722487866) (lf 3959857203) (lf 3959857203)) (node (lf 14295793812) (lf 8781650062872800903194) (lf 14295793812) (lf 14295793812)) (lf 3424597)) (node (node (lf 18143619751945) (lf 13690994764) (lf 18143619751945) (lf 18143619751945)) (node (lf 104466155454634) (lf 112158642733132) (lf 104466155454634) (lf 104466155454634)) (node (lf 1876069) (lf 130853695766576) (lf 1876069) (lf 1876069)) (lf 12214951990)) (node (node (lf 2885984291) (lf 8412616112101741101100) (lf 2885984291) (lf 2885984291)) (node (lf 8412670170696942895236) (lf 792708308187611144) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 974899) (lf 981886979388424203))) (node (node (node (lf 352267) (lf 6862999526919656341528) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 1026920777310011446) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 6493974572352735019030) (lf 7449731143) (lf 7449731143)) (lf 3162407)) (node (node (lf 12013723795) (lf 125356405981236) (lf 12013723795) (lf 12013723795)) (node (lf 169328347856916) (lf 112158239719488) (lf 169328347856916) (lf 169328347856916)) (node (lf 1108007568553853078) (lf 104464342564896) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3391845)) (node (node (lf 10404224882845061103626) (lf 14630518874) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105015911309471) (lf 117656200872022) (lf 105015911309471) (lf 105015911309471)) (node (lf 61029942616103) (lf 114361558171728) (lf 61029942616103) (lf 61029942616103)) (lf 15301640203)) (node (node (lf 55528894275589) (lf 981879285223211052) (lf 55528894275589) (lf 55528894275589)) (node (lf 118211393151171) (lf 8781541966586139164680) (lf 118211393151171) (lf 118211393151171)) (lf 8523800679) (lf 1035937874518523976))))))
set_option maxRecDepth 524288 in
private def p22820 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c7437346a38e3a1a8a315c7150c551afe39287288d7b1afc35e46ad8d7e1ab234ec6bf0d391bee37e86fa8dd31bf437446e18dfa1b82367c6fd0d9d1c0e38687048d9b1c3436645e58e5a1792379c72d0e051ace359870a8d831bcc384467d8e0e19f2319c7270d81179638785e4802718cc009462f8c5e004a315c62b002539ee06580551cf51a0e07980570d0538460438e1088a3022422840a18106028204ec083013908f6030823c84ef021c13b41ed810e07b2202c0630809053602f814c82a7017c0a9415580be055203bc05d00ed026e041809a8133020c04c409f8106027a0a8c05f02a1053e02f814e9bb302146ec418f810a063a0c6c0850319064e0428192880f018c203440980c61022201c063080537de1d08df69b9f01846e744898576122273dcea100cd1a262ad802e8ce7033473d42c9853a034416446638346016418a8e9c85930e2416442658346033402a834f053a3a7433187250c7a015403f86730de61a2475982648817018c2054ec38a7614f4358c4c10a351abe37986b08d031a0438a86ae8dab1acc36a4ec1894a119275fc0ef02b204d275ec02b07c106be0d780c09d7704f40834de787fa13f232cc0451bcd0b1614080c90589089e02c8226814b196405240e981d23ae624380c0923f241c1b8891e8daf195431e4653814a1b5c3294eb785a20302362c6710d893ad61a383389d6700140334eb18d8a1b4639386d09d5f0b5c0604e6d814a39b409b4685862a1a12047c031011d197632e80a48e53194c05247118e521c442f24ea980aa3aa2756c6410d213aae065806b80aa01aa754c03500cd39c60ae80cb05361a12733c38905951a1602a86730de61a14112800f000a399a339c0550c8a19ac738462d8cce19ca313c013014a18b43134ea78de61a22752c1bb06711b2e35986ca9d473a441c74ea19d02073274fc6410c993a76079813484c30d3c1304e9b896a14842844e998a422e5a74bc2ad07093a5603f82609d270dbc1c546a98e521aa2328c6890de61942748c71b0d7139762598e5c8c6f18dc3704e0b9c161512717c5f70c291bb639486ec8d4f38bc353471b8e3a1c6a32dc65b01493a3e37486fd0e651b7639486dc9d1b0b7c17f4e39871638e43534e539ca60bf2745c6010a4e1882744c2df05f93a1e06c8e688e571cb43958e54891312240604e85892a14ea312c0d70c49389e05580b11c4d39fe16f8e7e9d071c543404e818cf6190638a86409cf7016473d4e7f85fa07c41a94e7d8e5a1a9a347ce530c291a1e343868f058d39ee01980668cff0344739464b8e4e192a318c08301ba0262312c083007e0262003c67f0d0a1894318863d0d92001a32bc6570149001e00380688d8f1c543634e798d0a1bcc3644e778d260b1a73ac39509ce0fca739c0a50ca6189434682c69ce3019c00181348d1f1c9c3474e6f9cda0292735ce6b0149199e38a86669cdb199c38a86569cd719646fd81348d2718c43494007800e0fba734c0831c4d398e39286628c53015c3144e5f80ce029472f863c8ceb1c1c33a46c39cc619fa341c1a1026919e615b833c8ce31c9c33846558e4a1b0a316c7270ca918a607980a50ca6195432b86250c5218b433c86710cce073c0c08521026d19a633487070d05399e09a80671ccb198c731c7250c79198639386609cc318c43424191810a0642162c2c5014a1a3472fc7250ca5389e02380989bc7377c3094195810a06521c1c5f71bc50e061c180bb07011a961e284d68c7318e435241f19c4e1a9a0f7c1ef03e217ca72ec4cf1cb71b8430b86378c6e1c8272cce330c7718ec3954e57828a0cf272ac5f70c41386e70d86a69ca71c6434bc7290d2d394638c86168c6b1c6c31a86b907151b96372863b8c761c5c30b4e4f857e0e2a36bc6250dae127a726c0e703ad392e25884ce9c9318141f484e89c8f0b9c1854e45837e0e14721c0bf0a79390608482fe9c7f178c17f4e3d8bee185a71dc1e9005d38e631d86b49c6f151425886f90dbe133a71ac6fb0c6e1aec1c64e338c061882718c1c9071938be31d86b507191a7e396869e9c5b150c715c6dd0e521bda34cc699071a18d435c4e298e56389e39686949c4b0b7417f4e2380ea10da710c2e9023a0c2a70fc13306351c4e38985e48dbf1c7436f466f8c6e19ba375c6db0e5a1baa70ec6eb1c371cb438b4e198c6a1a8c18d4e1789d21b6c70ac72d0dc9384e38e86989c230acc13b4e0f88921192706c5431c171c6c38e86f89c13180c1b883189c0f12c42664e05803200ac1ed4d5398760a046a94deb874237aa701cc03082a2ff2700c2c70cfe1c943464dff815602bc29d4dfd80c6101430584029bf71c1c3344df985d20c220f4c1e903d617ca27cc60b09f2018c24584049bef018c24584029beb0c1c0904df3892a03026f8c5e70bda13ea6f7c0f50245076e05480b703ad07560ed80ab03a937b605d81d69bd70224245845089ff13fc2f484f89bd3084c2bc4de581120e6c6f24539890a018c2148399080914de29c80bd0a6d379e02e80e3085e01da6f2c45d0906114210dc21b041200ba0f6c1ed04ed1bfe39486fe9bc718546f0c61f1bbf1c5c6eec72d0e55376e2fd86169bb304140c74dd78bfa185a6eac4bd097e00ba6e9c5df05f93746172836b06a1373e0f682b1047937362908dcb896a141a6e4c3e90845) (q (ReplayFast.packedGroup 6 0x1142045c50f0329003e21f85c90d821b4a001c34f04fa022c0bf8003001e1942045c6770cea3a9c3278261000a022a0c1c5050305194614c86509fb70684079813a9fb3015c0d4865a9faf036404c4fd589863c0e1d485f288831104781462d834203cc0ac862c9fa70f5c02685769fa307247e7cf170c311b7e36f86b89f9b23fc432810d12d93f2e2fc86129f9312e47e3c60f0be53ace21a8eb308713f1630784fa9f4f17742ef8fa69f0706c47c14fc3889211aa7e0c54d0ae53d7e2ba857300a23d7a7dfc54f04d216d27dec60f09ed3eee22184689f730bb408b830e8a0f149428343cf877a0f3c0174fb7869201d40bb4ebd80323af27dac37107193ece02580a09dbb02240438edc9f63385427548458b7e21123b1c5c10ec51e8604480871cf11e6e3cd8089010e1e827d7c2ff1f5b1a7439186168f4316f473c87a09bcf182c6f34fab8e46375a3b4c089010e1da27d4c7190d2e3a223b1c089010e16fc3b14e1f8966133a3fcc089010a1fe2304c6091c3d3e9e2678fa585fe3e8634e86e2901f020c04382928ff312ec28d47d18106021c14a475f8ebe1e2a3dfc7f90fa20dbc3df47f986d60ddc3fc47699cf216fc3c047639cf2203a3afc7630ebe17f4172812d0ed20dac7d04e199c321cc27cfcf9f06353e8e2fe8fa18636185c7cfc6390e453e7629285088dfb1bf439847e18a4a1f820f9c1f303ea17ca7cdcdcd0a421bb437b85449f33020423c86be9f2f04641884f9581b60a2c04e4f93836e0d6c0c64f918bfe187a7c7c0e5036203027c6c0e5036603026becd71083a35f27c5c49308110a2615482891f13079c13b4f87986a00e46334043808601da395c72b0e2d3e162d38dc71a7a160c6dd44f1898613c41d285f29d2b0fd4017431d80be0c7236acf171bad004e36a8012863b018c27f4317862e177c18e465184fa1942345c6b30d15194604586511d291906320864c9f07021c15980c09cdb015c7364f8180a200ba7bfc5571efb18342f94f7b812a0a4a7b1c1b501fa0552737c48b1ec504e60cd8e6f02711be62a186f70df21b7438d84d3099e10442ee86129c27384c35c4e5986ee39627bccddd0c393dde2588e8b099e3dd636f87309ee7082c1844f718bee39727b7c4c10a2d04ae07b818c824b04ac00c81249edb153c1e3c3c70ae53dae1b48e8a9ed317b42b94f6789761a927b2c2b3070d3d8e1d0840487c7083c78843d987b200741f14f6181ba02727afc39b07b53d760fc8f109eb714942a24f59897613627abc2e906c93d562588f538dba13327a8c4bb09b93d3e1b783549e9b0eb47744f3f8bee153c22485151e7e16ca7a5c5c30c393d261e884dc9e8f183c2804f458c1e0cea7a1c4b909b53d0629385449e7f170c28f861c9e7b0b741b8831a9e7717b42ba857300a20e741ed4f398972136279bc2e706193cd61e885769e67183c0a2833a9e6309bc1b24f2f8a9e16ca796c36906c13cae22485149e53183c0a284fa9e4f153c792c3cb0ae53c8e2a9802e9e4301d421c4f1f85660e1278ec1c90a913c6e2a98551005d3c6624c85489d5f0b3c7574f179d220e3278ac71b1bad3c4e13785b49e23153c2ba4f0f84de0d7a786c2df06ad1b2674d86ef0d8f1c6c30b46578966142a005c0590d921b1c73086570016089a785c08108f61afa75cc08301b2030236bc04b01350fbe1f786d700d1039e0d980e71d713c2601b80cd083e01a2783c5550b653c1601f809a9e0714cc26085149e0306d407e818c9cf70e240ce8e7a9dff069c18a81349cef06340c881050a291a2673b866a8b231574344458b8b1616442f94efd874a0e8c2f94efb8e520f6a77cc48508091b0e25c84d68cc3077475486c3044908a633082289def0b9c1844ef581b639a2779c05f03760302778c04d01ea0c1c777c16902413bb60de814c9dd717342db4ee98a9e15ca0d7c05f035d3b9e062803100cd3b9605f84ac9dc70e1c770c2ef06c937ce0df8df29dbf048c09580f906113b762aa85b89db712e43524ed987220fb276bc5cd01813b5607a8154891301441ed43338376017c244432d86660cb42f94df3857637ca73cc54f0b71198673c83f0821f19840874e819d02073a769c2df06a13b4617e86970d6e0e2a116c669045918be6fd862e9d9f12142564ecd8c7a19ca765c39907b51a1e06886868c5b04dc31681809d9316e42a7855d04393b1e1cc840a9d8b07a410e4ebf89260e642024eb3890a102a750c1bb1d3b03d40a64e8385760e1273ac02901fe0c2c10e468785321a1a320c64100cd39c606e84630139399e73b864483bf0a640ef472d8d7a0e32394c39f073a17ca393c1a50d7d1c960338e650d051c7615d83868e2b06c40e847138d3e1a52387c29904f6077e0ef86878d0e098a19fce8304490cde19b85eb067d1c361158e7907dd18a60d28628858b01ec162400780b6001a27cc4f909f5098603f82608e170a74733470988f239d2383c19b1d7d1c160cd8e70811f01ec047406980aa01a2033c05500cd05fe03e817e844b0164112426380fe098a0c0c07d0301060e03e818287df016c1f7408b80f6022a21fc081087d0fb602d83ec87e7016c1f943f180b60fc2114c059045108b602c822c84570164115413b80ae04ea09bc057026d04e602b8138826b015c09a443d810210f2046c07b01191bf638e87128dcf) (ReplayFast.packedGroup 6 0x125469cc1bf0a75348e02681289a1b1b7426746058c0a17ec3008ba29957183c3068406844b08947014841980e089675388408117041404541dd83ba0a8c1124ca981ae3c12653c04101ea059c0914c698976145a095c1b90255310e2ac802e988317dc6f1861c987f1234288853a987b156c22385b2987300747ea82e7024120ee0dd8386906f079411e482384de0a3a368c28b0c7f012c04c400b80be18fc00586d1083232ba368c05f00ba2eca326c4b3099918ae31587208c7718ec30e46498c6a186221fc5cb0b3500e6288818e8043066c0688e6c801718fc00580210a3e139c61f40218c7e002c21f8f790832105c0308d3d1fd2174c42585831b8d002e31f800b004210fc41d8419082e018c0308fe9106e174c7c240218a3e139c18e88228017103405c80a9107612b4229863f087e002c0ad8419082e042403080530c321c8437d8fff1a7a00840f18dbf188e11dc1ca80390a9118ae37d8548821f043c332443f887e0174005810900be076c0b9873a887f017400581591796074e0ab81d2844317a42f88340811b1b4421f4039807201ec077819b011a031c32686490cce18ac35f8221026930b60d484e7026d0086010801508ba3794608cf5907b5078e054801503c51a1614d80cd0d0918fe0ed863e97af092c2ba463f8c7e018c6844641834e1902372c4211a1918fe31f883a8ce717ec37284e88c97066c0658bd68c7f19cc0cd8fe50016017c031815f019600cc20680b9015212b42298cab083e329c03384630c7e3044325808c8ce73f94005840d017202a42568ca918d2114c0af80cb0066018c02985d90ba619cc20f80670c7a18fc325808d185a310c61c829b08ba3c2c61e467382be00cc6208d57011a3a7c3394c69817202a420684ad08c6117c0af80cb0066018c02985d90ba631a41528d23083e36947f780669a470a940af80cb00c6014c6da8d571e163b32654c06300c234e2634cda9083e36f2046c0c7011930fe18e8828980315cc367c5ed09b9109630986cf08492f5e0ae8e8100cd11e60ee822482db18dc30c400b907605b47d6800b17ae103405c80a9095a018402f805d00a6007c00a847908323ffc6378d5d1a7a32bc22e8463019a0a6c0d48dbf188e3e6401882570c7a0c1c0338157024111e620680b9015212b4031806100be014c00f801518d235546548d391fc603340d4829b08ba118c6d98c3f010211e47cc80311ce618f414080671a46055c6fa4bd79fe2002e7d6816d081a02e405484ad00c6018402f805d00a62f745fe8bb317ae11f40d48c07082216045fd845d08c630045d287090192002a7d6c5d910753de67538f7890773de4753883a9ef3018c02e8e03180d3a9e20b84191b851c9601887249077018c4204685834e1a1240cc72b1c5d20560308ff88b3f17f42c2c68f1c4910f67d68e8c82db167c0b6843d082e10642c28fe9106d161603085851a7910f621e816d1076017440a88370b4e301a40ac0b9016e3a9c29e8c808b0b20ec2c285830c261c5c7bc883e887b167c02e9001087a2fec2088c06887b05b441d881500ba4004602859f081a018c0108015075a0f6c21e8e03103110f6229805d08ba3004030805d17ae301c21e8581106d40060b6883b0b3e104c20c88151033206430c4fff8832104c6d74fe39b4e107c6dd459f82da20ec0318dbb0b3e169c41b4fe18d2e3892420cdb7084236ea40cc7190dba134a0f1c463013507860f181e10bc91be602e805f038605ca0b6c16d00c601745fe816d1fc6103405c80a900c201746018c0517ae3f8425684110b02114c5fd845d180210f442586f910820f4440c4fe182da3f827fec54d0ae921062d385a910813fee2f685e709f93fe602e82569fef007c00a81228d9f1b3c3904fef9e1618f2320c2a30d0905b67f1816d0c823fa42cf4ea78c163a9a7f4c40d017202a42098daf1b863714256845308ba10f46df46418832167e05c80b700c636e429e860b189505b62cf8ff11fc6018c7f78fe90c8205b468446418196107c20680b90152018c02f8ca91b4e36dc0ae84ad08a6118c3208c3e82db05b40e94fef88323f8c6e180611a7a3fbc2c185d31b8d3fbe7f7884a8b3f167c20c8c6e9feb1a5c180443d872a11dc05c80b70af614f429d84e10a0610f41f9459f80c631a22cdc59f0bce166a7f9c0311cbd3fc60318d75083236127f7ce0d0c3135be2098d6e8c8300c4320808c989b05746264fed89723d227f5c5f70c393f9e22485b29fc73f9c2108fe31fd3018c6dd4fe79fc63f9602e806317f93f8e20b84151fc301746034eb19c16186221eceb108793f7e1b78e549fbb0e5421e4ed18d2e0bf2715c65517c935b671584d287df004400283ee8ffb017c02e87fc8cab105c20e8d6c87db18f432a83ec99130b747684c4b817202dc031805f0a7a312c29d4bd199122f440ae8ce2991f018402f805d17ae323c0ae8ce89d4f018c02f84b909f9320602e8c049897130427e47fd8fda1ff45d3805f00ba2ebe0ac8bae8ffb017c3f6805d17851fb63f6815d02be312a3f6cc5102b63202369c15d19f1074e05b80a903a519de1b88e330ceb0e2c328c6bd0e69193e3fe874303921fb2113c10d1c95002e14d800a800f001c11345bb807e035c03b4027803a0084013802d0a1f375426d4505892610121a7c5550b750986230817f8736))) (q (ReplayFast.packedGroup 6 0x326c3828cf896e32b041bb8a828937126c2a44b618a4e2dc245fcb61117d36062798172907f360430d8d62906720fc4198521105543de30784c505e617ca534c4b50a5a392230ec61f14d2187287ac51f188129a680b836f14d614945344b8d8c463e445c685251731395e3078e56a1e72b5c7448a44a1e3051419b50ef8be20ce2533c36f06e2299a876cd651a960e2467b4b6586de0d425b1c36b1139230e5f08c5f02be33d245fcb630a5a2d9245bc8b7117e14b445c48bd9186148445e50eb8c2217ca55acab506ee29da874c37106de29c2873c0f901f617ca07fc0ff0be543462fb90d0a1cb06cc29e50e383620e120f8ce8906de07c2870c2df05ba29aa86fcfa91c5d43762fc8b7ca1b70bec26850d98c161662776c4fd1dda13da86bc0ad01560e1a86ac399080d434e86383089aa70dc41c54d219aa63482275c60109d61872868c6010c062a62867c6510c3d1cb61b8872d202d43362de89e693df16f44f750cb8bda12f484d50c98c1617cc621c55718853b061e28ec093ef14b44fb45098a5a1422747c3bf09b913ae74784eaa0cf12cc284c7190e2e1bb46ee90670a11034e06986528e5717dc39550279d16409c3984fb19f621c5a863c203042200ba85cc60f217143162618f7ea0bb17f482e50c385b212ac2ed4b498a5a2d22709ced51c52413a45bc5250a4e22da6d5c3b30c9930ee70982fe88af13ec27e84910a750ec61d88dad1b56115c61d50c1815e14f26f0cde10c2d1b262fd86c8a17f02f42564f9d89860fd41d54577842615da377c4c30be51b1e29285f70d8e1bbc3988f9d1caa05f41b48da49adb35b42a14e2d9c5a193285ec3cf0ae53d961b28f6506c13e960868fa4a177153485b50b9868e395a85bc3fd207142d60e4838e9c1b383430b50b3821a22b2858c01b005a0f6a7bec54d1ef93e762598f9c8d0308542bc43798d020de2857c2dd0bfa0c62856c48d0a791d0e0058742a157017402f8178a153428c1af4a4f8bee17f42fc8aac948f291c52785211495291e2938525148d429e1b08363010e428a852c085010e0d8a851c2f505ee00ba850c35f0b5a17ca84fc2f50aa617ca720c4af0bc6390233ac6750c3d42762968feaa13716742cc8493080542660848faea12f149c620509587963f02849c2430b35390672084dc9fff12cc7ff50918c4a10ca847c3d10ae52db62928b6ca11b149476a508b8c1a15642f950898a5a14945bb5087839241fa842c49b0a85420e1778fc896e714b45b950818bde0d7a83fce0b0c2d41f625d84d71eb241ee1cd9079809e0f7283bc553040a15d283ac4bb09ad41ce2a982070ae941c630585f2a0df0bbc1be835ea0db04247ac506b89760144834c04d09b9419e72a817d1e5918d631a8614a0cb0e1c1af50639c1a38ba644c371191140ae8158612a0c30434267505f8766133282ec2dd0e22394282dc10d1c7d41664de89fb026621f2771c18f1dc60d8a82bc5270c39404680884cc8de71bcc38b4f238af215d41ea8f22a0070da47274b07960e16fc4e846e98df61ba437086010962149c80150558c1a0cf2371c6e31c9540be8178dd69f4b3e941134eb785b23ada829c0490141414615f85daa09f0b7417e4f03874e3c0a826cffd2097166c824c23f0bb5411e25784cea08b012404d504185ba4102821c4811ce53f2e15f828e9f4f168c7e54e3f9f4e38fa820c1f905f940fe12e903d99520a5a81dc4c90316145a71bc5271c6d40e63058596a06f366c6ca840f1b211cb639687349dc7063c771503585de0dfc1af503386ca40c61af81b7031d40be16e8e52a05b025c149502b8e321bb46e65007a00e185a814c0bd070d4096044902509ad2db62938b6ca04b0e6c812802ea04f17dc363502581ee1362811c3d109ad20060058800a0430dc436a501f86de3dda80ec1b7070906560148194a037130c0174ea39d46185a80cc2d5052d405e30183710c3d07c60f88ed2a02b0dbc7178e1b1da50ea61d4839b0ae53fbe0fa8feea02738a430f5011875a15ca807c1b501fa063a71fc6170e321a5c36e8e3e9f433e8426746eb9b9a1bac725500d9ca61862805c37f06752d86292852716c14026086886aa00f3fd438c50058966141a70ec4b30a0e17dc70e5003899a13a42078542a00300bc17b8841898a17ca112c22510813ffe28386eb09992dd62968b749ff30da440c4859821a21627f8c525103135f66be8be89c3b387430a43ef87de05e2395c72b0c2d3fbe0f385749fd30ecc70346e38dc61a747124fe587aa08642bb4fe3835a03025c9c5a7172504e602b81389fab04344314fad8b0231027ccc20f0af13e3e10785749f0b07244294f7981ee04a2786c1ad03ad0b4e169829698d7314c635854118d938fe71f84ce88f717dc2fe8a14801f11ec0074003853a000a72cc6031cb139d607a8e749e17130479441a59ffe3f8a0c1c1a503053c161568f8e8e170344385470980b61c2261fc1b9187d00e60dc80388da3036c3684ed586e238ca766c1bf0e393a9e0d98e4c8e0f015c383408f818a023a045c1b9011507b615881ec9d03380c3f44e7b84a2176a003c583000d380e03e807f1e1937d624a8de3856a030231bc6371bb536f617e85e3099936d606680069b6717c419e4da982be00cc73d4da585d20d821f7c1531daa05ea04fc0dd013d001e1f780069aaf) (q (ReplayFast.packedGroup 6 0x7d613b81f50b6508b62a785b483c334bc18a8d6483bb04845d441738aaa3c4a05cc6011c323a2a029c1dd017202dc29e877b00c6018402f843100a617dc71e87171bba1dcc2938e8b190236e469d8cad18da3ec415184e51f5a03bc0d3815b026a078411640538862077405c80b70a7a20a43bd806300c2017c02e80530a4e18046408db91a7632b46368739006613940ad80ef0e9e05cc0e1839110363d6441885450dee1bd43768ddd03c2373474d8e8b072a18bc331439189ca180429385450dee1bd436e8ddd03c2381c74583910c5e3bfa218c1dd00be017434181730386213c005880310561dec031805d1bb61c6439086dd0df615144108f5908622072341c0b70152017c02e87510cd707645d441dd83ba1e3218ec0c50e49077600f8015025202e405b853d014a0c7441081dd0f6220a433587c70d06042472a8fe10e5d1a0e3358fb10f8d19ae2fb810900c2017c395836906820bbc21e87da83bb0c7441080b9016e14f40ee8786893b170c8af41dd8eae180408480b700c6018402f801f002a36e469d8cad09ca20cc090818f02ae336c341866b1cc21cac0ee9006863b02e405b853d063a1dcc25d9075014a127440086a50796210c408449d8c02018c030805f1b7234ec65684e51066018425d8517016e017c00f818d0eb60bbc4128340863b1dec29384bb20ea002c3fd86a5100902963c3849d014a147c3bd831d0fe2149c3fb44319c0e10c42a446f98a3e0c7224ec49d0ef6072439d80a50eae17d424e873705ba3ebc08486f88e6f1dec28f87370a4e1e3239bc73700c6017c27f87c6893b127405247378c1e1dca24ec5f50ef6185c39186bd071a1e3429383710ee6183c3ad41cd8bd2145a052c7fd02ae1dec2fa85e7017202dc02986170e321c8437686fb104e13845e6860d0a7a2fdc39b87f50fee1cac31d85c3054e17142d9843b1b9a1fcc22487ef0a86151424e819d039a02925fbc3130bea185c39186bd00c2017c02e9087071a0e2c0e182bf1a9a0c9469a8bf70e0a328a843c06100be0da46dac347066d342e39186bd0e421bec0e5854719d703541c74bcd8eae17d43fe805f00ba076c3ad817305ba4262413c765104e17d430b87171bba1d6c76a878c904f02e405b860f22ce14f441347fd8ef617d405c80b70152018c030805d03b2421c39d800b19d61ff430787f10a7a2f32369cc9b0da62faa675d087016e1cec05481d90bea1dec00580b9016e138429e806300c201743b28bcd8e5618ec15381c919d6342c5e68ea308fe3eb46da50878bea421c3bd51678c1e20aa3fec0a9016e076439d834b003e005409087fca10f1fdc8438750a2bf10ec2d9482780c6018469d8db91f5a209c30687c70e563ec6030805f1a760c54656482586d21caa33ec5cb22bd073633e81cc900b0f2c40285bd10493eb62c18fac90671cac18a8fb11bb510c61d68499086120863bd88330a4e149441047fb8ff6149c40148438b7a210a8b2c15b02b22f3a8b1c2e506d60c628b0cf550e31457e03180610b354576789826f2101456e1738345061544760ac911c9cd7015c735462980fa18a288ec19b2239456616a820b04b9455e0208076a2ab15cc83b83cea2a7013c1ed4f179e2e185261dcc3b221d454603a814502ed453e2928e328b4316d40f685a0a20f020c044846a834b06945fd9107180d45360a484fd222a13ea8a5c60d047245260a4833ca28f37146dc84191809451619d8241068143fe73890fea2870c942f95141827a0cf289fc1451e5217c47a2513d84860cf289dc5e90bd6041a89cc3d50d0144de16885cf0bb544d630682392135027606b809ca26715441e1857280070324001513187ae1a02897c2450681444619b823f0aea43762f785e70675404e11881f689a312cc268488b86de222a7bfc60f028a13f25c2cffd0a9a08e45c282151d9534fe0df8384970b18342ce4b61a1122d845c24d1ba2222c7a5e1c2ef1cad1bbe30786ee8c0b181486e4baf85ce3dfa5d3c36f20263a223f6c7ed17862ebc5d34d198b9616d2420c60b108131360f68fc6832b065413b4c2f9a86352c13e8c32985302246264c278a7630fc13fc1bf06c109ee13d8d3f185e09fc68d427b984e09ec1408c28984f309c13e8d18a25b349462282811ab526b61b8836f135944ae1b78352a25339c47615127890e14f27e3c59b21b237da761c4c11f8d0abe761851885530aa415785b4a24b0aa413b50bf815642fa0dac1b5029d448e0288572a2430ba4185511f836a03f40a64c4d873600ba5d9c51f10312ea65d98c53189a2ea288ec0ef026d2ece88e8bb302be321288ec15902b62f2a88dc3a708a1446619e83390376053a34cc69905f9445e2e185b4a15b42b428d511589221012889cd13180e357465787051a793cf63018f3ca2232bac1b58aaea21f0dbc1c6510d8a9e3cbc2dc81e721f9442e22284649a2334446cf83891ab5442653d852514f9441e2088bfca20b3be428285da8e27413c3898f3c9f3f17dc7cf8e3ca1d3183473885f296e343a45b851039eea134a530c36f14c1440619e81010be52f9620a842117c943fe3078840a1fb16e42e78276a1f70bac176802e9ce30bc487d4a05809639c24ffc0bd080927ee50289ff0a4227ea87dc2f3005d43e624384ac9bc317dc6f0463b8bee18ea2eec5dd099935366988beb1a9a) (ReplayFast.packedGroup 6 0x3f147de81491d2942c600d802902453c8e014802d21623c8c1ef45dd8bba185a1f9c47d09ce0fca57ac36b06ee2bd2386c48308a10fb6386847107d946a605380b103ad395e1188e56a03703ec80d503384de433c81951a78992131c10d51a58fde075467b51a3a1f617ca53cca6714f127f62e085bd13f909862dc8295091e09828d0cb611739467e0168277056a30f28cec55d16c5466e671856b1a0946661378294a32f3c440288ee8a32b083480c5155a2aa41dc78d83cf0d0138a68278e29202d402e0a082ef201505ce2e581729daf173c76b519387a613728c8c4a508d9463e173834502320c328c6c2e7068a3cca878c34721e1165e2ab84010b2d462e17383451cad46261058abe970700ac00e812096df2dbc2938b82a30f17a42f8833a97fb410c20e8bfc905720ac67b51858972408a8c1c3c509bd46061a49158a2ff170c1164509896a14228bec44f0b650c5669e8315195d45ee1bb82e502663e7a828ce3d06e21c8c6f086bd0b8641441c55179837e14f27edc26f0b713e06017855d04ea2d8a754c11f20d604d25b1c4490b7106b6232863108d506560d681951116448244ac20f1ff9222e07b818e909f222c5b1837106ee2252334c3150e0e19a4427413585d20c3a034c1351cca3aa201bc037083a01a2386c41700d11a2e11e840b062613847ed42298b1e16542f94011862a160420c84e70e1a0044114415583760552150c19d053a1afa067c7291f0101a6067806884c70a84131868b0b91410e8218bfb082e36b2821c40f0826300a5c6c3c900de10e2574c3091c8e01340914aad8c3e17dc5c648b18b8222c24f7c5bf13dd21ce2df85bd10e529be16a90428fb73e9c37987da935b26b453785bf22ed20ce4198ae906d62ab28bbcaab16360dac5734a6f8b7e272e4e58a7f06ee2af24e5c37106de29b24dfc83306e20dbc53749ad935a26bc4df837713b526b64d689bd06d6272a5b1c88b16c622a241bc83704b9222e44588929a3720ac67a4b7196e2346a8baca7d06ee2aea3edc54b0fb527b62de89ec9cdb11cc73651739ce23d1236cc85111ba0434468449f81a21c3a22ac05107c1023622a849f011a1b628b8c04f0251127e22a849e8f171e2c14a4da583123692392c5cb0e4945be1b281b706bd2236433896f021a2402445c88b111940268048904a2af0b540fc8822961b0dbc1b88a6a961314ec15780c081c7038c8ab49cd8b7e273242ec8650b7a2172530c37114c12b5e5498ad706d62c2256dcadb15360dac58649dd8b7e16f44ee4f759eea19324d8c5bf136145b620d8db6a2d73d7c1ec5169897241c28b3cdd71c3637423c2c7a10f09005e011801702411e160438bf70f093d5e1e891068f370f2c361478b802e00947ab47638ec61e6a3c2c78b0f0a168c3c046518ca23b528b0c7f90046005c0914f5785aa0872157c0b50162022404282ae9c6f072471b434f8112021c1a748458bd617bc2cb47a3908a1e8a61dc2df18752ffe2c08bfe9dc3021c0428ee08e13093c2ba46c5810e02147ab41838e121b140c1515f822a04fc0bb46cf87a21b3c79a51518056131c87fc51b031a1452156c28b055a0d940db80c0a1df00bc0c590a6a19f153c015826f05ee3c4c73c8365091e062c228509984de208c04dc29501b6026a843c553040e3cd2821c20b051d3f861b790cf221d3a7e15d85b4811f3a7c0474ed18a3e3caa459c6ff1da217842b7468f8bfa1a3c82746d78b7a22ca231c4630dad3f2e4b285c111d13ec62fe8f169f5f021c04485b89f5b25c40868902951f16f45474f618b7a259277fc34722a10b46168823504b522f67868360916f037406b843686f322dc45e88c884570a8c18a837904553bde30683409ddf15542da4e9b81ee00e2730c36b1ba20e2c71cc25f1f953866873802e9c2f0ce419e81bb22023f240a74d4d8a3604ac28a4d35a1fe00ba68cc25504ae01d41a54ca3892a1234783427f837209fa5e4c0cd01a203545e44c9589723dfa04ec5251fd500fe01f809c990312e47944c77809e135a636ce070962385a60bc37705ca0d425fbc5551a31117e22f80471ec12f3607b80fb0a2d2afe1a18ef690bf172c783484f854608aa421c5e921dd1c362c082a30e1920ce58e8abf06ee2a02003c47f000d12162428408906337441b58e3889db178c27646518ca23ed2415cbe902ba3262414cbdd02ba3252413c029024103a62a782a901d107ce0f98276904b140c0c74821833a31da40ec2a30d7d206e07a8eee8ffb00643fe481185ca0d4a0c6c1b90319201603f807d182d200e2b887508ffb00ac1ee47fb9316219c0e489408fef255c4a78525129906d607e81b48917122c1d0840a8feb0a6482147f38a4e1fc649c81c910bd1fbe4a2898f039221aa23ac48108ea150a3edc5a30b111f1e224851a8f6303d40a841538376054a3c6c14502f11e1e08e83108ee7033473380688eb70ae441b46378c6e381a3abc569205d127e237849e8ea3014410e46f186921bc239cd0fb005e044c18547378aae10042ce46fd84263c42378c21320ee37a42ba830d073e013c089802e8ce31bf43104531891a11420c0c531030219c437847258aaa1662389c44f0a291bde2df88e28deb131427e468380a230a2331d1611c7918be02f90a701fa00ba272c6030e2510c63018e191c650e4604382b10181)))) (q (q (ReplayFast.packedGroup 6 0x32145e58d090b8618ec6f0847d0021007e3bd801500c6017421b84990cfa1d94029874d109607243158e3c802b005405b8053015207643bd876500c601843a781c9014900562fc8e510dba005439d81d0802b00541d685f900a6018c02e801f0e861d2c21b83cb09321dec3a38e071c1a1be43a4401f80a61d9405b80a900c61dec0ec81c9003e323a0e8c053001602dc054806300c2193c0ec80a599d2007e68485811a2500560ed8015014a074c1a18fa70e32152c2fc873b03c6014c05b80a900be01747fb866a802b014c05b80a900be017400f801503a2077239dc06300ba10d20f1c00b0f8202dc83a84d709be12bc2f891b911163d943e940a58b46152c7d387190dfe0eb42b785bd0b7e07e4005806300ba029421b81d306861c8c35e87190d52002c3b287c10f2a0b5473088230fa50296052879503c64062052c0a5094a1e5a0edc05300c601743a18437094a076a029c1d30692014a052c2d51029014e052806300be014c62584fe83b716f43a241d383a61cec0ed90aa83c3078464c41d380be01740e9882a9bfb17c41854dc19fce17b47954d3584ea0d9265bc4bb1bb12b162d985b9056a07ca4e0c9c10b822b1264bc4a109522c22643c3d11801292684f900089ab439c26a8646948f0bcc88045958aa607942ba458f92fe25dc296898e869f02147f14247948e292452641ef88560e6412391050b1e10ac02283990486017464381ef016a08cc6ea8fdd09b107be1cc8c870b2a164c20184b9192e04540f7834f005d163e21580450732090c03b80a7015e37f420284030b1e08cc62c8c979e72321e7fe83de98ff10448b64c1d9b5e36ec2078dc2981f36e46e084151b89199603d808118391436286848d223511fe05886c507090fc623f83f08c67183c27e8ffb0be230321dbc6650c660eda54dc5fb153530363778d348193321c6528389192d031e0638c7f01923032063c0d1018e303a1d3c089074e0d12641c5f3175f1324263802e874f0e9c5d74c718362075a410c0fb1a45068e7ed848f1e25068604a91e88337157413685b4833306640d0819b034e32da0ccc8210332068c6414821904231c28f4c26f05253fce0ad8ff29e13062c733c4c9020d37c66f890d89beb021c6fa472780fa1c9a659c0cd1cce3c22062c0c5000d247e48f8cb31261292652a852d14912dce5b98b96a17b14942908b309c33156c2ae8fdc9bbf375c6ef901698bb42f46f84c5980ba010470c427d9816316413e8c5c9d3f0acc74f51e7a242391c1c051e58702428c7b251439ce2450a885c3b92215478e01980cb02be019a095c26f0459022e045812b09b12d5e2f585ef0b3118fe234863f08c927b64f68b570b82281a4f6c5bf13d947862df85bd11b5477e247817ea02709b42ae9012a3bb12fc09051dba04617b479a4ebb85e63aea8ecc5ff0a4a1882547ca8f155106460dc8190a2d315548b44e918972135c64a8e911901475e53f85bd14e944060a283471e89417e71f89249d230e6488a4abd89723ce464a8fdd0732135a44ccab30b7a2af244bc8970b7a226233dca61159518b61b78e9082db16a40b6905e839f149488040ef86d60b946eb86d51f461c643918159033e03bc88e86a90d7a199c6e88811071619ec03f82990c5a03440108523039d47562a785f28523020c1484e91871a3a4471751d3a01225ca134c2690b6d47460a48106a17b44547fd45d18ba23c1a839d0732179445e12f9116a39f02cc33cce710cf1247e659891e9f5b0804106802e996732cc7d68944a2e738148b846798c1e19e48b94fad86ee242270dcfad10d11f6e2fc87da998b386c6eb4cbd86d62042659c36f06d6247263acc5522ca321a27cc4c109f12eee6628cb3197a31d43828bbaa367130478681d70a6a145a27cc4f90a2945de1b582e523663b528a8c00b0c9d3dbe42d89330392253a27cc4c11ede3c0427c42b99b9e08f415c822ca2030dbc39549cb939645da845c5bd1329415e25a852d09d12a6e2fe85f715352e465b08b909fbb045408d802e9ceb07248e448058c02415a222c44522a1000e0d18002900711dc7ee45978c16165a0f5c1eb10051cde3058736872301841c8446380f6201206ec0dd08c530e63078c38984f12346134e5f85e6440271dc0191ce918162fb86049bc70bc48454b3387320e8c26e4b2d965a2cd42938b32892716cc2dc84931bc520de41b825a8c8f013471d43f38242049402790748447016432383f30446397a323c6cb0c8e019a8e6c16f01c5410e025839b08c20f726d9c5e91b652ff68218bfd1b4d38ae7158d72a397047479c51c9a21e3a4471e5011895e17b4808502d86ba40b485140b9826602e2705ce0b1bb53b1e21c8ec7086d02e61bb82e50171471e08d83cd09b5471611d81f6a3870eec26b4b85970a3f026dbc3d11f812ff65fe8db6856f0adc6e7835e9fe701ec02a80c51fe5470630584fc868b0d1439c81191c8d06760cf819d103146fe2248d4d0992048c02780471f8546f61a38343024946ee13a81f6856f0adc11e4cf5870233d28dcc2e50e2146de2608f2aa1b71b7486d8710a36b2d8c2f687c682c7015c02a8162a36710c439787350d2e1aa435e8e8d221e18b48954fa99f5238f28d8c36f1d1546be2c885b8974b05745d251ad8bde0bcc17890bc926f043449b51ab897611246a684dc9d2b) (q (ReplayFast.packedGroup 6 0x1e144558885068637e4363821104062ba446082c3181911ce7fb896c86db01ac49f42c385de183c3c2802b031605245848eb706ca0cf41bf90a70b5a4122160c01f0ace169c0358bc312a1039e05b8c0c803f01ac4c485670bf2169c03580e7125a23345738b1b1092211c00f81c920fe462430b8ea314121c8439185c105860b0437d86bd0a920e34239836d0ca524b649f878d90ca39d4495474b9c7a1c8c35e87190d520dbc7d491c91d263b4c0e5870e81cf159c2d3806b12a20d1c03a82d101cd13c63a58c81192a13c488a456780d640344c8406ba01a168c4cc85a3201a262c03590c70b4640343c6856710ce24b40e48c9712f524b676d85bd12c5159e433894120b625ba035d0c70b4640344968bc300d62df42b38b6b092616f45ae451d975e1472035d00d0b4601ac4c54493894a0f1479044758916124a035d0c7125a1e348068bc300ea0d1c2d485a312f6149c0ab87831bb637c45f4872b0e42342c153805500d60dd437d863d08ea1afa5e1c2ef068e01d416887850c1e05143a58eff17863ccc8058231214e388c79083f5009e0f8467483dd08ad43262df89d6925b168c8068999218e0d1c03a82d101ce40342d1878d1c7a1c5c6ee898b12f646c44964e7d823a39f41dd8026928324048c485bf11cd1e362d1900d1281039e03a83470f0a1d2c77f878d21c64634523913f01ce45c479050c7a01a168c2d48952a18315f433950b1879a01bc2194501897214025b9cb73170107d60fa85b69a9b12ec6a650ab81564302854c73b1851429e25184ab0181428e7aa872e82d70ce40b583409fd722fc7f5509f808e0a5a840c37d06fe03023a7cc770e9d400608f9000a0e741c426c84d7077e3b5a838c4bd0e763b5c1e984de8aaf15642ab45938a7a06e428d45578bda155c76b84d8812711a428a8093175d16362c9858d2382052c1978ec31d0931de63b84d8a05b17dc2928e0ca04b176c32c82569de73bcc0bc4e5385be07e47294fad89763eb280dc4a50bb5403611c860d0e493ede2df89da8e9712e43c2834700ea3254640915f238e1e341fc83f5005e37b43a5823104b53dce07b81928acf376c38c86dd0ace381a73ec34700ea39f472c87851ee600bc0898fb6a003045c017401f94b62da4466801f15cd3fee1dd8ed69fef132c17c8fcd1c7d3f8e17991409fbb0da48134fada0d63b127b9c78500ea396473e813d005d397e72f91189cfb08c410182589cb308448c74e0b8f2e30326f8c5270c75325e2938e0a965f33a48384af58986325a558c0f702452a2622381ac94e713043e34811825e2552314c52505ba453c40c8f730e5d151e2598546825f192c097890b12ae38f439589210e2e20443fb412f9216192c4ab8921126604bc4a44181965a14942968b2e825f0b942fe8dd71cb2377c8e48fa30c521c64240819f02b239d48bd812f0d5239740c0912a8c530b946eb8e591bbe47247d187190e46120435486bd182e44ac74982990c51298628f917690230ddc6ee8e7d1c66147c5308810886304cc296843094c305f463442c5853e0b12314c0d10c5119ee2e18df08c9719ec5308a72806b00d43254a618cf62bd4558467b8cf60dac5308a889f1b32845fa815d19fd21c62df88709f0712e464b4f818e7613621f9cbcd07e537b60568dec905320a46784f738d2e15a417e4f2384b2095407080769e37447c6574f13a1620c3a26ac94f1c16252a005c00b09a9143e005850e9beb002c6fa434f80160d3a319c00b0c65320e0058c82975f002c5d74c0d801630321d3c00b074d38660058e189493002c5244abd80162af2323c00b0c8d3c160058fac9daf002c7ee4eb98016450a33cc00b0cf13ade00591ce9d5f002c8f244938016124a74ac00b20e50d1600583449cef002c8164e7180163ada728c00b235d38d600591ac9be7002c8d34dd580163c8a674c00b2035310e0058c42992f002c8644c8f80163a5263dc00b2345312e0058ed6819f002c067468380161a0a156c00b055930a600590e89613002c87749df80163c6a426c00b1611212e005900081d3002c0744815801642a2378c00b0de11ce600587389003002c8aa47ff801630a23e9c00b22511f0600590fa8f2f002c73847958016431a3bdc00b21451d9600590a68e9f002c81243cf80160f3a3a6c00b1f051d2e0058f8c8e93002c782474780163aba3a2c00b1d71039e00580e68e87002c6f9421b8016086a060c00b018100be005802e8e77002c6ea4713a0b623ca37cc2e906923dca33ec0b71e2519ae2e089de82a70c8c0a9464f9cee1462315c5bf133d16862b68567201916462aa85a08a8f46e42b1864c83a30f4c0e8435998d206fc25d851b089a09cc1ac85b122f23b0c1c3443d80161f1c0c48f2b0892383c2548c971dae09cc2db43dd80161f1c0c58f2b08920d6c8d785b71be612a40f1c09308d1077613790811fb5076e0508fb3008e137209fc2f7027e3c220ecc3491bf1074e0058baf0e2600ba0e8c00b07ba1f1c0c58f80818b17cc05bc00b0b2102a608980a58016434a034c00b0406431c2ad8c8280c704747ac40619c6a152202fc3bf09ad0176066806880a70a94062401f821a10f200ac08100fa31ea008c1c90a8d002e00a800b0cfa2132005c01500a6002c05b80a900c6018402f805d03b2007c400874322a21ffc2cd8c8f1a26) (ReplayFast.packedGroup 6 0x403400f87851002006483b8e350a9e30340d78ec7017a0cfa0d7d00d003e1e1409d8e351002006483b854f181a181477484750de20d1c03a813d02ae3db418984a3035e042407b90e702f23a9c0fc8019014207344238c45180a32b418e8cda8d0328741b78a2888eb007c09d834700ea1e14400813d0aea1a0486e423b84763fac258864d12e90cfe3c28ec7086e02bc23a4005858e001419f8690904319342698e0702123c244ba47f38c2e1c6436e86970822381c2f185388e2728dc2e089a28a730bf426aca390b8226920d7c4ab085e05ec0bb8ded035d104672d84cc861b0de46c1423b9c7a18ec38c8f53117d04ee00f823b02760c34208882112ad0c3683b878506860b9c1098de90aea0c342a8900122a5104600f8411047641dc3c285390e2644cc898873b005e21744a78f6f1296149c26a471390b61c4c4a44539803e104411d81d520ee1e142d387f3226644c439d802f10ba101c3fd8cf71a1214e420c8bca90bb183c8a647f383aa049444687fb18a5104600f90770f0a0d1c208913322621cec76b8797005e04f43f981069043169c4cc47f382ea05dc0388f0c8f1b23642e089468913239c2e089628823007c11d813b0822259c4cc85c10b4e0f8c4f14411803e08ec09d8411068e24cc3f98953091200742a885731f1e3d7c1cc80a11af635d4619857d08b218ec5908527164512262a784888823007c2d3878d068e1fcc208801d0aa23e3c7af80a11af630cc22c89628823101c6ba8411083235c45f4806d07b51fce79d8347028a3dfc2c687f3073215ca378c78505ce1bc23f9c5f70c2e1c8c35e8f3b091243741b4872b0a3e3d1c7279104891315cc24485748f1b2bf42e083e313ad099607a8121009a09923a5c1b71d051bae85f8e4c8ce74114149466b81ba176a132c7850af215d41eb89de827708ec00f82650c6641dc89c81d50cd60bcc09d91bd0ce614e45d481010656475229cc24f1e2104ee11d8539003e41dc89c866b04ca07543c286eb01ea1e3410786730ca6010c12684a90bb6170c8d28cf70c7604ec3f9858e8dd7007c83b91390cd60bcc132823b0c6607543c68213041e049433987ed0b76010c1268243015a02ac19b8db3070a041c1ad8c65185e1b62339c85b0b4e219a335c7850b2d194e5f48c6502be33da319c3d11ed2408a29cc23b003e1e1483b91390a7205242cbc02f13be0b461e0857284cb007c3c2865307820f543cb9077068e00bc09e878d04ca05dc0ba807104863c346d9810684cb007c2cb86330f1a083c32983d507821e1483b802f027a0d1c3cb86f1047643541d6810910423de41328071049a090c312833706d20b442ed85c30e8611a428b843b0e9637845988b3516561bac59d42d1803e194c1ea83c10f0a41dc017813d068e1e341328243066e01c4107845d094242048864265803e194c1ea86330f0a0f043cb86f11ef2165c3c6820f0ae241dc017813d068e08ec86a815706260b440bc90e70cd60894339825b06620d8413b813b0a6e1fdc66d8c05195a356c6cf82651a8d19ce33991108cd7007c3c685970c660d1c32983d507821e1483b802f027a05e411d90d50f2e1bc47bc8821021207e4302845d1d4e146c42e866b12ad21763029147108f401c123478d9e22007a3a5c5a7181e1d2c5c78b7d0a422e6a3a5caad220622fa340c25d02f219ce16c8c708cd738f438c86dd075a126422e851b0a6e134c45f91471c1a253a1a2c2090689194e00f87850af215cc2f785e71f321a041a389df1fc604f411a824302f20cec0bb8e870362100423646338f0a44cc1e88c870ae6154c76b4597803e08ec0a285398f0a16342b983c107aa41dc29c86328b1b154462e45399cde14e488282d905aa18fa200c4a90942030211dc01f0f0a18347e08ffd0a9a0144200823b003e2e1420084f7003d159e05780bd03ad100600f8fc11ffa01442a6878508023f047fe80510f0a0f043cb80510a9a1e141028c0c847744cc84d823b215113de7e0854d078244d2200c401226612e461444018c1a0f6c79d87370b2e10042c684f68a5719ac59244f1941217045ac44ef8b82239225bc9f10b822d0a239c9d50b822bea01fcfb3007e10e21b9cb170b4e2bc21b6c5a9172501ae245909108d9007e035801f13110b0e738825685833d647fd9074803f01ac4ca836d0582159c035801f062617e430b87210df60b0c0e48f4112f10b0e16188ba803f007c1b99083058207541b682ef0ace17e42d3806b12a23b6c30b87210e461bec35e885d039238c42a283690c3634542d6835e86eb0b54411437386da0b04035878c85834034160801f05de13c41b6856700d60c4c0ab89790587149c2fc8ddb204e37c438b8d0b06e60dd42e2857d1c2a19cc27784b70efe39aa160c36d003e159c2d3806b058223fc73e895085831d2c495401f80d6007c4c441658b822d4200fc01f00d6265200fc06b003e25b42b3806b12f2149c25890c11be104ee5d78f2b089200de855863e803f159c2d3806b0f0a007c1778037172e2cdc5b38bc3118a04ec52883431bf24484108820302122ba46068f7105862e0209dd05b16cd00de035899506da0b0400f85670bf2169c035847312da0bbc27083130ca6072430b907f0e321c8429586dd0cde1bec2a488ff068644840848ae902c2059426980ed0276399401b465385de))) (q (ReplayFast.packedGroup 6 0x14ec280465586120bac2f885ef0bd637e45628609168612b432a4bff87422b125fdc44f1a992fce2f78b930f810656174835f06c209cc7b1819502f12fbe74c8b8a96fb14dc5be4b9b9f5e30325c9c4470b71123624685b6971f42b428b4b7d9722360a2e8c5550ba22e4a4b7c96f171e14845be4b8792de2e6a363c6c7170d0e961fb83a521d52e465b091a1172214845bf4be9808601dc020831096772cec20d4be79d7e08925eecedd1081007676f801d222a10145ee84fa97cb2fdc7374bc39d9e43e427f4b3b96760f7a0adcc6f02b6301a0afcc7502be05746274af59aba33746a48da10006311a20ecaf51786104c20e8d9295eb363c5f784171b1921062aa884115ea00ba5f1ce6f0a0a3cba435c86310d22184816886a97bb02f474e4bd980560f7a5d2cbdd1ab2105c6aa442198262e94611441b88422f6420d841d180d2f66601841f1b852ed68b28bb48b23172c2c843159b420c548894bd58be212f4800830e88630ddc172843097872fc42078bf297273e242dc46098c1202241cd8b3681e7360c64c8d751b0e35ec0798cd2970b37dc7c58f2e970300cc29b8dc4966f1f0459b4b759bfa136a5b9c089088e02925b5c53716d52dbe1ec83df073630f4015855b0b720ad413b812322412d1e5a38bd50afa2f62079c58301e52db62e089e096d700cc6c14b678b6a16dc04480b696bb344c603815d195d10866d78dad08422fea5a8c04f07bd2d1e2bf8bfe859703341658ead00cd2cee1cc8224965b00ac00e812286073b7c188426b82120c0c13544038c1a3ad20c0c40317f900ce0c08b2d217a2cea018c0330062302a5a1c04300ee047c188441988322d0a32ace2b0caa35bc5f34b4397da35fc20b8d78966f40041854b31966235c232ac655081e2f8a59ac309061601346f74b3197d2104c6ba4ae795ce0c424efc9df0f2e3f22379c6f30c292cbe17784450f2d151e36e8546964b1b3c1e890870432143a3c5c08701061e2c14941d98426076249bc0752301216642c8937113d26de4da8e1f136d2c8e0ea8d128d031a0452a4b218bd625241fa87c0933b16fc4ce4b0998de301c0af8d1295e32bec67b42659e6a3d5c13286ce8b1b2bc448440a985d202a20c2c023030915362a6858c8aa3180482b4025804a2c22160c7f905810b462a882d08ccb01f4332446f897a3a3a111c47d0445098613085b4811b11bc0464b17805630e2156c08305590fb620b83ec9613006c6ea42a181a20a82115d0a51611001e1528006834f069c115462fa14a18ba074c7a101d12056852881495f724fc43281c913112bc648a81c910a92ba67c288fc95cf013c76f4aad812e4652169c09505a52a468b7906487c3013c1f04a8d935a35a223fc6c505d2448408b8f8282b7056c65740b3816611fa536c2e70c1a0d0c11c833d029243143ca46098422013c18844ed826613b430440a586921f0405241f7846607da135d0470be5029639c8029014905560bc8a3702a902a61a480a9224107de13581f694a317ec2fe8a96946f05ec07a81788e3b0a6c3b941b7836e1c720e0c38103aa0702504c73b1402048401783bb0a1d280626c91c31dad27c65b68b7293c7168c52d49d79456168c51649d58b7a2a42186c42d2125060e415830c81e703cc0c1447585aa29bc6e7820b08e914760c4851c937f06244dc85190be209fa4dcc1890a3506160158019102a1d9413381850181266614f8cb2906726fc4194143828609fc27f497b869620da4b7cb6f0a4a2dd2176c5ef05d60bb41e7857280d7129476d83c500d63b024a9c2f71e1125262f882ed1dd925060df81bb09fd24b61758f12918b429c2ed409f8b7e234a01fc09f007d0956537820b05aa373c14b825704aa0d242dd48c18b860272335cd4d1eb10a36146866a88332f945f384191ae522ee25c805f11573b5c79c488d937217045464867952217044de484794fe2a8455588911cea29b20b2c16514012086141902e8fe717dc30f46f1948a40bc54946d9975e061c28d46738ce60a3a302cdd70e461af46ef84812042354c0cf867e8aa70d241748df92242080c108811318862cba23ad03d04ad0e7604a84688203040419d416b82d63b1a19fc25d0642095a197c4c510b905861e18160865b12fc13d431f975e145218ec60f0f0a153c7888ee9035e3e3c83b827b0d06033c1ce82ef158909ee83b8215005d09962a88553200108ee18f832f02ed05862a683d7215104ee4cf85c11461007e0b0813b003e1e14400801920ee1cec1e5823b027a37a413284da8477058409d801f0f0a38d4400802b212a0f2c361827a839b01d41a3825c835f153c87b4161803e0f8c00f86fd035e0734806813b003e1e144008f6d1c6a058411d81b50f0a2004080802b0032153c19687648477181409281610c2e1c5c6ee87190dba00ac784827b075a208411d89f50b822d1a11dc5370dba08ec45f85c30a9e3c446c185b304961c342ed427b8af23acc127831c82c3181400c80a104f604b430b87210cde0cfc43587ef12e640240b0433f9e9a0cfa13dc1250c0a075477483ad067e469443587ef1752314c217824f1cf6094436c85750b5a09ea19fcf1103f21fcc3898fa912490c762b985791d66179c89e41cd8276007c3c288010056006483b854f1c1506be09d801f00ea0d1c0d782d5041e09720d7c13b00ea) (q (ReplayFast.packedGroup 6 0x740b3807103061b14054802b1bf20ba407190bf1786063c30880688303060460e41f3814a00740ec8e2107b21be40d2819483c312dc2de85bf13c906564ee852a830737e436280a90aa6172c0c183a110bd060e2cd904b04861bac85f83ee830331fc6d684151b4d055622783aa82a30fd40a14119832a06c40aa409b81360a3a052c0a5003a046449b80e316e6217c12a4119814a082c0f940f395ae2ad41b7837114c9038e1088f96814b03cc00e80a500ea038c108820316e62d0c2ad873923521d7c0bc40f381c6007405280750422080c08c855b00562d0c3ff83a10866176412d85d303da16d2052c0e30422084c1018381003a02945b98b430ab61ce43c280b5935a3682052c0e30426084410180b5070200744d6815104260f640c988110422080c5a18faf1cde029422580f3206d05462ad81198ec61ce2079c4ad0bb202b4038883681c70c2417585ef0bd617c400e83110232044c2ba83811686038c3ff80a1135a347c61b8d91050e116c2b689ea81c72dcc56240b5803a04743c38203061617bc2f585f103022dd200ec23d0422084c1058203030602d436282e92242038c0848123156209fc07d8361003a03cc0ea86091b0a107c57840f9949e0da40f080f915f63a8c45240f986d2101443984a507ba14042df905110dd03ce1b488411b060de41ee80f3080a233a079c0f323c222c2079c87510f23ddc43b401d816a0ba40c1823d04224484558836106d2082c1b280e304fe02f407c86c5069a0074109820303aa054415b882b049a07544158ab1165a0c34308840b18b216b42d880f31a5d0c360ea882b09fe10ac21685db0b8616bc0d6830c883f07542d187fb19ed0c368f08afb061a2aa458c872d17410c366f08994860b16fc50642ab949e168c30b87230d7a0e2c86441518b9620ac126830d0bb502d60a883810169078620f886882a308f41058381003a084c0c1821103aa26b4155824d048605440f04303894a27b2155cd1b166a0c1446141e183c243b44844151966a1d7c71d8b2102a108f60c1801d06220c244968ae7047a0c0a0e0c7b11ee614dc0e042598ad2347211ec06f0bde15dc6fc838103aa097412c82ab047a1b4c3d8882b109e347c6c88cff1b4215ae2b58afa8da70ff481c85d70865182646585bf10f507d62f68faf0e75060e0c1821104060074304830b0da61b140fa46d3803a060c101820b0422182418582130da607d639d81f48da71e141c08a8c8c1317c418284d88a7702dc2e590ea883f1cac202c8a90fde1b5444941f5a38640020c1c01d061217c4352818303e70b5481f41839bf20c242f885ef0bd60bac26b81818c122b120a6cba31732149c5bd40e385d24484070cab11ec902d64278d64808336445fa841f1b4100760ea801d014e1b140598be9008245843af80b50162075429d873d1a361b4c3df87e70fc21faa020c75f0fda1cf200ec01d041645645f485bb01c20a5a00ec041003a08440a681f30616048c07d80f70f8e00ac59a821304062dbc0ea80e30a6e06047b280ab0086060a0c0c12300560754450881081c708440f9830b0426080c420894906c220440c080e283e70ba43e0919f17e5060620285051cde02fc0fa414d803a08440508213040601045b781d503e622440a687c1005e0c2c07b81811ede33da0c0c1d511423d9405580bd217e010c0c048a18702064c20380e39142038c598419397ee155442f85cb189905360ea802b0ab6048c89091e7168605342278192912300741098211008207cc1018b6f03aa22443e0802f0616210407b894906c2233440849499d5e27fc4a048cd9142038c77c81a491432cec1268243220a43b40f08c1d14fe169454048918056156c091830b224217ac5a183a1129107ce59a8e3b0be217ac2f782e90f8205445ff8948829b0c2c2f585f122421fb45f4824d048602b487681e103e630bc4d74041803a08441098203166e00ac32a804117d2093412180ab21ae05340ea81e121da475a23fc8a5119623348288890883b35a4209cd61082a358a020c01d0422080c59b86550ab600ac39d821300820ba42f984130c22217c2e5907d0742412c85f818e88270ba410886550ab6080c23f841d056e113c2d985d504b5010600e820304222cdc015873b03aa16440208151082519561df8a88883b448401582e9031e03e40ea90bf083a0e644158d7d10b51406450852511451076015818f04fe03e427f4041803a080c1088b370ab600ac39d81d50b22204432a8b430c12112c22383a1083a0c2c02085eb217e140220ec2030ab62d0c1d084471022084439d83051082107405682d9106d10761c0882b109e10725a1d0fd0b6510762ad83ab083a112c25646558ab600ac0a680bb015602f413b8b930b722f94256860917f91646015844f21fd104e1c0882b0327213c2c8418f831e3d9207cd11f1d420d82020c381123e107200ec1d506220c246fc80f90be217ac2f782eb0702064c76f8ae700822b14408801d0f6237dc415884f1b222fd42098d94803b3b7c0208eed003a09748928bf68b2314dc1bc8d9e83270c2418880f91bf20bac8008bfb0326047c2f785eb0be22b1422584471bd6164432a87b10a6e07047388c03015a173c5a185b503da094a601c23d1e45195618485f10bde17ac6fc8ac51bd60c4407c88110a0202ac32a4501829a) (ReplayFast.packedGroup 6 0x48c1d68fbb1eca0d8407d80e11d8e09fc1b484fb0bea0184099897109a61b7c07c4133972a065c5c48525174103e62df838b13b101861b481d501f2185c2108bd10e321c8c14386dd0d7a134c1c589d080671bf400e8033049e39ec8e68134806700741a482e9037600cc183824b026607540dd8ba900c104ce10886c512a61e5405b917c80c3176c24c886a806700e4362813500663ee408f8b67016e373c13a85b304ae40041d0844b05b230f42568225032900ce09a801d00720ba41a4823d165a24b409982b7080e095c0d28ef5032a3f0c5c0853712a200cc030419795f62aa45d08651163104ce0dd8b2d18ba16cc73784ff04fe30fc7b240618ad2349202bc3c508d900e6362801d0dfa2fdc42f85cb02e609d413980392186018409a80570266047c1bc8099232227b2099c01d10be172c5fb82730072018402b81350aaa42dc861827502e61bf41a482e903761b1409990d1032e0944122859b07ca0fec060827f060610e41d6804f0ffe40ec5c8897118da25f20cbc3030bb5018617486c5049609042ed859b094a429c1fb870d04fe40ec3ca40578b9600e400e8bf704ea1b1409a805706f240041fb859b049210d202bc1350b9600e400e834903aa155485b8a9b02e6217c37e82e90376015c3f78ce3190a41640308ea3057e0a042ed845f184501862df8b1a80af15542e58039216e2a6c00e83490c2e1c8c35e87190dba04d45968bf704e605cc42f86fd00ae018415f8d530b1a3a8a030c2e90d8a176c25290a70e1a09fc0c481e10a2e17a413540578aaa172c01c90b7153600741a486170e2e385434f87190dba04d45968bf704e609d442f857b05d206ec362834d00ae0944122859b07f639c413f80610e5634ec0d38cac80c31c942f485cb0c2e1c6436e81090aaa42dc2ec8439075a013c2698ab10a2e22fa02bc01d0692042417486c50bb61294853870d04fe062481d81d31b4a145c037804f06d212bc21a84cf07ca227c53b84ed160500e60b986fd007207cc01c801d0692172c42f85551f8e09145fb827504820b142ed813502e6117c24c82490dfa0ba40dd81d5047a015c0cb89bb06e201820cbcd21060a0bac456406190f6280c0e4806080af229c18289d8807300741a485cb10be15547e3824517ee09d412082c5026a05cc2ed845f04921bf401c81d5047a1fbc6718d131a2a33c46118bcb1a0a0a044cc4039803a0d242e5885f0aaa3f1c1228bf704ea090416281350492087c13981730dfa0ba436285db08be08f401c8de1189236c46948dc71abe302414e8281196500e611e81d51c7a1c8c35e87170d3e1c642fb85db08be042401c805706d2186c1b08e9b1a21015e02b8fc3032d015e36e80570b7e2bec1c64057936e0c642f184cf11b900e62fb85db08be12640dd805706d2186c1b08e0d01ee00e489689d2858b04d43628fb9023e2f543ff84d680af07542ed823d1c7a1cac38b869f00ae065e85f8387061a368202bc4811fce10048848501032e0c5c4148bd10842015c16243b195860b9454243ab8a3e170c6e043a5971639745b442cd8b7e27d2117c2e9041609bc41182cd1521063e00e834905d206ec362818f026a3d444a983bb0f29063e25d8ea905d21b1400e8307022e02dc2f986110d860de48dd8275045e2a420b3c2e90d8a045c08f818f016e09fc8b782750e7640042f981670c2106ee88f8f6503760d82070c4491c1e26fc02780e0826707543f7813319090db60ea87ef1a26466c1b643a381e601a431b8b7086f30eec800436d972e018458d431197f20574652430d83aa364467f856b1a3d0c2e7378ebf0b650c2614e8d2a82672dfc4678133155d0c162108bd1050220a2175c8cb076622d2142c4d91e7217a4865415f82be2ed45d54255830e041a11ecb2d16a107660c3851683073c0c017417982f20ddc1b88ab282f3298c1b78a74806f449c01b416787ea13fa05fc0bf205105462bf857d1a65050e2ad80e3a33e2e4a052cae3162a0dac552406995b629e41bb8a67156d00b645188c9111e377c463401d803a029437c818300d21b14054802d0732038c0d64119967e2d042d18b3c805b060c03480a50d8a0074054802d224237e40ec8e210df20ba4071814302f209fc713851d187a046403a824d0486170c2ad802b05d21b140a885e90a750546890810905d217cc2ce84af1b0600cc5c88167149e169c0a88d5d188e0a144fd4151806622fc5b0823d02a105e601582e9031e131c28a853d092a30f20b3c96f170d05463098c410e32343445f4143814a1b1400e80e3224202a401582e900d21be40a885e702f201c40b3814309fe063c220884d04e62e4a0bcc01d01c6029437c86c5015201a40a89121005a33a40c1802b05d2050c0c7851509e605e47eb8ea708d108f61b685a70b521b1a0f9c3051741060e034801d01c62dca0a8c2e91e061ca40d640a18b4e16a41b98b9f1bbe2a9a034c01d014a1b1405482e900d202841fa83a307490286034801d00ea029436280a9005a0ba421b843509460e6c394885f056e184412d81511ce101a600e80a503b2388437c80e301421b14054802d05d2060c15b81f31cde3bf430884f507fe08f4034819507b207844f683b11b0a47842d38b54847b096c0bc82d90e9222f20f9c0a5003a076471083d90df207cc034818183020652034c0a52242))))) (q (q (q (ReplayFast.packedGroup 6 0x391c1738b9b0ab6057a083cc4b0b69039e173918d2316051407380b3046a00ac08984c5020e02a480e4155975e05520f0c37f1b4907061188f22837700b408c81a7803e361209ac2e7067a3a9409a419793de13c2071c0b701c600ba073ce5905ce46348c580b30462039a0cad01d1a7e145a0c7c02f089e39420c0cb67010e02dc8be802e82cf16fc46d414f816202cc7d7814f21b904d617383391e6e37e474b813482bf008c00c80fb029221746478f451d6e34fa09ac33d194e094a099c1c911c504c62a58586807332f401c8dd082330d0c01641058d8a047c32a9000805b1bf401640b59ec2264a019c5bf11d500b6016891f006629bc12f8279003a00b41a48105016a2e745708aa310722c4c463883d0c06374417288310d561ab435486a30e6a1adc8b1831b1c66405c1c682a50262120433f40b5820a00cc537825f003a00b41a480b502322b8c8b38aa4823300741a4802d006629bc12f8105016a09e43958de11c7a120438c87230d521af41c6838b01a20a7c163868d0232459c1aa87cb0e4d046653587e30fca181205acb11162a2aec53e88a30bee45ec1728c1716161aac356871b0d461cd47d3831b0632395430f80b5025a087c28f867a820b00740168105006629bc12f8349023204cc57588cf155e07243538dd0826704cc497886903920e3435b86a9182e2a3a099c92f10d207241c686b70d6a1aec3548ddd0df6305c1aa91b11eb62a7c54c817d14e5046658c8a83163e2b043018c170d5a1cd48a786210c3e2c3c28f85c31b8216f457f4105806629bc12f820b003a00b41a48105023204cc09a89d5155504d636a916703922272099c2790e56378471e85290e321c8c35486bd071a0e2c0e481cb053e0b1c34688971cc20d543a087268233046458d85bd1601046671e87190d52475c60b8898820b097c1c081d5020a04643f78fcf0daa33842b48aaa82331cac6f08e3d0a3e170c3918dc10d7a0e340e4854110d5041608283b115862a146628350820b1cac6f08e3d0a3e14942e187191b821aa455c8c1714f502960528b0d22e903e62e58555216d03862de85bf13d100e612f817d236900ce00e802d069200cc4f689ad007102d671e8b1c8073478457d8038809f41f43354039908e1b542394033806606044c94033805a00cc00e8349007226b42528a4f0702075405a86170e4616fc35e804f1bc21cac2e185db057e0aac1c58d011b3a15044e940b595f6211c36a893e8143250c030c1c9131900e6016801d102200e44c9834900660e045b881d519fe36842d287fa809f1fbc1c68fb6807300b400e8811069200e42d4802d070202d201cc1d507022bec4e58cfe806700b400e834917ee217c2e585551dba064c0f68443089242dc25290c316ae44dc7c480c103820c3a016c22f0dfa00cc17485cf152216b401680a1009e27b400e80330b9e0ba454885ad005a02841a481d50b5e09d401c8dcf037617542e9806108ca18fc183824f04220efc86b822b026616fc505887b13c216940af40a185d22a4413a80390d8a059c09a82110e7617cc79c8610809f0384027801d00720d240ea80330b8606540508d130fde37842de85bf01f20dc44d940e1809e00741a481d50066170c01c8afb032a0284689404f803a00e401982e90b9e2a442d78dcf0b860d240dd85d50ba60184183824f009e07542df88e710a2168c0af404f83aa2bec23f815f014204641b99021150d00b601691e1009e04d400e824f05d20d240dd818e805b0074016804f026a084401982e90b9e2a442d685af04ea170c3628349094a06b431f83ad077202ac86b87951eca08ac08285f30bea038409981818b7e23a2070c6170e32038436e85bf0302193447041818b7e26d41668ddf13a1038636e896d0c9a2602037c9fd169d013e02789ed003a0c1c016803305d2173c54885af0072373c25285d500c1013e00e8349060e00b4019803905d21b140278a4f0212173c54885af04ea373c2e181a7057e095c03780731562312c1b0827f0a3a0da46f089ef0749013e00e8307005a00cc17485cf152216bc01c8dcf06921294027806184ae1894234404f949e04242e78a910b5e0afc77a8467075a013c0708ab11e5900b601c82e90066173c5488dcf0b8600741a481bb03aa018409a824f0422092c5d4886903aa2ea40168a4f0c2e1c5c3908ddd0df606044388b3b0b5218c469e8c071a263574889829b00620b2c80b87ee83032bec78c847e80c300741a4803305d2173c54885af0072373c183823d00c227b45968505047a069c15f8257239a0602030c06104ae175c77a846680c318948e6846680671bf40198039003a0d24030824b0bb6126425289ed149e185c39086fb23c22bec2a48988831f07545d4886480c30074019803905d20d2409a810902ce24b403082b700de094473d90251562048c24c84a5085a3d941b080fb04fe0da44a0851706da43444f686170e561c644f886dd032d059e01c801d06920ba40dd818f02cd069e52781a70c2e1c8c35e89ef0b7a16fc07c8d531365069e57d8ea3127d065e0f085bd0b7e387c4f340f98b7a16fc4e740e18c2e1c6439186dd0d7a134c1c58b0680c304d401c82e9003a0d2449682b704ae3bd415f8b2d00661b1403083e1006600741a482e9007224b415b82570bb210e2030c109037612945c684391562) (q (ReplayFast.packedGroup 6 0xc6c09141bd927636ac8168b04807704bc23d86150e321b740de803b120906f65268dab148500ee81688fa8073004c1758373089219ac175844910be293c30a87190d52004c1b982af00d200ec25283491c1e0eb41d1803906a220642f68ed080770bac00980690892217c52786150e2e1a7c6ee871f0d9a1c6436e86a906e611142af803a80d3112415784c108821ac479581b900d211a404a884d189609a2034c5d304d2100201dc12f080e01a41a582d502ae00e401d84991c1e11a404b83de8073251448e8039126100ee0de82eb089200ec0e881e1a02e0eac76a41d192223fa40f08a6480770e04484859f0d1e0b7401d856d0aca0e8c211842720ba3e8c6cc8d51103242bc1cb80cd0102088a0dec8f91fd223da019c26f1521004e00983550b7e1854468871711a6167c34782dd021215941bc402583a210f2009c03300260bac2af85bf004a234c46b88e311c22344078c3710c51009625284492216383c31f83c90156435c012822b04ea2052012c9ad1766193a009c03306aa185438c86dd0b7e004c46e88d91b562382009c2eb0abe11240098e0f08d2012c1ef855b098e0c7a009c2eb0892217c1aa82af0a0616fc2af84a1095203c400984c107ba10f44dc831f03d600942008c4b0bde176415b81f2802710246dd80131b7d03c64d688190ba6016e28f8dc08027020402d86150e321b7438b82eb08a606f4469859f0d1e0b7401d856503f617940788012837b267c4d183b303790d562fb85fd06a90de62f284af09b10dce157833c86db1c641b0c93112e624742a3898686b710041ce43598b7e23421aac5bf13790d465b1831f04da2eba1a4c09707923f0a1a1c09d093a141a19ec4491fb607742f683dc8673249c6d58924865f1124335431f9fce3cac2e190f485d700740bc81f90b7a0bac817890c861f10ec283417984c23c440bc896085cf0bd41734305952e409c5504261803a3c44182830f04c2007c788817911fe186439186bd063e24ac18d8994863f0bbc186431ba02a38e4749430f860a05e47888261122e0c3c6eb43198b4e2642187c7190e461aa435e8e6106ea24aa182cf1102f224fa0efc01f038105e600e85bd12ce16f40bc801f0bee16fc0ef82ef06090c36787900310450c1649a88db1e1e208c1b482bf0c69077e0bc801f0b7e16f471787230d7a1c6434b8935124623d4749910f202a3a2406881de8607155461441798b7a0c0c4b385a90b460074486817906e20c1416e85bf11b60b541ba8811014e087c70486a10d2e15a48274305947628f4518902701f228e20bcc5a90b462be457e8aed0b7e03e446d8af706ea05e481343038b7a259c00e85bd11ea24342fe86150e321a5c82787230d7a1c5c34f8ddd0b0a0b742df85650e2224d41b88ed5202e3cf46a98fb1053e138c068868922390bae2de88f485d316fc2de89a085cf15748dd42d9897616420fbc55903ed02c600c80b0859b00ac197415f8ab2057a165c55b1725017e25e805e844706a411140a7803a3462049c0a701250b2600e8ec4858b0d6c1ac408d872602320fbc2f503ed02c605886d883a709940e942bd810a39da156c0db05590aae1f98f5883473f6c0d18450854b09fc29e4287a29e0274135c3690b864572132c08501121462037c06f0b7e4332130c5bd09dd05863fc84bb20ea378c0b042138ffe0c7a108c2312375080e2a785b923be08b20f9c273057907868d8896a83830d1c6c241bd9346381c4d241bb89720f0c42e83d70786277a0afc2f12389053e25c8f3918ee2e0c42e8120826b06f4634412395ba193456a411f892a3cba08cc26f04c1023e0478ee680d30e046b28d7500d2192c1f48832820b4264025919881cf06e406040b38c16212a054c9670b8223aa035ce6f0a0a16da009c3950026200a016cce5191605745e9401d803a01ac36282e9005a0d0c306823920aa391c55f80f5040629b488c83a710bd01ae016834305ce007411c80a900d6182c19c80b3003a0b9c3058343047241540a48a6d026a047c7c140a9803a01ac01682e706863cdc101821117b901ae08c801d00d600b4173860d047241542018e591fc60504059838518860aec2cc406b8232007401682e70c1a08e42aa8e5e803b01ac01686c5157e084410182e9015230341a18e472312007408280b70ab607cc0738ab1029219e411f836506c216b41bf811d8802176a054c02d00d6007455f821104061b1408e80a9187a173409181e1175e14f47954123805a0d0c0dd8b7c823b00b41a1801d00d6462455f82031c8e04140dd821102462ac407d87c716f901ae016811d00d60d0c073815f157d0476035802d0686462400e81bb04ca04741018211029e044c6c2878501c5053e8df8b7c823b2afc016411787d222b2035c265023e045c00e806b239600b4307821323120b9c1a181bb0f4609aa035c02d23120074035834304ca045c08f811d029e080c0e04265805a0d0c7234213842609920c1c1ad220e060a140c2bb0329094e121833684a3179c2f48e9f03290076129801d23120942135c0b71c2e17cc11881f484bf01cc075415582aa00ba129c251068611d2128c1bb0dfa27b211ec5b50b6e156c228422f805e33a407a84fa84170a0c164415f8422080c723815f0245053e0a780e283e7084410182e70c1e2e6c19e83390ab60524059879482bf) (ReplayFast.packedGroup 6 0x41c2eb814115ea007c13e88e881e737cc63d40e99dd2001c241817f01d2153c7888051011208145d7803f0a2d03a605284ab1dd23c44241817f000e17a40748205085210fc2f4848302fe1a0c28b80fd09fe1842074c1e505721a0c5fb81d90721031e63484bb0e9e082415540a59e2208142a78ee9090605fc8b584bb000e1d3c634403f8be607a40818682800f120c774817f000e0e6c288836d1dd23c44028854f1f1e1d942e98f890b69001e1ff80e909063ba40bf85111e2201441cd83ad0a9e143428f849901121034214842f1e4a12ac85391271896041c15882711f7e09cc3e98683007e075c00384f301fd001e07684e10dea066489d8109000e03cc6b680a4800f3e346d18339000e04dc3368dfb0d96190c7558bf117f22d1c1f840079762327c64680c7000d0ffe2418ee902fe14442e980bb1dd23c44028839b0a9e16d43b28f8f1f110fbe1b7894287d70a6c23c416587de27c45bc40539a5a2f846b08c3100a635aa070c0e102c908760f3801d04390ede79885ef1fb500f625885ff0a4e20141b084eb0e5e1cc439986dd0dce1bec72584e90a8a00f438383eb076d0fde6fb848521aa1192095c54f025609bc7f282cb102a1dec15d803287eb1c6438b86ed1bba0d0a1f9c60f0a7d0fbe4f88bee87cb2324447837111450f866778c9302ba2f6a1efc01917b10f66064838902ba2f7a1b6c0ad1dc9045e1b6840680c30754030865310d101860308b83080e35d2030c1d519ee250c4be8061022e1fea1ebc5bf15f50f565f58cf91a62362c6bb80cb000d06d62f481b4879335a46a78bed1af2362461a8c9d18ce0a7423e81ab1fe50ee600f838287633c7c74b8292804f2e0c013431f8c1e0c7a1d5cbaf1e7d040608085f2850f0bcc14343a387463ff21d3d0772272165a1d1c21507450e9622490fe874708e439b8797229609ea13ece1b024a09f21cbc215040a44cc76b873b1d7609ea0ddcf4b1e5d058683a816103750cb602f91db065a408a1cac54f1fcd0e4e2b9857500a230321c2c3c107aa1e5a156c60d05590de625c8de315790db65c18b3286d742cc51a431f85e6452212fc09504bd0c36178831e836b17b42f88e5e826b06d409a830c85d70bcc07a82ea86c3428c402435585de3c3a1a8c55b18b90ce65e28c2119ce33f40298d02830b42040c2431f8402404a18dcf2b1fce2d8c3e390ab037237d2186c4bb171d0bae11c9054857b013410e42ada0aa03d488c429185e2395a108c2ef04210a1e26291d084d7130c01742699db63a42111c5f1181907ae043829083a31a948ee9182839f0b548f441bd843a079c764412f97da023c61a4123888e0ee42ad8f9c81e330f42da8275005d004e00e801281df365c2c18d36813f41c4500401381de004c17581230b9615540b98fe701e2129407c85db057e04bc04f8757048e19dc482412f824603bc0b98013025e1d5c4ce412f8b7e26ba078c2eb0aaa3f9c00985a9139a26c43158957129a03c44a741238026168c48c8757120103be07781230eae004a091c01305d6168c4848907123a24642e585551fce24540e7891281df004c2d485a3025e23c447788ed120203e41b5890511f2409c47e404985ee3c1201dc4430b6d00e6137882323320b2c04180970ef6205405f82ac8027004c175855f007200ec077812302e61e2c52786150e2e37740f58369009206f431a82bf104607e43478913123a476448c41bd802600e401d855f05d603bc091878b009207ac1b481d1037a2a120e8c8190a4a24ea024c2eb03d60da40b98a4f0c2a1c6434b826f0596074431a82bf104647a40fc80490d1e0c043bd8aa5153a04242848f39152907ae13782cb22ba3c3c1b185d50579074653e81bda2ae1a3a091c013007203bc01d8123131e251448f891d12623ec42fe868f039618d43879166824709e417585f71c5e1c5c6ee8123037a18742e1819b123e20648138fd10a4a25d44308779117506f671787171bba247c49d914f1211048e71787230d7a1c6434b80a521c220641c182fd090224f41c5838d01a20a7c0cf870f058e405434687e50fc61afa077c47b0c2a1c5c3918ddd01de05cc48286bd024606f45138287141d048e0918a2881df11ec30a87171bba23f40778904807700e400982eb0abe00ec13781730f160b2c52786150e2e1c8c6ee86bd03a207ac48e868f128a07e40f9d199061a025c3bd41eb949e185438b8ddd04f207ac0f987171bba088c4b4908d121d088e38b8ddd0e321bb411185250966419c2f783428447244c3ba87771306405c76a85c70c0907ce30a8719122a25fc4c5896b0d1e152c259856d21b507ae49d893d0a4a0274135881883a3241435e817311e2048c0dec8ed211a23ea091c279149a1ed43db8a1114a6405c76a8d531f6a171c2e2852f0cfd00ee01c803b1536185438c836103d6048c48f81f3204e40b44ba4123814a163c40c403b8072004c01d81d1037a0e040f58123123e366c0f9ce2f0e461af440c8541071907ae49d893d0a4a247c40c41d1920a00e423d86150e321c5c6ee80ef149a290c5088547143903be48f88ed229e23ea01dc03900260bac24c84a5007603bc0dec91d0c3217f41b640ef825e38bc38c86dd037a38bc39086fb0e321b7427081230a8640b4489833901de167a091ce2f0e461af438c86dd0d2e438417e85a103f2))) (q (ReplayFast.packedGroup 6 0x153c7ed82070432433c227802e802343740088340831f17e43798586830f0dbc1dc40358bf200d20c1c70b05421a320bfc5930a6d05c62078471185a139c33686cb1db105ae00c82f71e6202620a6c39b182237aa0a0cb910026059207dc125024203ec26b413b803a048209cc58b0bb504de00f8818826b355c61385b682630bbc880411989760e92083c52904c504160c5818e82073dd48a7410196e2004c4e540f397ce106a01ac6070069032644d88cf1fc2229a01ac5ff155d00b60798011803a00440648a5b005a0d1c009402d803a004452e821f0192296c2fc8241005a185438f8703026228bc1228249069622241908327006a170c2fc802d0c2a1c8437d8a551e32176a064c2411e2100b678889e280230074122824100223c4400f8103003a3c444eb801f0b46169c5098a33005a176c2e18dde805b12940bc40118bee007412282490482087c30a871f0e421c0c37d8101068e0c8419380c91e2200443d5888114561ea409885c30b8e17142ed8499145216fc2a490630386067c0e3861b1ce60f82008c01d0bee185438f87031e220c4c38b8ddd0022221409885c70b8a220c01683550b7e21b2016c73f10fe18b41b791b1039604e46524011803a17dc30a871f0e061c8c35e87210df600d4887802d0262170c08285db09322874008861b1fa1041600e835506b100b62fb86150e461af48878f11143e0d544d3838f03aa0a0c01640c9803a28b4443810501923c4452b40c9803a0d542df89a8806b070c1ec81c9005a032401a8bf8820b0074510862d06de0c42081c01314ad04067888dcf0bee185438b869f1bba087c0098a2b1426405c8b18e090b86287c16d85b50aba0ada079c01d1205006e00d882681d7007c00940e981d22f2c20b8d0e81d3341c3728bc6818f140c29b40bd805e1ca40c140a98a9e09bc2bc811916c60412052c6970dba0bfc2f1906080c30dbc2d1862d202a16fc1c188190c6a03440cf87f480a70da41aa403d8d2e1bb417e8e890bc62b2456385071595001e30a8e2f0bf22cfa001c0070752000c6f5853108a23ba478880bd091e014410185db1fde0a241268f95047e1d9431785670496222c88887ed02e2106467b805307aa1fbc1f28541107d000e1d48007011202942ed85ab0ae615d42e580510006079412182b90fa6122c01e843707b500f600380a50bb616ac2ba800303ca0ea42e582b9048609042b9805101121f4c24584190f2e00bc08083351f1e0f2c829803d072e045461f80f3079100f600e81a700c1000e00380a50bb616ac2ba857300a20ea42e58089007a031c00184bb18d202a41048c7b0436400430884f3227502a600380a50bb616ac2b9800307960ea42d785cb00d600f4063857500a220542e18f8f18d2147c1e581f90112247c07480290152188c39786971f960e0c7ac81091dae0c041a58413027503a6044827a8007001c05285db0b860ea42d785ab0ae6172c2ba81f900a220540638089007a000c7c78205175e145c28f891f01d218ec311872f0d2e041c744890281d3259c07485c1141a40bc4de40e98b8226aa001c5750ae601441ed8df3042e31ec176821b0a2e414c30884f31cce0c1c6a58d651a8630cc0018cd2818f00f400380a50bb616ac2ba857300a20eb41d485cb0b5e170c07583db081a007404487970fa60c4c40a81f901d2031a075c007014a176c2e1848f0b560ea42d785730b9600f4075857500a202243e9848b18d20f2c09a90ab21ca010c112831501e7007c4aa40eb8aea014404483a90fa61e5c1a28397062615d4028881503f20eb41ed840d018e17a40b540c78abe145c2f9851f215617d433980c70c76040a063c1410b8204da01ec3a9000e02942ed85af02fe16ac2ba85730a2600fc2f580eb1d8617d461f8051102a00f407980c6807b15d42b98051102a0f6c00e840d052605f42ba81f90ae60eb42ed85cb0b86157c081803d029a061c48140f39e0236d201ec0f3007a041a0bfc007014a176c2e585ab0aea15cc289803f0bd603ac761848b208a22dc0bf41879bc21a041b78df11449053650b8a230cc62862079cfa907de39fa01ec0f3062618ec2e0814d15a22b3401e8ace820724c408190f31d12292c31b8a5e82071a6c34e86e10e46185c0818b7e82ff001c2ed85ab1ebe3e3c0ed414d829a007c7d48ad9212e2b7a075c007014a03ac2ed83a90b9616ac2ba85730a2600fc30885af00a2205461f84f881d7001c05285db0752123c2e585ab0aea15cc289803f0c2230fc2d78051102a173c0448147030e03f462580c301da1384075874503aa055c48f8c371aa232846cd8d451b3e01ec14c81a91cd903ae2ba8f8f00e6414c075414784f615d20a0c9f9140627cc1b08a0c826f2d145af8b5b16a600f45a641079392170456940a59e22029414485d50459029678880a5187e0ea4044903b04f5040e703897081ff179c2f7912f21b902962a785750baa0292079c9c513860d844e340a587520292074c4c904f502962a78ee90b6a01443b28288800f3ba4788848302fe001c04480a50956411407480f320ee1a0c5e685e90a9e38d42558103214e041c154839101fd040e0a3825481ff17a428b84ab1dd210bc07e83371e1a0d1c5d48869003e0c52079cee91e220144044839b0a9e38d42558f2501e617cc641851303ca079c1038221045a) (q (ReplayFast.packedGroup 6 0x44c83d839f013608942e985b280971b0c0198f3920f20e7c83d8113004e012c05a80130b663f6c2e983811396107204dc9510b7a026a089c39920f1026e4a88013164d012e4a8801312a900ce02580270442007436183cd07760f2c76d878b0136075457d81130ef600cc05681da8227272c67a409b8136012c013822103aa028467b409b804e004a025c6c307760f2c25c91c71db6472c3c588ab04da080404d4027803a00b417882f3004e012c0898089005e0e8464a8120822700b417885ef0b72021c55e801d005a0bcc013804b0241033e12782528097009c0239194804f009c067804b1e85033e8ca8027805a17bc7d7802d05e2009c28740c585aa19ca013c02d05e20bcc01782ef0bde0b64013860f09721ffc1cc85b309fa052c7424027990200b417882f3005e007425c802707323ef201bc0cd053638041f5402d805a3f242ad854f0aba00743078f43006e052406287d1005e012c8ca40c58f16033a01bc02d09723d0c7e4854f003a183c1088023079a1e2c062402d8c1e00747e4855d0ab600b416a803681972ba447840378972203c76b8036805b00b43614037901e2e0c323909f0241008e0168f39029213140168287035e006401480230c1e1bd42148249022613ec0dc82f31d7a00dc1648eff03f205f400e91450e8e0da40ea8ba904be214c8408e7f10ad00de00c8029004605242628de7050e183c12481b91dfe05240ea8ba9050e1314011860f1ce2176c19f84570b86062c0658997014200da065c01f0195044e21586f481ff15c487b402d823a05243078029098a13ec08980f705e600b400e812507961d448a281bf1e623a0c14683b0805b0074016811d022604941e28179014100b608e81490c1e1bd42158429098a13ec08980f70212007409283c50796052401180190c1e00a4124802d037e39c419f402da1ee183c0a484c51bce008c00c802904921bd420682f300560d047a280ff046a05e40ea802d14b22c645d088cb18762f446788ae505064264503402d82f21b5c7c68bd119e20a740168bc903fa07fc16387730d222edc5d686670d1502860508868823b053c0a4860f0dea0b3408e824b02ed04760a7811d02920bcc3079144823b052430786f5059a007426282f3023a037409c411d8c1e00ac0118019005208bc0df81490dea1244166814f02260bcc092811d02c234e208ec4c5004600a43a887fd0526162c159811c829f044c262814905e6183c00e81250dea053c175858b03de196473d41ef85e60074092814f0292183c37a802b00460064014822f092208e41a081bf058505de26282f304520c7a089c029004600ac76b81131c0a0f7c0bb8ffd059905de00c802300520982089c2f3217206bc0a48023005200640f7860f0dea10ac26284fb00563b5c089875108aa090452381bf00d205da0f7c34705e605247a2831f0056006475b80290046183c37a822f092207bc0df8a370182039412e4261870a15c4606425583aa386c6288c5f18b60e244a1424987f21bd413584fc808b137c0228f80848b016440e424390aa243c08688ec847f089486a841a845b3a34494413390a204cc46b422780a20b22105ce89125105de0bb8ce908ad07466548047024a07442dd40cb9a26301c0658d271b4231bc58491e30c8a1a4c6c2822704163572113c2451a7a0a8c330864106263c6a110c01d0695086e7978381000508662ef819d803e185207dc0fb09bd034e2fd86130e421bec7a090970a4e06742e385c501a6150a0ecc7a103b1084e2fd902a842315541a842098aba0842103cf571649080e1a3829083ef08040fb40b1805202c20adc2650425055630084b106de46c40a3c6710e5e158c7aa412785de0664819403d9eba3222003c90b12a21e8401e854f05de001c7e4894b024e007c2fd86151e221c640fc8215040a1a5c39d830102123d24788820f0f19049e3d0854f065a2c9c7c78b6c800f1e842a782ef02aa001c0d78146800f0d1c17c894b024e13dc0ad801f000e1c6436e8203115e089c595420385f2252c0ad801f000e1c8437d87190dba216c113896b15de07247a0415b96722d045798b29115a0dac71b4127868e153c5eb8f111dd2024c7af824f04820eb47028efb1e5e049c19583250b86080c00f8d5d180e34f40ad8caf0d0a3682101cb3916820d8459441558f420bbc0aa83a309ee3cec7be415584061e842a782ef02aa051e377814682ab153c5c28b6b0aea080c3d0854f041e0854102827b02aa1ffc1e08d7b1f6630cc22c894684071e842a78029003206bc5b58baf063638142b9403d9e2240340fc820f221a10ec4aa801f000e1c6434b803d1d1211244e041e5803e38ba0f1d08106a9076e16782670ce507660cc80a8839731bc6ae8c071b4236a468941c783f205e20d4c30d20e506262298260819303ec2f68fd2817b12ec79d4093a24615d201bc8cf0bfe0322012c02506e60abc2248093087a26fc2608036804b0abc05e83bf09760f441e28024817b0dcc157801d0892217c0c4809304ea06a41398625140a012c7eb86d10c7e2ebc85583dd0f8e08ac0c58f7906ba0e7c05e8ec31b0225ea0d4c2af089206244df846904e61002049c2af089206246e089bf04ea174c0498c4a8307020423b81828313112415791b5233a16dc08281890b9e312c20081e2834f072c67585488333) (ReplayFast.packedGroup 6 0x7e4004822d0f1200e40bc400d80021e240068015008e002434b805d00ca01e43d287c3015205da03cc697008e0174032801500121e2482780130f72153c0ec9133034501963d7904f0f89005600a805d00121a5c3c480790256084a02ec0010d2e1e240f2819d1ba61eea00ac0010f12003600686a90d2e1d9c03e8014801b00340ce4047806e002403c804700ba01940cc816080cb01743548065042216f43d68e030fad019601b820f0011017612e8008808f020403e86ed0cae132c00086970f1206fc41a904f03ca1f2201bc08100fa1bb432b84cb001200043c4823504ba07bc41a81e500710026004801d008e00dc2e081fc808f07e47888009049216f4129403780021a5c3c4878f209e0bf410c8790802b005465e8e03045d00563d3904f0f790036354869700fa01fc2ef835705fa1e9a004c001003a1e243aa85bf0efe3c440fc86970eb200243c185f9209e0674319814e801300743ac87550b7e1dfc7fe8db7001900060b486a905f2380c00080090f2616fc0ff82108013002400082f9024e1aa402381f9002a476c1084015824e0004004804704f21aa470187890e3e1b3403c80130626007c01387dd061a17ec00a83ad07a60f141df873b0faa0c0c3c183f707d237243ed842509320b540328037174900563548e030dda1a5c03e80812356390400a404788a61aa4701878905f2132c37686970dfe01f4040830105fa413c08485e10bc61ef40ed801f042215bc1d691ab002b142c3ef400980021aa470182f90fae17043c985bd07c60842000c0010226003478880090b7e16f43cc400d8d2e07e4827814f20a61e2400f807b188d00263cf85c110190006089878905f2049c34b807b00fe00040fc904f00120f4c1e883c5037a08740c79043003e30aa004c1270d2e00040fc8301021211bc17e85e300f2044c26e8f51097e09ec0044001824e044c34b800107a615e4720800d08920026376807d01020022006c69707a63904376807d010211ac0238f510013081c2df850b0f390006093805f00f21a5c093814b02261c7c3818159000201e405682751f01000603c814b015a09d4017873b05ba0024051807d0102042407b80f506021f1c05b8e870c6202643128ef51c4e02bc0008cbb002a2efc667815d00b9000607a80f70f120034000807d0b5e16c42308f1121ce063c307860d07e6007c245878301e2036c06b80c119b231f466b8bc109ce0fb206bc5df0bc2035c2c440f18ece01f41948331196a33441c48cca81af002403e80db18e632fc5dc8cc1196205740b840c18b062ef465c8c790e0a333205bc07904ea00bc07b8ed700fa01ec3328c190b5e16c41108c1f2152439c84187830652122c06b8c14815b0b742f0807902be02dc056846301ee00bc78880f1031d02de03c807d010201fc66485b901ee02da056c079088611842bc818f01e200bc07b80991c4e0d9c05680c0831f071c3c4415f85ba17843c480790d9e057c0c784610a1e03c40e3c0130f99063e040807f1a2e0bec62b415f80f601fc61282fb181503c63c4801f00f200a4173855d02be03c410f87830b86063a0acc1270e2e377434b807905fe042436781590bda12fc39d80f10b8608243b3878900261f3480b884882b3049c34b82ff021213620a5c5f105b60bfc084846f23261dea089c767024e1c8c35e869700f209bc08982cb03e601e419e87670f1209bc040807f03f20c0417e810905b63cc4787916f06d20e341c582bf23d232dc80784dd08c216dc6a08c91023a170c1a3815907721d4a089c697024e1e2405487171bba01e4089817903f241ac17e82db1e623c3c0c583690cfa170c3f9814a82271e240e38697024e1e2405480410dda0bf42f182070b7a201c40481131015081e03e80810a1620ba054c0a903f20c0417e810905b6081c130c1d92065049e3b8812703fa1bb403e80810cae1dbc3bb825d80f20cf400e822c83fb09247888771003a1dbc040807d0dda195c35487590eee380c01281fc849309242df875484931bb4354876700fa020403f8817101a195c417802510923d3c3f441278b7a049c12442538b821e7a124c5c10ea9049e229823503f2049a11ac1790f11049e2298697024e007411a904f0eb908d637686a90ece01e403f87b90f4a06fc6e881990f4d049e2298235003a1aa43b3807900fa01fc3dc81270f4e3d3c3dd423588a61aa4701877f00f2049c3b0422f803a1e92116c7590d52380c3b0421380261f3482787b884233a043dc41ef8dda1aa403e8081037e084470181ee84231bb435487d91c0606fa0ffcf1103fb1e4c376869700fa02040fc82fd0b82178c3eb850b221a11243ef41ef8cae1f7a0dfc07d010206fa0edc7d7040e1f620dfc7af0cae1eca0d2c5bf12a105de2de87cc82d300743ac41618efe16f43b7414f8f2217043e140db99be330c2c18cd481af160c60d40c180f20304189807d00fe118c663874501ae036c19183211775052e42485bd102504e60e48f5a823b09bc0ee83b7036e16da089c6c91b9a05f421d83b6816b38bc39086fb0a4e421438b8e15212e20641538551042629a4007c3e7001d026e11688fc8097001c51a40419e7200cc013804b044205bc0b4809b20ea02d4009804112a237ac0d240418066009c009821112a23f6c1c089cb0081026e02580271e7208840b7803320f2)))) (q (q (ReplayFast.packedGroup 6 0x2740798a4480873ba4077403f81de3c440fc801d01f9005607783e301de153c788908f002a03bc08991370f423c44774801b149e153c1859077057207e4847913322621cec00e80070ef617cc30888ab0442075469784190c2e016412680430e4200fc01580ab015e435c6ff86fb01e21d94228888b020a011c08f88fd205e223208fc5250fde03cc24d8a3e8227153c84790bf06da0e1c00181078ba63cba07ec90501e740bc43340b39ffe193421d86db1e5e3774460401b840a083c10a854f10be172c0c983a90ffe02cc6fb812b003503be00980df80fe245a05ec5950571024e1268418807f00f4083802b8162153c01f85b300063ba401583bd1e22153c01f85b503ce16cc22687a1079e0acc3d0854f01262ebc774819501de062c3bd827f1eca06bc29e403f8056153c0498ee90f4200fc83b8801175e173409a80ef050100fe774802b077a02c42a780931e22000c2e78e7903ce08ac1f18276805741dc05880bd0056001c2a780931dd21e8401787ff03a606041e18e790a36147c08f85c30ba617540dc8c4b02fe43fc7c9835d214213cc07980df003a04a40ba82550c764692015c0b1017a153c01585151dd2145c049802901de00fc001874b043500fe0588029017a00ac28a8ee90a9e024c0778f110a2e00fc08980fd04a20cda089c2b90662000a015cee90162381405e8127023e00ac01480b10a9e024c09a80030456044a09acecd035e45e2093c3e31dd202c470280290a9e16d42d98003058a384208fc44d023d044e045851a8163153c0498f110f420b44224839516c60ad40f38baf005e1f1c79580b1031637d41ad8b42820f00f408388950a9e049c089913301263c443d0907704f6064c095c7a10a9e1dec059903b19460a92093cf11089200942e841138a9e3d7c42f4107807a153c0498ee91e221e841de90771f1e200408985cb2176166c4228eef1e0e08dc7c4844d020d044e1fd83fd0856172c5d78eef022608a43bd81ec82273bbc12d8b570512041e152903a817f09bc1af8a91017e0aec11e40e185ba0dc434c40a98e320032053ce8905be014a030c3b3000d014e39186bd0e321aa48878e93093e2d9201ec93b12fe26140308113007a029c49382ef0152014c070896911c2416c13783551e62218481a81351bb23ca2029c987014e003438b8ddd130216fc4ba88e100a63a2a054c987014e003438b8ddd130216fc470802706aa3dac4ba403d80c2249c4c3854f022600f471e87190d2e02a4847895d0b82238201ec54f022600f40bc81f912ba170481788e1020e244a01ec969007a0f8c470403d930e049c48988210079049e2a783c7000e261c71e87210dd225d4090c7a1035e0e9a089c01d11f5018600e88fb00c207e44c28fa9130d01864c28f11014e1dd44c085bf00c2261a070c5bf1301029e0098980814b059c4b0406f814a179c053801d02f207e400687171bba1c643768697020e065c070806f0686178c25a8538820f0d5413781a306fe0df40158ee2814b0074052801f06aa09bc1b482d50ce602bc11e85c30706422c4b340a582f20034177819701c202942f984af07ea01ba052c5ed0149029e0bc80410972183c164822720d102062ae802904ea0bd40908b63206101fe1898013127e0c4c00989950bfa0dc408980810c2a0e0c40c8f170e2e1c8c240819f0d3e1af41c5829f01a201fa040c3130226020415f81270256087c0a385c30b9638a40fc8107014e001a0a3c3710626004c4c490271322155486c8978824f0c4c0098126810302046a9407f80fe1722040cf150d7101fe35986c100fe020402c831682270c4c1b885fd0026044c2d38007003a23fc095821f0afe19d471482bf03f2029a095c371215e18e47d5411380260dc42fe861510321c6438b86971bba2624292898103c2044c093c01d11fd041e78880130631001e0038955024e001c0d2895712a216f446c8955003e00743b588f3129e251c4998061124200941aa87f71ff101862fb800d0e2e377438c8697003e3a247ef9015030e01840fd8106800f157c00e812b0626001c479412b92aa0074485854f0aea07e481788f2824f004c4a8412185ea34d2089c1792082245a023cd6719f2326c0238668820b317c62d8c5118c6060c63040158702005207ac96b09623f547d08e8c81e320ec31740efa076056a073c5ff222e2e9a06dc20b11f9035e00f8c4111fa149451381871435034e00687190d2e241474489308183153c867826f1cf23a547af40b782a203ba03dc37b0d5e01ea056c4c307423dfa052c1e9044e0af426d40a39c36314a000c0010489026600080d280c3000403040878002189a010c001004102060008fd880ff000432e407d80021afa03dc0010cb501e60008e7280cb0f5c099405d86ee0b9430184b10a4e051c745404d821a0292025c2b3010e1d3477940479b1216046bb4037890e039a016c26f020a3cc200dcfc11bca413200bc307024a15c400d804d024203dc77880171706439c01683cb0ae20f44127824b0482157c39d822103aa0c4c75c8cab062a000c00f851b00962e4429b9146805b0f2c30582cd04410056001910c801314a42e28c4080031e2400087190012003600f861880131d7400087191bae1e22000c01d001200043c4800d03f200dc116801503ca0674177881f0bf600b44164015801a) (q (ReplayFast.packedGroup 6 0x17dc008801903f2007c0068719006216f402687230d7a1c8437d869700b623d417e88b30eda257c17182e1076a0ebc1aa8173034e0da44b1863507720e34004829f038a021a02dc8f5001a1c6434b8e89124500c600885bd12b100660bc80118062004c02682d5002206840154011809a004c0068719003e004400c81f91fea042445983ad061a08340238031000e0ecc34b8e891249011e883850e808b101c6fb885e80573b840b9826f03c600ac165806b0886173425084968033004c0ef804d05aa07ac009830d00220be400c8047008a074414b40478026013416a81eb06ea40341868031000e004417c800d0e321a5c00f8019065e009c01e8117052e075404b80fb1f02037408480e901361fbc05a87f08063013402380950106004417c8013001a1c6434b801f094a00c445983ad1c1e016c03182fd0bc600f400687190dda1a5c06d80d3061e1192031c2ef04de078c8b7906f0b9a231202dc09501060a2c02d81e308863baa02dc03d05f2003438b8ddd0e321bb434b80db01a6027417e85c30bc60c3c2db4031809a00c400981f905aa0732023c013003e003438c8011094a11b41d688b303f240640264031807e006600882f90026013400c885923a600c4025836906de0d54023885680633f544b540198022004c0068719009a3fd40fc8375001a1c6434b8e8d20bd004600e8013001a1c8437d804d061a403402d8031067a112403488fd0022006404b834902320e942348007095e12640b68543148a149c520401188922cbc5d787c70a2a0c6c7808e450bce0042018c013009a0b5400e805b006209bc837903523d23b8c04a81850077312c01d40318026013400e805b061a018c556803100ca3c040c88fc480cb0134009801d00b6018c55688fd004e0c3403280d70096170c1b48c3d0c1e00bc3cb8287029246f419d4065801a1c6401e86dd01a625cc2b6864c80c70074009900d009a0b5400687171c2a3774482806301ae001c2e1901a80c700f40328063144229a450c4065945a29a449c4063848e3f7a02dc04d0abe1e2a02cc2cb1e09012e00687171bba007c1dc8e551fe2170c02540518a2a00f2026c01d0b7e013446a85bf11d616fc4688013001a1c6434b85bf05be3a2402988d6809b157c02680130b7e1bdc028803d0b7a0094052405180ca003439186bd0e421bec337801f06260d347ad89db00a221f202bc29f00f1014678e8fd1216a072409c80d5053a3ac40b181ab0a4601ea007c7171c2a377438c86ed213a14b400782a71ca90136026805100260bbc02b817900b600fc0c480250b7e001c009800d0e2e38546ee87190dda007c02c88ea80b745a41344059807a016472a8c41054e237c007c4b50aa239240078dca80af16fc02b801300c6403402d4063803a157c0fc8013001a1c641748ff520da01ba02dc01304d20d1c00f80250a6e362402cc03d13f614944fb4057809a01462df88dc809b16fc37b85bd11b6004c00687230d7a1c8437d87190dba007c46b88eb034e009401e8dab1c3a1934046902c803703bc0288567009a006c06c80e523d101561698178809b03bc00e800d0e421bec38c86970386013401e805503f2036c7ad80d280ab03bc6f690e3028a0d1c8c3805102f20b4c0eb81b31e5101366f6805521c60144077801d009a015c0bc82d32365015e523860f028a0d1c19d8d23019e08ea02acded21c643c4077405181de014428f8f0b007a01544ca8525131101562df86f70a4a23aa028c1c301de007c75886f71311013607781450c1e009c64084b90366115c3fc806306f23eb413481788097016c01e40438abe00fc02181d51c8a028467f8cf7020200748de80a28087129401f804303aa028467b8221003a46f470d8c6a80870074021803f10c625ac49488fd01ea01340548b76808f249408688ee8087007401f896b11fa3f5487080431f4a25da021c88f0dc622e201fc01d009600fc76d8043002629447b3803d078a050430b87190dda011a025c493078a135c06491828087124c434803f1db6012c7b3803d00a225f44cd8043125d01464948aa316ee10c45ce404b9ece3b6c29b803f078a441c0258b9100a2020404f4051844202840ea8cf8809700fc00983c5220e3d9c01e8edb1d8210ec0408f27013e01fc57d8aa11f362a5a023c9891c1a1264232843b1b9625e2021c0b9123500fe2528043078a007401f80fa80873b6c1e28465088e110c806840b216100fe1e2910700ea0d1c8c18e19023641cc26b803f04620c344218db31cd206b402b84430666012c2da403f878a01cc2538438806317b4111402b9dc20d5413781e30e86123200dcee1210204c200ac5df0bee17f417e8a14800303bc3d08ee91e22006c0778ee90002153c00a801d061600ac01f85c3149e3c440fc8ee9075a02c430b803d0e321c5c36e8ddd006100fe2a78f11000e176c5eb8092806319344b5809d0de100ae774845d020d0006077854f1e2200540218051003a001c8b5885f1e5e170c3ad820f1d96011c015870917ae17348b983ad0442055c112800701de293c30b871f0d9a3c448298499095a030c01f80010b4e1222000c63b084e108c02a803100ce18f41c181ab08fa01f40008308808f03bc788820f01de005401e8f110086153c8b5885f149e3cbc2e183ad03f2007430b87190e2e1b746ee864d12d6) (ReplayFast.packedGroup 6 0x3db43c5804905a600e41bf803b03c501260128f6d0f1609bc165807500923db43c584a506ca0b5412f85db00c606da012c02500e70f8c0004025800e009401e826f17ee01ac2d2854b00e6001403b81f90ade1c043708daa80ef0b4c015803880eb0b540d8807500ee3a0c2ed40778362075c06c91e880eb06c4726407387660012038c0010b7a015a037c5bf000300044c940438002010a036c001014101ae000899680d300044f640678002386a032c0012111016e0008afe80af00044b2405580022632029c00111d1013e0008b7e809b00045ce404b80022b4a018c00114e100b60008942803f0004497401b8002266a007c00112050036000897c8013000448d4005800225c2001c5a5000d0006001800102f2476c0028003000205e40ef804c800b07540048afb000600040bc804d003e344a000c00101de007c00081c100a90006001800f1802003c002801b0002003438b8e150e321a5c00f81f900060f2c2b88007005a0bf416d803103aa3f248068f591a2600f409987ef0ff629a42e0895a8063006c002876300060f2c000857103f2003438c8697005a0bf416d801f068e3f2480690d5000a006c829800f1f0e055c1718301000e44cc18982052262132c39d827b027a3aec64e803119f6159c3758ded069e01c420c4031821e1c1a016c0030ae2003c002801b20a6000400687210df644cc00f8313040a44c4265801d11fa1e843cb827b072603b4016803102ae0d1c09e8f87193a0444482865f09aa398c3838f4080630074000801f03aa032c689402d803e31ba007c0032266081489887a103ea3b5c000801f0006136426b80171b0900060018f27000100160078003006205e410780410402002401680050582059429b80df068e3622016c02d000600c40bc820f008201fc004801f1396014a002c00f03aa00240188179041e2bec16a840d00fe09e467d8cf30482093c6768bcf05361c740668004805b003c001803102f2083c020807f041a080400e800904de00b416a86732156282417b903b00de02fa016cee10f9d003e001803102f2083c016804f000600040068009006205e4107802d007a1c8437d87190d2e001c02081f9003a059406d9085001e2d62016c00300023b84177803102f20834100820f005a01ba018c003009a007c6c2803100060134013804b041a007c189801d0482092c12780572226206c0a981ca80af012c0ea405580122bec591404b800600c4107820100121e0483940318006013402582390fa200c41e983bf0f2e015400d801f004e007402b805b00ca019c40d8ef706d21c540348009057e19245ae88a480d308e412b40678006013401f804b04720a12032c1b5055a136202dc003009a1f440d440578006013402587d100620f4c1df8055007e009c03b85572269012e001803107a601543e8804d007e012c0d480768097000c01f804d004e0fdc13c804b000600fc026802707a6007c2298279000e007411f8d85180e03740ea8c47011e2c2440d8b5c8097000c026801f007e001c2298157068e106406e812e80631f44001804d061a000c26b8aad0e75006e3198002802b12ec01e400f800200340038009001e2d2a008c2ef0be5000e00883e30022000c004801b01de00343be893f002a012c1b483551255006e0048994802b007c2fb801104f20ee409b8f170c6a12040cf80308023006c0088f1103f240bc0014011803600447888215040a07e400f854f0f0a000c00a896b152626d42fb805705fa178c30b871707ea17046ee803d07562a2a02bc011003e2a4c34e87231c79005600d8ee9075a005434d869d0dc21c8c2ee40158036004478881f91dd20eb400f8003003a005417e85e30821004600d8f1103f2004402b800d0e321b7434b800300b60eb46de405b9dd2006a02bc00300ae003438c86970036007478881f9060207048e94057803625ac00687171bba1c6437686970006153c78881f905fa178c1a1803d016225642e088dc8023006c46985c100222432010c29f0041006e00d800912d9012e38c8697014d006e004806511ca265402b81090b821da43be898912c203bc1a3804b201a0da44c8805b12f2006c1018f33148e05ec177806d01c50196004801d1f9a015e71f8003803a002447f83e300ce000c3d0854f001a1c6436e801d1e220e9c2b980ff075a015c47b40038a9e465c3d0800d0e2e377403285f7003a05e4102857300060eb417787130cc6303426a40678002007447e801102f208142a791970f4201942fb8ee910020ef41d687130cc638f405987190e2e135401e86dd1bba404426984cd0006292408485e3031644ec09f822b025a090c1b48f9e80cb0074482405b801a1c8400f86e90131015e32684cd007a12bc18d405380120c14555404d807e0002001d10d00060da4708917f0c3d006628f8013a36e00f2008cf6d000100262de80090022013400c80530026009c5808af715f23f741aa405380220074491801100a623d200cc0190022259a029c011002605e4729800c803303ac00880090abe01340208e2f0e2e377400c8053003a23f48d88a3880a738bc16f805321bd006600c8011124500c60688056803303ac00880090abe0134020801306aa0da409b83830b86066c00c803d1fe22d2200cc2ef1dc200b483581788013004c00e80110b7a24d400885bd12ce))) (q (ReplayFast.packedGroup 5 0x170c7c8872f0e22004c2598004802701dc009839d0091008e53080128017001c00085bf0016014a00bc00700c5002e00e8007094a048c3c582d5155a0c343cb802f0bb62e6c2d5802308c9001e1f180070242001c0058017000e002c1c0891f1eda064c2a7814317c601ac2ba8005221a02f405b801b08763e4439786ed200a015200bc54f002d001e2a787a11eda15cc1d382d1000a0eb40228055004e001c012402780ee01d4023804e800f01340638e2d000e3712012c04d018e36e2010ce89003d005e01d802880230094852826f22ba3c3c17b8017002202ac02c80c4802345742e690a518961d1c00891e8802f09bc2ea828e802309bc1af82f706c607740558091104a01cc3bd400b8022002403f82f900061384005805300ce00b400d805502ae16fc0008f1103f200147098e2901c21394644810b0a520082005c07f0036000c0028e2500a61a546ee86030b8216fc02b80010016389434d86e109a216fc1d68ee900010046177807f05f2000c0088053002e019a008c05305de01fc0088017840616fc000854f0f420e4a008c2f90006049403681d50b7e000418e8c548017004c03b851f0375000e03780390016005c013803f00061e140008011006641cc0fb82010702247c12c400b897200e402f84d71e72005c013803f0006182c3c28011044241cc2ab816f0466436400585d504ad00fe034806f007e005c0208f3923961b0c1df81150f163c1201fc06f00d2005c02087d11e721b0c01f88ba80df005c0314069802208846c2403f8fa209b470c829508c216e201cc07d002f005c79c4033844200e200bc4b91e2200cc26b8017007307540368cf680671b0c1e18115230a3c441f1876304f5009e793803f006601a2008c06f226201bc0088fed004e01ea008c011035e01ba008c13b0022045401c40118c1e12e4040806f028a15340088c95230a009c7a1814d158900e6040806f028a153425c860f00224614013876313be00e456240818f3601be013806380de014a024c04900c6213203fc01d001d01f6020806880f7015c032c5c100a5013e0bf8050800701ac0018000809b01940268521009d00a603b8b4300f20144014818c80eb173403a8f2e807b01dc01e4007882a001a01ec519007901e628d803c80ef112401e4075889a00f2039c44f0079018e299803c809314d401e4047899200f201dc4c1007900de0428036807302b458b40318b7a01ca015c2df05ba00c2012c02504de00e401f82cb007600ac08e81cf0102022404b8461005e011c07b816a80770b5c7bd403980720bbc1308070807309bc86b80c4804b009403887a10181009600e802504de) (q (ReplayFast.packedGroup 4 0x2001c001000a18cc03d400180e2018c0088001005a006c1b7801e800300b4008801d001e00140018007009a0004006801b003e015425a860105be46c4338872f0ac615842b288b2800f00140058011002a000c03b800900f242ac00380370c7d002e002801500ee00240458078801301dc00a8050800f02ec7214005800e01940028056800f00140088009000a001c018805a800f00140038f1100e1001e00281f900ae006c2de80070002003c2a7889503e2039c03540098062012a003c5bd0002085c7884005800e00040058013069a005c48f801b0032002400280610206015200cc00500aa001c00080170012004c00e800f0036017400680230059005e00d8019002e4034035401980260dbc01640178bfe00740078013069a001c00085bf002e0064310872f0e6a1a5c35486bd00423b4c016838b221e07ec343401982fa147c01e852500a9005e2ff8013003a003c16f83530d5a1cd402a8e8b23b2188400c800c8027001c0318011003d002e00380010b7e014c008801f0026002c0038005001a0004004805500ba006a009c00b001a001400580070002004c00782df00aa006c016852702a9004e008804322b6015400d802d0212407a005c01b000e000400b800b0022247c07c806b006a152c252801d05aa44dc00785db0056) (ReplayFast.packedGroup 0 0x307c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22820 : (runProg 6 (evenMask 217) (s22820,get4 s22820 0) p22820).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h64 h78 h84 h108 h116 h117 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have good : Claims4 f s22820 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4506 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z891 84),(R Z5292 u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1805,(R (R Z6870 u44 44) u108 108),Z1805,Z1805⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4786 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z5438 u96 96),Z1088,Z1088⟩,⟨(R u7 Z1997 7),(R Z7192 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3501⟩,⟨⟨(R u65 Z428 65),(R (R Z4947 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5607 u96 96) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2241,(R Z7459 u116 116),Z2241,Z2241⟩,Z3782⟩,⟨⟨(R Z621 u14 14),(R (R Z5030 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5817 u112 112),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2623,(R Z7762 u28 28),Z2623,Z2623⟩,(R (R Z4100 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4590,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z928,Z5335,Z928,Z928⟩,⟨Z1837,Z6937,Z1837,Z1837⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z298 u78 78),(R Z4830 u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1145 7),(R Z5488 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2059 120),(R (R Z7261 u44 44) u108 108),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3574⟩,⟨⟨(R Z487 u78 78),(R (R Z4967 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1372,Z5654,Z1372,Z1372⟩,⟨Z2402,(R (R Z7542 u44 44) u108 108),Z2402,Z2402⟩,Z3863⟩,⟨⟨(R u7 Z716 7),Z5197,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R (R Z5862 u124 124) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R (R (R Z7792 u44 44) u108 108) u116 116),Z2665,Z2665⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4674,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z998 84),Z5373,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1899,(R Z7020 u116 116),Z1899,Z1899⟩,Z3353⟩,⟨⟨(R u71 Z333 71),Z4877,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1184,(R (R Z5519 u96 96) u124 124),Z1184,Z1184⟩,⟨(R u121 Z2121 121),Z7327,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3633⟩,⟨⟨Z525,(R (R (R Z4986 u14 14) u78 78) u96 96),Z525,Z525⟩,⟨Z1393,(R (R Z5707 u124 124) u127 127),Z1393,Z1393⟩,⟨Z2463,(R Z7646 u28 28),Z2463,Z2463⟩,Z3989⟩,⟨⟨Z754,Z5223,Z754,Z754⟩,⟨Z1744,Z6778,Z1744,Z1744⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z7843 u44 44) u108 108),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z4322⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4743 u14 14) u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,Z5419,Z1044,Z1044⟩,⟨Z1957,(R Z7130 u28 28),Z1957,Z1957⟩,Z3413⟩,⟨⟨(R u71 Z366 71),(R (R Z4929 u14 14) u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1244 57),(R (R Z5570 u112 112) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2189,Z7402,Z2189,Z2189⟩,Z3713⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5006 u14 14) u78 78),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5753,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u54 Z2561 54),(R Z7734 u28 28),(R u54 Z2561 54),(R u54 Z2561 54)⟩,(R (R Z4067 u14 14) u78 78)⟩,⟨⟨(R u1 Z825 1),(R Z5256 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1763,(R Z6839 u28 28),Z1763,Z1763⟩,(R u57 Z2946 57),Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4523,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z899,(R Z5302 u127 127),Z899,Z899⟩,⟨Z1816,(R (R Z6880 u44 44) u108 108),Z1816,Z1816⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4798 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R Z5453 u127 127),Z1103,Z1103⟩,⟨(R u71 Z2013 71),(R (R Z7211 u44 44) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3524⟩,⟨⟨Z440,(R (R (R Z4953 u14 14) u78 78) u96 96),Z440,Z440⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5616 u96 96) u127 127),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7470 u44 44) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3824⟩,⟨⟨Z641,(R (R (R Z5036 u14 14) u78 78) u112 112),Z641,Z641⟩,⟨Z1614,(R Z5826 u124 124),Z1614,Z1614⟩,⟨Z2637,(R (R Z7766 u28 28) u116 116),Z2637,Z2637⟩,(R (R (R Z4115 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4614 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z941 u20 20),(R (R Z5345 u96 96) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1845,(R (R Z6978 u44 44) u108 108),Z1845,Z1845⟩,Z3320⟩,⟨⟨(R u71 Z319 71),(R (R Z4837 u96 96) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R Z5497 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2072 120),(R (R Z7274 u44 44) u108 108),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3591⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4972 u14 14) u78 78) u112 112),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1376,(R Z5670 u124 124),Z1376,Z1376⟩,⟨Z2409,(R (R Z7563 u44 44) u108 108),Z2409,Z2409⟩,Z3875⟩,⟨⟨(R u7 Z723 7),Z5203,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),(R (R Z6744 u44 44) u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2680,Z7802,Z2680,Z2680⟩,(R Z4261 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4691 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1004 84),(R Z5383 u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u117 Z1905 117),(R (R Z7033 u44 44) u108 108),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3372⟩,⟨⟨(R u7 Z337 7),(R (R Z4888 u112 112) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1206 u56 56),(R Z5525 u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2128 121),Z7337,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3649⟩,⟨⟨Z535,(R (R Z4992 u14 14) u78 78),Z535,Z535⟩,⟨(R u84 Z1434 84),(R Z5718 u112 112),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z7683 u44 44) u108 108) u116 116),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z4014⟩,⟨⟨Z777,(R Z5233 u124 124),Z777,Z777⟩,⟨Z1751,Z6788,Z1751,Z1751⟩,(R (R Z2848 u53 53) u56 56),Z4339⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4749 u14 14) u78 78) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u117 Z1053 117),Z5423,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z7154 u44 44) u108 108),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3427⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4935 u14 14) u78 78) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1268 121),(R Z5580 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2210 u44 44),(R (R Z7419 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3722⟩,⟨⟨Z575,(R (R Z5013 u14 14) u78 78),Z575,Z575⟩,⟨Z1553,(R Z5778 u127 127),Z1553,Z1553⟩,⟨(R u54 Z2573 54),(R (R Z7739 u28 28) u116 116),(R u54 Z2573 54),(R u54 Z2573 54)⟩,(R (R (R Z4072 u14 14) u78 78) u96 96)⟩,⟨⟨(R u65 Z845 65),(R Z5261 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,(R (R (R Z6844 u28 28) u44 44) u108 108),Z1773,Z1773⟩,(R u121 Z2956 121),Z4399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4546 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z904 84),(R Z5320 u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1821,Z6910,Z1821,Z1821⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨Z285,Z4807,Z285,Z285⟩,⟨(R Z1125 u118 118),(R Z5463 u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2021 71),Z7232,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3547⟩,⟨⟨Z464,(R (R Z4957 u14 14) u78 78),Z464,Z464⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z5632 u96 96) u112 112),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2336,(R (R Z7483 u44 44) u108 108),Z2336,Z2336⟩,Z3835⟩,⟨⟨(R Z649 u78 78),(R (R Z5042 u14 14) u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u1 Z1663 1),(R (R Z5837 u124 124) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2656,(R (R Z7772 u44 44) u108 108),Z2656,Z2656⟩,Z4195⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4642 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z945 84),Z5352,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1866 u108 108),(R Z6992 u28 28),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3326⟩,⟨⟨(R u71 Z324 71),Z4853,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R Z5509 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z7294,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3611⟩,⟨⟨Z499,(R (R (R Z4978 u14 14) u78 78) u127 127),Z499,Z499⟩,⟨Z1385,(R Z5679 u127 127),Z1385,Z1385⟩,⟨Z2423,(R Z7594 u28 28),Z2423,Z2423⟩,Z3883⟩,⟨⟨(R u71 Z739 71),Z5210,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1723,Z6755,Z1723,Z1723⟩,⟨(R u117 Z2764 117),(R (R Z7814 u44 44) u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4278⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4734 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1013 84),(R Z5397 u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1919,(R Z7072 u28 28),Z1919,Z1919⟩,Z3378⟩,⟨⟨(R u7 Z342 7),(R (R Z4921 u14 14) u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5535 u112 112),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7353 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3663⟩,⟨⟨Z543,(R (R Z4996 u14 14) u78 78),Z543,Z543⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5732 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),(R (R Z7701 u44 44) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4046 u127 127)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5237 u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1755,(R (R Z6802 u44 44) u108 108),Z1755,Z1755⟩,(R u117 Z2864 117),(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4772,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u117 Z1062 117),(R Z5429 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1984 7),Z7173,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3443⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4939 u14 14) u78 78) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1276 121),(R Z5592 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2232,(R (R Z7440 u44 44) u108 108),Z2232,Z2232⟩,Z3752⟩,⟨⟨Z593,(R (R (R Z5019 u14 14) u78 78) u124 124),Z593,Z593⟩,⟨Z1560,(R Z5794 u124 124),Z1560,Z1560⟩,⟨Z2596,(R (R (R Z7744 u28 28) u44 44) u108 108),Z2596,Z2596⟩,(R (R Z4083 u14 14) u78 78)⟩,⟨⟨(R u65 Z853 65),Z5271,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1790,Z6849,Z1790,Z1790⟩,(R u121 Z2963 121),(R Z4434 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4570,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z5331,Z909,Z909⟩,⟨Z1828,(R Z6922 u28 28),Z1828,Z1828⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R Z294 u78 78),Z4820,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1132 7),(R Z5479 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,(R (R (R Z7253 u28 28) u44 44) u108 108),Z2030,Z2030⟩,Z3566⟩,⟨⟨Z480,(R (R Z4961 u14 14) u78 78),Z480,Z480⟩,⟨(R Z1363 u28 28),(R (R Z5641 u96 96) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7508 u44 44) u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3859⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5050 u14 14) u78 78) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),(R (R Z5845 u112 112) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2661 u116 116),(R (R Z7783 u44 44) u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4211⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4665 u112 112) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z952 84),Z5364,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1870 u108 108) u116 116),Z7009,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,Z3339⟩,⟨⟨(R u71 Z329 71),(R Z4869 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z5513 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2112 121),Z7300,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3616⟩,⟨⟨Z518,(R (R (R Z4982 u14 14) u78 78) u96 96),Z518,Z518⟩,⟨Z1389,(R (R Z5691 u112 112) u124 124),Z1389,Z1389⟩,⟨(R (R Z2450 u112 112) u127 127),(R (R Z7614 u44 44) u108 108),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,(R Z3967 u124 124)⟩,⟨⟨(R u71 Z746 71),(R Z5215 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1739,Z6766,Z1739,Z1739⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z7827 u44 44) u108 108),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z4291⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4738 u14 14) u78 78) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5406 u124 124),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u54 Z1934 54),(R (R Z7114 u44 44) u108 108),(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z3386⟩,⟨⟨(R u71 Z362 71),(R (R Z4925 u14 14) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5554,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7391,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3690⟩,⟨⟨Z547,(R (R Z5002 u14 14) u78 78),Z547,Z547⟩,⟨Z1484,(R Z5742 u127 127),Z1484,Z1484⟩,⟨(R u121 Z2548 121),(R (R Z7723 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4059 u14 14) u78 78)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z5245 u96 96) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1759,Z6817,Z1759,Z1759⟩,(R u128 (R u120 Z2924 120) 128),Z4383⟩⟩,⟨⟨⟨Z194,(R Z4777 u112 112),Z194,Z194⟩,⟨Z1076,(R Z5434 u96 96),Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z7181,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3469⟩,⟨⟨(R u65 Z421 65),(R (R Z4943 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R (R Z5601 u96 96) u112 112),Z1288,Z1288⟩,⟨(R Z2237 u108 108),(R Z7450 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3760⟩,⟨⟨(R Z597 u108 108),(R (R Z5023 u14 14) u78 78),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1574,(R Z5806 u127 127),Z1574,Z1574⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z7752 u28 28) u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,(R (R Z4092 u14 14) u78 78)⟩,⟨⟨Z864,(R Z5283 u124 124),Z864,Z864⟩,⟨Z1796,(R Z6854 u116 116),Z1796,Z1796⟩,(R u57 Z3020 57),(R (R Z4468 u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4510 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z892 84),(R (R Z5296 u112 112) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1813,(R (R Z6874 u44 44) u108 108),Z1813,Z1813⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4792 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u54 Z1089 54),(R (R Z5441 u96 96) u124 124),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u71 Z2007 71),Z7193,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3503⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4950 u14 14) u78 78) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1317,(R Z5608 u96 96),Z1317,Z1317⟩,⟨Z2295,Z7460,Z2295,Z2295⟩,Z3784⟩,⟨⟨Z625,(R (R Z5031 u14 14) u78 78),Z625,Z625⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5818 u112 112),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2632,(R (R (R Z7763 u28 28) u44 44) u108 108),Z2632,Z2632⟩,(R (R Z4103 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4594 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,(R Z5338 u124 124),Z935,Z935⟩,⟨(R Z1839 u44 44),(R (R Z6942 u44 44) u108 108),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u7 Z308 7),(R (R Z4831 u96 96) u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),(R (R Z5492 u112 112) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2062 120),Z7262,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3575⟩,⟨⟨(R Z488 u78 78),(R (R Z4968 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1373,(R Z5656 u112 112),Z1373,Z1373⟩,⟨Z2403,(R (R Z7548 u44 44) u108 108),Z2403,Z2403⟩,Z3864⟩,⟨⟨(R u7 Z719 7),Z5198,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R (R Z5868 u124 124) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2668,(R (R Z7793 u44 44) u108 108),Z2668,Z2668⟩,(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4686 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z999 84),(R Z5375 u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u117 Z1900 117),Z7021,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z3355⟩,⟨⟨Z334,(R Z4882 u127 127),Z334,Z334⟩,⟨Z1196,(R (R Z5520 u96 96) u127 127),Z1196,Z1196⟩,⟨(R u121 Z2123 121),Z7329,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3642⟩,⟨⟨Z526,(R (R (R (R Z4989 u14 14) u78 78) u96 96) u124 124),Z526,Z526⟩,⟨(R u84 Z1422 84),Z5711,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z7648 u28 28) u44 44) u108 108),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z4002⟩,⟨⟨Z758,Z5225,Z758,Z758⟩,⟨Z1746,(R Z6783 u28 28),Z1746,Z1746⟩,⟨Z2825,(R (R (R Z7844 u44 44) u108 108) u116 116),Z2825,Z2825⟩,Z4327⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4744 u14 14) u78 78) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1046 u53 53),Z5420,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1963,(R Z7131 u28 28),Z1963,Z1963⟩,Z3422⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4930 u14 14) u78 78) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1245 57),(R (R Z5571 u112 112) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2202,(R (R Z7407 u44 44) u108 108),Z2202,Z2202⟩,Z3715⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z5007 u14 14) u78 78),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5754 u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u54 Z2566 54),(R Z7736 u28 28),(R u54 Z2566 54),(R u54 Z2566 54)⟩,(R (R Z4068 u14 14) u78 78)⟩,⟨⟨(R u1 Z827 1),(R Z5257 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1764,(R Z6840 u28 28),Z1764,Z1764⟩,(R u57 Z2947 57),(R Z4393 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4527 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z901 84),(R Z5305 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1817,(R (R Z6897 u44 44) u108 108),Z1817,Z1817⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z268 u14 14),Z4799,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1105,Z5454,Z1105,Z1105⟩,⟨(R u71 Z2016 71),(R Z7213 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3525⟩,⟨⟨Z450,(R (R Z4954 u14 14) u78 78),Z450,Z450⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5618 u96 96) u112 112),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7471,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3825⟩,⟨⟨Z644,(R (R (R Z5037 u14 14) u78 78) u112 112),Z644,Z644⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5827 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2651,(R Z7767 u28 28),Z2651,Z2651⟩,(R (R (R Z4116 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4618 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z942 u20 20),(R Z5346 u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1848,(R Z6980 u116 116),Z1848,Z1848⟩,Z3321⟩,⟨⟨(R u71 Z320 71),Z4843,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R Z5498 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2075 120),(R Z7276 u116 116),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3593⟩,⟨⟨(R Z492 u78 78),(R (R Z4973 u14 14) u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1377,(R Z5671 u127 127),Z1377,Z1377⟩,⟨Z2411,(R Z7586 u116 116),Z2411,Z2411⟩,Z3880⟩,⟨⟨(R u7 Z725 7),(R Z5207 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1706,(R Z6746 u116 116),Z1706,Z1706⟩,⟨(R u117 Z2757 117),(R (R Z7804 u44 44) u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R Z4263 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4702 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1007 84),(R Z5389 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u117 Z1909 117),(R Z7043 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3373⟩,⟨⟨(R u7 Z339 7),(R Z4892 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5531 u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2136,(R Z7343 u28 28),Z2136,Z2136⟩,Z3651⟩,⟨⟨Z538,(R (R Z4993 u14 14) u78 78),Z538,Z538⟩,⟨(R (R Z1443 u96 96) u124 124),Z5719,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u57 Z2509 57),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4026⟩,⟨⟨Z778,(R Z5234 u127 127),Z778,Z778⟩,⟨Z1752,(R (R Z6789 u44 44) u108 108),Z1752,Z1752⟩,(R u120 (R u117 Z2852 117) 120),(R Z4341 u112 112)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4750 u14 14) u78 78) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1054,(R Z5424 u112 112),Z1054,Z1054⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z7163 u44 44) u108 108),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3428⟩,⟨⟨Z386,(R (R (R Z4936 u14 14) u78 78) u127 127),Z386,Z386⟩,⟨(R u121 Z1270 121),(R (R Z5586 u124 124) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2212 u44 44),Z7420,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3733⟩,⟨⟨Z580,(R (R (R Z5014 u14 14) u78 78) u112 112),Z580,Z580⟩,⟨Z1554,(R Z5782 u127 127),Z1554,Z1554⟩,⟨Z2576,(R Z7740 u28 28),Z2576,Z2576⟩,(R (R Z4073 u14 14) u78 78)⟩,⟨⟨(R u65 Z847 65),Z5262,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1779,(R Z6845 u28 28),Z1779,Z1779⟩,(R u121 Z2957 121),(R Z4420 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4551 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z905 84),Z5321,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1822,(R (R Z6913 u44 44) u108 108),Z1822,Z1822⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨Z286,(R Z4812 u127 127),Z286,Z286⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5472 u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2022 71),Z7239,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3550⟩,⟨⟨Z469,(R (R Z4958 u14 14) u78 78),Z469,Z469⟩,⟨Z1341,(R (R (R Z5636 u96 96) u112 112) u124 124),Z1341,Z1341⟩,⟨Z2339,(R (R (R Z7484 u44 44) u108 108) u116 116),Z2339,Z2339⟩,Z3837⟩,⟨⟨(R Z650 u78 78),(R (R (R Z5045 u14 14) u78 78) u124 124),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u1 Z1666 1),(R Z5838 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2658,Z7777,Z2658,Z2658⟩,Z4199⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4646 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z947 84),Z5357,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1867 u116 116),(R (R (R Z6997 u28 28) u44 44) u108 108),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3327⟩,⟨⟨(R u71 Z325 71),(R Z4857 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R Z5510 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z7295,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3613⟩,⟨⟨Z503,(R (R (R Z4979 u14 14) u78 78) u96 96),Z503,Z503⟩,⟨Z1386,(R Z5680 u112 112),Z1386,Z1386⟩,⟨Z2438,Z7598,Z2438,Z2438⟩,Z3885⟩,⟨⟨(R u71 Z740 71),Z5211,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1726,(R (R Z6760 u44 44) u108 108),Z1726,Z1726⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z7819 u44 44) u108 108),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z4283⟩⟩,⟨⟨⟨Z88,(R (R Z4735 u14 14) u78 78),Z88,Z88⟩,⟨(R u84 Z1017 84),(R Z5398 u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1924,(R (R Z7078 u44 44) u108 108),Z1924,Z1924⟩,Z3382⟩,⟨⟨(R u7 Z343 7),(R (R Z4922 u14 14) u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1220 84),(R Z5540 u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z7358 u28 28) u44 44) u108 108),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3668⟩,⟨⟨Z544,(R (R Z4997 u14 14) u78 78),Z544,Z544⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5736 u112 112) u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),(R (R Z7708 u44 44) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4047 u127 127)⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z5240 u96 96) u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1756,(R Z6804 u116 116),Z1756,Z1756⟩,(R u128 (R u120 Z2912 120) 128),Z4374⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4773,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u117 Z1064 117),(R Z5431 u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1986 7),Z7175,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3445⟩,⟨⟨(R u1 Z398 1),(R (R Z4940 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R (R Z5596 u96 96) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2234,(R Z7442 u116 116),Z2234,Z2234⟩,Z3756⟩,⟨⟨(R Z594 u108 108),(R (R (R Z5020 u14 14) u78 78) u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1562,(R Z5796 u112 112),Z1562,Z1562⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7749 u28 28),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,(R (R Z4086 u14 14) u78 78)⟩,⟨⟨(R u65 Z854 65),(R Z5275 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,Z6851,Z1791,Z1791⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4438 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4582 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z910,Z5332,Z910,Z910⟩,⟨Z1830,Z6925,Z1830,Z1830⟩,Z3231⟩,⟨⟨(R Z295 u78 78),(R Z4824 u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1135 7),(R Z5480 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,(R Z7254 u28 28),Z2041,Z2041⟩,Z3569⟩,⟨⟨Z481,(R (R (R Z4964 u14 14) u78 78) u124 124),Z481,Z481⟩,⟨(R Z1364 u28 28),(R (R Z5642 u96 96) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7518 u44 44) u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3860⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z5056 u14 14) u78 78) u124 124) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R (R Z5846 u112 112) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2662 u116 116),(R (R Z7787 u44 44) u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4666 u112 112) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z958,(R Z5366 u112 112),Z958,Z958⟩,⟨Z1871,(R (R Z7012 u44 44) u108 108),Z1871,Z1871⟩,Z3341⟩,⟨⟨(R u71 Z330 71),Z4870,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R (R Z5514 u96 96) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),Z7301,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3618⟩,⟨⟨Z519,(R (R (R Z4983 u14 14) u78 78) u96 96),Z519,Z519⟩,⟨Z1390,(R (R Z5692 u112 112) u127 127),Z1390,Z1390⟩,⟨(R (R Z2451 u112 112) u127 127),(R (R Z7627 u44 44) u108 108),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,(R (R Z3974 u14 14) u78 78)⟩,⟨⟨(R u71 Z748 71),(R Z5220 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1740,Z6767,Z1740,Z1740⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R (R Z7828 u44 44) u108 108) u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4739 u14 14) u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5407 u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u54 Z1943 54),(R Z7118 u28 28),(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z3388⟩,⟨⟨(R u71 Z363 71),(R (R Z4926 u14 14) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R Z5558 u127 127),Z1235,Z1235⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z7392 u44 44) u108 108),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3707⟩,⟨⟨Z548,(R (R Z5003 u14 14) u78 78),Z548,Z548⟩,⟨Z1487,(R Z5745 u124 124),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7727 u44 44) u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,(R (R Z4062 u14 14) u78 78)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z5246 u96 96) u127 127),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1760,Z6830,Z1760,Z1760⟩,(R u120 (R (R Z2927 u116 116) u118 118) 120),Z4386⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4782 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z5435 u96 96),Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z7182,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3471⟩,⟨⟨(R u65 Z422 65),(R (R Z4944 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1296,(R Z5602 u96 96),Z1296,Z1296⟩,⟨(R Z2238 u108 108),(R (R Z7451 u28 28) u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3762⟩,⟨⟨(R Z598 u108 108),(R (R Z5024 u14 14) u78 78),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1579,(R Z5809 u124 124),Z1579,Z1579⟩,⟨Z2613,(R (R (R Z7755 u28 28) u44 44) u108 108),Z2613,Z2613⟩,(R (R (R Z4094 u14 14) u78 78) u112 112)⟩,⟨⟨Z873,(R Z5284 u127 127),Z873,Z873⟩,⟨Z1797,(R (R Z6859 u44 44) u108 108),Z1797,Z1797⟩,(R u57 Z3021 57),Z4478⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4518,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z894 84),(R (R Z5297 u112 112) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1814,(R (R Z6878 u44 44) u108 108),Z1814,Z1814⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4793,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u54 Z1092 54),(R (R Z5442 u96 96) u127 127),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u71 Z2010 71),(R (R Z7198 u44 44) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3505⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4951 u14 14) u78 78) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,(R (R Z5610 u96 96) u112 112),Z1322,Z1322⟩,⟨Z2310,(R (R Z7464 u44 44) u108 108),Z2310,Z2310⟩,Z3789⟩,⟨⟨Z637,(R (R (R Z5034 u14 14) u78 78) u124 124),Z637,Z637⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5821 u112 112) u124 124),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2633,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),Z2633,Z2633⟩,(R (R Z4104 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4598,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),(R Z5343 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1842 u44 44),Z6947,(R Z1842 u44 44),(R Z1842 u44 44)⟩,Z3318⟩,⟨⟨(R u7 Z317 7),(R Z4832 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R (R Z5493 u112 112) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2068 120),(R Z7263 u116 116),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3579⟩,⟨⟨(R Z489 u78 78),(R (R Z4969 u14 14) u78 78),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1374,Z5657,Z1374,Z1374⟩,⟨Z2404,(R (R Z7561 u44 44) u108 108),Z2404,Z2404⟩,Z3866⟩,⟨⟨(R u7 Z720 7),Z5199,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R (R Z6727 u44 44) u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2669,Z7797,Z2669,Z2669⟩,Z4255⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4688 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1001 84),(R Z5381 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1902,(R (R Z7031 u44 44) u108 108),Z1902,Z1902⟩,Z3357⟩,⟨⟨(R u7 Z335 7),(R Z4883 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1203 u20 20),Z5521,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2125 121),Z7332,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3644⟩,⟨⟨Z529,(R (R (R (R Z4990 u14 14) u78 78) u96 96) u127 127),Z529,Z529⟩,⟨Z1423,(R Z5715 u124 124),Z1423,Z1423⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z7656 u44 44) u108 108),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z4006⟩,⟨⟨Z768,Z5226,Z768,Z768⟩,⟨Z1749,Z6784,Z1749,Z1749⟩,⟨Z2842,(R (R (R Z7849 u44 44) u108 108) u116 116),Z2842,Z2842⟩,Z4331⟩⟩,⟨⟨⟨Z141,(R (R Z4745 u14 14) u78 78),Z141,Z141⟩,⟨(R Z1049 u53 53),Z5421,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R (R Z7133 u28 28) u44 44) u108 108),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3424⟩,⟨⟨(R u71 Z368 71),(R (R Z4931 u14 14) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),(R Z5575 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2204,(R Z7409 u116 116),Z2204,Z2204⟩,Z3716⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z5010 u14 14) u78 78) u124 124),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5761 u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u54 Z2567 54),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u54 Z2567 54),(R u54 Z2567 54)⟩,(R (R (R Z4070 u14 14) u78 78) u96 96)⟩,⟨⟨(R u65 Z840 65),Z5258,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z6841 u28 28),Z1765,Z1765⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4395 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4531,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z902 84),(R (R Z5312 u124 124) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1818,Z6902,Z1818,Z1818⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z269 u14 14),(R Z4800 u96 96),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1114,(R Z5457 u112 112),Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z7218,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3545⟩,⟨⟨Z456,(R (R Z4955 u14 14) u78 78),Z456,Z456⟩,⟨(R Z1338 u122 122),(R (R Z5624 u96 96) u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2332,(R Z7472 u116 116),Z2332,Z2332⟩,Z3830⟩,⟨⟨(R Z646 u78 78),(R (R (R (R Z5040 u14 14) u78 78) u112 112) u124 124),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5830 u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2652,Z7769,Z2652,Z2652⟩,(R (R (R Z4118 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4619 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,(R Z5347 u96 96),Z943,Z943⟩,⟨Z1851,Z6985,Z1851,Z1851⟩,Z3322⟩,⟨⟨(R u71 Z321 71),(R Z4847 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R Z5502 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2078 u112 112),(R (R Z7287 u44 44) u108 108),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3596⟩,⟨⟨Z493,(R (R Z4974 u14 14) u78 78),Z493,Z493⟩,⟨Z1379,Z5672,Z1379,Z1379⟩,⟨Z2413,(R Z7588 u28 28),Z2413,Z2413⟩,Z3881⟩,⟨⟨(R u71 Z733 71),Z5208,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,Z6749,Z1712,Z1712⟩,⟨(R u117 Z2758 117),(R (R Z7808 u44 44) u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z4271⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4706 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1008 84),(R Z5390 u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u117 Z1911 117),(R (R Z7049 u44 44) u108 108),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3375⟩,⟨⟨(R u7 Z340 7),(R Z4893 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),Z5532,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7346,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3656⟩,⟨⟨Z540,(R (R Z4994 u14 14) u78 78),Z540,Z540⟩,⟨Z1447,(R Z5723 u124 124),Z1447,Z1447⟩,⟨(R u121 Z2535 121),(R Z7694 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4030⟩,⟨⟨(R Z779 u14 14),(R Z5235 u96 96),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1753,Z6790,Z1753,Z1753⟩,(R u120 (R u117 Z2854 117) 120),Z4347⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4768,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u117 Z1056 117),Z5425,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z7167 u44 44) u108 108),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3430⟩,⟨⟨Z387,(R (R Z4937 u14 14) u78 78),Z387,Z387⟩,⟨(R u121 Z1271 121),(R Z5587 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2213 u44 44),(R Z7421 u116 116),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3735⟩,⟨⟨Z584,(R (R Z5015 u14 14) u78 78),Z584,Z584⟩,⟨Z1556,Z5790,Z1556,Z1556⟩,⟨(R u54 Z2579 54),(R Z7741 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,(R (R Z4077 u14 14) u78 78)⟩,⟨⟨(R u65 Z849 65),(R Z5266 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,(R (R Z6846 u28 28) u116 116),Z1787,Z1787⟩,(R u121 Z2961 121),(R Z4422 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4562 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z906 84),(R Z5326 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1824,Z6919,Z1824,Z1824⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z289,(R Z4813 u96 96),Z289,Z289⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5474 u112 112),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2023 71),(R (R Z7244 u44 44) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3563⟩,⟨⟨Z470,(R (R (R Z4959 u14 14) u78 78) u112 112),Z470,Z470⟩,⟨Z1358,(R (R (R Z5637 u96 96) u112 112) u127 127),Z1358,Z1358⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7485 u44 44) u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3854⟩,⟨⟨Z651,(R (R (R Z5046 u14 14) u78 78) u127 127),Z651,Z651⟩,⟨(R u1 Z1672 1),(R (R Z5841 u112 112) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2659,(R (R Z7778 u44 44) u108 108),Z2659,Z2659⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4647 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z948 84),(R Z5361 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z6999 u28 28) u116 116),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z3333⟩,⟨⟨(R u71 Z326 71),(R Z4866 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z5511 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),(R Z7297 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3614⟩,⟨⟨Z514,(R (R (R Z4980 u14 14) u78 78) u96 96),Z514,Z514⟩,⟨Z1387,(R Z5686 u127 127),Z1387,Z1387⟩,⟨Z2440,Z7602,Z2440,Z2440⟩,Z3886⟩,⟨⟨(R u71 Z742 71),Z5212,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1732,(R Z6762 u116 116),Z1732,Z1732⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7821 u116 116),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,(R Z4285 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4736 u14 14) u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5402 u112 112) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1925,(R Z7080 u116 116),Z1925,Z1925⟩,Z3384⟩,⟨⟨(R u7 Z344 7),(R (R Z4923 u14 14) u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5544 u112 112),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2171,Z7380,Z2171,Z2171⟩,Z3670⟩,⟨⟨Z545,(R (R (R Z5000 u14 14) u78 78) u124 124),Z545,Z545⟩,⟨(R (R Z1471 u30 30) u61 61),Z5738,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7714 u44 44) u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R (R Z4055 u14 14) u78 78)⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z5241 u96 96),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1757,Z6811,Z1757,Z1757⟩,(R u128 (R u120 Z2913 120) 128),Z4375⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4774,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u117 Z1067 117),(R Z5432 u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1987 7),Z7176,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3446⟩,⟨⟨(R u65 Z415 65),(R (R Z4941 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R (R Z5597 u96 96) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,(R Z7444 u28 28),Z2235,Z2235⟩,Z3758⟩,⟨⟨(R Z595 u108 108),(R (R Z5021 u14 14) u78 78),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1563,(R Z5797 u112 112),Z1563,Z1563⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z7750 u28 28) u44 44) u108 108),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,(R (R Z4089 u14 14) u78 78)⟩,⟨⟨(R u65 Z856 65),(R Z5276 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1793,(R (R Z6852 u44 44) u108 108),Z1793,Z1793⟩,Z3018,(R Z4450 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4586 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z915,(R Z5333 u112 112),Z915,Z915⟩,⟨Z1831,Z6926,Z1831,Z1831⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z296,(R Z4825 u127 127),Z296,Z296⟩,⟨(R u7 Z1137 7),(R Z5481 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2045,(R (R Z7255 u28 28) u116 116),Z2045,Z2045⟩,Z3570⟩,⟨⟨Z482,(R (R (R Z4965 u14 14) u78 78) u127 127),Z482,Z482⟩,⟨(R Z1366 u28 28),(R (R Z5646 u96 96) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2347 u125 125),(R Z7522 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3861⟩,⟨⟨(R u7 Z713 7),(R Z5195 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),(R (R (R Z5852 u112 112) u124 124) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2663 u116 116),(R Z7789 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4223⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4667 u112 112) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,Z5368,Z969,Z969⟩,⟨Z1893,Z7016,Z1893,Z1893⟩,Z3351⟩,⟨⟨(R u71 Z331 71),(R Z4875 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1177,(R Z5515 u96 96),Z1177,Z1177⟩,⟨(R u121 Z2117 121),Z7320,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3619⟩,⟨⟨Z522,(R (R (R (R Z4984 u14 14) u78 78) u96 96) u112 112),Z522,Z522⟩,⟨Z1391,(R Z5697 u127 127),Z1391,Z1391⟩,⟨(R (R Z2452 u112 112) u127 127),(R (R (R Z7628 u44 44) u108 108) u116 116),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,(R (R Z3976 u14 14) u78 78)⟩,⟨⟨(R u71 Z749 71),(R Z5221 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1741,Z6772,Z1741,Z1741⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7832 u116 116),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4315⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4740 u14 14) u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5411 u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1951,(R (R Z7124 u44 44) u108 108),Z1951,Z1951⟩,Z3390⟩,⟨⟨(R u71 Z364 71),(R (R Z4927 u14 14) u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),(R Z5559 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R (R Z7393 u44 44) u108 108) u116 116),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3708⟩,⟨⟨Z551,(R (R Z5004 u14 14) u78 78),Z551,Z551⟩,⟨Z1490,(R Z5746 u127 127),Z1490,Z1490⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7728 u44 44) u108 108) u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,(R (R Z4063 u14 14) u78 78)⟩,⟨⟨(R u1 Z814 1),Z5247,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,(R (R Z6835 u44 44) u108 108),Z1761,Z1761⟩,(R u57 Z2940 57),Z4387⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4783 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R (R Z5436 u96 96) u112 112),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z7187,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3472⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4945 u14 14) u78 78) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5603 u96 96),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2239 u108 108),Z7454,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3763⟩,⟨⟨Z599,(R (R (R Z5027 u14 14) u78 78) u124 124),Z599,Z599⟩,⟨Z1590,(R Z5810 u127 127),Z1590,Z1590⟩,⟨Z2619,(R (R (R Z7759 u28 28) u44 44) u108 108),Z2619,Z2619⟩,(R (R Z4097 u14 14) u78 78)⟩,⟨⟨Z882,Z5286,Z882,Z882⟩,⟨Z1799,(R (R Z6865 u44 44) u108 108),Z1799,Z1799⟩,(R u57 Z3022 57),(R Z4486 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4519,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,(R Z5301 u124 124),Z897,Z897⟩,⟨Z1815,(R (R (R Z6879 u44 44) u108 108) u116 116),Z1815,Z1815⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4794,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u54 Z1095 54),Z5448,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u71 Z2012 71),(R Z7200 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3519⟩,⟨⟨Z436,(R (R Z4952 u14 14) u78 78),Z436,Z436⟩,⟨Z1328,(R Z5611 u96 96),Z1328,Z1328⟩,⟨(R (R Z2316 u46 46) u61 61),Z7469,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3823⟩,⟨⟨Z638,(R (R (R Z5035 u14 14) u78 78) u127 127),Z638,Z638⟩,⟨(R (R Z1604 u96 96) u127 127),Z5823,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2635,(R (R (R Z7765 u28 28) u44 44) u108 108),Z2635,Z2635⟩,(R (R (R Z4114 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4602,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),(R Z5344 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1844 u44 44),(R (R Z6955 u44 44) u108 108),(R Z1844 u44 44),(R Z1844 u44 44)⟩,Z3319⟩,⟨⟨(R u71 Z318 71),(R (R Z4836 u96 96) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),Z5494,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2069,Z7265,Z2069,Z2069⟩,Z3589⟩,⟨⟨Z490,(R (R Z4971 u14 14) u78 78),Z490,Z490⟩,⟨Z1375,(R Z5661 u124 124),Z1375,Z1375⟩,⟨Z2407,(R (R (R Z7562 u44 44) u108 108) u116 116),Z2407,Z2407⟩,Z3868⟩,⟨⟨(R u7 Z722 7),Z5202,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z6738 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2674,(R (R Z7799 u44 44) u108 108),Z2674,Z2674⟩,Z4259⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4689 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1002 84),Z5382,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u117 Z1903 117),(R (R (R Z7032 u44 44) u108 108) u116 116),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3359⟩,⟨⟨(R u7 Z336 7),(R (R Z4887 u112 112) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5524,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2126 121),(R Z7333 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3645⟩,⟨⟨Z531,(R (R Z4991 u14 14) u78 78),Z531,Z531⟩,⟨(R u84 Z1428 84),(R Z5716 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7682 u44 44) u108 108),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z4010⟩,⟨⟨Z776,(R Z5228 u112 112),Z776,Z776⟩,⟨Z1750,Z6786,Z1750,Z1750⟩,⟨Z2843,(R (R (R Z7851 u44 44) u108 108) u116 116),Z2843,Z2843⟩,Z4334⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4746 u14 14) u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1051,Z5422,Z1051,Z1051⟩,⟨(R Z1973 u118 118),(R (R Z7135 u28 28) u116 116),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3425⟩,⟨⟨(R u71 Z369 71),(R (R Z4932 u14 14) u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1265 121),(R Z5576 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2207,Z7414,Z2207,Z2207⟩,Z3719⟩,⟨⟨Z574,(R (R (R Z5011 u14 14) u78 78) u127 127),Z574,Z574⟩,⟨(R Z1499 u125 125),(R Z5768 u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u54 Z2572 54),(R Z7738 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩,(R (R (R Z4071 u14 14) u78 78) u96 96)⟩,⟨⟨(R u65 Z843 65),Z5260,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1767,(R Z6843 u28 28),Z1767,Z1767⟩,(R u121 Z2955 121),(R Z4396 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4532,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z903 84),(R Z5314 u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1819,Z6906,Z1819,Z1819⟩,(R u121 Z3060 121)⟩,⟨⟨Z270,(R Z4806 u112 112),Z270,Z270⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5462 u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2019 71),(R (R Z7223 u44 44) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3546⟩,⟨⟨(R Z462 u14 14),(R (R Z4956 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5630 u96 96) u124 124),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2334,(R (R Z7479 u44 44) u108 108),Z2334,Z2334⟩,Z3833⟩,⟨⟨(R Z647 u78 78),(R (R (R (R Z5041 u14 14) u78 78) u112 112) u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5831 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2655,Z7771,Z2655,Z2655⟩,Z4191⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4627,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z944 84),(R (R Z5351 u96 96) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1857,(R (R Z6988 u44 44) u108 108),Z1857,Z1857⟩,Z3323⟩,⟨⟨(R u71 Z322 71),(R Z4848 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R (R Z5508 u124 124) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,(R (R (R Z7288 u44 44) u108 108) u116 116),Z2083,Z2083⟩,Z3609⟩,⟨⟨Z496,(R (R (R Z4977 u14 14) u78 78) u124 124),Z496,Z496⟩,⟨Z1381,(R Z5673 u112 112),Z1381,Z1381⟩,⟨Z2417,(R (R (R Z7593 u28 28) u44 44) u108 108),Z2417,Z2417⟩,Z3882⟩,⟨⟨(R u71 Z736 71),(R Z5209 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1720,(R Z6754 u28 28),Z1720,Z1720⟩,⟨(R u117 Z2761 117),(R (R (R Z7813 u44 44) u108 108) u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4275⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4730 u124 124) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1010 84),(R Z5396 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u117 Z1914 117),(R Z7051 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3376⟩,⟨⟨(R u7 Z341 7),(R (R Z4903 u124 124) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1212 120),Z5533,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7347,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3658⟩,⟨⟨Z541,(R (R (R Z4995 u14 14) u78 78) u112 112),Z541,Z541⟩,⟨Z1461,Z5726,Z1461,Z1461⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7695 u28 28) u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,(R Z4042 u124 124)⟩,⟨⟨(R Z780 u14 14),(R Z5236 u96 96),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1754,(R Z6791 u116 116),Z1754,Z1754⟩,(R u120 (R u117 Z2855 117) 120),Z4348⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4769,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u117 Z1058 117),Z5426,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1981 7),(R (R (R Z7168 u44 44) u108 108) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3437⟩,⟨⟨(R u1 Z389 1),(R (R Z4938 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),(R Z5588 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2214 u44 44),Z7435,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3737⟩,⟨⟨Z586,(R (R Z5016 u14 14) u78 78),Z586,Z586⟩,⟨Z1557,Z5791,Z1557,Z1557⟩,⟨(R Z2584 u58 58),(R Z7743 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,(R (R Z4079 u14 14) u78 78)⟩,⟨⟨(R u65 Z851 65),(R Z5267 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z6848,Z1788,Z1788⟩,(R u121 Z2962 121),(R Z4426 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4567,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z908,Z5330,Z908,Z908⟩,⟨Z1825,Z6920,Z1825,Z1825⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z292,Z4815,Z292,Z292⟩,⟨(R (R Z1128 u94 94) u118 118),Z5475,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2024,(R Z7246 u116 116),Z2024,Z2024⟩,Z3564⟩,⟨⟨Z476,(R (R Z4960 u14 14) u78 78),Z476,Z476⟩,⟨(R Z1362 u28 28),(R Z5638 u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7506,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3858⟩,⟨⟨Z705,(R (R (R Z5049 u14 14) u78 78) u124 124),Z705,Z705⟩,⟨(R u1 Z1674 1),(R (R Z5842 u112 112) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2660 u116 116),(R Z7780 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4210⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4654 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z950 84),Z5363,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z7005 u44 44) u108 108),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,Z3337⟩,⟨⟨(R u71 Z327 71),Z4868,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R Z5512 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2099 57),Z7298,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3615⟩,⟨⟨Z515,(R (R (R Z4981 u14 14) u78 78) u96 96),Z515,Z515⟩,⟨Z1388,(R Z5687 u112 112),Z1388,Z1388⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z7603 u116 116),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,(R Z3923 u96 96)⟩,⟨⟨(R u71 Z745 71),Z5214,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1735,Z6764,Z1735,Z1735⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7823 u44 44) u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,(R Z4287 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4737 u14 14) u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5403,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1928,Z7112,Z1928,Z1928⟩,Z3385⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4924 u14 14) u78 78) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1224 120),(R Z5550 u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7382,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3689⟩,⟨⟨Z546,(R (R (R Z5001 u14 14) u78 78) u127 127),Z546,Z546⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5741 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),(R Z7716 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4058 u14 14) u78 78)⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z5242 u96 96),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1758,(R (R Z6814 u44 44) u108 108),Z1758,Z1758⟩,(R u120 Z2914 120),Z4379⟩⟩,⟨⟨⟨Z189,Z4775,Z189,Z189⟩,⟨Z1070,(R Z5433 u96 96),Z1070,Z1070⟩,⟨(R u7 Z1990 7),Z7179,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3447⟩,⟨⟨(R u65 Z418 65),(R (R Z4942 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5599 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2236 u108 108),(R (R (R Z7449 u28 28) u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3759⟩,⟨⟨(R Z596 u108 108),(R (R (R Z5022 u14 14) u78 78) u112 112),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1566,(R (R Z5800 u112 112) u124 124),Z1566,Z1566⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7751 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R (R Z4091 u14 14) u78 78)⟩,⟨⟨Z859,(R Z5278 u112 112),Z859,Z859⟩,⟨Z1794,Z6853,Z1794,Z1794⟩,(R u57 Z3019 57),(R (R Z4466 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4587 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,Z5334,Z917,Z917⟩,⟨Z1834,Z6931,Z1834,Z1834⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z297 u78 78),(R Z4828 u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1139 7),(R Z5486 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u56 56),Z7258,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3572⟩,⟨⟨Z486,(R (R (R Z4966 u14 14) u78 78) u96 96),Z486,Z486⟩,⟨Z1369,(R (R (R Z5652 u96 96) u124 124) u127 127),Z1369,Z1369⟩,⟨Z2401,(R (R Z7535 u44 44) u108 108),Z2401,Z2401⟩,Z3862⟩,⟨⟨(R u7 Z714 7),Z5196,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R Z5856 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2664 u116 116),(R (R Z7791 u44 44) u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4670 u112 112) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z997 84),(R Z5372 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1894 u53 53),(R (R Z7018 u44 44) u108 108),(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z3352⟩,⟨⟨(R u71 Z332 71),(R Z4876 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,(R Z5516 u96 96),Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z7324,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3620⟩,⟨⟨Z523,(R (R (R Z4985 u14 14) u78 78) u96 96),Z523,Z523⟩,⟨Z1392,(R Z5701 u127 127),Z1392,Z1392⟩,⟨(R Z2453 u127 127),(R (R Z7639 u44 44) u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3987⟩,⟨⟨(R u71 Z751 71),(R Z5222 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,Z6773,Z1743,Z1743⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R (R Z7838 u44 44) u108 108) u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4320 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4742 u14 14) u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R (R Z5417 u124 124) u127 127),Z1023,Z1023⟩,⟨Z1954,(R Z7128 u28 28),Z1954,Z1954⟩,Z3412⟩,⟨⟨(R u71 Z365 71),(R (R Z4928 u14 14) u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),(R Z5567 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7396,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3710⟩,⟨⟨Z557,(R (R (R Z5005 u14 14) u78 78) u112 112),Z557,Z557⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5752 u124 124) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2560,(R (R Z7729 u44 44) u108 108),Z2560,Z2560⟩,(R (R Z4064 u14 14) u78 78)⟩,⟨⟨(R u1 Z817 1),Z5252,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1762,(R Z6837 u116 116),Z1762,Z1762⟩,(R u57 Z2941 57),Z4391⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4785,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5437 u96 96),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z7191,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3498⟩,⟨⟨(R u65 Z427 65),(R (R Z4946 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5606 u96 96) u124 124),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2240 u108 108),(R (R Z7457 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3776⟩,⟨⟨(R Z620 u14 14),(R (R (R Z5029 u14 14) u78 78) u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1591,(R (R Z5816 u124 124) u127 127),Z1591,Z1591⟩,⟨Z2620,(R (R Z7761 u28 28) u116 116),Z2620,Z2620⟩,(R (R Z4099 u14 14) u78 78)⟩,⟨⟨Z884,(R Z5291 u127 127),Z884,Z884⟩,⟨Z1802,Z6868,Z1802,Z1802⟩,(R u57 Z3029 57),Z4494⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22820 ok22820)
