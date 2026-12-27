import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s25519 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126450682494987) (lf 90117) (lf 90117)) (node (lf 8412526040113556504708) (lf 8486511192379956658252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 129207314784459) (lf 1957999)) (node (node (lf 112711552966797) (lf 1080963973643681816) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538393350187) (lf 6124985642184786214924) (lf 33538393350187) (lf 33538393350187)) (lf 15101206673) (lf 13872496543863466164312)) (node (node (lf 117110136348821) (lf 9150611967044938924060) (lf 117110136348821) (lf 117110136348821)) (lf 1532051) (lf 104576584825607806998102042) (lf 3178789)) (node (node (lf 6375596059) (lf 8412553067204515938358) (lf 6375596059) (lf 6375596059)) (lf 5033746499) (lf 7181475939) (lf 3342681))) (node (node (node (lf 1335443) (lf 1035947767908483083) (lf 1335443) (lf 1335443)) (node (lf 8486322021408760414342) (lf 9150621005030519259220) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 114912724082885) (lf 131407411994831)) (node (node (lf 1433745) (lf 1008923970718318616) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 720652913172807692) (lf 3288719403) (lf 3288719403)) (lf 120960776315076) (lf 17248936127)) (node (node (lf 963870385950048390) (lf 8412526040109193527340) (lf 963870385950048390) (lf 963870385950048390)) (lf 8120623157) (lf 15101304989) (lf 3522861)) (node (node (lf 6509830175) (lf 8412697182392592056374) (lf 6509830175) (lf 6509830175)) (lf 117111747289283) (lf 1892455) (lf 3506533))) (node (node (node (lf 11074183301) (lf 819747494782369816) (lf 11074183301) (lf 11074183301)) (node (lf 2751766537) (lf 9150612004428334268512) (lf 2751766537) (lf 2751766537)) (lf 6375989323) (lf 132507192107185)) (node (node (lf 9731940489) (lf 6862963500321660567580) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 972868785957175334) (lf 16040452267) (lf 16040452267)) (lf 122609976533143) (lf 3318163)) (node (node (lf 50031738724379) (lf 9150548925446248644652) (lf 50031738724379) (lf 50031738724379)) (lf 11585104751533025091610) (lf 15101321423) (lf 3408193)) (node (node (lf 6644097059) (lf 8633995063081749282874) (lf 6644097059) (lf 6644097059)) (lf 12027736550504384708614) (lf 66528037642343) (lf 3309935))) (node (node (node (lf 9740061028098481635332) (lf 981883680853491736) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 96768365985928) (lf 882782501033508876) (lf 96768365985928) (lf 96768365985928)) (lf 62128917192783) (lf 1007699)) (node (node (lf 1220755) (lf 8043618171436002656284) (lf 1220755) (lf 1220755)) (lf 97318390276241) (lf 66526963769369) (lf 3162391)) (node (node (lf 10478020867438799962124) (lf 9150539922645040398388) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 11732412989545260630046) (lf 1585320401457250336) (lf 3391821)) (node (node (lf 95119098552483) (lf 8412697184591615311930) (lf 95119098552483) (lf 95119098552483)) (lf 14027366537) (lf 131407411765419) (lf 3506553)))) (node (node (node (node (lf 155659) (lf 1035922479140667403) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 9150611993433217990732) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 981897982156300482) (lf 13503521126143666995246)) (node (node (lf 918828892453732493) (lf 963872580610506776) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11068316686594672508940) (lf 7231790286609372577804) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 5839167571) (lf 2040024)) (node (node (lf 954862087519248530) (lf 9150666010240467468316) (lf 954862087519248530) (lf 954862087519248530)) (lf 12148056213) (lf 122610245001371) (lf 3211559)) (node (node (lf 10805829787) (lf 8265060179407863906358) (lf 10805829787) (lf 10805829787)) (lf 111063963566275) (lf 55531981545509) (lf 3490139))) (node (node (node (lf 1089541) (lf 1080990361923141643) (lf 1089541) (lf 1089541)) (node (lf 2751782949) (lf 8412724221582542372950) (lf 2751782949) (lf 2751782949)) (lf 8707854109071898132676) (lf 16040911055)) (node (node (lf 1433759) (lf 1117010363385823256) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 7674755343157132083220) (lf 3154468903) (lf 3154468903)) (lf 1761367) (lf 17181687998)) (node (node (lf 18143619768329) (lf 8486322023603420708908) (lf 18143619768329) (lf 18143619768329)) (lf 8120623129) (lf 8265136760400524181660) (lf 3309873)) (node (node (lf 6509830169) (lf 8486511180285328752694) (lf 6509830169) (lf 6509830169)) (lf 13758931077) (lf 65427989127239) (lf 3228009))) (node (node (node (lf 73735) (lf 1116985074618007576) (lf 73735) (lf 73735)) (node (lf 7046832169) (lf 9150639026026098540640) (lf 7046832169) (lf 7046832169)) (lf 7449862223) (lf 1153054011731837104)) (node (node (lf 10805715081) (lf 8486313007608072929308) (lf 10805715081) (lf 10805715081)) (lf 1450033) (lf 999917878962077846) (lf 3211529)) (node (node (lf 120407060603027) (lf 9150611975841031946284) (lf 120407060603027) (lf 120407060603027)) (lf 105015911211163) (lf 14967070927) (lf 3195205)) (node (node (lf 11476983971) (lf 8043735281518988918842) (lf 11476983971) (lf 11476983971)) (lf 15503777987) (lf 13282196222757368004648) (lf 3457393))) (node (node (node (lf 756683911430455428) (lf 1053941275965161496) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884478223274941366282) (lf 87969185464352) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 12396716465226540220432) (lf 958565)) (node (node (lf 1220629) (lf 9150422815860589019164) (lf 1220629) (lf 1220629)) (lf 797232803100295312) (lf 15101272279) (lf 3326231)) (node (node (lf 720662262378037388) (lf 9150548929844295155764) (lf 720662262378037388) (lf 720662262378037388)) (lf 12819292335) (lf 123710025179297) (lf 3178833)) (node (node (lf 99517413531813) (lf 9150593969139103825978) (lf 99517413531813) (lf 99517413531813)) (lf 972891882010476680) (lf 130857655943338) (lf 3391869)))) (node (node (node (node (lf 548883) (lf 1116991671687872523) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 9150666036628746534988) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1053962173398212802) (lf 132507192090855)) (node (node (lf 647185) (lf 1116994970222805016) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 7969660049559096819724) (lf 97318390292621) (lf 97318390292621)) (lf 5839151123) (lf 1007675)) (node (node (lf 84022336846697872777953286) (lf 9150395800859894513704) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4228309015) (lf 120960977551514) (lf 3326247)) (node (node (lf 10671579287) (lf 8043735279319965663286) (lf 10671579287) (lf 10671579287)) (lf 55531042021381) (lf 13134604253569890156580) (lf 3342687))) (node (node (node (lf 4630814725) (lf 819740897712504856) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663433) (lf 9150621006130030886998) (lf 26940786663433) (lf 26940786663433)) (lf 8707854107422429315212) (lf 62129856913489)) (node (node (lf 1187857) (lf 1080987063388209176) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 7969759134248457289750) (lf 7449468967) (lf 7449468967)) (lf 48934106488855) (lf 2105569)) (node (node (lf 48929945346057) (lf 8264979109117012951084) (lf 48929945346057) (lf 48929945346057)) (lf 8120606745) (lf 53332690034719) (lf 3473723)) (node (node (lf 88521290514576) (lf 8855464076158700388406) (lf 88521290514576) (lf 88521290514576)) (lf 125908377247941) (lf 131407143297191) (lf 3391851))) (node (node (node (lf 1122439) (lf 963864884028997656) (lf 1122439) (lf 1122439)) (node (lf 92919941079177) (lf 9150666049822886068324) (lf 92919941079177) (lf 92919941079177)) (lf 16040730831) (lf 1153054011597390000)) (node (node (lf 14027071633) (lf 7527091322972686172188) (lf 14027071633) (lf 14027071633)) (lf 62125695672361) (lf 66526426882133) (lf 3326217)) (node (node (lf 837756402579759250) (lf 9150404814656219037748) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094124061) (lf 8265145767599913156766) (lf 3211591)) (node (node (lf 55528357404707) (lf 8855392020763685584954) (lf 55528357404707) (lf 55528357404707)) (lf 8486466157489704943750) (lf 61030076604459) (lf 3506547))) (node (node (node (lf 614411) (lf 918834384642424856) (lf 614411) (lf 614411)) (node (lf 129205167038635) (lf 5903633718300100444168) (lf 129205167038635) (lf 129205167038635)) (lf 15101206735) (lf 8121147479)) (node (node (lf 46731190542357) (lf 9150539909450900865052) (lf 46731190542357) (lf 46731190542357)) (lf 1499317) (lf 16711950553) (lf 3277083)) (node (node (lf 990879889489035404) (lf 9150620987438333214772) (lf 990879889489035404) (lf 990879889489035404)) (lf 516129) (lf 123709622460577) (lf 3342673)) (node (node (lf 125906229469349) (lf 8855473085556978401338) (lf 125906229469349) (lf 125906229469349)) (lf 1663051) (lf 15906726061) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 1035930175722176523) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 9150566961834990714964) (lf 127005338443943) (lf 127005338443943)) (lf 42336231399437) (lf 132507192058031)) (node (node (lf 647215) (lf 1026937269984591896) (lf 647215) (lf 647215)) (node (lf 1062946280693907620) (lf 6051252709085342334988) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 12544308436063486623812) (lf 2105565)) (node (node (lf 84023517546408279781031942) (lf 8486511172588747358248) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12819292311) (lf 14832853197) (lf 3309867)) (node (node (lf 14966579351) (lf 9150539923744552026166) (lf 14966579351) (lf 14966579351)) (lf 11953940565911115702276) (lf 15839568036) (lf 3375461))) (node (node (node (lf 13221568645) (lf 1053928081825431576) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 9150621008329054142554) (lf 57727112241161) (lf 57727112241161)) (lf 5436465223) (lf 1657386792662138960)) (node (node (lf 5435957257) (lf 1117021358502264856) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 7969759139746015428640) (lf 12819243183) (lf 12819243183)) (lf 103367511432038939215151126) (lf 3162371)) (node (node (lf 48930482233353) (lf 9150503889449974857772) (lf 48930482233353) (lf 48930482233353)) (lf 1531963) (lf 12913153249393488019486) (lf 3244351)) (node (node (lf 1335331) (lf 9150639002936354357302) (lf 1335331) (lf 1335331)) (lf 1630279) (lf 130857387475110) (lf 3539307))) (node (node (node (lf 1122313) (lf 837768490630152216) (lf 1122313) (lf 1122313)) (node (lf 96768366002340) (lf 666609718516678668) (lf 96768366002340) (lf 96768366002340)) (lf 14966972615) (lf 1007735)) (node (node (lf 1543675923) (lf 9150404801462079504412) (lf 1543675923) (lf 1543675923)) (lf 91882494582086001678942224) (lf 66526426882073) (lf 3244303)) (node (node (lf 981886983952621714) (lf 7896161325630509187124) (lf 981886983952621714) (lf 981886983952621714)) (lf 4094074925) (lf 53332689952801) (lf 3342663)) (node (node (lf 88253503491431971867082756) (lf 8412679170193105797178) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14564335815) (lf 13355992209000575352874) (lf 3408249))) (node (node (node (lf 95118293082253) (lf 1008906378532012056) (lf 95118293082253) (lf 95118293082253)) (node (lf 1053944578930204834) (lf 5534689831825006821388) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14027432081) (lf 7986667575)) (node (node (lf 117108525670547) (lf 8486511165991677591580) (lf 117108525670547) (lf 117108525670547)) (lf 1532087) (lf 12765696389844703002698) (lf 3473693)) (node (node (lf 4228128799) (lf 7822257256844736544822) (lf 4228128799) (lf 4228128799)) (lf 1441185969645944864) (lf 9445746397716005126304) (lf 3490133)) (node (node (lf 125906229436549) (lf 9150666026733141884986) (lf 125906229436549) (lf 125906229436549)) (lf 99740291179273090748661770) (lf 15906676941) (lf 92361661284363))))) (node (node (node (node (node (lf 155653) (lf 136347495104519) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 9150593979034708475980) (lf 1368103) (lf 1368103)) (lf 120410416439491) (lf 62129856929895)) (node (node (lf 774704907479523460) (lf 1116992771199516696) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 33538124898341) (lf 6272559594774731063308) (lf 33538124898341) (lf 33538124898341)) (lf 16174948497) (lf 17181909208)) (node (node (lf 117110136283269) (lf 8855473069064303984668) (lf 117110136283269) (lf 117110136283269)) (lf 837769598329962642) (lf 122610379350219) (lf 3195173)) (node (node (lf 4228112407) (lf 8633913996089433210934) (lf 4228112407) (lf 4228112407)) (lf 13356277955) (lf 7181492323) (lf 3359067))) (node (node (node (lf 1597587) (lf 1035951066443415563) (lf 1597587) (lf 1597587)) (node (lf 8486322024707362447494) (lf 9150639019429028773972) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 121510062301387) (lf 131407411994799)) (node (node (lf 1695889) (lf 1026938369496236056) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 972854492306014220) (lf 3288719399) (lf 3288719399)) (lf 120960776315028) (lf 16040845503)) (node (node (lf 963870386419851398) (lf 9150395803058917769260) (lf 963870386419851398) (lf 963870386419851398)) (lf 450601) (lf 14832804045) (lf 3178801)) (node (node (lf 2214830105) (lf 8486484158687564480566) (lf 2214830105) (lf 2214830105)) (lf 125908377182403) (lf 57731273482311) (lf 3539301))) (node (node (node (lf 13221666949) (lf 1008898681950502936) (lf 13221666949) (lf 13221666949)) (node (lf 7046766629) (lf 8634112177562782056544) (lf 7046766629) (lf 7046766629)) (lf 7449731147) (lf 141303419363505)) (node (node (lf 10805715085) (lf 9150359765465805717532) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 972874283515314224) (lf 12819226791) (lf 12819226791)) (lf 122060287959238) (lf 3482023)) (node (node (lf 85231410240267290920763402) (lf 9150566939844758159404) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 11585104750433446215706) (lf 15101321375) (lf 3522881)) (node (node (lf 11208532131) (lf 8855355991966666555450) (lf 11208532131) (lf 11208532131)) (lf 12027736550504854511622) (lf 66528037642341) (lf 3342703))) (node (node (node (lf 9740061028098951421958) (lf 1008905279020367896) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1400875) (lf 720658411603361814) (lf 1400875) (lf 1400875)) (lf 62128917192781) (lf 811091)) (node (node (lf 10403111059) (lf 8264979100320919928860) (lf 10403111059) (lf 10403111059)) (lf 132503030833321) (lf 12691900407449987498008) (lf 3227927)) (node (node (lf 10478020867438799912972) (lf 8265105214304626065460) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 105015911309471) (lf 1585320401054597152) (lf 3457357)) (node (node (lf 99517145063587) (lf 8634058113476532584506) (lf 99517145063587) (lf 99517145063587)) (lf 14564237449) (lf 130857723322570) (lf 3187075)))) (node (node (node (node (lf 286731) (lf 1035926877187244043) (lf 286731) (lf 286731)) (node (lf 88859811084653856798556166) (lf 8855473095452583051340) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1053955576194228418) (lf 110620845065368920025317422)) (node (node (lf 918828892453707908) (lf 981886979388424216) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11068316684945203691532) (lf 7305577262904345001996) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 6107603027) (lf 17181909208)) (node (node (lf 954862087519248516) (lf 8412490009113151242280) (lf 954862087519248516) (lf 954862087519248516)) (lf 12148048020) (lf 122060556427466) (lf 3227943)) (node (node (lf 10805829783) (lf 8486421108292781178934) (lf 10805829783) (lf 10805829783)) (lf 1613893) (lf 57731139018789) (lf 3162463))) (node (node (node (lf 872488965) (lf 1117019159478976523) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 8855446079352376918102) (lf 22542605918217) (lf 22542605918217)) (lf 8117504253868195217548) (lf 16040911023)) (node (node (lf 1695903) (lf 1117012562409111576) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 972858890352525332) (lf 4228243499) (lf 4228243499)) (lf 52232775721043) (lf 15973728446)) (node (node (lf 2214797335) (lf 9150404810258172526636) (lf 2214797335) (lf 2214797335)) (lf 434217) (lf 1826911) (lf 3326257)) (node (node (lf 87046200935750735069642768) (lf 8634085132875273601078) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 15369674949) (lf 57731273252903) (lf 3309929))) (node (node (node (lf 188423) (lf 810742494416699416) (lf 188423) (lf 188423)) (node (lf 57727649128457) (lf 9150666047623862812768) (lf 57727649128457) (lf 57727649128457)) (lf 14027448523) (lf 1085498367919390896)) (node (node (lf 11879456905) (lf 8633886960198017777692) (lf 11879456905) (lf 11879456905)) (lf 7583703087) (lf 122060220711062) (lf 3227913)) (node (node (lf 120409073885339) (lf 9150620983040286703660) (lf 120409073885339) (lf 120409073885339)) (lf 499771) (lf 14967070879) (lf 3227973)) (node (node (lf 1368227) (lf 8265096210403906191418) (lf 1368227) (lf 1368227)) (lf 15503843527) (lf 13282196226605860044840) (lf 3482023))) (node (node (node (lf 106507) (lf 1080962874132037656) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 118755511042136) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 12396716473473078771728) (lf 958549)) (node (node (lf 46730922074131) (lf 9150503880653881835548) (lf 46730922074131) (lf 46730922074131)) (lf 8855234388183685070992) (lf 136904298930391) (lf 3162395)) (node (node (lf 990879889489084564) (lf 9150566944242804670516) (lf 990879889489084564) (lf 990879889489084564)) (lf 12819292319) (lf 123710025113761) (lf 3211601)) (node (node (lf 95119098552453) (lf 8486529196882861523002) (lf 95119098552453) (lf 95119098552453)) (lf 114362498449544) (lf 16175177963) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 1035927976698888199) (lf 548899) (lf 548899)) (node (lf 100616656707747) (lf 8265105231896812109908) (lf 100616656707747) (lf 100616656707747)) (lf 1679437) (lf 16175194347)) (node (node (lf 253963) (lf 1117004865827602456) (lf 253963) (lf 253963)) (node (lf 97318390243469) (lf 8191020978444014092300) (lf 97318390243469) (lf 97318390243469)) (lf 1744981) (lf 1007677)) (node (node (lf 84023517438318590189256710) (lf 8412535045109425029160) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691307031) (lf 122060489179290) (lf 3162411)) (node (node (lf 12819095707) (lf 8265096208204882935862) (lf 12819095707) (lf 12819095707)) (lf 11953868503918561476612) (lf 13134604255219358924836) (lf 3408225))) (node (node (node (lf 9463472261) (lf 837755296490422296) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128487) (lf 9150639020528540401750) (lf 57727649128487) (lf 57727649128487)) (lf 8707854109071898083468) (lf 62129856913457)) (node (node (lf 1140957193) (lf 1117015860944044056) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 972859989864153110) (lf 7449600047) (lf 7449600047)) (lf 52232641470535) (lf 17249018097)) (node (node (lf 5972893719) (lf 8412553061706957799468) (lf 5972893719) (lf 5972893719)) (lf 335897) (lf 53332690001951) (lf 3506491)) (node (node (lf 123156108132508) (lf 9150611981338590085174) (lf 123156108132508) (lf 123156108132508)) (lf 117111747289221) (lf 15973802182) (lf 3441003))) (node (node (node (lf 1237127) (lf 1008900880973791256) (lf 1237127) (lf 1237127)) (node (lf 97318121824393) (lf 9150639029324633423974) (lf 97318121824393) (lf 97318121824393)) (lf 13893198023) (lf 974965)) (node (node (lf 14027202705) (lf 7822239228152575868956) (lf 14027202705) (lf 14027202705)) (lf 7583703085) (lf 48934106603545) (lf 3244301)) (node (node (lf 981871590655615122) (lf 8633913994989921583156) (lf 981871590655615122) (lf 981871590655615122)) (lf 499765) (lf 1843297) (lf 3227975)) (node (node (lf 55528894275619) (lf 9150539925943575281722) (lf 55528894275619) (lf 55528894275619)) (lf 14027382981) (lf 58830516477995) (lf 3539315))) (node (node (node (lf 1155085) (lf 954863182198259736) (lf 1155085) (lf 1155085)) (node (lf 837765199746654370) (lf 7969669054559328321544) (lf 837765199746654370) (lf 837765199746654370)) (lf 16174948559) (lf 8121147447)) (node (node (lf 46732801155093) (lf 9150548916650155622428) (lf 46732801155093) (lf 46732801155093)) (lf 1532085) (lf 1117015867454570708) (lf 3293467)) (node (node (lf 1302559) (lf 9150639001836842729524) (lf 1302559) (lf 1302559)) (lf 4228259873) (lf 9445746397716005191888) (lf 3375445)) (node (node (lf 125905424130181) (lf 9150620990736868098106) (lf 125905424130181) (lf 125905424130181)) (lf 58829979623499) (lf 16175177957) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 1035940071326973963) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 8412724220483030745172) (lf 127005875314855) (lf 127005875314855)) (lf 44535388872717) (lf 16175194319)) (node (node (lf 81605370723245044590002182) (lf 1035944469373550616) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062944631225090188) (lf 6272613637970259607564) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 12544308436063486623764) (lf 1941725)) (node (node (lf 118209782145171) (lf 9150611973642008690728) (lf 118209782145171) (lf 118209782145171)) (lf 105015642742935) (lf 14832853149) (lf 3326251)) (node (node (lf 14966841503) (lf 8265105215404137693238) (lf 14966841503) (lf 14966841503)) (lf 13758931139) (lf 15369535652) (lf 3391845))) (node (node (node (lf 10000375941) (lf 1080949679992307736) (lf 10000375941) (lf 10000375941)) (node (lf 3288670245) (lf 9150639022727563657306) (lf 3288670245) (lf 3288670245)) (lf 6376005711) (lf 1657386792662138928)) (node (node (lf 3288604689) (lf 1117024657037197336) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 7969876233336327274528) (lf 16040468655) (lf 16040468655)) (lf 122610110881991) (lf 3187075)) (node (node (lf 5972959257) (lf 7896161321232462676012) (lf 5972959257) (lf 5972959257)) (lf 34638710399003) (lf 12913148743045081579550) (lf 3277119)) (node (node (lf 2617548835) (lf 9150666024534118629430) (lf 2617548835) (lf 2617548835)) (lf 56630687883331) (lf 130857387475110) (lf 3162479))) (node (node (node (lf 79790579942186610048679940) (lf 918833285130780696) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 792726454291169416) (lf 666609718919331852) (lf 792726454291169416) (lf 792726454291169416)) (lf 16040714439) (lf 974947)) (node (node (lf 1812127763) (lf 7527109337371195686940) (lf 1812127763) (lf 1812127763)) (lf 97318524526761) (lf 66526963769429) (lf 3260687)) (node (node (lf 1286173) (lf 8265096207105371308084) (lf 1286173) (lf 1286173)) (lf 4094009373) (lf 53332287299617) (lf 3195211)) (node (node (lf 88255274414894044227608610) (lf 8634040099078023069754) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 14027382921) (lf 13355992207350703931434) (lf 3424633))) (node (node (node (lf 112711552868493) (lf 1026920777309929496) (lf 112711552868493) (lf 112711552868493)) (node (lf 1053944579064422562) (lf 5682263784414951669772) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 132506252353741) (lf 2039929)) (node (node (lf 117110136283283) (lf 9150593952646429409308) (lf 117110136283283) (lf 117110136283283)) (lf 1499299) (lf 12765696389844703002650) (lf 3490077)) (node (node (lf 6375612447) (lf 7896044233139708969014) (lf 6375612447) (lf 6375612447)) (lf 1597507) (lf 9445746397715736690848) (lf 3539285)) (node (node (lf 6641602578041397330052) (lf 9150539935839179931724) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 99740291233317385788735498) (lf 15906676909) (lf 98965106622488))))) (node (node (node (node (node (lf 286725) (lf 136348502523928) (lf 286725) (lf 286725)) (node (lf 56628003282983) (lf 8486529206778466173004) (lf 56628003282983) (lf 56628003282983)) (lf 129206509461699) (lf 62129856897071)) (node (node (lf 918820095555379332) (lf 918836583665713176) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 33538393350181) (lf 6493920523659648335884) (lf 33538393350181) (lf 33538393350181)) (lf 132506252353681) (lf 2097401)) (node (node (lf 810733704834072708) (lf 9150620974244193681436) (lf 810733704834072708) (lf 810733704834072708)) (lf 1482805) (lf 122610379350171) (lf 3309861)) (node (node (lf 6375596055) (lf 9150422830154240180278) (lf 6375596055) (lf 6375596055)) (lf 13624713411) (lf 1876069) (lf 3391835))) (node (node (node (lf 1597603) (lf 1035953265466703883) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 9150666041026793046100) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 114912724082829) (lf 16040943823)) (node (node (lf 1302663) (lf 1035945568885194776) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 5903633724897170210836) (lf 4228259887) (lf 4228259887)) (lf 118761551593620) (lf 17181819102)) (node (node (lf 7896026205551422750854) (lf 6863008545114027376684) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 450585) (lf 14832803997) (lf 3211569)) (node (node (lf 53328528777241) (lf 9150566945342316298294) (lf 53328528777241) (lf 53328528777241)) (lf 14295867589) (lf 61029942616135) (lf 3457383))) (node (node (node (lf 13221798021) (lf 1026913080728420376) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 8855473106447699329120) (lf 57727112224777) (lf 57727112224777)) (lf 6375989319) (lf 132507191877809)) (node (node (lf 11879456909) (lf 6862999529118679597084) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 972888577166475338) (lf 16040452263) (lf 16040452263)) (lf 122060287959190) (lf 3514795)) (node (node (lf 85232590957989897410068490) (lf 8486511174787770613804) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 12819325099) (lf 14967070935) (lf 3547567)) (node (node (lf 11476967587) (lf 9150503897146556252218) (lf 11476967587) (lf 11476967587)) (lf 98531217821735768159698950) (lf 13282196226605860044900) (lf 3408241))) (node (node (node (lf 11342520453) (lf 1026919677798285336) (lf 11342520453) (lf 11342520453)) (node (lf 58827831877675) (lf 909809595953266710) (lf 58827831877675) (lf 58827831877675)) (lf 62128917192721) (lf 13651140118578578866258)) (node (node (lf 1237139) (lf 8412553052910864777244) (lf 1237139) (lf 1237139)) (lf 132503030833297) (lf 123709622509781) (lf 3277079)) (node (node (lf 88521223397525) (lf 8412679166894570913844) (lf 88521223397525) (lf 88521223397525)) (lf 12819325111) (lf 123710025212113) (lf 3490125)) (node (node (lf 125905424130211) (lf 9150566947541339553850) (lf 125905424130211) (lf 125905424130211)) (lf 14564335753) (lf 130857723322538) (lf 3219847)))) (node (node (node (node (lf 548875) (lf 1116991671687872519) (lf 548875) (lf 548875)) (node (lf 88859811120682653817520134) (lf 9150621000632472748108) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1053962173398221003) (lf 13503521126143398363182)) (node (node (lf 253969) (lf 1026922976333217816) (lf 253969) (lf 253969)) (node (lf 11068316686594672459788) (lf 7453151215494289850380) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 6107619411) (lf 1007723)) (node (node (lf 1237015) (lf 8486276985408123666472) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 122060556427418) (lf 3260711)) (node (node (lf 12819112095) (lf 9150503894947532996662) (lf 12819112095) (lf 12819112095)) (lf 55531042021443) (lf 13134604255219359170628) (lf 3277151))) (node (node (node (lf 2483101701) (lf 756690501989793816) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 9150593984532266614870) (lf 57727112241189) (lf 57727112241189)) (lf 8707800064226900869260) (lf 8855513644349823500462)) (node (node (lf 1695919) (lf 1026943867054456856) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 7969714098252183502870) (lf 7449468971) (lf 7449468971)) (lf 52232775721031) (lf 2105593)) (node (node (lf 48930482233367) (lf 7527109346167288709164) (lf 48930482233367) (lf 48930482233367)) (lf 434201) (lf 53332690034775) (lf 3359035)) (node (node (lf 123705863954589) (lf 9150593966940080570422) (lf 123705863954589) (lf 123705863954589)) (lf 14295801989) (lf 61029808136231) (lf 3342697))) (node (node (node (lf 319495) (lf 819749693805658136) (lf 319495) (lf 319495)) (node (lf 7046766601) (lf 9150621013826612281444) (lf 7046766601) (lf 7046766601)) (lf 14027448519) (lf 9445818464107209818288)) (node (node (lf 14026940553) (lf 9150395794262824747036) (lf 14026940553) (lf 14026940553)) (lf 3288703017) (lf 1777753) (lf 3260681)) (node (node (lf 120407194820755) (lf 9150638997438796218412) (lf 120407194820755) (lf 120407194820755)) (lf 4094124085) (lf 14967038159) (lf 3293509)) (node (node (lf 1400995) (lf 8412670162993851039802) (lf 1400995) (lf 1400995)) (lf 15503909063) (lf 13282196226605860028456) (lf 3359091))) (node (node (node (lf 221195) (lf 1116991671687872536) (lf 221195) (lf 221195)) (node (lf 129204361732267) (lf 5460866824533992112136) (lf 129204361732267) (lf 129204361732267)) (lf 14027448525) (lf 958517)) (node (node (lf 46731190509587) (lf 8486457122796149047324) (lf 46731190509587) (lf 46731190509587)) (lf 1080961229026328720) (lf 15101272277) (lf 3195163)) (node (node (lf 990879889489084556) (lf 9150593965840568942644) (lf 990879889489084556) (lf 990879889489084556)) (lf 860289795624386718) (lf 123709890961617) (lf 3244369)) (node (node (lf 125905692598437) (lf 8855464078357723643962) (lf 125905692598437) (lf 125905692598437)) (lf 118761216065672) (lf 15906726117) (lf 3441021)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035927976698888203) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127004935774371) (lf 8486466160781729382484) (lf 127004935774371) (lf 127004935774371)) (lf 44535388921925) (lf 16175194343)) (node (node (lf 385055) (lf 963886874261880856) (lf 385055) (lf 385055)) (node (lf 130304007577741) (lf 666609717644263436) (lf 130304007577741) (lf 130304007577741)) (lf 46734814781461) (lf 208915397509180)) (node (node (lf 84023517546404981246148614) (lf 9150404808059149271080) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 34638307581975) (lf 15101305051) (lf 3195179)) (node (node (lf 14966579355) (lf 8412670160794827784246) (lf 14966579355) (lf 14966579355)) (lf 11953940561512599404548) (lf 130307497435301) (lf 3490145))) (node (node (node (lf 10000343173) (lf 1026906483658555416) (lf 10000343173) (lf 10000343173)) (node (lf 2751782921) (lf 9150666042126304673878) (lf 2751782921) (lf 2751782921)) (lf 1695823) (lf 62129856716849)) (node (node (lf 2214731785) (lf 1117018059967332376) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 6272613645666841002010) (lf 11879702699) (lf 11879702699)) (lf 65427317907527) (lf 17249018081)) (node (node (lf 1677893641) (lf 8855274919476792344620) (lf 1677893641) (lf 1677893641)) (lf 991273) (lf 52232909938767) (lf 3522875)) (node (node (lf 123156108132496) (lf 8855473083357955145782) (lf 123156108132496) (lf 123156108132496)) (lf 125908377182341) (lf 15973802150) (lf 3457387))) (node (node (node (lf 1368199) (lf 1116987273641295896) (lf 1368199) (lf 1368199)) (node (lf 97318121808009) (lf 9150666050922397696102) (lf 97318121808009) (lf 97318121808009)) (lf 14966972619) (lf 958563)) (node (node (lf 7674638256168252833928) (lf 8412535038512355262492) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695672337) (lf 66526963769431) (lf 3162383)) (node (node (lf 981886983952629915) (lf 9150422829054728552500) (lf 981886983952629915) (lf 981886983952629915)) (lf 499757) (lf 53332690018385) (lf 3260743)) (node (node (lf 55528357437477) (lf 8043744288718243676218) (lf 55528357437477) (lf 55528357437477)) (lf 14564253893) (lf 13355992209000575549514) (lf 3252619))) (node (node (node (lf 42334217805837) (lf 963870381587218456) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053937981860438178) (lf 7969714090555602108424) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15101206733) (lf 7986798679)) (node (node (lf 46732801187861) (lf 9150566931048665137180) (lf 46732801187861) (lf 46732801187861)) (lf 1482915) (lf 1794139) (lf 3375389)) (node (node (lf 2214846491) (lf 9150666023434607001652) (lf 2214846491) (lf 2214846491)) (lf 499761) (lf 8302034753247350751392) (lf 3391829)) (node (node (lf 99517413499013) (lf 8855491099955487916090) (lf 99517413499013) (lf 99517413499013)) (lf 58829979639883) (lf 16175177933) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 1035944469373550603) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 9150593983432754987092) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1495239061920104460) (lf 16175194287)) (node (node (lf 1187975) (lf 1053958868151468056) (lf 1187975) (lf 1187975)) (node (lf 1062946280693858444) (lf 7231844329804901122060) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 12544308434414017740820) (lf 17181802716)) (node (node (lf 819742003734659206) (lf 8855473075661373751336) (lf 819742003734659206) (lf 819742003734659206)) (lf 104465886920854) (lf 15101305045) (lf 3375405)) (node (node (lf 8191210140627843104918) (lf 8486466144289054965814) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 14295802051) (lf 129757741613220) (lf 3424613))) (node (node (node (lf 11074117765) (lf 1116978477548142616) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 9150666044325327929434) (lf 26940786647049) (lf 26940786647049)) (lf 7449747535) (lf 1657386792661942320)) (node (node (lf 5436088337) (lf 8264898035527627112476) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 972865487422292000) (lf 11745452199) (lf 11745452199)) (lf 122610110881943) (lf 3195139)) (node (node (lf 5972893705) (lf 8265096202707324796972) (lf 5972893705) (lf 5972893705)) (lf 34638576050203) (lf 15101321435) (lf 3309887)) (node (node (lf 2885984291) (lf 7896125300132025040954) (lf 2885984291) (lf 2885984291)) (lf 12027664488512300269574) (lf 62129454243941) (lf 3244399))) (node (node (node (lf 9739988966106397196292) (lf 954862082686615576) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 92919873962120) (lf 720652914045222924) (lf 92919873962120) (lf 92919873962120)) (lf 16040845519) (lf 974931)) (node (node (lf 10134659219) (lf 7822257242551085383708) (lf 10134659219) (lf 10134659219)) (lf 132503030849709) (lf 53332287332377) (lf 3293455)) (node (node (lf 33537319477269) (lf 8486457135990288580660) (lf 33537319477269) (lf 33537319477269)) (lf 1564735) (lf 1585320401457315920) (lf 3244363)) (node (node (lf 88255274378863047984037892) (lf 9150548933142830039098) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14564253833) (lf 131407546245323) (lf 3449251))) (node (node (node (lf 95118293049477) (lf 1035927976698888216) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417261) (lf 5903624713299868942348) (lf 1417261) (lf 1417261)) (lf 132505178579089) (lf 8121147481)) (node (node (lf 99516339626117) (lf 8486529180390187106332) (lf 99516339626117) (lf 99516339626117)) (lf 1499283) (lf 12765696389844702937114) (lf 3522845)) (node (node (lf 2080595991) (lf 8043618185729653817398) (lf 2080595991) (lf 2080595991)) (lf 4765294659) (lf 9445746396616225063072) (lf 3359063)) (node (node (lf 8412490009117514285188) (lf 9150548943038434689100) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 120410282221763) (lf 15906480301) (lf 100064618266648))))) (node (node (node (node (node (lf 548869) (lf 1035913683047514123) (lf 548869) (lf 548869)) (node (lf 56628540203047) (lf 8855464088253328293964) (lf 56628540203047) (lf 56628540203047)) (lf 129207314768067) (lf 13503521126143666995278)) (node (node (lf 918828891648401540) (lf 954865381221548056) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11068316686594672508964) (lf 7010429357724455305228) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 8855446076609906966672) (lf 17181909208)) (node (node (lf 954848892909928580) (lf 9150638988642703196188) (lf 954848892909928580) (lf 954848892909928580)) (lf 3557072917) (lf 121510733373595) (lf 3162407)) (node (node (lf 6375858207) (lf 7822338321638029361206) (lf 6375858207) (lf 6375858207)) (lf 13624729795) (lf 57731139264581) (lf 3473755))) (node (node (node (lf 873787397950718084) (lf 1053968763756265483) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 9150566962934502342742) (lf 1384489) (lf 1384489)) (lf 121509793849541) (lf 16040943791)) (node (node (lf 1695879) (lf 1080981565829988376) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 7969714097152671875092) (lf 7449485359) (lf 7449485359)) (lf 120960574849172) (lf 17181819070)) (node (node (lf 1677910037) (lf 7822239236948668891180) (lf 1677910037) (lf 1677910037)) (lf 991287) (lf 14832738461) (lf 3244337)) (node (node (lf 6509830173) (lf 8412724203990356328502) (lf 6509830173) (lf 6509830173)) (lf 15369609413) (lf 61029942616103) (lf 3178857))) (node (node (node (lf 7231862348606289805445) (lf 1080956277062172696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288670217) (lf 9150621011627589025888) (lf 3288670217) (lf 3288670217)) (lf 7449731143) (lf 1153054011731837136)) (node (node (lf 14026940557) (lf 8264952078723155656732) (lf 14026940557) (lf 14026940557)) (lf 16040583343) (lf 118761685827734) (lf 3178761)) (node (node (lf 120407194837147) (lf 9150593961442522431532) (lf 120407194837147) (lf 120407194837147)) (lf 12819325083) (lf 122610245099679) (lf 3178821)) (node (node (lf 1351843) (lf 7896161328929044070458) (lf 1351843) (lf 1351843)) (lf 14430036163) (lf 13282160193960349040680) (lf 3441009))) (node (node (node (lf 11342585993) (lf 1035926877187244056) (lf 11342585993) (lf 11342585993)) (node (lf 90067113590792198824411146) (lf 909811795379175450) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 12396644407632502292496) (lf 991349)) (node (node (lf 1269907) (lf 8633913981795782049820) (lf 1269907) (lf 1269907)) (lf 132503030800529) (lf 14564384981) (lf 3293463)) (node (node (lf 88521223348365) (lf 8486466143189543338036) (lf 88521223348365) (lf 88521223348365)) (lf 12819325103) (lf 123710025179345) (lf 3539277)) (node (node (lf 125905692565667) (lf 8634085135074296856634) (lf 125905692565667) (lf 125905692565667)) (lf 118761216065732) (lf 129758144315562) (lf 3375485)))) (node (node (node (node (lf 286739) (lf 1116991672695062580) (lf 286739) (lf 286739)) (node (lf 88859811120685952419553286) (lf 9150639015030982262860) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1053962173263995074) (lf 13503516619794991923246)) (node (node (lf 385041) (lf 1053944574500093976) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 7674512144379207122956) (lf 97318390292645) (lf 97318390292645)) (lf 5839151171) (lf 1007707)) (node (node (lf 47832447000599) (lf 8412526037910170271784) (lf 47832447000599) (lf 47832447000599)) (lf 4228309031) (lf 999920078253801626) (lf 3309863)) (node (node (lf 14966595743) (lf 7896161326730020814902) (lf 14966595743) (lf 14966595743)) (lf 55531042086981) (lf 13134604255219359170596) (lf 3318163))) (node (node (node (lf 4630585349) (lf 810733698323546136) (lf 4630585349) (lf 4630585349)) (node (lf 3288670247) (lf 9150611998930776129622) (lf 3288670247) (lf 3288670247)) (lf 8707854109071898132620) (lf 1974385)) (node (node (lf 927837191354318982) (lf 1035951066443415576) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243495) (lf 720658410730946582) (lf 4228243495) (lf 4228243495)) (lf 52232775720983) (lf 2105585)) (node (node (lf 1677910025) (lf 7822257251347178405932) (lf 1677910025) (lf 1677910025)) (lf 991285) (lf 53332690034767) (lf 3440955)) (node (node (lf 123705863938193) (lf 8486529194683838267446) (lf 123705863938193) (lf 123705863938193)) (lf 15369543813) (lf 108203214782563847118798886) (lf 3359083))) (node (node (node (lf 581639) (lf 954857684640038936) (lf 581639) (lf 581639)) (node (lf 97318121824421) (lf 9150639028225121796196) (lf 97318121824421) (lf 97318121824421)) (lf 14966989007) (lf 1153054011731607728)) (node (node (lf 11879587985) (lf 6863008536317934354460) (lf 11879587985) (lf 11879587985)) (lf 26941055115281) (lf 53332287348821) (lf 3293449)) (node (node (lf 120409073901723) (lf 9150666019036560490540) (lf 120409073901723) (lf 120409073901723)) (lf 4094124077) (lf 14967038111) (lf 3162439)) (node (node (lf 1351717) (lf 8634031091878768312378) (lf 1351717) (lf 1351717)) (lf 127008023044291) (lf 1925227) (lf 3473779))) (node (node (node (lf 352267) (lf 837769590141796376) (lf 352267) (lf 352267)) (node (lf 129204227498147) (lf 7969660047360073564168) (lf 129204227498147) (lf 129204227498147)) (lf 132505178595533) (lf 8121147495)) (node (node (lf 29139004497941) (lf 8634031075386093895708) (lf 29139004497941) (lf 29139004497941)) (lf 1080961229026295952) (lf 136904298930389) (lf 3244315)) (node (node (lf 990878240020267148) (lf 9150611980239078457396) (lf 990878240020267148) (lf 990878240020267148)) (lf 516145) (lf 141302345441489) (lf 3293521)) (node (node (lf 99517145063557) (lf 9150611983537613340730) (lf 99517145063557) (lf 99517145063557)) (lf 118761216049288) (lf 15906726093) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 1116992772206690358) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 9150548947436481200212) (lf 100617059377319) (lf 100617059377319)) (lf 44535388921869) (lf 132507192058063)) (node (node (lf 647199) (lf 1008922871206674456) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 8781316788803793485836) (lf 792728653582860428) (lf 792728653582860428)) (lf 48933972254741) (lf 2105581)) (node (node (lf 84023517546408279848181766) (lf 8412724196293774934056) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 12819292327) (lf 14832853205) (lf 3244331)) (node (node (lf 12819095703) (lf 8486457137089800208438) (lf 12819095703) (lf 12819095703)) (lf 11953940565910645915652) (lf 15839568068) (lf 3514795))) (node (node (node (lf 11074084997) (lf 1035913683047514136) (lf 11074084997) (lf 11074084997)) (node (lf 7046766631) (lf 9150612001129799385178) (lf 7046766631) (lf 7046766631)) (lf 5436465227) (lf 62129454063665)) (node (node (lf 3288473609) (lf 1117019159478976536) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 7969732118148251156512) (lf 11879702695) (lf 11879702695)) (lf 52232641372183) (lf 17248952545)) (node (node (lf 2214797321) (lf 9150422824656682041388) (lf 2214797321) (lf 2214797321)) (lf 991257) (lf 105784551419033653416149022) (lf 3162431)) (node (node (lf 123156108116112) (lf 9150620988537844842550) (lf 123156108116112) (lf 123156108116112)) (lf 8412670172895966150788) (lf 15503769766) (lf 3506539))) (node (node (node (lf 1630343) (lf 819754091852234776) (lf 1630343) (lf 1630343)) (node (lf 792726454291169416) (lf 9150666053121420951658) (lf 792726454291169416) (lf 792726454291169416)) (lf 16040714443) (lf 958547)) (node (node (lf 1204243) (lf 8486322014807327686684) (lf 1204243) (lf 1204243)) (lf 62125695639569) (lf 53332287348761) (lf 3211535)) (node (node (lf 981886983818403986) (lf 9150503893848021368884) (lf 981886983818403986) (lf 981886983818403986)) (lf 499741) (lf 53332690018337) (lf 3293511)) (node (node (lf 55528894341157) (lf 8265105217603160948794) (lf 55528894341157) (lf 55528894341157)) (lf 13356277897) (lf 13355992209000575549482) (lf 3375481))) (node (node (node (lf 81000834017446539126980612) (lf 981884780365135896) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053944579064430763) (lf 972852293282758664) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 16174948557) (lf 7986798647)) (node (node (lf 99516339626131) (lf 8412724189696705167388) (lf 99516339626131) (lf 99516339626131)) (lf 1482899) (lf 52232909840411) (lf 3440925)) (node (node (lf 2214846487) (lf 7527109351664846848054) (lf 2214846487) (lf 2214846487)) (lf 401441) (lf 9445746397716005191840) (lf 3424597)) (node (node (lf 125906229502117) (lf 9150639005135377612858) (lf 125906229502117) (lf 125906229502117)) (lf 99739700883462732043010058) (lf 16175177901) (lf 126452897726475)))) (node (node (node (node (lf 1335431) (lf 1035945568885194763) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 9150611997831264501844) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1495237412451287052) (lf 16040943847)) (node (node (lf 1302673) (lf 1117009263874179096) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 7969714092754625363980) (lf 1433647) (lf 1433647)) (lf 12544308436063486509076) (lf 17248936159)) (node (node (lf 963857191810515078) (lf 6862999537914772619308) (lf 963857191810515078) (lf 963857191810515078)) (lf 450613) (lf 15101305037) (lf 3457325)) (node (node (lf 1318945) (lf 9150548930943806783542) (lf 1318945) (lf 1318945)) (lf 15369543875) (lf 129757741613220) (lf 3457381))) (node (node (node (lf 13221601413) (lf 810740295393411096) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128485) (lf 8486529217773582450784) (lf 57727649128485) (lf 57727649128485)) (lf 5302214727) (lf 1657386792259289136)) (node (node (lf 5436219409) (lf 6641602571436743295004) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 972867686445547556) (lf 12819226795) (lf 12819226795)) (lf 119311441649815) (lf 3252619)) (node (node (lf 1269787) (lf 9150539918246993887276) (lf 1269787) (lf 1269787)) (lf 11585104751533025091626) (lf 15101321431) (lf 3350935)) (node (node (lf 2886000675) (lf 8043699252721969889338) (lf 2886000675) (lf 2886000675)) (lf 12027736546106338197510) (lf 66527500755045) (lf 3285391))) (node (node (node (lf 9740061023700435124228) (lf 963869282075574296) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96768366002312) (lf 720652914447876108) (lf 96768366002312) (lf 96768366002312)) (lf 1712209) (lf 1007715)) (node (node (lf 10403094675) (lf 7896044218846057807900) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 66526426865689) (lf 3326223)) (node (node (lf 10478020867438799962132) (lf 8634031088580233429044) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 4228341815) (lf 1585320401457315872) (lf 3375437)) (node (node (lf 88255274414891845003001860) (lf 8265123232001670463546) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 14564335813) (lf 131407546245291) (lf 3473785))) (node (node (node (lf 112711552835717) (lf 1053942375476805656) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131685) (lf 6051198665889813790732) (lf 26941055131685) (lf 26941055131685)) (lf 16175079633) (lf 8121032793)) (node (node (lf 117108525670533) (lf 8855464061865049227292) (lf 117108525670533) (lf 117108525670533)) (lf 1532067) (lf 12765696388194831515674) (lf 3244321)) (node (node (lf 4228112411) (lf 8264979114614571089974) (lf 4228112411) (lf 4228112411)) (lf 5033730115) (lf 6913040483) (lf 3490135)) (node (node (lf 8412526037914533249156) (lf 9150566957436944203852) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 129206375243971) (lf 8855504637150434525356) (lf 126452897726488))))))
set_option maxRecDepth 524288 in
private def p25519 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e923b1c7cb0ec51e7e3e5879e8f7f1fd43e647af8fea1eba39fc73f0f851eb639f87ac8f231cfc3c847818e7e1e023b8c73f0ee11e3e3c787c08f571e3c3d547058f1e1c123c6c7bf0f191d263f287488e071f9438146958fe61a523f7c7f10d291fa63f486948fcf1f9c34a47ed8fde1a523e9c7ed0d2919963e986648fa31f4433247cf8f9e19923e6c7cd0cc92e660268b98965b036c0258b2c96d301545b44b538d1e2d4a034c05100d12b4e02a8ad2843b015410e422580aa0892110c0550441087e02a821e84470154111411d80a60472091c0530245049602981248243014c090411f80a6047a565c05515952f162fe8bc38a3e2f06358869c977f0b1c5ae4b2580a62c9238fc7cb0e3d2ef6029818b02392eee2fe829896d717f4214473b82fe013418a8b6a8a6b14d408c86e70e7a0d8229ac5350e760d825dcc56903650f4602b83d096e708c45b9473d8f1e1cf25b9c0b716e52c5e189870e8e170abc0bf833d162e0d8438587d50e712b8601b8ae0976f11dc21446eb8fc61baa5dac55713592ece0c580ae976300941db4baf838607f236dc2b705dd026e36d809a975b034c5d5c44d015d2ea60698ba7889e02ba5d0c45b015d1b8e23f857c8db3032c05746d58092026c02486d50db21f8c3ea86c70dc6016c5d08110974b18d42344ba388fe19425d0c227061a08725cfc74f0d8d2e7606380889737031c0414b27964e026a5ccc2a9162d2e5e0698b948eb71f943ad4b95856a02ba5c9c04901361b543f186c700be001458c4b9185ca02ba59cc09b1672044a5c7c055056e02ba5c5c17f00da2e2a01ec03d01152e3618a870e9717036c18a8b5488f311e40574077805601da5bcc0b7087e2de25a4c43700922d225c4c049077d2e1e04d86d50fc61da42344b85858209ea36fc6df01352e0e01f808297030124094811296ff0e142084b7d8ba20fea5bdc55915c52de612586bf80921afa5bbc6d50135018e024806296eb026c36a87e30d8e017a58ccb1904152dce097870e8e771cec04d4b71809208ac016805a96232c440314b6f825202d411882a30e1d0176024805c96830124017805c966715642354b23813e02a4306862f05dd1c3e0248b330f1e1c3c104800f000a2c8a599c0490d9e1b9c5a04b279666083a39dc6db0d7b1efc39d4015802a026c59386bc8e331e3c38c4b6d80a6066425e811e8e971f543a547598e7e1d6236bc6d701352b8e04d846b15c61b52369c6cb0da52dae06d811084cf0cf41334b53891a14b427d4b0d80aa2c324afc06f04cd23be15b82e8919703141498b52913b072415e827a907320e4434895f01e2232a41cc83901de03cc4774839913a03d441c4b69856e08725b3c6950fb21fac3f44b65879a132a362c6c50ef12c3615b8b0c8f0b1fac3c24b6396761c5a3edc7dd0fb51b7636e809a8eeb1fac3ba4b6181be05625afc48b15b901a6064806896bb114405746c181821b02389c7e30e252d6e0df85ad04212d663ea870a96af1bfc365c7d50d952d56025809b16720462396c7f50e591c96068857103691c5638a872505b12c4e58982d895bb199434a8add0f992c763328b1d0f312d4e01e808296a3078412c4b4b80de01340df8b4b04d21c2459bc7e50e292cce59b870a8e0f01345a546c18066020a35dc7070e1e1aec36086c70eae2cca3a9c6d901351afe04d86d50db21aec35f86c70ea62cce599805e969f1f543a94b4d8e1e1e3c3ab4b4b837e082a5a4c381077d2d1e1c084b707892d160978b2e9687012c05b8247025e026c36a86d90d761afc36386e31683016c00181108e4b1f943924b3f889602ba59ecb3901352cd659a809a96771f543714b398dc62cde3ea86d8966b1b6c57781108e531b043944b33800e0efa370c7e30dc12cc6025802d016a04a4597c05b1623026c58886c68de31efc3784b1f963e1c1a596c17d02212cae3f187069653014403446ed8fca1bb23a7c7e30e9d2c9e3f286d6964b037408e46e58dca1efc3864b238222016c590c6e1163f1f8c3634b1d8fea1f3258dc6c10e1d1ec63f587b096331c3c04d86c10db92c5e0df8208962b038c0ac4b1381361c8c588c7e30da92c3e02a82c3161b070c10e47c98c761b0e36187c89617117c2144b098d5e18543534b07874a148c25046c58d8a1f82582c14102bd2c0634a856116021fa2581c1c7004d2c063f5879295ff117c32346f78dee1dde3ee87768f071e0c3fa86f495fb1fd43c14afb819e0ba23b9c7730efb1fd43be4af98cf2135c08784b895ef0afc1394747857a09d235cc393002a1d1c3f186b895eb17bc28c840108511a16356868495c30144065825500d1282e1c38ae0940f114c1c38410940b281450385bd0b862832503ca110b7e282a502ca09140e17045024af385b21c1c3f187228e6f1f8c39b4af18eaa2bbe3df86e4814f029c01345938cd2164c576c6950f3a1f743f64aeb88aa1042574c45d015d2b9e0c785508f171f8c3c5468b81ba041a0dbc51f086506ce0db809f036513c6278868a95cb1d3c571c7e30ed12b86229840895bf149c34e4add8fea1f9a56dc1c904e52b663ec879b8fd61e6a56bc6950e3e1f2c3f74ad58d1e0fcc27f4ad38b622b2a568c471090202ba567c2d30c7d2b36348835f06960cfa565c1c9057a0892564c68f0a5a123427c4ac785a60a1a340c6670d01) (q (ReplayFast.packedGroup 6 0x208c4058501189e315c40d86f91046202c34e44ef8df2208c280880b09fa15cc2778801066e20aa27ecc4f0df2208c28086a50c361874354880b0fee121405781930a1a13f441041ad835e06b40574c57989e1be4411850110161a7427e85f710422024286834f06b620640a58806903701b4038806b0bea30e440d87b90f6e1bf43b2841d02c2117c0cf8578903f0b4c144450180da01c4295853d0a7e208440f848d0a013156163862c989f1be4411880b09fa208429e85dd8a161be4411853d0bb931262fd8c4e8bbb1aa435282c708ae18b42ee869c89fb1be4411880b00da01c461a84fd09fe2074295848d103e2d9e27284c30ae60f4c250480b80da01c428a851d104230d440e46f58e5a1bd23b3c2710bc91be63b3869d16ce01b403886f90f6e1e246248821186a2074292880a9893146c405c357100d1be65b386f9104e1d9c626882506aa0d4c404880b03ee16625b3c6f9104e1a34036807100de312462a86950fde1f9c37e87890f5e176c33184ff1042146c5b34c5580da01c4037866b0caa195c40e85db0a2e1edc410878909fd312e1a1881898931d9c34e46f98ece1be434e4b67987e201a57fcb670d011be63b3806d00e201ac37c88070a4a146c2938c4b103a208440d8829186a184c3c3876315fe107237cc06d00e20d5c61f86f90dea1bf43b18afd1892208434784ff0cae1a52624c76700e201ac28c881b18921074414845f0c26191a625c06d00e2149428d8527103a208440d8c3518921d8c3c347678ece20a461c85f30bd617dc3d78825104e19a43468c4f0fcd1d9e62587671892206c2f785f9104e31344124c4980e201ac620476780e201bc3b18767104a17ec2f68809104e1a342ed865518911d9e3b387210eca01ac0378669189a209c2f8880918a21fbc145869103ae2064629c2f3101531462f88c4f86aa2022626c07100de30da625c07100d61edc3da8765188617f42f785f91012209c412868d0cd231261aa87ec988f04041854c458fb61eca621c81b1883118c20e4c3f80da01ac1ab8c3d834e058261dc44f090a02ba2ecc07100de180430985d8987301c403785f30bd620944138c378b02176a2ecc5d9104d30d624584fe986701343ab8b4f16361d4c005820a9863146428847cf8b5e1e943e74c2f867a0d82616c38118570efc614cb9f00bd309e0c780d1174d1f8e02584b70fc62bc408c4c25805e02dc125805e984714840b84c21805e0efc5cf805c983f00cc0424c1d85761914228862c9837038c5de4c198322038c0a84c178bfa10c260ac6310b4a182a2bdc311022115d62bd86990ae9304e07382f302a130460c183150221059606f818902ca0542607c67f0b9530362f685e682ab142c0aa471584fe06f438a4c078d62301a38bc2a9037e0cf418a8716981712bc08c4c098a4a1a72603c4e90a7e15ca602c7590779300e58f820a8e770c5439d86e504113006598820a97ff1e3429c4bfd846a2e625fdc02d00c12fe65b1826a8e2f1c5c1354bf78c361a925fac1bb16e22c7c1044bf380a6065c0574bf18d6214fc3544bef833204725f6c5ef0bcd2ece0298bb297d713d40a24be983360db25f3c33d02fe050a5f2c2b903362ea2574c19b15d12f8e070810697c3139c5834bdf86fa0ef25eec4a9023d2f6e01b8068977f065c0298bbe97b3082c5ebc013077d2f56186820e96af0a8c2d386330c152ba61638ae883572d5c0d54bd386262cb25e8c55b035507f60e381fc95e70a8c2d3863315e6082a1cbc20b0e121c443a487590f5a0e5c1e084d10b912f3e25b8118979b1cd43324bcb861a0db25e4c38307a12f1e25485a107a12d360e382008e2f2d3438b4bad86da0b1c3524b8b8b562e261be83be964b065c59247438e861a525c0c2c717412df623b86508e2b0a8438a826896f31b845964b7786720db25b7c05b16422cb2343c6ad0d0d2d6e358853f0d4915ae2b581b4969b2d645cc4b4b82522cb25a3c20916361b3c02f4b33841e2cc65a683be964f1b2c02f46d580aa1b5229ac1870a692c8e2248b229633013458c4ac7809a2c9a3fac07116f11aee02786ba8fe705dc598470b809a1c2a133c06f04cd1fc621d8b328fd701c45be453b889214ea3f4c2af17151f960278b5a8fc711045a347dd80ae2eb23eac17717011f360bb8b6e8f9710e45c4407780d601da3e1c2a91695017e024805e80b7012402d4061809201822ecc68d0bb1176e34685da8baf1a342eb45d58d1a1752280c68f0a0113f634784fc89f31a3c27c45918cd216420a1c06d02850826026820884d301bc134414580da05121e0c04f07810efe02783be87f301c41fc43bd809e0ef21e2c04f07890f0e02783c2841b01341064211809a0842105c04d0415083e026820e8233012c08c41138096044a08ac04b0229045e02581168223012c08843f780e20fda24fc66b093d1276335849c893719ac24d426b80de09aa1fdc07107f50cfe348833e89ff1a3c27f44fb8d1e13ea1a1c69106850d063488340893319ac24c47c186aa2b1a2c6c6690b19163e334858e8f3b1f743ce47bb8fd61fa23b0c7eb0ec11ea63ea87a88f2f1f8c5bb47458fc61eea3a1c7450e851cd63a287348e431d1439046fd8e8a1bf23cac7970f291e263cb87888eff1e5c3bf47798f2e1de23b2c7970ec91bee3cb86fa8f6b1f2c3da47a58f96) (ReplayFast.packedGroup 6 0x1a9268dc5ad0d75346633184fe9a2f01b403783429a2b139c2504d13856e088a110c1c3044134462f685989a1f04a466a4d0d96420172586c24f1619342e1be83c09857115c16085e10c591aee61586ba845306ec114820885af06fc16b4d098a8a1432683c6b10d5120a61a5882893d7170c2e089ea94df0cdc1978858826b0e3c62c4127826a29cc0938a6e9a0b14742514d0381a6033c2ba4d01818a0a4c1764cff94420e3c5064cfd8ab611aa67dc099012e0824372811699f306ec1578208983f030460f468b806a1a2a67bc195021533d62f08c6a8e8f07243a343958062162c1ca4cf38bde0ffc2f14cf185d217dc1774cef8a421adc5b84ced83860892571c2a5017e18dc5714ceb89a6135c26c8a1c964f16b45934ce98a4e05c2626c523094d15be62685628acf159c27a855082a714240a9456d8ada15bc34e4ce7861a299a672c18519c712dc0894ce18a4a128a66fc3150f9933761328acc99b706fc58c470785521c1a5fac22b17e92dc62fb869c835706ac5b84cd98f7e1f5a66bc57f0b1933561578b8c99a705dc53c4cd18dc20442667c4010bc533362fe8081086531b60be8c6c9857004c0028c2a999717cc2cb4c2189121262552c37d184129c60998a70826b04dc09a812f1549332610886e50231331e02b80550c2a16e2662c5fb03ee1672190c05700aa16da0efc1bb0ea21d5c3818b1b0f56077c10683210b91330e1298b2900320872660c5e10b6532fe1518b18962f04bc58b46bb8d76082a65ec2f904f532ee0dd8b278562082a3aecb270ed90fde21b841507ee0e4c3a5875c97ef1abc5fb4cb9907a0cbc4174cb78c4216ca64ac38508111f0e27b81448e37061c15983608c9f05f406d81188c97142450542d78552084216ac64b0d2e193a168c18302310b3e03885d1037e0b3c58c820b0f861c4416a873f0c150b3e16782690e362cdc39f86d705ae182a167c2d1059e3254305491186660cb44884c5389d215cc6298ad091030cdc4404b6182da2d846114b678a7e1ac45b34cab835a32aa65ac7ed0f6a17523c3c7b50f0d32ce02980ae8f0721f42df887a82c31e0c0b04ca180ea0d6c6504cb18c2a1a92657c66f0d0132b62c0858c995714842bc4ca9831a312a24ac663092a1642653c401086120762c0881d0ba9329630185830ba9328e1cf83af004d32860b186f7093900fe01f808a993f03a41854c039806017a64ec52b0ac1326e2bf866915b91a0e626855e89d713ac34147d18fa232663bc849895930fcc5644c978a3a13942514c958f1e1b72649c5810b1d32461f984f8991f122c24d4c8d8912134c24d4c8b8b0209941f985da99131fb436186388e631ed439847c98f921fb2643c7ed0f3e1632642c7b50bad30b621f8c2c9907099427ec4fd0bad0cfe348834f067d3206348833e8da71cd41a040778a7e15da015c02b00ba1b4c03b46c58d8a126a2b2c5650fa531fe404849898fb184c3264c7b8cce1a043ec879b0f76197c2c74c79857a072410f4c779642044263ac2b70386093c10f433f84ca1f9c396833e98e701bc15086dc98e3034c2434c6f8b5a0f0a636c0db167131ae20584110a321432634c2af030e1d4a098c131022d319e2aa853898cb064c1a4815098c7033c630c18d015d317e067818f015d317615a828f038a09ca62dc3c7004d314e0298c5298b316042c84417882e10545444c57952204c453c4c5380ae1322628c0d101862a3a614c43918520f0a38ac5d10e29313e2d88224989b1e543f74c4b857e02ba624ca071416310e2f785e481b3036406d8a7a9673012c59c4c3f8d621a9261cc2a1037a09fc1344c35888e16941df4b918322038c0924b3d82ee2cf408b4a6783260d2415f836c91bb0d2457b4295852a20ae062808690530d5c46e48278afe163a412c489099e126a411c51d0941042e06f81508213042c00b8108904317ac34e481d8b1a1ece3ce87b2903317cc32848158fda1b0c31f480b818e021a404c7790fdd201e28b84a28fef073c18547638eea1e6c2c6866309311cce0f8830a8dc71adc371472f8fda1ed42ed471f89da12821d8c3b10b391be6295850c8bbb1ddc39745d98a321004285414b8a36052c28645658eee126a277c6fd0d290a263a4876a80d701ac1a5881906a6314a035c2890d5e20a4358882300e201ac27787310ec6310c14486b1104613bc39986fb187e201c39686ad1056199c3f3806d00e21a3c348868d1042206441384010296299a277c2890d5a20ac19384ef102913f63d787e689df01b403782f918950a2637c88230512208428a853d09de1e1c3da84fd1872177227ec6f910460a2441085150d390a262ec869d051213bc3c387b509fa20946268c51104d13f662482898bb20a2441484ef0f0e1ed42b28827189a209434e85fb09fa20222ecc68f09de1e2437c88230a421474403881d0cd60d5c3f74565851220a434e84fd0be2202227ec4ef0f0e1c7c035806f103d0a2627e82888a030b745c842898a020a2427787870f6a30e434e42898df2208c2a0854309de1e1c3da8c390e3e1fdc035806f0a421594403864d05920d5c35382b9015e0b9414488088a031a9427ec4ef0f0e1ed42ec44ef80da01c4277881d186a208427e8807189e1be4411850110161fdc286814710371a9430e861b015e06b424285789003187405744fd8df2))) (q (ReplayFast.packedGroup 6 0x9a713c11300121e5a134c5d104d134c63368d309c4b12dc6364e239b961442710c1470a19175e3d785d69c3f255413289729c3b03dc0134e1b8746244270cc2fb05fa009a708c2c5043d0b3e15882ce922b0b14112491185ee0bd401340f98a4a009c07c84a29093279456689a486573844488832a907f244419a883e86670ccc191832510910cce44183331229210619b8327066a210270bc0a3015606d260bc527182d2d8628d850a946b06b4057807916c124ee51288bb09a628d2428c93b09a2137c428493b927613644274e15927e250426988549c27131c5f784c29a5319ec19b8d289c2324444364d7b8b02175261dc3f313f90d9e6588b091af60d9c61d4d7b99621854584854105aa0d9c6bd4e0f864e383619b887e9bb314fc6584dd1865a25826a9cdd10fcd2c7658e8c4e90371ac4290881a95ab122c2468a16945316f4301828092a322b426c8a288f0f1e1c56a48a389aa138445148579bb2354a18fc95105f21a1418f82f905e6215a4a8c2f90d0a0c7c4a84e0b8c6e2c4a4a8c2f905e61a144a84dad8d1a36b2704c32d11652ede2fa83a5176d381e10a85b69c0b0cdc4254d9d863e25424b5cd9d12d5380e27384a29c03078c0f780269bff086c1e485b69be70c9c6f94d718bea35c26fec5f5086537ee4d98325116935763578615196219245f286468f63153435242818cd20a043dd87e71aba1f143d7863b04fe37aa141c32511710a0614087c50f361ec464982831bd537e605f8635054e2c4a6fbc3271bdd37c66f889989ad719a43468d6a9beb0b9c24182d49143137c26888a09be70cdc43b4adf8bea2b7a6f8c327064a227a6f7c33710e537b61e685b892431e7462747b386aa2482142c4630add0a062c0863b05020a143d98deb8b02175a642c68d15da32b23d1c7210f4511e63f68581190911b623684789bd31e1c2ea4ba180ae2e826f3c49d0cae32b26b5cd6b0fa536ee1c78dba9bcb19e456e4de3871e36323cccafd0f3137863348d5c897314ac25c4b0b87e22c2a6efc3550fa537761e383889aff19ac23184dd1afd376e169863d0f8a0d543dd4dd988aa10326ebc1f10b353756225840c9ba70b4c3e44dd195fa13ea57cc48d0a5a2be26e7c7ab0b913736169863a875f0ebc2cd4dcb88aa102a6e4c3cd0b65371e2f985989b8b0f342db4dc382d605bc06180869b83197463f4dbf8a8a052a6a3c35306aa248a66cc6670cde160c66c8d469b7b19cc337899686570cac4244d29863e34a26ddc48918fd36e62c186030bad2546436832512a136de19b886286030c0443184d912c50c0627084d510bd0bfe17f8301004d354e503840d1aa6132a18fc32f063e0cb44414db58d1e1a3451d4db38d0a22ca6d8c1f30b3536be34b86a69b5b1f9c57e8ad49b570e142054d158a4a34526d4c21b0b6935162fc8d449b4f04fc27f4da580e605ba6c6c68f1b19107623180750839368e21986c107d51ab635686a49b4304742654d9f8be6167a6cec32d1155366e01d80c50105215e193833710ad366619b88669aff0d546bf4ad995b21a0257fc66715fd30f603a8c3c9b2f07942cc41e783ce16626cac517008a010602084a6993332643d04d93891612245134d918d5e191a45fc35706aa22fa2c3c58715b9363e1c78c7e9b1b122c63f4d8b871e1d8a6c4c07502c5361e26d89a69b0b180416a4d83896e2a4a661c0cb198536063d587569acf359c3d0414f829e14326bfc1a90add35f605481b098ff19ac63f4d7b85ce02ba6bcc07302c535de23d85789aeb0b9c16f80ae9ae7069c0d188629ae311dc3234d6f89a2136c5144d6d8c0216ca6b5c79d026935a622b80ae9acf1de424f4d6584c2307c14e4d639946165a6b0c44b08152026404849e98430e3c6104d5f870e114c2054d5d8d1a16046adcaed0b1d32d63468581196935660d381a3115931166528c451a8d355e3ce8c589aab0cb445a416582ca15da6a9c0ab0239354619389b09a9f0cb445c4d4d88be33326a5c21b0b7135260da816c90d30cdc43448c586a6231268cc45f0c711cbe24e86578ef21e8232ac72f0caa195c2ed878709fd1cbe3f3872f15fa34626a3c5c1195d35161d385969a8707b42cc4d418b8618ea69fc4ef02c534f62bf85bd190d34ee0f6859e9a731ec43e286389a6f0abc58b4b87817e2e1a69ac6b70af11d0e3a18378979b160c5e64d338a321a72698c6670cd62582697c189015d2cf60258b3c8e5f1a343974d2d834e15ba3d9c7b30b1d34ae3ec86809a4f19a4693482f835220ba44ac4d51129057e0d3815e9a5321b419388569a4f1a342c0872e92a71a443468952918b0d5c1a588c49a4b136c26e886c96c314845b04d23817233f267ac45719e92c5e11a8b1687ef0dfc1fb4c69809a31a2633c43b18cd30a605c8c288fc706143f14c2f855630ba60ac44718291cee157873a95e708cc5794b7385462dca582c3511609330e15b8cc28f8706043e14911866e2442653c519194d302e0c28c0a98df111c6374c638572318a03bc6b100ed15ee0c1857a97471adc5d14b7d8bea2df2133c2ab04cd1fc605e87f09a43110c3f5453b830e14ea3f2c2ad0fc91c7e28e871e82a706540a94ccd8a4e3332627c5bd104d1ad61628c4e89e31ad42784d17869a345a275c6b509d532c63578cb095b70af456d4d1f88160e142534d1d8d2e) (q (ReplayFast.packedGroup 6 0x2ebe11e8a7e834309240d0472386e62a1a0d0c5a5054e18d421c81a11df60efa0d0c635054e169421c81a11df60f0a0d0c635054e169421c81a10a671ef430641a186fa2a240098007001a18d415380bf0e460b641aa827d0b4a10e40278a5914b61b2c5ac87a900be082c2e385cb14da2a042c28039175e29fc13f8a830e8e173c60a873f0e8a1b7c3b4846b034214cc26a8682975f09445d747238b4a0a9c31a84390e461d143064f158eae1b3c61a800700bd3c4e1bb8a7c9e2308dc54a4f0f8c6218cc5478a8505721f72786c31b15963b1c44e407980f205c2785c2e70ca2033413049e38d1a278a739c06507dd106e20d832d066e255a50dc4df09c2286a556c5f705c63b9a53ace73044529c65388a75025e2ab2538c13d14e12d8e1338b630c9d39ce6768260909f213c7394e218a3638824f1c68f0d22278a554c5bf15fd216e29384288837224c197885a8833106c5548419151d106e20d841515193c263578ebe9e0f0cf4135475d81721d7473e4f058252045a781c45b1c9216c401283d099ff33fc5264f0182ee12c408b4cfd887233f2059c54117ed00ae059802a9dff105473e85d11dfb1dac3ad83f89df71d5c3c7860c9cfb105473e4ef9856208e45c94d2d95de23b63668060919311243f948bd86ae34b241bc011077903ce41b88ed01e62322416c82d0352068c45e482d9086069c416450381ce0542213c4270a0632522cfc1a716090e9e1d3859e99030d2c1af8c809def118c2b14e1b8912386a77ac48909a2126a779c48b01e2126a6f4c52117811d0e1a587429ae31abc6b84cb587e637a427c45d78cd232d2143c28704ca175c38e4ef18436097a777c72d15993bb653f858b15113bae5a783be9d2f008c6188e970a152b6656c8cac9dd30a6c06280849dcf07a414c47c98cce17043e44ee58d36191a3d1c28d0f461642432c337065e2192573c50915cd3b8e1718b7c990f15fc6434ee18a9a2fda76fc8f101e6233276ec11d0042089276dc2190b6d3b660e78d6a9daf0b7c30e86489dab317c3234ed389061942768c5f10bc939c63018e7119493b36170829c9bd70b246f54db39d9a36ca767c0e1004d3b36762832705e221e267bcc3119ee142a143c34f050d3b2e3b18d2a9d9315142854ec78c3e16ca762c32f10c53b0e01d808a83db07b4760c5fb0b31317e22e8c5e9d7f153c3544ebd8c3e16d275dc69b02d923f62e188fc8183149425040338066030275ccc970a3a139475bc043094132462468c908b3f17e42cf4eb58a4a129a759c30f1d593ac641e832710613abe51888b709a62882756c2af041d3aae1fe8388966716ac1578b329c0f381c73a80269a37111c68d4ea984360962753c57301a215da752c5c319092cc65448a811516111c0dd837d16613a6e0168e9a9d47092c0314a73825604dc09d8a729d4307341394e9f83260d240aa4c9588aa325274ec1cd15ed3a6e11e805a9d3313b46824dab889636aa74bc19502a11c5e0cc812283ff2a1c53c8a7b15021c5c54141fb806e07fc0fd85fb0b2d3a5647c81a9106d2f4605e8bd0977b2ef400b80689d27072415e821c9d23399c01b80a116511b6e06586da9c5f038c7174e8f88a60e1c1e84e8d8b4e32ec38887ad0b8d077e2d581df077d3a2e61983bf1d1300340098b189d0f17b42f24e858a2a14f42864e8381ba0482740c2c5044539fe0cb81228abf14b42af4bb1808a2ec41004e7d886e11a273dc045040139e630c836c9cef0f6c12f4e75879e16da63dc5c3127b19a463d865b0cb2356a429ce2b0995213e49e885309b6213a739c93f128e137442a493d89c2137c49e4e1590a23852738c4150c7139be203850a9cdb0d443dd4deb8b021e7c3da8deb0b1d34e669c85d49cd701147144b618a8a2d8223cc66908f12e9605f8ba496eb01245ba4e6983f60bcc57b4e6784a2070c10e4e65882a0e525fec31317f9398e2228bde974f0334028819b174d398615e80ae9cbf10fc1c083bc82a7038c0a94e5d82fa044a5e7c185179d031e063844b084a021400d84089a8717c46a14e5b8c26192272cc6130bc9395e28b850c9cab02dc02f4e538d9a0172728c1a70ac1393e0a08b528d8b1b143404e4d8d5e1a9a6f5cdeb039e098c14c47678be21d9a725c45f07d532f616081cd197939262d88e109c8f0bc40ff415f86ae057a617c17f185d2dce1898b72982f020460b4bb78a462eda45fc353117d34ee2fd8d3a876317e41d84ca78bde329a719c51b1c65079e2fd81e696cf145c2504b358a3a2d9a29ac04b0a692c8e1598b2283bf090c0ef442d80962cd20d5c0b5035510ae216869b08552cc62d68b31164d31b60368c6c9c8b19a43dd4e438cd60d2c4044e398d62145471c4e4183461bda71dc87f09e238ea71fc62b0d4d38f60688b5c86f30d5416983789003186c4004e3b866e26e237bc48b01e2126c37b8b0498bf0aec62f4e398a7a15e271bc1a70abd386e63f838b0b2d36c617e82fb064237fc6518db11c31186616f861905a9030606080869b3b34a46ce43b5876a386a41fc18902b10b7614d829d05ba09ea195c32b065e20fa71ac33f146507e60fc8910850f0994143491f8696247a719c1490a190ba605682e89c630ad41394e2f8322047a174c0a305d138b60e282789c570644071811c9877064c0ac4a27944e30ec5194e29870a) (ReplayFast.packedGroup 6 0x17161bb8a84872b2ba46c1423b8386094410f411584760452198c4451bf22a4a08ac331150204cc08a8395053e026415082a5054e2a0c5438a970392397c1e18a8d0b42178411283651139045602a87550eb22bbc3688f01022a045c53e8003011a060c0c2805b150e2a4c53682c301922e9c5748a9507762a3a1cac331150204cc1ca8a6d016e3a6c36386e1022a045c008809707790e560998395087202fc1de800d167a29f40348a94872b2a3c1ca8447088a2a5c54982c51bf2109e1b78a86872b2f7c1f08a88866304cc1518313037608a467d870d0e222bbc3ac883702290a261be84390776077c2c58a85017e18dc19885ab15020b141ca83bd084e115c5468e7d05123992213c0c900a22ecc0578a79031e360a1cac58b00620df43a887491cca0e5454684130eb21b443ab87ab0a0e29b41dd81df08ae2a1431b84270b8d141e05c805e884f169454b85ab15020b1402a87590da22d3c21c804f017e30942838a6d019202bc0b9818d0ea60a9454343319e460efa0efc3bb00d22a441f18a8906fa032421c8ae114fe3bb4018824303be2a041298cc316520bc400c8e110b42166c1df890f108a1d5c1988dce877701a454883e315120df454b81a10c622a14570842714fd01a603483ba884f090c79243bb8772133422f83e680d303240288439009e00e42e2800d00260e0454684271e52115c03485ab07762a041628bb3015e29e40b9818f031a2a4c543855515c62a1479786e90cfe04cc3c084e280d303240288439078612a425884ad14f22a4c0c580691c5e32cc62f8ae9044e29ec1628a85150e05fc54080bf197d109e01c85c507022a34266843907722a5c0d085a5150a19fc79683c3095212b45498069084e1a2412984a30b723aba796c6310b4a03243ab87ab181e089c59445c59e5a2a5c0d085a5186a18c454287570f56303c33f8227046e090c2e28a8114fe161458681c31c8d3cb606484391e520efc1de85ab096212b45408a7915260b140c5845d19653ca6064805108721d543ab8b4f15de2c6c3b68f2d1e5e2a147948f2a9e5f032402882bb18be318c0578bb315262a1c0c48a7901b20c445e74f2d969e1db43ab8b1b0eaa1e34064843908ba2a4c25685551e562a145708b2914fe089c1298a810b5606ec105809518cd3cae05f863708d53ca62aa8a93031e02bc14f82c1058a2a0c54081bf0b5608cc1054f2795220f8c54445078b4201b453d8071151a01bc54181a10b562a5c54084570bc230ac20687470d5e141c5b84f258b4a3bb461a8f239b02171a790c24d00c13c7e0958b2c9e3b0e041bf8a8b07ae2a2278dc4530b71336e0378cda9e2f2a543198f190b5a111c1f28a910cfe172c3d3874f16563c5a78cc233152914ce1178635056216b422385330b5a111c5a78b591e2f0efc0098b269df702fc15882311a353be65448dab884236aa13bc0bb02f609da6fcc439174e2a3a282c50515061c1c388873f0c16173c2e88a8d0a12281a282c4590336014415f8c4b0692032453e817714f22c5460c850500f23a82356c08d0b4e08cc38387110e7e2d5c2e785d1151a1ab45034ba5951e2c661ed8a8a8e4f18cc2d38233054601340dc800b002600140df8a83057e09d413d827d06920b6453d8727169e1b2c61a805f151629b45d28a930892060458c4ba580ae0afc22c819b174e312c54780c9087a37e40ba8a7c96af2d5c223843d08922a2c5478a9300ae2e940df8a83057e309c7894ba58c66169c11982a304162e9438887ad0b962cac3638af3866e3a8a13bc6330b4e08cc1518b1900de01b40058a8314f62bcc1058349057e09f438882770e7e173c3054b198546013458c8b13037206fc13e8a83068a2bda756c5a70c563be2356c23302e6025c356845f1d5a314453e817502f63bea756c45300ae18cc2d382330546312c54187070e222cac39f86c70c16173c6af8421151230945d2c3db14d91ab631985a7012e05cc1518a8f03422a2c02b8453070e3ab478b8a870d5a312c54187070e221dc439f8ba50c16104c2e7840a9e2f061c0bf8efb9526142453d4ead870e114c3198a0b0822104c2e7846916ae1e3c3b746ad951e0684545838700ae0b240b986ad14f605f40c08a791526130408f8123002e3862356c60104061424549818502f629e453e80c91c56097c17886ad0655300e54785a1054618ac02c82c9172610e421e843b15162a5c54980570c2229f406a8ae9150e337c53c81991df518ae000800b180518462d0818f08b2015c2d88a81152a0a8c119862b184e02bc54780c914da2c7c3088a8c963f01c421b8b928c232a540648a6d0b622a0411985a1031e1a8c5438efb14f2184418a8a891d5a2c7c6124efb87920f3411985a100ae048c1868ead16561b1c02f80291c312dce5b98a789b97060c53c84c11c5d188e0318a6c8c230e0c2d88a81152a015c62f8a85046629e43088dcb0c96173c2f086a303fd18462d88a8100ae2a5462f8a850546104c2108a8f017e18dc3518a870306015c62f8a85152a16c4540823307aa0e140c78455150e184453d85090c96104477d8623171a02bc0648a6c8c232a1c02b8c5f150a2a542d88a8104660f541c2818f1e2e130477d81231b9618442f08a8305f20cf44e14f17971a0f5c5364efb80ae0e141d483cd1c32048a5c6ca7918ae2e3260ac1a11529)))) (q (q (ReplayFast.packedGroup 6 0xac41cb82270db60eec5488bbd04aa2a1433f85cb0f4e2cac3a28eb3041608bc54387270b9e2d5a1ddca9507ca0f7454783bb15151b6e5448a951502169c1cb8227019218c43198a8f150a095453f8eed19761c443ac87ad0db62a446008a9307b61124545837d1b051b6e33f85c8872f2a0454a80c90db62a5c1cb8a8515c22ca453f8039045a3bb474686311662302e1ed8a8e872f0e5c5458a950c6608cc5ed83d7177b29fc7768e8c8db72a0436d8a85072e2a2c22d8b638192014460580af058e109a1cbca9504662bec5488069151e0f84544837d0b560a8c0648b2917b600a453f8eed03760e5a57dca9507ca2f6c54783dd14fe0a2454546db952a1b6c1f28a8f07ba077c54546db95021b6c1868a9100a22a5462f8a93057603241778afb0c8a09f454781df1516116c1148c630db22ecc5418a87031229e40df8a7b095e2d8a36dca9100a22a5462f8a93057603245de8a79095e0bbc57d864504fa2a3c0ef8a8b08b608a463186d915062a1c0c481bf062a2d8c53d45cd8db6032459482c3031a0324028822704a2094c53f8a85152a17340578a8b185211445478289851201a47934c2980a22a5c1dd85a50c662a3c61383e508962a4c5488a8d0cfe12b472f8d810b951b6e161818d00a200dc01c8a7f15121b6c1138253150a2a542e68a8b06fa0a2454787a99c7a2a5c3198f248db72a541618019043a0c6c53c830d043e168402880c9031a02bc21a8039151200dc53f85cd04862a2c144837d151e0efc613875507ca2a4c5778a91030a33222e6c0510192063416180af089a2a3c22d8a970c62116454984350db62a1412480bf185219fc2aa846b0eda1ea42e68c0f0b4208ec1eb8eec8db70144064818d058602bc22d844d04a633c46c886da9ea30f645474cc9896204cc08b4c0b831a109a114c45b0192014465482c1150e02bc5d982af031e062453c8a93062a036460586e7163608a453f8cc91e9f0dbc5424cc984aa0a3c57d4c0b981630a61ee8a90970316ac2d38a8b17022a5a117c0bb14fa08bc05f8a8f011e02c40288707041e2a0c1878313150e29e46548bbf089a2a5c78b8a8a97230dcc53e400b8306012c18a800b0ea62d545ac800f0421002e004800b19912e1e14f82b705722a0454381bf062a1b9610886e50c9d1cae31a8b86859f110c167442182ee05e4115ca7906362a1a0eec06f0b622a2c0278a950162028c04f80a103ba29b406680c90db22a3c53e8a85087218dc150827f047e2c4c16c817b0e562a4c3b880e319fa2a420eec1bd039e16c45458a950b4202c4051802d048a017c61686c70d921b3c546871304561c0c3948a85054209fc61c81dd05b2173c7768637070a2a3c210840a8457034c547822b087210f454585b1152d08ae0678a7d01a62a3c058809f005a1684037822b151630a42548b9105560ab45438a97024629e47a6c4b71a471a8c54941238636048a5c8c0490fe61e5c53c817502f229ec543831b172108ae0678a7d01a62a3c01685070b42073c36386cf0da22cac3d5877104562a042d88a97152a091431885c71a463bb47a4c3d5152108ae0de82a90456082a5a3c0cb14da00b40698a8f0162027c04c8437087210ec21e8a8d15162a4c54b84c11d1e048c2d8830d04822d1c5404f47819629b401680cf14fa034c54780b1014205dc0948f4715023d2421b843903962a34545821f044a3a3c113830d0952016c5908f049e9302c40658a6d019e29f47a38a8100de02847a4821f044a089c3f982ab1e970c5c5434f498162032c53680cf14fa3d1c0e58a809e8f05dc1548b1696ef04a408e8a7892bf0a8413f8b7712bd3d162d28a94967b12a425b8b3c983706140c0817b14f229ec60d8a7c9e871d3c3708f43061a0c6c53c812f022d3d0e5698acb151616841e14f41861a0c6c3278a78908f2a5431b82c908be067c06a806707ba2a442ad813b0492211a79fc4c115252dee21d8b7a9e7b02c45478c51019a0f6453e8a6d15222a5409c8ea29e7710f45474f39962e2a0279bc0cb150a3cdc1248a949e6f032453e80cd151e032c542806707ba2a545488637025a156c423c84710861adc328869b0dc53cd62e7827a9e67004400981130dca082a798c7550eae2bbc58d8113001e082a713c76d0ed22cec71346d980a21b6278fc30d06363c7c53c4f2f86ca308e1b88a8682a7308c0a94b9f849a0efc5cf80629e5b01bc15587529e53024404b8439086e10ec21e8a8b151a2a4c54b8e8f18be18445424b9785460aa45428b9715053c8e2228447152637e63518a969b9f0dc453e4d83877e30d42d085ab152e2a041298e1119f700645944c0180a203241f1818f15120f741f28a8b151e0df421c8a9503be0eec542845d015e0a7c16082c515062a040df85ab04663002071c17302ee05d453c8a7b097a038c08f4b6d96da2a42661c5ab152932ce1228ba7805a30b259ec12514f1245e0e481c3052e032c15b8cf1053523be21e8a968e03070c53f8ae303922a541eb859b1dda242c5c78a8900620f6c1ee8a83037223bc13e81dd0e021c4c48b818d03122a1c1338a7a922f2a3c5488a7d0ab6245c2a1857491df070c0e48a7f15c62a541eb859b1dda23bc485ca8314fe2a1414b827f12152b8e0e48a83039e032c542829704fe0f5c54a859b1dda242e11f890a921f0324065883794fa) (q (ReplayFast.packedGroup 6 0xb403086c70dc20d8c543830d0dc2373c303c18b031229e45968a7a8b8b1b842138363831a065c0c98a7d0f5a29e210ac069106d04c606d811780d21b5453e40db9696045453c8117152e04c410a80da826301a42e28a7c81b729e408a817314da2ca406d80b506c62a44303813111932bbc3668062822f29e40e5811711922ece0978a6c919329e4034812b14f9036e53e818d150e063c549818914f602a40e5821f043a045c2d0830d152e2cb422482b30dce036c3c780b711910d8e5368115016a04a41b18a97022e070c53f802d00b61b1c3708c2302e6064c00f80d902250d8e5368129016a04540b98afb042a2ecc0008003005a10b453f82a7055a308c542836315052ece0948115042a02d40b98bb300b6002463b4bb39652012408a8173016a08545b78b2f14f60acc0c98a868c0f2a442578b9e822b02a45b186071cce0452303cb631766181c53c4bb396c6043454a8039049309245424115822a29fa5b1cb6315292e9e1758a8496c7093453641178152087c7248a8b043a0c342d0817316c62a4c2228b4b14f212dc08b4b4b832e062c5a54b9f95262d8e0cd8b628b8b00e42e24b63831e2d2e6118a7c822f045c3748759045d2cce5488c570272062c53e4b29826e29f40c58b23825e29e257dc447087a3d4454548c996462a12117c4b70785088e113822f031a29f41118129072b1b54536422f950e08bc1ca47a98ebe29f22e3c6c70dc215ea1caca6d025e29b454382b3184629f40c4818f14f62a4c2248395005a29fc12780db016e2a121cac18901b2089c696857a8447064c53d806d0daa29b411185c7072a1ea236ac2530b89171e0cd8a930892064c53d806d01b205cc0548a6d016a088c71286d51515088e2e38a94842b0c3404f80a9043a3a4c11181c3150629fc03782ad108a0e5410a8a6c908b0c4454347ad969629ea3d4c1c314fd1e9e1e98a888ebf0dcc54240db81b601b40b983110859171e055809f01520294536808f055a0acc1538a83150e2a140e48ca9032e064c0cd8a7d14f229ec06c8a9302520d8c53f802d048a016c5b786c70d9e0c3437087ab044a1f5467285a1095e2a2c54883d51dda171c1ec8631151d0d8e586836318b91b560368c6d0daa12bc0178a910e4f0f5454446ad80ae02bc62582c305722a0c5408a8500de06fc5c080b70d5a32fa380c2b1086a18321cac18d033629f44648a92842b085467d401f83922a0c0e18a7f003e1c042d881dd072a2a2a380c4a9004a1b6c7a68a8a8db7116c1e843b9855a2a5c1508a8503ba3d1a092c099011e0a7c02a8381077216847408acb044a33b41138a83004229fc150802d150a017c363874f077a12a40928a79096e3d1c5748a92824b065c09243b9811e0ee45428b0d196629fa1dcc38101320efc3ac86d10772023c1508ea3150604bc53c83451e191a263448a870db62a0c04c808f053e034c5c787dd08a2112c5458a97151a16941c0870114da1c9c7498b0d044e2e9c53f4727863629e40978b9e8e03094c749860700711a2615282b30d111b6e15082ad0d132a1454b80d308a22e3a121c455152500e6065825316522a5401b80390b3600e401b8eed14fe29e40348a7d04a604ac12188448c0f01a42d4ca7d0b470c6c611441f848229fa19dc439005a141c36887710d9e1eac36387450e9e02e419d8a970c62169461a84690b8e2d241be841f0ebe1ebc303860d055a30da19dc0ab005a141c36386eb0e9e0adc22b845d151a2a4c5a48e5f096e12cc2d085a90b4612a453c8a5914b6047c76e8e2f01ae0c6c53d87c3150e0cec56e45cd94f20eee18d8426872f18c454a428984a63054542422980d23c4a08ac243152903265468381077d01a654a80bf01922a2c114806904a229fc1448a8f022a0e5a10bc31114f1045605f806904a229fc1dd8a8901922a2c10b8229152a0a2454785cd150e014408a8a790316039408e41158622045210bc3bb017e01a410b80c9151608a454a825114fe0a245478253150a0144544837d0d1229e40c587a88d1302fc034825114fe2a240648a8b152a01441148289151e1734543830d022a0e5e1f28a9080d32a541148afb152219fc0648a8b00d22a3c1f08bdb1dda1a242cd891a822b060c2588cc9022a1ba45428759056e398c6138a9281930324114c227152a2f6c1218a7e819302fc2e68a87019208a4549818f08b22e3c7a74229845202fc22d83970e0239221cbc0bf0b9a2a1c117c2531e9d08a629580bf0b9a1aaa05fc229152202fc0efc3dd151502fe1148a9118022a4c1f18a89045e0e5c1138a81152a032402885ab06fa11141df8757169e2c6c3b6870715060b0436d8a7903162ecc71e8457151e2a340ef8a85017e18dc73e46db95020e5c1138a950b5608a454883e315120df46008a93088a0efc3ab8b1b0eaa2bbc189820d001e2f3a114c22f072e089c5408a95019201441dd8a8904522a3c228872715160df436d8a8319520b045438c2717662a4c53c8445062a2cca36dc22f04522a3c2288397044e032402886db05762d8c54247278452302a36dca8108a21c9c71e4229845e0e5c1138a81152a032402880691516116c1148a830db602bc393cbb3031a062453c8a8714f60c5438546db845e0b1c15d8f4f150d08be11783bb87c62a4454a83e107ae2a3c0348a8a845f2a545408a970b4e) (ReplayFast.packedGroup 6 0x2a4c102c6a30e4506662ad8199152610ec0efcf2b152906662ad8a951e5610f40cc8a96837302e422f8a8d083210dc233419980ae0dcc543884715d1064622d800b03170aec36c418981722a0454581bb164e1c443b8806914fa0e5c67e417385762d7209cc0b502720172096c71116561d6436383bf000e018208bc2ad04d10456037827f162502f621e80bc801f002c14f82a7001d02f60bb804b0172156c3188e2708d5003e36c8a84801b2d04544400b801e2a3c005843b173d002e0078a8f02e602f453e8115150e065c0c9819b14f20364549812b00162a4425781130dd21e44633400b801a29b400581de822b02f46e7401f825a2a42006c0bd14fa003c54780b9003e2a04006806d0002002453d8191032629e454381291a1a3042006c00f151e02e4006801f150205cc54a823917260abc543819703260e6453c8a7b017f018c36386e117a502f60078a8f0172007c5408173017e062c0c68a6d14f234dc54340b9817202f4098400d8b42002c545800f151e007c540811514da01a453e83d707ba2a545448a910b4e156c54b800d00162a2c0078a8f003e2a040268173022e3a3c254818901361e5c3c6876908ce104c50584f50a8e14dc549418980162a2c1c3801f15020abc1548a871506064c0cd8cf4822f003c547801f150201340b980a9151a10641bf84670eda1dac3b4874b0eb61e5c73283f905520a8c53f85cf15062a140e2828f04e9045608a801f15020abc1038205150e0e644648362822b168400f8a81022a2a445998a950472172400081b8822b002c545801f150205cc1ea8a95151208e4211802f152e2dd4006c06f00e201b45418a8d14f63a3c61581931e11002e0078a8f003e2a0421c800b14f2065c0c58a8714fa0abc05e800d14da330c35d80db84722a5205dc2350d7500360078a8f0872002c53c819114f601b40b9801f150201340c58a7d017a065c54382af01361e343a98b4f03322a4c06d8a91095a319a005c00f151e10e400f8a81009a05cc0068a91017629f405e800b096e2a4c0cd8195150e29ec06c82af062a01b43a9842d169e04a453680db87c62a545c58a888017036c0078a8f017629f40058a8703362a4c2ac843902e60f0c5ff875481b7007c6618a808017003c54780bb14fa10e405e801f15020abc661800a8177003c5478439003e2a0405f8189031e06345368a7b15262a1c05c84b70fd100360078a8f0872007c54084b1001a29f405f8189031a29b453d8a8701721fa2006c4b1001e2a3c21c801f150201340b98a5b017a156c09680bb0dd22cec3ac87710f021bfc1de83c318de33f42718bd1001a0d5c3a982a30f91003e00f8a81152a08dc00740bb825a007c5408f01022e036a007c115152a003c536801f150202ec53c8197150e181c75940bb801e29b408a80bb150a2a5400f8a8106262b8453f81bb0c0e083208ac7110eb22a540078a6d003e2a041f283db07c22a445458a890b56342c25684b1072a2a4a05dca95001e29b40348a7d003e2a040b98233054602ec1f283db07c22a445458a890b560df47458115088a1c44549875903320f042588a788c0f16ac58c4395833229e2007ca95003e2a0411c800f016a29f40c58189031a29e453d8a87062a2ca4303873b15de0014476400f801e007c540823902e60e5454585ab1d160abc54383991192045a1cacb2907290e660c6819714fa04a453c439587322a34038801f150208e41ca8a93001e172454886c916821c9a364c071003e2a0436386cb0dc231a45438197032629e45e98a7a8b93007c5408239072a2a4c03186c70d961b846348a87032e064c53c8a7b095e036472e4399803e2a0411c8395001e05cc1ec83d316662a24031802f0d921b3c3a487ab08462a5c0dc82a905462a0c54285e1073230720dccb33003e2a040268173165e01b453d8191032606e2211c23905623ab21ccc3cd0b420f4c54483d91522357c503841308ea108c6a287ad038a3bb42e48d6f07311eb6054814f04f51b560e6827a801f007c54082390daa2a5c048839515261114545800f0d8e018c1ec8b32872b007c54081730332066c0c78a79072a2a1a36ac0910132007c540817308922bec5498199033606e65c68a86822b026400f8a810b5611141078a930332066c53c80db862a2a1a007cb2b0dd61b8404c801f1502036c2d087070416083c54181b9001e045453c8315150e06340cd8a7d15261f5425783d9152104560b980ab015206440cc8a7b1526110454683870bc209ec208833917d5036e37087130122007c5408173022a2a1c06d8a930332063c53c83959a1e29f208ac18d032e064c0cd8a7d14f2036454987d5088212a47478a8c81b7024404c801f150205cc055852b08822a341c383d9171a064453d8c6b19ea173c54181bf1e0d007e00f80db14fa01a40c58b2314d9036e06d81150729171634d8650822b04dc00fc1150dc2007c5438dcf0316085c3034223817602dc098ca7d00d229b200fc1150dc204c406d8173032e064c08b8a7901b22a2c1118113152e007c35a411782e6065c0c9819b14f203646718a92822b036c3638115022e29b208aca9501b604542e28a85049e2fec53f45c5816e3a8a098c0db026229b436a824f150a2a5405b85c50d8e3a8a2e2c13101b61b54536824f150a0c342e246d5826229b4186811514fe))) (q (ReplayFast.packedGroup 6 0x7c53e8a9502ee02f40898a970dd206443b881991509193e05c802309ee0f440728a790a56061421d82cd14da0f7426242cd804613dc1e884a901ca29e408680d70c9e044c1668b388c9f039459144f782320c340728a79004202b4112820786262a0208cc0e514f2012c08680d7023210d422c8453089a116c5498a8d151e2a5c0c2807101721b7c5aa8771095e2a441ea8a89152a18c473e411981ca13dc57786cd040e29b43278a8102322a143038c5707aa1cfc544460784463a8c54a400d87b20f4c0064535804210f43038a968233002c08c82b70a69193e1038a6d09ee2bbc36686e716360434308864f150a024408c420789ee1ba43b8806907b60f5c1ee8a7d151e2a441038a8502320644477464f821a036c002400d98ae0032002c00500bd18461188275000b001410444f781ca29e427b860f82fa0b3a305c727152d13de0728a7901ae044400f8bb285af08e43158ac6803f01a41ee801f14f904660728a790096043406b802309ee0aec15b82b9056a2a5c5408a871506060c03781190ea602e454783d9152a169c16b8b1b07b61b9c5368c57182113de0728a79021a035c00e800b015e1b6405880cf14da29f40948177022210b4166caef0002394a0ffc06f01ca29e408680d70016060c0ff8a85059a2a0415b84f7171e1b640678a6d14fa04a410b842d0a6b048c3448a96842f039410b44f783fe2a141668a81056e039453c818300de012c0868021086a1164229845b01361b745498a8d152e1af43c785d10e360c3430785a104490b360728a79030601bc025810d062a0b3421a845908b6026c5498a970d7a1c6a1fac0cf14fa2a5409487010e1d07fe0ff82cf81ce29ea166c0e514f2060c08680d700460c5408c873906c1046659d8b5902322f1c16b41ff81ca29e40c1835d04c6035c09f86ef028a13d427b82cd15020b3c5468a070b9e3c640ff42cf81ae039453c81830dde0514086806f09ea13dc1668a81062a14d454981bf0096008c16783d109522d5432783f517f10b3e2d082cf152e18445c844f788b2114c54984f715190b36037810d01ca29e40c1804b04c61bc404d8aef18e61e3c0118021059a2a5c37985a118922a5454686330ba2182a379c0e514f2060c08680d700460f44254831116a90b3616285b105991bc60108607152e110c6248a8c8ddf039453c818300de012c08686ef0de21b2c59d809b04ce2a0437982c5152e10f454783d307b62a24536873f984a2a52379c43501ca29e4011801d0042002c05782cd0b622a5c21e8f3c859b08941e8830d0952193a133c6f30e321bbc5ac81bf062a099c1668208884f0b0c213473b8a663c5c54747278d5a2a52364c43501ae008422d845d08ae2a2c5498a8d09ee1f0c1c086c88e03002c1198239150a1b6453646ff89821b6a375c01d001602c405c80af08a22a3a372c5a7152908465eb82108d7f314406988368513111c113828914da3d1435f46c987f60ce479a45c9951e314406980cd14fa2a1453681291d4507761148a6c821b04340ee85c9053e008417e8ec7044904362e48689021a2a5a344c0210c0f0bf435a410d853e00740058607151a114c05785c900420ab41538a83150a0bf410e82e1021a09ca303c2fd07e207742e4829f0046005c00e80210d6a178c2f485f105fe09ca0eec5c9053e035c00e80210016077454b82b3055a0a9c5438a83150a22743a3834906720a3c53d8a7f0c0e087411382e104a62a540578a6d0d1200b4547833b0a0e2a2c363845908a61bac54987c31519181e2e481dd152e0ab4541889d05660d9454342ab8d9204620eec5c9053e035c01081dd08b6117422b8a8b15262a343038225061a0aac53c84b7179e1b265788e5e855700842e4829f0c0e089418d8a87197a0aaa303c62903bb172414f8023002e0074010800b015e181c13d8a8305422a1436481dd14fe386458646c98c5a0b9c10f4607803a008c00b82fe8b93008c00b801d05fe2a04005829f055e2a1c17e836c8a6f0ac454b800b08a22e5a0dcc43d08be2a3420c81b90ba20dfc77e44678b4e0ac411c820b0e221cfc3804423856212dc2d686e4824710f42238a8f0fba2a2a008c2c5005a089c05c800b152a119c02f8b8f0d8e033c170874f0dc21e2c53e8137024629e4271801108463d1c5418adb1e5e2b2a091ca7d0246308a155c2ab1505048e00586a3152610ec0bd85590a7212a409144e394fa002c0bb857b02222a1c186836d021b0bcc3428d9c8073060c365804b01723cb454186c70e9e0434005800900221e5c15782a515022a1401c8a6d084631e463a822714fe2a542338b8f06e2033c53e446788b60cec54544238b4216c43e58a8a87f3060c02580b902520e541cc86c70d961d3c3708f05022212a4004801106c62a5c7818a8b08721f2c79685a118f22a0a1ccc0b900b90e560c1804b017200040038003005a044453f86e9167631d43ac85a10f962a2c2d88a9706c710f4159875284eb08c472a426995163d14545837d08720efc5a7876d072e1fc205dca8915160df421c804f0172002c22a8269152e02ec53e8e4b00a2032c36c8b8f172a0ae45408a83150e16b40bc8eeb1e5902ee54584390172002c03480cf14da2e3c54085ad056202ea134c45508be002c15d86d907d5081e3ac8a8901720664545843919fa2f7c31a84ad152e) (q (ReplayFast.packedGroup 6 0x2a24536800d001602f40728a851c0230943638713165604342368d5f0b9e178454181bf173209ac1868339038e0c0a086ca6d152a0f4c544800b00ae02f45428c250d8e2cac3658223044e0b1c1608a87150601bc3838b990b420c5453c86ff152631a402b800b08922a5c05e825f0016015c05e8a85058a38f478940e5870e015c05e83d304b6011c0e5802681af02dc549844515160f6453e8a6d02522a442ab8842817b034c0b940b794da024404b8099017a002c05b82bb175102f602a8f38816f29f41028a84801b0034167409b840e315a025c12f00c5007e22a8ae6803b30cc74483c4801b007404d8a97003e2a040728a7902fa043400582bb0dd6003436c8b1714d9003604d8a9701ca29e40be806d001a2a2c025810d086a115c22e86df151a2a4c3ac8381096e0ef200ec0e514f2007c5408313150a044c00f8a81001a2a2c0728a79003a002c05b8a87017a10d421c8331015e314453687cd14f902f654280b7150e088c04d8a9701ca29e40be806d001a2a2c08680d71e9a2d5205bc1130446026c54b801f1502039453c817d00da0034545804b021a008400581190dae1fa405b80bd0dda1d6c25484b709622a0c19c8a9315221b2413d85cf0bc22a341c083fb09ea15442b48b908233003454580e514f200740058435087202bc54780cd18a229b466f8a7c8227088c04d8a97003e2a040728a7902fa0034545810d01ae008c05682c705822a1c5418315067a099c05b8145087e13d454686270821026e00f8a8101ca29e40be800d151604342d68447013604c454282230e760464536831502262a1a098c09b015a0034545801f150216b40728a7902fa035c00582b505722a0c54381bf170e0cf418a8423095212c43f2811915262a4438480b90dda2a3c2b3814481370034545801f150216b40728a7902620c4c04d413181ca29e400f8a81062604660068a8b088e039453c817d021a01b402586df0eb21b7458d801f150216b4108409b801a2a2c0728a7901ae007400580b1017202bc547844f08962a4c3f18a8c803f003454580e514f2035c00e80210016007c04d80b10172088c5478a85056e2e3c0b98ba9044a112c54b8a93061a2a3454a85a50fc5026e04d80e514f2046415e82c3056e2a0c5438a85062202da08cc01f00420bf4112409b801a2a2c00e800b088e111421c8a9715262a3c1628e3d175220da00fc00d1516008400f82c30232026c5428143043a0c3479180e514f205f4036810d01ae10b45a1812b0261050e00685b302862a3c00f82c30232039453c817d00da0034545804b021a00740058451152a02bc2e486c70f2e11146914143803e0b0c08c85a101ca29e40be806d001a2a2c025810d08720a2436f8a970eb208bc691409b803e0b0c08c80e514f205f4036800d151604340108143151e026c5b48b0d0512094c53f8a97002229b204dc06d01ca29e40be810d003e0b0c08c804b001a2a2c0a18a8f0872026c57780d700160c347a08f1f179e12c453e8a931522033c103c5690369050e006801d0016034c0b985b28233003437585b2817b003454580e514f201b40be80d7021a2d542588a91096e2a4c02586d70dda0dcc0a18a7d02b62ee205bc00d1516039453c806d02fa035c0868b5509622a4425b8a9300961b5c3768be702b60dcc5dc8a7c803f2a1c0068a8b003a002c2d982c5003e10d421c80af151e31440698a7d0e462a1200fc0e5001a16cc16286eb0b4229e40be806d1516012c08686dd0dbe1cf43ac8217077e0e045468c2f06c22a0c19c85e11139003608c800d042e2a1a006c0e514f2012c00f800d016e2a040738a7b02fa043403680bd0dba1e3c54a85b1152e16840058f0f0c1902f605e800d016e2a0410c801d001602c405c80af03ff113454740bd8232039453c80bd040d044e15c82bf150a2a0c111823119b502f608c830d00422da4749821d150a2a0c161822303fe2a1a05bc0e514f20c4c08c401f8232039453c8845003e29b421a80e514f200740058f37015e0b1c54b83db1e75007e0728a79016e04bc00f40b7886a04641868021001602dc0508a95049608e45428b8f150102de113821d0179007e00f809100c5007e08c80e514f2007c5478535040d007e21a80d7012e039453c86c70dc2044c254811900160f645488a95095e2a4c00f8a85049602dc2408551100e1a1c6d984cf09aa227a05bc6c71656024421a8119003a002c05780b715020b0c7308a87150607fe1af81fe816f00342d0811901ca29e400e800b062a1c1c5438c4b1505007e0728a79003a002c307400d81ca29e406b802309ee0f44254801f151e0f641ed8a6d18ae02dc04b809102262c8400640b7804613dc00f8a8f07b629b41e98a89005e0f640728c57152a0f442548a7901ae007400584691526061408982cd15de02c405b86cd015e2a1403082b704722a02234c01f151e13dc08c80e514f200740058469150a183e5f280d3150e2e3c18a8a8088d313dc00f8a8f07b629b454a80e514f20074005822304960b340bb818314fa2a1c6288ae90d5a2a5a00fc0e514f2183c00f4199805e02e43ae8469151a104c325401f804613dc1e8864f152612ec072801f14da315c05c84a914f2035c08982cd15de1b3429a8063017b036c540401f804613dc1e8864f152612ec54884a901ca29e408680d700d2) (ReplayFast.packedGroup 6 0xf2c48e40c98592113454780ad152a08cc54083cb014d024654a80910492024400580cb171e3c445404091801602445408229150a032c5c7409180d229f40488a9301922a1c3af8091152601a453e817b0892003c028800b01962e545418cdb0172302a064c449152a01a453e800b04ee2a1415c86d881232a54007806914fa002c048809702f205d45438a7b1e1e1412048c215001e014400580cb172a1b6454182b9150e0c3c383870d0d7a1c243ad800d00161c2c1b08a7b0672056427a8509151a110c78e87ea809b013405c8a8f07b608a4542800b00d229f404886d90572308a048ca8b044e08a4542825514fe094c540800b152a014402680b9151e02f454b85a719761c443ac809108960322026c229150a095453f8253150206ec0658227152a01a453e8051001a002c10886d9086a013404a853705620abc5478a97150e06440c5845d17022a2c5468a93070215641df87550eae1e3458d820d061a2cf429c404d952a002c1148a8504221b6421a82531502089c0348a7d009a2a5c0c8845d15162a4c2d5817b1d15013654a800b04522a1410886d9086a094c540804d04aa29fc113806914fa169c65d8b59042e1d4c0bd8a93089e038c22c8a8f03122a4210bca951502169c300807100d63c6c546421184522a141298a81044e2a540348a7d053e0aec15c82b5152e2a1c54185a702f2336c21e84471749083e22880af040f0b1c39141dd854610e42d58f2b0eda2d3c5ac8bd88317115c0c5415394fa002c0bd8175152629ec22a81530a1215420a1c06914fa00342ac855b16da2a4a047c439171100165458a81054602e421a8533152e115c22e8a8d152600146618e8a800b0034005817b030a29f453c8069011e29b472f87570eb22c6c36881430009045654b8457151a1174549838100e2013c05c843514b2296c10181c3039229fc54182a103ba045436e87530c6e1c645a78c39077a0efc2e984b509661f3a0eec2051835029e54286370446116c2298a97151a029c0e181c914fe2a0c11f8714814f114c54684591526116c54b8223001a089410f8227040a029c0ee4205830a061c11540a7809201c415384350e562dd420b80290706029a0e0c059152610ec05c8c7514fe00b40b9845b08a62a5c5468a95048a18c402f875d0da22a243b8846b0aaa3d2202cc45902e6070422c80550092002c542820507a2130453c8c570c0e1b2c1038059015d081e05c82c3057a0b145438a83152e060c0378362840b02e4012837b07060e1c5448a8d086e08141138c791c222a0c54b86351dfd08161c18a89005e0e1c546875d038f18dc54a41c188b20f5425d8a891d1e00bc5468a9502e62a1412586370eb905ce0058b8f0023033c53e813718ea29fc01680cf14fa034c54780b1001a05cc6898acb044e0044541805b152e3d1c368839714f21dc43f88bef152505ce54a80cf14fa05cc2d18a7882e702c463a8a7f048a018c36386e1019e29f41868f47165a2a0c53d837118f2072454382e111b901665428059014229d41b78f4a828b08c41518223001a002c3658b5900c6184462b8143861a047209ec45f0462088c6018a94827329e40c18b8c825b04f4031411996e629b2047c00d00162f72046c223150a02e4547800b00b201843ee8a8b0122023c53c8b23011a12dc5498ba900aa093454085ab062604b4107408d964629e41118a8501722a3c005805900c21f745458091011a023c08c8a931752113c02a8a810e0216ac7998f31077d04665918a7904462a1405c8a8f0016016403087dd1516024408c8131045e01542d58a8082331d543ac8aef0da233940018f2080c329b41118a8501722a3c048800d00160aec15b82b5152e2a0454185a704721c1c388875900c22a2c61a8c6f025a0df42548a89023e0f7c62b406194da088c54282b7150208e415d8a970b4e0ad454187070e1a1e3435e82b9150e0184089c00d0016047c08e84a909820c34549871b0a761c2c19c84f50225018653c8223150a0adc540823905762a5c2d382b515061c1c59586c70e1a2bbc15c8a87025e15ec0018060816b29b405a8a7d02322a041118a8501722a3c04880b1044e002c0298173152e169c7598b2b0d8e1c94548813d00c204b401787a7151504c600580b101722a3c1118a8502e62a5c3ee80af1516112c61a8381151904661118a8501722a3c05882270016015415b824f04a62e3c0b987dd14fe29b42258a97151600b405a8a8d14fa0e0461a87590da2018409e87251521044e0ac8a7a81cb015c00580e5152e02f412f40e581ca2a3402b8a810a6e0f4c54483d9089a002c08987dd04bd044e54a8a810b4e110c1bf822714da00bc00580a10d5a2a1c0898a83056a097a089c00b037e1c1c2e8870916562cdc3ad86c704d634840308339067a13d462b8b1514f5039602b8a810a6e089c53683d3151200bc1ec8a91152a003400583f101ca2a5c2d3810d0142044c54282b515061c1c3868b2b0f1a1b1c09c805f00c229f4046809118ae15ac08f81b5152612a42a9853882272a5454085a7044e29b41648223184a18cc12d86c70d9e073c59587450e521c1c10582d903820d54145871d0f5e176c304410d87a62a240178a95089a015c22f800b015e1f7423680b118a22a146af805f14fa173c363874516ae1c8a072c38700ae14dc1138a9507a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2e6459586c700c330943d34053801a002c030809700d22f740294061809e2a04661800f05460014536823104461aea029c06900a6023421f806115190236007804f15020a8c0028a6d0462088c00eccc3003901860308a8f00162cfc007804f15020a8c0028a6d0462088c68d8a97152a0b042d58a830e0e1c4459587590d8e0f04003827480d3003c0278a81000a0462030c00f009e2a04151800514da08c4111843919861aea027c04f084e003a027c055001e0014536800b009e2a3c59f8a8d00d22a2c123806080d3013c547805500162eaa030c04f151e015454a8381001e088c0028a6d001602bc2288a970b4a18cc78a8c350f561d642e586d115e5013e02a800f05920014536800b152a092c057804f014e2a2c0d08a97022a117422b822515262a3418682050b9a12dc1558e5f00060232027ca95009e0f2c545404f8b4210d40028a6d001e18dc00581a1152e117422b8a93151a2d245a7876d1e561fc42a981b514f9003e542800f152901365bb8a7c801f0014536800b009a1684007804f150201540b98c7514fe018454585a5152e02f40474061800a29b40e081fe809f013400585a70b562a5c54582bb17410136026800514da013c0298a79025e1ffa027c321009b0014536824d009a2a5c0028a6d001601a405a8a810b720ac40278b95015e2a0c03082b90e0e2a1c3868b2b0d7a1e343638063022629e462b8183062a2bec16b40b580d201340058b8f079616ca046c7590da2141a034c00514da002c0348a8102e60adc63a8a7f011a02e454587dd03822a3a046c00514da002c0468edd06362a1c05a81cb043d02e60028a6d005a30b4546844b011f0cec5474069809a2a5c0028a6d00160ac40278b95015e2a0c03082b90e0e2a1c3868b2b0d7a1e3436380691516111c35d4069800a29b4031805f005e044c54483d518ad013e158800514da002c0568435009e1aec54587dd08b2114c5478a93151a18c458f84670302061c0df8a7b150e2a0c1a48c5d037629fa027c00514da0034005808d02621d5c58d8bd5023901360028a6d001602f415d8a8f015e02e421a845b08ae11745458a8d15262d240388757169e2c6c314800f185a00b453f8c75150231a43838a8715060d1462e400f800a29b411c8245150231d453f4005801601440078a97000a243c1148a850576013430b80ae800b023c5458a9500d229f40278a810b56001405080a30162032c0668701150a2a3c0ee82a30872050c6698e8a800b023c5458a95009e2a042d5800f152e01a453e8051001602ec0028a85017a0aec0c58a8f015e2a3421c845d07022a4c1df8ae50fe10016540808f001e2a5c54a8051001608cc06480af08a2001454740c9801e2a5c034820714f902ee54a800f152e01a453e8051001618bc0268a850c6e083c547404d801e2a5c02682bb05dd013e0078a97009a2a540348a7d00a2002c1628e8118f2384411d8421150629fc05d80af08a22a3c48b804f0c5e18dc5d3404f80d229f40078a9708a22a3c22e8a93017201bc0478a8b009e01345bd82a105d22a1205dc06f011e2a2c0278a950162032c0668a85151e0a8413f823f0872382a047c00f152e0644542808f019a2a3c034884714f9024679f8a78811f003c54b845b00a2002c057806914fa003c54b82c7150e06443af400f809a2a54028800d001e16842d385a515022a2c63c8a8307b62a3c05c843d0c62023c53f80370386009c1bd8383070e2a2477f8a8c811f2a5400785a51516169c54085a1009a023c0508ae3043d023e54a804d001e16842d28a8b07b62a3c318843d0172169c5408c7915060ab40348a7d00160f5c1ee8a891522156c23581b90ede114c3948b8f150a08fc13f82d8801f2a54048800f151e0f840478a81017629fc1168b308177003c54780911516111c54a804d07c22a241be83bf0eae2c6c0478a81019a01440058f17150a02ec54182370e0d02ee5ca82b5051e11cc175408f817601ac0488a8b088e01340078a8f07c22a241be83bf0eb20334027806914fa002c63c8a83055a032421086df04462a145c782b718ea11cc10f808f03ce0baa064c04d18f22a0c54a8d1304422a1414b8a7f047e09fc48640bb812235b2047ca95009a003c54783e11dda29fc0488a8b088e2a241be83bf0ea22cdc066800b1506242c0de8b8f056e112c2398a8d05d609f408b400f801e2a440488a8b152a06845428631017201a453e83e31512023c1348b4f15261db405d80c8801f038c035809115162a5431880b9088e013c0348a7d19fa1db43b88b4f077e0f0c1c084a9095a12c45468a9314f2054c22a800f0dbd038e0488a8b152a068454280cb0c6202e4223860100d229f400585b9171e038c54483e3152233f43b68b4f077e0f0c1c084ad04862a32071c091151618042dc8a950016068454280cb171e18c405c806914fa023c1348b4f15261db422a80c99cfa2a32048c0910796024454a844d151e18c40348a7d08b22a4c2ac80c9148a0f742ba40c98c02024454a844d151e18c4064817500d229f422c8a930ab2114c07181890d3617dc2f985f50bd605c44a28a3f1402290c47c835b03aa160420c87a28313180432386b3066a291a0bac06914fa1164549844d151e156402683cb123a2464071cd350d6e3b92064c091089a2a3c54a86310c02013416482d50192) (q (ReplayFast.packedGroup 6 0x1453680cf14fa05dc58b401d800e29e400780cf14fa05dc009c0b1000a29b40248b108023001c53c800f016200145368a870306004c54280cf14fa04a40088a8101b63352008c00714f20014536800f00262a140678a7d0252004454380b1161a29fc016801d0fe6016c00485c6803b00145368b0d14fe00b4007800714f2033c53e812901a62a3c0c180b10092089c7498a831e5a1b2c1cc4013802200145368013047a08c400f8a7f03862a02009c00f016200145368049000e29e4543818300261d4c5ac87970d8e007454083150c210076008800714f22a1c0c1800514da012400780b100261e5c363801d15120134014802d14fe013e0e1800f014202740028a6d001a08942d080271c520e0c5468a8b0fea2a52026c00714f22a1c0c1800514da012400780b100262d1200ec00514da00bc00e401380222a1c0038a79001e02740028a6d001a01bc038800100122a0c546801314fe07147358a89003e007436386e1025e15ea00fc00f01420014536822704620874540401d801e02c40028a6d001a002c046805b18a20132009ca87000a29b40038a79025e00145368009000e29e40c1800f01620c440294011800e29e45438183001e02c404e800514da0034186801315020074037807100122a0c54681c9009e2a247358a7f00222a3c62880d314fa2a140948052802300340378a83039201c4546800f013a39ac53f806d14f60024000830d000e29e40c180b1000a29b422f8011150a03540298c5700ba1b1c37082d109520f545458bcf152615a400f405d800a29b411e8057801e02c402f405382222c8474d4011800e29e4007800514da033c0088a7d043604a412087f8809f00740048001061a001c53c8183001e02c40028a6d009e2a140678a7d025231dc02e404f803a00240038a790306003c0278c511721013e186800714f20014536804f0dc204bc088404f800a29b436382470119007600e800f151e314406987a8803b001c53c8183000a29b4186801d16862a1200ec00f000a29b40038a79061a033c0088a7d04360fe2009c00704060c72003c00f000a29b400380cf14fa04dc00e8013044e0be40294013809e2a040028a6d046a013c540801d061a004c5958737001e001c0678a7d17322a0c029833900ae2a1c0bc82af06c1015e05a800f000e033c53e834905e605a419584eb1059014e0278a8100262cac00e830d17322a0c3c5800f000e033c53e80d3151e02d425480b1000a29b462e8a7f03762fd467c8b47012a0ac45438a970d462a4c2ac8538809f00740078007019e16a200ec00b001a0472009c00f000e033c53e80b1000a29b4006800b0d8e004c54081cb003a2da45bb804e803b003c00380cf14fa004c2d18a8080271b1c0028a6d046a003c00380cf14fa02c40028a6d026e018a003c0b5000e2a2c2608a93097e2a440028a6d150a014c54081450eda004c547843b0aaa077a009ca85001e03447894007950a014c54082a3000a29b411880b50952001c363874f1656330c10580130781001e006800b023a00145368a8500a62a0411880b50952003c058830d000e2a4c25e8090800f0a8c0028a6d0462003c222801d02f629f462885070c22001c6028710803b003c058801c80a72a14005800d07760472027c22700c5003e006800b00a62a2c053800f08b22a4c0c28a79023e029c0298a8b001e1164549818500c229e2007c0a7000a29b4005806914f206140bb8a9314fa026c0298a8b000a29b40278a81014e01a453c8183150e002c02b8c4b1506003c3638b2b17f901a603480b5801a002c08f400f800a29b4007804f150208c41118062812304b4548406981222a1c053806900a62a2c02b800514da003c0278a810462002c0308a79030a2a4c574860a80c30184547806900a62a2c0278a81001e001453684bf09822a445498555028a1db40ef4091814e014c5458183030e0242053c0b5150601a40298a8b00ae003c0278a810546001453682310446012400580a70ea601c45468453015e0b0454b80b90b4218aa05cc04f15021b9403540b580d2003c0278a81054600145368223009201bc3a980a7800a29b4007804f150208c40308a8f0d960234544805315160f540a2408d805e141a030c06900a62a2c02b800f009e2a04151800514da088c024800b089a023454a80af05822a0c03780a70ea61b2c03040a7811a014c5458057089a002c05782c7150e061c0bf8a931b9629ea047c17714f9023654b8053151601a4007804f15020a8c0028a6d07b2051454a87bd0c66169c306406980a62a2c02b800f009e2a04151800514da08c4111800b086a01a4046813918ae2a1c6258a83011e2a3c0538a9707a62a24017805b0d8e2a5459585a70e0d023e0478a93001e013c54082a304460014536823100d2023409c8a8700a62a2c02b843d15d22a5a053c08f1526003c0278a810546088c0028a6d046201a40468139150e014c545805715d1023e007804f15020a8c111800514da08c4034808d02722a1c0298a8b00ae002c21d844908822a3c54b8a8d058e2cfa046c05315160234549843b1ea102360298a8b09763d440028a6d012e014c545800f009e2a0421b8a8d027a3a3a034c0531516015c0028a6d001e013c5408231001a002c08e811f061a1304549843b089211045478a97151a2a5459f82c11506) (ReplayFast.packedGroup 6 0xb2096c0f10d890496228800482470d5c3e9411f8d6e147c6bb411b871e12240788ca0823321a44b9411784a23a4208ac5471c41044e1ad807515ae0a32088c61f0bc617a42f88ada821b100467b40f39daa194206ec4c701ba384a072c2c30449038e0a0835103460d7c58286f50681036e0878a6281b305041a040d78bda167206ac6010c6a327435540cd8a8a1762064c4cf1841030e32186410d3902fe25e8716817b0bf417d8ca3199502ee2bf86750cc902e62a086290d4902de26284c30236316a05ac35506962302058c45516fd029e3358808813b05440ab81950a15026e00c8021020d02661618be8812f02846be409581e6025407880f510cd025644d80ef12b9024e3488e6c81232eb4354408f832e0b0c1b6408d84ca36e203cc7d30cbe1632038c38f1bcd01be1a884ef160901b6061803b010901a635b882080c7184c72640618bde333a02fc02504e609e41608cf280bb136c57f405b956e162c55d40598be209c414d405788c618e202ac6af1dad014e1c7858c809f0ecc626404d8cba19642b2404b88be15d2024c3570696238201cc62d08a200be0518bf106d614fc35884e918a615d429081b0805b03c42b240298046006c082401f929e251c2318938802333ac00884df09c2284a00ec055058a35a2008cceb002228b2009c475036d004667584dd142d003e00788b3113e133c454400f801e228444b400f89b62252006ca5d14be34fa005ca7314e100262008bec800f180c2c18286800b0b1c6304003857619141764001800e29e400f8845003e0c340098a810022001c53c800514da000c53e81290002003c05880a1001a002c0048b0d14fe00b41dc805b15061b1c0e486e1003a03642714009803e0c340098a81000e29e40028a6d000629f409480010132003c0588a8501aa0a9c1508009152e2a0c5458a95159604942d08a8d154a330477c401f80262a040038a79000a29b40018a7d0252000400780b1001a002c00f8a8505420a945418a87152a0724751801d0d8e2de453d401f80262a04000800714f2003c00f8a8700522a0c1dc8a7f062e2c32014c01f150e004c5408011000e29e40028a6d000629f4094800f0162003400581c9003a29ec5b78029005a29fc127828f1cd1007e00780d3151e004c5408011000e29e40028a6d000629f409480010132025405882b3072a2a5c02d86c70072334200ec34918ca23740ac851b00f1004e0038a79000a29b40018a7d0252000404a800f013a0034151853705620abc1548a85151e2a5c5438a83002629ec1a48c6518ba056c53f81ab0ab2348a009c00714f2003c008800514da000c53e8129016202fa008c00516c5000e000800f019e2a1415182a515022a1c0018001001e033c54282a5150e0a8454182a7152e0a8c5408099012a001c53c800514da002454580110d8e3d347a14011801e0014536800714f202c4025400980020a9454382a115060a9c54b82a315020c5c5694001800e29e400780b1000a29b40008097002200240178c5080230134542800514da08c40088a8080130004002804d001e03540098a8d14fa0074545800714f20284536800915020394240810d01ae2a5a009c00714f200142218441002500260268a850092000400e8a8b001229fc0e186b5003e2a5a004c00714f200145368129009a2a14024800f016202840058e9b0d8e1c4c0278a8306e60024543404f8d9e1ca43638745009a2a140248001003a2a2c00780b115962b4c2d08a97152a18cc16c827d0e8e173c3044011809a2a14000800514da00445d7404d8002025c0038a79001e02c40028a6d01a62a3c017c02f1e7101260008097000e29e400780b1014602840028a6d061a012454083f500020c340248a81009a10ec549845f003a2a2c04b800714f2003c058809d000a29b454280d504623ca438784bb18ad01360038a79001e00145368a8f18a2034c53e87cd15090126007802f0d7e2a3a017c01d15160014536843b087a2a4c54b85b100b1007e007843d18a23c4a00ec00714f2003c0028439088e11145478c5100272a5c05b8a928023070c00780a1000a29b4113821f00222a141258a948023003c050800b01a6048c5478a97087216c454540018022004c540800100070c5c113800514da2c3c20f4001800e29e40028a6d025e001c53c8003011e00440098a81062e003c628819f0006014c36887710d9e1eac3638713000e29e40be8a7b030a00440098a810002007454280a10016296452d8a671506002453f8ced0b422a5431b8f2b181e0dd43414009837a257a001c01100262a04000801d150a001c53c800f016200145368049165e00a4001802f005a10b45448a7f061a013a000c00714f2003c05880a1000a29b4005806f00da024c0008009150629ec02d83490d8e1b845e581108027001c53c8f11002629fc0dd801f0d8e2cac1898208803f004c53f800514da00b4788805680270014536800714f204bc00f8a851e2200440038a79001e0014536804d002606140bb8a9314fa314402986d10ee201745458efb1bf10176007800714f205dc53e8c51030a2a4c0be8a7b1e2202740028a6d001a017454481c70331017602283831605014e00780b1000a188a009cf110026003a026c00714f2003c058800514da01bc0368093150629ec673870e803f001c53c800f0162))) (q (ReplayFast.packedGroup 6 0xbc46cc40638d5e184c031843d0c8d112e45684db113103e61ce80f888930cbc6cc4447865e259a19cc3390ca1111672b84550887145c06fc09d01be144221ec36b06d210f2220c1411b5910fe1d683ef006a129221ec473090602ba1e5c3cb087719ec178832a88730da4057443786aa24c21fcc10307f102d61ab80b488470d5c21144359d6e128a217c6b71a0612142e28ea688431a6c34c864887970f2c210442d885a217426c8958885b134426f885e80230b8c00844298a4206b437144279bea02ba1e5c61516120da46fa83cb19622c240cd80ae884703c40264421866e0cbc1ed85c305e221aa0abc0df02ad107e348858119050f4634883d08833106451584d91161106627084d5114d105e10d83dd04b90fee29f812487f303ec01342bd8a2a0af2092c6b102490fd66ca8b4c87bf0cbc4b243dd9bfe01941a043db85e221921e5c3cb0c52352a1ecc21b1b8904b626f812c87af03a411c43d389ca208a1e8c34f1c890f1620385e28787040468243c18a3e0c8a186c52706190efe3108cb708a6178a1dec1a7077701d400641998332018a1dcc141091a0ee20b0c16109fd0ee63c38c8a83333a740cc414f8d62053c29e8206824b049435241658a3a1ac44038e850a7a05921dacd1f01390ece16d82e1015d0e6630f86aa872f028c05581b0872b15340574383987605642a18d0682e305c40b7438198763afc0ac417382e633320fdc36903f50dfe0cb84ca85d717f417543619962150c1b040c5818a02221bec075153d09de13b8d2e824b09dc092420b84ee082a0efc27703bd03ce13b80f286eb09dc6ba40bd84ee02f21b9c277195502de13b80b686e309dc735400584ee00121b7c2771c0d0d9e13b880086c709dc71441f984ee07e207cc27701f10d8613b8366869309dc40d434784ee24421a2c27707690d0613b8e18867b09dc51a433b84ee380217fc27705fd0ce613b8500835b09dc0d640af84ee02ba19ac27715a1009e13b802686630d945f843238bfa1a72190c53d0bb10c762bf8675163905560aa850e8637099469343158b860e3c18a8312862f0e3c0bc83158cb6197464c858c8627362c6954311871635342b1430f85ea018c57b8198857f09ec5c282bf0d4d0c360408c1702de0fc46d3402d89be00b2181c1411de617741a041538282054a177c5fd01020a6a175c6c31bd618ea174c21b1d790b762c0848b03230e3c0c842d98c02175a16bc3f310390b5613b86b1187e02e46838601058e346465541119d8e3af4505811085a3065c04842cf8696099a166c61f1b5e0852004c5190802002474f850e859709dc737802685870cbc08c42bd84ee14f409282ae8563187c3b342af8a7a30fa118c5eb04610ab630f86a48557151426242a98c3e34742f24171907e05c2153c3571aa50a9613b80fd1c390a8632c86610d890a7e2448130851f122c016428d8a3a2f02145c517094d0a260f88d10850f02042fe829c85031a3466c42778d0a09dc1408337065a0bc440742818d0a09dc402832f05e21fea0f3c34b03cd09fe0808eb484ef09dc19383370ff909de40b8325100909d628e857284d7180c31c42698afe16f42c642678cd234f212dc69b04a7178c2f382c11d41093e1f88388846f180c11b8638849b0dac784424b8a3e2daa124c6690cd6287a008c5f71745003e008800e848f01442a841fb8d6238fa0e1c1c313660cd448941c3864e0c8c48d411793760d7c4fc4037822e094401b81c305e207ea009c5fd0025014635886a6806f045c128803703860144723859503bd063e2be818f0ae509162c18603196904963588d070aee04942b94243865e0712120c8bb065a25d211fcacb04ad08f62f8826f0bc908ee0338260847307a4185419383260d1c2814237882a175211ac051006a3b3a119c233046a220c2688874846b134c26f899e846721cc4c784d91331039e0c682b905e20db2052c50301ce029428c81a1122108c63578e5a845f0e3c6b38052845b10bc5c18428845714f468342298cee326a111c1a509ba1bda110c14103cd087e3348092843b19a4642421788c618fa10ac61f0bc508460c68ebe80ef14fc3548077041f0634048420594de0812106c53f1759082e0f081eb004d081e75381b10aed03d619b885c81df03d476f80f101de258207ac89f107a03d4436420592aa0cb444841ff9c1225b20f3c35f0681077e17e8d6283bb292c26e8a2483ab32e40ea8337119907561968cb8839b06a40d188e2839715146848c19098907260c98090838f22c40d3883a838b0cdc43541c1897a306428641bf827e1be20dcc865036b22d4196896e8357073444e8b850b69027604e851081cf039c0ab412581a204920d0c3fd1d2d067e0c7856a8303060458440d38bfa34ca047c31b011d000e0698002833317ac72c40b98d6202e20b3c5170a1501b60b3806c832b17b42cb41918cd61f420c5c68f0ca906262fb82dc830f1a34140418586aa30f20c1c68d145106066638d5c82ff2104199414f8a96053a0beccb101322c220bdc6910e8505e61c784db1d9505de2ae84f908be0fc442d41758596181431d41198d0a04620b9c2c908be18fa064c57f019216f432b805282b717dc60441538e5a0d020a2c5f31da5050e3378aa8827b15245fb4139890604de1f78bc907d904c63358564825f05046a9402d8cd6) (q (ReplayFast.packedGroup 6 0x2961a589ce80930074179801101720bc421782f703920e0c206816b014a11142768ac507e60122052c51d017204041e1827f014a0f5476d416b8a3a10bc71d854d0ce61a043ef86c3097e04041e182d50ad205aa2b2c34b13a115361a589f4897f0d5c1a588e6888b0d5c1a588da8433086416d8256803b0bcc00e43b78bfa01ec766420f8a32083a14dc5fd03d208e417a827b17c601fc085c29d02160a6a13dc2ef050e042e16d827a805b110c20580ab0216111200ec01d005a0bc421786670472153407483b7079a03742668aff0cba19cc2b28dee876f0bc42a6801d0b550e9610c82db04b10c8e1e48d6c835712fc742419d80860eda052c1ad02d5007601681e905ee0bc42e381210b2e148c19183a5094e1ac413f8103036606ac1a380a517760f2417085b30b6e0e2400e869f0d4206722cbc2f105ee171c217854d0b2e13342d045c7879a139c709402d873e0bc401645a38b461c7a2d5c42f0b42138e33d85aa805b00b418f84e282fb18540be8dec8b8b0c9c71d402d85e200b426045b98a0e0e8413f41c98d6214f474281c91a0d16a61fc833b061516561e784f688970bd4027c3f9009e0d1a016c2f100590946266857d001d00b6179802d0b2a0944225459d93aa222c25cc489097115764e389c9110e123425cc10f09720b52225c42f0cf6112c2908bc10bfe11d409689e30b39112e33d800f09e629ac22542518aba278c1e6842f0cce1f4c3bb83270b522bfc32e8def0aca12642d985b701d20e2c300830b1912094472545a9899a151c29085738d6201da2aec51b041d00b6179802c841f0f342ae412d8d6214f471c820f1a0d00b60168595085e19ec096857308ea147c603859d8b3a16ac57f412d885e1a4432c86610d1a239c4e7812d111d15ce217867b0b5215cc2d5c32704651536348868d064e260a0e6c3270a9900b62ca842f0cce07343dd87d9005a16ac2d6c3270a8d16ae33387bb0fb210bc3408c7b0cba19cc0e78def193e1592225c6670f761f6433d800f0b3a1a02016c44b005a1a022d4c6670fa61e743dd87d90d02196c32e8673005a37bc029856510e203c4468402d8ce619744ca887b005a23522cac50b0b29165e28482f50b2d165617985950b4f142438f45a589da2c1a2d1c39d07f23a622cac2f1085e07342ca83af0b432bfc2cec6710ce60cdc43a41cd83661a443468a69039a223a2cac2f105ea133458385950716165e2528b6707f20f241c48dd507cd16562ca83af0a75165633383271d4a26ac270887e8af70c7c272457986aa21422bbc9f10b7e27b225ec3530f6512b61a5835711c910be25e81e510820e7c0f2842f0b8612b229dc8a312a109de292853a82970f241cd8eaa828f1ac429e814b1d0a051c048416f82de385c13b45758a8a1402149c293105511c627483fa88cf13a429f848308e2119a217c42f03ca13021d7c4e7075d15ce27483af879a13da1cfc3af1bae0e7c1a3447388e6170447e456b8716029a1d7c1f3075d159e23188bc8a8f151c26d84e110e515362b3854d1325159e26d84d5131d15762a288530a1911ce48185bf11fd11c623884730905156e0f289b10b7e26d22acc52b1921155e26d84d112c513261e688530a25120e5f88c5516b511ce24083cd17e214fc5ad84e9177e13221b3c47309060d9a2aac4e7094914e617185388aa71abc771436f879a0dba0cbc1970d5115462a786a48a9b13444cd45398bee35921b3c4e7099e0d9a27fca7504bd133e0578bf30a9e1312217c4cf0be613fc29c84bc86cf1abc75f83671c99045608a85450121001623f853f1dc22d6c2748bf1085e00142ba45498cba19cc3378dbd1316363c4d744c38cde130a2a3c87909be264a29dc1011c05133e26785348a6f079429b453983e2166229bc9a90b7e269a29ac1e5064e0cdc3c143db8bea11dc5f08523074a0f6c5db45339352136c4cb450f864e26a2225ca1b0895142e13f8509875a0e741a3450789ea14160f783468a0304547198da089ff079442044f98046384a27bc2f71c2513d618580fd068d13be19384ea899f0c7c26744eb86aa0d2c49244e586a60d5448f44e399622c240cd861502fa0db42dc82b91cee1862267c1e5098f18540be85b482f7069c0bd4361961232c40cd847f06c239e222acb9d08a9130e3388673133913061938880897f14f40c98d06897b079469444ad864e12b225dc5f9178512de1c181470a7a024225ac34b06aa24d2259c1f1074d12c63308498895f0d2c1aa8932895b0cdc43d447d8756166a0f2c2f103c911b657586a488cf0e5c2ba41e583ca11f4233443b90163aea1e5c6b1011211ac059846d015d0796256843b07960bf46ff81e4895b105c21d44a99d0e3034204c625081111f605e83ca805f1ac45f88b5b01120da419a802f0c5911be357824d1dc211ac78580ae88db0dd4242881888d70da430e8e4c88d30eac38f4467865e07142e08d9886e317b4688819505fa07b46cb837105f2094a0f2c1f303ca009a22ec3970af103d619780f488b7271c26a89ca88b33a540d181a7115d0dae23e846f015d02261b585430d5100fe01f80330112022c1f58df500361b6a22ac03f00660fba229c453142a136444d445389be1344452444f871e029a226c48915b910f63578ade87b73a3c6d143cb87960f6a031c5eb00c50f2e1e585bf065e) (ReplayFast.packedGroup 6 0xade13082b704b919165118a0f1b7628ca160c5ef17da0b042f1455793ba38d44a0425b84b60272251c4a3094a1a6c2ab82528c8718442d441b788ea17bc0db463994d22bfa31bc325137518d619289ac8c67069c4594631864a2632317c62311d518ae00e86068c4727144c680e313fd188605082248c330bcc1a3805f0ba1185e3348d5a8c23008c28b84070139183e054809f05d9183619b860b864a2362304cc93189e294a303c8b9107a22a44558891116a224c1dc88548c0b364c09845f9915222cc44f88b5116e224c06488ba8bc3101c221455d8bb219a42ae87ed0f3e209c5188a470a5a28e22eec6250f611766347869113c915763f686830aba1e7c2e9cc4f148117462e583468b9f1a3c34889e0849f31646bd838b049d173652b8de114a10dfe1e485b2823725344838a4f1466288c08d8a0e8337066c1bf45cb87fe2fb22e4c5c9149515962b28a0e8b9328745018a4102aa291a2e3cc4f116917161f1825e86b722dc51084dd148d07760ee88ba851f241445b8a2114720d6c14745ab871e28922ceca39191e2882111c909144a28f44fc88bb0446292a2cbc9e3144a26ec5288a3d14aa295c33b82dc8acb288c5298155149d158e7478385080a121c1f3455d948e27cc4a5834f0d0511462288c70852f0a5c14e85f10da907d627a81f5068d15661e782f705ea16a2207c8570046103a095cabd02562aca2abc511070a0d1a036c06d052d10c6291843085830b04139454d89862bfa2a4c0230036041a2a3cbe30615144602180450615043e50b810f133111e673f87171a0d115e1328478834b22a451681a511e5102e132893e86cb0aec316431188ca0052181c351060507de66281f7056b0c44185422f81e205562de857f045d05460448515031214f4157815508ae102c742802302a106261b2822a814b02941c2851082e70a1c17782b50da905267648d0907fa0524013404d809a2bfa08acdbf022902160b9808503110b1616286a680e3122403844fd8a3e0fea27bc67109aa2bfa277c54915fd13ae4bc897f13020c5c4bb44d99b0e265225fc463159d01e63ec87db0f3601e20bfc38b02fd10de1a58436897315ec57f41bf8282079a0afce37037e057a1e9c55712b213544ad4139814604e20bfc1cf009102967118e56803b383c1938337003a05fc43d401d866e0c9c00e80a510e6151c33d8233085e0f4c4188357043a0e3c43883d78a3e11c21e9c327003a02942a3867b050208ca052c0a502ff19ec694839f02fd02961938337003a1334217887b07ae029441883571a5212e41e9838b043912e641883570cce21e40d3821d07162d9c25282f310ee03a4037886e87af0c9c19b887b07ae20c41ab8327066e007443a84d510f21334217821d0716208a1ebc01d099a02960528d2886a70d4c1aa884a863f0e2c38f42e590ba136c431401d803a21020b9c5f701420b9436a8298803b0c9c00e8e0c809305cc143401d9a52007419380490d1a10bc25f83570959012618f80491a5212e400e83d6863f0c9c69484b919de0c7c275801d0d1a10bc25f44b99a520074193842f09720c7c275868d097f2bfc19b866f10f912e625c83271a5210bc1cf82f31bde0cdc14d887b10f20c5c43844b99a5209dc02443d78d6214fc24180ab05e602421cac34b06aa24b2151c6af16e10a0629084708413139c0edc4f703770f1c1a341238a9e0e52024ce0f1a52048c1eb8049064e130419b887510fa12241404123885e048c1938d2900920f5c0dd84c30d021f6c3468667066e377c42641bb89860c14113867b04fa07a400882e3155a13cc5658abf15822b0c0dd82a304121c2438181db03b20e4456c43d7864e048c6f742b7856e089201fcb9d007d048e1eb84c3085e1a043ed83271c1a1a34694850b095a199c09143c39ae60f0a0adc6af02b512b633d83371d610c5e26d8316868b0d1413f41a18d1a04620cfc51903410346068819e81131ac404442498cce0922097c691025d11e634684fc80f319a403c406f8d2201ba086c51902190136329804c88a71a3423c40bb8cd202ea222c4531d5d07e60fc84f487af007469443d59ab220d40d488f6878720bc463431180862f8a16ac355069624ba00ec01d05e60bc41a5816b864e0cdc437414786ae0d2c4194049803a01241e140a582023382024c049003a19ec0f482f3014a003c6238146814b05ac00e804903da07a417882f307aa10bc25f86810fb21dd41a580a5139a27641eb8ef4814b10bc25f86810fc21e543eb87d90d26199c22280a51bee160416a40a5869610bc4f380a5111e0c5c3b181a906222702222c34b0f36276c44489c713ae32b40d48d8b0716158c6a689bc82d700740f681e905e20bcc1ea842f097e12b414d816a87ab311c194c3570696233c19488328093007402483c385e60bc427742d589121efa024c01d05e60b545e2804885ab13340a383c306960b5426884df11110b5644384d9138d051e1ab834b1066136446f4049803a0bc417984bf002207b421780490b8a1a043ef87d70d861df425c8d51095a0f540a38445095a12fc34087d70efa1f7c36187d90f0a0d2c4c089d90b3a156416a44b9897212fe3388673069625ea25cc42f0d021f7c3eb86c30efa05ac1ea8313088b0d2c4bb8885137a12e44e143d5828e15941a5855d12f105ae22283131051)))) (q (q (ReplayFast.packedGroup 6 0xbd411c807905e200742f88129054e0adc01a82350ba22f8c1ff83a1052210c2094c01505e200742f88bc3010307a41db8081050e0bbc16d826f02520a941ff839b182d04a6293816f19d100ae55e8a7715662a8c094802a820f0e544464079802a0bc400e85f103d20bcc08384f51bd201e4309842080f30054178801d0be207a408384f5045a08e407e8c4701d2069c0e583c703b6133415382c90766153c0cd86ab0c0201e411f42a7802a0bc400e81e904b22b2c35d423f898218ec3e287c70eea1f6c340865d093636f20e5c01505e200742f881071bd219ec0f48c47001e069c17984bf0696072a083c015047e0b8c00a82f103d208e408382f504ea0054104c23905e205ae0818208820f0a9c00a82f1003a17c40f48239047e0b8416482f705ea0bcc0d382b7006a08d408385e10552133420c853b0ac6178c3008d41095a1b6c0b542a980f21b1419485a0854f0054178801d0be20a3413fc1e904720bd413ac547006a0ada11fc01505e200742f881e9053a08fc35d42538a963882116c4050c4a178a108c6991d7d07e62f882990bce179400d8408839b1ac45f884e90bba133a0d3c01505e2350c00e401585e20054144801c830b17b40fc838504a505e62fa847716fa0b9c116401585e20052080c3c5004d005600a801d05e60c3a00ac2f1002903b62c7879f0fbe01dc340409995fe01de3378671066e2292025c26b1616311200ac2f3002a1ac400e80530096148436b806b0a160264266807709c5026616a80790d8a13ba035c5210a7a38cc283802500360b2a025c01d002a014c358807900d6133415e804b0d8a2cd426084ad0cce0c9c19b816b1be6213443a809302820b4c24687c5054e18fc295845f04e9012e00e801500d613340298079016a1ac433381010982138c29f8b5b01221804108804b191101ae00e801500a601e405a806b166a12d4362854c80d7005400e8053020201e405a84ef07ae153200ac01d05e609fc00a805f086e00642d681ca8033187c00c85070b7600941c385e915ee0b3200ac01d05e60054029c61f0b6a006630f8adb0552179404c8dae802b0bcc13f8053003216b405a801d02f2033403c86670f761f4c57f87410f261ddc32e866f0ce636f463f806b11ae143c4948813136a26bc4d18c8f071a0e4445e8e37034e1b2c63d80ed08c2119429883790566074400a417980f202d42a6407980f20c9c4d885c1135d01e62e185bf064e26d200cc0b5003a1a4432c86c50aee03340bc86d90d02100403c838b15ea329c5cd8019058105e622d84d109b6275a029c2f3016a09fc33381cd055605e43e986950f3a1bf4239867d0cfe0c9c26c853309d615fc26180531322264c469892702820612261c98700ba2622239c67b08e613ba0bcc68f0d2219642e789c90aee26fc0bc89de8557065c26681cb839614d427741cb8d2212fa0cbc54503960aac34c81970121073605a84c30cf6199c25f86910f761f640e6868108e728142398667064e14dc2b3855a897f15dc19384ea84ff00741798611097e1494623827f0a221a4a25fc01d05e612fc25784bf05e6184405a8be10a6a1b1426a854c8aef27ac2bb46c58d1e1a44193897c897f0bcc36283af097d1b6e10f87c4897f199c26084ad0a6a05ac04987c5064e0cdc43c884d097e21c2362c01d05e6184408882f30d8a1356193833710f2135443a46c5816a14d42d081018d2205aa06fc5170202037a308c50b0c211af674e86a68c230074179861105ea0fe40b2c5090515053e28e814f02c915e628b84e7039512d62768164895f187c3624395864e21ec46a89951c82268216ac6b1003a12d405a84af05aa1b5c2908395062a133403b8578886f1af421b84af05aa0c5c1ca46d9864e260236bc5ef17851b461928854893f068c0d488fa88ff323c24f838f13fd063e35b847f09da14740c743ed87da363451b46cf80920e2c13446cd871e1cbc029435b916e291c52a894b1afe2832147c35b051e252a365c3551ba51ab61a589f68c8b1ab432246c9944624fc4e98cdd133115b62b684750bfd1b1e078893e8d8b310c56d85b48d7f0ea473946bd896a170c25746bb8be23b9a35ac9f9121222ec512830314791ace45a8a1f146e27bc72089008d5b0d5c483466586aa1992351c1f11b8d197e23b8b7d1bfa0b9c36088cb0cbe020a1f0c2f5056e019c1f183e1031d1a861f182b683630c944db418f831e06c42be465f80320ada2b8c10700ca0ada05fce2b017e395a058c3851b5602c422e841089ff2bfc149c631112508ee4f78265129104ee32f89c4826702bc1ba823a825704ac099813b155d021e1498087006613fa21dc57108751a7e15d891504b11a4e18481e902b30bdc0b886191b86021c04f81588d130c94343c34b11211a0e19289b88ccb0d2c49b465f931a24e466e8a0e884337d400d8023004a33cc2f585e30bca101c21081e905c609b41bf822504b1108604382731c6202a4210865e8cc30874529440b9446102c4e9427b83d209ea27fc0a109fd197e0ac8d488cb70d2c4fc449583e2035a228c3870a0d0fb63f680a718fe1e7c24a405f8a0e017c2e542ed87da114413042bb85760bb232bc9991c86261232ac35506ae230a329c4070711193e50e8a2508c627ea14ccee9053108fe60f823e8c971f4c6ab86448c93323c51b464785ea) (q (ReplayFast.packedGroup 6 0x4ec1c786c880b7293c4f789b319022522021c23b149d00fe4d98a4f13de33744a4401785e21a1400b805b002a02a401f800f09e6021402181e90a710216279800f002a085407480ad008607dc0aa8dfb04e6071a021c1b301d202d4761808b064e182c318849f06f900fe00b8085015206cc00a80e90a2e010c151803f016a0b6a045c1b30555010e02d8015002e02140548517005a009407d810308860d8c250839f1d06036c2668403042a02b402181e901161a5c14c82630449022e072825907660d942a586a4808706cc10a80e9016a3b0c15580f10c61005e3428239010a016c00a8215015206cc0b2800f09e61ccc6fd82c505aa1b040458017008502a60d5808585e202a402d811b010a1a1407489e3002a003c1cf8dfb058a069c1cc4085823602a402d868502063a0c07481b313c600541cf8dfb01b604840f482f5010a0914056862f034e1f9c3dd87ed04e6127c3d787c50f3e04ac1168609099a16241428a47046e2922090c0e9016a3b0c03c82ef0c0d046e054805b0d0a08e40d98015064e1ccc303860b093e18c403a830b007a38b454d8325137209944c240f19bf619a419380b5015a09cc1698815064a118c4d640a98d0a0bc400a85a7073e016c05480e9013603c40f4827481e30eec05a860700f218bc05d838f1b2612743bd86fd0c16068c6c440a9802a0e7c2d3805b047202a4093803f02c102a605d8607016a09244f182b30fde046c0d180f10df635e2030c2c100ce063a02dc2f100b60c2417a82f700c215c202dc06105ee0bc409082f5002a08e418780a90356096c203833b004e3444342806500b502a611c806105e20b34185406185ee0bd43218685015203a41848d11025217c40fc828d04c614e400a82f105ee048406d81b30bb201841398225099a04ac44188910747069c77787e6844b069c3f3872d0746089444143a3834e127c31882850c6904a6054801505e203a417a83bc815300542ec82f705e2048417a8239016a0c3c05481290616073c25184cd1d32036c6fd80ad0fda09cc3cf83a30ab904a609484a8877f1a441cc42db864e0aac30582db0c610ef603c8ec3016a168c0d982ef05550eee51788b50d66134c50f42cd8d0a00f40f881cf016a00540cc85d904921f4c3ce83870c160b346f843b7802a0a9c1c584a6859f224c45b889f11220e3c16741dd9422196c51281dd1bc628f2143c8b5146e27bc50f824709160a1a055c6b1015508be44889f3138a274c4f788e9045e27e20b8c5d9049219943f786950ef21cd4364847f0c9105a634a81310e6a1b22079c6af02d205c4048869b01a203ca1d1c3870352291c2e98a4a870f22ec2e388b6846319ac118889e854b37ec00780ad070e0d2c13741f5842a07d415283a1852222d2152c215054a09bc2de834b0c0a28821ccc631089e0e561928998870f0924279800f0bf202b42e482730c6206a45358284870b26144d9892b134a322c4dc40bb8bb2286450b8a21143e1b2456a8735017508c63358a191446043c4fd83f314c9015617185f7155a08c402a86d4839724ec22285bd03950de629e8e3303010d5e2c88c590afe294a153cdfb054e164a162c883112622dc454889f0cee15fc2448190848b22ec44988b7115222ac45988b9091a14b41224225959a22420aac8bb112622dc44f81551169039611280e505890ca60d9860b093e0c9c03a8aa1153a162c54c43278da224aa177c62f0366182c16dc49f07750b56318860b093e2a7c55380750d8d05860cc862b0332046c48382d511e1046e32a81a3059a046c50c893f13f6274c56a83f3028201d40b042d58bb20b3446c890511d6240447988f50cee134c16e42cd81e2000403c80750c450b060c784ed02710ade2b480908567230c483890503062402158c9050b7a2402155c855112620f41de88b2855324044d98a3701c627ba153c0ad04e737ec2de89b7064a22da038c0711b6a092414882a50466111412886770afe117c139826b0c061f146448d390eea0d2c5138c8d13a50a966da82490aca09bc2c0834b0f761f4c3f3822d0f8a1ddc3d78cff08fe08dc4fd4291943e28bc4f78d9309a60a1e1a5813084e736d451d86ad15aa2b72137c9f3138a05544e94247943e13745204071912622a444f88b900e222d211fc54306d908b61338660842b1a4434689f683eb165c50841cb943e282451b8a4f149a364c12241c78c8a160412481a70f761f9c10e87c50f5e33fc11b88eb13f6108c27f40918122063435440438242003c02140ab89062fc429f80ab1759058e0b1849f0c65031e30986af0c9a031c2f141a786ae0d2c47441818d6212dc742416f9272252c49f81551291036e0d98669145e0f5445a80db136504a61d18494815b18dc45d40a984e62bdc05480ad0c4e091c3554061921227e403088ba824f045c49d86b48223177c35e41078d2a1c8439a881f126e2b344954079926e215449588c301c6250a030c9bb01c628f202dc1b3001e17e4021c4f3024d00ae448835f1105005633d801504fa0bc40f4801d0be201e415885990c3e060411e82390222104c5e18cf300c2112c0fa8347046a01fc02181b31b9213cc0078e83001600ac08385c3038e016a088c01503d20bc400e85f100f2085430f82b11d7a3b1c1df811108a235941708b8f0a960e6435281930d32143203cc01503d2) (ReplayFast.packedGroup 6 0x92405a85d9044601a414789210fa5020e00f80170106146468485451826064c17a809f0d3e1aaa041c04f002a005c048801f00aa092405a85d900da088c14787d30fda1e7436180690b7a335c1c5830b0136020c2a480171b9a2b3c300845f0856025c21986970bde11b204bc09b0d3203942a886a70a8e0db415c803504ad01a645a82470d6501562748054809f007c5f08016803f005405a801700d202b4193801f09e6003c027819f013a141404b409d81d2026c741810d04f2021c205889f021e2ac204bc017033e146417b8347013a01941d480471d1e10941f4404f802a01a4048801f001e02d42ec80ab039e0c2c07486051be1007e0348091016a005c04b81cf03c6007c0cf804e803f005c29180151bf619a405682730bb2185c1db857f01d2116400f4097802e148c00a8069012202b46fd8327016a0c2c074809701be100458384cd042a19a472287ef05661e4c37d815f148e060c524409780d20c2c0818015012237ec33480ad04e60c9c00a85d9016a1a5439a87ef0df603a400b86cb0256180c30c82b313ee28ec2cf8a4880d3005404880b5002e1ac404b80a9039e11d4055853d064201a2055c2490bb20eec0938aed189e06c41c340a9802e025c358851f08ea0f84185809b0a92020c0db842b03561044575845c81071b046cd803b04ae188404140978b4a005a048c4b3002d021e10a866b0fce1ebc14f8a3113ba0234519408585ee0272038c90713ee28ec5118e41117101b6427803280d72d6c5f8853f0c3a0db40c6811e80d338e41cb80970c5a1a9202ac51f0ae500ce4958937118624fc42a894306be0c0a00bc2f30d0a005c019823901fa03a417b82f503d2311c02a82f100d2005410a81ed00d6141c03681db078e13342ba80d080db37ec00780c90bf20d2c1cc406b81d2148435880ab03020afc0fa84cd1276049429585430a82072c1d9806d00e100ce34282f100d607bc00a81f1010a19940e7806901e200cc00b86af022a021c2838023078e0e0427c80f3099a03a40b84085806609dc00b403380d607c40e78033002a01a410a8665002e37ec334850b001e0212035c03300d2005c18580fd05ea01ac28381db078e1a841c48575081d01ae00a8017188e0c2c0748069042a1994007839f1bf60e64162403385e2005c01981ef061214846e182f706f20e0a019c0170d62148418580fd01ee0bd407284b7006601ac12c80c301ce1a9a035c069002e37a41cf85fe80d3024400b80a905e207a411c80e901fa1a1400b850705ea311c0358069002a34440ed83c7099a1a8432980d18b92055412485d9050e077413781a9069615bc3f7864f0ef211fa054c685015100ce34e803302d902a617880a9002e038407e80e900d203445b084070a0d034600b80d104920054332806b00d217643dd87ef03b60a1c3e28779099a07742ce85bd01b90386342801700d20bd417b830b03de04440e782f101a202a4035801501c1044628d85450595038612486650bb21fb43cf83871be20c941ad89bb189e26ca068c185092901ae00b852100d201ac3588de916b614fc2ee85f10c4e046c1b980e107f603f41c0843a80d301a4048c055061d01a603480a9002a0a2404882f1047203a434282a481230bc414480690152005404880e90d0a003c2fc8dfb019219941df4091851201a405480150616073c34285f91bf603243328631072a1a441c782a680d30bc400b852100d637a42f8811b01ee03f407485ed0d6201a4054812105ea04441c180e5006605b415b809101a215040d686270bd2282c64a83e6806700cc14a8256824300540e786850cca09242ec87ed02421e7c67f8387052204a441341218492176409083a082370c2c0f781588153142c00b406f899a181200bc2f3002d007e4f9890500de28e200bc01f05e2005c104827e803f005c00f86af033202a42a286a90326144c6af84cb05e20b42054c2f10152046c2948017003e0664770840d0d5e04d40f181ef01ca076c0f786af068e1a746ee85c505be0b9c32081230d4904d632382f505ee019401381db0d42377208dc01f000a005a054c2f1015205ac00b40a98236005a00fc68505e2005400f839f016a085405482490fce1ebc021872d0fde1de400b86c902760e3c09a80e9093a029c24584cd032e04ac1338a3c826b005400f80b501520e7c3fb80f08153005400f8135016a005c2bc839f023603a4761808b05e202d410a80a90cd21f9c3d7872d02760c941c2411b89ce1424252401f85e2007a06ec47f02de193c567401f802e03741448685049204d405a80150236065c266822f0d22054c3f780e91d861d9404585c9093e15bc00f864f064a1834053898d1376105420e415386160bdc12d84070675046e12480b50bb2088c147811b04ce0b3c6f88325071e263206ec01709ce054c08181bb01b9054e27384a2826b005c09a82f1015504d6178801717e22d6c16386b1041a027c0e640c993e627744e289ef13f227a406489d2825727cc4828a39044226da094ccff140a16f42d541218fde1fb43bc879f0b22198c2bf849d1441046e2ec89ef120228dc08d81530fcd046e4f7835f136503c612482150fce1fb43d7879f00860d5c67f8c4f14ae284409a8a248087293c5288a4d008636e2054c0b51412293c4f78901146e010c0a083f30315021632587e70e5a))) (q (q (ReplayFast.packedGroup 6 0x37ec053829f071e052c4fe40818ad6166a01ac015002e002c00c805f003e141c0358df10cca1ccc1858dfb039e35ac0a58292801701ac00b8033002a02040f4800b047100ae30f85f10201002e0f6824909e606cc5f18e83007600d410c800b052e20f444888b300560b240bd4081802a00cc0358df10cd60c9c0d9800f09e6069c027821500be1f4c3bb808101d2026c04b829f04f209940d28ab881030054019806b1be219ac19381a7009e08543f687b50fa61ddc02f801f0e6637ec2c080810a3202ac13285db07e20212040c1b31be2003c279829308aa308416a88a880d7142c00a801f073e37ec00b81a700d608e417b82f501be190c2d483f100be0c8c2eb406b803e059400f8015073e00cc6fd81a701d203ec08180df05ea0c241a38363033e0a4c7618329011501461bf839b079218041f5824f08be376c4a6404f80a6005a00fc2f1009e00cc00a80510a0e015400f866503d207b414d806b1bf5007e00a8033002e013c028850700aa017c6f8866b0bb2007c3e987ed01d21e743da830b039e07c46fd83c906fe18041274055802e187c1bf4051802a00cc0278df10cd617640d3805500be007c34a87e701d21cd457e823900a1015600a81a70066013c6f8866b002e1764029823901d2007a027c2f10a160054019804f073e015411c8103068e08e407482f503d2005401981a70bb237ec33486950dfa02042fe810b00e6058c305883c810300542ec805f034e37ec33487e70f5e005c149808307e60c8c6bd40558bb2017c0d38dfb0cd21f9c57e86950e6a014619380ab04ca020c66e80c3135a2d4c4cf404f802e187c029823d05ee0dfc2d4403385e2005c3588361009e12cc1e084af0122005c02784b3006616e412480150d620f0425782150cca0d8428f87ef00b61de46f8809d1b26160402880551256220c4cf82650a0e323401180e91376041c1c18da480ab1a5439a8cdd1bca2502028c015015500ce02780170d620f04257801509660154124808100a23854019406f93ee38ec45c890701c628ea02ac5a5009d014633282150d2a1cd404e80ab04ca0322027c017002a01540f4823903da03a4028806f042a072462382490742013c34386ad069616044ee89d3138a261424484d30cf20642027c2150fce1fbc3bc809d0b0237c46c98605009e1efc119838f0cf227f2028c6b10c3e3b44156805104da08fa037c01700aa169c00a81ab0bb208e407482f503d21ac405c8547007600d410c82970766150c156810b034e1a6c6f8806f024902761418e3a80ab005c1b080b9002a199402981c9081a02746f485ff03e2166c1a2830b08f20e2c074823100a9027600a8017073e014c31580ab064a020c306892b131a26cc4dc83b9133d024615e856d025901ae6f88293071e003c6c9809109321dcc03540918bb2364c63f8d8f0716166c6fd406b8d0e0d2c4ee89e513d22be44c2405f8d0622e200bc685002d00fe34786911115005e1798016803f003c3f786050efe266444f8a17143a2be450c40178152005c02f829b05e202a40488249002e007c01f805f0a4e0054332821500d60c2c07480fd05ea05240ed84cd010f05a46f8848b010501ae05480910492005c00f843d00be00543328215039e1f4c3f3879d0f5e02ac1c38325125626dc4dd808d137100fe054801700be0a6c178801500be005c00f843d015201ac0488df1007e03a43328215013a0204056800f010e0c9a04ecdf11b2604c411982290889020e4d283251155020623a812c80d7005400b801f087a017c3328215015212cc124830b0a0e073c03583fd186204fc01f80430fa61f9c3ce872d013a313c0f389b6808727e44a78117067e295a01fc03f0e62010a035c2490cca085405d8d9301a21f4c041808106be1e742ab806b06ae19e42c34081936e26ec18e899e80bf007c00b86d70102017a054c0170b72007a035c6090b99007e00b801f0d5e17d403581e9155a0b8c06982f5057e031c14e406b85e2007c00b86af0bea34cc03540718c2635c2035c01f0d4602a4058801700d602d400a806d1ae211dc300861300e21afc0ed407180d20924266807101b7107c05540d9849208544e9899908160e8a068c5d90492293450f89b3007e293c6c98677179902c605880a909e6007c357801716fa35c423b861b026e1afc12a85468163007c00b847b025a147c357865f1ae205e430980b08153007c1ed8016813f0aa445a40838bb227cc4c289d313ca15fc33b8b5e803f007c00b85fd1786020c10482f5047207a41788274810708e407482f503d20bc400b80151d0606cc05480830536151c279800f021a00d400585d9028e22a414f889e8107005417880ad1bf63a0c06d801704fa104c113830509260fe41bd819f0156020c34383510c19020e2ec80830fda1a543f7879f0e6a1e2404f826900620e4c3a6870503b206f4064c3430187176442483a302822362055c985064a2242054c3b103ed020e2ec87ed0d2a1e7c39a8082813f24145188a391c9e291a04ec9f313de313c4fc409793a6277441289e8810702740958083012d027648489f9022e036451e4083989e020c15840978256025c4138900812f04ac413808393de26cc0df8a3680ab17643e986950eee1cd4364804f9b26127200fc2f1002e0054048801f009e020c0e781ef00aa025c0cf8346812f) (ReplayFast.packedGroup 6 0xcac2738be1002600ec02382e3011a084c5a840138cf600445f0841b09ce0cac0f281d5003a073c0f081eb104e02dc3d0852b0f2a004c12185f705c600fe23586af06ce1942009c4631ca1004633d832b009600fc0088dff048601dc07a8053062a106c009834080ef012c01f851d0cf60cac6ff84ed0135012e03b803f0cf60cac0f28011009603d4029831300f6106a025c449009600fc33d832b0e3e011c1ce8340809700fc2bf85a5003a073c0f2867b05f2021201fc03f0cf60cac6ff841705fa082a01fc04303ca19ec195803f01ea0c5c20d855300b619ec2798a6b00ee02540d981d502122bfc55e815d155500fe02d867b065600fc17185530892079402d8caf0fbe1e943ec879b0afe01dc33d832b0b1a03b41c581cf04b2098400e8203018216bc1f28d84807f11240f28caf0fbe1b0c3ec879b0afe19ec19586690486313c2c681cf0716027c2fe85230092012c0ea82c3012600fc102409f8076007203fc5fd049a11ac77086af06d60ce2009c07f0752004a04ec69114dd026e21a8340812f136c65787d90fbe1e6c3b186c302fe209a047c2810016079433d808e812b19ec01a80f50486112402983130d0215fc076841b0fb21f7c0e7879b0d861b3a03dc51f006a17f40f286b101ea090c22480530d021f643ef87630d860e2c009804b00f6006c161409183ca19ec1988084811f03d420d8317008501f619783d28077002c0f2867b0486112420d857f0cde010c231807d099a139c34080ed0fb21f7c0e787610d8600ec13582c280fb011c17d808c808f01f40f58065075a03fc023408d81f20302042c8c50c2e1a44102405b865e0c0202cc2e509be13844ad403f84e2016403f85cb05fd007602d82f10016007433d803f0385016e00e803f10c901463098b5a807f0214178803f00b6021201fc02b007e19ec20d403f810a0bc401f81b3010a079433d81d506560cbc02183c3062e03d420b84490cde0144180863880a30cbc19b81e50cce139c02888610d1e1a5464386fd0716129417c80e90b3e29ba01fc03f010a00ac0d58b350cf6075428e8667066e0cbc42f8861091a13b4092852b00db01b4045c2f910b1006e044801b0d4a1a9c2a08438807f02140f2867b0cce00ac07a832b066e020c2668053082e0af41988449007e0052043c5eb18f90216420867b00163672041c38f00650206246806c80f3187c5ad40738a2e0292037c68d05b9008e0118b4c80db0d44097406b85f6077a01dc5f1042e015c1648601053a01cc62083f10bc50076760803b003a00ac33d832b00d3371c754821b1b52097406582ba807700ec2cd4043865e36da01dc3ab005619ec01d80431a760caa021c0430076035c00e802b0cce03d42248d9f09be0be402a84e50fda1ed41978119109607140468858808700ec00e802b0cf60cac69d802b089219bc21780d705f201542728afe80773b041c5802b008615ec034803b01e901a6015842f00d1010e021802b0a4201ac238805280d70e2c015842f00d61394034406b85f20072034c03301e9017e29e8348808711f4021405b85f2231202ac32f12a5014617c857880873b0402140338cce00cc3ec86810cb23702019c7750065010e021802b00a2014e197842c80a300ac07a8d11117e10bc02740439a2200ac45f842f01ea010c01d804f809a1a3441c82a0809b2bfc026866f0129010e68884670056007433d85f308de0caa01dc4db09be3b1201bc68d058500d6338866f088d005e2768016805b0a2c014c029005900ce25887ba805719ec007401d9a220072012c5150a19003e178800e8047002c0fe401f8a2a11c200dc6270c4a02ba00cc4910d71005e19a857c802b0e3c643400f80160ccc420800b85e61a14007800b07b2005a007c0170016003c2a28019032e005400d820f0a920e7c1e684c9033a132c34583eb1d8e358200dc545002e156405f84ca8033151400b8507079e140200ac00b001e151400b819706160bdc0f7833b079e132c1b781c1023a023c108400f802e002c00a85d9003603a400c81e903da0bd4263800f0492007c011850700aa16541e7827b099a16cc207860107120e2c1f1865704c20b2434487ed014e1b0c512864f0c79008e00d8019003e003c00b84c705ea07a400585490a8e0ad411a803b04320f342d982971d8e0fac31482e10536121a00fc01700162fc429f8b2516c9006600d80e9002a176400580170cca003c00f80190a0e1654266839f0492021a00fc01f002a003c332801b01d21764036809b02ae06cc0278279073e092406c86950fce1fbc39a8afd0ef202ac02f82650106030c0f38ab5091613ec5da8c8e803f006c074800b002e00545ad8b3500a618041cf828100f2199404f824901b601ba00dc0150bb2002c00b82390e661994007824902fa1f4c3f686950f3a1ed439a801b0032141c185805b0d9216541e781cf008613341f685b7071e00dc028813a8037003c00a801b04721ccc00b800b0cca01b403480ab079a014c02f82651ada114a00dc2390016005c6ec8b5b17e21ac4106860f05ee066c1e785b106760962007c00b075e005a005c68505e2005c00f803300d6002c28380250046006c2638253001e07a4015817309e60dfc1e483a50c520bb403380ae801f005400b800b0066007c2838019042a1994035800f1be200d407483090102)) (q (ReplayFast.packedGroup 6 0x1c342866d00160dc41ec82f9001b1a14023824100b20064006801c8017000c6aa4007801636c4342800b002a25d4491897105a625a4436801309ae06a408c82f91c3e25546dc80070f6e073c3ca83a71dee255a00ac00b1b621a140058d470cda090402c80190022004e2f6806a8023007417c800d8c06160c22b82048017000c34281b4801307cc10d8e7506810016342800e80071a14007868506561a14001800b069600ea001c68500060024002800d0016005c001800900222fc41b48b5b00720f640044011809a01e40288019004e15fc00f896b091611c4140851f00450026006800b002e0134001802100121adc00880190cea022423580b306ea02bc2428087003a004c4b58b7d00ce106c09c84cd00dd004e04486b700be2df40a840118012000c04480b903f618542134009801a002c00b804d000609040128019004e002400e86030d1a19a40c3821d0bae0054644805907160fc420d845f04950026006800b0042009400c857f004e005c026848900061ac4044801b01420cd4004896b0d1e004a004c6b10036028c050800d0016013429e822b06e603bc0048010804b003400580210006161417d82e91bfe022417c80b903f60f7420b8335015e3bc468080cf05c238e473d8411085600a200bc003166a0be40018025002e11ac059806109da10a200bc00d0006009400580190482009c25a896b002e0074301802b0b4a106a015c31f05ad005e006800b0042000c01284b512d6090404486b10032081400d8017091a1ac428e800b03aa050427682070e3e14ac1c584fb0f3209a200bc0a10a3a06bc00b4025801a002c102802100060ba400e8581004a003400181fb017202242d28029801625ac246801d040a19a420d802908820752014c96b07e6081419e831b00b10096157853d04560094300816706ba04fc1f885d50da61ee2001c2f90005008e07780118d9a106a001c00d001600a400e8023040a1a44008804d000600ac357846b049a3b841ba80af16fa019c20d8ed904c100ae33487bb0f8a1f9c3d787ed0032090401382670306180c738805905d6106a014c023001a002c1028011000607fc0318691009a00642bf86690482009c13380150c2e1a543dd838b0836073c37e87c50bde03344b580291a4a125c0eb859f00b201240ea4029809a122c33487bb0f8a1e4c3f38afd0fa61ddc00a841b04ce0e441c6838b0afe185c24d802b01d203bc408880d10da0c340bb8175035203ac02c85310a5e15bc0e883108047003400582050d2200440018019001a002c0268021002719d42bf86690899004617c80130b0a0044126846b1dc202bc1ba84e706ce019c01f8261087e17dc0114011802600340058011176e01c46b883f105b20072008c00d0016004c235802103fe19a42c2841b00c6007410a87e715fa0044564896a8023002c018802d005201cc008814d0a0500c609e800b02b6094c1fa8132804325a419688a880270be4009800d0016000c013824103fe2f84273841b08c6002c33482050d221eec64488150f260ddc58080d50a560c64262401385f2004a00cc8b7065a25c2009c00d0016000c0138241092607fc33482050d221f4c3f387bb0f3a1ebc3c9801912e225a44368267104e135c0d4838b006215bc77b855f07ee117c20d896b194a004a00cc6690d221f9c396832d1a2e22a440188b70afe099c33a802108c60062013c241009616f419688b680070f64001401d9a9e0462001c2f905f637fc00e84f300060bf401340038436019412f825d0b6a07ac022800307dd00766ff8341001a002c10d866900ca010412f825d0a2e148c29282c9039e07ac2ec801d03aa044c02cc855065a248a020c21b00ca0eb4020825c809b374444f404b92ea16f44b84047808e248c1a78954808f0d641a68936803316f42bf86750c2e00c40e98c9b091e0062015c617060e04c2010c6690fde20543ca83770ac22b74255856e803b27f450188eb138a27fc29680808023145c09e83b4801b00ac2c28011001a012c026802101ea22fc0f2832f066e212c02384cd09fa03d433d81d5117e161400e841b039e2ec401e8075071e29842c940478cf6020c1eb841a80433ae464b810500420804023404f88362f8407a404d8022012c45f800d065e0cdc42f8671009a014c33d800d0022012c45f832f066e217c338804d099a0754334851d029e0494430852b091a01b2026c1e515fe1a3c348886103122162025c00d009a0a04008832f066e0d4c029804a809b003403b871e8097217c33881e515fe1a44045400d808619ec03d81b3002222fc025832b03ca0cbc19b83c3001a03d402c8317127a106c0e78417009a013c34780cd10c100361978337109619ec0ea88bf0b0a2f8400e841b007a01d4006802301d20eb42aa407b80220cbc19b83530cf60cac0f2807b00b224f40e782f9082e02740a1844880f7012c68a8077873a0eb41a0404b865e0cdc008884b00b6079442f86710d021f641e8808a802300ac008404797c20072009caf50231004633d832b00220f64009801109d213f42248047002619ec19580110afe023c00e81cf0121011e0098b350021004e008867b06560f6402181e50cf6112400980f5062e136c20d804b0486025c023404b80fe0042023c67b03aa079465787d9043e00ee17c82048027112402180110cf6) (ReplayFast.packedGroup 4 0xd0a003c6ce80050002000c2fd806a8007000c34281b88003000433d800700060cac43283cb001600241b8802e8017000400580070006219433d832b03ca00342348db101ea0be41aa803301320e2c0ca8054801b11a4029400b865e3812000c001000e13c41954009801201a2000c00d000e002c2788b3509760a04000400d8016001c1e5800b1b62001c00584f100420034026801900b209046988d470d6212ec000852105f208143488011003617b424081af04a2386a000c41b00b2075408480ef000100360058469000d002e003800309e206d2000c07500021b04062803d04c1001e00386850655001e0038043000e002c23586af00263b841268375015e05140064013801602f400580070006018c25e83df03ca00dc27b400b800e0794342800b002636c41b882f90af60154333824308920b0c33787bb0c0601743e28057009d002e0098db10d0a001c009803503ca002c00a807d03ca13cc5358aff05f2139200ac0350756016c0ca81a10971004e003800d80062192005c32f000f1a140ff80070d0a000c00580bd12dd002e00380bd0d0a002a003c00700261a14001896f07b225c41b8811912ea248c17c8e1f1b721ee4390800d1a621f040e7847c8027))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25519 : (runProg 6 (evenMask 217) (s25519,get4 s25519 0) p25519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h64 h69 h76 h89 h94 h96 h100 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s25519 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4031 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z915,Z5733,Z915,Z915⟩,Z1905,Z2825⟩,⟨⟨Z293,(R Z4810 u76 76),Z293,Z293⟩,⟨Z1078,Z6888,Z1078,Z1078⟩,(R u100 Z2074 100),(R Z3092 u64 64)⟩,⟨⟨Z485,Z5045,Z485,Z485⟩,(R u121 (R u89 Z1280 89) 121),Z2321,Z3488⟩,⟨⟨(R u7 Z720 7),Z5425,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u1 Z1672 1),(R u57 Z2512 57),Z3732⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4631,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z967,Z5781,Z967,Z967⟩,Z1951,Z2863⟩,⟨⟨(R u71 Z321 71),(R Z4869 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R Z6944 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2183 u105 105) u122 122),(R u127 Z3246 127)⟩,⟨⟨(R Z543 u76 76),Z5202,(R Z543 u76 76),(R Z543 u76 76)⟩,(R u28 Z1398 28),(R u126 Z2390 126),Z3534⟩,⟨⟨(R u32 Z768 32),Z5482,(R u32 Z768 32),(R u32 Z768 32)⟩,Z1743,Z2613,Z3782⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4753 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z984 28),Z5841,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u7 Z1992 7),Z2908⟩,⟨⟨(R u71 Z361 71),Z4923,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),(R Z7628 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2233,Z3326⟩,⟨⟨Z609,Z5283,Z609,Z609⟩,(R Z1470 u25 25),(R u127 Z2435 127),Z3615⟩,⟨⟨(R u1 Z827 1),Z5538,(R u1 Z827 1),(R u1 Z827 1)⟩,(R Z1789 u36 36),Z2671,Z3824⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4791 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1022 u92 92) u116 116),Z6071,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,Z2038,(R u57 Z2943 57)⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z4971,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,Z1220,Z2261,Z3422⟩,⟨⟨(R Z676 u46 46),Z5380,(R Z676 u46 46),(R Z676 u46 46)⟩,(R Z1579 u63 63),(R (R Z2478 u46 46) u64 64),Z3672⟩,⟨⟨Z891,Z5560,Z891,Z891⟩,(R u100 Z1857 100),Z2761,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4235,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z938,Z5741,Z938,Z938⟩,(R Z1919 u69 69),(R Z2847 u63 63)⟩,⟨⟨(R Z297 u69 69),(R Z4817 u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1100 u54 54),Z6893,(R Z1100 u54 54),(R Z1100 u54 54)⟩,(R u57 Z2086 57),(R (R (R (R Z3121 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨(R Z489 u76 76),Z5054,(R Z489 u76 76),(R Z489 u76 76)⟩,(R u89 Z1322 89),Z2336,Z3500⟩,⟨⟨(R u71 Z733 71),Z5457,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1706 u105 105) u113 113),Z2570,Z3739⟩⟩,⟨⟨⟨Z35,Z4699,Z35,Z35⟩,⟨(R u28 Z972 28),Z5796,(R u28 Z972 28),(R u28 Z972 28)⟩,Z1971,(R u127 Z2868 127)⟩,⟨⟨(R u71 Z330 71),(R Z4874 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),Z7158,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2189,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨Z551,Z5217,Z551,Z551⟩,(R u28 Z1404 28),Z2396,Z3550⟩,⟨⟨(R u32 Z777 32),Z5489,(R u32 Z777 32),(R u32 Z777 32)⟩,(R u100 Z1751 100),Z2621,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4766 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z988 28),Z5848,(R u28 Z988 28),(R u28 Z988 28)⟩,(R u7 Z1997 7),(R Z2926 u116 116)⟩,⟨⟨(R u71 Z365 71),Z4947,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1182,(R Z2240 u123 123),Z3352⟩,⟨⟨Z632,Z5301,Z632,Z632⟩,Z1487,(R u127 Z2441 127),Z3633⟩,⟨⟨(R u65 Z849 65),Z5543,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u100 Z1794 100),(R Z2690 u36 36),Z3829⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4795 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1046,(R Z6343 u116 116),Z1046,Z1046⟩,(R Z2053 u36 36),(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z440,Z4977,Z440,Z440⟩,(R Z1229 u96 96),(R u100 Z2273 100),Z3430⟩,⟨⟨(R Z699 u94 94),Z5388,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u127 Z1597 127),Z2487,Z3689⟩,⟨⟨Z901,Z5570,Z901,Z901⟩,(R u100 Z1866 100),(R (R Z2771 u113 113) u125 125),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4307,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,Z5750,Z943,Z943⟩,(R Z1923 u69 69),Z2852⟩,⟨⟨(R u7 Z306 7),(R Z4824 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,Z6897,Z1105,Z1105⟩,(R u57 Z2099 57),(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z514,Z5086,Z514,Z514⟩,(R u28 Z1347 28),(R (R Z2346 u105 105) u125 125),Z3506⟩,⟨⟨(R u71 Z742 71),Z5465,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1732,(R Z2585 u54 54),Z3757⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4736 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z976,Z5809,Z976,Z976⟩,Z1975,Z2884⟩,⟨⟨Z334,(R Z4886 u76 76),Z334,Z334⟩,⟨(R u7 Z1148 7),Z7234,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2198,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z555,Z5228,Z555,Z555⟩,(R u28 Z1410 28),Z2405,Z3594⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5496,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,Z1755,Z2658,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4775 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z999,Z5860,Z999,Z999⟩,(R u71 Z2013 71),(R Z2930 u116 116)⟩,⟨⟨(R u71 Z369 71),Z4955,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1195,Z2245,Z3359⟩,⟨⟨(R Z646 u69 69),Z5325,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u62 Z1510 62),Z2449,Z3644⟩,⟨⟨Z871,Z5548,Z871,Z871⟩,Z1817,Z2735,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4802 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1058,Z6749,Z1058,Z1058⟩,(R u100 Z2061 100),(R u57 Z3021 57)⟩,⟨⟨Z453,Z5019,Z453,Z453⟩,(R u121 (R u89 Z1265 89) 121),(R u100 Z2285 100),Z3446⟩,⟨⟨(R Z704 u94 94),Z5410,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u32 (R u28 Z1612 28) 32),Z2498,Z3696⟩,⟨⟨Z905,Z5578,Z905,Z905⟩,Z1871,(R u126 Z2807 126),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4403,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,Z5766,Z950,Z950⟩,Z1931,Z2858⟩,⟨⟨(R u7 Z316 7),(R Z4862 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1124 u94 94),Z6932,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R Z2157 u46 46),(R u126 Z3202 126)⟩,⟨⟨Z519,Z5173,Z519,Z519⟩,(R u89 Z1379 89),(R u126 Z2382 126),Z3524⟩,⟨⟨(R u71 Z749 71),Z5471,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1738 u36 36),(R (R (R Z2608 u113 113) u116 116) u122 122),Z3775⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4747 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z980,Z5830,Z980,Z980⟩,(R u7 Z1984 7),(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u7 Z341 7),(R Z4899 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),Z7430,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2212,Z3317⟩,⟨⟨Z564,Z5266,Z564,Z564⟩,Z1447,(R Z2426 u63 63),Z3609⟩,⟨⟨Z811,Z5504,Z811,Z811⟩,Z1765,(R (R Z2664 u116 116) u123 123),Z3809⟩⟩,⟨⟨⟨Z141,(R Z4785 u76 76),Z141,Z141⟩,⟨(R (R Z1018 u92 92) u116 116),Z6029,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R u71 Z2021 71),(R u57 Z2938 57)⟩,⟨⟨(R u1 Z389 1),Z4964,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1205,Z2252,Z3385⟩,⟨⟨(R Z651 u69 69),Z5373,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u62 Z1518 62),Z2463,Z3651⟩,⟨⟨Z885,Z5553,Z885,Z885⟩,(R u100 Z1849 100),(R Z2743 u54 54),Z3859⟩⟩,⟨⟨⟨Z287,(R Z4806 u76 76),Z287,Z287⟩,⟨(R Z1074 u69 69),Z6884,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u100 Z2069 100),(R u57 Z3034 57)⟩,⟨⟨Z473,Z5037,Z473,Z473⟩,(R u121 (R u89 Z1274 89) 121),(R Z2316 u46 46),Z3455⟩,⟨⟨(R u7 Z713 7),Z5421,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R u32 Z1630 32) u64 64),Z2504,Z3713⟩,⟨⟨Z910,Z5584,Z910,Z910⟩,Z1894,(R u126 Z2815 126),(R Z3979 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4041 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,Z5736,Z917,Z917⟩,Z1908,Z2826⟩,⟨⟨(R Z294 u69 69),(R Z4811 u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1081,Z6889,Z1081,Z1081⟩,(R u100 Z2075 100),(R (R (R Z3118 u116 116) u122 122) u123 123)⟩,⟨⟨Z486,Z5048,Z486,Z486⟩,(R u89 Z1282 89),Z2323,Z3489⟩,⟨⟨(R u7 Z722 7),Z5427,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u65 Z1689 65),(R u57 Z2518 57),Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4655,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z968,Z5784,Z968,Z968⟩,Z1952,Z2864⟩,⟨⟨(R u71 Z322 71),(R Z4870 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R Z7032 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2185 u105 105) u122 122),(R u127 Z3257 127)⟩,⟨⟨(R Z544 u76 76),Z5206,(R Z544 u76 76),(R Z544 u76 76)⟩,(R u32 (R u28 Z1399 28) 32),(R u126 Z2391 126),Z3545⟩,⟨⟨(R u32 Z770 32),Z5483,(R u32 Z770 32),(R u32 Z770 32)⟩,Z1746,Z2616,Z3783⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4761 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z985 28),Z5843,(R u28 Z985 28),(R u28 Z985 28)⟩,(R u7 Z1993 7),Z2913⟩,⟨⟨(R u71 Z362 71),Z4935,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R Z7728 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2236 u105 105) u123 123),Z3335⟩,⟨⟨Z620,Z5290,Z620,Z620⟩,(R Z1472 u25 25),(R u127 Z2437 127),Z3619⟩,⟨⟨(R u65 Z840 65),Z5539,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1790 u36 36),Z2677,Z3825⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4792 u76 76),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1023,Z6173,Z1023,Z1023⟩,Z2044,(R u57 Z2945 57)⟩,⟨⟨(R u65 Z424 65),Z4972,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1221,(R Z2267 u36 36),Z3425⟩,⟨⟨(R Z678 u46 46),Z5383,(R Z678 u46 46),(R Z678 u46 46)⟩,Z1591,(R (R Z2480 u46 46) u64 64),Z3675⟩,⟨⟨Z892,Z5562,Z892,Z892⟩,(R u100 Z1859 100),(R (R Z2766 u113 113) u125 125),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4295,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z940,Z5744,Z940,Z940⟩,(R Z1920 u69 69),Z2848⟩,⟨⟨(R Z298 u69 69),(R Z4818 u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1101 u54 54),Z6894,(R Z1101 u54 54),(R Z1101 u54 54)⟩,(R u57 Z2089 57),(R (R (R Z3123 u92 92) u116 116) u122 122)⟩,⟨⟨(R Z492 u76 76),Z5067,(R Z492 u76 76),(R Z492 u76 76)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z2342 u105 105) u125 125),Z3501⟩,⟨⟨(R u71 Z736 71),Z5459,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1712,Z2576,Z3750⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4703,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,Z5799,Z973,Z973⟩,Z1972,(R u127 Z2869 127)⟩,⟨⟨(R u71 Z331 71),(R Z4881 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R Z7168 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2190,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R u28 Z552 28),Z5220,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u32 (R u28 Z1405 28) 32),Z2401,Z3551⟩,⟨⟨Z780,Z5490,Z780,Z780⟩,(R u100 Z1752 100),Z2623,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4768 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z989,Z5850,Z989,Z989⟩,(R u71 Z2007 71),(R Z2927 u116 116)⟩,⟨⟨(R u71 Z366 71),Z4948,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u32 Z1191 32),(R (R Z2241 u105 105) u123 123),Z3353⟩,⟨⟨Z635,Z5305,Z635,Z635⟩,(R u62 (R u32 Z1504 32) 62),(R u127 Z2443 127),Z3635⟩,⟨⟨(R u89 (R u65 Z851 65) 89),Z5544,(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,(R u100 Z1797 100),(R Z2691 u36 36),Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4796 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R Z6695 u116 116),Z1049,Z1049⟩,(R Z2055 u36 36),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z444,Z5010,Z444,Z444⟩,Z1231,Z2274,Z3441⟩,⟨⟨(R Z701 u94 94),Z5395,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u127 Z1598 127),Z2489,Z3690⟩,⟨⟨Z902,Z5572,Z902,Z902⟩,(R (R u100 Z1867 100) u116 116),(R u126 Z2800 126),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4349,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z945,Z5754,Z945,Z945⟩,Z1924,(R u127 Z2853 127)⟩,⟨⟨(R u7 Z308 7),(R Z4857 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1114,Z6898,Z1114,Z1114⟩,Z2136,(R u62 Z3183 62)⟩,⟨⟨Z515,Z5096,Z515,Z515⟩,(R u28 Z1349 28),(R (R Z2347 u105 105) u125 125),Z3517⟩,⟨⟨(R u71 Z745 71),Z5466,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1734 u36 36),(R Z2586 u54 54),Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4737 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z977,Z5812,Z977,Z977⟩,Z1976,Z2885⟩,⟨⟨(R u7 Z335 7),(R Z4887 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R Z7288 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2200,(R u126 Z3301 126)⟩,⟨⟨(R u28 Z556 28),Z5229,(R u28 Z556 28),(R u28 Z556 28)⟩,(R u32 (R u28 Z1411 28) 32),Z2408,Z3595⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5497,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,Z1756,(R (R (R Z2660 u113 113) u116 116) u123 123),Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4777 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1002,Z5864,Z1002,Z1002⟩,(R u71 Z2016 71),(R u57 Z2933 57)⟩,⟨⟨(R u71 Z370 71),Z4956,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u32 Z1197 32),Z2246,Z3375⟩,⟨⟨(R Z647 u69 69),Z5336,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u62 (R u32 Z1513 32) 62),Z2454,Z3645⟩,⟨⟨Z873,Z5549,Z873,Z873⟩,(R u100 Z1845 100),Z2738,Z3841⟩⟩,⟨⟨⟨Z247,(R Z4803 u76 76),Z247,Z247⟩,⟨(R Z1070 u69 69),Z6760,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u100 Z2062 100),(R u57 Z3022 57)⟩,⟨⟨Z456,Z5027,Z456,Z456⟩,(R u121 (R u89 Z1268 89) 121),(R Z2291 u76 76),Z3447⟩,⟨⟨Z705,Z5413,Z705,Z705⟩,(R u32 Z1614 32),Z2501,Z3707⟩,⟨⟨Z906,Z5579,Z906,Z906⟩,Z1879,(R u126 Z2809 126),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4535,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z952,Z5768,Z952,Z952⟩,Z1937,(R u127 Z2859 127)⟩,⟨⟨(R u7 Z317 7),(R Z4863 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1127 u94 94),Z6934,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2159 u46 46),(R u126 Z3207 126)⟩,⟨⟨Z535,Z5181,Z535,Z535⟩,Z1384,(R u126 Z2384 126),Z3525⟩,⟨⟨(R u71 Z751 71),Z5474,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u100 Z1739 100),(R (R (R Z2610 u113 113) u116 116) u122 122),Z3776⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4748 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z981 28),Z5833,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u7 Z1986 7),(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u7 Z342 7),(R Z4901 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),Z7464,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2220,Z3318⟩,⟨⟨(R u28 Z565 28),Z5268,(R u28 Z565 28),(R u28 Z565 28)⟩,Z1450,(R Z2427 u63 63),Z3610⟩,⟨⟨(R u1 Z814 1),Z5506,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1779,(R (R Z2665 u113 113) u123 123),Z3818⟩⟩,⟨⟨⟨Z162,(R Z4788 u76 76),Z162,Z162⟩,⟨(R Z1019 u116 116),Z6031,(R Z1019 u116 116),(R Z1019 u116 116)⟩,(R u71 Z2022 71),(R u57 Z2939 57)⟩,⟨⟨(R u1 Z398 1),Z4968,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1209,Z2254,Z3386⟩,⟨⟨Z652,Z5375,Z652,Z652⟩,(R u62 Z1520 62),Z2472,Z3663⟩,⟨⟨Z886,Z5555,Z886,Z886⟩,(R u100 Z1851 100),(R Z2744 u54 54),Z3860⟩⟩,⟨⟨⟨Z289,(R Z4807 u76 76),Z289,Z289⟩,⟨(R Z1075 u69 69),Z6885,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2070,Z3071⟩,⟨⟨Z476,Z5040,Z476,Z476⟩,(R u121 (R u89 Z1276 89) 121),(R Z2318 u46 46),Z3456⟩,⟨⟨(R u7 Z714 7),Z5422,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1659,Z2505,Z3715⟩,⟨⟨Z911,Z5715,Z911,Z911⟩,Z1897,(R u126 Z2816 126),(R Z3986 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4042 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,Z5738,Z924,Z924⟩,Z1909,Z2832⟩,⟨⟨(R Z295 u69 69),(R Z4815 u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1087,Z6890,Z1087,Z1087⟩,Z2076,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨(R Z487 u76 76),Z5049,(R Z487 u76 76),(R Z487 u76 76)⟩,Z1288,Z2325,Z3495⟩,⟨⟨(R u7 Z723 7),Z5429,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u65 Z1692 65),Z2560,Z3735⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4675,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,Z5786,Z969,Z969⟩,Z1954,(R u127 Z2865 127)⟩,⟨⟨(R u71 Z327 71),(R Z4871 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),Z7038,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2186 u105 105) u122 122),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z545,Z5208,Z545,Z545⟩,(R u32 (R u28 Z1400 28) 32),(R u126 Z2393 126),Z3546⟩,⟨⟨Z771,Z5486,Z771,Z771⟩,(R u100 Z1749 100),Z2619,Z3789⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4762 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z986,Z5844,Z986,Z986⟩,(R u7 Z1995 7),Z2914⟩,⟨⟨(R u71 Z363 71),Z4938,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),(R Z7838 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2238 u105 105) u123 123),Z3337⟩,⟨⟨Z625,Z5293,Z625,Z625⟩,(R u89 Z1484 89),(R u127 Z2439 127),Z3620⟩,⟨⟨(R u65 Z843 65),Z5540,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1791,(R Z2687 u36 36),Z3827⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4793 u76 76),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1032,Z6209,Z1032,Z1032⟩,Z2050,(R u57 (R Z2948 u25 25) 57)⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z4973,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,Z1224,Z2269,Z3427⟩,⟨⟨Z679,Z5384,Z679,Z679⟩,(R u127 Z1592 127),Z2482,Z3677⟩,⟨⟨Z894,Z5564,Z894,Z894⟩,(R u100 Z1862 100),(R (R Z2767 u113 113) u125 125),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4305,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z941,Z5745,Z941,Z941⟩,(R Z1921 u69 69),(R Z2850 u63 63)⟩,⟨⟨(R u7 Z304 7),(R Z4820 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1102 u54 54),Z6895,(R Z1102 u54 54),(R Z1102 u54 54)⟩,(R u57 Z2095 57),(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z493,Z5068,Z493,Z493⟩,Z1341,(R (R Z2344 u105 105) u125 125),Z3503⟩,⟨⟨(R u71 Z739 71),Z5462,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1720,(R Z2581 u54 54),Z3754⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4733 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z974,Z5800,Z974,Z974⟩,Z1973,Z2874⟩,⟨⟨(R u71 Z332 71),(R Z4883 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),Z7198,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2194,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z553,Z5224,Z553,Z553⟩,(R u32 (R u28 Z1406 28) 32),Z2402,Z3589⟩,⟨⟨Z788,Z5492,Z788,Z788⟩,(R u100 Z1753 100),Z2632,Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4769 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z990 28),Z5855,(R u28 Z990 28),(R u28 Z990 28)⟩,(R u71 Z2010 71),Z2928⟩,⟨⟨(R u71 Z367 71),Z4950,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u32 Z1193 32),Z2242,Z3355⟩,⟨⟨Z638,Z5308,Z638,Z638⟩,(R u62 Z1507 62),(R u127 Z2444 127),Z3639⟩,⟨⟨(R u89 (R u65 Z854 65) 89),Z5545,(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,(R u100 Z1799 100),(R Z2692 u36 36),Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4797 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,Z6713,Z1053,Z1053⟩,(R u100 Z2057 100),(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z447,Z5016,Z447,Z447⟩,(R Z1232 u96 96),(R u100 Z2279 100),Z3443⟩,⟨⟨(R Z702 u94 94),Z5401,(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1600 u96 96),Z2491,Z3691⟩,⟨⟨Z903,Z5574,Z903,Z903⟩,(R (R u100 Z1869 100) u116 116),(R u126 Z2803 126),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4351,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z947,Z5756,Z947,Z947⟩,Z1925,(R u127 Z2856 127)⟩,⟨⟨(R u7 Z314 7),(R Z4859 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1118,(R Z6899 u116 116),Z1118,Z1118⟩,Z2145,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z517,Z5100,Z517,Z517⟩,Z1358,(R u126 Z2377 126),Z3519⟩,⟨⟨(R u71 Z746 71),Z5467,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1735 u36 36),Z2605,Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4745 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z978 28),Z5814,(R u28 Z978 28),(R u28 Z978 28)⟩,Z1977,Z2888⟩,⟨⟨(R u7 Z339 7),(R Z4892 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),Z7295,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2206,(R u126 Z3302 126)⟩,⟨⟨(R u28 Z560 28),Z5232,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u32 (R u28 Z1412 28) 32),Z2412,Z3596⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5500,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,Z1758,(R (R (R Z2661 u113 113) u116 116) u123 123),Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4782 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1008,Z5866,Z1008,Z1008⟩,(R u71 Z2018 71),(R u57 Z2935 57)⟩,⟨⟨Z386,Z4960,Z386,Z386⟩,Z1198,Z2248,Z3382⟩,⟨⟨(R Z649 u69 69),Z5338,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u62 (R u32 Z1515 32) 62),Z2459,Z3647⟩,⟨⟨Z877,Z5551,Z877,Z877⟩,(R u100 Z1846 100),(R Z2740 u54 54),Z3854⟩⟩,⟨⟨⟨Z267,(R Z4804 u76 76),Z267,Z267⟩,⟨(R Z1072 u69 69),Z6789,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u100 Z2067 100),(R u57 Z3032 57)⟩,⟨⟨Z459,Z5034,Z459,Z459⟩,(R u121 (R u89 Z1270 89) 121),Z2295,Z3451⟩,⟨⟨(R u7 Z707 7),Z5415,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u32 (R u28 Z1617 28) 32),Z2502,Z3708⟩,⟨⟨Z907,Z5581,Z907,Z907⟩,Z1885,(R u126 Z2812 126),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4571,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z964,Z5772,Z964,Z964⟩,(R (R Z1948 u46 46) u54 54),(R u127 Z2860 127)⟩,⟨⟨(R u71 Z319 71),(R Z4864 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1128 u94 94),Z6938,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2161 u46 46),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R Z540 u76 76),Z5184,(R Z540 u76 76),(R Z540 u76 76)⟩,(R (R Z1392 u92 92) u123 123),(R u126 Z2386 126),Z3527⟩,⟨⟨Z754,Z5476,Z754,Z754⟩,(R u100 Z1740 100),(R (R Z2611 u113 113) u122 122),Z3778⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4749 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,Z5835,Z982,Z982⟩,(R u7 Z1987 7),(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u7 Z343 7),Z4914,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),(R Z7484 u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2222,Z3319⟩,⟨⟨(R u28 Z566 28),Z5270,(R u28 Z566 28),(R u28 Z566 28)⟩,Z1461,(R u127 Z2430 127),Z3611⟩,⟨⟨(R u1 Z817 1),Z5533,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1787 u36 36),Z2667,Z3821⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4789 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1020 u92 92) u116 116),Z6041,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,(R u71 Z2023 71),(R u57 Z2940 57)⟩,⟨⟨(R u65 Z415 65),Z4969,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1212,Z2255,Z3388⟩,⟨⟨Z664,Z5377,Z664,Z664⟩,Z1553,(R (R Z2475 u46 46) u64 64),Z3665⟩,⟨⟨Z887,Z5557,Z887,Z887⟩,(R u100 Z1853 100),Z2748,Z3861⟩⟩,⟨⟨⟨Z290,(R Z4808 u76 76),Z290,Z290⟩,⟨Z1076,Z6886,Z1076,Z1076⟩,Z2072,(R u28 Z3081 28)⟩,⟨⟨Z483,Z5042,Z483,Z483⟩,(R u121 (R u89 Z1277 89) 121),(R Z2319 u46 46),Z3458⟩,⟨⟨(R u7 Z716 7),Z5423,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u1 Z1663 1),Z2506,Z3716⟩,⟨⟨Z913,Z5723,Z913,Z913⟩,Z1902,(R u126 Z2818 126),(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4103,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,Z5740,Z935,Z935⟩,Z1914,(R Z2846 u63 63)⟩,⟨⟨(R Z296 u69 69),(R Z4816 u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1098 u54 54),Z6892,(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2080,(R (R (R Z3120 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z488 u76 76),Z5052,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u28 Z1302 28),Z2330,Z3498⟩,⟨⟨(R u7 Z725 7),Z5454,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u65 Z1698 65),Z2563,Z3738⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4695,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z970,Z5794,Z970,Z970⟩,Z1955,(R u127 Z2866 127)⟩,⟨⟨(R u71 Z329 71),(R Z4873 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),Z7078,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2187 u105 105) u122 122),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨(R u28 Z549 28),Z5212,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u32 (R u28 Z1401 28) 32),(R u126 Z2394 126),Z3547⟩,⟨⟨(R u32 Z774 32),Z5488,(R u32 Z774 32),(R u32 Z774 32)⟩,(R u100 Z1750 100),Z2620,Z3793⟩⟩,⟨⟨⟨Z87,(R Z4765 u76 76),Z87,Z87⟩,⟨(R u28 Z987 28),Z5845,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u7 Z1996 7),(R Z2925 u116 116)⟩,⟨⟨(R u71 Z364 71),Z4945,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1175 71),(R (R Z2239 u105 105) u123 123),Z3351⟩,⟨⟨Z629,Z5296,Z629,Z629⟩,(R u89 Z1485 89),Z2440,Z3632⟩,⟨⟨(R u89 (R u65 Z845 65) 89),Z5542,(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,(R u100 Z1793 100),(R Z2689 u36 36),Z3828⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4794 u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1044,Z6271,Z1044,Z1044⟩,(R Z2052 u36 36),(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z4975,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,Z1227,(R u100 Z2270 100),Z3428⟩,⟨⟨Z689,Z5385,Z689,Z689⟩,(R u127 Z1594 127),Z2485,Z3679⟩,⟨⟨Z897,Z5568,Z897,Z897⟩,(R (R u100 Z1865 100) u116 116),(R (R Z2770 u113 113) u125 125),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4306,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z942,Z5748,Z942,Z942⟩,(R Z1922 u69 69),(R Z2851 u63 63)⟩,⟨⟨(R u7 Z305 7),(R Z4822 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,Z6896,Z1103,Z1103⟩,(R u57 Z2097 57),(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z503,Z5082,Z503,Z503⟩,(R u28 Z1346 28),(R Z2345 u125 125),Z3505⟩,⟨⟨(R u71 Z740 71),Z5464,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1729,(R Z2582 u54 54),Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4735 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z975 28),Z5805,(R u28 Z975 28),(R u28 Z975 28)⟩,Z1974,Z2878⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4884 u76 76),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1146 7),(R Z7200 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2196,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u28 Z554 28),Z5225,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u32 (R u28 Z1407 28) 32),Z2403,Z3593⟩,⟨⟨Z799,Z5494,Z799,Z799⟩,(R u100 Z1754 100),Z2635,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4774 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z997,Z5858,Z997,Z997⟩,(R u71 Z2012 71),(R Z2929 u116 116)⟩,⟨⟨(R u71 Z368 71),Z4952,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1194,Z2243,Z3357⟩,⟨⟨Z641,Z5310,Z641,Z641⟩,(R u62 Z1509 62),(R u127 Z2446 127),Z3642⟩,⟨⟨Z864,Z5547,Z864,Z864⟩,Z1805,Z2719,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4799 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,Z6744,Z1056,Z1056⟩,Z2059,(R u57 Z3020 57)⟩,⟨⟨Z452,Z5017,Z452,Z452⟩,(R Z1233 u96 96),Z2280,Z3445⟩,⟨⟨(R Z703 u94 94),Z5406,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u32 (R u28 Z1611 28) 32),Z2497,Z3694⟩,⟨⟨Z904,Z5575,Z904,Z904⟩,(R (R u100 Z1870 100) u116 116),(R u126 Z2806 126),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4362,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z948,Z5759,Z948,Z948⟩,Z1928,Z2857⟩,⟨⟨(R u7 Z315 7),(R Z4861 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1123 u94 94),Z6900,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2151,(R u126 Z3201 126)⟩,⟨⟨Z518,Z5172,Z518,Z518⟩,(R u89 Z1378 89),(R u126 Z2380 126),Z3521⟩,⟨⟨(R u71 Z748 71),Z5468,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1736 u36 36),(R (R (R Z2607 u113 113) u116 116) u122 122),Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4746 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z979 28),Z5826,(R u28 Z979 28),(R u28 Z979 28)⟩,(R u7 Z1981 7),Z2897⟩,⟨⟨(R u7 Z340 7),(R Z4896 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),Z7407,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2207,(R u126 Z3304 126)⟩,⟨⟨(R u28 Z563 28),Z5233,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u32 (R u28 Z1413 28) 32),Z2423,Z3606⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5501,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,Z1763,(R (R (R Z2663 u113 113) u116 116) u123 123),Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4784 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1017 u92 92),Z5869,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u71 Z2019 71),(R u57 Z2936 57)⟩,⟨⟨Z387,Z4961,Z387,Z387⟩,Z1201,Z2249,Z3384⟩,⟨⟨(R Z650 u69 69),Z5371,(R Z650 u69 69),(R Z650 u69 69)⟩,(R u62 (R u32 Z1516 32) 62),Z2461,Z3649⟩,⟨⟨Z882,Z5552,Z882,Z882⟩,(R u100 Z1848 100),(R Z2741 u54 54),Z3858⟩⟩,⟨⟨⟨Z270,(R Z4805 u76 76),Z270,Z270⟩,⟨(R Z1073 u69 69),(R Z6879 u116 116),(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u100 Z2068 100),(R u57 Z3033 57)⟩,⟨⟨Z472,Z5036,Z472,Z472⟩,(R u121 (R u89 Z1271 89) 121),Z2310,Z3454⟩,⟨⟨(R u7 Z710 7),Z5420,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u32 (R u28 Z1623 28) 32),Z2503,Z3710⟩,⟨⟨Z908,Z5582,Z908,Z908⟩,Z1893,(R u126 Z2813 126),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4603,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z966,Z5777,Z966,Z966⟩,(R (R Z1949 u46 46) u54 54),(R u127 Z2862 127)⟩,⟨⟨(R u71 Z320 71),(R Z4866 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,Z6942,Z1129,Z1129⟩,(R Z2162 u46 46),(R u127 Z3245 127)⟩,⟨⟨(R Z541 u76 76),Z5194,(R Z541 u76 76),(R Z541 u76 76)⟩,(R u32 (R u28 Z1395 28) 32),(R u126 Z2388 126),Z3531⟩,⟨⟨Z758,Z5479,Z758,Z758⟩,(R u100 Z1741 100),(R (R Z2612 u116 116) u122 122),Z3780⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4752 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z983,Z5838,Z983,Z983⟩,(R u7 Z1990 7),(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u7 Z344 7),Z4921,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),(R Z7562 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2224,Z3322⟩,⟨⟨Z599,Z5275,Z599,Z599⟩,(R Z1469 u25 25),(R u127 Z2433 127),Z3613⟩,⟨⟨(R u1 Z823 1),Z5534,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1788 u36 36),Z2668,Z3823⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4790 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1021 u92 92) u116 116),Z6043,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,Z2030,(R u57 Z2942 57)⟩,⟨⟨(R u65 Z418 65),Z4970,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1215,Z2258,Z3390⟩,⟨⟨(R Z675 u46 46),Z5378,(R Z675 u46 46),(R Z675 u46 46)⟩,(R u32 Z1554 32),(R (R Z2477 u46 46) u64 64),Z3671⟩,⟨⟨Z888,Z5559,Z888,Z888⟩,(R u100 Z1855 100),Z2749,Z3862⟩⟩,⟨⟨⟨Z292,(R Z4809 u76 76),Z292,Z292⟩,⟨Z1077,Z6887,Z1077,Z1077⟩,(R u100 Z2073 100),(R u28 Z3091 28)⟩,⟨⟨Z484,Z5044,Z484,Z484⟩,(R u121 (R u89 Z1279 89) 121),(R Z2320 u46 46),Z3471⟩,⟨⟨(R u7 Z719 7),Z5424,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u1 Z1666 1),(R u57 Z2509 57),Z3722⟩,⟨⟨Z914,Z5730,Z914,Z914⟩,Z1903,Z2821,(R Z4030 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25519 ok25519)
