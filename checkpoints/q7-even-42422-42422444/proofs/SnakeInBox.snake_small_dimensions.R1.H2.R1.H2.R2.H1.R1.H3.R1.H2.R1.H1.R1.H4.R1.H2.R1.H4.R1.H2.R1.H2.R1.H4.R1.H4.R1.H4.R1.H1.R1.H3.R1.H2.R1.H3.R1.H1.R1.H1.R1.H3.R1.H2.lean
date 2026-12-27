import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s25593 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117009263874179083) (lf 57349) (lf 57349)) (node (lf 1035927981531652258) (lf 9150566944242804670516) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1679437) (lf 792708304429383688) (lf 1679437) (lf 1679437)) (lf 2023669)) (node (node (lf 1155085) (lf 116560447045686) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 9150611986836148224064) (lf 1450033) (lf 1450033)) (node (lf 12618104422856315822162) (lf 7453232280287582666764) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3260685)) (node (node (lf 14161207443) (lf 136355146301546) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1008923972731666518) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451415) (lf 972885277557686304) (lf 69825364451415) (lf 69825364451415)) (lf 3350935)) (node (node (lf 4228128799) (lf 7822230229749414133804) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 1103473179177041956) (lf 15235375299) (lf 15235375299)) (lf 1892519) (lf 3482023))) (node (node (node (lf 1204363) (lf 100066027552796) (lf 1204363) (lf 1204363)) (node (lf 129204361732267) (lf 8265042165009354391606) (lf 129204361732267) (lf 129204361732267)) (node (lf 6376005711) (lf 7453250292487068925960) (lf 6376005711) (lf 6376005711)) (lf 8523817079)) (node (node (lf 7527046280383705464964) (lf 12885934144) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 8412679177889687191624) (lf 3691421747) (lf 3691421747)) (node (lf 16577650839) (lf 882786895388737556) (lf 16577650839) (lf 16577650839)) (lf 3293463)) (node (node (lf 954862087049461892) (lf 1116978477951549468) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136902151184567) (lf 1053967665586847844) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 7969822192339821985828) (lf 1843297) (lf 1843297)) (lf 3539277)) (node (node (lf 10625756950164884652048) (lf 7896125292435443646508) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7822338331541218279556) (lf 1103500667102363686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1925227) (lf 327691))) (node (node (node (lf 4630814725) (lf 13422362664) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 9150566945342316298294) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502259728) (lf 972852292208951304) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1117028512710705334)) (node (node (lf 1302667) (lf 13691240524) (lf 1302667) (lf 1302667)) (node (lf 101716973740181) (lf 954875279644983372) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441764553) (lf 7969822183543728963604) (lf 119311441764553) (lf 119311441764553)) (lf 3211559)) (node (node (lf 117659959279767) (lf 981890277923356712) (lf 117659959279767) (lf 117659959279767)) (node (lf 11732417495893667069982) (lf 1103463281961631756) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504023779) (lf 828753596270444582) (lf 15504023779) (lf 15504023779)) (lf 3227993)) (node (node (lf 15235113123) (lf 981879285223211052) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 1103512763341062206) (lf 1646665) (lf 1646665)) (lf 15906726093) (lf 125353654517800))) (node (node (node (lf 9740205138888510980100) (lf 136350985551916) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 7896161332227578953792) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369477) (lf 8191020978444014092300) (lf 48933972369477) (lf 48933972369477)) (lf 991297)) (node (node (lf 5436088337) (lf 123159932829786) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957911) (lf 8634058127770183745620) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224275530) (lf 6789149501329412243482) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178801)) (node (node (lf 18143888236565) (lf 116556688949288) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 1103486372243030036) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789637) (lf 7969822198936891752496) (lf 15369789637) (lf 15369789637)) (lf 3457381)) (node (node (lf 8412526040113556504708) (lf 864790092957876276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564270217) (lf 630578719991365640) (lf 14564270217) (lf 14564270217)) (lf 16040911055) (lf 98964502642699)))) (node (node (node (node (lf 548869) (lf 1026943867054456843) (lf 548869) (lf 548869)) (node (lf 31339370061863) (lf 1008905281033994292) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535388872717) (lf 6125057697579801018376) (lf 44535388872717) (lf 44535388872717)) (lf 2023651)) (node (node (lf 81000834017446539126980612) (lf 125356540198966) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91880723694654925561987088) (lf 1116998269160849472) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311441748119) (lf 792710505600253964) (lf 119311441748119) (lf 119311441748119)) (lf 3211535)) (node (node (lf 1220629) (lf 6715389547731715719196) (lf 1220629) (lf 1220629)) (node (lf 66524279136309) (lf 8412724223781565628506) (lf 66524279136309) (lf 66524279136309)) (node (lf 123710025195735) (lf 7453232293481722200100) (lf 123710025195735) (lf 123710025195735)) (lf 3227973)) (node (node (lf 6375596059) (lf 7084369473998944649260) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 1103486373316771876) (lf 55531042054213) (lf 55531042054213)) (lf 16040911015) (lf 3506547))) (node (node (node (lf 1597587) (lf 116558702215196) (lf 1597587) (lf 1597587)) (node (lf 15771984035) (lf 9150503894947532996662) (lf 15771984035) (lf 15771984035)) (node (lf 7449862223) (lf 7453277314084833198088) (lf 7449862223) (lf 7449862223)) (lf 8523800679)) (node (node (lf 385041) (lf 123158724870216) (lf 385041) (lf 385041)) (node (lf 12148170899) (lf 963880279876485192) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603593) (lf 7453223277486374420500) (lf 48934106603593) (lf 48934106603593)) (lf 3244315)) (node (node (lf 30238650327059) (lf 1116987273641295912) (lf 30238650327059) (lf 30238650327059)) (node (lf 136352328261814) (lf 1103463281693196296) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332689952801) (lf 8191237164420267802660) (lf 53332689952801) (lf 53332689952801)) (lf 3260753)) (node (node (lf 1335331) (lf 9150503889449974857772) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167501956) (lf 134701583564842) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1630361895557480490) (lf 15435874315))) (node (node (node (lf 13221568645) (lf 14630469672) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 1008906380545622070) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 5682263784414951669772) (lf 6107603027) (lf 6107603027)) (lf 16712130745)) (node (node (lf 1695903) (lf 125358553464916) (lf 1695903) (lf 1695903)) (node (lf 1098979476296319124) (lf 9150566957436944203852) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709622493385) (lf 909808493958610964) (lf 123709622493385) (lf 123709622493385)) (lf 3408169)) (node (node (lf 85232590831888008332066826) (lf 918844280247222312) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575583) (lf 1103475376589717516) (lf 12953575583) (lf 12953575583)) (node (lf 15772475619) (lf 7453340380972290916390) (lf 15772475619) (lf 15772475619)) (lf 3440987)) (node (node (lf 55528357437477) (lf 1026915281496997932) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852041) (lf 1103503967650562116) (lf 48933703852041) (lf 48933703852041)) (lf 1941677) (lf 8456044555))) (node (node (node (lf 109960827576452) (lf 109963242962996) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449468967) (lf 954868682575216704) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522515988) (lf 7231817308207136849932) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3260675)) (node (node (lf 11879456905) (lf 136354072559706) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669479) (lf 1008922873220038740) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287405265141786) (lf 747687700647411744) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3375413)) (node (node (lf 1279039888305635348) (lf 1117012562409111592) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115624272048) (lf 1103472078725873686) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369543845) (lf 7231979461982978293816) (lf 15369543845) (lf 15369543845)) (lf 3408231)) (node (node (lf 56628003282983) (lf 7822338320538517733428) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291179273090748661770) (lf 666607513789169672) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1958125) (lf 1116998270033264704)))) (node (node (node (node (lf 286731) (lf 125352782102539) (lf 286731) (lf 286731)) (node (lf 26940786647049) (lf 1053941277307781172) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886871693) (lf 7969732104954111623176) (lf 130305886871693) (lf 130305886871693)) (lf 1859763)) (node (node (lf 112709673787525) (lf 109964048269376) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702701) (lf 9150503904843137646664) (lf 11879702701) (lf 11879702701)) (node (lf 14564384919) (lf 7969822179145682452492) (lf 14564384919) (lf 14564384919)) (lf 3326223)) (node (node (lf 117110136283283) (lf 864776898818342940) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953542185) (lf 1117012562812010586) (lf 35737953542185) (lf 35737953542185)) (node (lf 122610245099727) (lf 7969759141945038684196) (lf 122610245099727) (lf 122610245099727)) (lf 3490121)) (node (node (lf 10671579287) (lf 819749698637578284) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342723) (lf 1103500666968145956) (lf 112713432342723) (lf 112713432342723)) (lf 2040039) (lf 3449251))) (node (node (node (lf 872488965) (lf 125354795368476) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 9150539923744552026166) (lf 26941055131661) (lf 26941055131661)) (node (lf 1827023) (lf 7231952413996934955016) (lf 1827023) (lf 1827023)) (lf 7986798647)) (node (node (lf 385055) (lf 13422805064) (lf 385055) (lf 385055)) (node (lf 1466531) (lf 8634085142770878251080) (lf 1466531) (lf 1466531)) (node (lf 66526426882121) (lf 7453232284685629177876) (lf 66526426882121) (lf 66526426882121)) (lf 3522845)) (node (node (lf 10256777044238822162438) (lf 954862082686615592) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12819194011) (lf 1103473177297993736) (lf 12819194011) (lf 12819194011)) (node (lf 15101313240) (lf 8191327236412815376420) (lf 15101313240) (lf 15101313240)) (lf 3391829)) (node (node (lf 11208532131) (lf 8265096202707324796972) (lf 11208532131) (lf 11208532131)) (node (lf 14430101699) (lf 1103500667773452336) (lf 14430101699) (lf 14430101699)) (lf 129207851638955) (lf 1116978477548142603))) (node (node (node (lf 11074183301) (lf 15704342568) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907596) (lf 1116992771602710582) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916739) (lf 6272559594774731063308) (lf 14295916739) (lf 14295916739)) (lf 1999084)) (node (node (lf 1140957193) (lf 14228111444) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 9150621000632472748108) (lf 1499191) (lf 1499191)) (node (lf 9150593986187843240136) (lf 828744800177422358) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3309867)) (node (node (lf 10537361555) (lf 1026930672914726952) (lf 10537361555) (lf 10537361555)) (node (lf 864796144030826654) (lf 134699570298892) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15772442787) (lf 999890383050244134) (lf 15772442787) (lf 15772442787)) (lf 3162463)) (node (node (lf 125906229436579) (lf 7527091336166825705524) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646789) (lf 134704670638160) (lf 1646789) (lf 1646789)) (lf 1957999) (lf 1008900880973791243))) (node (node (node (lf 106507) (lf 123157382692916) (lf 106507) (lf 106507)) (node (lf 12819243183) (lf 9150548936441364922432) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 882782497342226444) (lf 119311307415701) (lf 119311307415701)) (lf 3211529)) (node (node (lf 1812111379) (lf 128657893703776) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322663) (lf 9150639019429028773972) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060489244826) (lf 999889283538255904) (lf 122060489244826) (lf 122060489244826)) (lf 3506485)) (node (node (lf 86321998758028) (lf 1053965465221333032) (lf 86321998758028) (lf 86321998758028)) (node (lf 1614019) (lf 134700241387542) (lf 1614019) (lf 1614019)) (node (lf 13208400242012121219110) (lf 8191237175415384080440) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3441003)) (node (node (lf 88859811084653856798556166) (lf 7896161325630509187124) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 6789068426640514777096) (lf 120410282221763) (lf 120410282221763)) (lf 15973843120) (lf 1008916274136809479)))) (node (node (node (node (lf 1138821) (lf 136348771008632) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 8633941017687197483062) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 7231871349203642138632) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2007269)) (node (node (lf 112711552835717) (lf 123158187999296) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686289) (lf 8265096218100487585864) (lf 11879686289) (lf 11879686289)) (node (lf 14430134423) (lf 7231817312605183361044) (lf 14430134423) (lf 14430134423)) (lf 3162391)) (node (node (lf 117110136283269) (lf 9150593952646429409308) (lf 117110136283269) (lf 117110136283269)) (node (lf 11511056563710617616424) (lf 9150639026026098540640) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1008928926708973726) (lf 7969786163542802956324) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3342667)) (node (node (lf 14966579351) (lf 9150449846254446313516) (lf 14966579351) (lf 14966579351)) (node (lf 125908377247941) (lf 1103483074916057126) (lf 125908377247941) (lf 125908377247941)) (lf 1876169) (lf 3187075))) (node (node (node (lf 1409392645) (lf 11543085096) (lf 1409392645) (lf 1409392645)) (node (lf 1351106279510458404) (lf 9150548930943806783542) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 53331750395977) (lf 882780299124572168) (lf 53331750395977) (lf 53331750395977)) (lf 16712130743)) (node (node (lf 1187979) (lf 123158993305676) (lf 1187979) (lf 1187979)) (node (lf 1387139475112869908) (lf 1117002667207360584) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 66526963769417) (lf 7453277320681902964756) (lf 66526963769417) (lf 66526963769417)) (lf 3277089)) (node (node (lf 118209782210711) (lf 918834384642424872) (lf 118209782210711) (lf 118209782210711)) (node (lf 12752076954) (lf 1103489669972656136) (lf 12752076954) (lf 12752076954)) (node (lf 1859683) (lf 7969786164642314584102) (lf 1859683) (lf 1859683)) (lf 3539285)) (node (node (lf 11476983971) (lf 8265105209906579554348) (lf 11476983971) (lf 11476983971)) (node (lf 126457663258818) (lf 134702523088952) (lf 126457663258818) (lf 126457663258818)) (lf 1062978719843958954) (lf 98965375057960))) (node (node (node (lf 188423) (lf 105564659515436) (lf 188423) (lf 188423)) (node (lf 3288719403) (lf 7896125303430559924288) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 7231790286609372577804) (lf 14430134419) (lf 14430134419)) (lf 1040505)) (node (node (lf 2214731785) (lf 126458199326806) (lf 2214731785) (lf 2214731785)) (node (lf 93694038668630720082395158) (lf 1117004866230616140) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1117015867454570696) (lf 747682203089240090) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3440941)) (node (node (lf 14698143899) (lf 112158642372648) (lf 14698143899) (lf 14698143899)) (node (lf 35738356162593) (lf 134700106776596) (lf 35738356162593) (lf 35738356162593)) (node (lf 195719848542244) (lf 909820588586516522) (lf 195719848542244) (lf 195719848542244)) (lf 3514795)) (node (node (lf 810742502000967812) (lf 8043645206227906461748) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1646729) (lf 5682227753418909384712) (lf 1646729) (lf 1646729)) (lf 13503584176538181550126) (lf 1026919677798285323))) (node (node (node (lf 1155211) (lf 136351522422836) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 981890280339488832) (lf 16040452267) (lf 16040452267)) (node (lf 1098995421161226388) (lf 7453223273088327909388) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326217)) (node (node (lf 12013707411) (lf 136354743648356) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 9150566962934502342742) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 91264834125856) (lf 53332690034775) (lf 53332690034775)) (lf 3473719)) (node (node (lf 10537304204) (lf 125352782102568) (lf 10537304204) (lf 10537304204)) (node (lf 1663171) (lf 1103483074110750746) (lf 1663171) (lf 1663171)) (node (lf 1958119) (lf 999900278654894136) (lf 1958119) (lf 1958119)) (lf 3260783)) (node (node (lf 100067236438178) (lf 8043744285419708792884) (lf 100067236438178) (lf 100067236438178)) (node (lf 8634004080183119200394) (lf 693629111553441800) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 811091) (lf 1053954470104891403))))) (node (node (node (node (node (lf 90117) (lf 1053959967663112203) (lf 90117) (lf 90117)) (node (lf 26940786663461) (lf 981883683269722164) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 882780298318970888) (lf 44535388921925) (lf 44535388921925)) (lf 2007267)) (node (node (lf 42334217805837) (lf 117659958689846) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416622125) (lf 1026926276613275712) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104419557713788950) (lf 7453250294686092181516) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3293453)) (node (node (lf 12013756563) (lf 15704506474) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 1026938371241181270) (lf 1515577) (lf 1515577)) (node (lf 69825364451359) (lf 118753162035232) (lf 69825364451359) (lf 69825364451359)) (lf 3547567)) (node (node (lf 6375612447) (lf 8043591158634331406380) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 1103475378200330276) (lf 1613893) (lf 1613893)) (lf 16040911075) (lf 3359091))) (node (node (node (lf 1335435) (lf 105563585773596) (lf 1335435) (lf 1335435)) (node (lf 11611234467) (lf 900819989488533558) (lf 11611234467) (lf 11611234467)) (node (lf 7449747535) (lf 7969759126551875895304) (lf 7449747535) (lf 7449747535)) (lf 8121147495)) (node (node (lf 7527046286980976582794) (lf 112163608428616) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282405043) (lf 8486466154184659615816) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571222) (lf 972858889278324756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326231)) (node (node (lf 7822230220957683957892) (lf 864785690750451752) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136902151184565) (lf 1117018060370149476) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690018385) (lf 7453340379872779288612) (lf 53332690018385) (lf 53332690018385)) (lf 3178833)) (node (node (lf 87046201075363972919820304) (lf 8412634126500250615852) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412634141899923931268) (lf 1103503965637296166) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 61030076604459) (lf 12885426183))) (node (node (node (lf 9463472261) (lf 13690830888) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 981884782781349942) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632368042000) (lf 8191327221019652587528) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2039929)) (node (node (lf 1433739) (lf 117661971955796) (lf 1433739) (lf 1433739)) (node (lf 99517816152213) (lf 8043744298613848326220) (lf 99517816152213) (lf 99517816152213)) (node (lf 136903762043093) (lf 7231979442191768993812) (lf 136903762043093) (lf 136903762043093)) (lf 3227943)) (node (node (lf 963870386419851410) (lf 1026926274868150312) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11732696719070564040734) (lf 1103466580496564236) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15772459235) (lf 7969822193439333613606) (lf 15772459235) (lf 15772459235)) (lf 3277145)) (node (node (lf 8338730055520019054755) (lf 8412724198492798189612) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 1103492972534120516) (lf 48933703852101) (lf 48933703852101)) (lf 15906726061) (lf 126453166161960))) (node (node (node (lf 79791760605864921497911300) (lf 11543756844) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228243499) (lf 8043735284817523802176) (lf 4228243499) (lf 4228243499)) (node (lf 48933972369429) (lf 8781316788803793485836) (lf 48933972369429) (lf 48933972369429)) (lf 794689)) (node (node (lf 5436219409) (lf 125358956118106) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091751) (lf 9150566961834990714964) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275482) (lf 7453232287984164061210) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211569)) (node (node (lf 18143888236557) (lf 981902372551442472) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624272048) (lf 1103489670777962516) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789605) (lf 882802289357127728) (lf 15369789605) (lf 15369789605)) (lf 3506533)) (node (node (lf 1026919682631049348) (lf 7822320306140008218676) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1663051) (lf 7969624018563054534664) (lf 1663051) (lf 1663051)) (lf 131407411994831) (lf 1008911876090232843)))) (node (node (node (node (lf 155655) (lf 123153758814219) (lf 155655) (lf 155655)) (node (lf 26940786663433) (lf 1026919679543509044) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495239061920104516) (lf 6493992579054663139336) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2023635)) (node (node (lf 81000834017453136398098442) (lf 126456051843126) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11215841098488869093392) (lf 7896125307828606435400) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967054551) (lf 7969786150348663422988) (lf 14967054551) (lf 14967054551)) (lf 3244303)) (node (node (lf 46732801187861) (lf 810733703289798684) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558569) (lf 9150593986731289870426) (lf 35737953558569) (lf 35737953558569)) (node (lf 123710025195727) (lf 7969741127546529169444) (lf 123710025195727) (lf 123710025195727)) (lf 3260741)) (node (node (lf 4228112407) (lf 7822239236948668891180) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 1103489671851704356) (lf 55531042086981) (lf 55531042086981)) (lf 16577781927) (lf 3252619))) (node (node (node (lf 1597603) (lf 117658213859356) (lf 1597603) (lf 1597603)) (node (lf 8633859947400709554314) (lf 918834387998048310) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695947) (lf 792708306576998408) (lf 1695947) (lf 1695947)) (lf 8523800663)) (node (node (lf 647185) (lf 125357748158536) (lf 647185) (lf 647185)) (node (lf 1499315) (lf 8634058121173113978952) (lf 1499315) (lf 1499315)) (node (lf 66526426882133) (lf 8781388850795878055956) (lf 66526426882133) (lf 66526426882133)) (lf 3277083)) (node (node (lf 47832447049751) (lf 94566456066088) (lf 47832447049751) (lf 47832447049751)) (node (lf 136352328261812) (lf 1103464381204840456) (lf 136352328261812) (lf 136352328261812)) (node (lf 6510338081) (lf 8191264186018032074788) (lf 6510338081) (lf 6510338081)) (lf 3293521)) (node (node (lf 2617548835) (lf 918828890439909420) (lf 2617548835) (lf 2617548835)) (node (lf 14430052547) (lf 1103500667370799146) (lf 14430052547) (lf 14430052547)) (lf 131407411962059) (lf 15704342539))) (node (node (node (lf 10000375941) (lf 15033172008) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 1026920779055136822) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107619411) (lf 666609712812425228) (lf 6107619411) (lf 6107619411)) (lf 16711884985)) (node (node (lf 1695919) (lf 126458065109076) (lf 1695919) (lf 1695919)) (node (lf 9002839869819446395028) (lf 981896877409255500) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136904298930389) (lf 7969903248337021779988) (lf 136904298930389) (lf 136904298930389)) (lf 3457321)) (node (node (lf 10404368998033136959498) (lf 954873077803057192) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691372703) (lf 1103483073171226636) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007363) (lf 882796791798988838) (lf 15504007363) (lf 15504007363)) (lf 3473755)) (node (node (lf 55528894308389) (lf 1053936879261270060) (lf 55528894308389) (lf 55528894308389)) (node (lf 1477229061658452036) (lf 1103512763743715396) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 15906676941) (lf 810742494416699403))) (node (node (node (lf 13422895236) (lf 112162266251316) (lf 13422895236) (lf 13422895236)) (node (lf 7449600047) (lf 8043744292016778559552) (lf 7449600047) (lf 7449600047)) (node (lf 1531270608053633044) (lf 7969687071156861091852) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3318163)) (node (node (lf 96766755176584) (lf 14630764634) (lf 96766755176584) (lf 96766755176584)) (node (lf 105015642841239) (lf 1026937271729553492) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 765702099425329184) (lf 122610245066907) (lf 122610245066907)) (lf 3391797)) (node (node (lf 1279038238836817932) (lf 119855223881768) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953518256) (lf 1103473178237517846) (lf 12953518256) (lf 12953518256)) (node (lf 9003074083391570215076) (lf 7453367412465659838520) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457383)) (node (node (lf 56628540153895) (lf 8265060178308352278580) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 6051198663690790535176) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16040960177) (lf 105561572507659)))) (node (node (node (node (lf 286739) (lf 1117021358502264843) (lf 286739) (lf 286739)) (node (lf 31338833158153) (lf 1116991672091082804) (lf 31338833158153) (lf 31338833158153)) (node (lf 129756131049668) (lf 8191093033839028895752) (lf 129756131049668) (lf 129756131049668)) (lf 1728691)) (node (node (lf 95118293082253) (lf 112163071557696) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460911) (lf 918844283602698312) (lf 12953460911) (lf 12953460911)) (node (lf 135804250415255) (lf 7969876222341210996748) (lf 135804250415255) (lf 135804250415255)) (lf 3195157)) (node (node (lf 99516339626117) (lf 8265060165114212745244) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524816023605) (lf 9150612004428334268512) (lf 66524816023605) (lf 66524816023605)) (node (lf 122610245099679) (lf 8191120070829955956772) (lf 122610245099679) (lf 122610245099679)) (lf 3162443)) (node (node (lf 12819095707) (lf 8043645201829859950636) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289283) (lf 1103503965503078436) (lf 117111747289283) (lf 117111747289283)) (lf 1892553) (lf 3473785))) (node (node (node (lf 1409359877) (lf 126454307012636) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 954863185017077814) (lf 24741897609229) (lf 24741897609229)) (node (lf 1958095) (lf 828737103596027912) (lf 1958095) (lf 1958095)) (lf 7986667575)) (node (node (lf 647199) (lf 116561923440716) (lf 647199) (lf 647199)) (node (lf 1466515) (lf 9150593976835685220424) (lf 1466515) (lf 1466515)) (node (lf 53332287332425) (lf 747678907372978196) (lf 53332287332425) (lf 53332287332425)) (lf 3178785)) (node (node (lf 10256777044239291965446) (lf 981883680853491752) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12013887643) (lf 1103478674856214536) (lf 12013887643) (lf 12013887643)) (node (lf 1843422) (lf 6789167522324991524902) (lf 1843422) (lf 1843422)) (lf 3424597)) (node (node (lf 11476967587) (lf 9150539918246993887276) (lf 11476967587) (lf 11476967587)) (node (lf 15503909059) (lf 1103486374658949176) (lf 15503909059) (lf 15503909059)) (lf 1071986469458690250) (lf 94560953106443))) (node (node (node (lf 13221666949) (lf 16643981352) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 7896107289032050409536) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916691) (lf 6493920523659648335884) (lf 14295916691) (lf 14295916691)) (lf 8523735135)) (node (node (lf 2214731789) (lf 119861129461846) (lf 2214731789) (lf 2214731789)) (node (lf 34638441930791) (lf 1035940072937799756) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008925627905638600) (lf 7969876227838769135638) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3326251)) (node (node (lf 120407060603027) (lf 954875276826345512) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 1103500665357533196) (lf 1581121) (lf 1581121)) (node (lf 8634112179769926238370) (lf 7453277332776530870314) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3277151)) (node (node (lf 99517413499013) (lf 9150404814656219037748) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490495625) (lf 134706147213392) (lf 13490495625) (lf 13490495625)) (lf 69826438324327) (lf 1026915279751708683))) (node (node (node (lf 221195) (lf 125356405981236) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 963875881829974080) (lf 16040468655) (lf 16040468655)) (node (lf 1098997070630109380) (lf 972854491231813644) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3227913)) (node (node (lf 1812127763) (lf 136354475212896) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 1053958869493825620) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489179290) (lf 792724797103849504) (lf 122060489179290) (lf 122060489179290)) (lf 3522869)) (node (node (lf 10537353364) (lf 1117015860944044072) (lf 10537353364) (lf 10537353364)) (node (lf 13624713411) (lf 1103500666028621846) (lf 13624713411) (lf 13624713411)) (node (lf 1612353544697692198) (lf 8781532985775163473976) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3457387)) (node (node (lf 88859811120685952419553286) (lf 8043735278220454035508) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129207314784459) (lf 5682272789415183171592) (lf 129207314784459) (lf 129207314784459)) (lf 974947) (lf 1008916274136809483)))) (node (node (node (node (lf 1204357) (lf 10469310492) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 9150449851752004452406) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129756131000460) (lf 7453232278088559411208) (lf 129756131000460) (lf 129756131000460)) (lf 2007253)) (node (node (lf 112711552966797) (lf 125357211287616) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460881) (lf 9150539933640156676168) (lf 12953460881) (lf 12953460881)) (node (lf 16577716439) (lf 7969687075554907602964) (lf 16577716439) (lf 16577716439)) (lf 3211543)) (node (node (lf 810733704834072708) (lf 1008892086894460956) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11511308769138242404392) (lf 1053965466563592288) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1008928926708908190) (lf 7010591500505180471332) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3440973)) (node (node (lf 14966841503) (lf 864785694911365164) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289221) (lf 1103489671985922086) (lf 117111747289221) (lf 117111747289221)) (lf 16711983305) (lf 3219847))) (node (node (node (lf 2483134469) (lf 12080021544) (lf 2483134469) (lf 2483134469)) (node (lf 11068262641749675245580) (lf 963870384271835190) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 101553310987325458780586000) (lf 7969876220142187741192) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16577781975)) (node (node (lf 1302673) (lf 125358016593996) (lf 1302673) (lf 1302673)) (node (lf 1387137825643986964) (lf 7896161338824648720460) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12691792317210438565960) (lf 7010591491709087449108) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3293473)) (node (node (lf 100066162565266) (lf 1008906378532012072) (lf 100066162565266) (lf 100066162565266)) (node (lf 11946770586) (lf 1103492968507588616) (lf 11946770586) (lf 11946770586)) (node (lf 6913040483) (lf 7010591501604692099110) (lf 6913040483) (lf 6913040483)) (lf 3359063)) (node (node (lf 12013854883) (lf 963864886713696300) (lf 12013854883) (lf 12013854883)) (node (lf 126458200129730) (lf 1103500668310323256) (lf 126458200129730) (lf 126458200129730)) (lf 1071985919098699946) (lf 100059182333963))) (node (node (node (lf 319495) (lf 116559775957036) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 8043699256020504772672) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 7453151215494289850380) (lf 14698569923) (lf 14698569923)) (lf 1040481)) (node (node (lf 3288473609) (lf 128657222615126) (lf 3288473609) (lf 3288473609)) (node (lf 93696104730989123407855654) (lf 8265105231896812109908) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1117015867454554312) (lf 882790193923620890) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3457325)) (node (node (lf 14698111123) (lf 963886874261880872) (lf 14698111123) (lf 14698111123)) (node (lf 35737953509409) (lf 1103472078591655956) (lf 35737953509409) (lf 35737953509409)) (node (lf 1603336999258325028) (lf 8191264189316566958122) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375461)) (node (node (lf 1026919682631049378) (lf 8412580087702768582708) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14564270277) (lf 630578716770140168) (lf 14564270277) (lf 14564270277)) (lf 16040943847) (lf 1026919680415924276))) (node (node (node (lf 1269899) (lf 12080627764) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 8412724209487914467392) (lf 12819226791) (lf 12819226791)) (node (lf 1098997070629994644) (lf 7969732107153134878732) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3178765)) (node (node (lf 14161191059) (lf 15301853284) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 981902374967394390) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701915) (lf 909820588183601184) (lf 69825498701915) (lf 69825498701915)) (lf 3277113)) (node (node (lf 1302559) (lf 128651317035048) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 134701180551200) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 8781623057767711047736) (lf 16040911015) (lf 16040911015)) (lf 3285391)) (node (node (lf 126455515504802) (lf 8412697181293080428596) (lf 126455515504802) (lf 126455515504802)) (node (lf 8634058124478226456714) (lf 7969687068957837836296) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 811059) (lf 1117004865827602443))))) (node (node (node (node (node (lf 155653) (lf 1053962166686400523) (lf 155653) (lf 155653)) (node (lf 31338833174565) (lf 8412724202890844700724) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388921869) (lf 74772159660040) (lf 44535388921869) (lf 44535388921869)) (lf 2007251)) (node (node (lf 80999653353768227677749252) (lf 119858981978166) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416622121) (lf 9150639008433912496192) (lf 35737416622121) (lf 35737416622121)) (node (lf 122610110882003) (lf 7969759128750899150860) (lf 122610110882003) (lf 122610110882003)) (lf 3326221)) (node (node (lf 14161240211) (lf 16644030584) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558581) (lf 1053959969005453398) (lf 35737953558581) (lf 35737953558581)) (node (lf 105784551419033653416149022) (lf 6494001601647080685604) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178821)) (node (node (lf 2080595991) (lf 8264952087519248678956) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 1103478676735262756) (lf 46734412161093) (lf 46734412161093)) (lf 15504007335) (lf 3424627))) (node (node (node (lf 1597579) (lf 109961632350236) (lf 1597579) (lf 1597579)) (node (lf 15772000427) (lf 7822338321638029361206) (lf 15772000427) (lf 15772000427)) (node (lf 6375989323) (lf 6789194527430081380360) (lf 6375989323) (lf 6375989323)) (lf 8121147479)) (node (node (lf 7527046286980775231620) (lf 116561655005256) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482931) (lf 8634040106774604464200) (lf 1482931) (lf 1482931)) (node (lf 1777753) (lf 6125057704176870785044) (lf 1777753) (lf 1777753)) (lf 3162395)) (node (node (lf 954862087519248516) (lf 900814488306286632) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1116998273120780468) (lf 1053968765098475622) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510338137) (lf 7453367401470543560740) (lf 6510338137) (lf 6510338137)) (lf 3211601)) (node (node (lf 10625756967207516225552) (lf 8486421102795223040044) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670170696942895236) (lf 1103483075184492586) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1630363545429098570) (lf 15033171975))) (node (node (node (lf 10000343173) (lf 14227767336) (lf 10000343173) (lf 10000343173)) (node (lf 95119232770189) (lf 8486511180285328752694) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 8781623031379431981064) (lf 1728595) (lf 1728595)) (lf 1693419988264353848)) (node (node (lf 1695883) (lf 119860995244116) (lf 1695883) (lf 1695883)) (node (lf 101716973625493) (lf 8265105227498765598796) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509769) (lf 7969876226739257507860) (lf 123709622509769) (lf 123709622509769)) (lf 3260711)) (node (node (lf 1269787) (lf 1116998268757737512) (lf 1269787) (lf 1269787)) (node (lf 12953575607) (lf 134699569905676) (lf 12953575607) (lf 12953575607)) (node (lf 15369789635) (lf 8191183122324250886182) (lf 15369789635) (lf 15369789635)) (lf 3359067)) (node (node (lf 1351717) (lf 9150593961442522431532) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 134703328395332) (lf 44535120437257) (lf 44535120437257)) (lf 1941733) (lf 128652189450280))) (node (node (node (lf 9740205152083120300038) (lf 100067638165556) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7449468971) (lf 8265096213702441074752) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 6051225687487578062860) (lf 48933972254741) (lf 48933972254741)) (lf 3187075)) (node (node (lf 9731940489) (lf 126458467762266) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091735) (lf 981901275455766612) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224209946) (lf 7231889373497756303386) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244337)) (node (node (lf 15944730714125) (lf 1008926169741606952) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953567416) (lf 134700107169812) (lf 12953567416) (lf 12953567416)) (node (lf 125909316706469) (lf 7969876242132420296752) (lf 125909316706469) (lf 125909316706469)) (lf 3539301)) (node (node (lf 1368103) (lf 7896107282434980642868) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 5534689829625983565832) (lf 58829979623499) (lf 58829979623499)) (lf 131407411994799) (lf 1026926274868150283)))) (node (node (node (node (lf 548871) (lf 1053967664244621323) (lf 548871) (lf 548871)) (node (lf 31338833174537) (lf 1035926878798266420) (lf 31338833174537) (lf 31338833174537)) (node (lf 1495237412451287052) (lf 6789140484234552836104) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2023603)) (node (node (lf 86321394720901) (lf 136351656640566) (lf 86321394720901) (lf 86321394720901)) (node (lf 11215908654132681342992) (lf 8043699260418551283784) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610110881943) (lf 7231952416195958210572) (lf 122610110881943) (lf 122610110881943)) (lf 3260687)) (node (node (lf 10182981046450943836164) (lf 819740902544556060) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023607) (lf 1026940570264436826) (lf 66524816023607) (lf 66524816023607)) (node (lf 123710025195679) (lf 7453250307880231714852) (lf 123710025195679) (lf 123710025195679)) (lf 3342661)) (node (node (lf 6375596055) (lf 8264961094718503436332) (lf 6375596055) (lf 6375596055)) (node (lf 97926090784102505085681668) (lf 1103492970386636836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1892581) (lf 3375481))) (node (node (node (lf 873787397950750852) (lf 119857237147676) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1417261) (lf 7896161326730020814902) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 7969786148149640167432) (lf 14966972619) (lf 14966972619)) (lf 8523800631)) (node (node (lf 253963) (lf 128656283091016) (lf 253963) (lf 253963)) (node (lf 12282388643) (lf 9150566955237920948296) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348809) (lf 6494001592850987663380) (lf 53332287348809) (lf 53332287348809)) (lf 3326235)) (node (node (lf 10256632915856606773254) (lf 864790088797028392) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819259563) (lf 134699301470216) (lf 12819259563) (lf 12819259563)) (node (lf 53332287299617) (lf 972867685371740196) (lf 53332287299617) (lf 53332287299617)) (lf 3342673)) (node (node (lf 2885984291) (lf 7896161321232462676012) (lf 2885984291) (lf 2885984291)) (node (lf 14430101705) (lf 1103512761998884906) (lf 14430101705) (lf 14430101705)) (lf 131407411962027) (lf 16644137080))) (node (node (node (lf 11074117765) (lf 15301640232) (lf 11074117765) (lf 11074117765)) (node (lf 792728653582860428) (lf 1035927978309894198) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430150867) (lf 6051198665889813790732) (lf 14430150867) (lf 14430150867)) (lf 1121531563521802424)) (node (node (lf 927837191354318986) (lf 128657088397396) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1098977826827436180) (lf 9150593979034708475980) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762026697) (lf 8191093041535610290198) (lf 136903762026697) (lf 136903762026697)) (lf 3162411)) (node (node (lf 87421711769747) (lf 963880277192015912) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819292335) (lf 1103489670241091596) (lf 12819292335) (lf 12819292335)) (node (lf 15504007331) (lf 7969876236634862157862) (lf 15504007331) (lf 15504007331)) (lf 3490139)) (node (node (lf 55528894341157) (lf 1116987274044571692) (lf 55528894341157) (lf 55528894341157)) (node (lf 1477229061188648968) (lf 134703731048522) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 15906676909) (lf 864785690750451723))) (node (node (node (lf 13422952585) (lf 116560312827956) (lf 13422952585) (lf 13422952585)) (node (lf 11879702699) (lf 8265105220901695832128) (lf 11879702699) (lf 11879702699)) (node (lf 1531272257522401300) (lf 738667307118886924) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3350935)) (node (node (lf 1204243) (lf 125359358771296) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 9150621005030519259220) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 792723697592205344) (lf 122610245001371) (lf 122610245001371)) (lf 3424565)) (node (node (lf 1279039888305586188) (lf 1026943867054456872) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1597507) (lf 1103483073842315286) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 882806687403638840) (lf 1892455) (lf 1892455)) (lf 3359083)) (node (node (lf 56628540203047) (lf 9150503893848021368884) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416455883) (lf 6124985639985762959368) (lf 120410416455883) (lf 120410416455883)) (lf 1958065) (lf 918844280247222279)))) (node (node (node (node (lf 548883) (lf 128651317035019) (lf 548883) (lf 548883)) (node (lf 31339370061833) (lf 7527136373262611120182) (lf 31339370061833) (lf 31339370061833)) (node (lf 112713499443340) (lf 6494001586253917896712) (lf 112713499443340) (lf 112713499443340)) (lf 1108019663920054450)) (node (node (lf 112710479126669) (lf 116561118134336) (lf 112710479126669) (lf 112710479126669)) (node (lf 106114751766673) (lf 7896161336625625464904) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967038163) (lf 6051225691885624573972) (lf 14967038163) (lf 14967038163)) (lf 3227925)) (node (node (lf 117108525670533) (lf 918820094346887196) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524279119913) (lf 1026943868799320160) (lf 66524279119913) (lf 66524279119913)) (node (lf 1008928926708973774) (lf 6789194542823244169252) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3195211)) (node (node (lf 14966579355) (lf 8412580083304722071596) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 1103512761596231716) (lf 125908377182403) (lf 125908377182403)) (lf 16711999689) (lf 3506553))) (node (node (node (lf 2483101701) (lf 136349911810076) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 8043744286519220420662) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 7969822176946659196936) (lf 16040845519) (lf 16040845519)) (lf 16712130791)) (node (node (lf 647215) (lf 117661435084876) (lf 647215) (lf 647215)) (node (lf 1482805) (lf 1008916276150272072) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 7969741118750436147220) (lf 66526963769429) (lf 66526963769429)) (lf 3211553)) (node (node (lf 84023517546408279781031942) (lf 1008905279020367912) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12752142506) (lf 1103483072902791176) (lf 12752142506) (lf 12752142506)) (node (lf 15101313240) (lf 6789194543922755797030) (lf 15101313240) (lf 15101313240)) (lf 3473749)) (node (node (lf 12013838499) (lf 954857687458938924) (lf 12013838499) (lf 12013838499)) (node (lf 15503909071) (lf 1103489673193881656) (lf 15503909071) (lf 15503909071)) (lf 1071986469458690218) (lf 94567328481320))) (node (node (node (lf 13221798021) (lf 1032232) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693858444) (lf 9150485886046581620800) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698602707) (lf 6789068428839538032652) (lf 14698602707) (lf 14698602707)) (lf 8523604031)) (node (node (lf 3288473613) (lf 123159664394326) (lf 3288473613) (lf 3288473613)) (node (lf 31339772698647) (lf 9150639015030982262860) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867454570708) (lf 972859988790345750) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3375405)) (node (node (lf 14698127515) (lf 1026932871938015272) (lf 14698127515) (lf 14698127515)) (node (lf 35738356228145) (lf 1103503963892465676) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876069) (lf 7969786166841337839658) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 125906229502117) (lf 819754096684089396) (lf 125906229502117) (lf 125906229502117)) (node (lf 1777865) (lf 1103503968992739416) (lf 1777865) (lf 1777865)) (lf 13503516619794991923246) (lf 1053936877918584843))) (node (node (node (lf 352267) (lf 126455917625396) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 8634058116775067467840) (lf 11745452199) (lf 11745452199)) (node (lf 1098997070630109332) (lf 6272631652368769122316) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3260681)) (node (node (lf 10134659219) (lf 15033417824) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 1117009264277127252) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410617757850) (lf 828753594659684384) (lf 120410617757850) (lf 120410617757850)) (lf 3359031)) (node (node (lf 10537353356) (lf 123153758814248) (lf 10537353356) (lf 10537353356)) (node (lf 14161584323) (lf 1103512760656707606) (lf 14161584323) (lf 14161584323)) (node (lf 1892579) (lf 8781560007372927746104) (lf 1892579) (lf 1892579)) (lf 3506539)) (node (node (lf 88859811120685952352403462) (lf 9150539922645040398388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314768067) (lf 675614713043927048) (lf 129207314768067) (lf 129207314768067)) (lf 974931) (lf 1053952271081603083)))) (node (node (node (node (lf 1335429) (lf 94568469331996) (lf 1335429) (lf 1335429)) (node (lf 10994736874783047434250) (lf 7822320307239519846454) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1695823) (lf 747672310303211528) (lf 1695823) (lf 1695823)) (lf 2007221)) (node (node (lf 6346382602072256233604) (lf 126456722931776) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 864788446912544912) (lf 954873080621727816) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967038103) (lf 738671705165398036) (lf 14967038103) (lf 14967038103)) (lf 3227927)) (node (node (lf 954848892909928580) (lf 9150638988642703196188) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288719541) (lf 1117015861346893920) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008928926440472734) (lf 7231952429390097743908) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3457357)) (node (node (lf 53330676293661) (lf 900814491930394668) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182341) (lf 1103492970520854566) (lf 125908377182341) (lf 125908377182341)) (lf 2040009) (lf 3416479))) (node (node (node (lf 4630618117) (lf 12214255656) (lf 4630618117) (lf 4630618117)) (node (lf 1351104630041640972) (lf 8265123229802647207990) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12396576851988690042896) (lf 909801896888844296) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16577781943)) (node (node (lf 1433745) (lf 128656551526476) (lf 1433745) (lf 1433745)) (node (lf 1387139475112755220) (lf 8043735291414593568844) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 12691900407449987481672) (lf 7231952420594004721684) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3326241)) (node (node (lf 117658348609682) (lf 1026920777309929512) (lf 117658348609682) (lf 117658348609682)) (node (lf 1564735) (lf 134699301863432) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 7231952430489609371686) (lf 7181475939) (lf 7181475939)) (lf 3178841)) (node (node (lf 15235080355) (lf 8265123224305089069100) (lf 15235080355) (lf 15235080355)) (node (lf 126458200178888) (lf 1103503966845255736) (lf 126458200178888) (lf 126458200178888)) (lf 1941739) (lf 105557411561483))) (node (node (node (lf 1122313) (lf 119858310889516) (lf 1122313) (lf 1122313)) (node (lf 4228259887) (lf 9150503900445091135552) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 666609716033650700) (lf 14698569875) (lf 14698569875)) (lf 1040449)) (node (node (lf 5435957257) (lf 136353804124246) (lf 5435957257) (lf 5435957257)) (node (lf 93696104730989123407757334) (lf 9150548947436481200212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 972862187813208090) (lf 1794139) (lf 1794139)) (lf 3506477)) (node (node (lf 8043492070650799079562) (lf 981901273039798312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362543137) (lf 1103475377126588436) (lf 4362543137) (lf 4362543137)) (node (lf 1603336999258325028) (lf 7010591507102250238000) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391845)) (node (node (lf 1026915284114751620) (lf 8633941016587685855284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502109321) (lf 7231754255613330292744) (lf 119310502109321) (lf 119310502109321)) (lf 16040943823) (lf 1053941275965161483))) (node (node (node (lf 1400971) (lf 105565330604086) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 9150593972437638709312) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 6789149493632830849036) (lf 1761367) (lf 1761367)) (lf 3195149)) (node (node (lf 10403111059) (lf 136354877866086) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 8412724221582542372950) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701911) (lf 101160438923296) (lf 69825498701911) (lf 69825498701911)) (lf 3162431)) (node (node (lf 2214846491) (lf 136347898544168) (lf 2214846491) (lf 2214846491)) (node (lf 1859779) (lf 134702522892320) (lf 1859779) (lf 1859779)) (lf 2023655) (lf 3309935)) (node (node (lf 126456052375714) (lf 8486484157588052852788) (lf 126456052375714) (lf 126456052375714)) (node (lf 8634058123378647646346) (lf 738665108095631368) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 679987) (lf 1008922871206674443))))) (node (node (node (node (node (lf 286725) (lf 1117012562409111563) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 9150593965840568942644) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 972852292208558088) (lf 42336231399437) (lf 42336231399437)) (lf 2007219)) (node (node (lf 81000833945388945089052676) (lf 123157516910646) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416605737) (lf 1053947874377547840) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564384979) (lf 7453277316283856453644) (lf 14564384979) (lf 14564384979)) (lf 3162383)) (node (node (lf 7748434236364146507923) (lf 85770363011100) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 1117010363788755030) (lf 31339772813353) (lf 31339772813353)) (node (lf 105785658228184424395685918) (lf 6789149506826970382372) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3195205)) (node (node (lf 4228112411) (lf 810742499382820908) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 1103483074781839396) (lf 55530505183301) (lf 55530505183301)) (lf 16577847527) (lf 3473779))) (node (node (node (lf 1335443) (lf 112160655638556) (lf 1335443) (lf 1335443)) (node (lf 11745452195) (lf 8265060179407863906358) (lf 11745452195) (lf 11745452195)) (node (lf 7449731147) (lf 7231916385199915925512) (lf 7449731147) (lf 7449731147)) (lf 8121147447)) (node (node (lf 139275) (lf 117661166649416) (lf 139275) (lf 139275)) (node (lf 12148170915) (lf 9150548940839411433544) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348821) (lf 6493992585651732906004) (lf 53332287348821) (lf 53332287348821)) (lf 3195163)) (node (node (lf 1237015) (lf 1008900880973791272) (lf 1237015) (lf 1237015)) (node (lf 136351858475188) (lf 1117021358905032810) (lf 136351858475188) (lf 136351858475188)) (node (lf 53332690018337) (lf 7969876235535350530084) (lf 53332690018337) (lf 53332690018337)) (lf 3244369)) (node (node (lf 10625756967207516209168) (lf 8633995055385167888428) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 8412670172895966150788) (lf 1103489672254357546) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1630363545429098538) (lf 15033171979))) (node (node (node (lf 11074084997) (lf 14362001448) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125925) (lf 9150593966940080570422) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 5534689831825006821388) (lf 5839167571) (lf 5839167571)) (lf 16712130777)) (node (node (lf 1433759) (lf 123159530176596) (lf 1433759) (lf 1433759)) (node (lf 1098979476296319140) (lf 963882478899740748) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136904298930391) (lf 8191237155624174780436) (lf 136904298930391) (lf 136904298930391)) (lf 3309863)) (node (node (lf 10404098780955983101962) (lf 105561572507688) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953575599) (lf 1103472078054785036) (lf 12953575599) (lf 12953575599)) (node (lf 15369789603) (lf 8781478932684030279718) (lf 15369789603) (lf 15369789603)) (lf 3391835)) (node (node (lf 29140078370853) (lf 1008900882987483180) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166948361) (lf 1103500669115629636) (lf 48933166948361) (lf 48933166948361)) (lf 1941709) (lf 136347495235595))) (node (node (node (lf 9664798852) (lf 105565196386356) (lf 9664798852) (lf 9664798852)) (node (lf 4228243495) (lf 9150539929242110165056) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522516036) (lf 6125012663782550487052) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195139)) (node (node (lf 11879456909) (lf 128657491050586) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 9150593983432754987092) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558295504352788506) (lf 7969876230037792391194) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309873)) (node (node (lf 18143888187405) (lf 1053962166686400552) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953567408) (lf 1103500665894404116) (lf 12953567408) (lf 12953567408)) (node (lf 15906676901) (lf 972874282441506864) (lf 15906676901) (lf 15906676901)) (lf 3359079)) (node (node (lf 30239724216359) (lf 900818889976905780) (lf 30239724216359) (lf 30239724216359)) (node (lf 99739700883462732043010058) (lf 5682263782215928414216) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1076488969238724782) (lf 1116998268757737483)))) (node (node (node (node (lf 155659) (lf 1117018059967332363) (lf 155659) (lf 155659)) (node (lf 31339370061861) (lf 9150639001836842729524) (lf 31339370061861) (lf 31339370061861)) (node (lf 112713566560397) (lf 7453223270889304653832) (lf 112713566560397) (lf 112713566560397)) (lf 1859795)) (node (node (lf 95117487743109) (lf 12214845494) (lf 95117487743109) (lf 95117487743109)) (node (lf 11215908654132681310224) (lf 8633995070778330677320) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16577667287) (lf 7453313345080875483148) (lf 16577667287) (lf 16577667287)) (lf 3293455)) (node (node (lf 99516339626131) (lf 9150449837458353291292) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279136297) (lf 1053962168028708954) (lf 66524279136297) (lf 66524279136297)) (node (lf 123710025162959) (lf 765702101975515172) (lf 123710025162959) (lf 123710025162959)) (lf 3408201)) (node (node (lf 6375858207) (lf 9150404810258172526636) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115943860034904068) (lf 134701180911652) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 16711999717) (lf 3408249))) (node (node (node (lf 1089541) (lf 123155772080156) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 8043735279319965663286) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 7010591485112017682440) (lf 16040714443) (lf 16040714443)) (lf 7986798679)) (node (node (lf 385035) (lf 136352864600136) (lf 385035) (lf 385035)) (node (lf 12282388627) (lf 981894678385999944) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 6789149498030877360148) (lf 66526963769431) (lf 66526963769431)) (lf 3490077)) (node (node (lf 10256777031044682629126) (lf 918833285130780712) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819259547) (lf 1103472077786349576) (lf 12819259547) (lf 12819259547)) (node (lf 15101313240) (lf 999889283538616356) (lf 15101313240) (lf 15101313240)) (lf 3375445)) (node (node (lf 2886000675) (lf 8043735273822407524396) (lf 2886000675) (lf 2886000675)) (node (lf 15503909065) (lf 134701986218032) (lf 15503909065) (lf 15503909065)) (lf 131407411765419) (lf 1032203))) (node (node (node (lf 13221601413) (lf 15435874344) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907620) (lf 1053942376819408950) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698586323) (lf 6124985642184786214924) (lf 14698586323) (lf 14698586323)) (lf 2007277)) (node (node (lf 1187857) (lf 136353669906516) (lf 1187857) (lf 1187857)) (node (lf 1098979476296204436) (lf 1008918475173527628) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 136904298930377) (lf 6789149499130388987926) (lf 136904298930377) (lf 136904298930377)) (lf 3195179)) (node (node (lf 10671595675) (lf 1008916274136809512) (lf 10671595675) (lf 10671595675)) (node (lf 12819292319) (lf 1103492968776024076) (lf 12819292319) (lf 12819292319)) (node (lf 15772442819) (lf 972868784883367974) (lf 15772442819) (lf 15772442819)) (lf 3539291)) (node (node (lf 99517413499043) (lf 7084369478396991160372) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564270277) (lf 1103500669518282826) (lf 14564270277) (lf 14564270277)) (lf 15906480301) (lf 918828887084204043))) (node (node (node (lf 109960827576452) (lf 117659824472116) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879702695) (lf 8634040102376557953088) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530389) (lf 747674506507845644) (lf 119311307530389) (lf 119311307530389)) (lf 3178761)) (node (node (lf 1543675923) (lf 126458870415456) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 1035944470984310868) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489244874) (lf 909817289648668704) (lf 122060489244874) (lf 122060489244874)) (lf 3473717)) (node (node (lf 86322065875085) (lf 1035951066443415592) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 1103489670912180246) (lf 5033730115) (lf 5033730115)) (node (lf 1612353545167495266) (lf 7969876246530466807864) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3391851)) (node (node (lf 88858040197222780681601030) (lf 918833288486420532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206509478091) (lf 6493920521460625080328) (lf 129206509478091) (lf 129206509478091)) (lf 1941681) (lf 963880277192015879)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347898544139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920724719606218145828) (lf 8043645207327418089526) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 129756131049612) (lf 6789149491433807593480) (lf 129756131049612) (lf 129756131049612)) (lf 2040053)) (node (node (lf 112711552868493) (lf 119859653066816) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953460909) (lf 8043735289215570313288) (lf 12953460909) (lf 12953460909)) (node (lf 122609976631447) (lf 6125012668180596998164) (lf 122609976631447) (lf 122609976631447)) (lf 3277077)) (node (node (lf 117110136348821) (lf 954848891365916700) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524816023593) (lf 1035951068054077536) (lf 66524816023593) (lf 66524816023593)) (node (lf 8265145767599913156766) (lf 7453277329477995986980) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3293515)) (node (node (lf 12819095703) (lf 8633941012189639344172) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853765) (lf 1103478676869480486) (lf 117111478853765) (lf 117111478853765)) (lf 2040037) (lf 3539321))) (node (node (node (lf 4630585349) (lf 10470015004) (lf 4630585349) (lf 4630585349)) (node (lf 11068262641749675245580) (lf 8265105215404137693238) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535523156041) (lf 7453367386077380771848) (lf 44535523156041) (lf 44535523156041)) (lf 16712130775)) (node (node (lf 81605370723245044590002182) (lf 119860458373196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387139475112869924) (lf 1053952272424058952) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 66526426865737) (lf 7453250299084138692628) (lf 66526426865737) (lf 66526426865737)) (lf 3244321)) (node (node (lf 118209782145171) (lf 98964502642728) (lf 118209782145171) (lf 118209782145171)) (node (lf 12752142490) (lf 1103486371437723656) (lf 12752142490) (lf 12752142490)) (node (lf 1843416) (lf 7453277330577507614758) (lf 1843416) (lf 1843416)) (lf 3490133)) (node (node (lf 15235063971) (lf 8043744281021662281772) (lf 15235063971) (lf 15235063971)) (node (lf 117661570236610) (lf 1103492971728814136) (lf 117661570236610) (lf 117661570236610)) (lf 1071986469458493610) (lf 98959536488459))) (node (node (node (lf 73735) (lf 98967589650476) (lf 73735) (lf 73735)) (node (lf 1433647) (lf 900825487046672448) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 7010429357724455305228) (lf 14430134467) (lf 14430134467)) (lf 69826438225983)) (node (node (lf 5435957261) (lf 125358687682646) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 1053954471447314508) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117012018962530504) (lf 738675003700281370) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3391789)) (node (node (lf 10671579283) (lf 1117004865827602472) (lf 10671579283) (lf 10671579283)) (node (lf 35738356228129) (lf 1103512759985618956) (lf 35738356228129) (lf 35738356228129)) (node (lf 195719848542276) (lf 7453367404769078444074) (lf 195719848542276) (lf 195719848542276)) (lf 3342687)) (node (node (lf 125906229436549) (lf 7527136372163099492404) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564270217) (lf 5460866824533992112136) (lf 14564270217) (lf 14564270217)) (lf 13503584176538449985582) (lf 1116987273641295883))) (node (node (node (lf 614411) (lf 128654940913716) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 9150566950839874437184) (lf 12819226795) (lf 12819226795)) (node (lf 9002984002601856041108) (lf 7231862344203410636812) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293449)) (node (node (lf 10403094675) (lf 126459138850916) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 8412697199984778100822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 909818389160312864) (lf 1826911) (lf 1826911)) (lf 3408183)) (node (node (lf 86321998758028) (lf 1117018059967332392) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235326147) (lf 1103472078994309146) (lf 15235326147) (lf 15235326147)) (node (lf 15504007335) (lf 972878680488017976) (lf 15504007335) (lf 15504007335)) (lf 3539307)) (node (node (lf 127005875298467) (lf 954862085505450036) (lf 127005875298467) (lf 127005875298467)) (node (lf 8043708269824413548682) (lf 7969669054559328321544) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 974899) (lf 1026932871938015243)))) (node (node (node (node (lf 1597573) (lf 98966515908636) (lf 1597573) (lf 1597573)) (node (lf 11745468587) (lf 7896107283534492270646) (lf 11745468587) (lf 11745468587)) (node (lf 5436465227) (lf 7969741112153366380552) (lf 5436465227) (lf 5436465227)) (lf 2023543)) (node (node (lf 7526974222789667537028) (lf 136352327729216) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 8265105225299742343240) (lf 1466419) (lf 1466419)) (node (lf 135804653068439) (lf 747678904554356756) (lf 135804653068439) (lf 135804653068439)) (lf 3277079)) (node (node (lf 954862087519248530) (lf 1053928083168247836) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 136901614297269) (lf 9150639028225121796196) (lf 136901614297269) (lf 136901614297269)) (node (lf 1004422578034032798) (lf 828752496758816804) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3490125)) (node (node (lf 10625612834976808796176) (lf 7822338316140471222316) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8412670172896167502018) (lf 134701315129382) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 136354878750920) (lf 3383707))) (node (node (node (lf 4630683653) (lf 12885426216) (lf 4630683653) (lf 4630683653)) (node (lf 1351106279510409228) (lf 8634058111277509328950) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12396644407632502292496) (lf 7969903241739952013320) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16577650871)) (node (node (lf 1695889) (lf 136353133035596) (lf 1695889) (lf 1695889)) (node (lf 101716973740197) (lf 9150539935839179931724) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509781) (lf 828743700665794580) (lf 123709622509781) (lf 123709622509781)) (lf 3162407)) (node (node (lf 117659959222418) (lf 100064014286888) (lf 117659959222418) (lf 117659959222418)) (node (lf 69823350956087) (lf 1103500665089097736) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181492323) (lf 7453313359374526644262) (lf 7181492323) (lf 7181492323)) (lf 3211609)) (node (node (lf 12013887651) (lf 9150566939844758159404) (lf 12013887651) (lf 12013887651)) (node (lf 126458200178882) (lf 1103500668712976446) (lf 126458200178882) (lf 126458200178882)) (lf 15906726117) (lf 125351036780555))) (node (node (node (lf 9740061023700435124228) (lf 125355869110316) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449485359) (lf 918839885556187200) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 7969660049559096819724) (lf 1744981) (lf 1744981)) (lf 991329)) (node (node (lf 3288604689) (lf 14362329174) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957927) (lf 963886876946251860) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 7453223280784909303834) (lf 52232909840411) (lf 52232909840411)) (lf 3522861)) (node (node (lf 1286173) (lf 1026937269984591912) (lf 1286173) (lf 1286173)) (node (lf 4362477601) (lf 1103483073708097556) (lf 4362477601) (lf 4362477601)) (node (lf 195719848296484) (lf 7231952435987167510576) (lf 195719848296484) (lf 195719848296484)) (lf 3424613)) (node (node (lf 1026919682161262724) (lf 9150449850652492824628) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490495625) (lf 7453115184498247565320) (lf 13490495625) (lf 13490495625)) (lf 16040943791) (lf 1116991671687872523))) (node (node (node (lf 1663115) (lf 109963377180726) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 1008911878103760960) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 7231871351402665394188) (lf 52232775720983) (lf 52232775720983)) (lf 3244301)) (node (node (lf 12013723795) (lf 15436071014) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 9150593984532266614870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701855) (lf 107757508788256) (lf 69825498701855) (lf 69825498701855)) (lf 3326271)) (node (node (lf 2214846487) (lf 7084360466799689891884) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 134703328296992) (lf 14161633475) (lf 14161633475)) (lf 16577781927) (lf 3342703)) (node (node (lf 126456052433063) (lf 8634058110177997701172) (lf 126456052433063) (lf 126456052433063)) (node (lf 8634058124478159274122) (lf 747672307484590088) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1666396739890462770) (lf 1053958868151468043))))))
set_option maxRecDepth 524288 in
private def p25593 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e6c38345ff8f1217fa3c1c7870bfd19a63c185fe802f19a400b46678cce005a735c0d900ae39aa763c05702fa036c105803302c239aa6fdc05b1bf5387607980591c39051e0be81469bd718dc6f54dcd80fa37326e3c07d1b8d0fde03f83f6814b01e405240a180f20282165c61d05950b3630e82cc87f301fc1fc43fd80fe0ff2115c07d045511d630d8474813f01e404f409d80f20272051c079014515ae30c856a88f7186c23d44778c3611da239c61b08e511e630d84788593187416442cf8c3a0b3a163c61d058d193630b864c9b0b01ec6c2415d80f605726d2c61d1b49367e1bc8d9e9cd739ac02f414780e603c40b081468a9f153c0164ec58b821942339c6730f161b9414746db8dde1e0436d4ec384ba037c1ac82889d83173c2094e65830e016c16b8e649d7f1c8c21f4ebd84ba0a3275dc51b0a3a115427a4b0f85aa1b1a38cc7010e311a963cc86a494eb2c3c53a412d81de04b275cc1b11d6f09f47514eb583620772759c01f07713ac613c85e68d1b164c03440b78d1a02da757c0471b6d3ab61ec806c9d5700740334ea99c6e0222753c3d900d101be024806e9c23010c70846978ef61a5a752c359033d3a8e2bd81fa8d0f0f441dc4665816e19943434e5d9cba06926fdc2611bf51c563cd87149d4301f413680cc87f701fc1fd4e9f892204f274ec057016e1a1c3cc866f00c6001c0f14e9b85320332712c0b71c4a04ba1ffc07f07fd3a661e2843a9d2f39040d24e9585ae1b1a73dc2791cf53a4e01880888d1f02dc34787550efa1762345c68b016d380670080b68d171a2c71f80628d231a4405b4e9185a239221a1c65706853a3e71f8726961f19745874e8d8d0e02da745c3d50945078e0f181f09b5b36b41474e8980ae081c01a805e9d0f0a5c1b34e859c7e1b92741c3cf076d3a061b883b69cff0364105825b0d8d39f633181a09cf715e42f34e7986b20a3a716c2d1018e3922706c52908811b1e02b8e2d0eaa1b1c0f78013000e3832716c0570cee1a847164e13816e384c0d24e77845a0a72368c7550da139d60c08e6d8a5239b2739c199091a04f2384c78b0e1139c607a8dfc9c6f38dc05b4e6f809a09140d981d88d131a2405b4d91816e364421d4e6d884202dc2208d919b221a1a735ce41033d387e0d88e1e9cd3015c068808500c2399e71f867e9ccb03cc0964e63889613e42714e6189f22c52365c2170d961e4a72fc6591205397634e86b69cb716340ef4e598e5a1c043424e578a02240a72ac0e704920a7271dc07901ce092471d466d8cda1cb2729c26f1ca306c4727c58103f5393613781f88d971e043654e4b84de37ca724c58103fd1d1e3ce87469c8f1a3c05b47318f3a1cc24b8c65b12e139163308b269c6b039471a4dfd832e37f2366c7990d99390e0238db48d871e2c3614e418d6e38fe3c586729c7b016405b8e2502692a1e1b9841a950b2a1432c8a868cfb1e6c33e4df99bf20a2a701c5ff1c061d6a71dc04d013938be03a805b035e38bc10d86c10d9f1e6c3674e3980b638ba71bc6870f3219ea71ac07900860272336c0b70cda1a42719c68b016d38c6216851e9c5f06bc0f846e780b21b9a716c05f000a04b2715c04500cd38a602c812c9c4f389405b46e78dce02da34ec78b0d39389634e878b0d151b9e3468dab025919ae33586e68d331e6434c4e2380b200d406c8e2180be37de05b8df70cdd387e13d82e303f11aae3bd86aa9c1310c428d46bf9c121afa70ec1850259386e3cc86be8d4f1e6c35346658cca1c8c21e4e19816e1a9c3cd86889c2f1acc0d04e019c021a3a70ac0b71c2737dc3594e1181ca019a707c0f502751a7e34f877b0d893836096805f1c171a64704c7990cdd381e35a86938f361a4a702c04700cd380e3cf87829b3b01fc6ce4e0183de37fe33586c68edf1e743b74dfd85ca04ea0f1c6c7016e19ac34741db83b600740f143dd87ba01aa6fdc1af03dd37e605b86e11bef1e643434929925219644954df584f637ce0d881f89be309ec6f7c1b103f537b6218851e9bd7186c261864c9bd306ec0de86148dd71e743754de78c3a379a240c62f0901379e15182c89bcb18e430b83210c99378e6d0802c9bc301340ee46f58f3e1bd26efc44908d11e163c285fe8e671e443994ddd8e5e1d163cf87449bb717fc3a487910f091cee3cf873a9bb30cdc19c82b104551bb63c886ec9baf0d9c6eac29b052603326e9c44b09c517a62f486509ba317b41b34dcf804e00a42a94dcd838209e41154dcb812a05d26e4c6030ca1371e13a822a9b8b17041f984129b8712a46e0c44708cd36fe00d80290741324e64982351ac906d60da81b3067536f619b833b1b7701f40d98277045536e624e8495020d36de07480669b6b0f84035451986f214626d9c07f08560de41ff4db181ea046a6d7c11b004e077a6d6c6bf0f321b8237ec7990df936ae3bd869e9b530ee46d3c5750afa18526d2c2a5058d368e062802c9b4306d40db86149b3f10ac1db4d9d885a0ffa6cdc43501993666304860f0945365e20f843e8ea31e643a84d9581ea04726c9c3df00d136463cc87228a3301fc21583f68a2b146406485149b1f075c0e8802c9b1b18143284d8b8f1e1d763ce875c9b13173c3284d8787ca139a6c2c10502b9360e2288453005936060dc8275040135fe27c844b09c135f625684390795) (q (ReplayFast.packedGroup 6 0x113480bc63f0c294056022806aa02711441d1501187123f8e29e85568beb17d42fb8fe2a01f0e1c2ab500d82ea05cc02580a0a0171c7c3b142218a8608842da50098552044416650078b9e026c1285005809e0292801cd331a7e168c6a350018a7a3ffe2ac8f799ef21d9235fc6bf00c53ff630d8eee9ff707242af4ff9898e3f327fbc38b1feb17fc7f9c73708cd3fc62e286509fdf13242394fed8ab23fae3b086ee9fb301e403e82971fb13fa615082b89fcf12fc7b447db8eaa391a3e0cc9d02c631323dcc7b9038e07343e047b98f7207243ed4fe583923f4a7f1c4691fc30ae437987389fbf01e47eec07b02e93f6e79a82529fb317241284fd78ec2155a7eac1c91f153f4e29e85589fa318743284fcf80620184733877c9f9b18dc3264c7382ca31ca7e5c275037207ea7e4ce0b1c51257e1378dee92a7013c050494b92be254c1c3894a9f8f10c46d441bf837e070430a4fc580ea0964723468786e21a1a7e1c0f31c493f0609283fe9f7f01dc21287129f7b099c0c78e328a0f148c2834fbb81ce090c0504fb988660ef27dbc5bd0b653ed60148f9b1b0604727d9c4551eb53d0625f844d1e813ec629e855c9f5f3e8c066807b06753eb6202840318b13eae399877085bb197443e42d985b217dc16e4fa9806210140434cd387920f146694fa780a20482100c58904013e963558681010d3b2601f8ec89f4701f413b80cc9f4336cc28c85c10b693e7e07780f31891389602c8e249f3b01540164f9b8a9618f430a4f99852a173c04b82509f2f032c05f81fb003a01a27cac48b1f2710c41de4f7d88563df2713c17f1c4e04ca7c8c639063e19327c7c34505560cd27c6c09b02f13e2e29d85589f131d9c3ad4f878eba1562092c45509e1047e092801b023d3e1613b83509f07142c1fc4f81889e11ca7bfc4cb1eed3df61bc83b89ef7172432843a98eb21dc21cfc39f003e0ea27bcc6f3056d1d2e3a5871d08193dde22784749eeb17ec2ab4f73854a0cea2fcc7310eba155c2fc84669ee3113c23c4f6f854a0b327b6c63f05f53dae22684769ed3113423a4f678eda1b527b2c3990ad53d8e112833a9ec312942974f5f8a8616ca7aec3f309dd3d6e0aa84f09eb3151c2a2802c9eaf113c2774e9b85223a6a7aac11705993d4e085816a9ea31b7c11e4f4f844a16d27a6c22506693d2e38e874a9e930a5c2f84f47836608aa7a2c07700ea3d0e29e85a89e83045c23a44e78892139a79fc077084e1c4a79ec01b03b13a0e1b88e829e77013c04f4a8787f62a1c1ff4c8981ba034406d8c889e7300e402c80d31e6e04b434c867a9e6f059c0424f358c3a18640ef4f338a9216ca798c043013d3cbe288845509dd13ae2758d848d6b021435a81a09b2701246c94f2d832204ea735c359030239aa795c18b05ae38a2794c4550a1213ba793c371093a3b82700c0d7007a1024044418780e6016c13381871c01153e2a8854e8b0f00a407c80fb077e160e2c185870c293c9626e851e9e47154c30a4f218c36194278fc07902ed3c761be837b0c291afe35f81f09ccb0b5c732869f03dd3c6e3a484e09e3306ac74486bf03dd3c5e15182c69e2b0f5c0344f1388620efa6bac4231aea15e43434f1188421c4a787c19701993c36013811a9e1700c41e2840900c23c2673380869e0f0f240308f058cf21cb42204f038bde1942780c19902753bfe2e085b89dfb16f43284e178d32385a77dc4230cc93be61a882ab06753bde2e482529deb0d240664ef38336366a778c5dd01993bbe2e386509ddb1c042ea4eeb8ada0ee235ac67d0d693ba61ba83a49b3709fc6cd4ee7886212741de4ee58d2a19fa771c5bd0b713b8621883b69dbf00c402f4edd8812021a73ece7d033d3b6e29681a09db30f441db4ed78af20efa76ac37107413b4e01583a29da30f240324ecf9b420772766c6170ca13b2e3898e169d9311940864ebf88fa15b41df4ea99b42078274cce3f00c53a4e2198e8d86e20ee273fc6690dd139e63898ebe9cd30dc41e883a49c5f1c8c21d4e2384fe0d42706c371074536be1b883a486bf0d7c735479d8f3a19da1bbc2d106a10dd61bb83750c291e7e02f8e0b1c391bd637a86e88f371e6c09e46738ce6017a3cec66b05151e6e31f82f885ff00a409e42f785ee183417f479980e23aa20f1c05b03c51e460bf8e228f17037474c4789884238323c3c25d1cf11e160388e688f0301446d7412d82fe04b23bfc17f1cfd1df60388e928ef70984717406380ae018a02fc05700bd018602b806080cb015c03241ef80b607ba044c0710111086e03a821a829301cc0a4414b80e6052a042c07101090fa603b83e883eb016c0fa41f180b607c20f9c05b03e504d602c8134825f0164097413180b204c2099c05902650f9e03b83e6810f01c4043408b80e2022a10ec07504390fae03b83ea8ebf1e443c247598f221d7a36bc79d0dad1d063c587408d2b1e2c34a47138f323a32381c7990e251bce38186f28dbf1c0c36f46b18e061ac23a6c7590e991cde3ac87368e3f1d6438f47118eb21c42357c7590d5d1dce3c087728ed71e043b5471d8f021c723b0c7810ec119a63cf86688edb1e7c3b647678f3e1d9a380c7010efd1d5e38087568e5b1c04396470d8e021c323aac7550ef91d4e3bd87528e871dec3a146fb8ef61bea35cc77b0d71199e3cd86668e0f) (ReplayFast.packedGroup 6 0x170c83d4c758076418a614c20d1a29199e02d8666984306248134c0f8c364062406c0d71db9202601c8f369007035c785478981c21e223c3c0df0f0d1e1601887848fff06ec84f47fd80aa423a3fac41f21011f760ca906c8fa7039c83b47d18072419a110c5c30441080613e82008f9f066c71147bf81fa3cb2096c05902591df6068877c8f6f0a9419a47b38b7e3d7a3d5c57720f113ae0ca84ea86bf16b46e640ad8f560d7c050408d8b7a0234056807100ee17242e287b70f66076c63c47b38b8a17243ee471f87f60fe4227852b86e611e2056c0ad011a01c403a87b70b9217140ed87dd18e90d7e00e801f0456032c1fc40ad815a1edc2e487cf080208ac06590a8815b1edc3e784010056029e21583f8811b1edc1af87bf015a14cc07280e7017a1c7c2e487cf080201dc03880750b8a029c046852b1ab6356467d85290fa21fe4404452b817a1c7c6e3822b03661eca053c0a7000601dc03a9005014a0074026822b1ab634346ab8c211ab233ec3e983c51d321e22056c5c90f9e171420080a1009a010c051815f014e000c056807700ea1fd46ad8d0d18421f4c67d805f0cea1ae429581a08feb1004050804b009a010c00e80a31b8e08ac13b826d0fba057c03b8d17181e32a46848d23041639ac67747d582aa13ca3dfc7b706be1f3c20087bf017e0fec1fc802b003e0dcc1bf84f10b921eac052816f08f21edc3e78401014a17140f087d48f7f1f3c20085c912a6028c050801d003e01343df83fd07f2032c11587d58f9e01d42e287d50fba344c687853319d614a4404838b0ff91f7665887d38396071c3e947d580e601d40aa8ce48e3f1f3c03b807100ea1f542e2880d039a08f436a86dd0e8a1c7c206838307160e1c3ff87f51ea21e9c3ee8473089a113c40147dd899a197c40947bf803e012c7b883fc8f5702f405f822b00560fe21afc7ab0f6e17242e290ab0f7e076c2f7807500ee34340388c830b8a1f3c2e484011aa60d7c0728c21042232c21afc07100ea01dc6418003015a028c050815f008633ec610821106bd1efe85587b70b92371c3ee80bd045600740d985ef0f67171403b80710f6632046148c788f6717143e7840100e601dc07280a50f7e05bc19887b28fbb1edc2e48dc7215617143ee85ef03b601c403b8c7919021714614cc87040632c260dc43504f203323eecdc70b8a1f3c20080a301420074021804d009608ac13b826d0f651efe6718cdf185232c23d9c15f00ee01c403a8c1b18521efc3d987dd19631efc0e687b2985330a4607820b1a2d30a610182071851306e6848d49196234dc67b8c1b042239aa855c7b70f9e100421690a986f20fe2402c43109163a0a3eac5c90fa91c8620686df0e41200e03b88031afe2012853c1cd04793d46264852e8fef055484547cf8b8a1f3c2e387f68f9f171c3e747f99e8a07347a887768f9f172403880750f9e16f40e687f90fbb08f47b38f448fb30aac17c47cb8eb21562260c4c108e51ede2e487cb0b8a1f642de87dd1e8a1dc43ac853d0ab207243db50a584de07fa851c0270036077a850c0f5003600a47b483a4a13f0b7c0fe509d836207f284dce0b00c139ae0198e6aa1330a9419b4ec3845e3b0a84bc4350a37066c28d501f835e407a66ec051024531ce1c58fb098d731ac6398cdca12b18fc31e83ba95db18fc24e82fc92930e2c1c4894895a32bb41c58ad0a12712546f64d9b81ca366a848c3c90a5a110234fc69f02653cc60728f30a11f09042b4908d83660772845c44f09e1422606b84230f31421e30a8375210b15340165083911e21ec1848904a1030dbc20183e6a0ff15e48184dc78372371a83ec5c90539299683e8a65095629f283ec4a7095e299a83dc225049d41e630486030c1e37a413781faa0ef090c83ac04f013941ce036806b017e007c1db408582ce0212838c58d074941be2248466a07706ac81d506d89da0572835c17f01be3892640c07100ee3202635c16702c231aa834cf770741021611a8084a0cf059c833466780ea06bc333506781a6021a772c03901a63b92832c60f08f1418e11a8088a0c314143ab86a2a0bf06bc0f1505d9fd6157a71cc2611c713c661038f18a077080c81d4c3d82fe06925f0cc3d080e2f8282dc6190b9619423c6c6450cd21e3282cc2671d2934b669682071a9d415e37582bc9dcb059c7724fc38d3238a25f4c6191fe12f9e2e7809b08352f6e0c28fc297b32f645f48bd702c62f9a5eccbd917b605945fc4bd982ce05845ec5055839a157a772c0871dca0432829c401074d414629d85568903111c240504f852e0daa826c72d087939fe73f82b6a097080c1038c2ca0933de47c550478542072c29d8f8b0c62380a822c7070719410e0fa869f026941060aa8172a07f090414e4d158416081c68a503d87c201b281dc25b03c540e63078613038540de0d5826903e140d621d8e999d321c9a776c0431dd90f7602483dca067007c012802b1b0611da818c433077140be05f80bd0bcd40b6207902b86e60fda814cde903f11c5e1f485d50eaa1c5a813c4df02950d0e0c7826b0685409602c818d1c8d408e05c837300a600b2810c4ed0a31407e13081f49e5f0fb47974eed81ca01a2369c21b1dda1b4a3edc7db0ba90e0630a842f0b560e041fc47978de61e5c322501d90e620c408588c8a03707ec01180cca033))) (q (q (ReplayFast.packedGroup 6 0x171c7664af789f62bda855c0a70b8e42aa493c1cd124d431e585865b16214316014801f0235430e31e854d0c29430628084fb15fd42fe6e38334a17b0cec19b8277045542ee3138797056d24f61848315127942e61058c32a16f0aac6074afd8a022bf285ac611066942c63768759057642c42ae4d8b9b161912859c63b0c2942c61c1810908f13fb67f682bca1573c840b450a98c2e0aac31c86149e9317247a45011888e0e248088ff39fe61d8a56ac38b15a941ee2238af8924707340e58922a017196443c4a8f87160e245475005860e0ada7ffcab90cb62aca503ca77140d3f8602a83a49ec31c6c20545f9871617e2663c38b137b331c39a84668f07196c4de898d13861124150862d0a7a1e0c3af87730e9241ec2d24f43817e032c14e416982d236ca785c15d21520ce2735c2191e85388e7f0846c9a2f40ec6274ad582162b547d8491992321d8a0b4c1690b8e029a593c38b1fc524ae0e5892a96330aac7c783450c720c846e382f8950718e419082f895030e2c2ab4a47854218c43344a098a7e174c2b7416982d214cc766890e93d70a8415b49478c7a0bf20b4cd1702d2423c2998ecd0cab27ac32a4177812a05da0b4c1691cbe3b34593865b0a662c6249fcdc70fb105a60b48a09127e251c7118a83039a14cc766853d021639ac32d8a81148d39ae29e8a8114a1388e29e810b07c62a0c0e68e23215618e47f682bd05760c0c2fe864d094a11a481a85589cb714f47f64e238ca23e3c1a286010432371c7a187d90ee20c0c8024a839d9a14cc5414d538cba24126a4c31112f9251e7668946927f196432f8d491c46354c0e6853d02163fb473582bd062a24fa711c53d0cbe19643218d53039a1f2c1f187711e8608647c790aa9aa714cc4e34d498a662c52504ca091d9a21e2504c6590cbe14cc5044d37881a402c2ae4cc78ec23f8a661c40d20163f8a591c2810ba217c2590c04d01492c7e29e81cd05420c247ff4acf86123de46394a83939a196c4e249478a66251a540c2a11fda0aea493c1cb124d29de32f8d36936326d432d89b093d7197c6a449479646196c589491f93de196c4f5491185560d1419b4177824205da0b4cecd14ee423c0b48911123e299a488ca77211e05a4488891f14fd244684789108deb0b6c37a8fe8928b3fac15d4911923e33ec3288619128a042c1aec35d0cc224424a2c947159e2a0c32e8a8107162c7c0e5894495072c8c1c58b1f039625f24a3c6610cb2297c541838b128e2c7e6398ad58ec61d943798737123a0aea4a3c1cb128d24861898e22923f0a5c796824f04a20fe4026802b013e02f47a48e5b0bcd24762fe846a92331cdc236416994ee05a47668a67052e3cb41fc837f09e20cc4743490f9aa6196c32f8af482d33b3468b81688a4b0c1c4a2416994ee423c0b48a7f052e3cb41fc8029003e0dcc0918525163e283c56a90b11239149632c8b2114222b5c858891e82d3086453b908f07c61494328860509e205141988e8719f62464567816906bb248432e890e82d3042c0b48a811e860e2c3b887331ec211b20b4c10b0cba2c8c7a1838b0ee21ddc37687330d6211ac0b485fd06ba0ae2567ca5d159b197456c49198cb2198452f8f0b1505149653b908f14fa0a5c79683f90052007c1b98123159e281c292810b0cab248432d89188a4b0fe41b9821907c614945898acd163a0e2c663865519860cc41bf84f08a4b196c5918ad91e860e2c3b88cc70e6614942364a079426196c5034acf8cbe19645048acf12362c54858c38b02162d8c32850af83963e2a6e0c38b1b813c2e1c58f0aa15b0aac7cd40a786f2029a847c1551cf529de53b8ecd211e42ae2998a7ca153057477c509f828a1392848c2ab069e0cd2847c3ed00fe19447cc86050c0e13c419a8159068e0332840c6630cb61faa722c50109c114ae03f802d023614aa686c0c906a12bde27e8af6950b1d647f14a7981ee046a53bcd0d1b6529a6534865d0cb229da534ca790cc22c42533ca690cba299a534ca690cc22bd253fca850cba391253eca7d0cbe198432c8a7e94fb29f432e8663163929f6544865b14f941ee32984e0a0f3196c4504cfba0ee198467d5077942619744ef50678052007c0905063803e077a82bc457005940d639b8762a04f064407e815ca0331e3c3758731057217f42344fab9f5611a2802c6ed05793f6e08588369f7b415c3c74f71805a0acc7afc4590c293d4622484e71bba119a785c53d1e16155a488c65912213cde08588228ccb038c3324f2d885e17c214ac29504a929ee53d865d0cc62c5253dca830cb629ea785c3a90b513b761c48dc29a1b343473dcd8d09e139ae1848fe89c4f01647134e65821620ba711c3091431373618483151079299e32c8a669b3719645414d5b81ee048a6acc4b3096a129c5534d578966129c4534d23895e230a686cd0d07da0fc403f815b0446348c016841b00aa0a6412a4d0d87da34326a9cae70cb22ba26a4c659123534de32c8a089a47087c0ac80cc9a2f18643284d158bfa0ae2689c8791a1f196443d4d0d848639ec2f84d098c42189c4ea4cfb8cb2278267bc0dd20691c5e21387168d6b034c35a4cef81ba4242042c0df010933ae3278fda961f08345874ce581c60a3a671c05b1f79337e06c81a08a0f10842834cb184ce39922c3c4330b0d321e03c8d9a9907) (ReplayFast.packedGroup 6 0x3060a780c09b9729fc48285c71fa2372c543808114d229ac67d865d133229c40e68501211e051427190e38e921d647e9508f86760864884423fa20e08fa6e5c5c71b96102a51cc62b0c5a28e2543c5c7082e42ac2168a869b97055484783370676372c285850d1f45437629e9124a17f07244b050b1899e14da84fc0bf0a3d331e0aa8337068e0d243eacab3081605546e580cd07da142c3ea4a25888e331a50ec3891521262e0e489688ebf14f43ac875f131628948858a1ca10f138c3a4873320de42161c488a29fe70e1c7fd4fab854237861c38f60951b0e2c1c48a8c94d711242258adc927b24f443941bf836637820bbc15508aa29ac0bb90bd067618fc30e81be9ef302040bc4f619fe60ada4a2c1cd128a3ec275dcdd506d51dc62f783668ca70c9c1b145a98e921dc42d485a50432194c84f833a9cff3de42ac4a6d8c7618542a5c54b2109299632c88f48e9b189c3a64a2794ca29b2205c40b0cb2289a722d0c30059376e0aa833682ef05dc5354a27944e23d26bfc0550746352601581dc9a5718ec84345118e5a1af20bbd0e302aa11547d98337217a13d42898511069a007401583f902ee3eba535c15514d63eca56dcd4915112b163ac86ed057a0adc08485fb21ba11e24dccab302aa36f485e833b1b8e26e2535c5131f0928de7d883e50eb61d142724a278cbe102a4d8ceef12b1102e20589b111e526e60aa833b038200ac19b83491f66115428884f51532372c1fc49b18816263632d8904923f171c20d48b9854a438c45c48f18716246463948b99f1e0d1418e8dc7217e18fc87547cb9cb210ea3c6c38b18e640d48374783854a36f419d82cd043204247d5474d85420c243c645ff89562352270c4e111d9102e2058be911da102c5f484e18cb623ea205c4e1223e102c47884e1123e14546ed8b191d76102c5f4853d219242ac47088710bfe11142fe844b13722c0456281cd07ca42c43b885a50ca634aa2ffc5ff144e26345248a3707ca07342808d2a8bff14f415087830bfe1d3446a88b911ea0f9472247838c5a18cc58044e1881623c45f48ddb221e432456d840b163216741cf88e110e2231c45c83e509c207343c189c68e3744047d8440b8f96447c6ed87cb1d76196c58c891f219221ec475859d1206196c2058a2b1476288c1f28d7e881714f432d82a113622304150853d0cb60f9421c838714d6102c88e871a94230a844d58e7f158d26c632d8a9322522aa2495c1cd1255247e6ed8ebb15b6113c88247cb8cb6376c887912b2192167448f88eb0f96196c50889028f97196c4d88af315822a740e6853d07ca10e41c387cb1ec1247e32d89f7123e280a895cddb221e432456d512987ca29aa692d03518e51386224838b07ca3ec43ad874509c213dc855838b07ca076c6924ff39fd63ec278dc5011e35376e7f9865d1bb623d27f9cddb11313d2e81a8fb09bb7196c33188a09a57076c6954d7f88720e1c6bf8f4b081529ae319844b1bb5250652d8a6b12820e2c2238ff318e53aee152811706460b2256dc15515b63ecc2888513014e3aea893c0b70ea6141285fc2ab217e1f6278dc75f1e35438e01390e29cff112c31981cd1cfd44960e682a10cd21d6c7e9512380fe0332890c3891fe9447e5f490c90b3a445a56dc15515b6184c85e844f146944764dd81cd0f951d7e15086330ebd446e2f7836aa23305140b95117889a130c8688475222b014c70651138e221d8a888c4c31ed1443e30b83231e060daa886c2b32179376e6ed8d7e925724ac4c3510b839a0e1c7d84fab9f56169a86ec3830ab913ee27d84fd11a50c1686e8305062220f22d3c53d0b4d44260e6823d220e3f4a56dc1551eb613d40608adaa20f1b7c3b2510582aa13d47ad83ed01821472881c1c910753d460e690008ae307ac2b84e6b88d640d47f1477387ca0e2c8378f510e6a05143b98e6b067525064c981c9128144063a2875aa1ff3c741df50fda06a157a704ce09094528d600e8027146943ce152832321e543ee0b98175219b012c0904a1191824334458491f8cb6247c50890cd13cd43be87788a4a1e343c445450f988ae363a87bc4570c2943d61f18383082543ce6de82c6a1e312a446a50ef895a230a876c3f9003e28d6090817292c728d44db8963200b0a840e39004a1b73e1405d900c9f0b0cec7c28336a1b310b41fc4dc3870a370a86bc1b321ad433622483e509660e1421c846708161c7638e87349ab311246c34ae98432020411e44b995d212e454e4ae791e622bc25988ce8a4b0c44429430d8a4a2194433830d10f1030606090cc95b710b428e4a9fa1be0cd254cc1c3044e0332526ca4d1ab243944674a4d95322a7c5264a9995b62b9c2588a98953f12ac25b8a9e95ff22c432c88ae956701ec01190bc8a4b436486d8524949b2acc2548afe8c4718843138623149943ae4888345029e04f417b49e193c20c5c49b50e9866e0ce403e90dea1cf01ec03e8338a1cb12bc25c88a6a1c7054485e50e1915212c446a4517817e145a86fc2b1056600b278fc07b1e3d437643e8307107d436e1898305111914962928a1a9cc7398c44250d986120c4c43e50d784da08aa1afc33506be185286ac10d1c0e0682869c6190562151c30a50d1889a130c23950cf88660eda866c0c70336376249fcf8f068a24fa7bcc5f71ef1432e025809ca193)) (q (ReplayFast.packedGroup 6 0x1576480853d126224844578861039a256c1508a2907ca0e1c2ae87590b51256e0e68f61070e22fa490c9cd14a22ae44908ad892632b244df8a41155a24860e68faa92071c6c20580ad08d2132c43c41778e9a05da46dc6251b16403a45cc38720a91e564d5900f13391d7e0aa84f482ef05dc38dc5370815188e205844f02aa42f401588b882ef11a4056861b0816132425f84cb1dde05dc67d875f0c4605cc0aa8a7f028a240a311c40b015a186c777817702e613242658469097e055453f8cfb0ebe051438d847907063d842fe86228e3729fc67d875f088a188e534862315722b641c3871b1b0d05de234840b015a12fc265861b1dde1e540bb815514fe33ec3af814508de132446d890395b6188e534865d0c45236e29984f719f61d7c562874914d2139431183e5159905de23782ab0816186c77784bf066e42f41a7802b117205dc80648b98fee3e0c27a479588d2102c05684cb20ee1d7c53f830d20020a8450d865d14a11d7e3af81cd12b51e3605e80bb06a11dce1b883ba8b4b14f42d2475f9246277a234c0ad08163d041528117059a36f40a781551ffa11a23a6c6590cc22282311ca7114ba2a2452a8501146d11a60bc804d038305e40508177a13e14ca056c0ad1cbe05da056c40b02ee1964056829f0c0e0acc15282ab1dde1d7c23481c11322290c4ea878d1455070631184490e9a2482056c1770cb2240c05688b9038102b620580ad11b611a44ae8991148627543b981cd145624c42e38383071214cc2098a2301821e524aec40b0c461dcc224874d13de171c29980c1137a0e0c1c4841313ce1e5621688f10a3d188e4e08a030e9a073418482a11ec2111c1c48afb11e22aba234c9f714662c7c4da40ad8c3a3bbc46880ad15ca23aa056c40b0c3a3bbc3218155137236f419d817302ea0b1c08480ad060613d429b844509ae11a439b87950b26188c3224921889214f44ea896b13dd07062058fdf1f1e24441a28dc7029e0d9c149829b0456076c0e08a99086214ca481c17712060a94155892112060aac1528607053e05dc29e895d0cc23bbc4b4897d130211243a68989142a1e360e6878c9303264c50b8a5b039a2b3a4bec9d9139e275c224896b8c4e3fda4b4c6071dde2602481c1770c8629fc0bb866102ee240c32c899a920705dc4ae896911b6190c32c8a6919f625ac0e685c712620e0c1c4841314ae42ac48180c11c6125a6330861d1dde25a44b5c6430cb229a43b98a5e92d3102c4be865914e6289452f495d82ee190c533494589ee14ca490c66113ba265c50c81cd12420a8485d474d8a7a1d32399c2a11ea118b63c7864482ef102c0bb829f0c0e0acc15282ab0e663bbc4a2875f12ba240429e8969089225ac478898b12623fd40e689cd0c5a263a4c5c38b143925ae224853d12d624c47fa81cd147227324b5c38b117d25a64df8ac9148207341c58f61060e25a24aec9ed141e274c5008a13071614f4224862d1fe9251620589b315e22afc4fa8a3115ea073429e875f15c60f944ae88f115360e1c4a28d3702123de24aecadd14d63c6a3afc15521f51cce205896712d6102c2ce839f05560a9415990fb03b605140aa895d0ebe14cc22484f709c61d24399906f071642124c0c2a50566184c20581551eb613d428590ec92d7181c777472f889619a20bbc72f12d624044c0872f02ee25ac4cc89ad0ee626a45488389131624c24d6c72f12d6102c4be88e89333102c478872e931707244ab49818e5e25ac467497d8a123eca4b5c40b12cf131c29b49639cb210fa0bbc72f21921e0c0bb840b13722acc299850f0182171c6ea8a870be20d9c04a8ef282ef29fc0bb899912b719744e6417782ee299c2e38fd114d233ec0e6890312620e244a0cab90cba2952498cf4b20dd240e20588f1898a14da466cc931a4d1e0e30e8eee8e5f331c39788f10f06240445f8773071626fc57c844708ce1cd43b0898b18e51e0e4788cc70e5e055485e833b02e605d408480ad09ea111451a89010f062332478ccc70e5e233a46dc155146a42f23c1c40b02aa1e0c2e9853709ae164c56889bc919b273456c88f1039225f2397c40b12822c644b5814502aa29640ed90b1073e25743af8449119a2a3c481906f0e5e1d14271850111b52336858853d0ee6233445a84490a02421a466c61713de28ac4d8830714211d7e466875f12b62aec4d689f1145a298454a475f8896259c280844b12c6138c3a487590ebe3ec44c081c91261259e4da89f7146618cc86e49638896258c28084e30e921d7c4f4838713c5258e54e8387158125764ae8a8d12c6259c51f89ff060e072c68e864b1a4d258e4d789b7158627e40e68c731fd6258a4d7ca8d088e26f24aecabd15c226bc4f98a2f12ba2a5c530c1cd05420c1c6f04a59a21e250251bc387146d25ae85e90f3146925064a08dcb02aa05142ce8a75119a2a3c837872f0e8a25ac582865d14dd25ae2258e5709c525066e58155028a25ac4a0859d14c629843b9865d14b1298632e8a6094c714042258a630ee6421a531c65d11292506531865d1281298e32e8a6292d7372c0aa896b15962b7c3b98ac69597372c0a2844b15962b963b988c0959726d456090bf21c6361a4b5cacb15f62704572838b088e119c39a876118e607244b54dcb9b7a42f486d8a35063e0b1a663c40b2192372c66385331bda) (ReplayFast.packedGroup 6 0x39fe31e83009cbb170c2a485b49caf089411481dc8ae318c42b8435f866613ac1af4e31812609526f6c1cb060e0a848004de18916367a6e5c01d1da536fe02580a49b6309ec17190289b170f146b24d75886a10b47994a03832a280a6b9c8db065535a630e832a9aaf036c06f80e318092fd60c2817d17e9068e29481a29aab015c06d8259016d31d65ed821118e934ae077817f21a928d60218a349a3b11347b4847300a636c2688cfe7097e33ee029847299cf014c08d4a158a922852672c00901ba018c33c872d0cee19ac2118a730cc6110266dc0f701f613c2260c44d0981328e2ed8f3298cf059c0b08c6683e7099c0f947958c161e52650c27b03f131a6634816502c231c2634cc6902ce336a64bcc97189d327e00f80689937317c64d81631945326664c81631941325e64b8163193d2f6e01a8bda998f00d40304cc5804a0e8a649c65911f53246079812e991710b4276902a990f10b48154c8583723a8a63dc4dd02b931d674282889853390402f4c0d84ba384a5edc21100bd2c7e0188060963314dc40285329617020c4304afb80362bea582c029003617042df83a295f700a41d14af982fe39747144af5835607c2386c70d0d092bc62e18ecc95cf038476d4ae5837209d40fc49f581fa27d2571c04502412b862158379077d2b7e0ed8eb515bb0a8c18e805105912b6e45088f5033a20da56cc37321b12a562df8a9495a30fcc27a4acf81ea04fa566c27d03fd05060cb81409597042c7f44ac98be639fa3cec0db0f3a018a563c41f08792b1608b8de69587184c30684a2943b187450e4abf9b0611ca55ec31d1bcd2aee18e8f16957301544ef4ab5a1d203f4016404181c610f200bc36f0082005a559c16f02b91a2e02b868a955f160434341d993e20762518c03301e2058406c814914620182556c7ff077e43fc01582e903f92a6e0c6847f13b92a66293818319bd2a5e232838c952b150c2da4a9181b6018a096c0d9025a00cc84d4a8f8cea0182546c54914e92a26133834087f316bc1fc419f81b2067c7208060950f3e242b94a7f8c36185423782cc94eb170c7a7408580720212539c25f19c928562de8a1494df172c7b24a6b8336321a534c0d518e92026069880894c700ac7da4a6185620cd252ec41f1ae9296e0bf89dc94b30f1401b80608d8b1b1433a8a5780be001c0f84a5580e62f6a528c6250c89293e0298dbf0239290e022806894831d742af4a3f80a60e8214ac0930529106603c807f083128e603d807f09e928de4cd84a2946b039405047e98cba1fa2518c6a70ce128be224846a945b3df420b4a2982f205d407b8fa6944b014c09048e1a18223845854a238c7e43da50ec2a31f3528062ef8a010be104962848124943711346954a198a1214c21cac395142f114423c4a158bb616d2509c63b1ebd284603d807d0675283e6b48d710cae35ca4efc07f13bd280e0cd83368467280c6aa8c8b04663462501ca03045e08d46424a0398f608c46884a0184da09cc2da49ff809201aa4fccd21192208d46b049f5832204f2406c03d101927ce32c86fe93e30a9416449bd937a27b647a865f120927a62f685b493c7009c79e49e1868a0c9a4efc373005926f632c87018cb623ca37fc9bd10f5175e2eb87010dfd2776077812e93b30a5c12a49d79a02353461d8d65198a3b1c67349cf92220c9a4e6c659137f197c47a49bd862a21524ddc0e7126126e6259865915cd086e2d1821a936f0bf417c81970279266630c89990c3225a487c49b3986a35841058d4293633e5429949af8176427a4d6c27b03f5267613f85e6933710c41dc414d829a05ca4ccc2a3202d265e1f88412931f0c5c42a479b8f360bda0a9c45d02a6263c4c9d0d909e9263e27784f107f2054c6d1498b94d641ec57149898c7a248430a47178b461c5a36cc6d9181a30a46834981a1ca43824bec2fd12d7040430a49698c7e3d7a4aec10f0059256e15382a9005924861568920926340bc2f848b981920ee2249c4930a4b122430a43138626196429246d991721b62490c2af0059240e13e81fa91c313f457c48db859e0b34151832891ab402416682a7005922e61088203182d1dc608b82ce897318fc22c82af0c2912ce259877109711fde04d84168f2b184c17c431391420c4c56d8a1286270c4c4f044b395722bd42598b1c8ee312dc25a8ab489f713ec470850111a91cce6ab90ee8e5f23ac27c88de8db334d46148c248a4b21e4292889e8abb03e407d8614868f0d1c77a44a98b8619420bbc177119d11a605684a50e35070625b88c282ef22bc25488dc81833d1c3db40ad815a186c23481770ca207042ae86d901820d143b846d98816188e25f853681830304687840b0e3613246e686590c462b5c52789cb156e0e1c15081cd20ba0ada311c53d0c4628ac51d88db1445188e29e862705421ccc4e0879513761cbc3ad40c188163f7c22781550fee188c285875f02e64034060829f05620acc81181091d763fbc1818d0f0cb2218c15c8f510dde2b5c55b8761117115767fe80ac8473196444741c1881602b40bb89031ffa15741558f8f12220d1458c86230432053c1b3836505020a4c181822b0a6e007425f81c108de21840e68ac50db208e22aec40b015a240c7fe85370816132426585a90aba0a7c48088af12b621822aec6230ab916a6446830710a5)))) (q (q (q (ReplayFast.packedGroup 6 0x25b45be80d9219a42ec7a78bbb09b60f045dc8cc713d219e434c872d16861e245de4b438c2e186c26a8e7308fa296c5b649e981b200d433789e917760f2466349e98cde036430b861b09b60f0403041698c06186c30e8f3b013e2ed400f85ed177216d41e28169158e2eda4b6c6170c3a0a5c18947518716111c7354437852e27a421b8297045a1e140af86170c3618741958313023e1d4485d477d8cbe25b23a8c16716f910de04c86190c2e0f042f6859f0ada10dc5a88bd30ea216045cf475181a2081c81b8e1b0cde3a2221bc3c101320a5c06e89e9086e185c30c859f006a3a2402f82130b02185c30e908e886f0f241e283c10c32186c116866f0ce21d4433e877d080210e421b8405073e2f0c5e3842b0a32367c6f08a8b09ba11f45e4817b0a092a4e02a83a68e2f185c30e871693d3185c30e832b06262d2a38bc32b06262ed20b4d0d902d11b3630b861d06560c4c5c3424986de0532091c04b024505362018ac70b46051e392871507d102661488297013203640688b7b1caa2d1204cc6190c2e172404c8147078217b42cf814d04923b6c5c5414d8782015c30c861b045a05345c58b8f172a0e7c1e48401082e2e446f085811cd22e4c5c08269168e00bc844818316f505361e08603045a090483d85b5178a106c5d38bcb04ca41dc2c080a70cf62e6c5e186cd035e086a0a3c0990c32186c1488297045a051c5c78bc51caa090402a8b5119d6414c7e741478132005c30d861d045a051c0a6871716fe2d343c2815f02ce33745b1471780aa186430d8e68829b186c30e8b7b17162d1c3c2815f02ce2d6c0298122828f026430c861b04922e2c027814706e63c6a0a3c09904922e2c5bd80170c3618745c6814700c200cc0a64147883e186430d86790e5a33bc21e8b9108020f6c1cf4099852e0e0c01b8a930e2e09245c783c500c238fc33c872701322b1c5c640998492018433786a5171e090c00b861b0c3a17243968789172610b45a189e917ce026409187dd16b6051c5bb49e98c0627a41fd4b4389ba13b45bb817d0c36187451890cd16b51c5e14b8a93006e0e0c00b861b0c3a172420d871716a22d1c1e2824119d6018433c872d0f122d545ab8435158e2d3c1fb84dd09da2d0c0ba817d146233745a04ac788062b1a5abc60316ae16d421190d9087a100c5a74717802e186430b822d16ca0f041e2859f0bda2e3c5e9856d04822ea450a8265014e1c5c5e64b65806e2d945c78e010cfe38fc0304b65806e186c30e80610f0a19c40af81670cfa33747008b649527185c30e832b06262df238bc36f080e1c5a545c6190c3a0a642e48e9b1d42140603c8c6d04a505365128b5a802f185c30e82970656187430b82970626005c0a680f501ee2de4858861d0c32428c5c380270c360a4414b8501023e05d41218ef8802f03240a680f516da03dc5bc81850c3a18648518b872162015c07680290036009c30d8605052214040cd8bbd09e2047c5bc80730c32186c0af81750486026c5d283a707ee06b45da8bb7002e137c35581488a032db4300860705f62ecc0fc8b99040e06ac658414d8042009c30086070c2e1874302829905220a5c195831321762a2c0838b6d0a0203340a6819305f62ecc0fc8fa705ae2e62280c6070c0a2a2c08390b1052e187430b8313065618648518b871e9e2eec5dc80dd01da00a400d861b0b920f541d285009517187430b8297065618648518313170e42ec07e881b96f2186430d861d16fa05cc0b0901d103e072c40d45018c32185c2f6859f16d614043378e8914b216045cd45018c2e18642cf856d0e062dd42158431076a16042098b9d17462e6c20187f5078a2a2c2808a9296eb386c34c82071e5640dc71c8bc106622eb25b5c56d16ea2dbc52c85810cde2dac70d8207206d42fe30b861d064a0c345dd50bb8c2e1874195831316bd3c1e06e8f06a163006c14c8297213d2cd630b861d064a0c3459a509f80ce4212847c32b1731421e72c843ca10b185c30e832b06262cd2675c02b003e33aa76dc04f1db541ee30c861b073e015420b8373074941de20d8b4d014e1df42028bc2a0df0cec0c98334a0cb3f6c43d4f1f8c2216b419d4943909620fc0ce881a925b24b449189429def22c432e889099af03a40364c9d907e197442a4c9b822e3c7a1ccc5cb073131ae6358c9a8833132429b43998732106264ac07900fa3bda636c0190046077a3e0c7c1192905966368cd702ca3272637c16518dd415603f807d1dc5408e0b181a0a02f11c41d24f7380fa01ec7b94ff78b923b327fac39920ca29ba7f7c02d02b643a27dac2251906094c7d9c0e7013d30a66d289f100a2395a0d3cc29034d3d6e30c861d1eb53ec629481830349399e733877c9f57354c44f4fa78c3618747c1c8651ecb220408588209ebf0fbc2d94baf8c36135a502c65f1095270e077818d025d261606e80db175d24d649a8a0503922612493c9271386071c4b64f5b8492076a2fdc5fb056d3d3e25286171e9e3d6c29b88f29eb7185c4c64f4f9e9e186c32c88d09ea319644584f4f896a29947a5c4a50a6d380e1128f8e8aaf380c2ab4f41878e0f245e24f3d8cfa1f4278dc40f074d3bd606e8a589d0b00947424edb8c32186c6d74ed3931a23ca763c879039a23e2742c6190c36193c00c807f082e0e9a397c65d160d13ee27d872f11e9) (ReplayFast.packedGroup 6 0x38cc74e8e3f040e29640308c4d18b200bc002837107a215a41db8e6908fa3da47128bdb8922311a5e9cc5316a317b463146ff81c2312a27ec56d09fa2f5c1ec80c90176327c1dc44fd8dfe0c64627826703da07a462b8b5109f91bfe2b680c90dfe2f2e3438c588dff317418c8c4f00b605ec01b8a590dfe19bc0f586990e2601cc0078c491c5206446234bc197ae02ec81e4b8b817601b25aac429084a318c62d837920fd2d4670580648dff0c64627805b02f638840398c490322064c59b8c568df7037c62544fd832e064c5a88c4686ab0d5412e834086332e2c05d8b55032e066462b8c6106322f5c033801d17b6318c32b885486332f2c5aa8c4b01b2015c0cc8c61032e315c5c5817b00be19d471f86b90df60c645728c51171a0c6e2108c5c86332d54625819918c2065c62b8b8b02f60b4409c82e7108e31541ab831b0632069415a84fd0dfd2d565aa8c4b188e2f5c5c580d9187a318c5ed81b103723134628803500be19bc33b86990cd62f045e98c56978305ec0c98bc11f3e04ba61ecbd7175230f45e5c0351796313261ecb8b1c5a03640bd8c3d00be003c7e44c3d80ae2e2c0bd80d91c5a1e7c7108c4904d6064c62b4bcd806a31325c5cb8b16ab160405d80c716a92e2e0638bd70b0237bc0ff8c4d1716084c6238c5505c62f346254bdb818e3a8a5e9cec30a112f360638e9117ae036462b80c9018e2d045e58c4d0422084c6298c550bda318c135858103f63f2c5568c5108fa1ad403a8c610852389a5e5c0c71ca12f26572807518a12f0e06e868a978315ec23e802b177b10cc1df4b4784ca318c12c8c530af61e4257ac19702852a56074826f16a91dee06e8fb08bb3107c1b783e88a1317b4629450798c6108c071856d04ae032c23e83af0a0e311c02c818b0d3e313c13a858518a23f143aa85d50bb2168c32b8c5b18c23e8424585088d3f062c02c82d70bca38cc71e86c3002607d22f2c00f0022410a283c3b30a0d14262848f7718be16444dc40c3988e06346308185189215b423e81af0d3e315c1388c5304fe318c31d80cb01862d041d985e5168e316c2d1877b189a368401681031b511a7e12b818b05ae1a7c0fa492580d22f5a2f2c56d0432030c5a085a10bca152472e877b152a1854626895b1d5109362b68c5f04ae012402a8bd7189a03741e48cc70cde386c1268c5104ea313c1038af4849b31342b68219035a313c1378c53049a08bc1088924977305fc0c08bb7988e0bbc62b496b81fe25aa0d6c1ad04c2081c0f8479181d22f5c6258c5d019e02f43c88c4f176e2c3c0fd4bb7819e03a45eb8c5d18961e4462780bd03f6033c0748bd718ba312c3c88c4f037606f4015817f00ae02fc5a083b9077e123c1e0847d18be331c296866f0cea38fc34c86b9171a04cc61e8c5705a20d4c3c64b0f9682107c2108c5b18c21ad4570479180ea05fc13082071e321e44587905905a210842118c5518ae318463183610f9d2ed609d8c469767060c6254bad893a31825d4c42318b92e9e0cd85af174b13d428f4ba387b216047cb83b8973b03a40664b9b830209743894b8d80ea098c7194b8b8426081c62a82e7189d2dfe1ba8f9c96fb2d045ed805f189a00bc0d88037005a0dd462c4b7982f605fc0be8c471892123407e813c96eb39cc62f43df87be27fa5b6cf950ada160468b4b6b84ae096412d825f18a2313c6428c6296cb0d6c0d24b578846318a5aaceab03f5018e06e80628da709943694b519c3a31225a7c07520bd2d366288b4b866231223bdc203045e1dea5a3c4ed1b652d1612d805b03c6391c6fc81a9035e1d541168c510baa0cc42d0832d21792d0e62580eb03023bcc62b46bf8006004435f4b379d2a311a563cc49151705f4625477986b2315a3a9cc4b02fa1efc624450784d6108c1db83b908fa1274248856d18c2317c32b818f0bb2141c3a9877893d30f4483f496d8b8e403242dc829105e12d441a481d858e379c404c05102391c5e2c48acc891f123c24386148d6b125424d8de88a1f2e3c5c58409168d134632f89c6886f2ccc1ac8b36864b4194468430d8942185214cc85b103a042c42b4291852233242038c5c852310242018c5a8133037474c8ac6802f185c30e82970656005c4b68b7c802f026400b861b0c3a0a5c14882d1166a2b8c14b861d0c2e0a44168830d064a2d7c11682991696026459a80170b922ee421b871716d910de40486810d7219fc34e81670072185c30d817f14b61ad4573847d0a4242fc1eb84d085330a5c14882d10132143a148c437052e026414c8291213e0074727491388663adc2c4802b077d10de04c8297210a10dc00b8299052e172471587178e2e185c30e832b0626206e7a78bba8e2f185c30e8e7310360c4c70883dd21761c5c5de853316962ee40bc841b02ce102429489129037185c6b44437886e185c30e82970656026400b86010c0e185c30d861d052e08b417e830d166a2d2c5b68f3915c62d7a21bc0990c02181c14b843705fa143e7088b34886f187430b82970655026630b861d052e0cac04c416988463c1a04cc9e90a6e187430d8017086e433414b861706262df485d8099103627a42908243053217245dc8533032a39cc5b6817f02d20f0426b850f151505a606c8cc70cea19e435c872d0342110c0af840102d127a621b8099002e185c30d861d052e)) (q (ReplayFast.packedGroup 6 0xbcc19d835106a63754629828f0dc61a9c6108c61093e0faa2c1cb4101fe04042c145ad8b5e0cea2d5c3190402315c08080ff1682160c4ce458b80b601cc0c4c189016e1aac61045898042029c18c80cd0402315c0838c4f020203fc0148b411b520f645eb820d0416315462982e506c21e3218cc1e101fa3124545842b01fa31240398009083a041c627805b016e1aac0768c5b184210c4630430d977a2ac418642f5893a2ef2178c0ff01fa10a42138c6118b636e4570420181fa0cf407f833683c31bfc62e41078d5203fc0808b4105ea1854013858503f502a62c2858b0c29002608380091682078462d820118c609ac0548c56840300a401382010b1216ac15783188153095c004802703f231740f08c5b0856041c1328c510b62002405a80b1015203b40148b4105a20abc17782f112d2185462383b708ba38a41e085190d46100482641e18d5a16b40f08c568b5b0abc083800900522d04135826318c631442c485ad063325a45de41e18d5a0b4400480b101da0bbc62381e117ae38a434d86a7063210cc2188c6318c209946108b4c86330024014802106320f6463185890771078662e80b10d5a00241778c4705a203b41718e291b5619d44f882f1055e0f8c01381e11d6e318a0f0c1070012006c01385d104ca097c3d98c5118a608945c581e117991ab600482570d53009c0fc41078012095c01381f900121ab4631826518a209ac62b8331189200a4010801b21be03b405382d105de311c083845d212636cc6308c5b18421aa434e8e1c8d5b002412b80271d45002612b8021004e029c627825b04c2314c6288ab700123a6c1154009989e0984628826718ae0cc401480210036437c55b826918c6009c0538b410b5a002463083eb08b23dc424f810687d72e9c22e851e8013313c1308c5104d2318c2d78c5b0b42099c62b83311892096c62980a70042095c55b8b9d17ae312c62e80b5016203b4014852909be308435486ad1c7e1c643ab83eb0a0a002423e90cf0782142255bcc4f04d210cc6314ab1885e16ac7e04753831e1d4c1728c5695573df45eb8a5587a23164492c0370cdb148c2108f06875b029c09e41bd990a2d0435a8c61037606f42478c5f0a46318c0dc8c5104ca01d421186ff005600741d683b9155e0f041ec8c5917ae015c0a38fa108aa37a42508c47031a37dc52c41478846316c1488a550b460dbc0a343ad98c6314413280750dfe02fc21583ad18b616ec2d189250a07148c211805707922ac47948ab715561104281866c990b00ac1df8ae1177a0eec20e843118b6318c6308c85189e06e462885a307aa0f641e88c5f17ae31647d6852306de051c3c54c858862318420e8c849963060c7364c8587820f541ec83d118be2f5c62c8fad0a460dbc01b878b19ee1c941038715189a0fa40d985a318a130f60c58e3f00b21bfc5c68c510cde003c3898267189e15ec7e54bc18316016437f8b79171619bc71f8699026638a423e800f05a6244c6314b8b8dfe2d0452c8c5906ea01841e083c918be1eac2c0848f07752de60c580590dfe000c00280351c52313434e895f0b12318c169c42304d638ca0c3c05b035e01d437f820d05a6061c6fd8c490d86338c5c68c610316311c07e8e7316db3b4462f4b5580b6314403a866f0e262d0e62b818118951de61058a9082d30f040b4878918c105a662c852d07b21de45eb8c63006e05a23bcc3c10a5a1bfc219828107b215e43438bd701d6316452c86750cf21ae43968a5500fe2d0c77987790349295637f8c5b0522107c21d47ed8866029c1398b9d003236da3bdc47d09ba1412289c36106a1142606c806084370d4c37f8c4b030638543bd414384ca086a057c0af003e36dc6298b6b1896037c1bc8c5b00ee0dc462c837b0052029c5a08c5d082a0a4420f850918be14b41e1843b0fda1c8c389817f188e3b9c24e90ad0285142662580df16f22db47218c4c815f266c0578581189d0c66053825704be0c62057c431076e1274623849508fa266c2b68b4118ba02bc37f85791b52318c1348a550d3e31241978c5686332e7462940af98ba108c83f8c62814f02bc5eb80a707822e2a057c0a70782317437f8319189e03241e483c518be31643438e83100a15b42bc847d092231846318c4716aa09a434f8a5518ae064c62440a798ba1bfc18c8c4f015e108c210841f18c6318462d8199033606541bc8c4718ae312416b80a717ae38746d58675032327a40bdca5918b1029e62e80af083e316c2108c61014e317c1eb8de0814f0c646278c5d015e1084630819b18ae06646238c4b032a3e7c20f8c5b06f2108c63186ff0a5a3cac351872d0886100405385190bb6144c5de40af98ba05ec62580af18ae065c0c9819b188e3e7c630819118be11fc09786a309fb1cb43c441918a122f02057cc5d0dfe13f42848bd7015e312c18c8c4f00b605ec1338191188e06647368c6083230c64627805b18ba1bfc057817b04ce38cc36182d703ea004c37340af98ba1bfc18c8c4f019201dc03980af18b631241bc8191032606546238c5718c21a7c23e847f076e0f5c62f450998ba1bfc18c8c4f0a1201cc001800f189206440c98c4718ae426c79545098632313c61e8c63190a096c2844c85987a318c62e86ff09fa0c64627817b1d3a082c2844c3d98ba1bfc27e8319189e016c0bd80c904d2) (ReplayFast.packedGroup 6 0x7f2174c3d918ba108c16f8c5316d61bfc62582d5188e05fc02c8c5506b602bc630852905d21aec359866b0e2629cc03a800f0412314457c8c4f05a22b9216ac2d518b90ba637d8b6485ab0b8462582d503062eb2170c00707590b5616a8c5305bf03a475642d585aa2dac6258007014e2d0416f8c5506b6312c37f8007014e04f4248849d18c214d421087a70f4a384a16fc3d900da41cc09d806b017e1264170801f1b510b5662580070a5214b45ba8c608523011c035427f831a063c5db4135826a10cc13bc1bd1c9d04d60c880a7203504ce0538431026609bc0c8901a826710c45a08c5304ee0efc23e849d0d6a311c09a866f0d3207f40fd82d104f604cc0c58c5684ef09dc62f83c90dfe00ac1b6837106f2316462d841f1f96240c628814d18c509de1ea8f9483c3084c626857b12bd0646852895f189a00d46258c5d00ae033c05e8bb903123154109805f1c7e07ec7e58b0f18a22e343c88bb683130b4417382e305d20b7c6238bc118ad05ee01a81698a12312a098c20b0df638fc03241298df61102076cc59006e0f24105809918b619e439686770cd619bc34c83c90416096c37d80a708563df4570868708fa316452a8c61093a311c05b8c57051e0d4c076812906ee04ca094c0b3030a05a462440ed806e19bc70d86710792082c12d86fb00ae09dc13f8c5118c601d46fd84230e2633940948666816f311c0c58b368157150c2b540a986e227a2004c1831f7d001e05b8c4703c202dc623800702f6313c16a8c5505ae315c0988bd7015602a42b682d10012029c0c480ed0a26314a076c0b7188e04c45eb80ab015215b400480ed00521bec105819108661b146d5812f08fa0edc1e086bf1d39064600486fb015602a42b6813117ae082c5a78c51016e311c00382d718ae318c5a2807316950626138827718a6314437d820b169d05ee2c080a882630f6400d806a820f31742108c60815702a462e84230af2318a054cc5d005202a41dc83c1016e311c37f810718c204c45eb80ab0166061462483d118b2296433c872d087a1004810829082d300dc37f8099087a316c2009020815700a405483bf016e04c45eb86ff08fa311c076812f015636ac21186750322318a098c0290152127a083c6ff005202a41dc80b7188e063421080ab07b22f5a055c02901520ee41e083bf08fa02dc623800901da04bc7128dab00062a3a054c0b7188e0024076841d086210ac6308c5b18ba063403b86ff1c4a317437f80b7188e016420e843118c20634004842b18b601dc389866f005211f423f83bb18be0f3c1eb8c5914b22f5a003c0070862318405b8c47083a063462e86ff01da00242158c5b00ee1b9a003cc5d005202ac1dc856d076e002437f80a918c2122c62f80af17ae05a409883c918a61a846d581071bfe19d46278061000e07d20b4c02901560edc0548c610916317c00481310d4236ac6ff83c90cea04d41788c4e81531bfc01480ab077215b41db845908fa02dc623800901da2d040c684211c7a01cc2f28c49189e040c05440ab831236ac33a816917ae02ac627810718a6317409ac6fb14b22abc62c4107804e041c1378134815705a45eb81891b5619d43508dff07820024178817b18a602ac083416983121a8c39683d307ae312c62e8c5f02d2314c08387ed16ad05ee1e8817b18b90bc61058779000e07ba0c4c0b7188e06240f0c17f189504c605b8c4701da11f40984189816e311c0768e28820f02dc6238059001203b4014818904de09c41368c4f18ae31440c58075020e07847194189816e311c00480ed005200840538b41019a2e740678bd7189605fc71486e71b5601cc0018675189201840818105063104d65d48ea318c5041e34e86c3026a3afc80f4101886210ac63084df18b502de00480ed00522d0407e80ff0202312403980b70312041c631827304fa314c62786fb00b60bc417a8c61061a316c61084251c310bc6083858318c5041e08080ff1682369c05b810718a609bc627805b031203f4624807300120bcc17881e10d110bce07e8c49016e041c629826d18a209bc62781af0312032c00480ed00521b3c353821d029616842d184dd07fe316a083c0b70196040407f8029004e2d040838c4f01520efc09b81fc820f02dc05e801b020e082c7538bd6820f1bec0c480b7019603f462480730052041c630842905e62f5c1f5856d093f0f641dc43eb8df602f481d8e0518990bce0c480fd189201cc00480b70196040407f802916820bcc18cc3c11b510bce74e868b0ada00dc5e54107816e040407f8029020d08063c38c4a820f032c083418981fa2b1a083cb41093a369c1df40b7989608046318ba901fa31240be8073001200840538319019a033c0838c4f00b61a44396818918b603fc01480b70ada2b841dc8db9078231843c48c5c816f041c627805b01fa312403980090042029c18c80cd019e02dc355818918b6162408080ff01da00a45a08b4f18a2052c26e83ff0b621854250857d077d06261008c63084e00840538319019a033c0838c4f00b603f4624807301fe002407682f31b72062463042f38402318c21383e30042029c18c80cd019e041c62780fd1892040400480ed0b162e94630420181fa040407f8b410b56080478f861484030c6405380fd01fe080462b85ab0b5a316c2c48021019a033c624800901da))) (q (q (ReplayFast.packedGroup 6 0x315410a82ef18ae0bb4170863f05a202dc06780b9093a318413f8b7d0cde1bf41aa40b7800e029c08080c3086231840c68c47027a0404061843118c2063405b8c46818702bc5eb81350266313c10581010296311c0c58c57014e3e8c62880c301da19bc70d8dfb0256211a0a5c0c305c103b60618c5d015e2f5c09a8133189e082c37d806300ca31641e08e80818731740578bd7026a04cc627820b0df6029c0a58c571f463144076856d1c72386c33780c3025312445b640c3815e2f5c09a8133189e082c62e80a70296315c7d18c5101da15b471c8e1b0cde018c62c83af0202311c0c2818d1892318403d84950916033412680c281db040462e80af17ae04d40998c4f04161bec05b8c47031a31842458c5f0792019434380ec816f317405b8133189e04d40578bd70922127462f8c610792148c09887270251052e080818b031e0a2a080cc5d016e04d40998c4f04b602bc5eb820b0df6001c05381ad18a2040462c8037078a018c345866f00ee004470d8c5b03de10ac1688fa3043504060d68c5100fa317405b81350266313c12d80af17ae082c37d8057014e0dc40808e3300ee316c2158fa3019a315c13c814b0ada141c35f81698782367a0a5c07718b610ac3434101835a314403e8c5d026a029c0b4810107723e8c06683b718ae09e428341018d8602bc5eb8057026a1bec05b8133189e096c2158c5b00ee1a24353820b086231847df86e1051e0d4c06581ad18a2029c0d78c5706a20b4419881ef1892004c080814a835f04d40998c4f04b61bec0578bd700ae10ac62d820b086231847df86e1040106b662e80b7026a04cc627825b015e2f5c10586fb00ae01d40d78b4f1f8a38cc2b686d11c7e018c62c837102d23df48188c5b18c6168c10e4169815e2f5c09a8133189e0f040984063806e0f1403140b798ba0c6c63081350266313c12d86fb015e2f5c1058107016e315c211841f18c6316c03f8ef2828f15e47dc4107800e029c09e849d020d04ce0998c5d028e09d4628827d18c6032c09a86fb015e2f5c557858118b23df40b48c5a826731740578bd70b020bc40998c6083570a8c18f82c8828f051c62e418784b206f20a3c58104ee16040538433203504d60578bd718a631740a38c4f04de160409a414798ba314c05381e3028e108c20f8c6318b609cc891414798a62d446298147035631441308c5d0dfe02bc5eb8057030e01d471986c3203e0b440f18007014e06b462d807f019a09c410dcc5705ae2ed20d6cc53028e06ac628826118ba1bfc0578bd700ae06b40c3c1e3035631440d780af17ae061c1068c5518a6051c05380b3168609c41b080cd0bda0a7403f8c63045a316c2d186d283c706ac6288261015e2f5c0c3820d18aa317437f8c53028e015c20e8431085610cc6308c5b18c606b43a9818d188d06b62d180750fb506ae0578bd7030e083462a8207189a317437f8c5300ae029c75082490ffa10c4215843306c231646308c5b18c6312c62b83c500ee09a473a418798ba1bfc6298147014e061c62a81ad1d4209b420e8431085610cc6268c6118b6318c0d58077206e09a46ff82df03c506b60c38c5518ba1bfc6298147015e2f5c02b80a718a201d41308e390d8637fc0d6821b019a10742188e4718c20b7e3a99025188d086e628807f0f860b7c62d41ad98a201d437f80af17ae015c139827118c6315c5a182d2830f31746298147015e2f5c05381ad189a09b46288e390d82386c367866f04360ba462d807f019a09cc1388c6318ae108c0c342e9835a31341368c5118a6051c71c86c10d9e386c337821b18ba02bc5eb80a707c6107c0c38c5704e203343e182df8aea15e42dd8c630b461f1210dc1af04c201d462e8c53015e2f5c02b80cb083a10c4215843318c2316c6318143043639da136cc5d18a602bc5eb80a71d421ff42158c5918b6026601b83c5013106b662e8c53028e02bc5eb80a704da19bc70d81ad206e314463184331d4109b60578bd70dfe3a22124c26d207d051e62e82e90bda318c16f8c4f0ada051c7be8c5b084e01dc13480af17ae015c05386ff049209b4750829d086209046308c4d040e00d45d98e2084931bfc17485ed18c60b7c627856d028e3df462d842700ee09a40578bd718a206bc2d1816918b20dc434383bb1336032c7a18c6120fa08b42db81430a061b4462f902517b505a621383c50491051e1e082df189e17b4631826907aa0f4462e8c5905e6029c7508c51015e2f5c01b8c5d0dfe317c16f8c4f0846051c03f80cd04e205a20a3c14718b90ba616f8c4f0ada029c2f6829318c6317413482e907820f541e88c5f18b20bcc75080cd18a201fc0a3c1470a5a312a179c43105e23182174c0a7175202bc5eb805705d23df42188c5b18c201dc10d416996aa05a2178c3d118b20f5462f80af124a2f5a174c0cd004a0ee216fc56d04de02bc5eb813518b90b566f481fa85172eb462341bd845e0a2a057c0af18c60f6483f801f00d502be62e84230ba20b7c6298b6b0dfe0b5462383d905d206f462780af00ea01dc0398c5118b631246cf8f7d08fa15b434f833118ad02be1ec82f1015e3182178cc5d0dfe108c16a8c4700b20b7c6298b6b189605fc348875707b214a473c840105e2316c6cf877b0a310bc662e89ff1f5906f61ec8c5d168216045d18f970ffe06f41be83bd1446) (ReplayFast.packedGroup 6 0x147c31f817902a20aac03d82e10c9e0bbc176861485df152c02285eb01d50bb60cd817502aa10d428f9097090a14da174c17f03410b860ba82df02f20544328861d0c362b8c2f680ea85bf3f74779428b9872101461b427d84fa0a2c4aa42d780a6419c1d242d390fe0c2c448429d9e3a0eda147c01d004e0472145c94b04fa0e144a8427f8226043c2a5427d9292252a13bc8331196042c43a4275878e2a64720850884db2b9c7038ec884c30e2c735424d81f6415a11fc2a3143a391210ec5c91e41086e07b815c842f012c04f42019e3a0eea0fcc59109b107d60e58fec83e708647c741ef91c22c720f6c551016107a60f481ed1802081c67941ed8422080c5ff41e999da2ff41058ce883cf00f406981631f4a05220f1c5c912d90786013801b03b9076611f8558837b170c112825283772c8c10b41b993f624cc4c18fd513f906be2ed8a8c835b177c77841919f0e1b220c4c95b059905ee1cd847882e32b7455d414b85460b1c7b681d3026e00b209ac5cf04a904ce09988f3119e129c46e4133826617fc4634133896a348a098c0c703f504ae30b86391bca2a0c17d83630f5614944fa412980e209641188df8820f08dc36d82b681db17342b540c38d2a043205bc19b0a3902d62e182250b7102c61f98efe815f074c08c82cc80bf173c3fb403581ee2aca008c0451e29003e0708f1080130fbc2e08f32800f001c168801101da313a003c0af016e03ac0088c4f000e002462380b7001e31445a38106801f017c62b8011189e003c0048c47015e2f5c05b80cf03720cc4624879f005e00d46268e1f0482076202fc0b718ba0044627800f0012311c0578bd7000e02d405880cf04d62de4631805f0cde30f47e140118022001a007c007001e313c008c25b04d22f4a007c007016a02bc5eb800f18ae09741358c5318ba318c061818903c23152007c0af02522f5a003c0af000e03ac05b4007800e2ea45a84007815e2f5c0078007189e0044094c0ed05c6315410a821318a6041e7298c4c81db02dc05e8e48800f001c008c00f0022002462380b7189605fc62e80cf017e02bc5eb80570e2638843378005006e3b447128c5918be11f47414007801e002462380b7019e02fc0578bd700ae082c103820d18a6313462a836118ba312c0bf80110e2619bc52c800718b20014712847d014f0dc476c401180ea01cc5a64007816e033c05f80b9015e2f5c0038b4114b2018462c83c90ad2015462f8e690c961a1c74183710652248450d400f8012311c05b80cf017e02bc5eb805718ae062c0088c5318ba029c62782d71e32003c62640a78022314c0538c57018702bc5eb8e4b189a00d405b81910012311c62e818b019e015c7268ae5037631442bf8b8d1c7e2e2a008c0a7015e2f5c00882110416041c62681b1189d004605b80cf015e2f5c0048c4718ae062c0089059189d004605380af17ae004401a8c4d036202dc05e81f8802300246238c57031602bc5eb8057016e033c71080a718ae002462380b7017a01d4001801118a2030c62681b3020e03b43378e1b025237cc627412985ae07ba083c0b7017a02bc5eb820b03f2313a076c0b7019e02bc02f8bd68187029c0048c4718ae02bc5eb82110186313c16b87ba81872f24053cc57014e313c62e80af016e03ac05b80af17ae002462382d1032218f41558bc0814f0b440048c4718ae062c05b80cf017e02bc5eb805720b23c641058c4d18a63174007c00f0e2638cc373866f0d86004c52c81f518b215b4343400f816e31740048c47019e02bc5eb8075001e314471487fd1b56316433a8a58801304ac6278009020e04a405b8c4b019e02bc5eb80570186083462a82e518ae0604133871300ea31440958c4f015e2f5c0618207189a02dc0538c4b18ba033c3fe8c5914b217b433c8c630e5a2ea40768cef18bd030e0958c4f00120b440948e1b016e312c62e80cf015e2f5c02b80c30f4237ec71f8c5102620d4c0998c57030207cc13382d30ada1c4c631902f083e16bc62d413385c2312c172833118aa27c40b883131ff2250a098c83f0256313c00482d102521bf4625834518ae0604544412b80120b4409486fd016e029c62580af17ae064417782e71772315c62a8357068209ac2bd8c628013029c17080b7015e2f5c0048c4f032218ec0954009816e312c170849d18c2060c62e84210922317c29680af17ae0f2429a8129019e015c0048133075e253c51087f3026104ce4b78a450f5204c60f38712801302dc6258c5d05c2124462f852d093a14d46308129019e02bc5eb80570ada2aac62d800903d207b449d412b816e0b8405e8b41093240a2094c0b7014e0b840578bd7168204a462781910c7604ac62f84891bd2393405b8c5d18960b840958c5f091a31842948129189e1acc06782ef05ce2ee462b8c5506ae0692095c2e1016e02bc5eb80a70252313c0c8863b0cde317406780b9000e2d041e4817b14b2313462c8e4b03620bb45bf41298e7a19bc05b8c4b18ba0b8423e80cf015e2f5c0618207189a03b462f83c90a5a142452c84bb005e316422f81018ad239a2076c49105c1030e05b8c5d05c2033c057812917ad029e170849118be02bc5eb80a707923172053c2e1093a31842488c5f015e2f5c62980a7189e02dc06781310e4e317421085230881029e0578bd718a6029c003813b05ce)) (q (ReplayFast.packedGroup 6 0x1a9a52cc0e11a551c361119038873329bc1cc8a811fe905ee1bd847282af184c0bd40218042055a2fdc54114b10d7e071870c834703840d141538052054a190c2eb0bf50536198835e82570c840954129883e053206ac0d5025107d618a81f4847f187411f481d85462072332c25f0cc9069e06c81a69687037c5cd400f8306003a5a0d0e71fdd2cde2e18fb49647036c63a41a38306068a55ad0e715692c761d9895a874f014c1d348b387120e1c4594b15896e2342588c659095505ee15389fd02f6256a587c4a50a6e04ca57bc1d1129d1e7612d879c8dc72bdc3714a9f82b22a7c279861314052a7e0ac84f482af00a400d8a9f21d2087c0ab80cc95fb325c6338c6f19b12be60ad910c95eb373441d4add858e0b3c089895a95a3236c4ad82c8958f0c3c44744898852122255bc0510059202616382c903c220224a7c2a7129d1c7600f809c881b1c742064ab3828a05aa558c5cf1e411a9e1d986a6955f014c08e4aab823e001a54cc65d1551030606383490181292632c865f14912a3e32f897492e325c44bd4a8d8aba0472545c04d00a205e2544c6f31a292a0e32c8854950315142a389fc94eb190c1894a738a1a14ca531c19b1c1129766c7854505e129662a286da93d3373c2ae48d793d2235a52ac6611b352916015801f03b91b8e3718b089477197c3bc4a318c36113c30a4a238c36360c4c44a21869a0d3c0664a1d85f20bf41a68f0e9437172412a457f803e15fa4fec11913f9077e12781df04a1285e46d81788d4f16243534a0199f611d2353c3a30d4d12ae46f84ab11a112be46f84af11e927f6088802c93f70d141b249e9895623224ecc0f505f9271e2a789b692833d444a04999897e1a9a4cbc4bf0a5d1aee35d90d883bf01340ef4987862221a24c1c44b208d255630d8943094a25524bec65f115125be15090488fe708743f9496d80aa360a3f9c61b0fe5169e3ad876d0b4d12d666d84b492d70afc5bf445388f21f14229845103a6073c016496992d210142018c8c92d335ac2048c8e85170a2c5f0840308122f7a4aec32706d5255608b87fd08f611d402a901292a322e470748a7914e0c024a7c28f0599252e0ae821b03c23dba4a4c5d10ae1250e7bd8efd0159228e1c588a2927736247628468926b185c77e462d8c3a3bf20a0c2e5028117e62fc862c92672b440ad8f5d07e616f419882e10b6e3bcc495c091082d249e11290b5016924962b08614923b0acc152811a9233067445444a18b7a17c21dfc4a10c7a0efa46dc11312b9232e07a813c914f25ac09e428b85162f723e2c7c5059920fe08b87c51ea91ff608b8f550c2611d23fbc20316611fce77e840a8fdb32b45f78207194d1f6e08b84788f9f03cc26e81488f8b184c23c45cd8b9a3c823e1c91d057104d604d81348f83060c0d047bb822e11e430982c88f57082460547a58c6a19323d0c5c91fa11e7e1088c1e8f23113c6c24787866618523bdc0bf01411de6493893482cb1f040b2816702c231923a9c083000d1cf632c89c68bd718942f54089883e101421d8e5901111cce32c89748e3f132423d47199b0611e222ec61508b7117422d802c86ff0dfc50e470d8846110237fc4c70a5d10be05a842f14e91bf66c286148df72fd45fc817f17e50fe621783f88dcf01f460d455b8a76072c2ad46e395fa2c52370d0ab1ead1b6e4cd8d988da7149449b86d18392072c4c346c988aa128a332c4230cc90e461c889968d8b01d412c8e32850f260445741d9850e07240ec46c18716246454046bf882e41d420946bba18a1c7a35ac53b201d0bce2ce85970c6e113426190d11a3a0bcc1c98a368d5b0dc44cd46ab80323312350c0d70d41040602a81008d53034476f46a1880a1a82353c44d08e51a8620f87988d3f15d4343468f919e20d408588788ccf184416a46218cb622622ffc65d11e9099e2ff889a84c7099c1318d328bff213418888728bf703fc57a45eb8c4e188451d45e991c22c422f2d0e71bb1138e0be84e28bbf05f45184275806e09d22ecc0751aa90106211804082a7009c0a944698aaa11a2056c555015916fe20185d88b73173c7e841bf848a06fa2d8c5c7082516b60688b1e8b5717244ec458b8b7a328a2c4c44d1a21160e03c8e848aff0094531454f855e25f220ec41d14b9054e00d81528a4b0ad449541c18b7a28020bbc1c102ed0ab615690c28a3f0dc450b4513a0c22772283cd9f082d140e0288de289c7034c81144b58236047c0298f80830b061464844a7809e0dcc20783a2893f13b46ce448d84f216bc7a34489831e195c347448584f607fa224d1131af910f60f58572884f11246ef84e3021244621ffcd9f1d810fae29d857087c70e2c6e08fd70e690eb629d856e8737042c236437783aa236a0e0c377096207021bbc8a50956229a1adc73321e2231a16bc47105ad0d5e029901686ab150485943418452070a16ac2fb05fa09ec16a431b863e3c5a18cc42d0b650c3629d8a8085e711347b4911508e50bc61518998815716fc05542ef842a307201ec03d071a1c3404342ed839a1d7437585fb0ab102c6058860f15a10b862a78ee285bf10d40cd817505c205e416f85e900f6375430d861d01ee2b8c07542e182ea055421a817906620544170899d1dfa16f4790861d0c0628942dc906708360fda170c2df0f9e10d40cd817502aa) (ReplayFast.packedGroup 6 0x3bcc2f840ed97d203b20c9c1eb106503b607682c5057e0c8c18e80ab06a618742cf863b06ce080c26d89b916ae0e7c6fa81e1148a37f459086e50326057422a8fc70d91080e05583230b3e18ec07682bf1ee618741018afb1b962dfa101c0ab089a03b4162847883af2fac1018bec81db03b40eb82a981560a9e2458532851315e42cf41d78a6e03b607681d70b960c8c1cc84db063a02ac2c682a7051215aa153c6110a8a17ec4a882cc8527032470742898b8e07c605485f083cf00a41d241d7864603b40e1c5c703e103b619180ed1ee6075c26d839501da0b341b3832f063a0a9c2f0832303ae12940558aff05120e0c149859f03ce1e8402781c307960f340b28827087220ba0e1c1c30cbe26320e1c70f0eba070c45f8b131fe627120e1c70f0eba070c39e429385120c8c0eb83830c3a3bf457f84a512e20a4c7f187630e220f2c15484390cbe255a154c73312e50a4e3be897685130c8c0eb84db01da1f120f8c59f0af217c20f3c2cd1ee62c720ebc61d064603b416681d713720d9c30686131b62168c08b41d7815603b416682a91eee0d9c30686131bfa298c56140ed864603b426d8119201202ac22682c11ee6075a076c3671ce20c8c18e80ab06a6079c4dc894f149e17842d181f100960294116828904fa17ec0764289987635346b28d2704b62c8a0f8c3231372293c73880ab06a607c42fd82878b8a15aa0f8c5a30b3e09f42b68c3b1a9a3594466828883cf046480480ab089a0b047b9832303af187453681a997d2167a0abceed02f104fe66a8cd317ed045e502885281830e7c3558dcb022e1ff44b68474815704fc06081a90b2e04fc05580c10352055c864839e82af0c8c64d877102ae3fdc6bf41a98156135c08b817917d2013c7fe8e0c827f02ac060813f064616443dd8f930a66134a09fcd9f0156135c64d8117107e147c2d8845302f22a2c3bd83b68183187477e80ab0f421c6a055c0ab07260a4c7b980ab027e0b1406081d10ad2075c38c40c18f4202ac09f80c11ffa35fa060c0ab052604fc16282bf1ee6187477e847908a636f40608790827f04fc149832315fd04fe09f80ab035211c47b741c39ff6324a0d4c13f015606a47fe8be91b9506a60558f730c8204fc8048a0106e200b209fc293064604fc2528537050d04fe2ee80ab052604fc19182a70352167c2a6857d14fd04fe2ee81a90f4204fa0d4c5c50a8e15aa09fc5dd003a02ac7fe80a51f020a4c01582a703520c74804813f06460d4c30e859f0ada153477e8fd107fa17bc2c083b7038626cc2d1836708620cc40f38b651912096c6d681f08bbb0a4c19180ab1ee61774804861d0f8a04641608b510b3d17762e2856b0c2215142ee416582ca081c57e46418c2611442eec9fd05990bde4fa82f6851737c44af836283cf2fec5fb8c3f17c630ec621828b0df6301c26f80f303cd0a4e5aa836a850f0a4c14344a192b62822149c981168d0a2e61d8be308123102119c233183a0f1c6a5423387920f0c60c40ab815605de148823281b7007c1dd40ab8516253c55d85e11b4a0c8c26b81770156168c2c340ab81b60a2c6d2832306c23dbc84c80f7023a014c05582928517036c14585dd0bb60ef2145c0db0942036c14583230bda0a4c6cf87b28527167c6cf858a8517413c4f8861d051e01440ee811d0b2e16342b180f70aba244432040eb8b7a176c2f840db81b603ac119d0151edd03ae07580db129e2aec145832309ae05dc1528f6f217a03dc08e804b0bc20a4c1b385a3066208cc494429385260d8411583348bc3393465083668b47168c8258c11041634622d1cd390f3e342a2c3ca8310a511766968207078a349a161c05307490a2e06d8da481d7036c2d5861d1ede012c7a485870239036e1488a570646135c7b982c316aa0d9c70f8b571b7603ac02a804d03ae167c29b80da81d7295c15f82c306463dcc26b8b5506ce387c5ab8dbd018236ec55e8673051614dc075428b8c3a167c3208af70ac6117437e40eb86ce036c3c180a481b705dc26b835301d60d1c2f085f10b8e275c4d98d9f01b60a2c2d188bc81b72d345b2825b01b52d966c58d6696af07542cf85791e912d562f78fd094af27c4161c2c500a20b0c827811d101200a42c683ba93af25f47ff49b3983e35341e28d4e8ce715a44eb421581a6384a106c9b3042a08241068c2c842b307c10a8d3881b7036c105867293af35241d248298052007c08e46e598d6275c4128829070a209a361c57d0539117630e8f73054a1172144c0db04b60a243728e3f0d86295a120c24121ad2d462be8f1d1b460a725a7c21504260834682481d8aba20725a6c0330062001a2d1cc23188a168c61f4b4b81b20692167c05300aa0b3a1c9d015052227fc3e2415788e20e4c0ab4b4791e612b446e4a0993fa0b22315c62b14112d1629e9120959b0b1c16480511b2916162c282fc93130e2487e8edc8edf347c61982071a8116963ae876f1fc643d42d248d5889e264c1b984f48a973e6c2a589888ae314fc2e985708a03172403e8500873b325474d8e3101990e561ca87c5073a23520c4c1cf03112a0619d906f043529be258901082af055c1644993889e264c845446188c23f8a4f5c1cb13d5277e79b889492ff429456685f08f3b082c3ce405f97ce277c02f4923924624b40e4897e94bf196452f46a7897e))))) (q (q (q (ReplayFast.packedGroup 6 0x234415a8f510b2623fc3a3888e8473196448582390f1e208431386fc84731bac17682991fd224220ddc7031c5d06be1f980b5124e183c4994191844a3d342178f99068d020e2aa89cd0106196446040838e9a19643cf80830df606ba041c659047206bc3be81c5010602ac7a485930ba206444b086e515dd06461c5855f11fe1aac42a40838efa06bc5228a930cb208e431380ab038a064443181bb15e6245c7e980830eca1d8436f8793047a191410c84a50956286438741bb8b2612da0c8c1af01561df45228a930cb208e40e285bd0b2623fc29d8f8b03221d6c3b384b712c207ac0dd83ea896f0e2c3be909d1642218c42a88ff106e020c0f58c7e884f0a941128f63084e41bc014815c861327c461482a5150106be0d788b3035e0c242ed84b7035e1df40e286a7054219648008ad68bb71df441385db1e92076a413c1af061212dc0d7877d038a1a9c15090490cb22b4a353c659145512de0d7865913dd06be3a68659104e196425b877d035e17e610e81da835f1df40e281db0d4e28cc4b082a11bda412457981af15dd12de32c877d1176076c10e8d0913ee28342fc8593096d22ee3be81c50a763e2c3ad876703b60a5c2e485f113aa252449b44b793ce12dc4fb434185620d023ddc6590f7511ae1c5846a9167198452f48a3839208f23bec77d0e99155e15085568613228c18a830912711df63be81f3157627ca1c2c8bb11920e14455456b916615aa451c8a3125d24563288a730a66181c2858fae8efb1df40f98303209d1df60f9877d107d0bce2c882f2868315441a04189803a062247dc30713d51fce3c189548d7710b435d448984d61222368c0e1196104a61b78128896b12d47bb45f78cb20c945b345ab8cb20c9215ac4b70be90a561938eba83e727342d581f3043a23ec2fb8659052a0ad44ac890712c225ec0858b2704c22a243b242b5856a24545608ad7021614f40fa42b583960ad43538af30a7a0c940fa46a7856a0e2c2af87650de61a9a2fbc1f3052e320a2f9c36713c20daa2f5cb3f176208445c84427816a10bc1fb4295939a07cc14a8d0f03e606f421345ab852a07ca292c61b0951109e2d582970b9202ac14a85931262109a14acfdf0b923a1c29982951de63d22213c2171edd07ce32c88c10cb223ec5f48427157617ac2f987f30da223ec21386590be6134432f8a8f1236020c29287650dbe07cc85345258cbe14947c58ff3162e164c4be45f38cb223ec368852517d2109c55d85eb10c60bb43c785f30eca1bcc15b85f70df917ce2af8559070617cc4cc864511e7106425846fd9e961912368c659084e2aec43d45eb918226fc43d852510c60bb43c785eb0eca1bcc15b85f70c8a1f1447884aa8bd7157c2f5838b12c11a9e19282bc8bd73fec479838b0b261bf2213c9cd15061b4437d86d10cb2109c47d8be910c6164c35385eb096219143c782ed13de1d741768ff313cd23ee32c879797d223ea368cbe90cb21b4447d8863039202ac31688f10bd612ac322878f0eba3f4c7fd8ad707162bca368cbe90cb2190c3cb86d1064e0dac5c38f028f2f282c52589c91e961e5a479c38b070e2a72470c38b0abd1ece321865f1492281c58b87478a4a25ba398c4190b3d109e541865917d223ec3d9888e83731d1c398875d0cb21bf421381b9161a0bb44e044f380f601fc27948df826e0b52044c0d7011112c646f84b11161199e307866685ef0aac1a28f8f1b8e0bda466c3db0a6d17d608585f5203219123cbc6270f2e4012451c30f13a120fe57a830f062a2192417cd21186a08446b048278c86420a354ce670d511ff6055874c8fb73d0c2f847c5962a22c23ddc98f11411df63be874d1506324c0558659111e19642c987b391fe218c339c53b0ce51e7e56388548efb18ec3a64513831a144a37ecaef15d625847ea89b488b7213418b889a86eb0dd437e423f88b608fa2bbc57715191dc670887708ef7164c26b47719d5e094228bc0bb0a2d1cf647483e5117d1cce7be90310b6d1c666c29027094506f60de8f6e8b4f169c7e9470f854a0cec837894a8dfb3684791439d8b920e7237dc41901551b967c586ab9f120faa339c63103d62a1c7ea44a1815e0b1c0e784a08c8342940ff827b06cd18ee2cc80aa8bd30a3c2f4400798d2326400345539b960dd42a9424d805a093407a84a2837b2cdc02581bc8bf726ec04e42f785ee0cda1fac5fb20a90b8601683f505c117ee3078a388bd342f410d85e1818e08ac83745dd8f7e3e140cb833686a30cd483783508b773df474985b2833b067441a45b19a02340c1e28c068b0b3d5c27d456b914a228c45542c390520b0a2a3c0cb1a19147e29d856f1f1215620cec8f3033a227a257c9191121114e1dd899b15850e667308b0c872b10cc21585ba8727196c47f41ef91c207bc2f484f9160d0a9e32c84ae815705dc055429395ba073c0e98ad084670a8c30e8a8d159a1612076c293094502ae5aa80aa81d708cc4d940ab81560daa060c0c101d60f1c1e48d6281d730ac1e18c2681832d9461640ab8f062d545f480ed01d60e7c05580c1097e0c8c4de40eb81da03ac19180ab07260a9c26d4393889a1f6a075c3230b3e03ac07685370af23d24205416582ca2f62076cb5501d90b362ba848e8387197c42940ed97d20c8c0e180ec85530f1c5ec40ed81da0aa429b80ec8407) (q (ReplayFast.packedGroup 6 0x2a9a165c65d14a50b0632c8aa684cf1aac13342bf990e14ba157c4b113321f1214ec5990b1a3df214dc01906090a2e447865b110d09fe30a8da102062ae213dc17902ea03dc57142678bb624b44ed81c71329081610286d883ef0ab40fb870c83bb07743718b02809b2fa40d9807d211a007c0268a1703b509861dc857d1b52125414e423f8c0e0cea0f3c41f08061e2a0f0c03700c23bd406c8cf883bb1b8c1cc41d181560ca42c881d083a72b941a8827b0f6d07460e882bf01560ca430e81308327064c41041d19ede02ac194861d058204c20b8c35104e21eda0a5c01b03cd04c63248200823318744b54113877a0eec05f8c9e8223006c1578ee8816b3b1c43040a38b5e179a00cc0a31ee602d42c68018816b028c181801902223c5c6f3805103a202d417840198222028c00c83030232044c7fc8a7a82332aec055828b05ed0446088858d003204640888591022504660518abd01562aec08882a306060a2c1884111814604645f4811082330c0c4fd411180320c0c088811388b623e2088c2a30c7204c46f3811105f63c5a05ac6190c1e151405a410f8b561a3a05ac63f1242237c01640a393e62fa4051801904cd028e00c812b11f1017e43088bf023e1a3c05187531069006614d855500be008c00c8303096e078478b81dd10323f643f4405f85960a6c2aa83030296017c05a810f07660a4a087cde704fe044c0878f17054618745228eb5128e18f42818493092e14c205ac05f02960b2c14d8303016a188c78b81d31bce18f411940b580be0b2c14d82a30aaa0c0c311880880bf052c31e829b03c212dc2aa8303016a04645628f171bce043c08986eb038a073c084823f1316240402f8261119d04660a5811906120c0c14d82a30c7a379c78b81d302e20c42184c29b02320c0c151814b1bce18742bf84a082330a6c151855506060464404426188d622fa0b8c61d0aed04660a5829b054615541818de71e2e0c4408c8eb4816b052c31e829b054618742aa83030a92271c0fb81711bce1bac46d837f016905c60a5830305361874151863d0a9215540b8881d1bcd05c62a4830314620c220a5c29b060605c40a58ac51e2e379c089810906261e8431f829b03c2187425b8901119e15547678eef088a098445f414b86060a6c0b882a30aaa0c640a5880886330b2c311817183c20a6c30e84b7060605c418c8ac51bce04241898eef120222fc53387510ca50c66165829b0f42078414d82a30aaa0c0c3988808862718b414d41b1836212ca188c63d0be50a2e2c9828a85ef18fc255417186060a6c8278abb02e21554313429b83c212dc3d681e106260c0c82782cb03c20c4c18182f70b7a0dac1a586510536375430181ad063214ca165c1e1096e3b4a0f0c6390aaa0c0c2ff8ff90c9a132c0f08591026107867fb82cb0bfe0c0c31c864d09960eb418884cf03c212947fc86170dd20e244a186e487371974433438987123fec3b1873703920e6c4c4886e875b0c0c36342cb860618e42ff8ff90c9a132c2c884cf094a0b444228841109e0e2429d90510eb61d8c39d87670e22211c223862f079612041e684830ae60eb406e818d059507864c3889082630a8c0f08de70262073c78b46c786d617bc766431190da0c4444a42cb84d21b1a147c1cb1311078615186eb051e0b2c0f082fb936e37c46f782fb018e04f2375c2a31e2e379c089810f1d6a26da2ffc12b0dd617fc44c46eb8cc604ac83c46e990b20c4442b46e590460c4440f428f851e04c609889ad13b226da098c2fb05f204c446546ab8cc61de2353c84b108e213c42084491085083e06483bc840b0814107421390860e2c422420f969e1eac6044205841e08141098c148beb17d441c81cb10ad0bde49f863f05ed04ae1558345025624421c9c39311dd147e2658de486970d2c1b241cd839a147a334c75d1f1511ae692846a88930e1c22486b48ca71cbc53844b78f7612dc2aa89f302e22aec313d08d1f1d17d60e691028be7251c07a89b68bb7155449144d183b61df225bc303209e1eea259c90312be17c20a5c63f05460b1c0e78de710522b340a58df105f9017e087805e89570d143ec44618e9a0ad60dc80ab0c86187404189cd0df623c45878942837320fc0dc861b010624ec15a41c1885e140a0dcc083056a07040dc434987b62f9a14acb3f0f0a2d4a0e0c09b02ea0a5c7438331200d06e60dc80830382102a11ec0f521f5070615a80830c8617046e4905503820d2411e80bf052908f61a490550b820d1c0d68f5e83833bf43038653066e0a6c0a785c11b9241540d68f5f1bad06e604182b50aaa14dc29984a508c2070411e81b90f1d08f632c86450c4e08f44c8446181363a1c16f8f488383020c15a8537094a3424322878f0aaa06e60568537094a171c6e485331d8a07043038a0309ee3f7c32183270be60d9475d829b122a35d40dc442f8056418a15ac643056a0a5c4ae42b58aaa08e60ed81f2810719643cf874d04721e0c041423981063ff415a8d0f047219645198ded12c10ad668782390cb210bc15a890c885f196444782a10c4e14f456585f50dde1ba43b084610cd10ad66f68906847308e472f808303233f6477e86070c06064211cc2391ffa020a11ec1cd159108e611c823d0cb22924268862705da1e3c32286430f66164c259423d94ee08e611c865910f6) (ReplayFast.packedGroup 6 0x350c29685090cde19d438986b904c6138c1998ce0800702146a080cf01ca039c60b8d3519ea0d640c0848b1a8600340018328801b14b474b8508800b3504006826118fa02cc69e80d5000a2e64211841f1a8e34fc24a849b081e0e02002c3511a8606ec60b8cf51a8214b478380051a8e02cc1c44005800a000c06a847d04c231f467a80e71a6a003412f906b093a333a194c05716860ca206ac0b31a7a029e05f80a681670d446a181bb182e098463e8cf51a8214b40738d35001a02140f086750cf21ae4396835f03ce351c69f837901aa02cc5a5835306b234ec3c68aed0af23c4a130c26119e90dfe5cc865084c306ec60b803106a2350c00680851a8214b428486710cea19e433e86b90e5a138c67082611a7a0dfc200840507590dfe0428d41019e02ec3e88087087632bc20f83b284c306ec60b83511a8600c404285090cf21cb4338867d1a8214b400680bb081220340f387d10795086e1bf8cae83770d446a1800d010a350406780bb01ca31f467a852d04c234f4204842902be059c0b18caf19c20dfc10d8d3f09ba107c0dd87f48853039463e8d4104c234f420483511a8633d42968085019e203434086850d721cb421d80b315cd098600680bf17320dc41e9826087df086c67043e999c20eb66458d3e86a3003405f8b9909160f543618f92801b00346a083099a8a09662948cf480c70214184400d9a823514210800d06a234fc1bc83ad18fa03940738c171a6a097c12c80d51a8e34cc39383f91c7e025c207848d1a7a081403143ad9a8a350421083ad0d0a1cb406a43ad9a8a00341a88d3f06f202e41d68c1701d234d467a825f04b2351c69983f90b5e10046d98a690fa2341c6578cdb03662ada1d6cd41084202140678f05010a16b21a8cd41084202141d687270e4a38fc38a83e91a6a039c074835118f90fa66a0825d04be096469d8d471a660e243fa84df066233821d6c0851a82033c21d8405080631f469e80e71a6a097c044400d9a823514210800d18fa039406a8c1719ea350404280cf0687015c39387231c7e003c001806081ab02146a080cf088100366a08d450842021406780bf00e200346678059031a1c4c34887230eae10ec2008409080a34f469f851909ba141423e847f1d06350a006c00d19e902260548d46801b01c46a08d450842021405e80d508fa0d0c381800f00ae00040068c1701d234d41d68d3f080a02241f4822d046a08c42d08d071e8e34ca1d6c057182e0f646cf4343810a3504067866f0e4610ec20484051a7a34fc6cf83d3163e305a06acd45030601c46a08421010a033c1a18713224e1c8c26e843b0802101406a4343810a015c60b83d90fde1fc42488534810b350405f8b99078202146a183c90786305c69e80e901ca0dc40548d3518fa33d41db8d470a5a11f412f83ef1a8a0eb40c18da90686126402c8cce87df35040428d430792305c0748d35078634f40548d4704be108c1e080bf06e20edc23e8cf50a5a039463e8071019e02ec7938ccf00b205fc73c83cd1d9610141e5ccaf07670dfc69f43ad9a8202146a183c31a7a0f2460b834b80920dc41e543439a82108403880cf1cf2449c200840509ba035628c8d3e810b0f046a080bf010a02a40a385791a7a124424583431efa333c6a280e901ca34fc4b48c8100b234d463e8cf5069619ec381800f0b7e09642d08eb11a6502161e08d41019e02fc5cc8d47075a35141d98d3d0d0e0dc4741869f0ada0b342be847d0922121c6678059031a021406a8d3501ce31f467a8529079a32bc02983ca879b059c70b8a5a879702e486f40d58172035463e804f21bd03566a08d4704be0a046a2818d00b2108c06780bf173201c481284890eaa34ec2ea85a1065a34cc80180d51f8209fc10240859a82108c06780e901ca34d463e8cf504be01c471b808487670eb46a28d410846033c1e28c1701d2039469a8c7d19ea10241a5852912c50eb66a084230782033c05f80bb100a37842458d3d1a7e0edc1e28077080600a460b80e901ca3a7c67a8d3518fa333c1a5825f00b205fc71b408580920d2c20084051a7e0dcc04283a108e232ba1a5ca691c86341a042c34b010a15a46834399878e0e260548d3c86ff057c0b18ce101ee41b21abc48b028d0d462d68c1686970e8c1ab84010fa232ba1a1cc171a820f143438d3c86531c8c67741b9803206e449e42e182b60b8218cc2590da10c4e18e8abb04820da2188c019111901360268a1482e30a940b843099c7e16b215dc2bd05760064182c2a111190bee2388a2485e3007478642df94d60b7a165cef300f20b7a14ec40b029f3e3c155812b0b7a0bc42d782fb0622053c299865913d9053e17d8f8f068a16f417885af05560c440a78e0305960a740ed812b016a0c241828f21023e1a3c655430997121942182c5a105a20c2418243119422280c6ea85f0861309ac21483430cae175a182cb930ca10bee21582f0829f0bc470182cb053a076c1558a1112220d140958019029e375c21683ef03e614cc76942f18b7a37242de85b3068a374214ec5bd068a150c14e8dd10b650b2e7c780ab063a166461442c18446102a10cc21913ca02ac54c8a5284332aa416082190b2e2a8210cc2f115522a8c29d82fb154a174c4a681cb0ab2169c3ad82190ece15c450f8f8f05950bee554893505810bc655486590b22))) (q (q (ReplayFast.packedGroup 6 0x33840be80891a7a350407081a10d6e38fc77a8035182d022658c801080c700440318b191a7900c606885ad006219d46a286b90f8101966a08c17079212446a1406382be000403188031a8101162d680d11e1100c607080310b5a19c433a867d0d72021c7d484e308020fa2008c0451a7a0f44008405d830603843938729068638fc35c85ad00ca331c5a58c7d050a341c71d8d34808b01746a18d41000201146a28523084233d47158c171dea09d433c815f0e5a019c3c5404599ea011466781990862127428e40458112305c02280348113350402e8d430a5a038400883c11dea19d433c86b90e5a0ba40af844300cf00042008409042e31f202ec3d5002333d404480671a7a01740088d4080bb022c02e80ab095e209202ec08b00ba047a045c0011486305c04580671a7a057c6a08095100631f204ac00102de078c766408b8112017426d40899a8601744dc8fcd1a8601741ad408595ce3502033c05d00a62fa46d7405d9a8201746a18067011222a46a0805d010a350a03dcef50cf21cb433a87430976079c23e807a811300041e183c91a7a305c029806880cf01746a18d4100ce0f4469e8f8107b2305c77a86790e5a02140f38d3f15c214642bc84011a8e108c3c540858a5a33d2033c3d1098101761ea805c80c738ac60b405d9a82019c200805d0986018a03dcd9f1a7d019e6a084711a7a004422f80011152290c60b80371dea19bc33886990e0e0e3400a836f1a7e367c6f088b108fa12446a284ff025e333a008c001078a004460b406388e234f4000840918fa012c77680a1182e413c1e2894080bb11c469e8d4108be00040088d9f182e34fc1e280371dea100c1b790450ce1010611a86a8807b31b40e0403b81ae421c04340358002019a007c409007900161f0800100d9000e03d816f006a288479782168003000463e80e5182e039c69a80031a8a33d46a08085001e0014699400f80ae01d418c4005800231f40728c1700ae039c69a80031a8a33d40c18d410a52108400286110c1a184c0678b990f0e0cb46708d3b00e60d6460640018006351467a8d410a52108404280cf00e2017421d87250e461ca433e86b90082068c0438001007600c40078d07182e3abc69a8283011501060318caf19ea010405d815f02c60fba02ecd410812017469e40639a82000c6a28cf50a52108404280cf0072059c0448d3d00ba1f2c043405d8082350405f8401080a40ac69f40418006001430984f11a82000c6a28421000a0cbc69d8333031e34cc0208c7d01ca039c60b8d3519ea176429483590d722d2a020c005065e34ec1998d33000635140c78d410842033c0208d3501d2305c02b806317190106002804102be0ccc6998075065e34ec13180031a8a063c140823100ba305c04a8cf480bb35040018d4508420014308860d0c2602140678b9900ba015c0188bc30d421e641028d3f081209fc69e4041808233d2044c4090f962032020c0031a8a060c6a08529019e06840018d451a82021427e86bc800700140428d41019e000c67a818b014e34f40448c1703c200dc33786710cea1a9433e86b901663384020880d033e068463e852101ce145c69a84dd06b2052469d80f30299010600189af01aa31f467a80b319c20584657804b000a03e40538d3d0112021460b81e10cde1c0c0208d41017213743fa8d3f06f2256c08d40b3814e34f40428089182e07843378703008200146a080bb020605743ee80b281ab029c69e80850112305c0f0866f0e06010467a80051a8202ec0b180d519c234fc081815d09ba1fd2044c04119ea00140728c7d011202560b38caf008a2472044c0a71a7a35040728c7d000a000c67a818b101a19ec352808906420cbc4d78ccf0f9e3382044cd4101ca31f40538d3d101a1a0435c80e91a6a00140018cf50316033c7528d3a8083010404480e502e902260208ce102be029c69e8005000633d40c580851a82033c60b81e1006e200c3378675033e31f435286b901ce068469a852106b2145c69d84dd064205240798cce8083057c0538d3d000a000c67a818b0c22183430980851a82033c5cc8041182e015c0f088031c7e31f407380951a6a1e1c8108d331a7e107c362404182be029c69e8cf5010a350406780e901ca34d463e8409101a022434186850cd61cb40208d4705be34ec1ac8ebc831706040bf8d3b029b0c8466740a78006029a06ac167043502ce26e81ba81130014308860d0c262e6411880b2800700146a0847d000634f40448c171dea19bc33a86790d321ae4396848b093a350c66780d5030a34ec670818b0206053467a41bb8fea34fa0a6c52d19be079c0af87dd1a7d02260018d3d08fa00140428d41019e03a40728d3518fa33d40388409091612746a18ccf0a5a01640bf83cd0cca32bc6a38045011219fc340869d0e821ae40c284bb05d2338422f815f054a356a044c0050c1a35045cc880d1c02057c0b1822d046233840a68d32800735040018423011102ce3c38d328007000c2458d428007000c1a580048007000c0028c17037602cc66741bb9a8233d406a86a30e5a33ba06ac47d000a06141978ce081670bac07f8f00800733d469d80b3182e03a41b4800307ba350a001c0b3182e03a469a835904ba06040018c7d1a8214b403887a3042902ce0c0800318fa01c400280851a82033c02b80310916) (ReplayFast.packedGroup 6 0xe463e80351a7a1194201805c808735140098d47086a00c469d8181001e350c0028d3f00ee004465780011c8e19ac01c8c7d00f2010c031815f02c20274670822d032a03341398d3506b20a32031c181000a34fc03b87130d660212009c013007231f2025c05700c5004e0078d430026012c01d8c16802700c469d826b0302001469f8077002232bc0098c1700ae00cc06c80639bee1422009c013009334f401ac3d31dd9004e0188d3b04d606040078d43000a34fc03b8011195e119401a8c17002601640058ccf009231f401d805d0806350202ec0051a7e0dbc0088caf007e0e34382870b0e061a5c1f3810d09ba057c0b0902719c101262038ee48027001469f8077001e350c0188d3b030209ac01a8c17002232bc009803b18fa034c2038f3d0d11004e0078d43006234ec009804581c23502009c0051a7e01dc0c0826b006a305c1b78011195e119401f8e330d123cfc34a87090d9e1acc1c68401080e31f40218f31146a057c11680b31d9234d40098fbb028634ca01ac057078e03646fb80348063003c6a18011195e35042968031182e00cc7834031807231f40078d431a8214b40708d450076000403c8ef31a8e066c0028d3f086200c40668fa304ae09c46998d3506be1cac09487551a7a17541b883d31dd500ee1e08eec801f003c6a24031800a0004535819b1f46400a00aceed182d003e1ea80110916201421883b706f6003c23c8066801f3e542c8848b09b100160088caf19ea00140078c7c800b01bc00a80050916001467a8015002232bc0b485191b3e408426e83d719c2177c60b400599ea350407080311a7a35140c18529000a06840af8f31182e0f1402e8788800b00c469e86b71c7e3bd460b8005002900c60088caf006200ec63e4031802a0f6c0278001081e254c1b983a10b9a129a00ac011008a31f40188043009234f420783d300290126032804518fa00c402180631a8a01246708d43002232bc000809f081e11ec6a08d3d0786148c23280a7097612f423e864300ce021c42d40a7802232bc078873f0d263b24043c16119e900c603180311a89018e031804518fa01be208837e80c7004465780631a7a10b40248ce1008a31f46a1806f003e010c1fb8c1709ba0f1c2ef8cf480df018c69e804518fa000404f806582be33d40088caf1a86012467080f102fa09b46a04063808a31f40008b9912a612a456c4049808a31f403f8011000201246a2842d032a0334031815f0fba009c00d8029020627c404f809d093e3d34208821f1de609c411081de80c735046a1804518fa01246a2842d09da40b469e8011195e119401f8063199e33d42968a5880c701246a28195085a01fc00080fd1e020aac510879a809335046a18523009233d40c180e103421af439680651a7a018c3c4406581c2148c0c181a10d7a1cb41e187888093011463e8d410062010c6a18523084201fc0088caf0002057c7988401081e34f401f84650786012421d87270d3a1c243a08a9b071a0e3c25e8ccf06da020c21583bf12422872024cd4101c233d2022c011195e00ee0078cf480730044657800f82ce003a018cd43002232bc60b80330cda350200ac37320d21462007cd4101ae00446578039008a350c0188d3d07861194406800f0cfe00540614031808a350c6a080d7002232bc01c800106e200c469f8405083e021c01d868507820f243968c17087e0124346852313363512018c063008a350c6a0800119ea14b40188d93182d01166a0804500ca035c0088caf00720f5c24584911a8a333c03780ef0d3619f4349880d010e043469e840108be012476a4065808a350406b8011195e00e404083d71b3e34fc202841f010e19ec34287030e5a10fc03288050611019629083d71b3e34fc6a08d3d082a1fd426e85151a8a13e445a40459a8200446578039182e200c69e80a7008a101469f8065079e367a053cd41182e200c69e80d70782018c1b888051a7e10746a28fa9080a19fc342869d0e5a10fc290806f03f21dca037c011195e11f424889c3199d01961ed847d002232bc0318de109223514667818d13ba36ac33a85ad07ba305a031c3c10002019405c806280cb35141e083731b3e01bc28c84dd1a8211f40088caf0842019466782590a2501961e08011092201947b48049074101be1e08d9f08fa0004200840f18fa029c667806f00c9029e0088caf031a277434d867d014d02e61e08de10096350a059c0df1d49019e00080671b263504033837107a2367c69f80950ee6305c06e85211b2e1c9433e80b318fa013c83840b3802232bc053c7d119e9025620084050742013c63e408b802232bc0cc8195199e33d4670816105d1019e0338d3d0a4235040028c17011234fc1ea8d9e81133bd474781e680f701dc20f84031b21019e0088caf1a7a35046a183c308ca14840338c171dea01ec33c872d03ce34fc2c98ae080cf34f46a08d4307860044657846507b2229201ac0370a11004601a85370021018e0378c1680970f246a04035806a2e6403183d5009634f4029847106e22abc6d78a3f01f2172c2838a2d0a82284a025cd4107aa00047158c170096108420f8d451bc234fa031c011000200d410b90cb00c6132425f847107fd018e0008035042e432c2dc811e809700d4008852100ce3bd4747878a806b0044290815f00c631f4025816f19ea)) (q (ReplayFast.packedGroup 6 0x19644798b1081c31fb40eb82110416329206fcc290481035e06b82092171035e177800081ab075416340d38b6230141e38cfe81a317240ed40c385421bd2059cfe5014d02c605888ad0b7a02ca05dc1d5063502ce7668afe816302c445580a715fe3bdc0558031025637b443f40b18b2e2bfa053c58701aa029c25280bb0c9a0c0c06880b3109a02c41098845108602e4018853b061a1d6c3b187650e6e1bcc3e18463148e20f46f28c9c81770344059884d0162084c42280b90062187c31a86370c72213c423883d0a76111c2ab40b18b0e1674059884d0b22213c068884310821ad43ad87670162211c76685bd10a218ac42a40b18166034488b40a78b0e029c42388550cb6259c42540a78b0e02cc42680d11086029c42283e30a760352053c47d0b0e185c053810901a202cc42680bb016211d430586130b3a0802053c58701a2029c2c8859d01a5029e06880b3109a029c109884508da1cd43b080b900623dd471140a7814e030c4238fe71096197c88888528187035c18180d1017200c40618853065618940f98645038a3ef2061c0d70606029c0688843017202cc06f884b1efe132c23d884901860afc0078ccb07ca2bc442840df816621342ce88410892035206bc0df01ae211a06fc0a71fce212c6f581c281af029c06880bb01ae11f4059884d01a6167c0588cc081af02e401a8cc10b3a0112069c0b9008a0c0c42180b3109a213c29d86c1108a37ac05885370d4d029e54188530172034c08f80b90166213405380d58b22213a061c0b900620af47f580b3109a157c7c583870185034e54188530c2e02cc4a1884c81a32a0c86488528187213c2ca8840817716442c340b9817202ac64e40b98b3a161a059c07f0b2e045a058c4cb099a1a9a053c0a705e6211a053cecd10aa00c431785bd0b92214441c85d30399025e304809681430064169409f837229d2011c023031100262f18008813b079422e40978c06199a04aceed13fe106a01fc3870396417447d403b839619a201ac4cd006a132476940358cbe1324532403190f600c401a803b10e500d668788790c2e155401f4031806221b443d886b1a2600ec439809d10ea025c43780351dba40d435a403b80fe00e2018c87b007621ac04f8030807700ec30d807f1a1e21e401fc591007e21d2018c86910f600c4438807f10e60274687887510f218a429d86b50eb602543b3851f0ae621940f5883a807f3bf401f409f8b3a402a04ecd0f0b2221e204bc03910e6343c43c859d10d21ad43ad87670c5214ec263883b0cba219c6f2843d10c902561cd887a8123053c15a408b87d63e24828408981563eaa03fc07f0a65021e44a865d11a1021639e890080ff16342cc8f950a6d01f645f8b0b106901e64d385d31349019631f806480bb009c57c405980b2171c7e8805d17d2076a037c61906a901765f4805c80cf1b4c4bc89c9038e282a02ec05d00f201bc2e38fd121560fc424f8066801f17d4007406f8b8e105c209805d00b201bc35f80e703e101e62e383f307ea02c40f685b705c2056449581ac80df0554033c23f0ca1019619582f880bb3ff42e38fd100ba0fcc02c80650ca2181c85e82271cf6280c3ea83ed21920fc403381250c0e42f400e85c700de247c2fd877b0a6d01be46683a480cf181c501807d14fa273c75d406589da194430e90aa80bb171c32885c700ba105a031cf4f167d0176302875f0c36187427a815b0246016471a83310c2e01f42e386bf082602f406780e7012201742c58229005a0e442cf405d8c3a0d9c30d822b00560e941e083db119a099c5c48b5b16f62cbc5c28b8f172200cc0c08359001901662e3805d00b22a7c328801700c6095412780970dce17c2031c0590b8e19445f485b900ba018c122841680c7005c30385010b8e094419a80970405016602e85c709da0fb403186510c0e005c501833706763e8c04b805880c701741f883ed09da01fc2e3802700360acc5a08a0306763e8c74d809704aa2fa42dc90a280bb13cc02e85c71b1a13ba02ec1af0b7242aa02cc5c704a2095448f82231571013e128833102e9012e32d888e80931a3c5554045803220fc2d4887880873bb413d403f90ee21cc29f887b0ba618a42e385a50ed215ba01dc03110e100e632d8870806b167443440318cb621ea00ac5972039004e124817080230f443b9400f90be21cc0e3884c801728ec05a4001800233d2002c435133900066a0803918fa004469e80010016100402780a1001e001469f8371012a17341d1400b807231f4007800b00ae0052005c00b1a8214a407080051a7e10940c180771cf200e463e80111a7a002c6a0852901c2001469f8425030602a46a3825f04ca34d469987d302be10fc28881a08023003c01c8c7d0016350429480051a7e022400a400f8016350429480e1000a34fc2128011195e0f041e88d3d007e0dbc20180890876305c39383d70e122a5c6a1400b800a34fc005841f1a81002e0078d430026351c0058399182e00e401d8c7c8017004c6a380311a7606040078d431a8a001469f8077002232bc000800b182e00cc06c8509009619d413186b90dce022c2968d40801700446578d450026351c00080311a760114005804304c61b9c0ca8ce102c203c40c0800f1a86350401c826d009231f2005c00f1a86001469f8011195e01640058ccf1a82) (ReplayFast.packedGroup 6 0x205a03ac65d0f5d01ce84087e2809f0384027800d099e02ac0468ecc809f03840788073009e204c7a2877501263c84400407381c203c43e3804f10263d143bb86df00e217243eb407180e201d4451404f8b7a013c3eb865100e201d430e864f0c3618643ef8801101e024c36e90a6809f013c3d8807100ea14942e188010322089403986510c3a08fc5a487df02b6048c0858b5c80e71fec3d8807300ee01c440384e70e9e1ac47a987df084e06f429c8543038a203c1c58d368127013c3d8807300e21abc7a98fd10fbd013e07780ed01c2172414b804f012614cc16585f081df038407788130fae1f1c07987df0c3a1bec40080f50eb601fc40781c918e61e0c3fd40f58eda3d147f8880e81e70384078807100ea1fe2077c7c70fae2fa440780ed039201cc03a862d1dfa076c5c1833116ed03b6070807700e201d41b3828101da1f7c30e86fb0f8e200474387d701de204c5f48ec5101e1fec0e4838b0e4208ea077c7c701de03c603f880e81df01c403a81c91e8a3d9c11d40ed9d0e03841b2830306ce0a04039807700e201d43eb87c7038e08dc08386d50bfa0a7c3a28ddb100e251427440e18f4e196c3d740d3829e3e3c1a2831281a30a940e940838c8629f415a8083045a190c14e86548107197c32c815f0106006411685550c8625d453e80d116363f943b0879301c2034c0728a511601038632f865912ea034458d853d0c8608b42aa887103b607d43be810b1ffa243a069cabb063a2b7c17b40d18c86024453e40c7818e16c41e180d2818f031c60140cf8c7e186c2a98c0e818f16c41e480d280db2b6c32c819c802b2d7c328400d8b22167400a847d20e6165c2ce80ef064600340ed842f01e90036077801508fa14dc006835b014e185c09887ff1e06168a006c5910c2e3bf4036800d018e11cc23d81151fbe2afc6f28641207214dc16040c78b22005423e801080db01b42b38f2080db03bc19185f8801b00340778323219201b402a8569085e16741d1406d8b3a03bc191801508fa003430b85970f0211dc3098591026100360778323018e12d429b80a7002a11f46f2835300da13ec23d8acf019e00342cb80d0801b33346988d2919e2304c06c817f006e0f1c0068d2e81a300c40e584e0819f167480a406d81de0c8c036836101a20e5c067811b01f203dc19b40cf87be379407790c900da033c05380d1072e3ecc00a8323018e12d42c8859b0a6e00c40708165028a11f427d838301e21d2407980ed0dde1d846e988e30ab62392079c537002a3794731888681e300c4376875901da22242ad888a81db00c480288fb052e217a070c831105a20cc4c1882081a3164400a847d0ee5033e8528e4d0b1e16546e5406d819e3794077801508fa185c2c0806c819f0f7c0778323018e12d429b80a7002a11f42d180cf07a213ec0588c13079234ba067c0ef07be029c2d18323018e14dc00a847d1bca07a40678871039616743b9858f11d9033e25685270a5a00c405881cb0b2a166c47b888903d63542063c01508fa14dc063844f0a29031e07783230186432423980c7126a2352063c01508fa14dc28a40c389d6280453c847480db07fc0658aac8077384413d4015814e16442ce80f3018601b406382970212444400a80ef0646379413b8f83024e18dc07783030c2e07ac3188367067a37f416c845901fe1be430a876b0a7215ca00ac0ef064618dc08480cf04ee37940188f650c620a840f5830306ce0cf416d86f700760052063c0ef02120c8c6f28f69053200c406386ef200a3d92063c761018d033e2268f6b0d5a128a063c2771faa0052036cde500da07f40ff802b01960ee2062c56701a101b6061863701e603bc1918de5018a01ac03640c5a18a047c1dc899b089a03b2036c06d1bca03bc06280c7005203d2063c0ef1bfa3a1a062c0c50f7e3df4067813b1bfa031c06483b906fa0d9c2f285ed1f6d033e19180270052278c07083611569031600d801f117204ea036c0ef064600c46f280f300da064c05880c3018a3df431b83030c2e0d4c080802508ae0ec478e84a3053e0ae437886af022e020455984f502d605b40be80f106ce04941a38521019e069406086b704161a740c28be481e30d8407841258a360d9a08bcde5032602c4003832f032a375a003c007055231aa080cde501de0c8c31b80c5032602c41dc899b08a6032425186c91b0a0cec19b836101c20304737820b17b103c607383370672114c121871c818b18dc07783231bca185c3438371018a032421880f1022e04ec2518ac30d9211346c2810101c20d8419b411788b2128c07f8925214103c61788053049901b6061863701e603bc191861700da0dc408b80f119cd045e4ff8bed196a32cc081c3c9016101b6081806b80da01ac05f8eb2820703ac05840c381de0c8c1818de50432236401888830c6207ac08180c3022e044c3b980ea822f0cf46c087ff0669040e07780f310560c8c01881090216230c1dd8773206503d683f8f4881e7185c77e8ff70e3503c607a86db0ab903be2ce80ab0062040c326860b1f9a1674077853708e60d6a077c0f1014e03cc3d28de50a6e03bc14540f1814e165c6f2888901e203ca086c1eb060e0002081cfcd0b3a1e943b940f38f4a14dc1c940f18f4a37940f5830700021214852836281df07ac18381cb0002427469040e5854e)))) (q (q (q (ReplayFast.packedGroup 6 0xddc01180550232052c55883a280070a8c19d87b706e23dcc30e805301ee172401681cf03ee094c00183ba80bf3dcc151831f035602ec14984a1058500d61b88f73212a0a8c055861d0446087c06680250036013430a8035063e06ac56884a1159a08cc04b403586e2425430e82a31ee6088c0558025009a185401a89fd11b61584161403580360dc4055861d059235cc1bb81bf006a0dd41d183b50a0d01367b982a30156187402f80fb022206ac1bb40259ee60a8c30e802d16fe0b3c029831b1ae5001e003837b003e00a401282a30c3a3c742a586390351001e00382a30c3a013405f83b9059a0eda026c00700e601dc0558f73063e4254151861d069e2884215804d0776135c2ba8da70b1a162c53f821d1b7a1e443f98a5511f1013630e83b5090e123c2cf856321a601fc7b789fd09b5001e03b834f00e601dc17290950546187404080071f8e128a003c08100da1164226849508fa01cc83f807705ca0b8c0558f73063e0b446b9829114ba03ac00385ef0a5e03044dc804c800f01cc18f859f076a01dc0368455092a41fc84a8006809b013c12d813f018e355c3bf8e271882108c622400781560c7c6b982911ee617c41388e9b1caa14d4003804d0815001e38c800680db125429a8073058a183c1438077069a01cc162901508b2115422682e301563dcc18f82a30b3e0ed451080850682236c03680c6810b02141ce840a810b04742f4808f1d36286a040c07301560c7c770853514f901de84a82a30c3a01dc1db83bb019216042ba88a680ef01cc18f8077076a06a203bc3b9054618746d384990b0239fa003c31f0156001c1ae4073a12a0a8c30e807300ee41fc15180ab0b3e0ee406a85c50fb501de84a82a30c3a16447c883bb0922121c16a40739b4e15d42c0854f0f2a251c0cb84990279012e025807701561674039830f005d01de039830f005e012c039830b00ee226c2c8889d0ce61e8442c407d8f1a004a03bc073061e165c017407380e60c4403b801900fe292203bc07306220c5c00c887d003201cc18882b5111101ce2ce804b00e602ac05040759b4a037c3db4073810201dc290807300ea00c2039c08100fa0064039865913a502061e0807d0156006416e404b93e6012c018407780ee01f600c888e80ef196c03b4073862a01ca03bc019110d012e0398075060e0064025407585360c1c00c8887001a0c1c00c83031ff2132c2678883110221fc2cb828f111101ce183831080e3196c475405f815e360a024c2e70e2d00d6123908c805f3b4c03980710112022c0178035010a01d4430807d00ee1a3c08f805f009202f405f80a501ce0fec00e8cb9195208ac1178cb680ef01fc0388073011600bc01a808100ea01f404288bf0112240447c80b50a7a34dc63c8dbf00ed01d610e807481030ff40158029003e114429540758126233c0178071011622fc41a8073120200c403a8ad4806b01c4018807f11f201d403f88f900e200c40178835011622fc6a9889f00e624043d68ad5119e113c37086bb0a16143427a8dd5018600d4058836b06ce0e1c1818345060a3d82017c07f011622fc47c802f01020e1c20c88ae810302040aa8081005e113c045807313260de427a408180e6240447c808b117e021404681750102330a046c073005e23e44808145011a2a143a4408d80e6022c04288e9117e24046c384e5089613dc4cb88dc805f023408488f9011622fc0398901119e0e2c017808102ea051405688e9145e37746ac40ad805e02040aa8174805f0234045807120ce0e9c47c88bf119e0e2c0848d5302be02242908073006202b40a990cd15c604846388bdd18ee00bc0e581a6815b22fc03988e9010a1034517408d91f202340b9814502f2020404588bf00e6240482088e9010a02b410e88ce815b0e2c3a58d58811b01cc47c8f4b0159022e0448d53113e01cc045808d00fe11a447c408d852e04d2045c08900e200c4045905b11f202cc6c48ab1023e0232059c0731202416c47c808b00e200c443080b505761bbc3b080b2812701fc47c408d80ea2d6a045c0711ffa1a3a044c0710112022c084808d0b9e3e34790868e811b022c0448071011a0874347408d811a1d6c3a288bf011604240448073120205e40b99041049605144748f211ab2233a046c07f11f207140398fd31201022e039890100fe23e40e280710062396c15d408980fe01c40ed407787060e1c38f88ae80e73b4c6a9889f029e01c402280771aa6227c039807f0b7a064419381db170e194203bc07f11f201c401880758396214a039cd53113e053c2de80710062223403988fd12fe029c193810c80e7223445f807f11f201c40188593014e00fc05840718f0601d447c8071120a1974039889e80e301c446788bf00ea23e41c5890501721724044865d113e0a5c2f885930ba223f4069808b111901d6482807f0e0101ce05580b910c222fc0e4862d12023b4c03888cf18e61d8c39b88f111ba2c3c6e04071920a3b4c32e86fb113d013e027866100ee01c402786590fc21f2432f880b00fe01d40e580730122205203bc07100ee18ec03a407780e2013c32c804f056a2aec0e280730c5a205203ac04f0cb22042039cfd307523d12038c04f0cb21faa027c04f00ea01cc03b8075009e1ef404687cd00fe16443f287a900e2441c7ea408d9fee01de02787e70cba) (ReplayFast.packedGroup 6 0x187400785930be2001475c8fcb00422cba002c00f002a0f5459f8b3d0016181c30b861b0c3a2cb429b852d000a0d9c21b8b3500ca289a002c00f002a0f5459f8b3d165a14b429b800b16662cc412d805b002e193c2f88593003a2ce41e080090c0e066c0028033212e001c5958dc5075605fc03d8b3b20420fe419d40338016193c00a85f10b26002424e82ff05e900761e88014801f00541e0800b0c9e17c44c2859307aa0f447a78bc717622f4401b80331722007400780990cee2f3c3358187009a2eaa019c00b176200542c983c10c32193c30e81db036208b43ce8ba08043093c01a401581620054010800b0c9e17c40548f4080430054058800b0c9e17c459e83c301522ce200ac01500662cfa00ac0090016186430d8431004200cc5d88bc7073e3b6c1b88e8d08022d4c7f0801500822e42019c0090016193c245803a804302c41e280090016193c2f8835717a100562c080148037186c30e811e8013006c004803316563d3c2488b3e803700240198f4f0016193c2f8898500aa016400d83c50152015a00dc0210016185c30e80b107aa0f445d88bd517762f1c2108327009200dc1728ba1177e063c12e820b003501662488bd080af12445e340558c0218145b88e8b016202a41e28b6e8013002c02a898500ae00cc7a786190c2e1874302802100b22ec45dd852f17a22f545b98141064e0b9c21089f5177e2e84278818f04ba07bc0ee820b0106002202cc6170c3614cc26a405580aa3d3c1ea8b3e80ab002c327803b828e17c2019c1270016193c2f886190c02185c30280331d160a22019c00b0c9e17c430c861d006610bc2198ed68067002c32785f1014e244c00a401d801617aa00bc00b130a038c5994015802a005c597820b1701005e10887f6802b002c5998b85040e2e5a007c2111521002e007801719ae186430e81db00ba00740078d9f0c32185c30d864f0c3a167c00b858b03b60054283839f001600d4287400b8016003c058801d0c32185c30d899f1352268c4d38a6f1341002e30c861d045a076c0054015801e186430b859f003a186c3278015171e367c2c08edb08262e7c5e2820704f9005600780b1078a0f24007801d0c2e186c76d84d7178d002e00a822d001e007430c86170c36187429b8a4d00162e4200ac00f0c2e00745d7400f8c36187400a803b002a01640af80210782007414086010c0e185c30e806106560c9c1a98361001e2dec5978b890302017c0cf81e500660c0402a8b5a801f005400e80590c2e1874030832b02be00841e086190c2e186c30e802f0062029c00781f30396071c1a4809b11ae0a52030c0210c32185c30e802f0062029c5c381cb1925016630d861d1eb628a200ac0150c36187408f8617021e007430b861b165203a481e8b0f16cd005630d861d023e00841e086170c9e00bc02c8521119a018c5ac801516c6036401b8061065619d41a983610d7206940c08b6080c7186c30e85aa80b3186c30b802f0c3a047c00e84d5026617da02ac61b0c3a27d411e401d803a008630e86190c2e027c017401d80c61244036802100aa01640318139003a186430b861b0c3a0ed41d7849d01620a5c29881db1baa26e45c887b90f6a160c04e8ba080db018c00e86170c3601b41d7849d19ae14c44dc8b3e80db1244031c05900aa008400e86010c0e0bf41b08e7e80b301540f282810c2e016402fc02f014e1b2c01140598042186430e8297001d015630b861d064e186430e801703b6185c02c401d803a186430b83d90b3d011605a8b5a803b0074010c0170c3218740ed800f0d99007630b802f002e007430b861d008a18640ed80550802017c5978b81171e2e1c02b85ed0b3e03741b08b9507822dec5c482690041017e00b86190c3a00b2010c181004101665c38035805a02d200eca95003a09bc0ff81fb1f96009c01a805880bb003c5974035898a09bc00b86030c9e01742f685b50c32181c30e8f8f081641bc01a8f0a80bb185c01740598c32185c2cf401d92be09bc00b86190c02186c30e860503fe07ec168801d004e00ac02c82e70946266c1e0812100c6003c5bd8b69025a2d6a02cc0191035015604f823880a7012c053404f8cba225a026c2791e5a028a01ac05909a100b632c8066804b14dc4e640238e9a0aac50889111f1e0d140a78659004a039431f89bf00fe008c4788301055e1f1407e861b089a16247fe8a6d019d009600c86590c8a187c4e682ab12223e3c1a2814f00460c0401289f48047008c7e5402593f60c7403f8345003204dc743806703b608e47778b911ce614ca011cdc70af63d22010c04f1df5006e027868a8013013c6fc4007886a02da001c0b1000e000c0048551004208a41ca400980063dcc1b8909501561874012801b160a008c2dd84b914463a040048ed480472c1400d83710a92150c399814b1cae4022001c371212a0a8c055861d0006008c01285e1217a017408280f702a218540d582c91ae615944a5402386e2187400e802d00460eec85b8be9074900b6013801d1ee615347ac81b70636167a011c58d1dde372a010c01d06e218741dc83b7055a1134838400386e2425430e8003017e0ee41db8021039e07da010c21d054602ac30e8025009a01bc088400386e24254055800301920d3c848802104460092001c37100be3dcc84a82a3015600d400182c91ae6)) (q (ReplayFast.packedGroup 5 0x12c6178d1b04223572001c0190b220064001864b054a0b1c00580130ace003a009c01900060a9432582c70f4200d4522840b1ff20eea005c019054a000c32582c713e20144323800b0026005c01b40138c1e11bc01c400b80320a9432582c70ace3f42001c2a50156000c2ee8019054a015400e8649002a164451b84590016011c00985c90b7a009c24a86ff0815004e00c804700aa19241528015003216440558003077241fc05f80130be1011e00b801900aa192400e8049054a00542c88a370016116401a84950dfe0ee420580cb129e08ac023405580320a941638be900aa432400b8d7e80ab2fa402a80ab00060344029800102ee029c1068057041630c400380d680b300642c88fcd0779015e61280411abd015615282c70156000c03e8074809f164400c404d8b3a0062023c2a5008d009e1528dbd004e178463d4027804e0ac40da81b320de31ea024d11f0031011e8378c7b067500fe01f8384808b197447f4043878a02c2020c3c70161002e22a800a8077428c01d403f8aaa15aa017c04b105d00b633189de804710e40584019803200ba00dcae503fa1214530401997d2324c00d801908c1006e00d821d0059006e230803f0c86299c011878f0eba01040e2803f11c2198400d8a5e8083006c3be403f803607cc011878f0eba07147e9803f0cb20244579403f838a006c011878f14820e2c3ae8fd3012222f2016c659005a1d3401f8091139500fe016874d056a008c3c7875d007e1ff455d81c51f1600d42c98b24807f1d3415a802d0032008c3c782ed0dae1d742aa8067047221dc7c5855f141a0e0c48f8ae9142900b63a682b500461e3c3ae85551fa6071455d802c807b41040054005800a27a201dc005007900e60028a8c806f00147674035800a3bf2012c0050ab9005e0028f7a802b001478e400f800a1942005c015004a002c05588eb007200d4012800b006e02c40388a3d001e2c2401f89648017001401b800b001a129401280ab006a02c426384cb110a00c446280a711a60a843198dc3088e1ce4379900510ba12a44738b45002d00de45b90c9001500d6005812b002900ce1dd801102f500962ce800a8043001449d401d8006074200dc0051ddd005e2cb88e28017002c0174015809e23aa007c00b0b2e01fc863400b8cb223aa002c0050c32193c30e800b008e076c79a81b30ee1002e00a800507c23d3c00780050016186430b864f0c3a2e4405a8e1104a9005600780050016186430b861b0c9e18741488eed00860954347801b0089003e00780050c9e0a4404a877c801f00941f080048013231c7328870800f0f0c0584005802a002c30c86170c9e) (ReplayFast.packedGroup 4 0x164006805a80230f7c02780110009004e00980470059004e0268023028e004a011c04d000a004407480db00d1004e0168049002600bc05340139af601345f4800f1dda00142f885c90b8e03144fc8d210ef2008c2de8012805f083484e802e802300440218007020630c2021cd6f008630d202dc433086235c4507852311e90036006854680af00344ef4019a152006202acff9003101467e680188097133c00c40498c720062023c635003101060068892807f003444d403b801a208a01cc00d113100de00688a0806b003444e40338c960062016c64d003100962658018800b014c00c859d000900260068620800b00640048005004a30cc7e68112804b006400480051aee01046b68fcd0ee5002600c87a5000b0064002859113610016019800d000a32fc0078025001200b4018403382be0094269847d19fa001465f8157186603642488cd102fe296c34e86b71cf900960278032800b00640078647004a35b401a804f1efa165c00240358032029c00790150c8e11bc019858f0b0200ec3b74033803201246cf84cb1f2a16146bc4005807e105420985c1000a4332012c2fb05ae006432385610049009e0248032803b0034043401580d62fc40088cbd008632fa009c0791355003600c8ecd00320034325911a801f00642ce80028017))) (q (q (ReplayFast.packedGroup 3 0xaac17e4009801200a41dd4009841e04f2003c65d001100060278007001a0004005865b006d002e003800d0cc600060058039014e221c029800111dd002e0538887001e00c447f801b021900060f5833f00160002006c0051b6a007c026903d017e0ee2005c485214a42740054007809e014c0028025001e001c00683250062197402b400d801e00140128007023e004465d8055009600341de4011801e00140128007023e0154025801100a60052008c3251f060cfc02b8030800f01540038533007a05cc21881951e49001e002800f004a01540259067009e0eea002c053009a014429b8013000a0044003802d0092) (ReplayFast.packedGroup 2 0x42bc3b286f3000a17f43b1873700820e2c2338f4b000d002e01880090216197401d40098062029c8578031014e072c3b286f30011000600e804d0002013c013400980a60af2002c053056d0006019804f001200140008491090e025c00c4009809a002c004802b0775002e06583bc8013000402481fb0012)) (q (ReplayFast.packedGroup 1 0x160278035000300043cb865d17d200fc000c001000a00c400480a702123f6c003801710c5001e01b853b1ef20762002c031014e002c010865d0396) (ReplayFast.packedGroup 0 0x4d0006013c00280010089))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25593 : (runProg 6 (evenMask 217) (s25593,get4 s25593 0) p25593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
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
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h93 h94 h99 h104 h110 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u35 := (R u99 Z1765 99)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25593 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4583,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z969 u67 67),Z5395,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1924,(R Z6782 u80 80),Z1924,Z1924⟩,(R u121 Z2949 121)⟩,⟨⟨Z247,(R (R Z4803 u12 12) u76 76),Z247,Z247⟩,⟨Z1182,Z5641,Z1182,Z1182⟩,⟨(R Z2210 u35 35),Z6965,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3376⟩,⟨⟨(R u65 Z428 65),(R (R Z4899 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,(R Z5801 u127 127),Z1393,Z1393⟩,⟨Z2413,(R Z7464 u80 80),Z2413,Z2413⟩,Z3613⟩,⟨⟨(R u7 Z713 7),Z5198,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),Z6350,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 (R u99 Z2649 99) 116),Z3830⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4736 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1053,Z5447,Z1053,Z1053⟩,⟨(R u7 Z1986 7),Z6823,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3019 57)⟩,⟨⟨Z296,(R (R (R Z4837 u12 12) u76 76) u127 127),Z296,Z296⟩,⟨(R u57 Z1239 57),Z5674,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u99 Z2235 99),(R Z7074 u80 80),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3428⟩,⟨⟨(R Z490 u76 76),(R Z5056 u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1427,(R Z5859 u127 127),Z1427,Z1427⟩,⟨Z2454,Z7527,Z2454,Z2454⟩,Z3679⟩,⟨⟨(R Z780 u12 12),Z5259,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1760,Z6434,Z1760,Z1760⟩,Z2719,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,Z5486,Z1103,Z1103⟩,⟨(R Z2055 u56 56),(R Z6874 u104 104),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1317,(R Z5716 u127 127),Z1317,Z1317⟩,⟨Z2270,Z7133,Z2270,Z2270⟩,Z3500⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z5119 u84 84),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R Z1574 u29 29),Z6030,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2535 121),(R Z7592 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3727⟩,⟨⟨(R u65 Z856 65),(R Z5291 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,Z6598,Z1818,Z1818⟩,(R u126 Z2806 126),(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4782 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1141 7),Z5608,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2138,Z6898,Z2138,Z2138⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u7 Z343 7),(R (R Z4876 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1370,Z5764,Z1370,Z1370⟩,⟨(R (R Z2316 u46 46) u61 61),Z7322,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3545⟩,⟨⟨Z653,(R (R Z5156 u84 84) u127 127),Z653,Z653⟩,⟨Z1637,Z6134,Z1637,Z1637⟩,⟨(R u116 Z2589 116),Z7693,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3780⟩,⟨⟨Z915,(R Z5351 u127 127),Z915,Z915⟩,⟨(R u116 Z1864 116),(R Z6726 u104 104),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u120 Z2857 120),(R Z4311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4651,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z975,(R Z5402 u127 127),Z975,Z975⟩,⟨Z1937,Z6793,Z1937,Z1937⟩,(R u121 Z2955 121)⟩,⟨⟨Z270,(R (R Z4807 u12 12) u76 76),Z270,Z270⟩,⟨Z1203,(R Z5652 u127 127),Z1203,Z1203⟩,⟨Z2219,(R Z6987 u104 104),Z2219,Z2219⟩,Z3384⟩,⟨⟨Z440,Z4922,Z440,Z440⟩,⟨Z1398,Z5817,Z1398,Z1398⟩,⟨Z2428,Z7495,Z2428,Z2428⟩,Z3635⟩,⟨⟨(R u7 Z720 7),Z5209,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,Z6366,Z1726,Z1726⟩,(R u99 Z2658 99),Z3840⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4741 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1067 93),Z5462,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1997 7),Z6833,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z305 7),(R (R Z4842 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1271 121),(R Z5679 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2244,Z7089,Z2244,Z2244⟩,Z3445⟩,⟨⟨Z505,(R Z5071 u84 84),Z505,Z505⟩,⟨(R (R Z1445 u76 76) u84 84),Z5958,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2463,Z7543,Z2463,Z2463⟩,Z3692⟩,⟨⟨Z811,Z5266,Z811,Z811⟩,⟨Z1764,(R Z6474 u104 104),Z1764,Z1764⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R Z5493 u127 127),Z1114,Z1114⟩,⟨(R u57 Z2089 57),Z6885,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u116 Z3106 116)⟩,⟨⟨(R u71 Z331 71),(R (R Z4862 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1337 u94 94),Z5730,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2279,(R Z7158 u104 104),Z2279,Z2279⟩,Z3509⟩,⟨⟨Z621,(R Z5127 u84 84),Z621,Z621⟩,⟨(R u93 Z1582 93),Z6054,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2544 121),Z7599,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3737⟩,⟨⟨Z877,(R Z5302 u127 127),Z877,Z877⟩,⟨Z1836,Z6618,Z1836,Z1836⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z4187 u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4787 u12 12) u76 76),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5616 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6924,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3323⟩,⟨⟨(R u71 Z366 71),(R (R Z4881 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1376,(R Z5773 u127 127),Z1376,Z1376⟩,⟨(R Z2321 u61 61),(R Z7398 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3563⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5170 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6178,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2602 116),Z7733,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3786⟩,⟨⟨Z924,Z5363,Z924,Z924⟩,⟨Z1894,(R Z6733 u80 80),Z1894,Z1894⟩,(R u120 (R u116 Z2905 116) 120),Z4464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4691 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z982,(R Z5414 u127 127),Z982,Z982⟩,⟨Z1960,Z6802,Z1960,Z1960⟩,(R u121 Z2962 121)⟩,⟨⟨Z286,(R (R Z4826 u12 12) u76 76),Z286,Z286⟩,⟨(R u120 Z1212 120),Z5661,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u99 Z2224 99),Z6997,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3390⟩,⟨⟨Z476,(R Z4990 u127 127),Z476,Z476⟩,⟨Z1405,(R Z5837 u127 127),Z1405,Z1405⟩,⟨Z2438,Z7508,Z2438,Z2438⟩,Z3658⟩,⟨⟨(R u71 Z742 71),(R Z5221 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1739,Z6386,Z1739,Z1739⟩,(R u120 (R u116 Z2697 116) 120),Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4745 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,Z5471,Z1079,Z1079⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6840,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5689,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2250,Z7101,Z2250,Z2250⟩,Z3458⟩,⟨⟨(R Z517 u12 12),(R Z5078 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u93 Z1487 93),Z5978,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z7561,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3708⟩,⟨⟨(R u65 Z840 65),Z5270,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1802 99),Z6518,(R u99 Z1802 99),(R u99 Z1802 99)⟩,Z2764,Z4115⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1126 u94 94),(R Z5508 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2117 121),Z6889,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,Z5745,Z1341,Z1341⟩,⟨Z2289,(R Z7252 u104 104),Z2289,Z2289⟩,Z3524⟩,⟨⟨(R u93 Z631 93),(R Z5132 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1604 u127 127),(R Z6082 u104 104),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2551 121),(R Z7624 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3750⟩,⟨⟨Z899,Z5316,Z899,Z899⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z6674 u104 104),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,Z2825,Z4227⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4792 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),Z5623,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,(R Z6938 u80 80),Z2177,Z2177⟩,Z3352⟩,⟨⟨(R u1 Z392 1),(R (R Z4885 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1385,Z5784,Z1385,Z1385⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7408 u80 80),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3569⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5174 u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6214 u104 104),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2635 u52 52),Z7745,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3805⟩,⟨⟨Z940,Z5373,Z940,Z940⟩,⟨Z1902,Z6738,Z1902,Z1902⟩,(R (R u120 (R Z2928 u104 104) 120) u128 128),Z4485⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4732 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z5439,Z1023,Z1023⟩,⟨(R Z1975 u110 110),Z6810,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z292,(R (R Z4831 u12 12) u76 76),Z292,Z292⟩,⟨(R u120 Z1224 120),Z5665,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u99 Z2230 99),Z7060,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3422⟩,⟨⟨Z486,Z5040,Z486,Z486⟩,⟨(R Z1415 u12 12),Z5848,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R Z2450 u127 127),Z7518,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3670⟩,⟨⟨(R u71 Z749 71),Z5245,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1755,Z6410,Z1755,Z1755⟩,(R u120 (R u116 Z2704 116) 120),Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5479,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2041,(R Z6858 u104 104),Z2041,Z2041⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z318 71),(R (R Z4852 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5707 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2259,Z7122,Z2259,Z2259⟩,Z3472⟩,⟨⟨Z538,(R Z5091 u84 84),Z538,Z538⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5998,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2507,Z7584,Z2507,Z2507⟩,Z3715⟩,⟨⟨(R u65 Z849 65),Z5278,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z6550 u104 104),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R Z2770 u125 125),(R Z4128 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4771 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),Z5599,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),Z6893,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u7 Z339 7),(R (R Z4871 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1362,(R Z5752 u127 127),Z1362,Z1362⟩,⟨(R Z2293 u76 76),(R Z7294 u80 80),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3530⟩,⟨⟨(R u93 Z641 93),(R (R Z5147 u84 84) u127 127),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1614,(R Z6110 u80 80),Z1614,Z1614⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7673 u104 104),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3763⟩,⟨⟨(R Z911 u84 84),Z5344,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6715,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,(R Z2850 u56 56),Z4291⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4797 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5631 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2187 u110 110),Z6953,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3359⟩,⟨⟨(R u65 Z421 65),(R (R Z4892 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1389,Z5794,Z1389,Z1389⟩,⟨Z2402,(R (R Z7418 u80 80) u104 104),Z2402,Z2402⟩,Z3577⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5182 u84 84) u127 127),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6254,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u116 (R u99 Z2645 99) 116),(R Z7760 u104 104),(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,Z3822⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5382,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1920,(R Z6764 u80 80),Z1920,Z1920⟩,(R u57 Z2945 57),Z4539⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4607,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z971,(R Z5396 u127 127),Z971,Z971⟩,⟨Z1925,(R Z6785 u80 80),Z1925,Z1925⟩,(R u121 Z2951 121)⟩,⟨⟨Z267,(R (R Z4804 u12 12) u76 76),Z267,Z267⟩,⟨Z1184,(R Z5642 u127 127),Z1184,Z1184⟩,⟨(R Z2213 u35 35),Z6976,(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3378⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4900 u12 12) u76 76) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1394,(R Z5806 u127 127),Z1394,Z1394⟩,⟨Z2417,(R (R Z7479 u80 80) u104 104),Z2417,Z2417⟩,Z3620⟩,⟨⟨(R u7 Z714 7),Z5200,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,Z6354,Z1712,Z1712⟩,(R u99 Z2651 99),Z3833⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4738 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1054 93),(R Z5453 u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1987 7),Z6825,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z297,(R (R Z4838 u12 12) u76 76),Z297,Z297⟩,⟨(R u121 Z1265 121),Z5675,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2238,(R Z7078 u80 80),Z2238,Z2238⟩,Z3430⟩,⟨⟨Z491,(R Z5060 u84 84),Z491,Z491⟩,⟨Z1433,(R Z5862 u127 127),Z1433,Z1433⟩,⟨Z2459,Z7533,Z2459,Z2459⟩,Z3689⟩,⟨⟨Z782,Z5262,Z782,Z782⟩,⟨Z1761,Z6438,Z1761,Z1761⟩,Z2735,(R (R Z3997 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,(R Z5487 u127 127),Z1105,Z1105⟩,⟨(R Z2056 u56 56),Z6878,(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3071⟩,⟨⟨(R u71 Z325 71),(R (R Z4859 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1322,Z5717,Z1322,Z1322⟩,⟨Z2271,Z7137,Z2271,Z2271⟩,Z3501⟩,⟨⟨(R Z545 u67 67),(R Z5121 u84 84),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1579 u29 29),Z6038,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u121 Z2538 121),Z7593,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3729⟩,⟨⟨Z859,Z5292,Z859,Z859⟩,⟨Z1829,Z6606,Z1829,Z1829⟩,(R u126 Z2807 126),(R Z4172 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R (R Z4783 u12 12) u76 76) u127 127),Z164,Z164⟩,⟨(R u7 Z1143 7),Z5609,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2140,Z6900,Z2140,Z2140⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u7 Z344 7),(R (R Z4877 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1372,Z5766,Z1372,Z1372⟩,⟨(R (R Z2318 u46 46) u61 61),Z7326,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3546⟩,⟨⟨Z654,(R Z5157 u84 84),Z654,Z654⟩,⟨(R (R Z1654 u94 94) u128 128),Z6138,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2590 116),(R Z7707 u104 104),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3782⟩,⟨⟨(R Z916 u84 84),Z5353,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1871,Z6727,Z1871,Z1871⟩,Z2863,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4671 u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z976,(R Z5407 u127 127),Z976,Z976⟩,⟨(R (R Z1945 u46 46) u54 54),Z6795,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z2956 121)⟩,⟨⟨Z271,(R (R Z4808 u12 12) u76 76),Z271,Z271⟩,⟨(R Z1205 u56 56),Z5654,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u99 Z2220 99),Z6988,(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3385⟩,⟨⟨Z459,(R Z4951 u127 127),Z459,Z459⟩,⟨Z1399,Z5821,Z1399,Z1399⟩,⟨Z2429,Z7497,Z2429,Z2429⟩,Z3637⟩,⟨⟨(R u7 Z722 7),Z5212,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,Z6370,Z1729,Z1729⟩,(R u99 Z2659 99),Z3854⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4742 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1072,(R Z5463 u127 127),Z1072,Z1072⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6834 u104 104),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z306 7),(R (R Z4843 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5683,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2245,Z7094,Z2245,Z2245⟩,Z3446⟩,⟨⟨Z512,(R (R Z5072 u84 84) u127 127),Z512,Z512⟩,⟨(R (R Z1446 u76 76) u84 84),Z5962,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u64 Z2464 64),Z7554,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3694⟩,⟨⟨(R u1 Z814 1),(R Z5267 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1793 99),Z6478,(R u99 Z1793 99),(R u99 Z1793 99)⟩,Z2757,(R (R Z4035 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1121,(R Z5498 u127 127),Z1121,Z1121⟩,⟨(R u57 Z2095 57),(R Z6886 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u71 Z332 71),(R (R Z4863 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1338,(R Z5731 u127 127),Z1338,Z1338⟩,⟨Z2280,Z7159,Z2280,Z2280⟩,Z3512⟩,⟨⟨(R Z625 u29 29),(R Z5128 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1585,Z6062,Z1585,Z1585⟩,⟨(R u121 Z2547 121),(R Z7607 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3738⟩,⟨⟨Z879,(R Z5309 u127 127),Z879,Z879⟩,⟨(R (R Z1839 u35 35) u52 52),Z6626,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,(R u126 Z2815 126),Z4191⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4788 u12 12) u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1149 7),Z5617,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6928,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3326⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R (R Z4882 u12 12) u76 76) u127 127),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1379,(R Z5778 u127 127),Z1379,Z1379⟩,⟨Z2334,(R Z7399 u80 80),Z2334,Z2334⟩,Z3564⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5171 u84 84) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6182,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2611,Z7742,Z2611,Z2611⟩,Z3789⟩,⟨⟨Z926,Z5366,Z926,Z926⟩,⟨Z1897,Z6734,Z1897,Z1897⟩,(R u120 Z2908 120),(R Z4467 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4715,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z984,(R Z5417 u127 127),Z984,Z984⟩,⟨(R (R Z1971 u104 104) u110 110),Z6803,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u121 Z2963 121)⟩,⟨⟨Z287,(R (R Z4827 u12 12) u76 76),Z287,Z287⟩,⟨(R u120 Z1217 120),(R Z5662 u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2225,Z7012,Z2225,Z2225⟩,Z3413⟩,⟨⟨Z483,Z5005,Z483,Z483⟩,⟨Z1407,Z5841,Z1407,Z1407⟩,⟨Z2440,Z7509,Z2440,Z2440⟩,Z3661⟩,⟨⟨(R u71 Z745 71),Z5239,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1743,Z6390,Z1743,Z1743⟩,(R u120 (R u116 Z2698 116) 120),Z3862⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4746 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,(R Z5472 u127 127),Z1082,Z1082⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6843 u104 104),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z315 7),(R (R Z4849 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5691,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2253,(R Z7102 u104 104),Z2253,Z2253⟩,Z3469⟩,⟨⟨(R Z518 u12 12),(R Z5080 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u93 Z1490 93),Z5986,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),Z7568,(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,Z3710⟩,⟨⟨(R u65 Z843 65),Z5275,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1805 99),Z6534,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R Z2766 u125 125),(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1127 u94 94),Z5589,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2119 121),Z6890,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u64 Z3219 64)⟩,⟨⟨(R u7 Z336 7),(R (R Z4868 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1346,(R Z5746 u127 127),Z1346,Z1346⟩,⟨(R Z2290 u76 76),Z7268,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3525⟩,⟨⟨Z632,(R Z5138 u84 84),Z632,Z632⟩,⟨Z1606,Z6086,Z1606,Z1606⟩,⟨Z2556,Z7637,Z2556,Z2556⟩,Z3754⟩,⟨⟨Z907,Z5325,Z907,Z907⟩,⟨(R u99 Z1848 99),(R Z6686 u104 104),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2836,Z4231⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4793 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5624 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2183 u110 110),(R Z6942 u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3353⟩,⟨⟨(R u1 Z398 1),(R (R Z4887 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,(R Z5785 u127 127),Z1386,Z1386⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7412 u80 80),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3570⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5176 u84 84),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1692 65),Z6218,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2637 u35 35) u52 52),Z7747,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3806⟩,⟨⟨Z942,Z5374,Z942,Z942⟩,⟨Z1905,Z6748,Z1905,Z1905⟩,(R u57 Z2939 57),Z4487⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,Z5441,Z1046,Z1046⟩,⟨(R (R Z1976 u104 104) u110 110),Z6812,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z293,(R (R Z4832 u12 12) u76 76),Z293,Z293⟩,⟨(R u120 Z1228 120),Z5670,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u99 Z2232 99),Z7064,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3424⟩,⟨⟨(R Z487 u76 76),(R Z5041 u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1419 u12 12),(R Z5849 u127 127),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨(R Z2451 u127 127),Z7522,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3674⟩,⟨⟨(R u71 Z751 71),(R Z5246 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1756,Z6418,Z1756,Z1756⟩,(R u116 Z2706 116),Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4752 u12 12) u76 76) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1099 u54 54),(R Z5480 u127 127),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2052,Z6859,Z2052,Z2052⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z320 71),(R (R Z4853 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5708,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2264 u12 12),Z7128,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3473⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z5095 u84 84),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6006,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u57 Z2509 57),Z7588,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3716⟩,⟨⟨(R u65 Z851 65),(R Z5284 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6554,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R Z2771 u125 125),(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4774 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),Z5600,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z6895,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u7 Z340 7),(R (R Z4872 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1363,Z5754,Z1363,Z1363⟩,⟨(R Z2294 u76 76),(R Z7299 u80 80),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3531⟩,⟨⟨(R u93 Z644 93),(R Z5148 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1623,Z6114,Z1623,Z1623⟩,⟨(R (R Z2584 u52 52) u58 58),Z7675,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3775⟩,⟨⟨(R Z912 u84 84),Z5346,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u116 Z1858 116),(R Z6716 u80 80),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u120 Z2852 120),Z4292⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4798 u12 12) u76 76) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),Z5632,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2188 u110 110),Z6955,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3372⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1390,(R Z5795 u127 127),Z1390,Z1390⟩,⟨Z2404,(R Z7428 u80 80),Z2404,Z2404⟩,Z3585⟩,⟨⟨Z705,(R (R Z5189 u84 84) u127 127),Z705,Z705⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z6294 u80 80),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u116 Z2646 116),Z7765,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3823⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5391,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1921,Z6775,Z1921,Z1921⟩,(R u57 Z2946 57),Z4547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4635,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z972,Z5397,Z972,Z972⟩,⟨Z1928,(R (R Z6788 u80 80) u104 104),Z1928,Z1928⟩,(R u121 Z2952 121)⟩,⟨⟨Z268,(R (R Z4805 u12 12) u76 76),Z268,Z268⟩,⟨Z1187,Z5648,Z1187,Z1187⟩,⟨Z2216,Z6978,Z2216,Z2216⟩,Z3380⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1395,(R Z5813 u127 127),Z1395,Z1395⟩,⟨Z2423,Z7490,Z2423,Z2423⟩,Z3632⟩,⟨⟨(R u7 Z716 7),Z5201,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,Z6358,Z1723,Z1723⟩,(R u99 Z2655 99),Z3837⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4739 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1058 93),Z5454,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1992 7),Z6829,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3021 57)⟩,⟨⟨Z298,(R (R Z4839 u12 12) u76 76),Z298,Z298⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5676,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2242,Z7082,Z2242,Z2242⟩,Z3441⟩,⟨⟨(R Z492 u76 76),(R Z5061 u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1442 u84 84),(R Z5865 u127 127),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u64 Z2460 64),Z7540,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3690⟩,⟨⟨(R Z783 u12 12),Z5263,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1762,Z6454,Z1762,Z1762⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4021 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,Z5489,Z1108,Z1108⟩,⟨Z2083,Z6880,Z2083,Z2083⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R u71 Z326 71),(R (R Z4860 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1328,Z5718,Z1328,Z1328⟩,⟨Z2273,Z7148,Z2273,Z2273⟩,Z3503⟩,⟨⟨Z599,(R Z5125 u84 84),Z599,Z599⟩,⟨(R u93 Z1580 93),(R Z6042 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u121 Z2541 121),Z7594,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3733⟩,⟨⟨Z864,Z5296,Z864,Z864⟩,⟨Z1831,(R Z6610 u104 104),Z1831,Z1831⟩,(R u126 (R u120 Z2809 120) 126),(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4784 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1145 7),Z5610,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,Z6918,Z2151,Z2151⟩,Z3318⟩,⟨⟨(R u71 Z361 71),(R (R Z4878 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1373,(R Z5767 u127 127),Z1373,Z1373⟩,⟨(R (R Z2319 u46 46) u61 61),Z7335,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3547⟩,⟨⟨Z657,(R Z5165 u84 84),Z657,Z657⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z6150 u104 104),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2596,Z7708,Z2596,Z2596⟩,Z3783⟩,⟨⟨Z917,Z5354,Z917,Z917⟩,⟨Z1879,Z6731,Z1879,Z1879⟩,Z2864,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4679,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z978,(R Z5411 u127 127),Z978,Z978⟩,⟨(R (R Z1949 u46 46) u54 54),Z6796,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2957 121)⟩,⟨⟨Z284,(R (R Z4811 u12 12) u76 76),Z284,Z284⟩,⟨(R Z1206 u56 56),Z5655,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2222,Z6993,Z2222,Z2222⟩,Z3386⟩,⟨⟨(R Z462 u12 12),(R Z4965 u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1401,(R Z5827 u127 127),Z1401,Z1401⟩,⟨Z2431,Z7506,Z2431,Z2431⟩,Z3641⟩,⟨⟨(R u7 Z723 7),Z5215,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1734,Z6378,Z1734,Z1734⟩,(R u120 (R u116 Z2693 116) 120),Z3858⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4743 u12 12) u76 76),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1076,Z5464,Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z6835,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z308 7),(R (R Z4845 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1276 121),Z5685,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2247,Z7096,Z2247,Z2247⟩,Z3449⟩,⟨⟨(R Z514 u12 12),(R Z5075 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u93 Z1484 93),(R Z5970 u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2472,(R Z7557 u104 104),Z2472,Z2472⟩,Z3696⟩,⟨⟨(R u1 Z817 1),Z5268,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1796 99),Z6490,(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z2758,(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1123 u94 94),(R Z5502 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2112 121),Z6887,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4864 u12 12) u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1339 u94 94),Z5736,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2282,Z7212,Z2282,Z2282⟩,Z3517⟩,⟨⟨Z626,(R Z5129 u84 84),Z626,Z626⟩,⟨(R u93 Z1590 93),Z6070,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2548 121),Z7608,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3739⟩,⟨⟨Z882,(R Z5312 u127 127),Z882,Z882⟩,⟨(R (R Z1842 u35 35) u52 52),(R Z6654 u104 104),(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,(R u126 Z2816 126),Z4203⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z4789 u12 12) u76 76),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1158 71),Z5618,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6932 u80 80),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3328⟩,⟨⟨Z387,(R (R Z4883 u12 12) u76 76),Z387,Z387⟩,⟨Z1381,Z5781,Z1381,Z1381⟩,⟨Z2336,(R Z7400 u80 80),Z2336,Z2336⟩,Z3566⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5172 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1659,Z6194,Z1659,Z1659⟩,⟨Z2613,(R Z7743 u104 104),Z2613,Z2613⟩,Z3801⟩,⟨⟨Z935,Z5371,Z935,Z935⟩,⟨Z1899,Z6735,Z1899,Z1899⟩,(R u120 (R u116 Z2911 116) 120),Z4469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4719 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z987,Z5432,Z987,Z987⟩,⟨(R (R Z1972 u104 104) u110 110),Z6807,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z288,(R (R Z4828 u12 12) u76 76),Z288,Z288⟩,⟨Z1222,Z5663,Z1222,Z1222⟩,⟨(R u99 Z2226 99),Z7054,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3415⟩,⟨⟨Z484,(R Z5011 u127 127),Z484,Z484⟩,⟨Z1409,(R Z5842 u127 127),Z1409,Z1409⟩,⟨(R Z2448 u127 127),Z7512,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3663⟩,⟨⟨(R u71 Z746 71),Z5241,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,Z6398,Z1746,Z1746⟩,(R u116 Z2700 116),Z3863⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4749 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,Z5473,Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z6844,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z316 7),(R (R Z4850 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1288,(R Z5692 u127 127),Z1288,Z1288⟩,⟨Z2254,Z7103,Z2254,Z2254⟩,Z3470⟩,⟨⟨Z519,(R Z5081 u84 84),Z519,Z519⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5990,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z7578,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3712⟩,⟨⟨(R u65 Z845 65),(R Z5276 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1808 99),Z6538,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R Z2767 u125 125),(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1128 u94 94),Z5596,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2121 121),Z6891,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u64 Z3221 64)⟩,⟨⟨(R u7 Z337 7),(R (R Z4869 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1349,Z5748,Z1349,Z1349⟩,⟨(R Z2291 u76 76),(R Z7283 u104 104),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3527⟩,⟨⟨(R u93 Z635 93),(R Z5142 u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1611,Z6090,Z1611,Z1611⟩,⟨Z2560,Z7639,Z2560,Z2560⟩,Z3756⟩,⟨⟨Z908,(R Z5326 u127 127),Z908,Z908⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6690,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,(R Z2848 u56 56),Z4239⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4794 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),Z5628,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2185 u110 110),Z6947,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3355⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1387,(R Z5788 u127 127),Z1387,Z1387⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7413 u80 80),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3572⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5177 u84 84) u127 127),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1694 65),Z6230,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u99 Z2642 99) 116),Z7758,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,Z3808⟩,⟨⟨Z943,Z5380,Z943,Z943⟩,⟨Z1914,(R Z6749 u80 80),Z1914,Z1914⟩,(R u57 Z2940 57),Z4499⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4734 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1049 u29 29),Z5444,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1977,(R Z6813 u104 104),Z1977,Z1977⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z294,(R (R Z4833 u12 12) u76 76),Z294,Z294⟩,⟨(R Z1229 u84 84),(R Z5671 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u99 Z2233 99),(R Z7068 u80 80),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3425⟩,⟨⟨(R Z488 u76 76),Z5052,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1421,(R Z5852 u127 127),Z1421,Z1421⟩,⟨(R Z2452 u127 127),Z7523,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3675⟩,⟨⟨Z774,(R Z5257 u127 127),Z774,Z774⟩,⟨Z1758,Z6426,Z1758,Z1758⟩,(R u120 (R u116 Z2709 116) 120),Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5481,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2053 u56 56),(R Z6869 u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z321 71),(R (R Z4855 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5709,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2268 u12 12),Z7129,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3475⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z5096 u84 84),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1553,(R Z6010 u104 104),Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z7589,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3725⟩,⟨⟨(R u65 Z853 65),Z5285,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6558,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R u126 (R u120 Z2800 120) 126),(R Z4139 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z4776 u12 12) u76 76),Z141,Z141⟩,⟨(R u7 Z1137 7),Z5606,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),(R Z6896 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u7 Z341 7),(R (R Z4874 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1366,Z5759,Z1366,Z1366⟩,⟨Z2295,(R Z7303 u80 80),Z2295,Z2295⟩,Z3533⟩,⟨⟨Z647,(R Z5149 u84 84),Z647,Z647⟩,⟨(R u64 Z1625 64),Z6122,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7688,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3776⟩,⟨⟨(R Z913 u84 84),Z5348,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1859,Z6723,Z1859,Z1859⟩,(R u120 Z2854 120),Z4299⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4800 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),Z5636,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,Z6961,Z2189,Z2189⟩,Z3373⟩,⟨⟨(R u65 Z424 65),(R (R Z4896 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,Z5796,Z1391,Z1391⟩,⟨Z2407,(R (R Z7448 u80 80) u104 104),Z2407,Z2407⟩,Z3606⟩,⟨⟨(R u7 Z707 7),(R (R Z5192 u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6310 u80 80),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u116 (R u99 Z2647 99) 116),Z3824⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5392,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1922,(R Z6779 u80 80),Z1922,Z1922⟩,(R u57 Z2947 57),Z4563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4643,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z973,Z5401,Z973,Z973⟩,⟨Z1931,(R Z6789 u80 80),Z1931,Z1931⟩,(R u121 Z2953 121)⟩,⟨⟨Z269,(R (R Z4806 u12 12) u76 76),Z269,Z269⟩,⟨Z1193,(R Z5649 u127 127),Z1193,Z1193⟩,⟨(R u99 Z2217 99),Z6986,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3382⟩,⟨⟨Z436,(R (R Z4920 u84 84) u127 127),Z436,Z436⟩,⟨Z1396,(R Z5816 u127 127),Z1396,Z1396⟩,⟨Z2426,Z7491,Z2426,Z2426⟩,Z3633⟩,⟨⟨(R u7 Z719 7),(R Z5207 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,Z6362,Z1724,Z1724⟩,(R u99 Z2656 99),Z3839⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4740 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1060 93),Z5457,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1993 7),Z6831,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z302 7),(R (R Z4840 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1270 121),Z5678,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2243,Z7084,Z2243,Z2243⟩,Z3443⟩,⟨⟨Z493,(R Z5066 u84 84),Z493,Z493⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5871 u127 127),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2461,Z7542,Z2461,Z2461⟩,Z3691⟩,⟨⟨(R Z784 u12 12),Z5264,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1763,Z6462,Z1763,Z1763⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4023 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1109,Z5492,Z1109,Z1109⟩,⟨(R u57 Z2086 57),Z6884,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u116 Z3105 116)⟩,⟨⟨(R u71 Z330 71),(R (R Z4861 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1336 u94 94),(R Z5724 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2274,Z7149,Z2274,Z2274⟩,Z3505⟩,⟨⟨(R Z620 u29 29),(R (R Z5126 u84 84) u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1581 93),Z6046,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2542 121),Z7596,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3735⟩,⟨⟨Z875,(R Z5297 u127 127),Z875,Z875⟩,⟨Z1833,Z6614,Z1833,Z1833⟩,(R u126 (R u120 Z2812 120) 126),(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4786 u12 12) u76 76),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1146 7),Z5615,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6919,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3319⟩,⟨⟨(R u71 Z363 71),(R (R Z4879 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1375,Z5772,Z1375,Z1375⟩,⟨(R (R Z2320 u46 46) u61 61),Z7373,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3550⟩,⟨⟨Z663,(R Z5168 u84 84),Z663,Z663⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6154,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2599 116),(R Z7723 u104 104),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3784⟩,⟨⟨Z922,(R Z5362 u127 127),Z922,Z922⟩,⟨Z1893,Z6732,Z1893,Z1893⟩,(R Z2877 u127 127),Z4463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4687,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z981,Z5413,Z981,Z981⟩,⟨Z1957,Z6800,Z1957,Z1957⟩,(R u121 Z2961 121)⟩,⟨⟨Z285,(R (R (R Z4812 u12 12) u76 76) u127 127),Z285,Z285⟩,⟨(R Z1207 u56 56),Z5659,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u99 Z2223 99),Z6995,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3388⟩,⟨⟨Z472,Z4989,Z472,Z472⟩,⟨Z1403,(R Z5834 u127 127),Z1403,Z1403⟩,⟨Z2432,(R Z7507 u104 104),Z2432,Z2432⟩,Z3653⟩,⟨⟨(R u7 Z725 7),Z5220,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1738,(R Z6382 u104 104),Z1738,Z1738⟩,(R u116 Z2694 116),Z3859⟩⟩,⟨⟨⟨Z35,(R (R Z4744 u12 12) u76 76),Z35,Z35⟩,⟨Z1077,Z5465,Z1077,Z1077⟩,⟨(R u71 Z2019 71),Z6839,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z309 7),(R (R Z4847 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1277 121),(R Z5686 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2248,Z7097,Z2248,Z2248⟩,Z3456⟩,⟨⟨(R Z515 u12 12),(R Z5077 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u93 Z1485 93),Z5974,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z7558 u104 104),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3707⟩,⟨⟨(R u1 Z823 1),Z5269,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1799 99),(R Z6514 u104 104),(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2761,(R (R (R Z4047 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1124 u94 94),(R Z5505 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2115 121),Z6888,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3204 126)⟩,⟨⟨Z334,(R (R Z4866 u12 12) u76 76),Z334,Z334⟩,⟨(R Z1340 u94 94),(R Z5737 u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2285,Z7217,Z2285,Z2285⟩,Z3519⟩,⟨⟨(R u93 Z628 93),(R Z5131 u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1591 93),Z6078,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2550 121),(R Z7623 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3741⟩,⟨⟨Z895,Z5314,Z895,Z895⟩,⟨(R u99 Z1846 99),Z6658,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u126 Z2818 126),Z4211⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4790 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),Z5621,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2166,(R Z6933 u80 80),Z2166,Z2166⟩,Z3351⟩,⟨⟨(R u1 Z389 1),(R (R Z4884 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,(R Z5782 u127 127),Z1384,Z1384⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7405 u80 80),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3568⟩,⟨⟨Z683,(R Z5173 u84 84),Z683,Z683⟩,⟨(R u1 Z1666 1),Z6202,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2634 u35 35) u52 52),Z7744,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3803⟩,⟨⟨Z938,(R Z5372 u127 127),Z938,Z938⟩,⟨Z1900,Z6737,Z1900,Z1900⟩,(R u120 (R u116 Z2917 116) 120),Z4477⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4731 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z992 u52 52),Z5435,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6808,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z289,(R (R Z4830 u12 12) u76 76),Z289,Z289⟩,⟨(R u120 Z1223 120),Z5664,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2228,Z7055,Z2228,Z2228⟩,Z3417⟩,⟨⟨Z485,(R Z5020 u127 127),Z485,Z485⟩,⟨Z1412,(R Z5846 u127 127),Z1412,Z1412⟩,⟨Z2449,Z7516,Z2449,Z2449⟩,Z3668⟩,⟨⟨(R u71 Z748 71),Z5243,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1753,Z6406,Z1753,Z1753⟩,(R u120 (R u116 Z2703 116) 120),Z3864⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1097 u30 30),Z5474,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2031,Z6857,Z2031,Z2031⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z4851 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5704 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2256,Z7112,Z2256,Z2256⟩,Z3471⟩,⟨⟨Z535,(R (R Z5087 u84 84) u127 127),Z535,Z535⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5994,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),Z7582,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,Z3713⟩,⟨⟨(R u65 Z847 65),Z5277,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6546,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R Z2769 u125 125),(R Z4127 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4768 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,(R Z5597 u127 127),Z1129,Z1129⟩,⟨(R u121 Z2123 121),Z6892,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3231⟩,⟨⟨(R u7 Z338 7),(R (R Z4870 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,(R Z5749 u127 127),Z1358,Z1358⟩,⟨(R Z2292 u76 76),(R Z7293 u80 80),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3528⟩,⟨⟨(R u93 Z637 93),(R Z5146 u84 84),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1612,Z6098,Z1612,Z1612⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7661,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3757⟩,⟨⟨Z910,Z5341,Z910,Z910⟩,⟨(R u99 Z1853 99),Z6713,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R Z2849 u56 56),Z4247⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4795 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),Z5630,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2186,Z6951,Z2186,Z2186⟩,Z3357⟩,⟨⟨(R u65 Z418 65),(R (R Z4889 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1388,Z5790,Z1388,Z1388⟩,⟨Z2401,(R Z7417 u80 80),Z2401,Z2401⟩,Z3574⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5181 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1695 65),Z6238,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2643 116),(R Z7759 u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3809⟩,⟨⟨Z958,(R Z5381 u127 127),Z958,Z958⟩,⟨Z1919,Z6760,Z1919,Z1919⟩,(R u57 Z2941 57),Z4531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4735 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1051 93),Z5445,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1981 7),Z6814,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3018⟩,⟨⟨Z295,(R (R Z4836 u12 12) u76 76),Z295,Z295⟩,⟨Z1235,Z5673,Z1235,Z1235⟩,⟨Z2234,(R Z7069 u80 80),Z2234,Z2234⟩,Z3427⟩,⟨⟨(R Z489 u76 76),(R Z5053 u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1424,Z5858,Z1424,Z1424⟩,⟨(R Z2453 u127 127),(R Z7526 u104 104),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3677⟩,⟨⟨(R Z779 u12 12),Z5258,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1759,(R Z6430 u104 104),Z1759,Z1759⟩,(R u116 (R Z2716 u84 84) 116),Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5484,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2054 u56 56),Z6870,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z322 71),(R (R Z4857 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1316,Z5715,Z1316,Z1316⟩,⟨Z2269,(R Z7132 u104 104),Z2269,Z2269⟩,Z3498⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5101 u84 84) u127 127),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1560,Z6014,Z1560,Z1560⟩,⟨(R u57 Z2518 57),Z7591,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3726⟩,⟨⟨(R u65 Z854 65),Z5290,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6586,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u126 Z2803 126),(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4778 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1139 7),(R Z5607 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z6897,Z2136,Z2136⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4875 u12 12) u76 76) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1369,(R Z5760 u127 127),Z1369,Z1369⟩,⟨Z2310,Z7314,Z2310,Z2310⟩,Z3534⟩,⟨⟨Z652,(R Z5151 u84 84),Z652,Z652⟩,⟨(R u64 Z1626 64),Z6130,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7689,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3778⟩,⟨⟨(R Z914 u84 84),Z5350,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u116 Z1860 116),Z6725,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u120 Z2855 120),Z4307⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4801 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5637 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,Z6963,Z2196,Z2196⟩,Z3375⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,Z5800,Z1392,Z1392⟩,⟨Z2411,(R (R Z7463 u80 80) u104 104),Z2411,Z2411⟩,Z3612⟩,⟨⟨(R u7 Z710 7),Z5195,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R Z6318 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 Z2648 116),Z3825⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5393,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1923,(R Z6780 u80 80),Z1923,Z1923⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25593 ok25593)
