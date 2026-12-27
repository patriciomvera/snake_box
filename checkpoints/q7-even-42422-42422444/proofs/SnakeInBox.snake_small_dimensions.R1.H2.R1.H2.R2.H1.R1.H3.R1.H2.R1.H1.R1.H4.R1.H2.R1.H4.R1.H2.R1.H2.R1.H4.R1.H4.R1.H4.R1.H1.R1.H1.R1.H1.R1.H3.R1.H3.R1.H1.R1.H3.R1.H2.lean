import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s13323 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 5682272789415183171592) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 483381) (lf 69826572574827) (lf 8412490002516081475612)) (node (node (lf 5435957261) (lf 6125012663782550487052) (lf 5435957261) (lf 5435957261)) (lf 127007486189767) (lf 1720444884563640414) (lf 139651399532584)) (node (node (lf 14966841503) (lf 8191210143922015158310) (lf 14966841503) (lf 14966841503)) (lf 52232641372183) (lf 3490145) (lf 1026932871938015284)) (node (lf 792728653582860428) (lf 193520556769360) (lf 9328607284) (lf 7896125303430559924288))) (node (node (node (lf 9463472261) (lf 7453178234893030866952) (lf 9463472261) (lf 9463472261)) (lf 106115691372703) (lf 1657386792662138960) (lf 819740897981153308)) (node (node (lf 10182836931262867980292) (lf 8191327227616722354196) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 8634004080183119200394) (lf 3162383) (lf 1144008871808237612)) (node (node (lf 15235063971) (lf 107764488405060) (lf 15235063971) (lf 15235063971)) (lf 66526963769429) (lf 3408249) (lf 1053962166686400564)) (node (lf 16040583343) (lf 1603338648727093284) (lf 105562444922938) (lf 1008922878186094676))) (node (node (node (lf 13490069641) (lf 7969741112153366380552) (lf 13490069641) (lf 13490069641)) (lf 13356277955) (lf 1859763) (lf 8412580074508629049372)) (node (node (lf 1237129) (lf 6272640667264605274138) (lf 1237129) (lf 1237129)) (lf 14966972615) (lf 3244331) (lf 9371981911925203976236)) (node (node (lf 125355399856260) (lf 1071978764487606352) (lf 125355399856260) (lf 125355399856260)) (lf 15101272265) (lf 85770967089180) (lf 864791188308705334)) (node (lf 3691421747) (lf 1108012517094375590) (lf 119860190339162) (lf 1144034165542338650))) (node (node (node (lf 7527046286980976582794) (lf 101164197412872) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 125908377215173) (lf 17114783927) (lf 116553870164008)) (node (node (lf 85232590831888008332066826) (lf 101166076461092) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 14698569875) (lf 3375445) (lf 139646432919604)) (node (lf 57727112241161) (lf 69825498701911) (lf 117657073008680) (lf 1008922871206674490)) (node (lf 105015642742935) (lf 1630363545429098570) (lf 1117019160754192486) (lf 8412724221582542372950)))) (node (node (node (node (lf 1597573) (lf 7231799291609604079624) (lf 1597573) (lf 1597573)) (lf 532525) (lf 69826572574799) (lf 109961632186396)) (node (node (lf 11879456909) (lf 828759097855049740) (lf 11879456909) (lf 11879456909)) (lf 7896134315035445444742) (lf 140203773386943) (lf 1008922871206674472)) (node (node (lf 1581213) (lf 855785095679164458) (lf 1581213) (lf 1581213)) (lf 122609976631495) (lf 3391851) (lf 963886874261880884)) (node (lf 3154468903) (lf 7181475939) (lf 112155286732807) (lf 8265096213702441074752))) (node (node (node (lf 13221601413) (lf 6272631650169745866760) (lf 13221601413) (lf 13221601413)) (lf 864796144030826654) (lf 16175186096) (lf 954848888547131420)) (node (node (lf 1237015) (lf 8191048005539336503318) (lf 1237015) (lf 1237015)) (lf 44535388921869) (lf 3293455) (lf 1080958476085575724)) (node (node (lf 12013887651) (lf 118759604682840) (lf 12013887651) (lf 12013887651)) (lf 123709622509769) (lf 3506553) (lf 1117015860944044084)) (node (lf 91880723694654925561987088) (lf 61029942616135) (lf 117657073008698) (lf 981902379933450326))) (node (node (node (lf 221195) (lf 828755799051681800) (lf 221195) (lf 221195)) (lf 13624729795) (lf 8523817079) (lf 94561892663336)) (node (node (lf 14564139159) (lf 7453232287984164061210) (lf 14564139159) (lf 14564139159)) (lf 5839167571) (lf 3522869) (lf 105557411708980)) (node (lf 88859811120685952352403462) (lf 1794139) (lf 918820095219302428) (lf 963875879145439290)) (node (lf 12282388643) (lf 57731273498665) (lf 136352864755832) (lf 1144037464077221984))) (node (node (node (lf 1433745) (lf 7453340364479616499720) (lf 1433745) (lf 1433745)) (lf 7822338331541218279556) (lf 2039929) (lf 128649974464552)) (node (node (lf 981871590655615114) (lf 7010528451209908797478) (lf 981871590655615114) (lf 981871590655615114)) (lf 1531272257522516036) (lf 3359063) (lf 963875879145439284)) (node (lf 57727649128457) (lf 105785658223678075989245982) (lf 126453166161960) (lf 1117010363385823290)) (node (lf 9076626847213796245654) (lf 1974507) (lf 1144042957541720170) (lf 9371972933313251541088)))) (node (node (node (node (lf 1597579) (lf 8191029983444245594120) (lf 1597579) (lf 1597579)) (lf 368669) (lf 132507192058031) (lf 981870486713958428)) (node (node (lf 1543675923) (lf 101164465848332) (lf 1543675923) (lf 1543675923)) (lf 110514274869385) (lf 3195139) (lf 94561892728876)) (node (node (lf 1843345) (lf 8781650071668893925418) (lf 1843345) (lf 1843345)) (lf 9076798002144061571222) (lf 3375473) (lf 1080980466318344244)) (node (lf 11879702699) (lf 15772475619) (lf 136348770959412) (lf 8412697187890150195264))) (node (node (node (lf 188423) (lf 738665112659066888) (lf 188423) (lf 188423)) (lf 1581121) (lf 811091) (lf 1035913683047759900)) (node (node (lf 12282159251) (lf 909828289865531414) (lf 12282159251) (lf 12282159251)) (lf 1695823) (lf 3277079) (lf 9371810775139363586092)) (node (node (lf 55528088969251) (lf 7969876249829001691198) (lf 55528088969251) (lf 55528088969251)) (lf 14564384969) (lf 3416479) (lf 1117018059967332404)) (node (lf 106114751766673) (lf 131407143526567) (lf 126453166161978) (lf 1080981571735781462))) (node (node (node (lf 1269899) (lf 7453250292487068925960) (lf 1269899) (lf 1269899)) (lf 55530505150531) (lf 8523800663) (lf 112155286732840)) (node (node (lf 1515657) (lf 8191210137324945391642) (lf 1515657) (lf 1515657)) (lf 14430150867) (lf 3547567) (lf 117653516009524)) (node (lf 1035923583015338118) (lf 122060489244874) (lf 94567328481320) (lf 1053947873035026490)) (node (lf 1499191) (lf 66528037642341) (lf 1117010364661170262) (lf 1117021363871088746))) (node (node (node (lf 1695883) (lf 7453376393276635529224) (lf 1695883) (lf 1695883)) (lf 8412670172896167501956) (lf 206716307046488) (lf 963875879145439272)) (node (node (lf 4228112411) (lf 792724800862027814) (lf 4228112411) (lf 4228112411)) (lf 118761551708356) (lf 3440987) (lf 1035933474257109044)) (node (lf 1053937981860438154) (lf 140202833862815) (lf 139647305891880) (lf 1080987063388209210)) (node (lf 136902151184567) (lf 1974501) (lf 774704900767809564) (lf 5682227753418909384712)))) (node (node (node (node (lf 7158066364012550996100) (lf 828747002958528520) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 69823350956087) (lf 9372026984762365821102) (lf 1053928081825628188)) (node (node (lf 14161191059) (lf 675621314945531924) (lf 14161191059) (lf 14161191059)) (lf 118760746287240) (lf 3350935) (lf 1008900880973856812)) (node (node (lf 2885984291) (lf 999903583229689918) (lf 2885984291) (lf 2885984291)) (lf 1777753) (lf 3359091) (lf 1053959967663112244)) (node (lf 11745452199) (lf 1876069) (lf 1053942377691824182) (lf 981896882375311436))) (node (node (node (lf 1237127) (lf 7010510420318724866056) (lf 1237127) (lf 1237127)) (lf 106115624272048) (lf 2023651) (lf 1144000075715264540)) (node (node (lf 118209782145171) (lf 909809595080851478) (lf 118209782145171) (lf 118209782145171)) (lf 6375989323) (lf 3293467) (lf 8855392013067104190508)) (node (node (lf 55528088969221) (lf 8781560015069509140550) (lf 55528088969221) (lf 55528088969221)) (lf 15101272277) (lf 3441023) (lf 1080992560946430004)) (node (lf 864788446912544912) (lf 135805189808295) (lf 981890281211904064) (lf 1026940575230492762))) (node (node (node (lf 42334217805837) (lf 792708308187611144) (lf 42334217805837) (lf 42334217805837)) (lf 11953868503918561476612) (lf 16712130775) (lf 131948911951912)) (node (node (lf 972878684649324680) (lf 7969759141945038684196) (lf 972878684649324680) (lf 972878684649324680)) (lf 14698602707) (lf 3260743) (lf 126450682773556)) (node (lf 22542605918217) (lf 999919527894007962) (lf 105562444922920) (lf 131954818023482)) (node (lf 11437512784544503480342) (lf 1925227) (lf 1117018061242564708) (lf 8412679184486756958292))) (node (node (node (lf 1695919) (lf 8191327221019652587528) (lf 1695919) (lf 1695919)) (lf 12027736550504854511622) (lf 136905708208312) (lf 123158724870184)) (node (node (lf 6375858207) (lf 101166210678822) (lf 6375858207) (lf 6375858207)) (lf 118761551593620) (lf 3277151) (lf 1144019866924613684)) (node (lf 26941055131661) (lf 9371954918370892693662) (lf 1053936880133685292) (lf 1080990361923141690)) (node (lf 4228341803) (lf 1876141) (lf 1026906483658653724) (lf 7305541231908302716936))))) (node (node (node (node (node (lf 1138821) (lf 6124994647185017716744) (lf 1138821) (lf 1138821)) (lf 483373) (lf 62129856929871) (lf 819740897712701468)) (node (node (lf 5436219409) (lf 7010456379322219577356) (lf 5436219409) (lf 5436219409)) (lf 127008023060679) (lf 1720444884563640382) (lf 1053954470104891432)) (node (node (lf 1302685) (lf 7453376409769309945894) (lf 1302685) (lf 1302685)) (lf 103367511432038939215151174) (lf 3514795) (lf 1053954470104891444)) (node (lf 3288719403) (lf 15101321433) (lf 105557411659783) (lf 8265060184905422045248))) (node (node (node (lf 10000343173) (lf 693629114774667272) (lf 10000343173) (lf 10000343173)) (lf 140200686117047) (lf 1657386792662138928) (lf 864776894657544220)) (node (node (lf 14295408787) (lf 972858890352525332) (lf 14295408787) (lf 14295408787)) (lf 8634058124478159274122) (lf 3211535) (lf 864785690750566444)) (node (node (lf 11476983971) (lf 999910180299456586) (lf 11476983971) (lf 11476983971)) (lf 123709622509781) (lf 3424633) (lf 1026943867054456884)) (node (lf 1450033) (lf 15369543845) (lf 13422911546) (lf 1026937276695609428))) (node (node (node (lf 900799099506311300) (lf 8191102041038283653128) (lf 900799099506311300) (lf 900799099506311300)) (lf 13624713411) (lf 1728691) (lf 8633941003393546321948)) (node (node (lf 1515671) (lf 828753601236353050) (lf 1515671) (lf 1515671)) (lf 16040714439) (lf 3309867) (lf 100059450884148)) (node (node (lf 125355869642884) (lf 1071975465952804952) (lf 125355869642884) (lf 125355869642884)) (lf 16711950553) (lf 85771235524636) (lf 109964048203834)) (node (lf 3959873587) (lf 1108016365720617126) (lf 125357748478052) (lf 1026943873765376096))) (node (node (node (lf 81605370723245044590002182) (lf 1071957875511640072) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 117111478853765) (lf 16577781975) (lf 123151745237032)) (node (node (lf 85232590957989897410068490) (lf 7969849213937586257956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 8043744303020015894674) (lf 3391829) (lf 109964048203828)) (node (lf 26940786647049) (lf 69825498701903) (lf 119856096297000) (lf 1053958868151468090)) (node (lf 7010591510958326464662) (lf 1630363545429098538) (lf 1144040758518464614) (lf 9150593984532266614870)))) (node (node (node (node (lf 1138823) (lf 7305586267904576503816) (lf 1138823) (lf 1138823)) (lf 532509) (lf 110621361574202983892762670) (lf 918820090991247388)) (node (node (lf 1187977) (lf 792710507210866700) (lf 1187977) (lf 1187977)) (lf 8486430125394151096454) (lf 140204243271902) (lf 1008923970718318632)) (node (node (lf 1843357) (lf 999900283755282474) (lf 1843357) (lf 1843357)) (lf 122609976631447) (lf 3457387) (lf 1008922871206674484)) (node (lf 4228243499) (lf 15504023779) (lf 125353654517812) (lf 8412670166292385923136))) (node (node (node (lf 11074183301) (lf 6493992579054663139336) (lf 11074183301) (lf 11074183301)) (lf 1144019871287591070) (lf 974947) (lf 963856087936090140)) (node (node (lf 10256632915856606773254) (lf 693636812966674454) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 42336231399437) (lf 3326223) (lf 7822284272944942678060)) (node (node (lf 15235113123) (lf 122058139566174) (lf 15235113123) (lf 15235113123)) (lf 136904298930391) (lf 3539321) (lf 1035953265466703924)) (node (lf 106114751783085) (lf 61029942616103) (lf 119856096297018) (lf 1008923977697722454))) (node (node (node (lf 352267) (lf 7010528434717234380808) (lf 352267) (lf 352267)) (lf 14161600707) (lf 8121147495) (lf 954857684640038952)) (node (node (lf 1220745) (lf 8191102050933888303130) (lf 1220745) (lf 1220745)) (lf 6107619411) (lf 3359031) (lf 13422247988)) (node (lf 127005875298467) (lf 52232909840411) (lf 1026906486276390940) (lf 1008911876090232890)) (node (lf 12282388627) (lf 66528037642343) (lf 1035940073810214988) (lf 1080989268317175908))) (node (node (node (lf 1695889) (lf 7969849198544423469064) (lf 1695889) (lf 1695889)) (lf 8412634141899923931268) (lf 1693419988264484952) (lf 131948912001064)) (node (node (lf 15944730714125) (lf 7453250308979743342630) (lf 15944730714125) (lf 15944730714125)) (lf 1531272257522515988) (lf 3408215) (lf 981890277923356724)) (node (lf 90067113590792198824411146) (lf 123710025162959) (lf 128652189450280) (lf 1053962166686400570)) (node (lf 9076653869361651826838) (lf 1925349) (lf 1117024658312331376) (lf 9371981940512506298464)))) (node (node (node (node (lf 1335443) (lf 6051225685288554807304) (lf 1335443) (lf 1335443)) (lf 1564735) (lf 140203773485287) (lf 1008892084880834588)) (node (node (lf 1812111379) (lf 7453340366678639755276) (lf 1812111379) (lf 1812111379)) (lf 118760746303684) (lf 3227907) (lf 864785690750517292)) (node (node (lf 1843393) (lf 101166881570864) (lf 1843393) (lf 1843393)) (lf 9076770979996205891734) (lf 3408241) (lf 1008923970718318644)) (node (lf 11879702695) (lf 15504007363) (lf 100064886734902) (lf 8412724209487914467392))) (node (node (node (lf 319495) (lf 6272640657369000624136) (lf 319495) (lf 319495)) (lf 106115691389105) (lf 811059) (lf 1053928081825677340)) (node (node (lf 14429642899) (lf 101165136936982) (lf 14429642899) (lf 14429642899)) (lf 5436465227) (lf 3162395) (lf 963880282963492908)) (node (node (lf 29140078370853) (lf 972881980096708670) (lf 29140078370853) (lf 29140078370853)) (lf 16711885015) (lf 3359103) (lf 1144039658134208564)) (node (lf 132504104607917) (lf 127008828350631) (lf 128652189450298) (lf 1117010368754810966))) (node (node (node (lf 1400971) (lf 8191120055436793167880) (lf 1400971) (lf 1400971)) (lf 55531042021443) (lf 8523800631) (lf 125351036878888)) (node (node (lf 1777801) (lf 8191327230915257237530) (lf 1777801) (lf 1777801)) (lf 14698586323) (lf 3227973) (lf 119852807700532)) (node (lf 1035927981531652230) (lf 122060489244826) (lf 9328558120) (lf 1080969471201902650)) (node (lf 34638307581975) (lf 62129454227497) (lf 1117012563684425818) (lf 1117024662405972080))) (node (node (node (lf 1695879) (lf 8191246156226359771144) (lf 1695879) (lf 1695879)) (lf 1630279) (lf 16712122584) (lf 116561655005224)) (node (node (lf 6375596059) (lf 891813892429758502) (lf 6375596059) (lf 6375596059)) (lf 118761551708308) (lf 3473755) (lf 1053947873035026484)) (node (lf 1053937981793255562) (lf 140202699612375) (lf 94567328546860) (lf 1117015860944044090)) (node (lf 16711622839) (lf 1974477) (lf 85765396955164) (lf 6124949611188743929864)))) (node (node (node (node (lf 1409392645) (lf 7010456377123196321800) (lf 1409392645) (lf 1409392645)) (lf 69823216705591) (lf 9372026984762097385646) (lf 1080949679992504348)) (node (node (lf 12013756563) (lf 7969732111551181389844) (lf 12013756563) (lf 12013756563)) (lf 58829979623499) (lf 3482023) (lf 1026915279751774252)) (node (node (lf 2886000675) (lf 104465953521726) (lf 2886000675) (lf 2886000675)) (lf 53332287348821) (lf 3391859) (lf 1117010363385823284)) (node (lf 16040452267) (lf 57731139018789) (lf 1080963975456096310) (lf 1008918480139583564))) (node (node (node (lf 1368199) (lf 7305658325498614562824) (lf 1368199) (lf 1368199)) (lf 4765294659) (lf 2023635) (lf 7527136358968959959068)) (node (node (lf 7896026205551422750854) (lf 82470352060438) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 6375989319) (lf 3211559) (lf 8043744281021662281772)) (node (node (lf 55528894341157) (lf 972888577166475338) (lf 55528894341157) (lf 55528894341157)) (lf 14564368585) (lf 3506559) (lf 1117021358502264884)) (node (lf 1080961229026328720) (lf 1108016365720846534) (lf 1026926277485690944) (lf 1053962172994764890))) (node (node (node (lf 81000833945388945089052676) (lf 891813890416492552) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 117111478853827) (lf 16712130743) (lf 136347495333928)) (node (node (lf 50029725442067) (lf 765702103586127908) (lf 50029725442067) (lf 50029725442067)) (lf 14430134467) (lf 3293511) (lf 128649974464564)) (node (lf 57727112241189) (lf 1826911) (lf 13422911528) (lf 1026932871938015290)) (node (lf 105015777091751) (lf 61030076801099) (lf 1144039659006836836) (lf 8412724220483030745172))) (node (node (node (lf 7600842271574581133446) (lf 8781623031379431981064) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 98531217821735768159698950) (lf 16711876792) (lf 125357748158504)) (node (node (lf 1302683) (lf 1071957877524906022) (lf 1302683) (lf 1302683)) (lf 1761367) (lf 3318163) (lf 128656283090996)) (node (lf 24741897609229) (lf 9371950412022486253726) (lf 1116987274916986924) (lf 963880284305670208)) (node (lf 4228341787) (lf 1679533) (lf 774704901304713244) (lf 8190984947447971807240))))) (node (node (node (node (node (lf 1204357) (lf 6272568599774962565128) (lf 1204357) (lf 1204357)) (lf 483357) (lf 62129856929839) (lf 85765799706652)) (node (node (lf 9731940489) (lf 738667311682322444) (lf 9731940489) (lf 9731940489)) (lf 127007486173379) (lf 1720444884563509310) (lf 1080976068271767592)) (node (node (lf 1581215) (lf 8781559997477323096102) (lf 1581215) (lf 1581215)) (lf 103367511432038939215151126) (lf 3391845) (lf 1080976068271767604)) (node (lf 4228259887) (lf 15101313240) (lf 105562176487476) (lf 8412634137495366893632))) (node (node (node (lf 11074084997) (lf 8191047997842755108872) (lf 11074084997) (lf 11074084997)) (lf 140200686117039) (lf 1657386792259289136) (lf 109961632235548)) (node (node (lf 14295474325) (lf 6125012669280108625942) (lf 14295474325) (lf 14295474325)) (lf 1679437) (lf 3244303) (lf 109962705977388)) (node (node (lf 12013854883) (lf 111063023288394) (lf 12013854883) (lf 12013854883)) (lf 119311441764553) (lf 3449251) (lf 1053965465221333044)) (node (lf 62126769446953) (lf 125909249589412) (lf 112159514787898) (lf 1117009269243183188))) (node (node (node (lf 1138699) (lf 747672311913824264) (lf 1138699) (lf 1138699)) (lf 14161584323) (lf 135255098540210) (lf 9150449837458353291292)) (node (node (lf 1777815) (lf 7010510430214329516058) (lf 1777815) (lf 1777815)) (lf 16040845519) (lf 3178801) (lf 864791188308672564)) (node (lf 56628540153895) (lf 16711885001) (lf 85770967138332) (lf 918839882200645690)) (node (lf 3691405347) (lf 62129454243941) (lf 126457260105830) (lf 1053965471529648224))) (node (node (node (lf 1187979) (lf 7231979435594699227144) (lf 1187979) (lf 1187979)) (lf 125907571875973) (lf 16577781943) (lf 125351036928040)) (node (node (lf 711654513434574986) (lf 8191327236412815376420) (lf 711654513434574986) (lf 711654513434574986)) (lf 1744981) (lf 3424597) (lf 918839882200645684)) (node (lf 57727649128485) (lf 69825498701855) (lf 123154631229480) (lf 1008923970718318650)) (node (lf 9076653869361651925158) (lf 1630361895557480490) (lf 1080992562758418538) (lf 9371972927815693402198)))) (node (node (node (node (lf 1204363) (lf 7453160220494521352200) (lf 1204363) (lf 1204363)) (lf 434221) (lf 140203907735783) (lf 954848888547082268)) (node (node (lf 11879456905) (lf 101164465651724) (lf 11879456905) (lf 11879456905)) (lf 8486466154191170060422) (lf 140204243271870) (lf 1144031961552699432)) (node (node (lf 15101075613) (lf 101166479114282) (lf 15101075613) (lf 15101075613)) (lf 9076798002144061571270) (lf 3244399) (lf 1026937269984591924)) (node (lf 7449468971) (lf 15772459235) (lf 126453166161972) (lf 8265105220901695832128))) (node (node (node (lf 7231862348606289805445) (lf 7010501413119470108680) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 9371810785588483047582) (lf 974931) (lf 1008892084880883740)) (node (node (lf 10256777031044682629126) (lf 828753600967917590) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 44535388872717) (lf 3277077) (lf 8265006130714777223212)) (node (node (lf 8338730055520019054755) (lf 1071978769453793374) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15101272279) (lf 3187075) (lf 1053967664244621364)) (node (lf 132503030849709) (lf 57731273252903) (lf 123154631229498) (lf 1026938376207237206))) (node (node (node (lf 614411) (lf 7231889363602151653384) (lf 614411) (lf 614411)) (lf 14161633475) (lf 8121147479) (lf 3892740136)) (node (node (lf 1515669) (lf 972878684917268506) (lf 1515669) (lf 1515669)) (lf 5839151123) (lf 3211583) (lf 112155286782004)) (node (lf 127005875364007) (lf 1558297154224275530) (lf 1053928084040663068) (lf 1026926274868150330)) (node (lf 3557072917) (lf 62129454243881) (lf 1117004867103031372) (lf 1117018065336205412))) (node (node (node (lf 1302667) (lf 8191210127429340741640) (lf 1302667) (lf 1302667)) (lf 8412670170696942895236) (lf 206716307161192) (lf 109964048203816)) (node (node (lf 86321998758028) (lf 8191120071929467584550) (lf 86321998758028) (lf 86321998758028)) (lf 1531270608053633044) (lf 3424599) (lf 1008911876090232884)) (node (lf 783720904639398026) (lf 140202833862871) (lf 131950724382760) (lf 1026943867054456890)) (node (lf 9076653868811560468630) (lf 1925325) (lf 1144046256076603504) (lf 9372063005305799114848)))) (node (node (node (node (lf 1597587) (lf 6125012661583527231496) (lf 1597587) (lf 1597587)) (lf 35738356244535) (lf 140203773452463) (lf 1026906483658752028)) (node (node (lf 1812127763) (lf 8191327223218675843084) (lf 1812127763) (lf 1812127763)) (lf 110514207752328) (lf 3260675) (lf 109962705928236)) (node (node (lf 15101075601) (lf 101166881767472) (lf 15101075601) (lf 15101075601)) (lf 9076798002144061472918) (lf 3457393) (lf 1026938369496236084)) (node (lf 12819243183) (lf 15504007331) (lf 981884783653765174) (lf 8634085138372831739968))) (node (node (node (lf 581639) (lf 6494001586253917896712) (lf 581639) (lf 581639)) (lf 12953575601) (lf 679987) (lf 1080949679992553500)) (node (node (lf 12282224791) (lf 8191210135125922136086) (lf 12282224791) (lf 12282224791)) (lf 6376005711) (lf 3195163) (lf 1144024268058640428)) (node (node (lf 55528357437477) (lf 8191327254005001420868) (lf 55528357437477) (lf 55528357437477)) (lf 123709622493385) (lf 3383707) (lf 1053968763756265524)) (node (lf 132503030833297) (lf 135805726941383) (lf 136348770959418) (lf 1144031966519083094))) (node (node (node (lf 1663115) (lf 828759097586614280) (lf 1663115) (lf 1663115)) (lf 55531042086981) (lf 17114800375) (lf 126450682724392)) (node (node (lf 1777849) (lf 6494001601647080685604) (lf 1777849) (lf 1777849)) (lf 14295916739) (lf 3211591) (lf 123151745237044)) (node (lf 8486322024707295297670) (lf 122060489179290) (lf 100064886702120) (lf 1116998268757737530)) (node (lf 11437260579116744491030) (lf 66527500738601) (lf 1117015862219309152) (lf 1144050658216755320))) (node (node (node (lf 1433759) (lf 8781541966586139164680) (lf 1433759) (lf 1433759)) (lf 12027664488512300269574) (lf 16712122552) (lf 117661166649384)) (node (node (lf 4228112407) (lf 909828290939273254) (lf 4228112407) (lf 4228112407)) (lf 972894631594852500) (lf 3490139) (lf 1080969471201902644)) (node (lf 1417261) (lf 8265145767599913156766) (lf 94567328596012) (lf 1053967664244621370)) (node (lf 16711688377) (lf 1974445) (lf 85765799608348) (lf 6272523563778688778248)))) (node (node (node (node (lf 4630683653) (lf 7231817306008113594376) (lf 4630683653) (lf 4630683653)) (lf 96114251522628260181950494) (lf 9372022478413690945710) (lf 1116978477548339228)) (node (node (lf 14161240211) (lf 972878684514615316) (lf 14161240211) (lf 14161240211)) (lf 99739700883462732043010058) (lf 3383707) (lf 1053936877918650412)) (node (node (lf 11208532131) (lf 1071961177267748926) (lf 11208532131) (lf 11208532131)) (lf 66526426882133) (lf 3252619) (lf 1144031961552699444)) (node (lf 12819226791) (lf 1603338648727339076) (lf 1116992772475125814) (lf 1026932878649098316))) (node (node (node (lf 1630343) (lf 7453232278088559411208) (lf 1630343) (lf 1630343)) (lf 5033730115) (lf 2023603) (lf 7822284264148849655836)) (node (node (lf 1237141) (lf 999881587628425238) (lf 1237141) (lf 1237141)) (lf 7449731143) (lf 3309863) (lf 9371909854331165917228)) (node (node (lf 94569074278532) (lf 999910174930747466) (lf 94569074278532) (lf 94569074278532)) (lf 16711885013) (lf 85771235426332) (lf 1144042956669141044)) (node (lf 1080969475564880016) (lf 1108016365720846502) (lf 1035933476740448320) (lf 1080983770759037018))) (node (node (node (lf 81000834017446539126980612) (lf 909828288926007304) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 125907571876035) (lf 17114783975) (lf 105557411708968)) (node (node (lf 50031738724379) (lf 792723701350400036) (lf 50031738724379) (lf 50031738724379)) (lf 14430134419) (lf 3342663) (lf 131948912001076)) (node (lf 26940786663433) (lf 53332690034775) (lf 112155286634503) (lf 1053954470104891450)) (node (lf 105015777091735) (lf 61030076604459) (lf 1053968765970890854) (lf 9371981933915436531796))) (node (node (node (lf 1140957193) (lf 5682272791614206427148) (lf 1140957193) (lf 1140957193)) (lf 118210990497987) (lf 2089087) (lf 131954818023464)) (node (node (lf 1564831) (lf 7305766428382346068006) (lf 1564831) (lf 1564831)) (lf 52232775720983) (lf 3408225) (lf 131954818023476)) (node (lf 26941055082509) (lf 1585320401457315920) (lf 100064886702132) (lf 1008916280579457088)) (node (lf 34638576050203) (lf 1957999) (lf 774704901707366428) (lf 6124985639985762959368))))) (node (node (node (node (node (lf 1335429) (lf 7010438362724686807048) (lf 1335429) (lf 1335429)) (lf 532533) (lf 69826572574823) (lf 864776894657495068)) (node (node (lf 1187981) (lf 765688909446594572) (lf 1187981) (lf 1187981)) (lf 127008023109831) (lf 140204310388959) (lf 963886874261880872)) (node (node (lf 1286289) (lf 792726999885283370) (lf 1286289) (lf 1286289)) (lf 122610110881943) (lf 3506533) (lf 1144026463994478644)) (node (lf 7449485359) (lf 6913040483) (lf 105562444922932) (lf 7896161332227578953792))) (node (node (node (lf 13221568645) (lf 6125057697579801018376) (lf 13221568645) (lf 13221568645)) (lf 140200551833759) (lf 16175194289) (lf 918820090991296540)) (node (node (lf 14295408773) (lf 7010456384819777716246) (lf 14295408773) (lf 14295408773)) (lf 44535388921925) (lf 3260687) (lf 1026915279751823404)) (node (node (lf 15235080355) (lf 118759604551760) (lf 15235080355) (lf 15235080355)) (lf 14564384981) (lf 3473785) (lf 1080987063388209204)) (node (lf 62125695639569) (lf 1892455) (lf 116557561364538) (lf 1144030867007455316))) (node (node (node (lf 106507) (lf 8781397851398063046664) (lf 106507) (lf 106507)) (lf 15235326147) (lf 2023543) (lf 94561490010152)) (node (node (lf 12416376969) (lf 7305658335394219212826) (lf 12416376969) (lf 12416376969)) (lf 62128917192781) (lf 3391797) (lf 1053942375476805684)) (node (lf 88859811084653856798556166) (lf 9150593986187843240136) (lf 85771235573788) (lf 954868679756480570)) (node (lf 3691405331) (lf 66527500755045) (lf 131954818244720) (lf 1117015866312949856))) (node (node (node (lf 1302673) (lf 7305766411889671651336) (lf 1302673) (lf 1302673)) (lf 8412670172896167502018) (lf 16577650871) (lf 126450682773544)) (node (node (lf 8043492070650799079562) (lf 8781623046772594769956) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 48933972254741) (lf 3490133) (lf 954868679756480564)) (node (lf 57727112224777) (lf 69825364451415) (lf 125353654517800) (lf 1035945568885194810)) (node (lf 9076653869361651925142) (lf 1071985919098699946) (lf 1117021359777448042) (lf 9150612004428334268512)))) (node (node (node (node (lf 1335435) (lf 675614716265152520) (lf 1335435) (lf 1335435)) (lf 434205) (lf 132507192058063) (lf 963856087936040988)) (node (node (lf 1450129) (lf 972878683977744396) (lf 1450129) (lf 1450129)) (lf 8486466157489704943750) (lf 140204243140798) (lf 1144037459110920232)) (node (node (lf 1581201) (lf 999892582744703018) (lf 1581201) (lf 1581201)) (lf 8191327264458147414166) (lf 3285391) (lf 1053958868151468084)) (node (lf 7449600047) (lf 15369789635) (lf 131950724382772) (lf 8412679173491640680512))) (node (node (node (lf 73735) (lf 7305649318299359805448) (lf 73735) (lf 73735)) (lf 1144019320927797406) (lf 974899) (lf 1026906483658801180)) (node (node (lf 84023517546408279781031942) (lf 7010510428015306260502) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 112713499443340) (lf 3227927) (lf 8855301941074556616748)) (node (node (lf 1351717) (lf 130854232637544) (lf 1351717) (lf 1351717)) (lf 136903762043081) (lf 3219847) (lf 1080989262411497524)) (node (lf 132504104607919) (lf 131407143526599) (lf 125353654517818) (lf 1053959973971509334))) (node (node (node (lf 1155211) (lf 7305676339897124077576) (lf 1155211) (lf 1155211)) (lf 1613893) (lf 8121147447) (lf 105557411659816)) (node (node (lf 12416360585) (lf 101165405372442) (lf 12416360585) (lf 12416360585)) (lf 6107586579) (lf 3309887) (lf 116553870164020)) (node (lf 819750800901554310) (lf 1558295504352788506) (lf 1116978478823964700) (lf 1035933474257109050)) (node (lf 1387137825643986964) (lf 66527500754985) (lf 981902375839809622) (lf 1144039663100477540))) (node (node (node (lf 1433739) (lf 8781505937789120135176) (lf 1433739) (lf 1433739)) (lf 8412670172895966150788) (lf 206716307161176) (lf 954868679756480552)) (node (node (lf 2080595991) (lf 828759099599880230) (lf 2080595991) (lf 2080595991)) (lf 119311307530437) (lf 3391835) (lf 1026926274868150324)) (node (lf 8633859947400709554314) (lf 123710025162911) (lf 136348770959400) (lf 1053965465221333050)) (node (lf 12953526455) (lf 1925293) (lf 1144050654123114616) (lf 5534653800828964536328)))) (node (node (node (node (lf 1597603) (lf 6272586614173472079880) (lf 1597603) (lf 1597603)) (lf 69823350956091) (lf 8855513644349823500462) (lf 1035913683047710748)) (node (node (lf 12013707411) (lf 972854492306014220) (lf 12013707411) (lf 12013707411)) (lf 118760746303624) (lf 3318163) (lf 954857684640104492)) (node (node (lf 1008911880251736208) (lf 909831590682116158) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 9076798001593970114710) (lf 3482023) (lf 1035945568885194804)) (node (lf 16040468655) (lf 8634112179769926238370) (lf 1035927979182309430) (lf 963882483865796684))) (node (node (node (lf 1122439) (lf 828753600028393480) (lf 1122439) (lf 1122439)) (lf 12953526449) (lf 1666396739890462770) (lf 1116978477548388380)) (node (node (lf 14429905047) (lf 882787997316579350) (lf 14429905047) (lf 14429905047)) (lf 5302214727) (lf 3277083) (lf 8633995055385167888428)) (node (node (lf 55528894308389) (lf 8781623064364780814404) (lf 55528894308389) (lf 55528894308389)) (lf 136904298930389) (lf 3408255) (lf 1080990361923141684)) (node (lf 132504104607889) (lf 131407143297191) (lf 139647305891898) (lf 1008926176720978010))) (node (node (node (lf 42334217707533) (lf 7305703361494888349704) (lf 42334217707533) (lf 42334217707533)) (lf 55530505150469) (lf 16712130791) (lf 128649974415400)) (node (node (lf 14564139145) (lf 747687705076613156) (lf 14564139145) (lf 14564139145)) (lf 14295916691) (lf 3227975) (lf 125351036928052)) (node (lf 26940786663461) (lf 120410617757850) (lf 9328607272) (lf 1144019866924613690)) (node (lf 11437512784544503578662) (lf 66528037642281) (lf 1080989264223535204) (lf 9150593979034708475980))) (node (node (node (lf 1695903) (lf 8191264170624869285896) (lf 1695903) (lf 1695903)) (lf 12027736546106338197510) (lf 136905708208312) (lf 119860189937704)) (node (node (lf 6375596055) (lf 999900283486847014) (lf 6375596055) (lf 6375596055)) (lf 117112082825364) (lf 3244383) (lf 1116998268757737524)) (node (lf 26941055131685) (lf 9371954918371161129118) (lf 1035922481624170540) (lf 1080989262411497530)) (node (lf 136352328261814) (lf 1876173) (lf 864776894657396764) (lf 7010393326728413020168)))) (node (node (node (node (lf 4630814725) (lf 7305604282303086018568) (lf 4630814725) (lf 4630814725)) (lf 106115691372719) (lf 1974385) (lf 1144000075715215388)) (node (node (lf 1220629) (lf 101165002719252) (lf 1220629) (lf 1220629)) (lf 8043708269824413548682) (lf 3178765) (lf 1080958476085526572)) (node (node (lf 12013838499) (lf 972885284000301124) (lf 12013838499) (lf 12013838499)) (lf 66526963769431) (lf 3375481) (lf 1026940568519524404)) (node (lf 16040452263) (lf 1603338648727339044) (lf 105562176487482) (lf 963886881912307796))) (node (node (node (lf 13490004101) (lf 747672310303211528) (lf 13490004101) (lf 13490004101)) (lf 5033746499) (lf 1859795) (lf 8265006121918684200988)) (node (node (lf 14563860629) (lf 7969732114849716273178) (lf 14563860629) (lf 14563860629)) (lf 13893198023) (lf 3195179) (lf 8486529189186280128556)) (node (node (lf 125355869642914) (lf 118754235842640) (lf 125355869642914) (lf 125355869642914)) (lf 136904298930377) (lf 85765396856839) (lf 1117024657037197364)) (node (lf 1466419) (lf 1071983720075411622) (lf 112163608944716) (lf 1117012567778066522))) (node (node (node (lf 7527046280383705464964) (lf 999900281473581064) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 117111747322053) (lf 17114783959) (lf 112155286781992)) (node (node (lf 85231410240267290920763402) (lf 972878685588357156) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 14698569923) (lf 3244363) (lf 136347495383092)) (node (lf 57727649128487) (lf 69825498701915) (lf 112155286634507) (lf 963886874261880890)) (node (lf 105015642841255) (lf 58830516477995) (lf 1080990363735162982) (lf 9150566962934502342742))) (node (node (node (lf 3288473613) (lf 675616916899020812) (lf 3288473613) (lf 3288473613)) (lf 127007083520195) (lf 69826438225983) (lf 136352864600104)) (node (node (lf 1826975) (lf 7453340380972290916390) (lf 1826975) (lf 1826975)) (lf 48934106488855) (lf 3440993) (lf 1008918473160097844)) (node (lf 11879686315) (lf 193520556818520) (lf 9060171828) (lf 1026930679088971840)) (node (lf 532539) (lf 62129856929895) (lf 7084324429206577840156) (lf 8191020976244990836744))))))
set_option maxRecDepth 524288 in
private def p13323 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x83c27281f508ae1b6422d845908aa0424315836102a608e4109891712e1054e31081b3035618d42fa8153080e051447b88fb058a254a27ec4590da20d8427284570db2111c29b86910422042430244e588ae1b6422c8455088e25a42728209040e1a4436884fd0daa0d8429bc3f507f60fe436e86cd078a1b5a27ec4e5040e082c085860489cb11544b486c909fa13943a544fd841a1a8c22c874908ae1b64223836107ea0fec1fc87530e8a1d341e2c3c512c113964c086c889c3116422a8447013e185c27284fd12d225fc29b820f040e188c3a48753014a101c3a384e113061d2a270c74f06c213844a384809307139427e8537040e2606107810b0c4514de4bf845509ca13f44b48617013e116c22c84470da21b0c36e86c90432101c104820b09061a443028537014a138c36782c905da0fec1fc86cd04aa1b5a4bfc4e509fa25fc364820907ea1a424bfc4e509fa083410383f50d4525a63ab82070dc113f608481f509ca027c22c845512d2083c315863912fa18b427e897192e218a24bec1f512f925a60fa84e5013e116422a86e10da225a436784fd12fa1b524b4c1f512e12586203896089cb25a40fa84e512e30cf423d4961858e2582272c96903ea0804102809f08b6116422a89710c3e183c301860d04361394309897d868611ea4b8c10912d3080410281ff013e116c22c84550d8a181c37c86e90436029437384e512b3042c37649518c52082c3a344fd86360d843a784e309fa0dfa3a7c2c906360baa272c2c909c9185e22b86170e9d245e18d8361090a0dfc27c853a8c2f080410281ff0de2042430b44e58636121417584e50a711d3e22b86d98db2083c103863102121d3a468c401090522d616982f084e307d423b426784ce002413848a985a60bca453c4e30a0a0e7421882e88a6b0b4c17b452588ce0c5a28ec46703cd146e16882f48a330b4417941b585a60d420d6c1ad03690136026804b07cb0e241f24517800a04f210ec1fd0439145601581408a1f1454077850e8a2b145445380f711a1145607a80f101f222a2287c0f301e222d2285c2d906a10ed61c88418875f0ebc1da844486db0db41c245038096062c28a45018a36245a276c195011e08d40dc44cd88be0db424744ad83fa03c406f44ab87ea06f202dc2ad00b5091e00b826a800312b40004245848e091422241eb895613320f1c1e3087a07aa02ec04700b905ae025816a84f70ae44b840df8092037a070c04901c1038e02480e284ef00d413b4275806a09d213cc03504f5052601a8278806700cc0a440af806202ba056c031015902ae01880aa853b013414e405b808e016a268c52509d90a8628e82a08993134426444f98a06140227ac50309e9139e28184e6892b145c28544378a6a10da249c50f09f110de28c84368003125400042a18926000201dc03b12d105be029816e853f015414f405f809e017a0a7c03b029d0a2e02a82a082ab00ec0aa4151807605420a9c03b02a505ce029817282db014c0b6417180a605c205dc05312a100f601e828a807300e405d4061809e0182021c0370085039e02880e681cb0144072428d807a0a32144c03d051122c612489588d770cbc22c8472851f00f4147453186ee0de4296c2d906ad146e47a81d3116112ce1b086ba893f127c29684b2894f04dc4a744a185060c4a031c4a700c5031e06381ec80bb128402e44ad8a1e12b227dc4b509a9134e1a08384836b06d403d4089811200ec0c9807a894714c428d84368923000403184a30921130e27d84c2899f147426944b9899e13ec25c462584021892250c4a100c514560fe80630a2a037a3bbc2010eed05ae0fe816a92f7012c0b54979840e1b2a4bac9750db525de10186da92eb07fc37947518402081c3a84633840218ca4b4c193029d25764ae837e8cd3112423644ef8a6213ba291c5250a4512a6254806289c714c427145338cd2080432b448588a20d8424243c7878e253a297c5350a6625a226ec2c506ed12fe10085fc895f00c403184af015d12ee25d84ab8a5e12fa0a3c033028d1286250852d093d126626e8063093212aa252c4a500c525ce0318277094a135e28e84d6828f046c0a34971847e0c0413d44af895e147425241db8076076c0a744b78a1e12da25ac52f0969145625a84a38a5e128a284c235045503a602880e8897b076c1174497892e12f2262c537028714c4284413f827e001c0a141a98352018c262852d0941126e24d851492932524235496f85820dea4b6c40d091925ae23381ef016e07240f34127824a049c222449d893a14ca0f4c0b703d125a62248484898f14c4263449d893a147c237411f823e0062265c5350995259e1688327014a0bca4b2c33308e5139629284e492c7023c0dc44e98a6a13a20d7c1b7035e01ea0b7c19902dd258624084210a6614d4288495f86fa2576291852509fd256e16482e8862b092418a42a380aa0afc12482a289631364090c50f096101ce03880730031047e08f81210889256601e82bf0511255e21c843f062111e622b847892ab0cfc23d4953832e106a18ac055057e0a7a187c31508760c3a4a8c12302d9253e236839f129b1484282c5310a090d3e14d834e9297120c4a4c51f128f14d42994945887e10ec1e083bb033e053a16bc44f08dd0b5616a82d700311df61ae82cb06991dee3bd831f0ef9) (ReplayFast.packedGroup 6 0x1bce290846a8bf3188c2fc46e3840a181a36cc6ef0cf7082c30a46198c32082c379465b824606640b9464384021da230dc6dd040a186a18dc32106361eca316c643041e080431646438daa081430946298402083c314460d8c1a08143674633841e18ca311c207041e0804311463d840e083c321460983361062300c6d7040a18522fcc5e50be3082c0ff86048bdb1b6c10286188bcb181c10286c88a7b1b8c0ff86ca8a07182410286ca84b303c4281423d847a096210ec18b04390d36200834c89c303cc29e408f832a023a13dc0ff09c105ae0c5816a810b00d413d4021804202122efc1f508ed02ee0cc80ba8b5b04dc32d4325864a0bc22a1c2230a850c3e198830e8b4f11041e0459f858a040424483768067046c019437388be0b641b9830c8b3b25440ff82050c79166e492892f07ba24322c0c7cd07ae19ea2bac30912dd0d4e1698352848b111412284c3872a006209dc44912921202099c13b026617ec09b8600826704cc09a8614827717c42fc813b0be5124625581b88093012404a80ef0921127624e8480809725ec261804a8ae724b449183dd1215016e07b83010159007600e805a8313113423741478312051a114c22910cd15b613683f704d10cae22c832b08e5152621f843906250f0e2a48844877f0f0c21c83be8ad71124240456588aa11d20f8c45b03e211d22a6c22d0a97115423943b587820ed41e1454982ae2162267c2010b3d127e1c583c0825b001c0a740e1887e110c096405b810203cc075834b00b6127c070425985660a9c14e8259099e137a039c073007905fe1c883e682df0664091817f02de0fa40dd40e1812603ac070454388c2123229ec34b01c502be0778095015d00ce0c48032810b0214021452f840e1b72280c40d09eb1174245443385a2119c22241cf8866073a262c38907390f162308223091d0d361af834d086210b41f084c509010d361af83c50699105e224846a87ff119c186434d86be0d3216bc25d04ca00620a2c2d700de003c0a781fb07ea04bc1ff859b0ada05142ef43ff85ae07ec1fa812f09ea0fbc2b4807100de15ac20b83ff125d13d616b81fb07ea04bc038806f00aa014c27a890d124a0fbc20b85dd07ba24ba27ac2d700de07ec1fa812f00e213d41f7841689eb01bc007814f028a24bc1ff83ef0b3105160a288f885af07ec1fa812f05ae13d423a852f0a0217841e6856e8a5f15b42ef83cf0bd513d616b81fb07ea04bc27a856d0bbe0f3c2f5853d0b8d13d616b84f50a030f5c1e5856889eb0b5c037812f00e213d42b7856908b211542958561083a15c42ad840712aa14bc2b244f5825e0f342f0853d0b890b5e2a181fb07ea04bc279807100de01b416b845708ba08bc27a85490b3a15bc2f783d3043617641f585010bcd1526038806f07a20f5c2aa85670ae20fac10d856b0a031064200891c89eb01bc007814f00e2015402985eb0b3615b42f6850107aa086c2eb890907d6179420c83dd12390b5e2a181fb07ea0b5c2a184f507ae08042a944f5825e11d427a85438b02083c08485468a7b0d1423d41fb83f6169c2ba452f80e201b417d836106f224b2295c07100de0154029843908ae11540d1451588ba25b2273c05500a20d52272c45708e91326007814e83f7080c0fd4495928e120a174c4e705d108ce14d877c83470f9c1f4841a825f13cc0fa861710fa04bc0d181fb840215ca0d1c52f03821324037800f029e08cc0d183f903f6150c28a888283f70fec1f78205089e015402780510a9614f42a4854d07a21b641c485210a4e141424d839d084a0ab424a81fb0e6113261fa82d78402163a0e0c04f00a606041fc8536825f13cc0fa86170b2621f42ba812f09ca151a097c10d0a8616b40978883013e16040e081cf099214ac16b85569107013c02880ec90fb080c2d345a9809e014405280ec8b4f08342c042d7889e0b5c2368319063e0c842d183cf0b52169c2d882d10e9f118c250473f86461462398c87d1102074c44146f187120e7a36cc3d708d9196e1e9839e8ca70a6c1a6457d80aa01442be461789ea16d22bdc2030af515f616983568a87013c0298237030114ee1e9856e8a6f000c007814089fb0f541e8856c89e713f427982050402150a296c05500a214b2297c2010af913f60278051017a03b227ac2010b2113ce272854702121684103858088ef1164199847689cb083c2c044a9913a2334075888e8257059c1cd867a825304a409584448097012c0c184a889c30e0c1bc4495854e0ab4449408f811e03f403d4485811e111e07f807a885f14bc28f4423929a11b218ac4230936149a0ecc3e707da0a7a0eac1d5085e076206fc0ef012a037a151c2a307da0c5215ec2bd075209da1e2c4f50a7613cc24a840107c210ac24041b383660f1432d83d30e610f161eb83d10ca506ce39f865907aa1cba0a9c153040a08040d983c50226042430943c5840208140ff89590c0d06ce22a845b09c2054c0ff82050402080c0d9845908ae111c21d84850de21ba4349836107ea0fec1fc86f50dca0f14377448583fe081410081b30212183c30183610436121429d84f9122e0dfc306831905e506ce37c81090c3d054e22a84e509fa083c0d98153021218e227ec45509ca044c37081530da906ce272820f021225f4316415389ca13f4107820d02a604242fe415389fa)) (q (ReplayFast.packedGroup 6 0x115c23a804f00de01940018053001e03640f88141105e046c25581808237013c3fc8053109e05ec0dc855102ca215a06cc3a7025e01bc007814f1076000c06c8053109e056c08d84bb028d046e029884f0236014440f804f0ff201bc036817b02d608a21d5c83110e60eac3d183c900de01b4006800f02a2156c41d86bb03e600e42aa880b03a6219c1a2805f0a991e8e0378003001e1e8c2b348738bb20f242b7426b8022000c1f9829704d60a520ccc5ef00e201b402a80510baa14c4028881f00aa21cc0cc83610ba6174416c835888b70d540cc85d28757159423a807100de003c295845b083a055443a83ab107520c62b4806f0006003c3d1c1511076056c06cc141105d02ce05180b3064e0362376c6ed09891cc612a84c48e370fd40fd46b98f861cc43d146438c861c6a325c46503d9149604b8018895b229c37943c388260eea123c007048d0cd62098542849b12b400c4245858a14920b1c7df0489057616c824c82b305641e1883082b3058c0ae815911b9058e46b816311e109ae137833504d5069632581a50d712396168831388ce02dc18946b7855605ec35b46538596194a471c2c503410c9616883248def10ec37b419b833605ca19bc33708e5236646c89030752241246cc3ad075624e2264c4c900f506860d084188d530044135416d825205b2240c34b10bd0666439834b10e1039611f82b704ed00560728005002904f610086a8802b00541354025804a05041fc813c8247048c0cc814e881302340c981bc86c710241b1848086ff0d741bf48bf881a0eea15ac4230e660a9c2104185856a03e40c242ed8a0a138c1d081cd05d903ee07d80e48a1303f4284489b856e08fc13a40ad89b2048405642cd81220b3418245458402083c2a246bf814a1afa3f1c4f906fd1ece2328585088207b23d3c083009508761db87a681e303c410e45f1840e17c20d8c28306620a5a0d5c1b1035601ea20ac45d082a1232292c197090901d603a807708311476028805506ad12b63ef8524862302dc18884430a3903ce45f889b11c6145c46c88e501e612b23b9c4410872079a2c2c4650781145e471851711cd0a7e3f18585053d071623381c48e5307fc3484191832224c2121c0550485145e23f88e48373019403781b8832324d423f893682e306440b840138026145a121c24300310a7e3b98728849b093414f40998132081c3d944b9887e0d5a064c1e5019207b2256c093095a12e410e48cd858200f243ec4650fbe1112430c06900ce08aa292c4670a491f7e0e481cb00311e9e0cf815085b7112416d449d889212722c2c3610fbd133e2c28207099d1be6430891502ba23e216ec46705ba072c222465d8cba07fc103864c8cbb197432745398faa14e43d341e988ce07a20f1c0b703c51bde22181e48a730c843e444838906081c0ff86de890714e437b409989061be204bc0970132111242ac0c1018a0a5a083c75307ae1972081c107020520de41b88ef02c22152260c45b098116162bf81ff0b091dce10087728cbb080432e483782be05a441b479992321e623ecc24105191cce1c483e08cfb0f541e8867c8d5b113c211468f8a0a21f22b5c457067d148e18f87d889870e4c261451187aa1a3a217c3d10a4615aa09ac1350a2106a6224842e830b061404181a88307093c48b404b8306012a288c3d508d625343784495892a144234cc6ad0d31071e16781c709451abe22b84c183e611d2259c2070e65114e1af84b287c70e241f14315840e0834357425f84be245a16dc94b08dd071616d844481db100418a405f868a2472014c05f005203b2050c40108a500060e381c500020282150c119054213044bd47a587160e923d0c95f08dd017e076808700bd1e7e1638401084109a6003801704d11a5e466869704121b9a18dc7a106361e7c3d247a18f421f1c18e87aa925b193c10486469247082437a456b880215aa1a6c29b069924760fa847a92330b1c3de4917814a0cec17c42ef88760bbc2394315862a19a2485c3c1077a242616182888d5b083410386ac89e30c0c26884f0913b0c7c3d747e386ce0d7c3f146ed929a11aa35fc33b05e5091623282448a0f1244214441792be105a211c42309890ba617485068bff17fc44e89088bff081c10785fe8d63083435f46998d321bb2350c255114d1a661048698878f0f1c103820d0d610f1e35082090df100ee003803a870f0e1c22583c687ff0b641ff431188ce02dc18845ff841a17fa484c5fb0412181a19fc33f08e51f8618e83210fc12276105889c919b081c10686aa913b08443494613840e184a449c20f0dd91d5e305820b0dc917de09b85f68e8709544ad430d86620c32124c249057e0a2a312c293004e0a5a281c503041e1892322c645112514f629e820704021d0a3a9c2010ea51d5636a81ff0dd914e61008754890708043ab430f816e0c3a229c4530432120a081c10300f5148e29185388c8b083c10386449127187410586f691071484236487d8a26108231ec3890b590cbe22c832f0619186631e86188f3f0c7c3cf452585ba111205cc2dd01721492320c20f0c8121661a28472908b0d9c48c44a787120f542534009801205023e6c7cd0402081c3a347cd8d9e07fc37347b383fe1b82217c42f08dd18ce20083d1027517b631985ec8ed30e2425145238a4619a2398c3210f99) (q (ReplayFast.packedGroup 6 0x15642aa85710aae158c2b08215108902560f8812f09ca0512031c16102d2059c46a4033806600d61fc81fa806700cc0318034812710f42d3406380ca000c021834501a211ea02dc05500a210ec1ab40358bb215bc1e985eb0b6a0fd42bd403380b600d401980d900c621cc1d483ad08fa0744037804f0006014c00780510aca05440a08827106620543f98847023205ec049883901e207ac0b5409388fa077424488030152210a031c5e10b6207c4049405b806a00cc037806d00b617842f185b103e208ac2de821700de000c00781510ad2050441c815b1059016e01a803301b20eb402d83c90ade01bc036800f03e208ac0a885710aae051c41c405b80de01b400785d90bb616bc0f8822b0b76085c0a88838806b00cc06c805b00c600d41d685e1075a11d40978058812707fc2de40598b7a07fc2d8403580de01c401a871b0835015e0fe85a10b2608642db403580de003c0aa8055107a0adc02787f300a220540298833006a01b40578847075217842ee83ef07da11cc2bb85cb045e024c02c805704b220e2031c06f001e055402a805308fa018c04a8833107a02bc42382b7047e0ea40c6840b01be1432031c063012b0eb42f0854b075a0d142e2409380a2205404980950ffa02fc401406380de003c0aa806309e6200a031c06f001e055402a883d056e013c3f98051102a014c419847d006a01c40368045012a03bc0548843091220e40c581fd015a0bec17f884107060dd41a480e3096e018c040883e815b014440a80ef012a015441e80ad113502a6028881501de015441e823f056e0c041a5836909ee135c13a405b80de003c0aa806d001a016c22a845f0bc200e42e883ad0752200c4238301090e210a02dc43900de003c0aa806d045e016c06e80a90b310376038806f00aa014c0d140a98bba17a42d983ad043620e202dc4f300de003c0aa807100a60f6420e805b015202bc1d685970bc6086c2d840af90660f7442340a990960f74437405b80de003c0aa805510d2203441e88d903a6165a019c06f00da037402d803308ca08ba019c0dd006602a402d8229015d02a6038806f076900ce0728121006602a402d80dd01b201bc036811b087e0c5c117814903e208aa0a4c39100aa174c2f385d1060221dc14d83f30b99046e1e0805b01ba08a423a80dd01ca04842f785d30b9209ac2ea835f10bd039627380dd00b60f0c02a805106ae10ec21f83c1045202bc13584750b9102be23a811a8067016c06e83a701b201c40368055009e00440018051006602bc3f7880d02420d242be852d06f20d5c21d843f07760394404826d04de09ac1f688e281cb08fc15b82ab01c9048606e807100da0ddc1bd808502420ca42e440af80b60374057830b060e14740428121852e1722057c07100da0154006805100720dec0f084b90b0900ce02d80dd00aa014c0288033102e2144402885306960522019c0af01ba016c037806d006608bc02a81dd10b900ce06e805b02920364036800d02420a6c019803908ca07740f08585072211d42f3403380660526037806d045e0154028846503ba07842c2843f06b211d42e94033847e0adc1d3806f00da014417d803304f1048606c823f056e016c06e83a700de01b4028812104ee00ce26d8497045e07440f08033102a0d2c4214121847e0adc07240af874e036402a805110022044406834b057608fc05780e5853a037c26f40af80aa203402787ef0552203a02dc0dd074e036402a804f008a014c02881db09e60cdc057850f00b61fbc4028811101a062c15d823f101e00d4040897281bf135c13b40af89e60cdc038806d00aa0144042857d015e037c298805300aa214402787f50022000c2b5826d08b6213206fc0850afa01540278011000601440fe87f110420f0c2b5826d08b62072057c07100da015402885310ad6168a042c07100da0ddc195837a80b713942798337074e013c029805100b61fec412885303fa021426a84b501be03ac06687fe810b0154072887680b70e9c15d8301010a052402880551042025426c812100b502161d3804f00a2021426a84b5015e11743f881fd012a1382057c08509b2124c0908301057603d40298051102e02541a580af0372086c1b4445d874e021426b82bb01ea00d4022805103160eac252808110450cde1d3805500a221a440d8337100e0eac436433780aa21a402787f708ae004400183c30ad60cdc136886508b70abc15585be87870154038806d00a214c21d5c0ef012a0c040568084828f000c007814100a6014410b85bb0b0e156409b814683b716442ec800300a6003c02885b50ade050409b882d028f204c0fe882881bb037428a811b0332159208dc1470bb1037606e811b0aca179c02a8053109221740ed83dd10c5076e08d805510ba014440c85650912139c24085d28237066408d41b980a6014440b880510a6021427d84e0833303542a5411b8bb2046c20681478a7617aa08dc06f001e076c1df40dd88ba0e441e140d98756036442d81b901ba117408d8489028d03760dc845b0a3a174c028881f00a6213c0cc85b501ba07f4433445b80de01b421d843f02360f040a38489097908a6037806d09790376037806d0b6a08ac06e810d0a9d06e6028881f00aa116a0a3c051103e014c427886703fa16d208dc053109e0154438887507760f741c885e681b3) (ReplayFast.packedGroup 6 0x85e3bc82010e6d017622282e105be006200ec8b7117621fc4558899117a007445c401b8036017210ac0ff0709056e3ab820702b5082610282010c3907f615383e083f72494448890d124223842cd86b68337066c4ab406980d2010a0f5c037004614920f4c20f041a12fa0eec43d08820ef20e9c2c70849073e168811b064e0664053824105e106fe00186a8837b112c1e7846c837319b41ea877e833723342a4405d855201720b9c2d105e10176159805c82db06f40c0415b841e18ea0a4c61b0402083c31a4129888210f422181290cb6066c1de4135826a04ee36882050c1d04d610782010c550496193833b088204d421e828d024a242a09ac327067622c414480791212110421e844302da06e409d832706760a24160807912120cf419c8319037e09cc0a4815b026a113416581730f92074c1b383f706061f0c3b484ea826b0c640ad87ab026a11243da4135863204d41af87b4826b1ed409a87b1069a18cc3cb83f70f5904d61f883f50f5a1acc09a867482b71ebc13987c5059611341ae830309a213fc1bf41498fa222c414482c1036a0c640df82730c860b2c0ee814902b611440e783030fae13ac1fb87690fcd077614482c10c8601e4484831902e611443ea4173837e09cc0b982cb06ba0c0c27584ef09461df41ed83df1221073e16581ce83a71f1c3d587c90f8a1e6c22482cb06ce073e2788652827706e40e7832706760a2445882c1036a01e4484833d06720c643e087b70f7e074c1f887b907d21eec3df87c10cee0f5409d41d3836a074c3de87bb080218cc4a087b907ee1e6209dc13b127a0f740b9890e83a7110421e844302db0fbc0b683e6839f0c9c19d88b105120b040da8339023e06e6193833b05120b04146890909e9029e05180a70031058e058816282a3118c0a841a38676073a01dc08d007502a60ba80a88113013c0444199864e23920c5c1950a11012601880488313090412582f6823f1ea43e083610f6d00ae015811e82ff095419084ac80bf017c4ba417b8936051a02fc1990e4a05ec38c81dd03121ce40bf873d00be1cec0cc872502f61c641b081e90e0611444ae81a282ff05fc39d845504e20d1437d417f82f61c6422681990e4a0c7c0c4873903a61c0c163817f08d614a427c838082ff06240dc417b831605ec0cc8725064207aa0bdc17f07f61c0c0f581990e4a062439c82c703f6149c294849b09f20df41ad81fd0e7a0d7c390817b0df507f60c4873903321c9422f848b07fa06e40a341fb831206e423841f3881a150a0f5c5df0e7505ee152850b04921b6c16c81990e4a0b1c20f832f0e7606e40f5873508960cc41b983ff0e7a1b1c10d840702f507ae231830c8347068c23541e98e720664392873d058e06e420b41dd863e1cec02fc05f0df5076e16986be839f029c13182f4833f0e2c24f83bb033e073a0e9c3fb02fd073e162841883470f440d14199821606620dcc73907ae195a0d1c3f70e590666089861883171c3c4b385ec83130fd40bfc9770d39026e04d80fa82fb100434784c482f71254210416582ca123a0bcc1f308ed05de07283bc82d70c7c0c44169840219aa0b3c2010cc9059611c824509190586156839b0f39057e00b826907ee09b2043c08700c1045e20083e280db01940368116816709f423382d104c60a443ef80b303d2049c00c415b867a1fb20acc68107aa1f3a0a8c3310941052614f87ec828f0b1c21041458a0a131c0e7839e828309541ce412f923624340fe88ce825b088c26640e381c6222c4428177110d048621d844303cd047643c887b08fe21aa08dc3270a3104661ea868a81e30c743a140ef8a221fa2072c44108720792071c0e3120e05ec46e40e382fa05e446d406980d2053a06fc31f06421e1a012c11d004903761d983b9088902ee1f780ba81b300dc046807a817f01ac02140af825a010a01dc03b008502b63c983210f1502a604a820304121b2204ac207041a0804351408584760af203ec2c3043a0edc00b828e80e71954100866680e319cc190867880c70d0c2394035906e1be2006c159006a018c0068159006a018c415403582b205940b3815b106900360af882680171c6c00580350019016e21f843b117d0166163838080af0b2418e82ea808b098419240398b56169414d85b2801b00342b383d70bad003627e800b8c2e002c0388011001a000c007803900e61aec147403980e2004400580390512115c4b2403988ae2162019c05500a605fa017c43d08820eea005c0330c2e130404a800b0ab2081c2a9400b8072066404a800b00aa003c028802f010a011402c894506ad0116042805500a20f241e68357010a016c038806d05b20de419f85c307e2171a017c05500a20d5404a800b00da01c4032806f09920584054822d00aa014c028802f118223ac474834b0b5616e410a8594805f0254005806d00e2019403784c902c202a42798051045a143c0178055009e011402b88c9118e220445288c5057201f4180818b0932226a02bc4f3012a01bc036822d02c2002c03880650992015402b88ff115e23f41a583010b821aec2e740a980de01b4116805300a223b44808057119500e6005806d00e2019403784c9012a015400680510aca139423a84590a56016c01c837b083a02a40b088f7115a23d446188f311f60ea41d540a980da01c41bd806f045a)))) (q (q (ReplayFast.packedGroup 6 0x1f6280822a80831194005814d023e0ef201bc111001a0cec05f800b00fe010405a80890c4a0a4c3d9825b02960ec401b404181a2044400680bf00fe103c208833b001600ec0208297053209fc03e808904c6022c06186f6811309fc03e864b0886068c03b407f82220034068807f029a019c03f833b08ca002c016c429005a010e08f83ba805b052c0a6827f05020ecc04680430112036401b813f04c600b203fc46500160ef40ee843f03da068c058807e806f00dc03d408588ca05da02dc40f0155003600680d10222016c0058093029a026c08080cb081a103c04240cb81a2024c0a6842907ea258a04dc093029a00341ad80d10222016c005851501360ff420780850196034c091846f093a14a43f180ee81970d0410a409b81a2024c0a681030222024c006800b01a2016c28a814d010a019e21480670921024e00680d10222016c00580e30126040404d840d01571044042409b81260344088804781c6002c02384288127034408880e3001a016c005851501ca104407f808581360de2035c0250529003606885010222016c091809309a611bc28f84e903a200342ce8099015602141648127035203d4182400d801a053406880cb00d6103c28340cb801a05340058078810b048c05580cb010a049e1b0862c8197032c31640ab8be2049a042c46f0a3e13a429084e30b3a015c164895b059a0c0c18280ab09620212095c27f05c60372049c4d301a5003606881110a02134c006821301a2024c21483fd02560262049c861032a1242006c11108ca002c006803f0126031e06381e4801b03440068133084e0772099c46502660792006c00d01a1024e049827f00ed05561e380a90d32114c24e414f88ca032414b827f08ca07b41d780b105c5039623283bd03ba0394099c0c303d904ae068811100b60b6c069c0d302560f5429187da82571a1c18f8688801b0fd40064119840e07fc367400d827e003404a892c81a71f8418e83210231016e2328283016e034c187815105b203dc02d80ff09b904a63a8805e81f70b7c170828b01f60d52091c4490245049e33883d50f1d048e22687e507aa1a3208fc395087e0e4c04682f2814f029c0ac411d805a01fa088c1b903fe25e2081c06b0a0d03de21f8309077503ce0c8811d0256145a038c4690d720f5403840e788920d7c3d040e3881e0a041df40d7878a0b142a140d181a211a40d983d507a205a2069c0b700160544141843f061e16141b7836b029a00ec02081b081a303443bb872e81a30f5c2348665040206ca041c2230105033e23283bd0b0a0a0420c40cb86c20c7c24e40bf8506066205dc255084502ce1918172815f0fd400d40a7823e0d7c1b387aa81471414378405d80ba140a041c46103de020a04dc111007502461b8848e80bb042429e4007800e0172047c007039d00ae003802a811b001c053408b800e058a041c00702c9020600380b280ff001c261407b800e21f203cc007020501de00387de80d3001c16b4047800e023a021c007035900f600381ae8077001c03d4019800e006201bc00705a900c611e8420804f10c40a0402384aa05fc215842d05d20e72010c6a10de5006e00d820304021a5200dc6a5041a1b2a003c021000e006a010c109099d006e2a28540800f0814107857e800b07f4210400381a2001c0028287076e00dc214808d0326010c0018485076e10a401d850101a6062c188400585120b0400280d307090016144806b076e001c214807900360344003828900f201ac03b82c1000a0edc2148043004600ec357816f07ea009c01d81d1004a0edc3d2802101a613b417c831b0952007609980f2800b0edc2148043000a00ec3578021004a22c401387a5003a039c0da831b068e0abc48f888f1252249c0b088de803b10a400dc1090921001e01280270f4a0084003814d008e023420481bb008607c40018023007a034c0ba80d1006e006c08281aa80370ee41db8027057e0b0414381f1018208d4089810903ce048404d82f50a1e007418d80310035011e003814d03a2008406883b7004a009c3d2803700d2078404580cb01a603f40218479000600f403d82b1058224bc48a8891113e24a4459807f1256061c023809101ee0bf4257407f80fe2234041888880ff01fc040891280d3001c0a680d1006e022c0698043000601a41438447062101a601280270f4a03440698479007a001c06083b903ce0edc1d98021116201a405d812880d30abc0c083e703f5006e00d893e800f034401d8069047206740a780070116010a034c03b014600840128123004e1e940688289015e00f40718181017e01a4011891501a6227c490851b12520b9c0d286aa817f009401387a501a2028c14480af007a0edc01d8021024606041d983b9024e0b6415181d9055e07ea057c33308f1028e03c806b015d00f601e867d0b021f2a01ec7d30b020f4c33f4033857e05744584027804e0a441208033008601ac06780d7042e0a22019c291004e09040e280330fb200f403c815502be032c08d40338522071401d8027004a00dc05f82410ada0ee41db828905a20c9c10b80a3024e00641218053009e002c019818101c6166c2bc42178a3215b20e2c0270522010c1208291004e00dc032806b0fbe00f4144814b076607120c7c3cf042d006e44b89431266228c49d8081031e006a0e2c1c50499) (ReplayFast.packedGroup 6 0x134050872e80af14144b38084809b113c23685210a0a1cc42594033808200cc0ad80670b3a113c00380ba8083042c010403380420004059824f12ce001c3568066804300842ff8021006600044b3869706421a62010c05702ea00cc000800702b60084105820703fe01fc190859d00820fe430a4041889e11b429081430a0a14fc1cc838908461bc4026825704a20102010c0570042019e1fc80688043015c019807d0642167418c8007089e11b429080670846093c45a802080cf0804371402182b6094428286f1003e05d403a814309de181c2c186eb0536008416780db069d015e019800112ce015c10381ff0d9e0c8436a4057806600044b3800707f2113c056846d071214842828057064205043c140578dce129c337404d864e113c45a824f040e108c36c40418c220a6c0e3802080670004003846903ee017419889288043013439983e5031a0a82000c02507f2008400380330082081c0008715063a1c32000c44f0712253c211801f08da14840a1804d0002042c023c0470e120c7c3854001889e11b429084e30a3e082c2ce853f0002183a020c04100190006164825300ae000421b40418066113c0108007040e07fc01283fb00ed00ce0108079008200cc18c844f000e11b429084ef014a0be4127842300ba081c035806700b501e6043807b0042042c03c408780f60ce42278021000e1bb412782f9014a17c203dc021000e01ec04387230e2a19ec227846d0a4213bc033805c810f081c010407b8be2113c3768073849e245c02e4041821617c2019c207041601fc18f860e804301ec085802107f20092010c087008200cc003800d089e11ac29084e30a0a1bc403981cd04021d1c235852109c6008402b87808083113c003808b0ef6220c48b824f03b6141427784c50081022e227800708d6148427780a5011222a417c824f0dda0174020c25f00821e143c9878f04661e42044c33b00b9021e1fd8024810b02cc12784c500f101fe105861280fb224c31f407b8c46179203cc2070db101de36780210d9901d610785f680e71ba437280f10dcd01c60c2842080d31904377402f871600ba016c46301ed008e19080228027028c2894007800e0fe40344007802600b41eb800680d71c54103878e80d3004c068406784be076c38082330e3d018603087530de901860ff852e80b71e4c1038722801b00343a682010ddd007600e85fb04061812023c321063a1c4a021c5f3040a193201fc20f040218ba009c3f5002500d63ee83210fd5004e1f8802d07aa004c36b82030d35009604a80a90e521a4a00ec211040a1a4200dc33b1169001e003869f04061b72009c201041a1a9a001c00b0006020c00e8013003607fc32683d70db9006e32783d70de9004e1038106800f083409e400380260f5c003801d00060fe400d869f0226248a00dc00307f2004c0038113003a0f5c18a40138036000a003c01d000e004c012402986760bc2012c01d000e00641e5807280370fe4016401982d21962009c3d7031d001e00e80030036001c130802506760a62003c01d0006006c005801304ca09741fb838b08ca001c148849f07f2052c00c807b03d6027401440078016000c00d801304ca097403b801d006a0e8c232849f07160ef41d782810086002c1f5860903420384003814e806b000c1fc814b0006006c009826504ba002c00c838b003a119403d809d012e0fdc014c029005a0f5c0a4401380360074001802505320c64009402587160e941f58465001600fc012849f077a0a0413f81a100ee031a009c00307160fe41f5801d0036010c1fb846505320a54140824900260ef406783fd00ea06840cb83790192110c1a8803503de055201ac0350059004e00d829901aa006c14a800307160fe41d2800b002600740218047025603741f5814d05020a641fb807904f603ea023c00307f2002c00d8295029a0a0400e81df00f2011c2ff4043871611940058283093e052c02d80690086067c05c405b80d60e9200dc00307f2006a023c239021e06ea021c38d05b901061308916807b1ba40ff86d0806f1d7c18f87608067037c3c6831d0f1100be1c7819a803b0fc4001401588c2089c048400d83fe081c36b4003800603441fa802d07aa0f3c358872a800703440068003043e088400e840f046a10a2001c00d022603440068015000607bc0058239020a00f2001c00d01a20fd4232813f021207bc0f984690016103c04283f3010e00bc0ac807104ce00cc00183bb0ee602f401b400385820a1400180f2806f1dcc05880c1023900ce23280c5068e1dcc01b402f88ca0a041dd88550ee50056006810501a200342328015043e00742078041015d0076005810f0075005600681ef01a211940058239007a103c042814b002a02f404681e7050a00ba00ac4650016003406881ef047200f42078041036e0fd408483f300c20fa40b881f303a2046c021811f05e60eec0198015115215d200ac01501d2029c00e8573113a1f1200ec13f003a225445080eb11a5010e23280c503ce00bc0c48124802b14d400a83528083002c19d8281008500de2078287077500b60168201041a1922016c64d0406191a006c00d0222034400580bf006e0104080802d081a016a016c00b02020cec232802d008d010601b80fd01a2044400680370082104403e404186760104033833b0082)) (q (ReplayFast.packedGroup 6 0x3e009801e8017042c00a4009802e0092003c00f00861134004800308e2001c005844b0e2e0cd401e400f8016000c2388009000e010c226800f066a0122007c0090086112c22680188017002400186690086113438e820d0d7a11c41f780068013003c005801b0012000c33480bf0041003e005801b0012000c021844b0cd2003c360400b8056000c2388319001500ae00d800900d1006e00184710056006c017803f06421f32017c2010f9a0c8401b402b8056000c238831906d900ae001802b003707bc089800308e20c64021844b0cd211a40058539003600d2015c6690131008600786b4803f1b940ff86cc8027080410387448023005c000c00107de0092007c0170151002e0f7801e80130fbc0bc896707f6001401082d1016e00440a884670012002c007801303de1912008c3fb0016091c0df808e801f003c222400b801210cc02280b7064e00ba004c1c9011e0fec004802b0afa0fbc0e08235046e002a004c73f07f20fd408981cb08ce0b4400480108017002c02a805300a204bc01c8924803308043b34007800e044c003810b0bf1001e00c8007021218b418f8134800f001c05285f8800f009400383f9008d001e003803d009308041038748800f0c6418f844d007e081c3ca82f9049e001a023c05b063e01aa021c00308d90106100803e806700fc1008032807f00fc3aa40338daa00cc01fc1090c5900ee36a8017006500de36a8033840e1d2a018c1f5005b054c23a4007800e108a004c537001100ae2d4806c8003005c000402984aa0f4c0be402784121b7c1078636803f02dc2a1822312d6078c090821d0625006e05b828302a20c3c16c81210b3e00b2004c009005500660198046802f042400a4009802e002200ac04f07f6001600285f8802702040cc4005800e0424002801b002600642a980828027001400d8543003e009c00a8029026e0ff41008387041e18b40a486310c4e104c0a380130bd900a6002801f0036150c00a83fd044600a4316803108e205ac0de831900ba04ec0f78083016e1634090874e8063149c0bd807a8053163c0414015804e001400d854307fa035c00f804f002a04b4014813704020e1c10786310a8e00dc01d40298052113409d402988da14842938149028601ec24d83ef056a017a013c0050036007401f858b0105006e013801b00ca013c018801b026e113c025401b8086007c08980310082017c1c4844f08da108c4a785210a4e147c026824f0c5a052409c813109de01ec24d84cb0c1a051c0e98251080a100c0d3815700ba00a410981d703aa10d40e18049069e006c3694029800a007c089803108da01ec020805f00ba149c24d81490c5a051c1fe804d0c1a108c127848d087600a2026c07f00f5012e23685210a0a1bc41f785ec80871b0c102860280830fbc027403b822a00ea018c01d007e1802013c0190085007e1fa804e8033083c02b400580de007c00283d107aa0fd400c4005803a01bc00f800507ea059c1eb8776803f042400f8005041e080431c401f800a01bc0ba8231003a19a42908505003e01f4020808b009a019c02580310cd2149c24d85210a0a009c163879f0a66080409b83a1028a093c04f82f90a6a0c64073876a809719a4290850500320164013804a80cf19a4290850500ce0804331863d0edd01363bb804d0cd2149c24d820100f1016633485210a0a080400c8759026e060c1d0404d84021d6a020c10d003d009e33485210892009c1008041094e1d8a00fc6690a5213e42908505000a0074089807d003e00fc10782010c5a05242fa8627026e0e840a2824f013e016418f804d0c5500c6018804b840204dc378875c806319a428f89470a4e126c22486850d06157c2ae88d101da10bc2008070804f1414013401f807e007c100820f0c4d007e33485210a0a083c10081490c5217d42d6825500e9001608480050c3e08143704005800e01dc03781750cd2148429385050286126c025807d010e022c02f84c50de2007c04282e5000a1bfc382842f08020d7c0188732800b19a42908505098a093c0a183890a4e126c00289170df9021633485210a0a1bc428f89470a4e126c0a18449010a19442c486ff0e0a04c41b1842f022e100446880ed01f210840fc87a681170fbc037408780de01dc086804a80fb0fd4037404b8cd2147c4a38527093614840a18505089205d408983ef00be1bc41fa807d0ca2162430586ff0e0a04c4102842f022e03b41b1804a80fb141402f84c5071201f2025c365034e012a042c731010a1e7c38540858e4e008c388407f804618b203ec14302920016200800480f7182c10286cc80ef042403b40798eda1e7c3ba4077803a1802013c255004d01d621882ec80df0424027406992ce17fa00ec3f9004a042400e406784021dc2019c2010065007600e8201041a083c1fc85fc803b0fe400e4065841e08043104057840217d2027c1e900390046029804f00ca01bc0b6400f801e00441cb404d864e146a020c6610cc605fc32f4037844a1052019c037063a0c843b24001800200cc36282010e8100ce10381ff0d8500060008128804f009c176400180020092010c32702e500061fd8001008217fa000c3f9000e00040108033089e11b4290805707ea0cb41b68119040e113c236851f128e013438380a10e090136227846d0a3e251c29085050e62) (q (ReplayFast.packedGroup 3 0x2400383ef001e002c001800100520b1c019400d803a0032003c015000e0042009c0890025006e1fa80168027006c009400781aa001a00dc0cd000d004e179801305f1000e0018128801f000c007400180c60002006c003001900660018060802f000c012401580060262009c2ef000100462a580008017054c000400980061972003c02d000100163e680038062000600181090002120a001c0270003007400b800d0016001400b800100120fbc02f800907de1d42000c011000e14842828003000201cc262400b87f60022000c0170002002c1fc80088017002400b800b07f6004c020803a8027003400187cd0046) (ReplayFast.packedGroup 0 0xd8019002e0fec009800d000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13323 : (runProg 6 (evenMask 217) (s13323,get4 s13323 0) p13323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h76 h80 h84 h90 h93 h104 h116 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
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
  have good : Claims4 f s13323 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z6748,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u62 (R u30 Z1507 30) 62),Z2827,Z4931⟩,⟨⟨(R u7 Z338 7),Z6919,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1797,(R (R Z3232 u61 61) u64 64),(R (R Z5137 u36 36) u84 84)⟩,⟨⟨(R u71 Z751 71),Z7602,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2207,Z3762,(R Z5367 u90 90)⟩,⟨(R Z1123 u94 94),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z4260 u90 90) u93 93),Z5599⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6773,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1585,(R (R Z2899 u54 54) u64 64),(R Z4952 u93 93)⟩,⟨⟨(R Z461 u12 12),Z7167,(R Z461 u12 12),(R Z461 u12 12)⟩,Z1920,Z3382,(R Z5207 u90 90)⟩,⟨⟨(R u65 Z847 65),(R (R Z7746 u28 28) u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2254,Z3859,(R Z5393 u90 90)⟩,⟨(R u71 Z1175 71),(R (R Z2586 u54 54) u58 58),(R Z4372 u93 93),(R Z5665 u36 36)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6814,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u65 Z1689 65),(R u121 Z2962 121),Z4985⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z7320,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,(R u71 Z2021 71),Z3521,Z5306⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7847 u104 104),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u76 Z2286 76),(R Z4058 u90 90),(R Z5418 u93 93)⟩,⟨(R u57 Z1239 57),(R Z2663 u116 116),(R Z4484 u36 36),(R Z5686 u36 36)⟩⟩,⟨⟨⟨Z297,(R (R Z6846 u28 28) u116 116),Z297,Z297⟩,Z1752,(R u121 Z3057 121),(R (R Z5105 u84 84) u93 93)⟩,⟨⟨Z621,(R (R Z7529 u28 28) u116 116),Z621,Z621⟩,(R u121 Z2128 121),Z3707,(R (R Z5339 u90 90) u93 93)⟩,⟨Z980,Z2407,(R Z4156 u84 84),(R Z5544 u93 93)⟩,⟨Z1384,(R (R Z2740 u54 54) u61 61),Z4704,Z5796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6756,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u62 (R u30 Z1515 30) 62),Z2833,(R (R Z4940 u36 36) u90 90)⟩,⟨⟨(R u71 Z363 71),(R Z6982 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1813,Z3257,(R Z5150 u84 84)⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z7643 u28 28),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,Z2226,Z3803,(R Z5373 u90 90)⟩,⟨(R u7 Z1141 7),(R u57 Z2512 57),(R Z4269 u90 90),Z5610⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6794,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1600 u93 93),(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z4969 u93 93)⟩,⟨⟨Z493,Z7185,Z493,Z493⟩,Z1928,Z3388,(R Z5232 u93 93)⟩,⟨⟨(R u65 Z854 65),(R (R Z7764 u28 28) u116 116),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2273,Z3863,(R Z5401 u90 90)⟩,⟨Z1203,Z2619,(R Z4388 u93 93),(R Z5672 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6819 u28 28),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u65 Z1698 65),(R u57 Z3019 57),(R (R Z5059 u84 84) u93 93)⟩,⟨⟨(R u76 Z582 76),Z7326,(R u76 Z582 76),(R u76 Z582 76)⟩,(R u57 Z2086 57),Z3570,(R (R Z5327 u90 90) u93 93)⟩,⟨Z943,Z2295,Z4080,(R Z5512 u93 93)⟩,⟨(R u121 Z1276 121),Z2670,(R Z4508 u36 36),(R Z5692 u36 36)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6850,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1760,Z3071,(R (R Z5111 u84 84) u93 93)⟩,⟨⟨(R Z649 u93 93),Z7569,(R Z649 u93 93),(R Z649 u93 93)⟩,(R (R Z2157 u46 46) u58 58),Z3716,(R Z5343 u90 90)⟩,⟨Z989,Z2427,(R Z4172 u84 84),(R Z5557 u93 93)⟩,⟨Z1391,(R u126 (R u118 Z2800 118) 126),Z4720,Z5842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6761,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u62 (R u30 Z1520 30) 62),Z2858,(R Z4944 u90 90)⟩,⟨⟨(R u1 Z389 1),(R (R Z6999 u28 28) u116 116),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1848,Z3319,(R (R Z5194 u90 90) u93 93)⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z7686,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,Z2238,Z3826,(R Z5379 u90 90)⟩,⟨(R u71 Z1158 71),(R u121 Z2544 121),(R Z4308 u90 90),Z5626⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6804 u116 116),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1606,(R u57 Z2945 57),(R Z4974 u93 93)⟩,⟨⟨(R u76 Z522 76),(R Z7251 u28 28),(R u76 Z522 76),(R u76 Z522 76)⟩,Z1977,Z3427,Z5246⟩,⟨⟨Z868,Z7772,Z868,Z868⟩,(R u76 Z2277 76),Z3875,(R Z5406 u90 90)⟩,⟨Z1222,Z2652,(R Z4404 u93 93),(R Z5677 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6823,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1718,(R u57 Z3030 57),(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z7367,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,(R u121 Z2112 121),Z3620,(R (R Z5331 u90 90) u93 93)⟩,⟨(R Z966 u84 84),(R (R Z2342 u110 110) u125 125),(R Z4124 u84 84),(R Z5517 u93 93)⟩,⟨Z1341,Z2677,Z4616,(R Z5703 u36 36)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z6863,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1764,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z5118 u84 84)⟩,⟨⟨(R u7 Z719 7),(R Z7586 u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z2183 u110 110) u122 122),Z3737,(R Z5347 u90 90)⟩,⟨(R Z1073 u93 93),Z2437,(R Z4188 u84 84),(R Z5569 u93 93)⟩,⟨Z1427,(R u126 (R u118 Z2809 118) 126),(R Z4904 u84 84),Z6715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6769 u28 28),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1560,Z2875,(R Z4948 u90 90)⟩,⟨⟨(R u65 Z422 65),(R Z7051 u116 116),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1870 u104 104) u116 116),Z3328,(R Z5201 u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z7738 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2242,Z3833,(R Z5386 u90 90)⟩,⟨(R u71 Z1167 71),Z2560,Z4356,(R Z5655 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6809,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1654 u94 94) u128 128),(R u121 Z2955 121),(R Z4978 u93 93)⟩,⟨⟨Z535,(R Z7281 u116 116),Z535,Z535⟩,(R u7 Z1992 7),Z3447,Z5274⟩,⟨⟨Z880,Z7822,Z880,Z880⟩,(R u76 Z2281 76),Z3883,(R Z5412 u90 90)⟩,⟨(R Z1229 u84 84),Z2659,Z4440,(R Z5681 u36 36)⟩⟩,⟨⟨⟨Z267,(R Z6837 u116 116),Z267,Z267⟩,(R Z1734 u36 36),(R u121 Z3047 121),(R (R Z5085 u84 84) u90 90)⟩,⟨⟨(R u76 Z596 76),Z7508,(R u76 Z596 76),(R u76 Z596 76)⟩,(R u121 Z2121 121),Z3647,(R (R Z5335 u90 90) u93 93)⟩,⟨Z973,(R Z2347 u125 125),(R Z4140 u84 84),(R (R Z5529 u36 36) u93 93)⟩,⟨(R Z1366 u28 28),Z2719,Z4688,Z5755⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6878,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1790 u36 36),(R (R Z3121 u116 116) u122 122),(R (R Z5131 u36 36) u84 84)⟩,⟨⟨(R u7 Z725 7),(R (R Z7595 u28 28) u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z2188 u110 110) u122 122),Z3754,(R Z5351 u90 90)⟩,⟨Z1079,Z2452,Z4240,(R Z5578 u93 93)⟩,⟨(R u30 Z1449 30),(R u126 (R u118 Z2816 118) 126),(R Z4915 u84 84),Z6724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6751,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u62 (R u30 Z1509 30) 62),Z2828,(R Z4937 u90 90)⟩,⟨⟨(R u7 Z344 7),Z6923,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1799,(R (R Z3233 u61 61) u64 64),(R Z5144 u84 84)⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z7612,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,Z2210,Z3763,(R Z5369 u90 90)⟩,⟨(R u7 Z1132 7),(R u80 Z2487 80),(R Z4261 u90 90),Z5601⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6774 u104 104),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1586,(R (R Z2900 u54 54) u64 64),(R Z4966 u93 93)⟩,⟨⟨(R u76 Z470 76),(R Z7168 u116 116),(R u76 Z470 76),(R u76 Z470 76)⟩,Z1923,Z3384,(R Z5222 u93 93)⟩,⟨⟨(R u65 Z849 65),(R Z7756 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2269,Z3860,(R Z5397 u90 90)⟩,⟨Z1182,(R u118 Z2605 118),(R (R Z4376 u36 36) u93 93),(R Z5666 u36 36)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z6815,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u65 Z1692 65),(R u121 Z2963 121),Z4987⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z7322 u28 28),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,(R u71 Z2022 71),Z3524,(R (R Z5313 u90 90) u93 93)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7851 u116 116),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u76 Z2287 76),(R Z4060 u90 90),(R (R Z5509 u36 36) u93 93)⟩,⟨(R u57 Z1248 57),(R Z2664 u116 116),(R Z4492 u36 36),(R Z5687 u36 36)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z6847 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1753,(R u121 Z3058 121),(R (R Z5108 u84 84) u93 93)⟩,⟨⟨Z625,Z7535,Z625,Z625⟩,Z2131,Z3708,(R (R Z5340 u36 36) u90 90)⟩,⟨Z982,Z2409,(R Z4160 u84 84),(R Z5547 u93 93)⟩,⟨Z1388,(R (R Z2741 u54 54) u61 61),Z4708,Z5800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6757,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u62 (R u30 Z1516 30) 62),Z2851,(R Z4941 u90 90)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z6990 u116 116),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,Z1814,(R (R Z3258 u125 125) u128 128),(R Z5158 u84 84)⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z7649 u28 28),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,Z2228,Z3806,(R Z5375 u90 90)⟩,⟨(R u7 Z1143 7),(R u121 Z2535 121),(R Z4292 u90 90),Z5611⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6795,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1603 u93 93),(R u57 Z2939 57),(R Z4970 u93 93)⟩,⟨⟨(R Z514 u12 12),(R Z7186 u116 116),(R Z514 u12 12),(R Z514 u12 12)⟩,Z1931,Z3390,Z5237⟩,⟨⟨(R u65 Z856 65),(R (R Z7766 u28 28) u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2274,Z3864,(R Z5403 u90 90)⟩,⟨Z1210,Z2620,(R Z4392 u93 93),(R Z5673 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6820,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u65 Z1700 65),(R u57 Z3020 57),(R Z5063 u84 84)⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z7329,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,(R u57 Z2095 57),Z3572,(R (R (R Z5328 u36 36) u90 90) u93 93)⟩,⟨Z958,Z2310,Z4100,(R Z5514 u93 93)⟩,⟨(R u121 Z1277 121),Z2671,Z4536,(R Z5695 u36 36)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6852,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1761,(R (R Z3092 u58 58) u64 64),(R (R Z5112 u84 84) u93 93)⟩,⟨⟨Z657,Z7572,Z657,Z657⟩,(R (R Z2159 u46 46) u58 58),Z3718,(R Z5344 u90 90)⟩,⟨Z1044,Z2432,(R Z4176 u84 84),(R Z5562 u93 93)⟩,⟨Z1392,(R u126 (R u118 Z2803 118) 126),Z4724,Z5846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6765,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1553,Z2862,(R Z4945 u90 90)⟩,⟨⟨(R u1 Z392 1),Z7003,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1865 u104 104) u116 116),Z3321,(R Z5195 u90 90)⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z7692 u28 28) u104 104),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,Z2239,Z3827,(R Z5383 u90 90)⟩,⟨(R u71 Z1161 71),(R u121 Z2547 121),(R Z4316 u93 93),Z5632⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6806,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1637,(R u57 Z2946 57),(R Z4975 u93 93)⟩,⟨⟨(R u76 Z523 76),(R (R Z7255 u28 28) u116 116),(R u76 Z523 76),(R u76 Z523 76)⟩,(R u7 Z1981 7),Z3441,(R Z5249 u36 36)⟩,⟨⟨Z875,(R Z7792 u116 116),Z875,Z875⟩,(R u76 Z2278 76),Z3880,(R Z5407 u90 90)⟩,⟨Z1223,Z2655,(R Z4408 u93 93),(R Z5678 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6826,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1720,(R u57 Z3031 57),(R (R Z5082 u84 84) u90 90)⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z7392,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,(R u121 Z2115 121),Z3635,(R (R Z5332 u90 90) u93 93)⟩,⟨(R Z968 u84 84),(R (R Z2344 u110 110) u125 125),(R (R Z4128 u84 84) u90 90),(R Z5518 u93 93)⟩,⟨Z1358,Z2679,Z4644,(R Z5705 u36 36)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z6866,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1765,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z5128 u36 36) u84 84)⟩,⟨⟨(R u7 Z720 7),(R Z7590 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z2185 u110 110) u122 122),Z3738,(R Z5348 u90 90)⟩,⟨(R Z1075 u93 93),Z2439,(R Z4192 u90 90),(R Z5570 u93 93)⟩,⟨(R u76 Z1430 76),(R u126 (R u118 Z2812 118) 126),(R (R Z4905 u84 84) u90 90),Z6718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6770,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1566,Z2876,(R Z4949 u90 90)⟩,⟨⟨(R u65 Z430 65),Z7091,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1879,Z3335,(R Z5202 u90 90)⟩,⟨⟨(R u1 Z823 1),(R (R Z7739 u28 28) u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2243,Z3835,(R Z5388 u90 90)⟩,⟨(R u71 Z1171 71),Z2576,Z4360,(R Z5656 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6811,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u1 Z1663 1),(R u121 Z2956 121),Z4980⟩,⟨⟨Z545,(R (R Z7285 u104 104) u116 116),Z545,Z545⟩,(R u7 Z1995 7),Z3500,Z5277⟩,⟨⟨Z882,(R Z7838 u116 116),Z882,Z882⟩,(R u76 Z2283 76),Z3885,(R Z5413 u90 90)⟩,⟨(R Z1231 u84 84),(R Z2660 u116 116),Z4448,(R Z5683 u36 36)⟩⟩,⟨⟨⟨Z269,(R Z6841 u28 28),Z269,Z269⟩,Z1740,(R u121 Z3048 121),(R (R Z5086 u84 84) u90 90)⟩,⟨⟨Z606,(R Z7510 u116 116),Z606,Z606⟩,(R u121 Z2123 121),Z3649,(R (R Z5336 u90 90) u93 93)⟩,⟨Z974,Z2401,(R (R Z4144 u36 36) u84 84),(R Z5536 u93 93)⟩,⟨Z1372,Z2731,Z4692,Z5768⟩⟩,⟨⟨⟨(R u71 Z333 71),Z6880,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1791,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z5132 u36 36) u84 84)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z7596 u28 28),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,Z2189,Z3756,(R (R Z5359 u36 36) u90 90)⟩,⟨Z1082,Z2453,Z4248,(R Z5589 u36 36)⟩,⟨(R u30 Z1450 30),(R u126 (R u118 Z2818 118) 126),(R Z4921 u90 90),Z6728⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6752,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u62 (R u30 Z1510 30) 62),Z2829,(R (R Z4938 u90 90) u93 93)⟩,⟨⟨(R u71 Z361 71),(R Z6957 u116 116),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1803,(R (R Z3234 u61 61) u64 64),(R Z5145 u84 84)⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z7622,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,Z2212,Z3776,(R Z5370 u90 90)⟩,⟨(R u7 Z1137 7),(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z4262 u90 90),Z5602⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6776,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1588,(R (R Z2904 u54 54) u64 64),(R (R Z4967 u36 36) u93 93)⟩,⟨⟨(R u76 Z479 76),Z7175,(R u76 Z479 76),(R u76 Z479 76)⟩,Z1924,Z3385,(R (R Z5223 u36 36) u93 93)⟩,⟨⟨(R u65 Z851 65),(R (R Z7757 u28 28) u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2270,Z3861,(R Z5399 u90 90)⟩,⟨Z1200,(R (R Z2610 u116 116) u122 122),(R Z4380 u93 93),(R Z5670 u36 36)⟩⟩,⟨⟨⟨Z194,(R Z6816 u116 116),Z194,Z194⟩,(R u65 Z1694 65),(R (R (R u121 Z2964 121) u122 122) u125 125),Z4989⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z7323,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,(R u71 Z2023 71),Z3545,(R Z5314 u90 90)⟩,⟨Z926,(R u76 Z2288 76),(R Z4066 u93 93),(R Z5510 u93 93)⟩,⟨(R u57 Z1250 57),Z2667,(R Z4496 u36 36),(R Z5689 u36 36)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z6848,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1754,(R u121 Z3059 121),(R (R Z5109 u84 84) u93 93)⟩,⟨⟨(R Z646 u93 93),Z7561,(R Z646 u93 93),(R Z646 u93 93)⟩,Z2136,Z3710,(R Z5341 u90 90)⟩,⟨Z983,Z2411,(R Z4164 u84 84),(R Z5552 u93 93)⟩,⟨Z1389,(R (R Z2744 u54 54) u61 61),Z4712,Z5806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6758,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u62 (R u30 Z1518 30) 62),Z2856,(R Z4942 u90 90)⟩,⟨⟨(R u71 Z366 71),(R (R Z6996 u28 28) u104 104),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1815,(R (R Z3259 u125 125) u128 128),(R Z5164 u84 84)⟩,⟨⟨(R u80 Z800 80),(R (R Z7650 u28 28) u116 116),(R u80 Z800 80),(R u80 Z800 80)⟩,Z2236,Z3821,(R Z5376 u90 90)⟩,⟨(R u7 Z1145 7),(R u121 Z2538 121),(R Z4296 u90 90),Z5618⟩⟩,⟨⟨⟨Z87,Z6797,Z87,Z87⟩,Z1604,(R u57 Z2940 57),(R Z4972 u93 93)⟩,⟨⟨(R Z515 u12 12),(R Z7217 u28 28),(R Z515 u12 12),(R Z515 u12 12)⟩,Z1937,Z3417,Z5240⟩,⟨⟨Z859,(R Z7767 u28 28),Z859,Z859⟩,(R u76 Z2275 76),Z3866,(R Z5404 u90 90)⟩,⟨Z1212,Z2623,(R Z4396 u93 93),(R Z5674 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6821,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u65 Z1703 65),(R u57 Z3021 57),(R (R (R Z5074 u84 84) u90 90) u93 93)⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z7358 u28 28),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,(R u57 Z2099 57),Z3608,(R (R Z5329 u90 90) u93 93)⟩,⟨Z961,(R (R Z2316 u46 46) u61 61),Z4108,(R Z5515 u93 93)⟩,⟨(R u30 Z1305 30),Z2673,Z4548,(R Z5696 u36 36)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z6853,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1762,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5115 u36 36) u84 84)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z7575,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R (R Z2161 u46 46) u58 58),Z3719,(R Z5345 u90 90)⟩,⟨(R Z1070 u93 93),Z2433,(R Z4180 u84 84),(R Z5566 u93 93)⟩,⟨Z1393,(R u126 (R u118 Z2806 118) 126),Z4728,Z5852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6766,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1554,Z2869,(R Z4946 u90 90)⟩,⟨⟨(R u1 Z398 1),Z7031,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1867 u104 104) u116 116),Z3323,(R (R Z5196 u36 36) u90 90)⟩,⟨⟨(R u80 Z804 80),(R (R Z7695 u28 28) u116 116),(R u80 Z804 80),(R u80 Z804 80)⟩,Z2240,Z3829,(R Z5384 u90 90)⟩,⟨(R u71 Z1163 71),(R u121 Z2548 121),Z4340,Z5634⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6807,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u80 Z1640 80),(R u57 Z2947 57),(R Z4976 u93 93)⟩,⟨⟨(R u76 Z525 76),Z7262,(R u76 Z525 76),(R u76 Z525 76)⟩,(R u7 Z1986 7),Z3443,(R Z5257 u36 36)⟩,⟨⟨Z877,Z7812,Z877,Z877⟩,Z2279,Z3881,(R Z5408 u90 90)⟩,⟨Z1224,Z2656,(R Z4416 u93 93),(R Z5679 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6829 u28 28),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1729,(R u121 Z3045 121),(R (R Z5083 u84 84) u90 90)⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z7490,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,(R u121 Z2117 121),Z3644,(R (R Z5333 u90 90) u93 93)⟩,⟨Z969,(R (R Z2345 u110 110) u125 125),(R Z4132 u84 84),(R Z5519 u93 93)⟩,⟨(R Z1362 u28 28),Z2681,Z4668,(R Z5707 u36 36)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6868,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1787 u36 36),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z5129 u36 36) u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z7591 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z2186 u122 122),Z3739,(R Z5349 u90 90)⟩,⟨Z1076,Z2449,(R Z4200 u93 93),(R Z5573 u93 93)⟩,⟨(R u76 Z1439 76),(R u126 (R u118 Z2813 118) 126),(R (R Z4907 u84 84) u93 93),Z6719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z6771,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1579,Z2877,(R Z4950 u90 90)⟩,⟨⟨(R u65 Z431 65),(R Z7133 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1893,Z3341,(R Z5204 u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z7740 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2245,Z3854,(R Z5389 u90 90)⟩,⟨(R u71 Z1172 71),(R (R Z2581 u54 54) u58 58),Z4364,(R Z5657 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6812,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u1 Z1666 1),(R u121 Z2957 121),Z4981⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z7290 u116 116),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,(R u7 Z1996 7),Z3505,Z5284⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7840 u116 116),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u76 Z2284 76),(R Z4052 u84 84),(R Z5414 u90 90)⟩,⟨(R Z1233 u84 84),(R Z2661 u116 116),Z4452,(R Z5684 u36 36)⟩⟩,⟨⟨⟨Z270,(R Z6842 u28 28),Z270,Z270⟩,Z1741,(R u121 Z3055 121),(R (R Z5102 u84 84) u93 93)⟩,⟨⟨Z609,(R Z7520 u116 116),Z609,Z609⟩,(R u121 Z2125 121),Z3651,(R (R Z5337 u90 90) u93 93)⟩,⟨Z976,Z2402,(R Z4145 u84 84),(R Z5538 u93 93)⟩,⟨Z1373,Z2735,Z4696,Z5782⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6901,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1793,Z3211,(R (R Z5135 u36 36) u84 84)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z7598,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,Z2196,Z3759,(R (R Z5360 u36 36) u90 90)⟩,⟨Z1088,(R (R Z2475 u46 46) u64 64),(R Z4256 u90 90),(R Z5591 u36 36)⟩,⟨Z1461,Z2825,(R Z4923 u93 93),Z6735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z6755,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u62 (R u30 Z1513 30) 62),Z2830,(R Z4939 u90 90)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z6980 u116 116),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,Z1808,Z3254,(R Z5148 u84 84)⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z7641 u116 116),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,Z2222,Z3782,(R Z5372 u90 90)⟩,⟨(R u7 Z1139 7),(R u57 Z2509 57),(R Z4264 u90 90),Z5608⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6793,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1598,(R u118 Z2908 118),(R Z4968 u93 93)⟩,⟨⟨(R u76 Z481 76),Z7179,(R u76 Z481 76),(R u76 Z481 76)⟩,Z1925,Z3386,(R Z5229 u93 93)⟩,⟨⟨(R u65 Z853 65),(R (R Z7759 u28 28) u104 104),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u76 Z2272 76),Z3862,(R Z5400 u90 90)⟩,⟨Z1201,Z2613,(R Z4384 u93 93),(R Z5671 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6817,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u65 Z1695 65),Z3018,(R (R Z5057 u84 84) u90 90)⟩,⟨⟨(R u76 Z580 76),Z7325,(R u76 Z580 76),(R u76 Z580 76)⟩,Z2044,Z3564,(R Z5323 u90 90)⟩,⟨Z940,Z2289,(R Z4068 u93 93),(R Z5511 u93 93)⟩,⟨(R u57 Z1251 57),Z2668,(R Z4504 u36 36),(R Z5691 u36 36)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6849,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1759,(R u121 Z3060 121),(R (R Z5110 u84 84) u93 93)⟩,⟨⟨Z647,Z7563,Z647,Z647⟩,Z2151,Z3713,(R Z5342 u90 90)⟩,⟨Z986,Z2413,(R Z4168 u84 84),(R Z5554 u93 93)⟩,⟨Z1390,(R Z2771 u125 125),Z4716,Z5841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6759 u104 104),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u62 (R u30 Z1519 30) 62),Z2857,(R Z4943 u90 90)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z6997 u28 28),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,Z1817,(R (R Z3260 u125 125) u128 128),(R Z5177 u84 84)⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z7685 u116 116),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,Z2237,Z3823,(R Z5378 u90 90)⟩,⟨(R u7 Z1149 7),(R u121 Z2541 121),(R Z4304 u90 90),Z5619⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6799,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1605 u93 93),(R u57 Z2941 57),(R Z4973 u93 93)⟩,⟨⟨Z519,Z7218,Z519,Z519⟩,(R (R Z1972 u104 104) u110 110),Z3425,Z5244⟩,⟨⟨Z864,(R (R Z7768 u28 28) u116 116),Z864,Z864⟩,Z2276,Z3868,(R Z5405 u90 90)⟩,⟨Z1217,Z2651,(R Z4400 u93 93),(R Z5676 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6822,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1712,(R u57 Z3022 57),(R (R Z5075 u84 84) u90 90)⟩,⟨⟨(R u76 Z586 76),(R (R Z7360 u28 28) u116 116),(R u76 Z586 76),(R u76 Z586 76)⟩,(R u57 Z2102 57),Z3611,(R (R Z5330 u90 90) u93 93)⟩,⟨(R Z964 u84 84),(R (R Z2320 u46 46) u61 61),Z4116,(R Z5516 u93 93)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2675,Z4592,(R Z5697 u36 36)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z6855,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1763,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5117 u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z7578 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2164,Z3735,(R Z5346 u90 90)⟩,⟨Z1072,Z2434,(R Z4184 u84 84),(R Z5568 u93 93)⟩,⟨(R u76 Z1426 76),(R u126 (R u118 Z2807 118) 126),Z4732,Z6714⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6767,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1557,Z2874,(R Z4947 u90 90)⟩,⟨⟨(R u65 Z421 65),(R Z7032 u116 116),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1869 u104 104) u116 116),Z3326,(R Z5198 u90 90)⟩,⟨⟨(R u80 Z808 80),(R Z7735 u28 28),(R u80 Z808 80),(R u80 Z808 80)⟩,Z2241,Z3830,(R Z5385 u90 90)⟩,⟨(R u71 Z1165 71),Z2556,Z4352,(R Z5654 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6808 u28 28),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u80 Z1649 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4977 u93 93)⟩,⟨⟨(R u76 Z529 76),(R Z7270 u116 116),(R u76 Z529 76),(R u76 Z529 76)⟩,(R u7 Z1990 7),Z3446,Z5264⟩,⟨⟨Z879,Z7814,Z879,Z879⟩,Z2280,Z3882,(R Z5409 u90 90)⟩,⟨Z1228,Z2658,(R Z4420 u93 93),(R Z5680 u36 36)⟩⟩,⟨⟨⟨Z263,Z6832,Z263,Z263⟩,Z1731,(R u121 Z3046 121),(R (R Z5084 u84 84) u90 90)⟩,⟨⟨(R u76 Z592 76),(R Z7499 u116 116),(R u76 Z592 76),(R u76 Z592 76)⟩,(R u121 Z2119 121),Z3645,(R (R Z5334 u90 90) u93 93)⟩,⟨Z971,(R (R Z2346 u110 110) u125 125),(R (R Z4136 u84 84) u93 93),(R Z5520 u93 93)⟩,⟨(R Z1363 u28 28),Z2684,Z4684,Z5736⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6871,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1788 u36 36),(R (R Z3120 u122 122) u128 128),(R (R Z5130 u36 36) u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z7594 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z2187 u110 110) u122 122),Z3753,(R Z5350 u90 90)⟩,⟨Z1077,Z2451,Z4236,(R Z5574 u93 93)⟩,⟨(R (R Z1442 u84 84) u90 90),(R u126 (R u118 Z2815 118) 126),(R Z4908 u84 84),Z6722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z6772,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1584,Z2878,(R Z4951 u90 90)⟩,⟨⟨Z440,(R (R Z7135 u28 28) u116 116),Z440,Z440⟩,Z1919,Z3372,(R Z5205 u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z7744 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2248,Z3858,(R Z5391 u90 90)⟩,⟨(R u71 Z1174 71),(R (R Z2582 u54 54) u58 58),(R Z4370 u93 93),(R Z5663 u36 36)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z6813 u104 104),(R u76 Z182 76),(R u76 Z182 76)⟩,(R u1 Z1672 1),(R u121 Z2961 121),Z4984⟩,⟨⟨(R u76 Z576 76),Z7316,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u71 Z2016 71),Z3519,Z5298⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z7844 u104 104) u116 116),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2285,(R Z4057 u90 90),(R Z5415 u90 90)⟩,⟨Z1235,(R Z2662 u116 116),(R Z4472 u36 36),(R Z5685 u36 36)⟩⟩,⟨⟨⟨Z296,(R Z6845 u28 28),Z296,Z296⟩,Z1749,(R u121 Z3056 121),(R (R Z5104 u84 84) u93 93)⟩,⟨⟨Z620,(R Z7527 u28 28),Z620,Z620⟩,(R u121 Z2126 121),Z3665,(R (R Z5338 u90 90) u93 93)⟩,⟨Z977,Z2404,(R Z4147 u84 84),(R Z5542 u93 93)⟩,⟨Z1378,Z2738,Z4700,Z5794⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z6915 u116 116),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1794,Z3231,(R (R Z5136 u36 36) u84 84)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z7599,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,Z2198,Z3760,(R Z5366 u90 90)⟩,⟨(R u118 Z1106 118),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z4258 u90 90) u93 93),(R Z5592 u36 36)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z2826,Z4924,Z6745⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13323 ok13323)
