import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s36488 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080976068271767559) (lf 747687703063347236) (lf 57349)) (node (lf 3959873587) (lf 8412616117599299239990) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406084) (lf 1080989263351119972) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986798647) (lf 882780298318921736) (lf 7986798647) (lf 7986798647))) (node (node (lf 46731190509587) (lf 7084387479601361141788) (lf 114354578604074) (lf 46731190509587)) (node (lf 32438948806682) (lf 7822338323837052616762) (lf 32438948806682) (lf 32438948806682)) (node (lf 15101305037) (lf 16845176844) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 882786895388639244) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682645) (lf 8855301941074556616748) (lf 1071965570347909190) (lf 121506840682645)) (node (lf 116561924391109) (lf 1035933475868033088) (lf 116561924391109) (lf 116561924391109)) (node (lf 1099008066820014244) (lf 137999849701414) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3244369) (lf 675621312932266004) (lf 3244369) (lf 3244369))) (node (node (lf 12416589989) (lf 8412616116499787612212) (lf 12416589989) (lf 12416589989)) (node (lf 43985633099844) (lf 9150611993433217990732) (lf 43985633099844) (lf 43985633099844)) (node (lf 69826438324303) (lf 138001460822078) (lf 69826438324303) (lf 69826438324303)) (node (lf 131953475846196) (lf 855771894291628058) (lf 131953475846196) (lf 131953475846196)))) (node (node (node (lf 2483200005) (lf 1053962166686400519) (lf 8781650068370359042084) (lf 2483200005)) (node (lf 1098977826827436180) (lf 8265096208204882935862) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108007568620961942) (lf 1103469878763061256) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1121531563521802424) (lf 747672307753074696) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1252030385236402182) (lf 7822338307344378200092) (lf 972874282441457712) (lf 1252030385236402182)) (node (lf 69823216705583) (lf 8486529196882861523002) (lf 69823216705583) (lf 69823216705583)) (node (lf 15034212570) (lf 1103489670912180246) (lf 15034212570) (lf 15034212570)) (node (lf 3326231) (lf 4966268940) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 9150539918246993887276) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 8412670170690432434248) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720846534) (lf 16845832234) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 11543085063) (lf 792714901499232276) (lf 11543085063) (lf 11543085063))) (node (node (lf 10994520702001000833058) (lf 9150539922645040398388) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 5302214727) (lf 1008922873220038740) (lf 5302214727) (lf 5302214727)) (node (lf 62129454063665) (lf 138003205521482) (lf 62129454063665) (lf 62129454063665)) (node (lf 136351656640566) (lf 118753161723930) (lf 136351656640566) (lf 136351656640566)))) (node (node (node (lf 24740957888517) (lf 131956697071716) (lf 8781541983078813581350) (lf 24740957888517)) (node (lf 105015642841239) (lf 9150593966940080570422) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885001) (lf 137997836697608) (lf 16711885001) (lf 16711885001)) (node (lf 69826975227967) (lf 792708306174345224) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12416360585) (lf 9150620974244193681436) (lf 130854232637514) (lf 12416360585)) (node (lf 4362469408) (lf 8043681241621995257920) (lf 4362469408) (lf 4362469408)) (node (lf 123709890961569) (lf 138001997414426) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260711) (lf 1071947978161569804) (lf 3260711) (lf 3260711))) (node (node (lf 2886000675) (lf 9150620983040286703660) (lf 2886000675) (lf 2886000675)) (node (lf 57730333810761) (lf 8486529204579442917448) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925227) (lf 1130512369932877872) (lf 1925227) (lf 1925227)) (node (lf 128653330300956) (lf 972858889278668820) (lf 128653330300956) (lf 128653330300956))) (node (node (lf 15839109284) (lf 8855473082258443518004) (lf 15839109284) (lf 15839109284)) (node (lf 101553310987325458780586000) (lf 9150593986731289870426) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 675614712372756488) (lf 974947) (lf 974947)) (node (lf 1116994970222804999) (lf 891817184522125338) (lf 1116994970222804999) (lf 1116994970222804999)))) (node (node (node (lf 3288473613) (lf 9150359765465805717532) (lf 12348637226) (lf 3288473613)) (node (lf 12953526453) (lf 7379562422871689527354) (lf 12953526453) (lf 12953526453)) (node (lf 52232909840411) (lf 137999849668620) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 882780300735184904) (lf 3195139) (lf 3195139))) (node (node (lf 32437673615379) (lf 8043600165833586163756) (lf 1071961172301398078) (lf 32437673615379)) (node (lf 5570650179) (lf 9150539929242110165056) (lf 5570650179) (lf 5570650179)) (node (lf 7181459491) (lf 137999447310368) (lf 7181459491) (lf 7181459491)) (node (lf 3277119) (lf 114361557975052) (lf 3277119) (lf 3277119))) (node (node (lf 15369412773) (lf 8633895980591412068404) (lf 15369412773) (lf 15369412773)) (node (lf 972891882211803272) (lf 8412670172889455689804) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15906726061) (lf 138002669437008) (lf 15906726061) (lf 15906726061)) (node (lf 128654404042796) (lf 101165136429078) (lf 128654404042796) (lf 128654404042796))) (node (node (lf 62125695672337) (lf 8855274924974350483510) (lf 62125695672337) (lf 62125695672337)) (node (lf 5704933395) (lf 8855473106447699329120) (lf 5704933395) (lf 5704933395)) (node (lf 2056419) (lf 675614712641273864) (lf 2056419) (lf 2056419)) (node (lf 116561655005256) (lf 87965896622112) (lf 116561655005256) (lf 116561655005256))))) (node (node (node (node (lf 548871) (lf 119860995244116) (lf 90164919877668) (lf 548871)) (node (lf 12550840499) (lf 9150485880549023481910) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834291348) (lf 1053968765098475622) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023655) (lf 972852292208508936) (lf 2023655) (lf 2023655))) (node (node (lf 46732801187861) (lf 8633913981795782049820) (lf 114356189265962) (lf 46732801187861)) (node (lf 1564735) (lf 9150503897146556252218) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 1130500273425743892) (lf 14832738461) (lf 14832738461)) (node (lf 3211535) (lf 81370839941132) (lf 3211535) (lf 3211535))) (node (node (lf 14765236372) (lf 8265042159511796252716) (lf 972886378143219782) (lf 14765236372)) (node (lf 1630279) (lf 1080969472141819968) (lf 1630279) (lf 1630279)) (node (lf 61029942616103) (lf 1103489671985922086) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277145) (lf 855765297221812244) (lf 3277145) (lf 3277145))) (node (node (lf 101166882275492) (lf 900818889976905780) (lf 101166882275492) (lf 101166882275492)) (node (lf 121510062301381) (lf 9150639015030982262860) (lf 121510062301381) (lf 121510062301381)) (node (lf 110620845065368920025317422) (lf 1103496271069052996) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 12080627764) (lf 101166075904026) (lf 12080627764) (lf 12080627764)))) (node (node (node (lf 188423) (lf 136354072559706) (lf 1071947978161602598) (lf 188423)) (node (lf 34638307680279) (lf 8855392018564662329398) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769429) (lf 1130494775062216712) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056379) (lf 8191102041038283653128) (lf 2056379) (lf 2056379))) (node (node (lf 10134659209) (lf 8412670146501176623132) (lf 882809992917844030) (lf 10134659209)) (node (lf 96114251522628260181950494) (lf 1026922978078392378) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332689952801) (lf 1130525562327777302) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277083) (lf 792721498568917004) (lf 3277083) (lf 3277083))) (node (node (lf 10625612834976808796176) (lf 9150566939844758159404) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933703852103) (lf 9150539933640156676168) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108016365720617126) (lf 16844931114) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 94568469331996) (lf 8781442893991406600212) (lf 94568469331996) (lf 94568469331996))) (node (node (lf 1417261) (lf 8855419039062914973748) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 1026937271729553492) (lf 7449731143) (lf 7449731143)) (node (lf 62129386946608) (lf 138004682096714) (lf 62129386946608) (lf 62129386946608)) (node (lf 109963645616186) (lf 855780690384781338) (lf 109963645616186) (lf 109963645616186)))) (node (node (node (lf 9887652997286160605188) (lf 131956831289446) (lf 1071947978161864742) (lf 9887652997286160605188)) (node (lf 9076653869361651925142) (lf 8855464076158700388406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930389) (lf 1130525561388253192) (lf 136904298930389) (lf 136904298930389)) (node (lf 69826908110910) (lf 972878683709308936) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 14563942537) (lf 1053928083168247836) (lf 1071978769453793374) (lf 14563942537)) (node (lf 141300197744801) (lf 9150485886046581620800) (lf 141300197744801) (lf 141300197744801)) (node (lf 9445746397716005191888) (lf 16442523674) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3195179) (lf 107756703268876) (lf 3195179) (lf 3195179))) (node (node (lf 6644129827) (lf 1053936879261270060) (lf 6644129827) (lf 6644129827)) (node (lf 114912455614661) (lf 1026930674659786824) (lf 114912455614661) (lf 114912455614661)) (node (lf 58830516477995) (lf 1103503966308384816) (lf 58830516477995) (lf 58830516477995)) (node (lf 98967589650476) (lf 720658405899059222) (lf 98967589650476) (lf 98967589650476))) (node (node (lf 4228259887) (lf 1053941277307781172) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556937) (lf 8634112174264247173210) (lf 123709085556937) (lf 123709085556937)) (node (lf 811059) (lf 747672307484426248) (lf 811059) (lf 811059)) (node (lf 112163071557696) (lf 1071961172301299738) (lf 112163071557696) (lf 112163071557696)))) (node (node (node (lf 5435957257) (lf 8412526031313100505116) (lf 130854232637482) (lf 5435957257)) (node (lf 16711622837) (lf 8412580091001303466042) (lf 16711622837) (lf 16711622837)) (node (lf 51683154018330) (lf 138000520839180) (lf 51683154018330) (lf 51683154018330)) (node (lf 3260675) (lf 7969885227341442498568) (lf 3260675) (lf 3260675))) (node (node (lf 10404368998033204142098) (lf 9150404810258172526636) (lf 8781650082664010203198) (lf 10404368998033204142098)) (node (lf 42336097181763) (lf 981890280339488832) (lf 42336097181763) (lf 42336097181763)) (node (lf 128658297356515) (lf 1130534359092019232) (lf 128658297356515) (lf 128658297356515)) (node (lf 3211591) (lf 104458571202572) (lf 3211591) (lf 3211591))) (node (node (lf 10846928735012479320070) (lf 9150422829054728552500) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979623499) (lf 9150539935839179931724) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676941) (lf 134706147819630) (lf 15906676941) (lf 15906676941)) (node (lf 11543756844) (lf 7010555464011580047382) (lf 11543756844) (lf 11543756844))) (node (node (lf 91882494649641645491191824) (lf 7822284278442500816950) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1794259) (lf 1053965466563592288) (lf 1794259) (lf 1794259)) (node (lf 1859763) (lf 7010438362724686807048) (lf 1859763) (lf 1859763)) (node (lf 126457259802696) (lf 882806692772347936) (lf 126457259802696) (lf 126457259802696))))) (node (node (node (node (lf 9518817198302440767492) (lf 128657088397396) (lf 792723699337134116) (lf 9518817198302440767492)) (node (lf 3557179428) (lf 8265060179407863906358) (lf 3557179428) (lf 3557179428)) (node (lf 16577667271) (lf 9150666053121420951658) (lf 16577667271) (lf 16577667271)) (node (lf 66528440295513) (lf 720650712136286216) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12147990677) (lf 8633941003393546321948) (lf 101166881767472) (lf 12147990677)) (node (lf 69823350956091) (lf 9150539925943575281722) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701915) (lf 137998642249748) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326223) (lf 82468338319372) (lf 3326223) (lf 3326223))) (node (node (lf 4228128799) (lf 8265060173910305767468) (lf 114356189265994) (lf 4228128799)) (node (lf 56630151012419) (lf 8265060189303468556360) (lf 56630151012419) (lf 56630151012419)) (node (lf 65428391780423) (lf 1130522264866586662) (lf 65428391780423) (lf 65428391780423)) (node (lf 3211631) (lf 720657307058569236) (lf 3211631) (lf 3211631))) (node (node (lf 101166882259080) (lf 8855355988668131672116) (lf 101166882259080) (lf 101166882259080)) (node (lf 129756332400836) (lf 8265123246295321624660) (lf 129756332400836) (lf 129756332400836)) (node (lf 131957436268774) (lf 138001997447238) (lf 131957436268774) (lf 131957436268774)) (node (lf 112162400469046) (lf 855775192826560538) (lf 112162400469046) (lf 112162400469046)))) (node (node (node (lf 1188959098322862084) (lf 128657893703776) (lf 855785095410728998) (lf 1188959098322862084)) (node (lf 531458844581576742) (lf 8634058111277509328950) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1549291054346960968) (lf 134702523547656) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 2105589) (lf 855758700152176648) (lf 2105589) (lf 2105589))) (node (node (lf 12416458903) (lf 9150566931048665137180) (lf 104465953521726) (lf 12416458903)) (node (lf 12886466746) (lf 1035930177333149754) (lf 12886466746) (lf 12886466746)) (node (lf 53332220182560) (lf 137999446966298) (lf 53332220182560) (lf 53332220182560)) (node (lf 3244321) (lf 972865486348091404) (lf 3244321) (lf 3244321))) (node (node (lf 10625756967207516209168) (lf 1008900882987483180) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 48933166964745) (lf 9150566955237920948296) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273498697) (lf 16442523690) (lf 57731273498697) (lf 57731273498697)) (node (lf 105563585773596) (lf 101165002719252) (lf 105563585773596) (lf 105563585773596))) (node (node (lf 26941055082509) (lf 8486511179185817124916) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412365) (lf 1035944470984310868) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057660081) (lf 1130534362313244752) (lf 132507057660081) (lf 132507057660081)) (node (lf 981886979388424199) (lf 104465953177626) (lf 981886979388424199) (lf 981886979388424199)))) (node (node (node (lf 253969) (lf 1080992560946429959) (lf 855780690384781354) (lf 253969)) (node (lf 106115288719541) (lf 9150620988537844842550) (lf 106115288719541) (lf 106115288719541)) (node (lf 16711885013) (lf 137998641561612) (lf 16711885013) (lf 16711885013)) (node (lf 17249018081) (lf 855758700957646856) (lf 17249018081) (lf 17249018081))) (node (node (lf 972865490509791368) (lf 7822230229749414133804) (lf 7969876249829001691198) (lf 972865490509791368)) (node (lf 1153027620231119024) (lf 8412634137495366893632) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9445746397715736690848) (lf 137999447048224) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3178801) (lf 130849266024460) (lf 3178801) (lf 3178801))) (node (node (lf 55528894275619) (lf 7084369478396991160372) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912455614601) (lf 1035937873914544200) (lf 114912455614601) (lf 114912455614601)) (node (lf 58830449360938) (lf 1103512762401538096) (lf 58830449360938) (lf 58830449360938)) (node (lf 105564659515436) (lf 82468338352150) (lf 105564659515436) (lf 105564659515436))) (node (node (lf 7449468971) (lf 7379535399074901999670) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898653896) (lf 8855491117547673960538) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2056437) (lf 74771756843016) (lf 2056437) (lf 2056437)) (node (lf 125357211287616) (lf 122052099522586) (lf 125357211287616) (lf 125357211287616)))) (node (node (node (lf 1543675923) (lf 7527091322972686172188) (lf 936853181466918954) (lf 1543675923)) (node (lf 2039993) (lf 9150449853951027707962) (lf 2039993) (lf 2039993)) (node (lf 137453853442267) (lf 134703462531084) (lf 137453853442267) (lf 137453853442267)) (node (lf 3350935) (lf 936823494653067272) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236565) (lf 7527109346167288709164) (lf 891820485338775620) (lf 18143888236565)) (node (lf 55530505183301) (lf 9150593972437638709312) (lf 55530505183301) (lf 55530505183301)) (node (lf 57181383442500) (lf 1130500274499485732) (lf 57181383442500) (lf 57181383442500)) (node (lf 3342663) (lf 108856617779212) (lf 3342663) (lf 3342663))) (node (node (lf 15503646887) (lf 8043645206227906461748) (lf 15503646887) (lf 15503646887)) (node (lf 12175328513094859710530) (lf 8412724216084984234060) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 1957999) (lf 1103490773108179006) (lf 1957999) (lf 1957999)) (node (lf 109963242962996) (lf 1071957876451164182) (lf 109963242962996) (lf 109963242962996))) (node (node (lf 132504104607917) (lf 8486367065097252634678) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972254741) (lf 8634112179761805312100) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007269) (lf 8191029983444245594120) (lf 2007269) (lf 2007269)) (node (lf 136352864600136) (lf 101165808025632) (lf 136352864600136) (lf 136352864600136))))) (node (node (node (node (lf 4630585349) (lf 14228111444) (lf 7305766427282834440228) (lf 4630585349)) (node (lf 99517816152213) (lf 8855355989767643299894) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568621060294) (lf 134699301306376) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 8121024600) (lf 6493992579054663139336) (lf 8121024600) (lf 8121024600))) (node (node (lf 116560313417877) (lf 8412616103305648078876) (lf 8191210149419573297200) (lf 116560313417877)) (node (lf 69823350956063) (lf 8855419042361449857082) (lf 69823350956063) (lf 69823350956063)) (node (lf 12913153249393756454942) (lf 137998775959574) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211543) (lf 2818785292) (lf 3211543) (lf 3211543))) (node (node (lf 6375596059) (lf 8265096202707324796972) (lf 972891875701358672) (lf 6375596059)) (node (lf 12027736546106338197510) (lf 9150503904843137646664) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 4353927053985891008550) (lf 1130534359494672422) (lf 4353927053985891008550) (lf 4353927053985891008550)) (node (lf 3252619) (lf 7969714097152671875092) (lf 3252619) (lf 3252619))) (node (node (lf 58826892337187) (lf 8265096207105371308084) (lf 58826892337187) (lf 58826892337187)) (node (lf 5436465227) (lf 8412724220483030745172) (lf 5436465227) (lf 5436465227)) (node (lf 1974385) (lf 134703462809670) (lf 1974385) (lf 1974385)) (node (lf 125356540198966) (lf 96760244813850) (lf 125356540198966) (lf 125356540198966)))) (node (node (node (lf 1188989885118226438) (lf 123153758814215) (lf 855775193632063526) (lf 1188989885118226438)) (node (lf 105015777091751) (lf 8412724203990356328502) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777877) (lf 1103489669972656136) (lf 1777877) (lf 1777877)) (node (lf 2007261) (lf 936823494652805128) (lf 2007261) (lf 2007261))) (node (node (lf 14564139159) (lf 9150611967044938924060) (lf 108863999787078) (lf 14564139159)) (node (lf 35738356162593) (lf 9150666026733141884986) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025179297) (lf 138000520839194) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227941) (lf 972867685371379724) (lf 3227941) (lf 3227941))) (node (node (lf 15101075617) (lf 9150611975841031946284) (lf 15101075617) (lf 15101075617)) (node (lf 44535120437257) (lf 8634085142770878251080) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642341) (lf 138001058758704) (lf 66528037642341) (lf 66528037642341)) (node (lf 119857237147676) (lf 882786895791685652) (lf 119857237147676) (lf 119857237147676))) (node (node (lf 26391299260428) (lf 1008905281033994292) (lf 26391299260428) (lf 26391299260428)) (node (lf 62127843418185) (lf 9150666041026793046100) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085498367919390896) (lf 138003608305758) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 126456320278586) (lf 118759604551706) (lf 126456320278586) (lf 126456320278586)))) (node (node (node (lf 647215) (lf 136355548954736) (lf 972874282441244714) (lf 647215)) (node (lf 12953526455) (lf 1053942376819408950) (lf 12953526455) (lf 12953526455)) (node (lf 16711885001) (lf 134700912082956) (lf 16711885001) (lf 16711885001)) (node (lf 17248821441) (lf 7305793433487435923464) (lf 17248821441) (lf 17248821441))) (node (node (lf 972878685320413320) (lf 810742499382820908) (lf 7674737351848366751806) (lf 972878685320413320)) (node (lf 4765294659) (lf 8412670166292385923136) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 1103489671583268896) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 1071953475719790604) (lf 3309873) (lf 3309873))) (node (node (lf 10773132750418740527108) (lf 8043600170231632674868) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 972891882211819716) (lf 9150666034429723279432) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 137454927306978) (lf 134703463465030) (lf 137454927306978) (lf 137454927306978)) (node (lf 119858310889516) (lf 720658408717680662) (lf 119858310889516) (lf 119858310889516))) (node (node (lf 1450033) (lf 8264979114614571089974) (lf 1450033) (lf 1450033)) (node (lf 131956429430984) (lf 1117012562812010586) (lf 131956429430984) (lf 131956429430984)) (node (lf 2056439) (lf 7231790284410349322248) (lf 2056439) (lf 2056439)) (node (lf 131954281152576) (lf 1071975465952673818) (lf 131954281152576) (lf 131954281152576)))) (node (node (node (lf 3422773267) (lf 8633895967397272535068) (lf 107757106135082) (lf 3422773267)) (node (lf 32439015923739) (lf 8265042167208377647162) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853205) (lf 138002668584972) (lf 14832853205) (lf 14832853205)) (node (lf 3260681) (lf 972852293282758664) (lf 3260681) (lf 3260681))) (node (node (lf 17594132414484) (lf 9150422824656682041388) (lf 936856481612562500) (lf 17594132414484)) (node (lf 125907840344261) (lf 1026926276613275712) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099008066820260036) (lf 1103490771363348516) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3260747) (lf 6979928076) (lf 3260747) (lf 3260747))) (node (node (lf 11208532105) (lf 864790092957876276) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921925) (lf 1008918475173527628) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929839) (lf 1130522266477199422) (lf 62129856929839) (lf 62129856929839)) (node (lf 123157382692916) (lf 82470352011286) (lf 123157382692916) (lf 123157382692916))) (node (node (lf 3691421747) (lf 7527172402059630149686) (lf 3691421747) (lf 3691421747)) (node (lf 48384216432660) (lf 8855491123045232099428) (lf 48384216432660) (lf 48384216432660)) (node (lf 8121147495) (lf 74769609474056) (lf 8121147495) (lf 8121147495)) (node (lf 123158993305676) (lf 891800692116209696) (lf 123158993305676) (lf 123158993305676)))))) (node (node (node (node (node (lf 155653) (lf 131955086458956) (lf 101166075953188) (lf 155653)) (node (lf 3959840803) (lf 8486403093894271664182) (lf 3959840803) (lf 3959840803)) (node (lf 9003002018649834406036) (lf 1117018060370149476) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130791) (lf 891787497707880456) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801122323) (lf 7379535384781250838556) (lf 118753161986090) (lf 46732801122323)) (node (lf 137451705688242) (lf 8043699252721969889338) (lf 137451705688242) (lf 137451705688242)) (node (lf 15101304989) (lf 138004682096652) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 81368826675212) (lf 3244301) (lf 3244301))) (node (node (lf 10738704532) (lf 9150449846254446313516) (lf 7969930297422576746566) (lf 10738704532)) (node (lf 125358017413317) (lf 8855491103254022799424) (lf 125358017413317) (lf 125358017413317)) (node (lf 1892455) (lf 1130500274633703462) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 747678904554307604) (lf 3342673) (lf 3342673))) (node (node (lf 11879620745) (lf 8633977045384704884788) (lf 11879620745) (lf 11879620745)) (node (lf 43985633099788) (lf 8855473095452583051340) (lf 43985633099788) (lf 43985633099788)) (node (lf 69826438324271) (lf 1130534361105285182) (lf 69826438324271) (lf 69826438324271)) (node (lf 1116991671687872519) (lf 87965896540186) (lf 1116991671687872519) (lf 1116991671687872519)))) (node (node (node (lf 4630683653) (lf 128657491050586) (lf 101166210170918) (lf 4630683653)) (node (lf 1098979476296204436) (lf 8412670160794827784246) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1108007568218308758) (lf 1130491476527284232) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1153058410180837560) (lf 7010510420318724866056) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10256632915856606773254) (lf 8855355975473992138780) (lf 1071953475720003632) (lf 10256632915856606773254)) (node (lf 69823216705567) (lf 8634103149472806371386) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843297) (lf 1130512368188047382) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 118753161592844) (lf 3162395) (lf 3162395))) (node (node (lf 35736342749213) (lf 954857687458938924) (lf 35736342749213) (lf 35736342749213)) (node (lf 48933166964805) (lf 8486457146985404858440) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108016365720846502) (lf 138001460477994) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 12214255623) (lf 81368826855444) (lf 12214255623) (lf 12214255623))) (node (node (lf 10994736874783114616866) (lf 954862085505450036) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 6375989323) (lf 8634103163766457532500) (lf 6375989323) (lf 6375989323)) (node (lf 62129789796432) (lf 138003608223818) (lf 62129789796432) (lf 62129789796432)) (node (lf 12214845494) (lf 122052099260442) (lf 12214845494) (lf 12214845494)))) (node (node (node (lf 42333143932933) (lf 136354743648356) (lf 936839987327483942) (lf 42333143932933)) (node (lf 105015642742935) (lf 1008906380545622070) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777865) (lf 1130517864806744072) (lf 1777865) (lf 1777865)) (node (lf 69826975096895) (lf 855785093397463048) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14563844233) (lf 1035913684658733084) (lf 114361558171728) (lf 14563844233)) (node (lf 106115691389105) (lf 8265042170506912530496) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709890896033) (lf 16844931098) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309863) (lf 96760244813836) (lf 3309863) (lf 3309863))) (node (node (lf 3422871587) (lf 1035922480751755308) (lf 3422871587) (lf 3422871587)) (node (lf 48933703852041) (lf 8634103157169387765832) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076801099) (lf 138000521052208) (lf 61030076801099) (lf 61030076801099)) (node (lf 131951865233436) (lf 81370840383508) (lf 131951865233436) (lf 131951865233436))) (node (node (lf 129754184655012) (lf 1035926878798266420) (lf 129754184655012) (lf 129754184655012)) (node (lf 101553901283135817486237712) (lf 1008926171754922074) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974931) (lf 74768535617544) (lf 974931) (lf 974931)) (node (lf 136351925076026) (lf 104458571202586) (lf 136351925076026) (lf 136351925076026)))) (node (node (node (lf 5435957261) (lf 774704906270769180) (lf 114361557975082) (lf 5435957261)) (node (lf 12953526453) (lf 7822284280641524072506) (lf 12953526453) (lf 12953526453)) (node (lf 50033349713947) (lf 16442015756) (lf 50033349713947) (lf 50033349713947)) (node (lf 3219847) (lf 8781532959386884407304) (lf 3219847) (lf 3219847))) (node (node (lf 50031738740763) (lf 8264961094718503436332) (lf 7969930293024530235454) (lf 50031738740763)) (node (lf 6644392003) (lf 954868682575216704) (lf 6644392003) (lf 6644392003)) (node (lf 15504023779) (lf 1103503965234642976) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 118759604551692) (lf 3309887) (lf 3309887))) (node (node (lf 125906229502117) (lf 8855256909476329340980) (lf 125906229502117) (lf 125906229502117)) (node (lf 50033081294923) (lf 8486457149184428113996) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177957) (lf 138003608961118) (lf 16175177957) (lf 16175177957)) (node (lf 131952938975276) (lf 82468338483222) (lf 131952938975276) (lf 131952938975276))) (node (node (lf 62126769446929) (lf 9150422830154240180278) (lf 62126769446929) (lf 62126769446929)) (node (lf 6107586627) (lf 9150621011627589025888) (lf 6107586627) (lf 6107586627)) (node (lf 2056403) (lf 6124994647185017716744) (lf 2056403) (lf 2056403)) (node (lf 119860189937736) (lf 1071944679626719264) (lf 119860189937736) (lf 119860189937736))))) (node (node (node (node (lf 286739) (lf 123159530176596) (lf 972867685371428900) (lf 286739)) (node (lf 12550856883) (lf 900819989488533558) (lf 12550856883) (lf 12550856883)) (node (lf 14564352199) (lf 9150666050922397696102) (lf 14564352199) (lf 14564352199)) (node (lf 16577781943) (lf 999873890375385096) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801122309) (lf 9150422815860589019164) (lf 1071971067906097194) (lf 46732801122309)) (node (lf 35738356244535) (lf 8265096210403906191418) (lf 35738356244535) (lf 35738356244535)) (node (lf 8265136760400524181660) (lf 1103489670777962516) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244303) (lf 1071938082556772364) (lf 3244303) (lf 3244303))) (node (node (lf 120957017759892) (lf 9150485875051465343020) (lf 8781650087062056714310) (lf 120957017759892)) (node (lf 43435608825923) (lf 1116998269160849472) (lf 43435608825923) (lf 43435608825923)) (node (lf 57731273252903) (lf 1130512369261789222) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277151) (lf 81368826724372) (lf 3277151) (lf 3277151))) (node (node (lf 96768164659336) (lf 7822338320538517733428) (lf 96768164659336) (lf 96768164659336)) (node (lf 130306155323589) (lf 9150666036628746534988) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192090855) (lf 1103500669115629636) (lf 132507192090855) (lf 132507192090855)) (node (lf 102266795671606) (lf 90164919828506) (lf 102266795671606) (lf 102266795671606)))) (node (node (node (lf 319495) (lf 14630764634) (lf 7305703377987562766374) (lf 319495)) (node (lf 34638307581975) (lf 9150539923744552026166) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 137997836435464) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105595) (lf 8781397851398063046664) (lf 2105595) (lf 2105595))) (node (node (lf 12416376981) (lf 9150539909450900865052) (lf 891817192172601406) (lf 12416376981)) (node (lf 106115691405495) (lf 8634112156672061128762) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332622901328) (lf 134700241584150) (lf 53332622901328) (lf 53332622901328)) (node (lf 3293467) (lf 101165807435788) (lf 3293467) (lf 3293467))) (node (node (lf 10625756950164884652048) (lf 981879285223211052) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57729796874311) (lf 954873080621727816) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870067985174806694) (lf 138002668585002) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 98966515908636) (lf 855785094202769428) (lf 98966515908636) (lf 98966515908636))) (node (node (lf 26941055131685) (lf 9150566944242804670516) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 8634112170965712289876) (lf 7449862223) (lf 7449862223)) (node (lf 132507192107185) (lf 1130525566220091472) (lf 132507192107185) (lf 132507192107185)) (node (lf 918836583665713159) (lf 96761989693466) (lf 918836583665713159) (lf 918836583665713159)))) (node (node (node (lf 9887797112474236461060) (lf 136354877866086) (lf 8781587019075087368230) (lf 9887797112474236461060)) (node (lf 9076626847213796245654) (lf 9150611981338590085174) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272277) (lf 134699302060040) (lf 15101272277) (lf 15101272277)) (node (lf 69826907979838) (lf 101164197412872) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 14564139169) (lf 9150666010240467468316) (lf 7305793463174249873470) (lf 14564139169)) (node (lf 106115288670369) (lf 900825487046672448) (lf 106115288670369) (lf 106115288670369)) (node (lf 8302034753247350751392) (lf 16845176858) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244331) (lf 108856349114380) (lf 3244331) (lf 3244331))) (node (node (lf 1351717) (lf 9150666019036560490540) (lf 1351717) (lf 1351717)) (node (lf 119310502125765) (lf 8634112164368642523208) (lf 119310502125765) (lf 119310502125765)) (node (lf 60480320979018) (lf 1130525564072607792) (lf 60480320979018) (lf 60480320979018)) (node (lf 100067101294636) (lf 82466190868502) (lf 100067101294636) (lf 100067101294636))) (node (node (lf 7449485359) (lf 9150666023434607001652) (lf 7449485359) (lf 7449485359)) (node (lf 132505178579145) (lf 8855473103149164445786) (lf 132505178579145) (lf 132505178579145)) (node (lf 679987) (lf 74769609359368) (lf 679987) (lf 679987)) (node (lf 116561118134336) (lf 1071965570347876378) (lf 116561118134336) (lf 116561118134336)))) (node (node (node (lf 3288604689) (lf 8855247889082935050268) (lf 882809985133166634) (lf 3288604689)) (node (lf 1581241) (lf 8486367067296275890234) (lf 1581241) (lf 1581241)) (node (lf 50033282596890) (lf 16443179020) (lf 50033282596890) (lf 50033282596890)) (node (lf 3293443) (lf 8191246156226359771144) (lf 3293443) (lf 3293443))) (node (node (lf 10404369013426501156891) (lf 819749698637578284) (lf 1071961172301643838) (lf 10404369013426501156891)) (node (lf 46734412128323) (lf 8412724209487914467392) (lf 46734412128323) (lf 46734412128323)) (node (lf 1876069) (lf 134701180600356) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 936853181466918924) (lf 3227975) (lf 3227975))) (node (node (lf 10847144907794593103878) (lf 837768495193604148) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979639883) (lf 954875279644983372) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676909) (lf 138004682702958) (lf 15906676909) (lf 15906676909)) (node (lf 100067638165556) (lf 792716002755739670) (lf 100067638165556) (lf 100067638165556))) (node (node (lf 11216124835161333678096) (lf 8043645207327418089526) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1744981) (lf 9150666047623862812768) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 7231799291609604079624) (lf 1728691) (lf 1728691)) (node (lf 128656283091016) (lf 101165807779872) (lf 128656283091016) (lf 128656283091016))))) (node (node (node (node (lf 872488965) (lf 131955623329876) (lf 7969786163542802956324) (lf 872488965)) (node (lf 3557179412) (lf 8412634131997808754742) (lf 3557179412) (lf 3557179412)) (node (lf 14564253847) (lf 1080992561886003306) (lf 14564253847) (lf 14564253847)) (node (lf 66528373178456) (lf 7969714090555602108424) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 14295474325) (lf 9150449837458353291292) (lf 7231979457584931782704) (lf 14295474325)) (node (lf 35738356211759) (lf 8265123232001670463546) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701903) (lf 137998775828502) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195157) (lf 87963077918732) (lf 3195157) (lf 3195157))) (node (node (lf 6375612447) (lf 9150503889449974857772) (lf 999917870841004106) (lf 6375612447)) (node (lf 12027628456416746422278) (lf 8486421118188385828936) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 65428391780391) (lf 1130525563401519142) (lf 65428391780391) (lf 65428391780391)) (node (lf 3244399) (lf 828750302298767380) (lf 3244399) (lf 3244399))) (node (node (lf 32438747504683) (lf 9150503893848021368884) (lf 32438747504683) (lf 32438747504683)) (node (lf 129757137731789) (lf 8412697198885266473044) (lf 129757137731789) (lf 129757137731789)) (node (lf 16108085482) (lf 1130517868967493702) (lf 16108085482) (lf 16108085482)) (node (lf 116560447045686) (lf 891803990382395418) (lf 116560447045686) (lf 116560447045686)))) (node (node (node (lf 9740205138888510980100) (lf 131956428636256) (lf 101166210433062) (lf 9740205138888510980100)) (node (lf 531458844581576726) (lf 8855419040162426601526) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 15101272277) (lf 138001058430984) (lf 15101272277) (lf 15101272277)) (node (lf 2105581) (lf 882780298319052808) (lf 2105581) (lf 2105581))) (node (node (lf 14563942551) (lf 8412724189696705167388) (lf 1071961177267748926) (lf 14563942551)) (node (lf 12886466742) (lf 8855491099955487916090) (lf 12886466742) (lf 12886466742)) (node (lf 123710025212113) (lf 137999715434522) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277089) (lf 101166075904012) (lf 3277089) (lf 3277089))) (node (node (lf 12953329821) (lf 8486529189186280128556) (lf 12953329821) (lf 12953329821)) (node (lf 57729259986953) (lf 981894678385999944) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642343) (lf 16845176874) (lf 66528037642343) (lf 66528037642343)) (node (lf 109961632350236) (lf 7231979442191768993812) (lf 109961632350236) (lf 109961632350236))) (node (node (lf 26391299309604) (lf 8634085131775761973300) (lf 26391299309604) (lf 26391299309604)) (node (lf 62127843434573) (lf 8855491114249139077204) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419117745) (lf 134704670769240) (lf 141303419117745) (lf 141303419117745)) (node (lf 119859250413626) (lf 107764488110106) (lf 119859250413626) (lf 119859250413626)))) (node (node (node (lf 385041) (lf 131957099724906) (lf 882802288551657514) (lf 385041)) (node (lf 12416639157) (lf 1035927978309894198) (lf 12416639157) (lf 12416639157)) (node (lf 136904298930377) (lf 137998775795724) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249018049) (lf 7674701293364533772296) (lf 17249018049) (lf 17249018049))) (node (node (lf 972878685320429716) (lf 8043591158634331406380) (lf 882809987549134910) (lf 972878685320429716)) (node (lf 1153027620231119008) (lf 8855355995265201438784) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9445746396616225063072) (lf 1130500274231050272) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3211569) (lf 855780690384781324) (lf 3211569) (lf 3211569))) (node (node (lf 29140078338053) (lf 7379517383576880857140) (lf 29140078338053) (lf 29140078338053)) (node (lf 119311039013061) (lf 8855491107652069310536) (lf 119311039013061) (lf 119311039013061)) (node (lf 1126030764565946594) (lf 1130534360165761072) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 109962706092076) (lf 972859988789903382) (lf 109962706092076) (lf 109962706092076))) (node (node (lf 4228243495) (lf 7527109351664846848054) (lf 4228243495) (lf 4228243495)) (node (lf 123159329734856) (lf 9150639022727563657306) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007267) (lf 972852292208394248) (lf 2007267) (lf 2007267)) (node (lf 126456722931776) (lf 6979928090) (lf 126456722931776) (lf 126456722931776)))) (node (node (node (lf 1812111379) (lf 7822239228152575868956) (lf 972881979022753834) (lf 1812111379)) (node (lf 1531963) (lf 7527172404258653405242) (lf 1531963) (lf 1531963)) (node (lf 137453719216338) (lf 138001997414412) (lf 137453719216338) (lf 137453719216338)) (node (lf 3178761) (lf 999873890375778312) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236557) (lf 8043618180232095678508) (lf 936856480001900612) (lf 18143888236557)) (node (lf 55531042054213) (lf 1008911878103760960) (lf 55531042054213) (lf 55531042054213)) (node (lf 57181383442468) (lf 138001058660388) (lf 57181383442468) (lf 57181383442468)) (node (lf 3162443) (lf 1071965570347876364) (lf 3162443) (lf 3162443))) (node (node (lf 15436529831) (lf 8412580087702768582708) (lf 15436529831) (lf 15436529831)) (node (lf 12175328519692063703115) (lf 8486511192379956658252) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 62129856929895) (lf 1130512370872401982) (lf 62129856929895) (lf 62129856929895)) (node (lf 112162266251316) (lf 855766397539041302) (lf 112162266251316) (lf 112162266251316))) (node (node (lf 16174817457) (lf 8633941017687197483062) (lf 16174817457) (lf 16174817457)) (node (lf 48384216547396) (lf 8855473108646722584676) (lf 48384216547396) (lf 48384216547396)) (node (lf 2007253) (lf 8781325793804024987656) (lf 2007253) (lf 2007253)) (node (lf 13422805064) (lf 855771895097180192) (lf 13422805064) (lf 13422805064))))) (node (node (node (node (lf 1409392645) (lf 123159932829786) (lf 855774094120435748) (lf 1409392645)) (node (lf 1098979476296319140) (lf 9150503894947532996662) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 999917878626533526) (lf 137997836189704) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1153058410315284696) (lf 7010501413119470108680) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1237015) (lf 8855337961075482624028) (lf 8781505959779352690736) (lf 1237015)) (node (lf 34638576148527) (lf 9150566947541339553850) (lf 34638576148527) (lf 34638576148527)) (node (lf 105785658228184424664121374) (lf 1130500273559961622) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227927) (lf 96760244682764) (lf 3227927) (lf 3227927))) (node (node (lf 4228112407) (lf 8412670155297269645356) (lf 4228112407) (lf 4228112407)) (node (lf 15503794375) (lf 918844283602698312) (lf 15503794375) (lf 15503794375)) (node (lf 127008828350631) (lf 134701985955882) (lf 127008828350631) (lf 127008828350631)) (node (lf 3187075) (lf 8781370836397368541204) (lf 3187075) (lf 3187075))) (node (node (lf 58827831877675) (lf 8486457135990288580660) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 8634085149367948017748) (lf 5436465223) (lf 5436465223)) (node (lf 62129856913489) (lf 138001997692998) (lf 62129856913489) (lf 62129856913489)) (node (lf 126456051843126) (lf 12348375066) (lf 126456051843126) (lf 126456051843126)))) (node (node (node (lf 1646729) (lf 15033417824) (lf 8191210143922015158310) (lf 1646729)) (node (lf 105015777091735) (lf 8486511180285328752694) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272265) (lf 1103490769484300296) (lf 15101272265) (lf 15101272265)) (node (lf 1941725) (lf 999873890375516168) (lf 1941725) (lf 1941725))) (node (node (lf 10805747849) (lf 1026906485403975708) (lf 114361557975114) (lf 10805747849)) (node (lf 4362584112) (lf 1080966173606936634) (lf 4362584112) (lf 4362584112)) (node (lf 141302345490641) (lf 16845832218) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162407) (lf 90166933094412) (lf 3162407) (lf 3162407))) (node (node (lf 123158188531868) (lf 1026915281496997932) (lf 123158188531868) (lf 123158188531868)) (node (lf 57730333745221) (lf 8855446071655795523656) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454227529) (lf 1130507971886301232) (lf 62129454227529) (lf 62129454227529)) (node (lf 123155772080156) (lf 7674728321559367811092) (lf 123155772080156) (lf 123155772080156))) (node (node (lf 11812577444) (lf 8486529193584326639668) (lf 11812577444) (lf 11812577444)) (node (lf 62128917192781) (lf 1080980467258097748) (lf 62128917192781) (lf 62128917192781)) (node (lf 9445818464107209818288) (lf 1130534363252768862) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 1053944574500093959) (lf 12348882970) (lf 1053944574500093959) (lf 1053944574500093959)))) (node (node (node (lf 9961593105864873607174) (lf 16107159664) (lf 1071953475719790634) (lf 9961593105864873607174)) (node (lf 136902151184567) (lf 9150666024534118629430) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 137999446966284) (lf 1794139) (lf 1794139)) (node (lf 1157561459784024256) (lf 882780298721918984) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 32437673631771) (lf 7379517379178834346028) (lf 8191246185913173721150) (lf 32437673631771)) (node (lf 5033730115) (lf 8486457142587358347328) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 1103490771094913056) (lf 7181492323) (lf 7181492323)) (node (lf 3162431) (lf 104465953177612) (lf 3162431) (lf 3162431))) (node (node (lf 10773348923200854310916) (lf 8264961099116549947444) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 936859236700815496) (lf 1080973870188331080) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175177963) (lf 138001998348358) (lf 16175177963) (lf 16175177963)) (node (lf 123156845821996) (lf 738672807227195414) (lf 123156845821996) (lf 123156845821996))) (node (node (lf 62125695688749) (lf 8412553067204515938358) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 8855464099248444571744) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 666607516607741960) (lf 2023651) (lf 2023651)) (node (lf 136352327729216) (lf 1071978764487606298) (lf 136352327729216) (lf 136352327729216)))) (node (node (node (lf 5570256915) (lf 8855256896282189807644) (lf 108856617779242) (lf 5570256915)) (node (lf 34088820293674) (lf 8486403096093294919738) (lf 34088820293674) (lf 34088820293674)) (node (lf 14832853197) (lf 138003205521420) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 81366679191564) (lf 3293449) (lf 3293449))) (node (node (lf 17594132414476) (lf 837764097147093036) (lf 972885278631592004) (lf 17594132414476)) (node (lf 125908377215173) (lf 8634112159970596012096) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099008066820260004) (lf 1103500666968145956) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293515) (lf 999913472794427404) (lf 3293515) (lf 3293515))) (node (node (lf 12416589991) (lf 7822320306140008218676) (lf 12416589991) (lf 12416589991)) (node (lf 44535388921869) (lf 8486529206778466173004) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574823) (lf 1103503967247908926) (lf 69826572574823) (lf 69826572574823)) (node (lf 125356405981236) (lf 747685501624123418) (lf 125356405981236) (lf 125356405981236))) (node (node (lf 3959857203) (lf 7822320307239519846454) (lf 3959857203) (lf 3959857203)) (node (lf 121510599237781) (lf 9150639028225121796196) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147447) (lf 792708304429334536) (lf 8121147447) (lf 8121147447)) (node (lf 125358016593996) (lf 936836688792600608) (lf 125358016593996) (lf 125358016593996)))))) (node (node (node (node (node (lf 286725) (lf 136353133035596) (lf 855774093314965540) (lf 286725)) (node (lf 3959840787) (lf 8633977046484216512566) (lf 3959840787) (lf 3959840787)) (node (lf 9002984002601856041108) (lf 8855491124144743727206) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2040055) (lf 74771756957704) (lf 2040055) (lf 2040055))) (node (node (lf 29139004465157) (lf 7527109337371195686940) (lf 6979928106) (lf 29139004465157)) (node (lf 16778772667) (lf 8265060181606887161914) (lf 16778772667) (lf 16778772667)) (node (lf 14832804045) (lf 137998641610772) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 936830091722391564) (lf 3293453) (lf 3293453))) (node (node (lf 120957017759892) (lf 7527172396562072010796) (lf 936857581124190278) (lf 120957017759892)) (node (lf 125358554284229) (lf 1053947874377547840) (lf 125358554284229) (lf 125358554284229)) (node (lf 57731273482311) (lf 138001058676774) (lf 57731273482311) (lf 57731273482311)) (node (lf 3178841) (lf 81366679240724) (lf 3178841) (lf 3178841))) (node (node (lf 12416491657) (lf 8855337974269622157364) (lf 12416491657) (lf 12416491657)) (node (lf 42336164282380) (lf 9150621000632472748108) (lf 42336164282380) (lf 42336164282380)) (node (lf 69826438291535) (lf 1103490773510832196) (lf 69826438291535) (lf 69826438291535)) (node (lf 136351522422836) (lf 972865486348091418) (lf 136351522422836) (lf 136351522422836)))) (node (node (node (lf 4630814725) (lf 131956025983066) (lf 891803990382428198) (lf 4630814725)) (node (lf 1499191) (lf 8486457137089800208438) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1103472077786349576) (lf 1777753) (lf 1777753)) (node (lf 2056427) (lf 7305658325498614562824) (lf 2056427) (lf 2056427))) (node (node (lf 1499287) (lf 9150503880653881835548) (lf 936845486496284720) (lf 1499287)) (node (lf 96111964126363120197550110) (lf 8855464078357723643962) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690018385) (lf 137998776221718) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195163) (lf 130849265893388) (lf 3195163) (lf 3195163))) (node (node (lf 35736342732817) (lf 8265123224305089069100) (lf 35736342732817) (lf 35736342732817)) (node (lf 57729259987013) (lf 8634031099575349706824) (lf 57729259987013) (lf 57729259987013)) (node (lf 1071983720075411622) (lf 138001863180330) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 15301640199) (lf 972858889278406676) (lf 15301640199) (lf 15301640199))) (node (node (lf 10994736881380318609451) (lf 8265123228703135580212) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 7449731147) (lf 8855464092651374805076) (lf 7449731147) (lf 7449731147)) (node (lf 62129789796400) (lf 16442523722) (lf 62129789796400) (lf 62129789796400)) (node (lf 864793387331960839) (lf 130849266024474) (lf 864793387331960839) (lf 864793387331960839)))) (node (node (node (lf 42334217674757) (lf 15301853284) (lf 999890383050194982) (lf 42334217674757)) (node (lf 7010591510958326464662) (lf 8486529194683838267446) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040025) (lf 1103500665089097736) (lf 2040025) (lf 2040025)) (node (lf 69826438225983) (lf 891813890416492552) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14564139157) (lf 8855491083462813499420) (lf 118759604682840) (lf 14564139157)) (node (lf 106115691389089) (lf 8412616123096857378880) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709622460577) (lf 138002668584986) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326247) (lf 12348375052) (lf 3326247) (lf 3326247))) (node (node (lf 6644097059) (lf 8855491092258906521644) (lf 6644097059) (lf 6644097059)) (node (lf 57729796874249) (lf 8855464086054305038408) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076801067) (lf 1130517867491098672) (lf 61030076801067) (lf 61030076801067)) (node (lf 136349911810076) (lf 936830093333495828) (lf 136349911810076) (lf 136349911810076))) (node (node (lf 3288719403) (lf 8855491096656953032756) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298454544) (lf 8855464095949909688410) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974899) (lf 720650709317550088) (lf 974899) (lf 974899)) (node (lf 12483280954) (lf 972881979022753818) (lf 12483280954) (lf 12483280954)))) (node (node (node (lf 2214731785) (lf 6715425576528734748700) (lf 118759604551722) (lf 2214731785)) (node (lf 1515701) (lf 8043645209526441345082) (lf 1515701) (lf 1515701)) (node (lf 51683154083914) (lf 16844668940) (lf 51683154083914) (lf 51683154083914)) (node (lf 3227907) (lf 891787497976676360) (lf 3227907) (lf 3227907))) (node (node (lf 50031738707987) (lf 8633895976193365557292) (lf 8781587032269226901566) (lf 50031738707987)) (node (lf 3615931174303144902723) (lf 8855419045659984740416) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 15772459235) (lf 1130525562998865952) (lf 15772459235) (lf 15772459235)) (node (lf 3350935) (lf 12348882956) (lf 3350935) (lf 3350935))) (node (node (lf 125356406571173) (lf 9150404814656219037748) (lf 125356406571173) (lf 125356406571173)) (node (lf 58829174317131) (lf 8634031101774372962380) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175177933) (lf 16443179112) (lf 16175177933) (lf 16175177933)) (node (lf 1116987273641295879) (lf 1071939182068580374) (lf 1116987273641295879) (lf 1116987273641295879))) (node (node (lf 11215908654132681342992) (lf 837769594705231926) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1745107) (lf 1035951068054077536) (lf 1745107) (lf 1745107)) (node (lf 2056371) (lf 675614713715015688) (lf 2056371) (lf 2056371)) (node (lf 123158724870216) (lf 792721500313878560) (lf 123158724870216) (lf 123158724870216))))) (node (node (node (node (lf 548883) (lf 125358553464916) (lf 1071946878649974820) (lf 548883)) (node (lf 102266796671155) (lf 7822338321638029361206) (lf 102266796671155) (lf 102266796671155)) (node (lf 14967054535) (lf 1080990362862747750) (lf 14967054535) (lf 14967054535)) (node (lf 2023607) (lf 1071931485487054856) (lf 2023607) (lf 2023607))) (node (node (lf 10182836931262867980292) (lf 7379562406379015110684) (lf 101166881521712) (lf 10182836931262867980292)) (node (lf 35738356244527) (lf 8412670162993851039802) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826911) (lf 1103490770289606676) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 82465117093900) (lf 3260687) (lf 3260687))) (node (node (lf 2214846491) (lf 900814491930394668) (lf 972891874627551306) (lf 2214846491)) (node (lf 56629748359235) (lf 7822338331533634011208) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029808365639) (lf 137999849963558) (lf 61029808365639) (lf 61029808365639)) (node (lf 3318163) (lf 972858889278275604) (lf 3318163) (lf 3318163))) (node (node (lf 101166211170440) (lf 8043699249423435006004) (lf 101166211170440) (lf 101166211170440)) (node (lf 1062970472298815684) (lf 1080976069211586636) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 131957436268774) (lf 1103503967650562116) (lf 131957436268774) (lf 131957436268774)) (node (lf 105565330604086) (lf 972867685371379738) (lf 105565330604086) (lf 105565330604086)))) (node (node (node (lf 581639) (lf 125359358771296) (lf 792724798848761894) (lf 581639)) (node (lf 65425170161703) (lf 954863185017077814) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769417) (lf 1103478674856214536) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056429) (lf 792708304429465608) (lf 2056429) (lf 2056429))) (node (node (lf 14563860629) (lf 8412697168098940895260) (lf 104465953275966) (lf 14563860629)) (node (lf 105565935583414) (lf 8855473085556978401338) (lf 105565935583414) (lf 105565935583414)) (node (lf 53332622901280) (lf 1130534358420930582) (lf 53332622901280) (lf 53332622901280)) (node (lf 3178785) (lf 855771894291628044) (lf 3178785) (lf 3178785))) (node (node (lf 87046201075363972919820304) (lf 8634085127377715462188) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535120453641) (lf 8265123239698251857992) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129454243941) (lf 138003205521450) (lf 62129454243941) (lf 62129454243941)) (node (lf 100066027552796) (lf 101165002473492) (lf 100066027552796) (lf 100066027552796))) (node (node (lf 26941055131661) (lf 981883683269722164) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 8855473099850629562452) (lf 1712209) (lf 1712209)) (node (lf 141303419363505) (lf 134704133898320) (lf 141303419363505) (lf 141303419363505)) (node (lf 112162668904506) (lf 972874282441244698) (lf 112162668904506) (lf 112162668904506)))) (node (node (node (lf 9887797121270329483268) (lf 126452293746695) (lf 8781650069469870669862) (lf 9887797121270329483268)) (node (lf 9076653869361651826838) (lf 1026920779055136822) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762026697) (lf 137997836943368) (lf 136903762026697) (lf 136903762026697)) (node (lf 69826371108926) (lf 7231979435594699227144) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 14564139145) (lf 1116978477951549468) (lf 882809985535868990) (lf 14564139145)) (node (lf 141300197630113) (lf 7822338327135587500096) (lf 141300197630113) (lf 141300197630113)) (node (lf 9445746397716005191840) (lf 138004682096666) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3260715) (lf 4966400012) (lf 3260715) (lf 3260715))) (node (node (lf 29140078338083) (lf 1080958477025542188) (lf 29140078338083) (lf 29140078338083)) (node (lf 110514274869385) (lf 8855473093253559795784) (lf 110514274869385) (lf 110514274869385)) (node (lf 60480320978986) (lf 134701986414640) (lf 60480320978986) (lf 60480320978986)) (node (lf 837764092583575559) (lf 101165136298006) (lf 837764092583575559) (lf 837764092583575559))) (node (node (lf 3154468903) (lf 1080962875072053300) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353741) (lf 9150621008329054142554) (lf 132506252353741) (lf 132506252353741)) (node (lf 64877763379250) (lf 792708304429219848) (lf 64877763379250) (lf 64877763379250)) (node (lf 119859653066816) (lf 114354578604058) (lf 119859653066816) (lf 119859653066816)))) (node (node (node (lf 5436088337) (lf 810733703289798684) (lf 891817184522125354) (lf 5436088337)) (node (lf 16711688377) (lf 8633941019886220738618) (lf 16711688377) (lf 16711688377)) (node (lf 122610379350227) (lf 16845832204) (lf 122610379350227) (lf 122610379350227)) (node (lf 3318163) (lf 891787499989942280) (lf 3318163) (lf 3318163))) (node (node (lf 10404369013426501148690) (lf 7084387488397454164012) (lf 7674737355146901635140) (lf 10404369013426501148690)) (node (lf 55531042021443) (lf 8486511185782886891584) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139264549) (lf 137999715483684) (lf 57731139264549) (lf 57731139264549)) (node (lf 3260743) (lf 972881979022753804) (lf 3260743) (lf 3260743))) (node (node (lf 10847144912193109417990) (lf 7527136372163099492404) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979607107) (lf 9150566957436944203852) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906480301) (lf 1103489673596534846) (lf 15906480301) (lf 15906480301)) (node (lf 102266661453876) (lf 8781442895090918227990) (lf 102266661453876) (lf 102266661453876))) (node (node (lf 12953460909) (lf 8265006136212335362102) (lf 12953460909) (lf 12953460909)) (node (lf 48933972369477) (lf 1080987064327864416) (lf 48933972369477) (lf 48933972369477)) (node (lf 9224480056518695862450) (lf 675614715862499336) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 131954818023496) (lf 936849888300892192) (lf 131954818023496) (lf 131954818023496))))) (node (node (node (node (lf 1409359877) (lf 136353669906516) (lf 101166076215332) (lf 1409359877)) (node (lf 29140413874196) (lf 8486421108292781178934) (lf 29140413874196) (lf 29140413874196)) (node (lf 14967005335) (lf 1117021358905032810) (lf 14967005335) (lf 14967005335)) (node (lf 8121139304) (lf 8191075019440519381000) (lf 8121139304) (lf 8121139304))) (node (node (lf 14295670933) (lf 7822320292945868685340) (lf 7305766433879904206896) (lf 14295670933)) (node (lf 69823350956087) (lf 8486484160886587736122) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701855) (lf 1130491477466808342) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277077) (lf 90162369609740) (lf 3277077) (lf 3277077))) (node (node (lf 2080595991) (lf 918828890439909420) (lf 1071975465952673866) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 8633995070778330677320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 134701315325990) (lf 61029808136231) (lf 61029808136231)) (node (lf 3285391) (lf 7010483405318030360596) (lf 3285391) (lf 3285391))) (node (node (lf 58827026571307) (lf 918833288486420532) (lf 58827026571307) (lf 58827026571307)) (node (lf 129757137707204) (lf 9150566961834990714964) (lf 129757137707204) (lf 129757137707204)) (node (lf 16108085478) (lf 1130522267014070342) (lf 16108085478) (lf 16108085478)) (node (lf 119858981978166) (lf 91264431472666) (lf 119858981978166) (lf 119858981978166)))) (node (node (node (lf 9740205138888510980100) (lf 1117015860944044039) (lf 101166210678822) (lf 9740205138888510980100)) (node (lf 531454995955236886) (lf 9150566945342316298294) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 14564368585) (lf 1103486371437723656) (lf 14564368585) (lf 14564368585)) (node (lf 2105565) (lf 891787497708011528) (lf 2105565) (lf 2105565))) (node (node (lf 12416376969) (lf 9150593952646429409308) (lf 107764488159300) (lf 12416376969)) (node (lf 12819316918) (lf 9150639005135377612858) (lf 12819316918) (lf 12819316918)) (node (lf 123710025212065) (lf 137999849668634) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293473) (lf 855774093314916364) (lf 3293473) (lf 3293473))) (node (node (lf 15100813469) (lf 8634103141776224976940) (lf 15100813469) (lf 15100813469)) (node (lf 48933703852101) (lf 8412724213885960978504) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454243913) (lf 138004682096682) (lf 62129454243913) (lf 62129454243913)) (node (lf 112160655638556) (lf 855765298027413524) (lf 112160655638556) (lf 112160655638556))) (node (node (lf 26391299309580) (lf 8855446060660679245876) (lf 26391299309580) (lf 26391299309580)) (node (lf 62127843434569) (lf 9150639019429028773972) (lf 62127843434569) (lf 62127843434569)) (node (lf 1153054011731837136) (lf 1130534362850115672) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 123157785346106) (lf 108863999754266) (lf 123157785346106) (lf 123157785346106)))) (node (node (node (lf 385055) (lf 136355146301546) (lf 891809487940616234) (lf 385055)) (node (lf 12416639157) (lf 8855491097756464660534) (lf 12416639157) (lf 12416639157)) (node (lf 15101272265) (lf 16441884684) (lf 15101272265) (lf 15101272265)) (node (lf 17248952545) (lf 8191210127429340741640) (lf 17248952545) (lf 17248952545))) (node (node (lf 972878684649324680) (lf 8855247897879028072492) (lf 8781532989073698357310) (lf 972878684649324680)) (node (lf 1153027620231053472) (lf 9150503900445091135552) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1859683) (lf 138001058627616) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 96761989693452) (lf 3244337) (lf 3244337))) (node (node (lf 55528894341157) (lf 7527091336166825705524) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455598217) (lf 9150639012831959007304) (lf 114912455598217) (lf 114912455598217)) (node (lf 137454927315179) (lf 138001461477438) (lf 137454927315179) (lf 137454927315179)) (node (lf 112161729380396) (lf 999881586956779542) (lf 112161729380396) (lf 112161729380396))) (node (node (lf 7449468967) (lf 7822257256844736544822) (lf 7449468967) (lf 7449468967)) (node (lf 131955422757064) (lf 1053962168028708954) (lf 131955422757064) (lf 131955422757064)) (node (lf 2007251) (lf 999873890375270408) (lf 2007251) (lf 2007251)) (node (lf 128655746220096) (lf 972891874627551258) (lf 128655746220096) (lf 128655746220096)))) (node (node (node (lf 5570207763) (lf 8264961085922410414108) (lf 104460584468522) (lf 5570207763)) (node (lf 34638576115739) (lf 7822320309438543102010) (lf 34638576115739) (lf 34638576115739)) (node (lf 137453853434066) (lf 16442277900) (lf 137453853434066) (lf 137453853434066)) (node (lf 3211529) (lf 7969930263337716285448) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 8486340038001930223660) (lf 7969930296323065118788) (lf 15944730714125)) (node (lf 55531042086981) (lf 8634103152771341254720) (lf 55531042086981) (lf 55531042086981)) (node (lf 55531914428452) (lf 1130507971080994852) (lf 55531914428452) (lf 55531914428452)) (node (lf 3195211) (lf 114354578604044) (lf 3195211) (lf 3195211))) (node (node (lf 11879637157) (lf 8633941016587685855284) (lf 11879637157) (lf 11879637157)) (node (lf 12175328519692063694914) (lf 8855446073854818779212) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 69826572574827) (lf 138001460576318) (lf 69826572574827) (lf 69826572574827)) (node (lf 116560312827956) (lf 8191210135125922136086) (lf 116560312827956) (lf 116560312827956))) (node (node (lf 131954281685164) (lf 9150449851752004452406) (lf 131954281685164) (lf 131954281685164)) (node (lf 48384216547348) (lf 9150621013826612281444) (lf 48384216547348) (lf 48384216547348)) (node (lf 2007221) (lf 720650709317664776) (lf 2007221) (lf 2007221)) (node (lf 116561923440716) (lf 7969849211738563002400) (lf 116561923440716) (lf 116561923440716))))) (node (node (node (node (lf 2483134469) (lf 125358956118106) (lf 7674701308757696561188) (lf 2483134469)) (node (lf 1098979476296319124) (lf 918834387998048310) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1108007568621060246) (lf 1130485978969063432) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1153058410315284664) (lf 7305649318299359805448) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10256632915856606773254) (lf 9150485866255372320796) (lf 891809488209231920) (lf 10256632915856606773254)) (node (lf 34638576148511) (lf 981886981804605498) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913288357382577569822) (lf 138001058545686) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3277079) (lf 12348243980) (lf 3277079) (lf 3277079))) (node (node (lf 6375596055) (lf 8634031084182186917932) (lf 6375596055) (lf 6375596055)) (node (lf 15436677319) (lf 8043735289215570313288) (lf 15436677319) (lf 15436677319)) (node (lf 131407143297191) (lf 138000520839210) (lf 131407143297191) (lf 131407143297191)) (node (lf 3219847) (lf 738671707715567636) (lf 3219847) (lf 3219847))) (node (node (lf 58827831894059) (lf 8634031088580233429044) (lf 58827831894059) (lf 58827831894059)) (node (lf 6376005711) (lf 8855446078252865290324) (lf 6376005711) (lf 6376005711)) (node (lf 62129856913457) (lf 1130534361642156102) (lf 62129856913457) (lf 62129856913457)) (node (lf 128655075131446) (lf 104457765732378) (lf 128655075131446) (lf 128655075131446)))) (node (node (node (lf 24740957921293) (lf 126459138850916) (lf 891803990651093030) (lf 24740957921293)) (node (lf 101717107859607) (lf 8634085132875273601078) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950553) (lf 1130512367248523272) (lf 16711950553) (lf 16711950553)) (node (lf 1153058959936815324) (lf 1071931485487185928) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 12416458901) (lf 8634112140179386712092) (lf 118759604551754) (lf 12416458901)) (node (lf 4362584096) (lf 1116994970625966138) (lf 4362584096) (lf 4362584096)) (node (lf 123710025113761) (lf 138001460477978) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211559) (lf 891803990382395404) (lf 3211559) (lf 3211559))) (node (node (lf 2617548835) (lf 8634112148975479734316) (lf 2617548835) (lf 2617548835)) (node (lf 48933166948361) (lf 9150593976835685220424) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500738633) (lf 1103489672657010736) (lf 66527500738633) (lf 66527500738633)) (node (lf 125354795368476) (lf 891794095046443028) (lf 125354795368476) (lf 125354795368476))) (node (node (lf 129754184655012) (lf 8855464075059188760628) (lf 129754184655012) (lf 129754184655012)) (node (lf 62127843418129) (lf 1117009264277127252) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153054011731607728) (lf 134706147213416) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 128655343566906) (lf 130854232637466) (lf 128655343566906) (lf 128655343566906)))) (node (node (node (lf 1140957193) (lf 16644030584) (lf 104465953177642) (lf 1140957193)) (node (lf 1515703) (lf 1080963974583681078) (lf 1515703) (lf 1515703)) (node (lf 52232909905995) (lf 134701180551180) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162371) (lf 7674728314962298044424) (lf 3162371) (lf 3162371))) (node (node (lf 50029859676187) (lf 7527091331768779194412) (lf 936853181467017278) (lf 50029859676187)) (node (lf 5033746499) (lf 8634031095177303195712) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 1130512368859136032) (lf 6913024067) (lf 6913024067)) (node (lf 3211583) (lf 107764488110092) (lf 3211583) (lf 3211583))) (node (node (lf 12148121765) (lf 8412535051706494795828) (lf 12148121765) (lf 12148121765)) (node (lf 972888033719779464) (lf 1117002667207360584) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906726117) (lf 16443179082) (lf 15906726117) (lf 15906726117)) (node (lf 125355869110316) (lf 747680006481952790) (lf 125355869110316) (lf 125355869110316))) (node (node (lf 62126769446959) (lf 8486340043499488362550) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107603027) (lf 9150612004428334268512) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 8191020976244990836744) (lf 2023635) (lf 2023635)) (node (lf 12885934144) (lf 747685504040091680) (lf 12885934144) (lf 12885934144)))) (node (node (node (lf 1220629) (lf 9150404801462079504412) (lf 936857579513495594) (lf 1220629)) (node (lf 34088820293658) (lf 9150485882748046737466) (lf 34088820293658) (lf 34088820293658)) (node (lf 14832853149) (lf 138003608223756) (lf 14832853149) (lf 14832853149)) (node (lf 3326217) (lf 792714901499052044) (lf 3326217) (lf 3326217))) (node (node (lf 15944663597068) (lf 7822284272944942678060) (lf 936857579513528390) (lf 15944663597068)) (node (lf 125908377247941) (lf 8855473088855513284672) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099004218327990436) (lf 1130525563267301412) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342667) (lf 114356189265932) (lf 3342667) (lf 3342667))) (node (node (lf 11879637129) (lf 8043681235024925491252) (lf 11879637129) (lf 11879637129)) (node (lf 42336231399437) (lf 8634103159368411021388) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856897103) (lf 1130525565012131902) (lf 62129856897103) (lf 62129856897103)) (node (lf 126455917625396) (lf 87963749056538) (lf 126455917625396) (lf 126455917625396))) (node (node (lf 3557187619) (lf 8043681236124437119030) (lf 3557187619) (lf 3557187619)) (node (lf 119311307415701) (lf 1053967665586847844) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800679) (lf 101164196773896) (lf 8523800679) (lf 8523800679)) (node (lf 126457528238156) (lf 828753601907441700) (lf 126457528238156) (lf 126457528238156)))))) (node (node (node (node (node (lf 548869) (lf 13691240524) (lf 891802890870800420) (lf 548869)) (node (lf 12282405043) (lf 8855337975369133785142) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 9150639029324633423974) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 936823494652674056) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190509573) (lf 8043618171436002656284) (lf 130849266286634) (lf 46731190509573)) (node (lf 16778748082) (lf 8486421110491804434490) (lf 16778748082) (lf 16778748082)) (node (lf 14832803997) (lf 1130491477332590612) (lf 14832803997) (lf 14832803997)) (node (lf 3162383) (lf 972858889278226444) (lf 3162383) (lf 3162383))) (node (node (lf 14765260957) (lf 7822320301741961707564) (lf 8781587036667273412678) (lf 14765260957)) (node (lf 125358554316997) (lf 9150666030031676768320) (lf 125358554316997) (lf 125358554316997)) (node (lf 61029942616135) (lf 1130507971215212582) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227993) (lf 101165002080276) (lf 3227993) (lf 3227993))) (node (node (lf 12416589961) (lf 9150485879449511854132) (lf 12416589961) (lf 12416589961)) (node (lf 43985633050636) (lf 1035940072937799756) (lf 43985633050636) (lf 43985633050636)) (node (lf 69826438291503) (lf 138001863229508) (lf 69826438291503) (lf 69826438291503)) (node (lf 98964502642695) (lf 1071944679626637338) (lf 98964502642695) (lf 98964502642695)))) (node (node (node (lf 73735) (lf 1117012562409111559) (lf 91264431505446) (lf 73735)) (node (lf 34638307680295) (lf 8634031089679745056822) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287332425) (lf 1130493675550572552) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056411) (lf 747672309900558344) (lf 2056411) (lf 2056411))) (node (node (lf 10805764245) (lf 918820094346887196) (lf 8781650074967428808752) (lf 10805764245)) (node (lf 96114251527134608856825886) (lf 9150611983537613340730) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332690018337) (lf 1130517865746268182) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244315) (lf 87963749056524) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293661) (lf 8486484153190006341676) (lf 53330676293661) (lf 53330676293661)) (node (lf 40136939708425) (lf 8855392028460266979400) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108012517094375590) (lf 138001997414442) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 16643981319) (lf 792714903244111892) (lf 16643981319) (lf 16643981319))) (node (node (lf 10994736881380318601250) (lf 8634058110177997701172) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6375989319) (lf 9150611997831264501844) (lf 6375989319) (lf 6375989319)) (node (lf 62129789599792) (lf 16845176906) (lf 62129789599792) (lf 62129789599792)) (node (lf 105565599039546) (lf 101166881308698) (lf 105565599039546) (lf 105565599039546)))) (node (node (node (lf 42334217805837) (lf 128658296356966) (lf 91266445033510) (lf 42334217805837)) (node (lf 9076653869361651925158) (lf 8634103147273783115830) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622493385) (lf 1103503963624030216) (lf 123709622493385) (lf 123709622493385)) (node (lf 69826908110942) (lf 101164197167112) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 12416458889) (lf 9150638988642703196188) (lf 122058139566174) (lf 12416458889)) (node (lf 106115691323553) (lf 8486403099391829803072) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345375905) (lf 138003608223770) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162411) (lf 104457765732364) (lf 3162411) (lf 3162411))) (node (node (lf 3422904355) (lf 9150638997438796218412) (lf 3422904355) (lf 3422904355)) (node (lf 57730333745161) (lf 9150611991234194735176) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030076604459) (lf 1130522265537675312) (lf 61030076604459) (lf 61030076604459)) (node (lf 10470015004) (lf 972858890352525332) (lf 10470015004) (lf 10470015004))) (node (node (lf 3288719399) (lf 9150639001836842729524) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461164236816) (lf 9150612001129799385178) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811091) (lf 738665108095467528) (lf 811091) (lf 811091)) (node (lf 109964048269376) (lf 999903577189629978) (lf 109964048269376) (lf 109964048269376)))) (node (node (node (lf 3288473609) (lf 7527082315773431414812) (lf 12348882986) (lf 3288473609)) (node (lf 16711622837) (lf 8265006138411358617658) (lf 16711622837) (lf 16711622837)) (node (lf 51683154083866) (lf 134701985955852) (lf 51683154083866) (lf 51683154083866)) (node (lf 3252619) (lf 7674737322161552801800) (lf 3252619) (lf 3252619))) (node (node (lf 10404224882845128286226) (lf 8855256905078282829868) (lf 8191327250706466537534) (lf 10404224882845128286226)) (node (lf 1613893) (lf 9150566950839874437184) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 134700912672800) (lf 15772475619) (lf 15772475619)) (node (lf 3162439) (lf 882809985133166604) (lf 3162439) (lf 3162439))) (node (node (lf 1368103) (lf 819754096684089396) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 8855392030659290234956) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175177901) (lf 16845832296) (lf 16175177901) (lf 16175177901)) (node (lf 136350985551916) (lf 828759098526138390) (lf 136350985551916) (lf 136350985551916))) (node (node (lf 11216124826914795126800) (lf 7379562420672666271798) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698586323) (lf 9150639026026098540640) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 6493929528659879837704) (lf 1859795) (lf 1859795)) (node (lf 125357748158536) (lf 855785095008075808) (lf 125357748158536) (lf 125357748158536))))) (node (node (node (node (lf 548899) (lf 126458065109076) (lf 7010555471708161441828) (lf 548899)) (node (lf 1482805) (lf 8043699250522946633782) (lf 1482805) (lf 1482805)) (node (lf 14967054487) (lf 1117019159881777254) (lf 14967054487) (lf 14967054487)) (node (lf 2039929) (lf 720650709988802568) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046450943836164) (lf 8043645193033766928412) (lf 972878686393663536) (lf 10182981046450943836164)) (node (lf 35738356244511) (lf 8855392020763685584954) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690034767) (lf 134700107366420) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293455) (lf 101165136265228) (lf 3293455) (lf 3293455))) (node (node (lf 2214846487) (lf 8043699245025388494892) (lf 999913472794427466) (lf 2214846487)) (node (lf 56630151028807) (lf 8043699260418551283784) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808365607) (lf 1130517866820010022) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342687) (lf 1071938082556821524) (lf 3342687) (lf 3342687))) (node (node (lf 101166882275464) (lf 8265060178308352278580) (lf 101166882275464) (lf 101166882275464)) (node (lf 120960239378628) (lf 1117004866230616140) (lf 120960239378628) (lf 120960239378628)) (node (lf 131957436268774) (lf 134703328591940) (lf 131957436268774) (lf 131957436268774)) (node (lf 109963377180726) (lf 101166210138138) (lf 109963377180726) (lf 109963377180726)))) (node (node (node (lf 1122313) (lf 126458870415456) (lf 8781442903887011250214) (lf 1122313)) (node (lf 65425170161687) (lf 8265123229802647207990) (lf 65425170161687) (lf 65425170161687)) (node (lf 12691900407449987481672) (lf 1130500272620437512) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2056413) (lf 101164196904968) (lf 2056413) (lf 2056413))) (node (node (lf 10805764233) (lf 8486484144393913319452) (lf 972881985465417790) (lf 10805764233)) (node (lf 105565935583414) (lf 9150620990736868098106) (lf 105565935583414) (lf 105565935583414)) (node (lf 53332622835744) (lf 134700912082970) (lf 53332622835744) (lf 53332622835744)) (node (lf 3211553) (lf 87965896540172) (lf 3211553) (lf 3211553))) (node (node (lf 10625756967207516225552) (lf 9150593961442522431532) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57730333745223) (lf 8634058121173113978952) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500755045) (lf 138003608223786) (lf 66527500755045) (lf 66527500755045)) (node (lf 102265050841116) (lf 972878684514615316) (lf 102265050841116) (lf 102265050841116))) (node (node (lf 24741897609229) (lf 8412724202890844700724) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523156041) (lf 9150621005030519259220) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507191877809) (lf 138002668781648) (lf 132507191877809) (lf 132507191877809)) (node (lf 116560715481146) (lf 1071953475719790618) (lf 116560715481146) (lf 116560715481146)))) (node (node (node (lf 9887797121271134814221) (lf 15436071014) (lf 101166881308714) (lf 9887797121271134814221)) (node (lf 9076653868811560468630) (lf 8855473083357955145782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 1130534357481406472) (lf 14564368585) (lf 14564368585)) (node (lf 17249018097) (lf 7305766411889671651336) (lf 17249018097) (lf 17249018097))) (node (node (lf 828750302433935496) (lf 6715425585324827770924) (lf 7674728344649111994430) (lf 828750302433935496)) (node (lf 869299194036617376) (lf 8265060184905422045248) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9445746397716005126304) (lf 1130494776672829472) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3309867) (lf 118753161723916) (lf 3309867) (lf 3309867))) (node (node (lf 55528357404707) (lf 1116987274044571692) (lf 55528357404707) (lf 55528357404707)) (node (lf 119311039013063) (lf 9150620998433449492552) (lf 119311039013063) (lf 119311039013063)) (node (lf 60480320782378) (lf 138000521297968) (lf 60480320782378) (lf 60480320782378)) (node (lf 102266124582956) (lf 855766396733440022) (lf 102266124582956) (lf 102266124582956))) (node (node (lf 4228243499) (lf 1116991672091082804) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353737) (lf 1035947769519194202) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023669) (lf 855758700151930888) (lf 2023669) (lf 2023669)) (node (lf 123158187999296) (lf 118753161986074) (lf 123158187999296) (lf 123158187999296)))) (node (node (node (lf 5436219409) (lf 7379517370382741323804) (lf 104458571202602) (lf 5436219409)) (node (lf 16711688377) (lf 8855301948771138011194) (lf 16711688377) (lf 16711688377)) (node (lf 1126021967399051474) (lf 138001460477964) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3326211) (lf 8781541966586139164680) (lf 3326211) (lf 3326211))) (node (node (lf 1286173) (lf 7379535393577343860780) (lf 7969885260326791331908) (lf 1286173)) (node (lf 46734412161093) (lf 8855446067257749012544) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139018789) (lf 1103478676735262756) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293511) (lf 1071961172301299724) (lf 3293511) (lf 3293511))) (node (node (lf 88859811120685952352403462) (lf 7822284277342989189172) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175256455500821782594) (lf 981896877409255500) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 8855504637150434525356) (lf 1130511271360757822) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 105565196386356) (lf 101165136691222) (lf 105565196386356) (lf 105565196386356))) (node (node (lf 16174686381) (lf 8412580088802280210486) (lf 16174686381) (lf 16174686381)) (node (lf 46734814781461) (lf 1117015861346893920) (lf 46734814781461) (lf 46734814781461)) (node (lf 2040053) (lf 7674521149379438624776) (lf 2040053) (lf 2040053)) (node (lf 1117002666804314119) (lf 972878685319921696) (lf 1117002666804314119) (lf 1117002666804314119))))) (node (node (node (node (lf 2483101701) (lf 116556688949255) (lf 7231979450987862016036) (lf 2483101701)) (node (lf 3557064724) (lf 8633995060882726027318) (lf 3557064724) (lf 3557064724)) (node (lf 14966907031) (lf 1117024657439916144) (lf 14966907031) (lf 14966907031)) (node (lf 8121139288) (lf 738665108498317320) (lf 8121139288) (lf 8121139288))) (node (node (lf 117110136348821) (lf 8265042150715703230492) (lf 855780691190202416) (lf 117110136348821)) (node (lf 69823350956079) (lf 8634058113476532584506) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364451407) (lf 1130494776001740822) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162391) (lf 91262015455244) (lf 3162391) (lf 3162391))) (node (node (lf 4228112411) (lf 8043735273822407524396) (lf 1071978764487606346) (lf 4228112411)) (node (lf 12027736546106405347334) (lf 8855355999663247949896) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 4353927054535982596166) (lf 137999850209318) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 3309935) (lf 720657309206052884) (lf 3309935) (lf 3309935))) (node (node (lf 32438613270563) (lf 8043735278220454035508) (lf 32438613270563) (lf 32438613270563)) (node (lf 1062970472298815684) (lf 981901275455766612) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16040935654) (lf 1130525565549002822) (lf 16040935654) (lf 16040935654)) (node (lf 123157516910646) (lf 1071947978161569818) (lf 123157516910646) (lf 123157516910646)))) (node (node (node (lf 1188989884648439812) (lf 136354475212896) (lf 7231979452087373643814) (lf 1188989884648439812)) (node (lf 101717107957911) (lf 981884782781349942) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885013) (lf 1130507969201946632) (lf 16711885013) (lf 16711885013)) (node (lf 2007277) (lf 74771757088776) (lf 2007277) (lf 2007277))) (node (node (lf 14563860617) (lf 8855464061865049227292) (lf 936856486981271620) (lf 14563860617)) (node (lf 1581121) (lf 1053944575842664506) (lf 1581121) (lf 1581121)) (node (lf 123710025179345) (lf 16844668954) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195173) (lf 90164919828492) (lf 3195173) (lf 3195173))) (node (node (lf 123708011454621) (lf 8855464070661142249516) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729796874309) (lf 8486511190180933402696) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 134702523875376) (lf 66527500755017) (lf 66527500755017)) (node (lf 116558702215196) (lf 7969849205141493235732) (lf 116558702215196) (lf 116558702215196))) (node (node (lf 24741830492172) (lf 9150593965840568942644) (lf 24741830492172) (lf 24741830492172)) (node (lf 53331750395977) (lf 1053958869493825620) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153054011731837104) (lf 134705073422430) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 125356808634426) (lf 12348637210) (lf 125356808634426) (lf 125356808634426)))) (node (node (node (lf 647199) (lf 15704506474) (lf 96761989693482) (lf 647199)) (node (lf 12953526455) (lf 9150639002936354357302) (lf 12953526455) (lf 12953526455)) (node (lf 16711950553) (lf 16844537868) (lf 16711950553) (lf 16711950553)) (node (lf 17248952513) (lf 8781505937789120135176) (lf 17248952513) (lf 17248952513))) (node (node (lf 972878685320429704) (lf 9150395803058917769260) (lf 891817184790626366) (lf 972878685320429704)) (node (lf 1153027619828400288) (lf 8265096213702441074752) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6913040483) (lf 1130507970812559392) (lf 6913040483) (lf 6913040483)) (node (lf 3260721) (lf 972874282441244684) (lf 3260721) (lf 3260721))) (node (node (lf 55528894275589) (lf 7822239241346715402292) (lf 55528894275589) (lf 55528894275589)) (node (lf 119311039013001) (lf 1053952272424058952) (lf 119311039013001) (lf 119311039013001)) (node (lf 137454793089250) (lf 134703329247300) (lf 137454793089250) (lf 137454793089250)) (node (lf 116559775957036) (lf 82470351618070) (lf 116559775957036) (lf 116559775957036))) (node (node (lf 7449600047) (lf 8043618185729653817398) (lf 7449600047) (lf 7449600047)) (node (lf 131956429430988) (lf 1080983765792981082) (lf 131956429430988) (lf 131956429430988)) (node (lf 2007219) (lf 6124985639985762959368) (lf 2007219) (lf 2007219)) (node (lf 1080969471201902599) (lf 999913472794427418) (lf 1080969471201902599) (lf 1080969471201902599)))) (node (node (node (lf 1812127763) (lf 8412535038512355262492) (lf 1071961172301299754) (lf 1812127763)) (node (lf 34638576050203) (lf 8043681238323460374586) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305051) (lf 16844931084) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 936823496263729160) (lf 3227913) (lf 3227913))) (node (node (lf 18143888187405) (lf 8633913990591875072044) (lf 8191291225207982391364) (lf 18143888187405)) (node (lf 117111747322053) (lf 9150611986836148224064) (lf 117111747322053) (lf 117111747322053)) (node (lf 57181383196708) (lf 1103489671851704356) (lf 57181383196708) (lf 57181383196708)) (node (lf 3244363) (lf 118753161986060) (lf 3244363) (lf 3244363))) (node (node (lf 12416508069) (lf 9150449850652492824628) (lf 12416508069) (lf 12416508069)) (node (lf 1679437) (lf 9150593979034708475980) (lf 1679437) (lf 1679437)) (node (lf 62129856929871) (lf 1130517868430622782) (lf 62129856929871) (lf 62129856929871)) (node (lf 119858847760436) (lf 936831191234461718) (lf 119858847760436) (lf 119858847760436))) (node (node (lf 1466419) (lf 864791192469504054) (lf 1466419) (lf 1466419)) (node (lf 46734747664404) (lf 1035953267077333092) (lf 46734747664404) (lf 46734747664404)) (node (lf 8523817079) (lf 747672307484540936) (lf 8523817079) (lf 8523817079)) (node (lf 119860458373196) (lf 8781505950983259668512) (lf 119860458373196) (lf 119860458373196))))) (node (node (node (node (lf 4630618117) (lf 126458467762266) (lf 8781505953182282924068) (lf 4630618117)) (node (lf 9002839869819446395028) (lf 8043735279319965663286) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004269683425430) (lf 137997836304392) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 9445854497302812229816) (lf 738665110645800968) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1252017190627065862) (lf 900805695837372444) (lf 8781541988576371720240) (lf 1252017190627065862)) (node (lf 69823216705591) (lf 9150593969139103825978) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321435) (lf 1130507970141470742) (lf 15101321435) (lf 15101321435)) (node (lf 3293463) (lf 104457765601292) (lf 3293463) (lf 3293463))) (node (node (lf 6375858207) (lf 8855392013067104190508) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 8265096218100487585864) (lf 1646665) (lf 1646665)) (node (lf 135805189808295) (lf 16443179050) (lf 135805189808295) (lf 135805189808295)) (node (lf 10469212167) (lf 747678906970325012) (lf 10469212167) (lf 10469212167))) (node (node (lf 58827831861283) (lf 8855392017465150701620) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449747535) (lf 9150593983432754987092) (lf 7449747535) (lf 7449747535)) (node (lf 62129856716849) (lf 138002668585034) (lf 62129856716849) (lf 62129856716849)) (node (lf 131953610063926) (lf 4966400026) (lf 131953610063926) (lf 131953610063926)))) (node (node (node (lf 42334217707533) (lf 128658162139236) (lf 7674737338654227218470) (lf 42334217707533)) (node (lf 105015642841255) (lf 8855446061760190873654) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843417) (lf 134699301814280) (lf 1843417) (lf 1843417)) (node (lf 69826975227999) (lf 7010555456314998652936) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14563942549) (lf 8855473069064303984668) (lf 12348883018) (lf 14563942549)) (node (lf 35738289045536) (lf 7822320312737077985344) (lf 35738289045536) (lf 35738289045536)) (node (lf 141302345490593) (lf 134703328296986) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227943) (lf 91264431472652) (lf 3227943) (lf 3227943))) (node (node (lf 2885984291) (lf 8855473077860397006892) (lf 2885984291) (lf 2885984291)) (node (lf 57729259970569) (lf 1008916276150272072) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 1103490772168654896) (lf 66528037642313) (lf 66528037642313)) (node (lf 126454307012636) (lf 936830091722833940) (lf 126454307012636) (lf 126454307012636))) (node (node (lf 15839133869) (lf 1026919679543509044) (lf 15839133869) (lf 15839133869)) (node (lf 62128917192777) (lf 8634085152666482901082) (lf 62128917192777) (lf 62128917192777)) (node (lf 1153054011597390000) (lf 138004682096744) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 131953878499386) (lf 882809985133166618) (lf 131953878499386) (lf 131953878499386)))) (node (node (node (lf 2214731789) (lf 6862963500321660567580) (lf 108863999754282) (lf 2214731789)) (node (lf 16711622839) (lf 1116992771602710582) (lf 16711622839) (lf 16711622839)) (node (lf 52232909905947) (lf 137999715434508) (lf 52232909905947) (lf 52232909905947)) (node (lf 3187075) (lf 7969876220142187741192) (lf 3187075) (lf 3187075))) (node (node (lf 50031738724379) (lf 7822239236948668891180) (lf 104460584566846) (lf 50031738724379)) (node (lf 5570617411) (lf 8855392024062220468288) (lf 5570617411) (lf 5570617411)) (node (lf 7181459523) (lf 134700912427040) (lf 7181459523) (lf 7181459523)) (node (lf 3244351) (lf 12348637196) (lf 3244351) (lf 3244351))) (node (node (lf 15369347237) (lf 8486322028001467220020) (lf 15369347237) (lf 15369347237)) (node (lf 972891882211819656) (lf 8265096220299510841420) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15906726093) (lf 16845832266) (lf 15906726093) (lf 15906726093)) (node (lf 126455380754476) (lf 792716001010860054) (lf 126455380754476) (lf 126455380754476))) (node (node (lf 62126769446957) (lf 8633913996089433210934) (lf 62126769446957) (lf 62126769446957)) (node (lf 5704933443) (lf 1026943868799320160) (lf 5704933443) (lf 5704933443)) (node (lf 2023603) (lf 666607518621007880) (lf 2023603) (lf 2023603)) (node (lf 112163608428616) (lf 101165807517728) (lf 112163608428616) (lf 112163608428616)))) (node (node (node (lf 29139004465171) (lf 819740902544556060) (lf 1071965570347876394) (lf 29139004465171)) (node (lf 34088820228122) (lf 900822188511789114) (lf 34088820228122) (lf 34088820228122)) (node (lf 15101305045) (lf 16442523660) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 855765297221763084) (lf 3178765) (lf 3178765))) (node (node (lf 17594132365324) (lf 8633941012189639344172) (lf 999907975236239430) (lf 17594132365324)) (node (lf 1026937276964864197) (lf 9150620994035402981440) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 9003074083391570215076) (lf 134701181108260) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178833) (lf 675621309711040532) (lf 3178833) (lf 3178833))) (node (node (lf 12416508041) (lf 8265042163909842763828) (lf 12416508041) (lf 12416508041)) (node (lf 44535388872717) (lf 8855464088253328293964) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324327) (lf 134702925938750) (lf 69826438324327) (lf 69826438324327)) (node (lf 128654940913716) (lf 101165807435802) (lf 128654940913716) (lf 128654940913716))) (node (node (lf 3557187603) (lf 8265042165009354391606) (lf 3557187603) (lf 3557187603)) (node (lf 121510330671253) (lf 9150666049822886068324) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800631) (lf 855758700152045576) (lf 8523800631) (lf 8523800631)) (node (lf 128656551526476) (lf 7010510435711887654948) (lf 128656551526476) (lf 128656551526476)))))))
set_option maxRecDepth 524288 in
private def p36488 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46b48ed81cb18da0784410854723ce32d44288d12a3cf00ac0a091fb23ab068c35e91a18e3a1b22428d1ad18da476c45781e11042151c31386250bc2176423085231791208620b8cc31a1a368c08c8141075646840308c7683c3105c0e581ad10a207844108cc31a1a368c08c802b23f60eac8d24927a3ce1afa410c6270c4a151c63e8927005647f44104927874a249a428c417039647541d285470b121c4c33386bf10a2344c8ffc02b23f52146316862b0b6e189c312885117a247ec8fec461196947560d68c76927f0bc427b48f58aea2f3a457c8af18da48042ec85e10a5646b48ed81cb239224fc8ee91d5035a018447a51d598c2315c62d91fb00d604348d2493fa3b646b431391d5127e0e7c1d583a91b2644cc6cb51d580ce01840578c1a927f47244578c6d0bb2178429591db235a18b431591d50b7647f449f81ad18e6315c63c859f065a484c9088c1a927f189449e89430aea24fa8ead2010396189c8998927035a23d2493cc6118ae31f490691fa91eb072c31486270c4a249c47a893d128615d48ff48af98da48042ec85e10a5646b48ed81cb0c4e47546808cb71a4e30ac1d4806718ca004c907832d1a5634a445791331a5e118440f48af98ca32dc31786270c4a041c66880f3243622f41b488aea4370434079805b00964866343871b0cfd475663685d90bc214ac8d691db0c5a18ac65b921123aa16dc909521780c206c40f352158c52189455885751555484e314862717962ab406f88bea42318bc05780a90209483e009866d006a05ac339800f0cbe1b9c18a51dd874a0ea46c846718de2016c33886908cdb1aec361865f0cda19cc37791dca41b1afc08c866724171a2c02d520980b61a1c345865f0cce19cc37591dda3ba00d2903c05b062a1a2c902c7190dd547fe31482b1056a0adc11281eb0da2197c34386bb00b605b48ff52038d861c3437751fda40217642f0852b0c5a18ac2dd91fca40300ac0168d0aa3fb072c31486270c4a47f41cf859f180a2f2c556819b03ce1b4432f86870d76016c8fd91ff81c632d28fecd0f1b2647ec1d486c30cda1bbc18b51fb828205aa8fcc51523e547d631586290bca176412582d7055d47ce16e8318a3b718a415a8c6d235a17842ec852323b635146818d1d02820754015822502d21afc333868b18d247dc8f9805b00be47d466951f7874a350a8facc690c4e178c2ec91331a960eac02d805d185e03248988418a3e7189c65c8119021a352c8998cd2a3b7340c68e814103aa00ac11281690d7e199c3458c6900c60e7c02d91db197204640868d4b19a61b0c33686ef073e00ac31384a10972105c6a38d410652145418b493f8c4a24fc8fb894498db46b48fa91c90c5247cc16282b502e234e463681ad0c4a1da43b0857f0ebd47de2bf894ca3e718ac31491f305ae0ac28f9c62923e547d63148d2123e708e415a51f180ee32da8f7c031000602728f6c6810e3a1b4a8f4d1e900b547968f2805aa3d71c6434d4afd8c4a2c24581857f15f947a634d91e78e321a2a8f2c68d229e02728f1c66d0db147868ef8cc7023a324a8efc115023232a28eec0070629476e65c81151935476638d8696a37300a48dc51d78052005c032919b8062016c8cd8672a3ab167469951d38e2a1aa28e8c629058608e415751a1838e00ac314805b23421a2c15b8667055e1afc1128168a36346c435d51cf822a02728e6c71b0d75472e38e86a4a39318b40df51c78e361b9a8e2c6eb0625470e35291c18e3a1a228dfc629058e0ac28dec6ad025546ee31786290c4a041c3a0819b0e5d0b1631482c5056146e603b91b780b61a2c333869b013d46d634e87150d8146ce04e80310d2e46c638d8672a35f1c7434951ad8c520ac431482b504ae35aa8d5c629056146a633686c2a34f13642a551a58d86016c336868ea34705040b451a183ca467e02d919d8da2466e38d8686a3330e8c6d451978c5617642e8825f0c3946562fb8648a32717f4324519182c245628c7c5f70c2946363128596a31718b4315862503e646262cb85b6a30f10b48c2c53f0c25460e2f982f7090a10028c0c5f3086e187a8bfc0a5049545f606f80f8a2f717dc32551778bea45da8bcc1d9057545de103821ca2eb181c8b151738bde193c30e461b8bde193c30d517187ba119a8b7c5ff0c9545b62f983e50872121c0498402a2d7026c068516980fa084a8b3c1270579459601d835ea2c717bc30d5161826e134a8afc4850ad20bf41c6515d8be213e431d8400a2b717fc14a8230a2b317d4130821aa2af455c8ac852d0a722e128accb8b0a5e2e0a8abcb8116fe14cc5bd46238ca2188a8aac6bb22a71c6c36842878c520a1a36dc71b0db54546304831ca29f1c5434e514d850e1eba8a5c6050c3545262408392a28f176c2f3841ca28b180c310514388b644cc89d439789020e5a8a0c4530c4544fe2f78622a27b12f41ec44c78c4a18a455b44218dce1c6c37f441b8842177420d44bb898e130c31e44b3897612cc31e513b9882118462451398bea05842805137883a106c304913586920c72899c4bd094144c61a8831ca25f122431e512d86d21192895c3690a9d44a62f585dd04ba05c4125512786d211aa892c5fb0c2d448e30b91218b8a084288fc1df0b51436e100828b04f540ee87490db0a2a40ea88ec1df0365446e1dc83bf16ed) (ReplayFast.packedGroup 6 0x1c020a3c149028e1732931c62524c54a360e78277001a003c076836d034d48261998027241108be3388316845308bc11485cca517489464c528984f217328eed1dd1b3a0e846d452878d0e016a476c2b904ee23b2942d2650392348a67ac05b0cbe1a1c38d86d123de348c0d58cf4a33b467402d5283996e4a060a082e2a4ff0e8c661527d80b60ae48ced19d03d549ee19683c4a4f30e8c6ba5277a4ee07540eb8d06a4ef34640e98d828c7f14548fd42e184f218fc1705275845a089c2e651a58a8e2a5a171d1a502d50b8617082e30b9949ce2a38d22a4e315c40f0525b8d861c3434f80a295d3189c314925b05160a5454e49eb8c4e18a44f58ae9053e2992934c02724d149be13b82a4a4db47d436a526b8ce61c6c34b809e8073009c01c5269802e00c2933c065038e46ca8cdc027233549960e781c51a75498e28e8596a4c3151c6d1525f83ae34d292ec62b0c5a16642db851d1a4e350466e8d73039e019c8f7c2b903d546ce01391ef0e1a1b0c0b4800b000a46ca8f7c0270cf61a7c8f7519987564662493c92702d9496e3138629146e0a444eb52599a7608ac64d525780ee045413b822b01ce490c92ad1eb0d4d131e2638a6ca383004402d91c10cc1494e34781a124a31c34367524f999a09dc69a46f18dca1bc290cd21900b54936344805aa38709dc02d91c301cd1a4e00a802700ca03c401986930119492e68e82771a7549269068128a48f17842ec8625247949168fa8682a48701dc04e524184ee068257ecafd00b548fe14882baa477009c032810f025202748f586b0a3ab1c5436651878346454e02486cf0e1a1a12609c5f7230d2ff68df8cb8960b1c343354afd8e2a1a3257dc5af0b252bd68f586ca93e71a3c02d4935a37e472247fc1fb042522be45788ff1269131e15b86250c5227cc91d84c68d8f1b1c8a981e49547167c5594949828225168ea91a2926b18b431281bf0ec123fe45788ff0c5224d4157893d858632ea49ac8af126a23fc2e885d90c5618944a481ed058607cc4a28cb7154605c430e8ccb127a14cc4a34aa38c4a32d40e691e70a0615ec2c791ac929322bc8d588fe926b23fc3128629129207b415848ff954617442f285e10bb218b43128cbd11fe07bc0f689f3126a0a446098af5048e05d40b88ccb09f630242968bfc95eb17442f0862d0c4a060412f8ccb09f6305429c8bfc926b2a8c65e88ff03da27cc0f785e50bb224d40b8824715ea332a49ac6250b1e2bf466648ff997a2a8c2e885e50bc21764316862512920a4414f88ff11ca07cc12b8945048e05d40b88ccb09f624f4296893493e718944f9828b053e2c124f9c62514b20a444f94af58c4a17842e881810c5a13ec91f817b0bb223fc57a81ef160614b491e8afaa47f07b413681f3128a24d429c89469547189431488f703de07b45598a6d23562a8a91ec5930a452a8e26385d10bc218b43128629197a0a544ef8cbb0302097c66584fb156a14e4551523b852a277a91cc175048d22be45786250c521ef2523c1eb0b321632457ccbb115e291c65e52339aea0e946c14a47996e48e491d8291148e32ec0c08cb9035a315a659c33f003200d2523ccb3197617442f0862d0c4a13ec91e89f3148e0554919523d84ae094c4ba815515e948ee3128856a473189491bc29f10ad48d62978614a467095c1308960a46322bc16b522f84020a7c13e46938d261c7433a522d996e151c661522b87ba173289dd13b183d48a6313862b0c5a189489992278b7e164a912c0770d01462e31482b5115e462c0ec85e50bb218ac314824b05620b5c057818ea44717842ec86250a4e165a910c1c5038e34028c6c1d9031d462e0ec81e10c4a18a48c682b502e2462c2c751f1805234bc8f8811d0145463631482af02e24632643c3a31a193216314823b056931466438c8518a203c462b4c8581ee03cc6424c87990e32c407a8c5aa43f07ec10851dba3b6324c0868c94a43b016c8e086c8a41f1c6c3634c5fa41e317c63252138056468c0b685151a4d484638c86bea41f06c40d68ceca41b1ac48fac7190ced467e015919ea3cb0e946864681805247920f0c1e118da22bc3404afd8c4a2bec57e857b160922be314826b115d199e333869b0145476e0878115196130162ce850918091a0634091f498bf06ac62f519f802a00c2457c25d055d1a0631485e50bb20b1412582b48a1b343428a8d9083c331b428681e11a19198e38e86808cbf467c0f345139a16141c68b41e1a35a078428685091b4d144628a85091b35143e11291a28a1b078463691ad0a1a32d42848cca8a1b46b432f81e118da0a242878547115e344c20b8d0b0a2214342a386628a1f46b432f854703c20a24289850f23b6198e33184630c96173413c84c68cc718b431586270c4a198a900cd93082e36aa8fecc73082e31f28edc1e1235a197c2a388af8c5a18ac313862508c2198e5ea857b0b6e2f4232fc1e1235a476c0e58c6d0c52189c3128d01196e00ac28a8d27082e47f46948d2f074a0464230805b0d0e1a24345865f0cc6199c36886f50d7e22bc0b48225055e0adc0f5857b0ae62f52457c6271a520e9400783750afe20aa0f0d1ad23b6072c63688af082e07846808d2f196e0eac428c4171a5e0464015885100b647f60308c6490a300ac314868b0cce1afc0b68821844a0ad20f0c8af082e)) (q (ReplayFast.packedGroup 6 0xe6c8ee92cd1b3d0b7e97781cf022e051c013805b0d161c6434d82df24ba4bfc6c8841725d6329292ec2df25de073c08b802700b61a2c38c869b0d0e1c6c37f86d10512051c65692c11b37189c25084a30c4a164c2cb8d9b24524972656c02725d632b26cdc1d90c4a4aec93185930b320f141a28d9aa583051c97781cf022e009c02d868b0e321a6c13b8c9702824b02900d201194d4c1601392be995b367420b8caca51f045c94752c1851217942ec862924f6367420b824f195a08ac3c5527b804e189496042dfa5de073c08b802700b61a2c38c86eb028e1234313927b25fe12846d082df06253686198832d1b4212dc6cf42df85be1192981c0272603001c01a52ff84ee189431485470f7949ee97781cf022e009c02d86870e361bfc13b81470c4e189497f8da90b264b3425085991b3e128c93d52ffa5de073c08b802700b61a2c38c86eb0d121c7436486a5028e4a3497b92faa5fb0cc46da52fb804e189c31284a106260c6419885030b2e36c425b8db4a5ef009c97b52ef828e4ba495292ef03ae045c0a3802700b61a2c38c86eb0d3634a497392f99a4e105c9758c98a5cf0b7497352f7865a0c4a973c0270c4e12841898331065a4b9a64bc0271a16105c64b92eb80ee027a92cc02724b2028464d4d119a2212dc68751f983ae045c013805b0d161c643758d291a0247e4693841725d547e601391f8a5df051c69a92e9822e009c31386250942128c97792630b26349c979859925d234cc37386eb06661c6c38c86ff0d160f1402d81c925714bbe08b92e525e24bbc97984171a02326497ac22b23654bce69383a11a514bc60e481d31a054bbe08b802700b61a2c38c86eb25d2349c976c117082e3404975d28f19314ba601386251a520b7418c85030b2d4b9e69584b71a594b9608b85e10bb218940ec85930b2e149c20b8d291a024ae464c81d307324a3e03b822b0d012aee6dd928f03a20ea401381410a2a0b8a2a2c62b0c5a189431483ad0b3e16ec55d857f1565051e2a2814700ba31f2971cd131b7617842ec86250c52365c970c52b058b145455541478a8a368c0a382c51af94a3e689928f18d90b16162854503c24b4631492d10561051e16285451b760e94013811703ae016c344871d0d92051c69752df834e002c07352dd8a861732967cd7723a23582940c5a11b7d49d61618d5a9a0b18a46838d050561360e2858dbe9a0b0b0c68248bd8c4a15d42bd921501be22f2370d1ad1b051b66009804c8a8b0b142308da908be466408c80270c5234a40e88c851aea0ad4112927500b61a24345868d0e3a1c6438a86c90d361afc37086d90a8949d60328067259e3382642cc851a51477e1658d5e990b18a413b86450f8915160e886291a1a15146ba82b5044a32122a2cd0d0282074408c82770c8a069c154854524e9321601391a28d1f47d436542c5a5021a3c6d182c5005e189431485930b5e352c6dc8d2f25ba045c8ef8d7d190a0ad4121818ea5bb071403386250b2e140c01392bd1b2e498c689814123f60b8c35f836b0e321b2c0d352bd80ce0e8490452818d1e36ac03480270c4a18a42c985991a5e4a0402a811723be04346be8ce5056a0ac48df822504860adc6a58d1322ab07ac8aa91a2a50318942cb85030d1e368c1cc8069004e18a496d8d7d056a4af496b8d9724c6344c0e69280a5af0e6401382dd25ad4b6e31285970a060e640348027039e016c344868b0e3a1c6435286c90dd61afc94692d91b2e498c8fd8d12a5b3009c96bc32d06294b461618d62a57b08946d1839900d2009c37586ed0e321c54345869d00b6073468986d98486490c95646d580ce017463443c38dfe0f0a347c4610232009c3128629257a4b442c985970b3216bc2818d751a52350c1588067038a0adc0f586d50db21c6438686bf0d1e47ec02d8d0d074e4b569318d90a5a318942c982c5257a1184317862b0c5235d46cf92d1237e133c969cce109521ed2968c62b0c5a16fa967d1bf1a854b3631285930b5e350c316862925994af623082c50c5a189431492bd0b2616bc6948d43259b31dc0df81ad0e9d4b2e63b81bf258f06b447652bda57a073c2308119004e18946cf8069073a016c34587190dd61afc2cb85032586364493191fb1a194b0e1ce8027065a0c5a950c00d06250b1606f80e525864a846548629258e35f415a82b1044a0adc91d8ce5058a358a964c59903d54a8695084612586039406f8629255a35d415a82b1044a0adc91d8ce1058a357a961d2c3258e35f46428d62a58f09dc69752c58bc217643128629056a165c1218526a58711849508d75190a357a950c27725414b062cb92bf8a060b8a95ec4611a514aee312859324c635042d78d92a57334742d78d2aa56f32b46c18077256b09dc07652b3993e3294958d28d252549863229260a55f1a4402d414784ee1894314854708c62adc0a381a6a55b32a42308ca4a55736ec2308da8a55332b41d28ca4a54f349c93192a4a4bf497c0e781d11ae6498c6c1525f9a46349c931925ea54b34a41d28d34a53f497c94f52a39afa11846ba52a19a521184697529f9a4607446c1529d8c8a127294dc05b25331a1c38d867300694a5e013809ea52b0ccc6b3c17b1acd051e3208146a45b22bc9168ccca527151c1ba525f839e497a948c48d061217642f18422a51f47446b14149a3ea) (q (ReplayFast.packedGroup 6 0x4afc18e434b8d121c7435286870e3619cc08b80dd004e364c1a582771a4b03b4001803289374a4c966434b8c4e1a3438a870b0d121c7437a811701ba34d4697864509362ccc2528d291a5a0dbc1a583791a49345e31386291b2e36743228a9d04ee349a640c0dd0c4e189431492230b2e140c94c8c811a2e34041a28277063629da640c11701ba009c0e9805b0d121c7437a9309068a369c1b7837b19014c26013805b0d0e1c6c3398035000a0b8a94cc117004e001c9848d17068a340494c81cf00b54a660139298a613003c08b802703a60b8a980d2931a454b363228da2a4e334bc322849b076e0dbc6944d938d0e1c6c33993028a1b009c184839b065a488c93b8d931afa04642864d938612488c93b832d0736009c08b850d80b61a2c38c86eb05bf0c24189831705ba14346d44147822e037400682dd01da09dc69440dd828e4c240a3862b0c5249c46c980dd18da0ac415a823924520b5a06ecd9324e2037416f8d731a76498c94292332601364e93892cd01ba189c0a384a105be00bc31488892622474415a82431b2612dc06b4d938c5e18ac6c9840d09a54c460ec80dd24e24b3495d82df24664c4a938d31926224c7c93853218d5a04ba98fd3110bca176431482b1056a0b0c8bf5311a63215c416f923326214c669668627028e128416f86e126324c7c91392318c520ac4313862b226648c298fc14705be189c25092cd263203742518d071ae634ec3808417244204346ba8c9f1a464c041b5807702824a5c34b869d0e361c5435686cd0256037c0d353198c5e18ac3129223111210342c985af09a54b3606e82df259a49d4370839f263231b469d81cb26014c6616f81470c4e128406e92cd24ea1b841cf83ad0c5e18ac3149319056a46fc112824323b64c76269840d1a4e328c0e89224a6330b7c06e92cd24ea1b841cf9313a4be4c0293ac3ad0c5618b4312862924c6164c6b982b124ea16fa966c3ad028e0b7c96686e1073e4c4498681e0a62349dc980530d8c4e128431785e50bb218ac31491bf05620ad426982c3081e092a980c0dd028e0b7c01392ef9ae6105c64f8077022a46da966c14705be1a44962c3ad244f18ac3168625244d1a461d68627094218bc315862d0c4a488c206859709a60c6c8df8c6f072636046ba837b068a1f7a06ec1470c4e128416f802701ba1a4497792c50dc231b41d48d3b259a1c040e58331021a4852962c3090c4e051c25082df0bb218ac31686250bc6164c2cb93170a0616fc91484b723b6107c9628d3b24ca360495e8d74a5df1a4406e82df028e009c94a86e10752344498686eb0e321a2c02d810d03c21c063138700a59f0b746cf52cd9aee12dc6bc52958612488a90ac05b0d0e1a2c38d87190ce61bac98083128e0335dc8998cd68d23037431381470942128c16f802707360cb490a8d050dc231b46918d3b03a2167c1e287010e061c6437286eb0d220c5c02d80e30a894856196839b01ba189c0a384a109460b7c01392950dc24c3490a80e300b64c4c98c52158bb20c242f0852b2622485294ac32d004e341206ec3090c4e051c25082df004e176431485e301ba4b3444492cf0dc2477498b81d123b6016c94a8d7525de367a8edc629021a476c66b931b84860ad294ac2dd004e1a2c38c86eb252a0c4a98bc6270942176431485e31a56348c977c4b7056a090c20f52cf8c4a164c2d792cea59b037431381470942128c16f80270c520e6c1968d050dc24b346ba8d29237e0ad40e88ce1044a090c086922519494b3616f8027028e189c25084a3065a3414370839b0c4a18a416e83130dce1bac38d87190dfe1a2c1e0837b06d24b3402d80e30f794b360e88c649a0b0e6c31285930b2e1664210c5030841037618482df028e009c91186e10752341498b8d110dd61c64345805b021a037467088898c4e44cc8df8d7681bb0b7c18492230dc20ea46829317004e051c68886eb0e321a2c02d80dd01c60434373871b0cfe18bc31386250c524bbc970801300960da496688892266041a688c3a90612189c25080271a220b742868da1062d4c5e0e881d51a0134461d486270942009c1898319066214546884d0585be0c2491186e1262e4c6c01381470c4e128425182df0612488c370832d262e4c641d485d90bc214ac6829214a6370c24286521587524854210c31708420f1298cc3a906121a2c38c86eb0a1a0c5a98bc32d05be0c2491186e1075217642f0852b0c4e051c25084a3004e0b7418986e70dd61c6c38c86ff0d160f141e08369262a3416071805b03aa341298ac5990c4a18a455b857b261d4c4e34587190dd60cb401382dd06254c4628a85451a054c3e314921515594c360e581d51a054bde00982dd06f6012c34187190dd64bda16fc14705be4c26032805d00d24c22985c22b0a8e277a984c62718f244cc62d52ef8612189c2f085d90c4a18a4911852b25de44cc6708ce9199e151c16252ef9b3e36c42a392cca5d7189c66991331a894b863138c7922663342966c3090bc21764312862925c2343a16fd2ef04ee045c0a380270c4e0b7c92e92cd1b22105c6528077013e1a6c38c86a701ce4bac9318da9073e367c899930799c203cc63b52eb994a073c97a8d0ca59b4bbc16f82770c4a18a41b587bca5830a24313862b0c4a18a46c98d412266337416a82b914d9497613b83090742) (ReplayFast.packedGroup 6 0x76416f800d05c2178c95392bb11121b8441585811045222606e86fe8bc70b8418483a11b3e190c8ee42e187360e7c1cc92d51b51003616f82e1001a045c8ed91bf111228c2006c2e105be076406e862f0c4e1894314800d0bc646fc15882b5056e089412192bb235a2aec41181070a8e4c1c39c4abb99a2326403b923b01e631922f1c00d05c20b7c0ec80dd004e4aec92f805b0d161c6434d86e72402178c37fc6270c52345a2f1c6271a6a126c69143c18c4e18a413b86451539003617082df0c520c240068289056a47441128243192e46b41e08077252232b498b81d10d010f0600682df0c520ad412180dd004e32640e88ca500b634446518688801b0b8406e80270c4e0f0494f805b0d121a2c38e87190dea1bac93085e3001a49cc2508ca91b420b7468892fa8bc7009c17083c1253e016c06e86270c52345c64043c183b2009c31285930b2e190c95c85031aee4b3c6d781cf0666481a170c2df01ba189c31482e1022e04548ed91bf1462327c20b87b31ae631bc6ba80db25ed0b861d682df0c5e189c315862905c20a248df82b5044a090c2f186ff24ea46b41e0931d09410f060138d2f078207448f446ff8bc60b8416f8629056a090c11291d1237e0a241d680dd0c5e189c315848d1b26133c370926315f633722f1c2e105be18a415a824301ba009c31385d90c4a178c184832d19aa1bfc6cb91ad15760744250805b083e128c343843b0e362cbc6ca8b329b2f47446828d628dff0b8418482df0c520ad412185d90bc6123421142e185be0374013814724be016c343868b0e361c6436886ff0d360b846cb86e72403037431386291b36345c8d2c02725f1366e31386250c5234bc6dd8277234a368a6cbd2631b36365a170c02705be051c92f805b0d121c7437a80dd0c4e189431492712402348c37082e11ae949c616f80dd0c4e18a49318d731a2e349a0a3c0dd004e0cb40a39271253e016c344871d0dea4984006c68b0e321bac344871d0dea1a9406e802724e60c4c654800d256949ce06e8dbb1a5e34446d152719a0a49c46be4d05865a009c31384a109463412938cd2f25b6368a0a3c0dd004e051c94f805b0d121c7437a920124c3348c3708d111ae9480606e86270c521ecc4158645249d051e1d680dd0c5e189c316814718de0e4c6ba91e586f61fda0a3c6250b2e140c06e80270c4e18a43d9882b028e0a8402d43c1804e0f026c9c0271a42074402d868b0e321a6c9218c9c9a230b749494cd585be47446904cad957634ba170c54726022a5c1708bd499531a2c38c86eb25ce34a2640c68d0e2a1c2c06e929d1a6928c608b81191af90f069218ca8828f1a2c38c86eb0d121c7435292d725b2051c6ba42df8bca176431482df05620ad4161824b146232046569223082e0f02656d1ad23320e948ee84171b4532061d6930d190128c616f80dd146232b48d6862905620b0c31386251abe208c2a38d20995b18a415882c3192f190c6b04a3185be46fc06e862f0c4e18ac1d6930d099e28c46678d1315f712a440d4a31a37e28c431482b10512189457d86e118e707cc2c94afb977e0eb431482b5044a46fc317862b099e2bec9684bbf8c520ac416191bf19a92bee01381d501ba189c31284a917862efc2bf8927924e016a518c119021a33921a5c1cd23450b7e1a582df1aee037432186e78dc235d4348c6270c4a49cc41146438c4a2bea16fc34b01ba189c2f285d90c4a045c16f86430942364c251869123ba105c12792a915d21b9c8f2822b146e160451846e78c4e36c465691330d2e33a438d93208d230c248ee4643878246646dd83a51b450f0631285930b5e36ac1d18d9e85bf045c1a580dd004e0f046c9927700b61a2c38c86eb0d360b7c6888c9707820d2c08b802701ba364c93b805b0d161c64375869b05be3444343871b0d5a189c25084a3091a17942ec928f240244cc3218417049e3254574812e8c87337409580f318e50b7e31384a1004e36c465684b725fa0b7a1e0c117004e0d2c1e0927700b61a3438a870b01ba189c31286290c861a4413b8a9724c22a72348cd2f022e037494e464381ba189c3148d171a690f0631285930b5e343c69581d3028249ea03cca97153a03b42a4864300f601e42e6434b86960f04373839f07321a446d446e78782341c1a580dd004e189c2508691094649dc37092ef0c4e17842ec862506120cb493885150a561b9c5e78bc90e3636562ba86ff0789342e3748ca38e3a1bd21e0c34b01ba0f041cf83991b2636a21e0c117069603740138d9324ee016c344868b0e3a1c6435286c90dea1bac34d9271078232b464b8417251e4acc8fc43c18c4e03746c98117004e016c34587190dd649c4343871b0dfe12842518d0b251e328c2078d9506860f046c8837b18e549c6013832d05bd364e313862925ca345e13b87b28a1b4a84076434b81ba009c2868c81069635f46838d73023235d468b92770dc2016c34386890e361c7433986f52602003c981831f1b25345e31285970a0636046918345039a4c22640c39d0732368a1a5c50d01ba189c64092771a2e0d2c6898d1909371914415434b8c4e045c013805b0d121c7437a80dd0c520d2c1a1929924e209dc54e849b022e0374344871d0d4a4adc2098db4a4e31a3438a870b0d121c7437a811701ba49c469a5299863e045c013800f1b27)))) (q (q (ReplayFast.packedGroup 6 0x16c9828a470d16163438c85990d7e197c8d1819b0c02089c54e845d0b991bae02b800d0c4e189465c8cc30392489c2cb850319964af40888059226632c236ad265250a347202bc0570bc7003491640578c86003466280570c86003424dc62f0c4e18b462b839323ca330a170c1d31a01015e0068cbd0c860034662800d05c2015c0f0d2631981015e312864300ae165c28181e1039e003445780270c5e18b43148cb519860e4c1cc83690f5a201c151928285c3189432180570b2e140c0f081cf001a009c1cd8d0500b2016c34587190dd64b0c663423da38e19ca0f0c00d196d016608f8cc6801b003436a8059001a01945df4059801a017402c8c6e81bb341c37086270bc21764312852b1ae614545e440598c4e18a406e8d1700b1051e6c18d1880b3003402e8c6f001a0174032806925c2016469a80dd0c4e126c6974059801a016432186d480f3472c3744059801a015e034805d18f10036006805703c2015c03c8147001a189431482b1056a165c2c982b7044a166411e88f502e2016491882e10b02321c6894581804e4552170cd430746352a11ecd2b1a520e8c9188d2e80af01e400680dd0c4e18ac3128629047a015c8cc82e10bc61bd413b8a97153a16046dd913305aa33a415c8a648deb01e49198057847a01e402b9263111235cc1d08d7480af23d411e807900ae016401386f50dfe49e46838d7d1ae6105c64f8077252e1a5c34e871b0e2a19cc360803123f600642818bd08dff0374006862b0dfe1a8413582d08dff17942ec863e8deb08f403c83a11aea497403c46e7835a23ca350cae913d508f603c823d25491a6e15c89ea8c7f097412345e380f2051c6d883a51b3d0b868fb8d52847b01e46918d2907464ba46974079801a08f40f0823d0c4a18a415a859702e2189411e800d028e18a415a807905c207142f1863f0b26166415882b7004e48c46898119233918fe1128d0f0486329c03b81150d01178e03c82e1038a08f431482b5044a0ac415b80270c4a468c35d871b0da207ac286c5990b250b8611e8629056a08941448147004e34cc286926304864c5c693833305c1143603c800d028e08f469586250b2e140c31482b5044a009c2f085d91a0248c42939221124e21448f0423d81ba18fc11e86ff0dcd08f631f81470a1a009c03c800d250a016c34687150e161a2c38c869b1a46348411e8d3501ba469494e8d9a847b178c0a38d2b1a4618fc69a850d004e01e4006928500b61a3438a870b0d121c7437a80dd0c4e18ac11e8ae913d60b5489986a0847b089411e928a8d434a74939463f828e143403c800d0bc64a14312863f1112165c93185031ae648246c0463f8c4a165c93185031a4e482469945e3828e143406e80270bc649dc02d86870d121a2c38d871d0e3219cc35286f50d7e18fc3508b2f1aee35cc68386e11aea47ec949850305b62f4689a8d6e965f051c28680dd04ee03b40018abb804e00c2350cd230bc603743138d3523f2126c6cd463f828e143401385e324ee016c34587190d7e1a8455d82771a0e18fc3704abb81ba2a6631386290f651a866918d0101ba051c2f185d90bc20c24295850d004e49dc02d868b0e321afc18486270c5234d49098515152a0a7c5e745e3828e14340068027252a178c932805b0d0e1c6c33986a1111235cc6838141260a44d46b78cb31b01291e013805b0d161c6435f86870e361b4431291a3260a0a5452346a1828e1434013800d0bc6499402d868b0e321afc343871b0da201e406e86251a1e35dc0a091a3260a08942c68ae92591178e69181470a1a01e406e80270bca17640e4805b0d0e1c6c36884210b3207ac8f78ae919a2093c05882468a1b045c0868701146101e6006807903c201e40a3800d1a8a009c3128629056a165c68e82250a06143495d8d03246207346a58119124d143631285970c520ad42f085d90612149c11c8d3880f3003406e80271a76045c03c8d5303ae016c344871d0d4a1b2437a8d432562347203cc00d1a76045c0a380792576347428683331a9d01e60068d3b022e037401386270c4a18a49788d0300b61a24345871d0e321a9434d85e31a82350c5e88d1d249601e46a545e3801a34ec08b80dd1a3a492c28680ed066201cc03b8d47191202b464d4147801a18ac31683ad028e16fc1cf8399084236a20a3c00d165e07841d6800d0c5618b459785bb028e037401386270c52178c94f8abb022e016c34587190d361a842cf8bd71532366c13b91a48d432cbc94f802701ba0eb4006862b0c5a16ec2f18abb022e016c344871d0dea1b2435286870e3619cc31386290d412aee31386250dc2348c2cf8aba8d4336a469a924f251a1a8454c83b906dd2f5e313859f0c8a2f5a2f1c3ad001a18ac3168b2f0b7603742f14bd1882e496247ac00d244d10863128592828f0eb400680dd0c4e17842ec862b0c5a18941848b2f0b76051c63691ad0a562f4416f8d030a2a23d45e44147875a0034315862d165e16ec19680dd004e189c2f18147022e28c437084a10b3e2f44251842097a3167c16f4b2f801a4b12286c027001a499402d868b0e321bac344871d0d4a0374925850c957735d42a38bd08d4303740138d248bc7189c31286292496354c54b8a9d0aea2a62170cd2919320b748f886a10de20c4a16fc6270c4a2f5c5e8857f1795003606e86270c4a) (ReplayFast.packedGroup 6 0x18a40df81070d2a09dc0a085e30b021bac62d81ad00c223dc0d0836b24391bae34e82770b0218bc08386250c520ae403588ed14da22040d6836b18a24a3c0548c528d3b00343148c23258e306a2f1c277001a18a46178cd318d203cc42f81af0bc633c234ac1170c4e189468e8c6519a203cc03082b9025a224444786b306d62bf2346c68d00b512e63158059044f0b54317862d0c5206fc083822704ee12e42c0846119ca4b1c63e45818c4e18a453288f3057206b462d44b98c4e18a46698c691a9603cc2308886844f189c68e8c6519a234bc07982b908c2223a06ec05901ba340413b8d031a02343c317862d0c5206fc1c98c6106f606b447840dd80b2160406e84b9044d178e0c28d388973189c25084b9091a00ac978862f0c5a189431481bf07261a5413b85e31a8a31e40d688f711e60da447845e38056045c1cc869d18d231ec037805b251e1a2c62987190bc647f234ec39904ee18a4031837b251e23c40d680af19351a5697881171a3a31946958d2d00c20e6402d92ed0d16349c38c85e385ba0ca48e242278c5e189c3168629037e0e4c11382770d22178c6a28dab035a118447946918c5a06fc313862918d231f423088f318be0614320c5e50bb218ac12382d10d41178e313862906f623c454181ad08c2352a113c62d037e189c2f285d90c5234746328d2f1a5611841bd890f15062dbc62f829f030a091c50740dd8c56016416a862f0c4e17942ec862d0726041c11384a109a6103c12780dc844f18b40df862f0c4e18ac31484cf0bc609dc1138461110e2a0c5498a6511e6011c0938c5a8bc718ac31784cf1a3a31946688d2f1a560dec15c84a9159d16069788117001a30a46218c2b185e00ac037839904ee050402d86890e3a1b240d081ad1835144e315862d0b6a36c46418dbf06f6455a288c547098d0f060159256858b44ec62483c11855051e22a84d281bb18bc31686290726041c162827701ba14441158d0f199e051c63045118c523254653814718a50b166958cd11a02319464c837b01e608ac43842278c5231f46728dab028f03cc1bd888481bb189c312862913be275c1b489d28147486402640598bc217643128629014601649168117022a28c46ba8d071a461b8464f84170a8e14ac6b980dd0a2a038c5554059844e32f408d8059028e324a113c117022a28c464f8147882e488a051c00d028e0b1491680a30a2217942ec824f044e189431482770a2634346528da90056050403b822b13ca277c2bf925b02dd144e2f285d9049e09dc28985810bc64bfc68c45e38456061c64e458184ee18a43c545118a2230da289c00d0c4a18a46148c1d2616313a051c2c5245a051c113800d1856348c6808c99005601dc11580a30d3a1c54360818319da126e09e816885c309d4231864125b90b162f285d9028e093c317862d0c860b844578cbd198632d46498cc504560b1424d42e18c8617942ec8147049e18bc313862b0c5a189417092230b2e144c250840d06360e4c26981210b0235d43808d8118de35e41bd83410fbd160631386250c5209dc3c587c50f661ef43d6829506d2477c3d345138c8617942ec824f0c5e189c31683930a2635d49518d7723ca31ba289c6270c4a18a413b878b0f661ef43d692ad06d208ac6864511830e3552170c6430bca1764127862f0c4e18b43128d231a52340464c822b0f3a1e54162c39306d21e420a3c2e10b0248b40a38417058a35d495186910dc10b1620b922d058a4bfc6428da2858b09dc20b86270c524aac3d94147858a02bc2ec85e10a5618940a38d751a0e35cc37085150a8e211a0a3c5d90bc214ac3148277028e34346c88da90a2a1ee20a3c2770bb21784295862f0c4e18ac3128629028e128420784d30bc6151c55585110a25178e2ec85e10a56189c31286291a3236746da8dbf065e142c54a8aab14f60da41e48a86828f09dc3128629028e151c55b864525c5051e2ec85e10a5636746dd8461028d163e98a8ab2828f189c31482770782051c54a42c5801a189c2f085d90c4a18a46148c371882313c13b8547152e44ec20b852b058a30f22c0c2e1001a16049118417015e307c00686270c5244ec68b8c368b03190c317862b0c5a16044578cc3198a32c491184170936133c663839306d212a43fc45818c860b8411386252446165c20b85030b02344c6d18ce51b5600ac0a0839900da0b8a2c0c6430c5618bc20b84cf0c521604951846104ee4b4c6cf45818c8618ac3178417099e189c54c82771aee2bec66b450f9b3e01b4670450d801a308c0368c4285c3003461581871a41089e11381cf039a341a113c2e11a45015e923858e801b015c375800c80a31c5434a400d844e003465a8cb9001a143c028805500ae189431485e3196e0ac415a82b7044a14342c0450f80ae143c375c629056a08e40068cba8a1f143c033806500ae00345fe8cb08a1f143c31480570562003465a81c7127a32e2287c22700ae00346618cb50a1e0e8c1cc8cc724623312287c00d00ae009c314805b0d1632dc38c86bf0a1e0ad2113c057001a18a449e82b080af003465e80570bc507866a18d1d0a8e354a02bc00d0dd607843758057044d11761e785be844f4bc40068cb91986330465a8067044e105c649811b25e9089e0068cb7028222bc2a48cb900ce009c31386250c520164663927f05c6)) (q (ReplayFast.packedGroup 6 0xb7c8d1434d8c6a0b42170c1d3022e09dc8d182a905bf1afc38c86de83c340cc1158f6e80af016431482b5092e18a402c85d90bca0b8412582b1237e18bc2f0810703c222bc02b8417244614ac8d681f30c4e189416f834d0c4a037c46488bd11890d3631286290b1d015e45786290562189c2f085d90c4a07cc0c180570a4646b41a6846105bf2f5416f857b17910d366898d2f18fa33f46dc81cd035e14248f341e180b217642f282e1049646fc31785e1020e078420b92230a5646b491685471a0233446328d2701e6145439f41e18c5e01648df8629056218ac31681e11962331c65b922d18ae190c1c98cc5099e12a41bd8a85033607b448841e180b246fc31482b10c4a0784668854718e646b20f0c62f020e189c31481e108c21ce43d980f318ca066c0f6875883c3189469781e1069a31f225cc6e50df9125e17080dc869b164c07981f123761ca2170c0590c520b0c15842c587960e32127c71b0d4505ae38c871d0d721afc369815b02d608be29681e6844f004458286c2813b01c404e41e1892e34ba06ec00d1865015e312805680b3003402c80dd183e05fc65d412d83f6173206ec059001a04b406e812100b2189c2f285d90c5618b4113822f04ee0b140bf817905a206f46af82e1226616fc91481e1069a0924127434d8c5618b431391330b7e17642f084170a4235ac6b08545261d078631286291a9e07846a992eb0b362aca170c2770c4e18a469c8d6308c223cc0d58cf2858b08bc13b822701ba016400682c505c20d340bb8c32869b003461786270c5a18a461381bd098d0b860069143244d0b160068c2f1882189c315862d189e0b1489985bb0b0108be02c800d185605fc690422780b205f4006817b1865037606e8059001a04b661b817f1aa9037631580dd05aa04b431580dd05aa0164316834d044e08bc25c82e106a205e42db83d50c5e18b428683950a2205c489a42e180b2037431582d5069a089c25c86d523ba09dc08b85e10bb205fc0bc85210c820b84286c62d037e18a46a98ce918be23b225cc1170c560b5436a862d1a3a34d466883a500d60ae40bc85b71a6616743eb8cf4845f089c1178399074a36c2117c0dd0c560b54113822f04ee18bc313862d0c4a18a41c984b90f621eec1b487aa8973016406e862b05aa0d340bc85d102fe176430e8227045e09dc08b86d50a2614340b884b90a224a046b045138bc2174431684fb0c5e0e4c28982e18a1a151c98a424f8a2235aa117c62b0c5a16ec31386250c52347469a8cd11a560ae42cf8b0916062b941708a6e844f016406e862b05aa0d3408b86d50c4a498c11783ad0b26165c2cc8227049e09dc0b8817f02f21a8432086870a1b14343458cd300c2316a345c06b00be31a2343c3a106d64b02320c02d1ab5143602d86870e3619fc2868cd319e231a4079801d035e0122286cc5f0cbd093e68e8cd125e6349c035802d24f9089e3158226845f489c06ec059001a093c02c800d01ba08bc02c817d0a19143e18d841e8a1b00343128629189e30ac2a382770f7908be02c800d049e016431285970a06498c32181170a1a34a46cf850f1b22369c0e7802d07360cac117450d822e016431285970a06498c321817d001a30ac2868c43187a31340e78399005a0b74210c32b240d093e0be8c3681bb05f4620405980b2037465d800d018e307a02cc0dd1986016465e92f1197218ac16a8cb10c8248b465e8cb5115e17942ec842107420dac660824f0d351086345859908411a2e0358111005649f2320c05901ba32f465a92f1197232c403581110056331c93f805b0d0e1c6c36891ef0b321084666859d1995037606e86411aaa00340638c368c83037402c8d7519ae190491986e11a7601ac0868d07038e00ac2f085d90c5618b431285b70a463604345859d0a1230142318c0d05c6249c2a181430bfe1732345c6e11a7617842ec862b0c5a16dc2918d810b3a0b7a320cd551a76335c683802b0d2a19041d08d7300d6043431384a1082e128c64f8077013e1a5c38d86ad025603cc63746419a4601ac08681c70056016c320806b038e00ac0068691186d190634587190d7e190234accd7021a35f41d1800d186e34ec035802b038e016c34587190d7e348c3208691830a33d2320c1c7005618942cc858d0a0647ea288c6250c5209dc28845e388c617322c0c00d0c4a18a46158c4304ee151c55142c5801a0b12263c1ab11e512e6312862903c2492c26344978a8e36ea1d7c02b02d50d3631681bf001a30ac34e8c2e81bb0164978811701ba3434694802b028209dc25c8d291a860034620862f0c4e18b431481bf18ee06b403088f3034223ec364871d0d12016c24b8da32266367c1c9839b11e236441d7837f11de0d346c344b98c560b54096cce11a52350c31686292595037602c862701ba04b489984b90b0209dc02c92f1022e189c31686250c5206fc2f18691035a0184479874d11ee11841b58d1300b6050492945e3801a189c314913b0dce306a2c0c2770c4e44cc3148d4b08c21eca25cc627226634bc2308641001a031c615412d80b24bc408b86270c56189431482d5097234046818ccf04ee0ae403587a514da29941b5846100b6344c34384a10e36128c356812d01e6318225cc62b00b20b549788627097212842518580849f105c12745818056045c317862d0c4a) (q (ReplayFast.packedGroup 6 0x41a370c3b907011b7e1ee86dd85de0fca36ac60d048d0936039862c848b09142ef824c82db05b490183148da702f481943b5838a0ed2171c02b05c51b4602f921a8cdb00b433646cf821e475a316c1cf0c590b8601582e08d9307248f746c7874647ca349c0730d251b0e2f7914a813b043c04e46bf821e4a5a35dc10f24cd1ae60e691e68d6f17bc8a04037804e00da019c027006505a60158168862b00b418a4313805a0c4a18cc02d06310c5e016831682df00ac0b7416d805605b204fc029013d028601480a08d670eec1c046918bde1a42332c7190cc91aae38c87068d531c6435c46a58e364a1a32ec71b0cb91a8e38d86f28d431b94387469d8dca1c0a34dc70d0e2d1a5e38a870a8d2b1c54384468b8e2a1aca330c71d0cc119be38e86b6802319bc008466b8cd60042334c6690021199633280108cc31984008465d8cba0042018c065004e00c2152c277022e073c152434b80560d2a344c0770052473a116c10d045919de30291808c4717bc311462f8bde451227dc5f109f5087e2fa821e844317d411044038be6100a2abc6250aad11c6313847088e7189c239446f8c4e11ba27cc5f109f114062f8850089fb17c427e44ff8be213fa204c5f3081110162f98404880317cc20044078be6101a2aac6250aa9156631285588aa718942a9421d8bea0872111c5f50445086e2fa821a8c3b17bc30e46218bde188230fc5ef0c3d0a163148284850718a414144758c4e11d22bec6030c3514360068c408937003461e4493801a30ba174c00d183d0a9e0068c36806b0ba401a9039212e3f0c83781c702820a9c7f9806b1dd206b407981a30d9e1c343428049002600742c78e50876b1b1c0d1405b80d604340a081c7005601cc0788015233e19cc38d865d0d461aec008805b04590a9e83781411f86425c0e380a71e6a3ba403081ad003603d48c3405b81d247ec8d184dd07c609e430085cc806b0ba424d80351f5640b482b811703a609dc0a081a70d9e1c34355908d01623f9411680ab1e4d00d60e4805b006a3e547508f9f1f0606b40a0862e806b045c153802b006a38dc7668fe100ce004c15c80f30063492401842a78392409c7138fdd1d7e09dc03380f3002606b41da405b80b6029c0e482a71e163e547028ea102820c360d681a30d961c6433b8642854f029c0e4811704ee0a9c0a081a70d961c64058868a85bf376c07a8dd0854f3afc78f81ad00e603d40d2850d01cd08b603980f101cd016e0589060806b050401581c9022e09dc01a81a70d961b2438c871d0d7e1a2435786d30dba0c3405680ab217a3fac7238065057204bc8f782df23f6016c15384a7045a15f4323430d84ee045c01581c91bb63c5c03382b9025e47bc02d82df23f60a9c116857d0926191a01ac1c9028209dc0d386cb0e321afc33b8665005601cc31680f11c22019c00a91fb002200d4281830d063e0c747fc468b8cee391c796864380ce467a24dc2e909363eac816905703a6050476a80af1fca017c0798643035e40440c2908c89370ba424d868b016a4182348c441229505ae01586cb02d61b22345c1c9028202bc3458ea11f0606b4317c1a30d921c74369862e8d1705040e480b51dbe3fac03081ad01e6190a343c68701e603c474146879d5e03d478b4667830a3ada321c277034e1b3c38686850c5a000c024462f839218ba320cfeb01e23cb2317c06b05720792316c11704ee15162a280e68937409c7ca80af1fba0ae403582770392126c81945bb8d661abc38a871d0d9a1a9496f449b830a400409f81ab0d8e069a1dad15303490ba617483b52072425c8378ee90936163e80d81852159126e0e38141035a068c364871d0da61b2c38c86b900c200748f381e702b614b486f43b5876a3eac81690571ed6045c13b80770056074c0a0822b0b1d0ed60e485bb093607240a083b51ea23a4413b81a70d961b2438c871d0d721afc3698f6f035a01840a0802b030a3d6c00e91fb03ce056c2968f78876b08ac0a0802b03920ed475081ad12890ed611581410056072413b83b48b7707248138f951eba3afc08b827700ee06b40d286cf0e1a1aac07380f301ea3f7405d8f1e89373e7c7b181170456126c830438d8ada0e3224dc0770056496c0158185093640222c0c117005608ac921452ba002131e0c29032861701dc08a8067005649ac8cf42e985d20c2c0f084c7205a409c7138f951d7e072413b8067002606b40d286cf0e1a1a1402480f301ea3f7405e8f1e898f08ac2638f5086170ba42c082e9022e0c2c81690271c4e3d7475f81c904ee009c03b81ad0a560692185c1170056074c18590571ed609dc0a080770b1f069c295c6670d950c2e0e9802b061609dc0a083b5834e1b2c38c86bf23450c2e0e981170a563d8a174d039212e3f0c8378e511ee63ba401581c70282019c08a8077002606b40d191e70d961b2436785030e321c7438686650cee1a243698685002200d402d81e7009a0ba418583b5219a435c89a90dc8b033e547d58ea11f3e00ac0e981ad1291151628681a68a5738dc03391b28a2712841f484728a2315840df450da3aa1aa2263c1170056074c1158f6b1bda3d8c748806704ee050400981ad034e1b2c36486cf0e321c7438686770d121b4c342803500b6079c026831f0b320ed41bb83d51eed125e38686e285bf074c015811724de) (ReplayFast.packedGroup 6 0x151470880f3076a060470f4545878202f416f42a5854a15140e681870b76163a316c4e509f116ee0798fea8a8b061c05785448b1f0ed40c190148a8b073425483b50782163a254c0f501763cb2247c2c304760ab21e0c2c7039a050408a80770a8a09cc15682250a5501ee00f807b059738140c38fb680f7000c0e681410056007c16583c1006a12a436d8e511c2209dc31685bb034e01ec09586cd2342474c926848f01d51b6e0e683b50306061c80a458f83063d6a254c1cd028203cc3438e111fe609dc0d386cb23d616040548f588783050402a84a91ca21b941e086db1bb512a60e683b50952163a02ac1cd0282015472882df04ee069c36591eb0b021b6e0538dec80ab0154254c1cd028209dc0d386cb242202bc0c381e106950f1e85681410c5a01cc79642cb803e3744152c1871dbd01560c390ac8093045c08a8f72806b045c0868ff28007007c7ca9027006a389c75f8003054a01547ee83c705960744824810d00ba004c55d86730cea19e412786630d16012409581a9032607d407380eb0b5e01ec82184a908c90f1e161903280ab007c7ca9027006a389c75f82a500ba004c1e382cb00aa2aec3398675049e198c024819301ce01dc0538f5c8597007c813803505963afa2d9c5b30b6218f21e3cf951c4e0a9402e80131e3e01cc1658055078e2aea165cf950596389a369c05d0e390f1e3398675049e198c073819300910b2e152805d076a40040c09032854b03cc07a8fdd0da63c7a001c0351c4e3afc02e90271f2a40e40018f95204e00d47138ebf00ba004c00f8abb01e63f7407a8f1f01de40e408b8277039e017401386730cfa483c36d86a50d3a06940d48047054a07d42cc90470596410c2d790490756411425e813a85970d141e384a302750a9615b82cb054a029c0f047a5890a18f2001c7a50ce62aec00180050c591e9613b81cf049e483c3d2800b034d1e9613b811701cd1d36158871b85661c5610582868e03159c0e04035806a40ca379c5950b261bae27385568d7710d41f291828d530b641894035830e007e01a801f21191a16095804b0cc61aba00fc035003e4182341c01301e600c2263c4e50aad0c2e2738526811b156c2ab401f806a3edc2638141038e1a0c0d681a324a21a14366868b00c200ac01a830b021a03cc3d2812b13e60234027801f09460ddc1d890b51c8e42ec1aa83d28d0700d476f416b882642e202dd1150756444a01ac035205a3eac82b8ed502d63f94086805f0d063904009805b1e4e02ac3758f6a8d073b5481681cd1f563f94079805f076a061480843b5835e1c020b5d0571f563b540638e4100b602f4793415b861a19ca046c01300ba461a02dc0f500e6004c02e8141039a2aec3398675241e46bc0d181a7035e1c5201ac035098e071c38d806b00b63e7c7508141035a068c36591f50e9a01ac7cf8141038e3a840d681a3030a3e2c00e816b1fa5016e0ad805b1d9a004c079810d00d60a240188abb0ce619d412791af011a3c8c0558f6300ee1aec86d80e6811b01cc116808d045f07ec13d405b838e050402d80130f49016e02d8e830156031477b806b1d2201dc3798ef882b701ac1da8ecd1c6e03cc0c2815b003a40220adc1c7030a4214804813d0362012434186850d5248448f1815b045e0eba333c0ab1d050ed60358121076a1eac3338dd11bda006c0558dda876b05040358121038e1eac1da86678182071c34387b10cce006c0c28f1c876b01dc086806b1ba206b407981a30a8a09cc1da47b183561c040108e828f57050403581c70f4a37443338141038e06ac0d1816b1df11e9603580f3035a461a38dc4c7038e1c6c7cf8ea11f0605040d6806103461b2c8fa80c70e9b381438ec01315751c6e1858ecd1fc2031c71b80610e3602c47b1471b80262aec33991d90e19131e7ca84c7204d1bae03b86ea8e33453c33446e78dce49a21dac6cb076a47ac11286888de70d1c35f80388d731a948de43c38d4a0f0a347c09f24aa03a21dac10d0d9a1a2c09482b7055d014602886688617131c0a0803505120ed4033830b0de5190e55d80131dbd0c360a091cd241e05a40d3822504e60ab2185c3b500ce131c0a081c5061602f476f81ad00261a3a185c3b5098e0c3405880cb0c8606b4741830b1d21190e0a081c50d72068c28186cb23ea190a186c141038a3b7c1868f2c8e2f46c41a54715a43e0232321c0670c8600e438a8f4106860cc479f91351e791c5603386431576006479c470fa17e142c85c43b5876a01847578dd100c2031c76f46f58ac206f21dac4c7028200d414483b50de73abc0d686f2876b05040e283b51ba206b40d186cb24a247ac34286f5014e37b4386c11500ee027a37acdd105be1c346ed43b585120ed40c28edf035a050437943b58512050415e86f5076a06b475b470d80360122385c3cb0b7d1c262af863c8e0f045404f452b869646d434444c7898e3f74035852b1c4e3afc0d680f300261c0e024868323ea2aea35fc67323b21afa347c1a30d1e2aea247c48f08c914ae2638fdd00d6071475f81ad01e614ac380c01d027e461a37fd1eb013d1bd60d5813f0769131e01a8ebf00c206b414486f520021b4c78f80f50036012434191f5098e2aec71346fd8d1e00ca37ac061035a048409f86f3857a0ed2375cabb0dcf19cc8ec809e8dcb03d412646e3890e))))) (q (q (q (ReplayFast.packedGroup 6 0x7b43df83d70e9e0eec0238ee0985f1814615c4450ca6187a614cc2904e21f0a614c2650eda1e2c0fc809b0bf609ac5e88232984f3c2407b8e9e984703c40798e7e983f03d47584bd18f4e2f443c54c1d89aa173260dc4910f6530163d3878b055a2f543d3878b055a029c3e2829517af3ec476d80f51e552f565eb8bd517fb3b6c0798fe697af3ec45eac28b17a30a543e24bc99e5e3ee407a8ee2977f15fc8c94b6f833609ea597c47b08e12c16772801b1e612c0e29e853916992bf629985370a5e2d1257dc483086612a61f284a895eb136427a4ae986f60de47404ae586d243ca567c1df05752a1e3028a86956f3c9c79485471e412ace0d581a0955714740b94a95822a01dc0734a87887a2a520d3c01d150d00261d2854703a2018c1bd804b0cfe483c351837106e6002400783c701c6069a551c13b153b11f40844a99805246da37fc1150dfe1a9c0734a97827e06bc0d04a958ca2458a549c1c5027e06ac0d14a8786f606c402691ed03cd2a162e086469507066c2ba907694f70aac537c20b050529b61bc84aa94cb115c3114a4789ae13ca518c0910439283e0ae821a93d711fc31e49e588fe10024efc5750c9109a62ef82690439275e2f384f893a70a24169494987ce10024a2c55b0c7924f6327863c924f109c1fc49118ac616fa487c1f9042123ee23c83e7080523de2e484f091eb0824143427f852209fa479c2fd080d23c6052860d084523be306824891db195c0f985b6919307cc16748c585f622f61f28404915f05840c8489185f61022447c1610445222632a863c910f00ec06c48858caa0f3c269488183f20a54119485f860213e2428c3e508051f5e103821e8f7712348bd47b185fa13fa3d5c60d014a0922387c42509911b9e29c86148dcb0a2414146db8c1a029421c841c8d9b0bec8ae466780760d8232ec5f70c2d190e32b81f305ad19061fa85bb8b86185a2c7c5c109e116061f3846e8a8b022407e452b82c2086a26ec5f30c7913460fd82808997113430d44c783da0b42254c0970805123e1ee846a878f0e9435243c18912041a1d8c47b08e50e6e1d8811507350ec61d88f4f023a3f1a1d8c11b022e047c7aa439b8232045c7ba434b85ba0ccc188c315047a00ca187c01900ce0cfc019430d89ce154a185c48302150b7e2b683948597139c2c942a589a218d4265422d87d211dc24f846e81b715742634055802e00ca029c5af009316541858592807300e41ce83a721f900e6887839b21fd00d627485ec803f073c8e14003806a000c00f8e3700ba3b3200fc01f0072000e01a805500ba3a8401a805500ba01940298003003e3abc02480bd1dbd012674180491dd20b1c00a830d0ce600dc76f8ef9068e032c77b4049828209dc0d386cb23d6160402480b101b507860f090ac80f70b3431e4055803e0b2c01a8003003e015403d822d1ba2017c7088e47015615146f6422d830e02ec116424d87ca100203dc14100a601ec16f8dd100be38441e0858e80f7061c03d822d9dbe017c7f5407b830e02bc76f84a907823dba02ac0350006007c02a822d00f6374402f8e1080f7061c0a0805304ee069c365921100a647fc2818feb00da1c3c89890ba80ab015400f8003006a01ec05d8e4680f7014c0c380a700f508b6774805f1fe50156001801f00aa0f1c0018141003e01540c38e51049a376a03dc1411ca237b413b858115ea069a02ac07b00aa190203dc07b030e376c0788e1080f702c40c38e511bda08ac2954035803e00d403d82a520c23e7c1168f2301563d8c03b811503021b9c804422d9f3e005455d8673049e08b41878f62845b123c139822d01623f82187c015157619cc8ec80730e0d0a9601a9061006a000c03d801f1f3e41bc7668013157619d48d78663022e00ac0e986730d4a473497a8f630302402409e83af061e02ac791415b840e086a03dc035003e38dc01cc18720c100d6001801f00f600d401c8ea1002607340a08abb0ce6483c1884039807204340e6814102b63abc0098abb0ce64734907834b034e089413982b482b7056c01c8115039a0b0c18686731576004c00a86671d2100e615280390512076476f8feb05761a0a152c03902b70734163830d0ce6190a01cc2c3030207340ad92691576004c75b403580f6000c01a8fc300720ec4152867287631c74750403980f600d400f80031d4207340a080390623068c0d78f8b03023eda152c1cd02824734907834b053a069a070c033248a012a06dc2a51dbd012674886e51e0100d603d8003039a0504015801f00920c4408b80351dd2004c55d86730cea47349078663235e47fc0d380db01c2029c025865d1e6a137404783df05d60b9428590de8623007c001807b009207340a0802b0072069c13b8ee900262aec33986750cf247343528663235e1a2c8ff830f1e6a029c7f980f3009604ac1bb84a3076243741eb85af21c2142486f430f849e0c4201cc1cd00561b2c8d091f52422493455d803923fe004c18f830f0a060c7477843b58abe155a188c07301ea1974074804b011e137418883e305d60b92152c6e51e5901260e6814100923dcc13b81a70d9647d455d80131d2101260e68049236608ac85680770dce060480d407b8006007c03d82cb039a050415283b50b1f37b472380ab091e376c13981a70d9a474c11680b11c210ed672381cd1ba2) (ReplayFast.packedGroup 6 0x3e1a661cfcf1d4202b40598f0b01ee3e0a609c5471f4210fc22182810402304a64dd2370f39317e31d86f30aaa0fa4116847b08ea317c1eb840f1f9e3a8c7d08fd91faa151c1bd87fe986f301462780f9184e32ec14480df186e32b4640cc6918be326c1f4840f08e931a6415829f0f29317e116847918fa0a7c640883a986f03e431d81c1037e30146278c27197631a40c083e9045a11e423a813b18be103c61b4cc180260d2e1d0834a997b18ec6584cbb99521cb265bc6e70e7932960cd854c984f03e46278c05184e329439685fb040218ec65b8cbb19621ca265dc72d04022dbc3a08cb98de6155265bc63b196e1ca45b787410aaa15c43248746996f18ec0f881be994b309c07c82b5194932d606f882298df08040fd8c6f04c61daa659c759045a1d6a658c1ed037d32966528cad8c6a02ac05382d2994b308c0588bd6984f313c1568c270e5a32943c64ca782ba0702652c2bd0242308c0558bfd1f61309e602809b194d308e6118c2693a71cb43c6879701be049c7c040f981f202e40568c4f180a026c63789d30e5a3294654c29f0e8d274e60280f9015a02e44e980b3195931be0fb820103f608743b54c138f2e1e3c3d18c130f3d315e1ee84912259274e64c8c0501361e541008c57194903e664c8c4f180a026c07c89d30f2a1ce41008c6918de0a246524c6f99321e544288c5718dd326e13b8ecf01ea3c92637cc6f184604e46438f3701ea3bb2611cc231e2a03d47564c6f9f8a3c2474f8c8701ee04e47c04c69980a1e542fd8201013631a43e649d381f2313c60289d3055a31bc396878d01be1e8c1488f091d3e03dc7c080b11f6131be6378c9385161f7614f87dc98df026c6218c6e98f7080413e4c6f8bf6080463d49d381f221446278c0513a6196409c84cd091a0ad46498c9b18de1d1a64dc0df18da206414f8c27984e3e02649c72d0f2631b606f917093a703e44288c4f180a026c4e980b118da324c63e8bc8992702bc04d8851016231b406f82e91926202c6548bc91e0e0fc47d98f9b1d3a088c2fa888f02ba0c1c3ad81ad03363e9c418855f00f5324e10080df04fa02c4428829f17923206214881898db1cb439d87370852329c62dc28918b5274e07c8851189e301465889d30c560ad42898c6d0e761cdc3a38429053e12448734c6d8c66195c379855501be324c6428c81107620cc14f8c6c990318cc640829f193532c63968c7d01be324a4e9c09b04d6274a649cc931e19274e4e98ca6995b037c7bf8e9d01ee3c1a654c73b10161de406f80891e0d329e1008ca58bf608ca621c2011885327e2fa863c99273e1407b8ea281f30ad407c4c7783f609f2621c0df04f92f561ec839281f303e43198c4281f3313c05380ab00fa301416980f9012a31dc5ea8c930e552f561008bd504261dba63bc8ff0ed503e664c8c9f014e02ac03e8c4f180a31dc39687930f1a037c1ee80f908ce049c24684cd0f2d31de04d82010bf631dc63dcc690e6131de5ea87cb07ba31dc63d83f4993f029c0558c4f0f2a327c39c4c978bea17cc04c4c43814e02ac64c8c4f1886325c3ca881b0e72196464fcbd50f99325e05380ab189e301464b8c9f0e76196432a87310de61d1c3a1828b0aaa42cc2ba8740993f2f5406f8c9f0cae196441986f31076155414f8c6d1061327e3e786550fba1bcc3ec829f0aaa3f242ba87d4992f1cb43cb80df0cb219543c686f30f461e7c2aa82910f3a31b62ba8fc89887029c055807d1932313c6028c6d012a325c6218792993b12442334c978946326464b8c8718ae1ce47e28ff501e63bb264cc3e908e5325e2518c9719320a7c3a380df193631ec62d4c9b8cae206437984290aaa3f647e78fa10a8e215a64bcbd5192d326664080df192f1cdc2148c5a9903128c02c8fc51f02129c2898fc698db128c02c8c4f180a02641f2847318da1dac3bb872b01be1e24289829f09223f1a636c07d11fe301262bc29f1055313e602809b1852315c6278c9718da18d46404c97989e45b460282ad026631e4081810700fa024423e8c970f261e5c621cc430f29325e6498c958eea1de46218776992708041094c898ff210a43fa4c87901210a440d4c85902210a44184c6d98da04cc1694c838c76320608380a7021131b662d916d18f231ec6368c7d8f2610a43cb4c7b8f9610a43e74c79890604d40834c77899a1f74639c48d18df0a7c8bd4c6d8bf60804634c28b046531962468c61852245ea62fcc5f08521f2c145879298bf1f3c145879698b73ee48328277215d315e05880ab0205313e6148c05189e048409980a70162042431a913f0f421f6c629c28b0579313e6148103020e01f404880ab0c6a44fc47f8784980b30143978c29189e02ac0538c530f8644fc31a810698a730143978c4f014e01f48b687af020e11f424187b318861ed2628c42907e9313e602872f185245b43d7878b020602c409a87b5021218d4619913f0f8530ce2149124985302b40598102980b1e2c6148c05185e1f0c2fd8c33084a185a619cc29180a30cc626c6330c5618d432b86590f7e1f1428986f30f6a11c42aa87b30f7a12442ba90c898670ad46194c4983b2169a621c42918830f741fa4c3d87ba0fca61bcfb91dc603cc7f74c33985230141698c29180a30bc3e18139014e1ed45e4842d08521ea43d783e50806460c1a687ad03e6)) (q (ReplayFast.packedGroup 6 0x30142978d1d0e8131a66638569196e1d0a231c47f09b90d3609c82d6853b340414d826b18660a741a68463033608041408c691d8a03cc09c8fde98d308045b7829f1075118e680829b198609ac619829d069a118c41880db105a334c3bc85f518d21fe42af85550aae18f427386570b2931a6405883101b620b41bb804718d132d601d80d688c7196413582b502720b4a1a6c26b19861cec63e8737069a1cd423187411953036c2af8cfc983b0a7c54144638402118a1a6c201069a1d04231cca916dd0d3606d873d05ea334c39585f50c7a156c3a1853909ee13c40a585c7044601f41fb429d84d6340414d8c3319a211dc240829d03360d3439c8cbb0e690d36100819b16de0a04144834d19990a76680829b04d630cc668848108ee18ec10085fb08c6345c14e44638e6e1ce43a083dd18390a7610084630ffe32d414e44638bf6036c2ab84d509ce05cc0018d25008e173474e84631012209440e85391a4f0bd42784d258fea17341ee87f699a318ec10085fb0e76202c668847b10360f7406f8d251062307660e85569a4b080462f4cd184d61cec3fc804710163b1474e819b19a2036c4168c69860e0bd476e4c33995a1e5c6198c6899ab066c65dc36920c1313e2b1863c986732b4243810900fa025c47f877885370a6c6198c5b1a020a6c07c826b189e30cc65d873d19a61cac04a9125084a10b406a803b0e6532ee10080db0e8232ec5b74c33989e30cc2518c68992b12241c94c339866313a63ec6330cae1d1c15a86f30e860a7c2aa8a830e8130ce619873698e707cc2df4c69840204cc083810308fa01f404882131929313e251872d18b631f43c98133020e040c23e807d189d316e243876b8266041a14dcd0104d6330c07c876b05361e4c4e9879501be0f9462d843918d23e840cd879c98d317cc21c8ea31f42011c0d681af0f223eb47c684850abe01ec0c180d698b71094216878f23061e4402380fd01f601f409080d285371dac251829b224a316c64380df245e206262dc3e9103231cc23a429b81f209ac680876b0536274c25180f907ca128421c841d228e18245e4c5570ab2156c2ca429b853608042fd80ef094633544e98c69196a09f421c8c5b085a2f22634c20103362dbc14080df18d13356408819b09b22dbc14085cd0512037c1ed8809076211cc3fa834d869a321602381d903690a6e2fd84a30c2e1094216829b1792036c40687e713a60f9440e918301be1fec14ec0471d390a6e100819b16de3e6c7b08ec520c20a7414d803d01e646e41cc83a3095d2f2621280ef190a1fac4e983e5196a460c66a8e9c8ed709ac214876b224a2f22691c5710c912f262148799193601f430c8bc90a7a110c3c74d218076110c18d835c9a3b345c42484e70ab215c442d8d19853e192268bc26b0cae07cc681c2b505a11dae214876b111f0224320476b885244943b5888f02c201f48ac83f90bd20b9c27e4d018e96340c6804d1382c213ea687c443083934063ab8d0f0e5217ec3ab8d0d1a02037c6594d0f8bf632b43ad8d0d8852185a681cd030e9534162ad85549a073414681872901260422681c9d31a061d62683c03b0ea534164e98759090e1ca4681c0df1a0348bc3b44cc78aca331a67ec39507260f241824cf58be60bdc31e865707b109be6498c2304ee09ba679c447080133c60af81ba99db07c46374ce983f2084a672c07d02113386304850e99bb11fc219885099af1a6c4f94cd5808e1ffa669c155243d0d8e1b18367238109be1378c2299a31e7465a85fb08f211dc6428616999f06bc0d58ed2999b1cd406f87f699973ad40d6900e998f0f341c94cc589b213ca649cc93198a03cc07a8f10998b324c73d80f11d4d330e15a8058996b32d43a04cad890604dc0834c9b88521902627c3f507ba1e524e9c47913a530de0448212984f066c1b4906f1ec608ac8134c0589b2066c1b4855097fb052c90f49d387ce11ca322c63b020d09be613822b1dfe3d2407b8e8c81f3274c62780f90c8a0ad41374bd783da06ea137c26f185e1d145eb8fb1014e2ff2137c26f186e1d124e9c64501f2313c60282ad13a6326c61b82710e89326e64d8745040209f406f882907d211d442e848d22dd326e222913f0c6618d4328864f1932128409d86f30aaa32b464d87390e761d1c3a18741092215d48744c9b81be326a656cf9d1f863f147e38f811f92129c2a38830993720ac3e6881b104a208c2ba81271fed274e39687a1088a30dc89f86350ca2326409d89d30f2930de05880ab184519166028645186d309e7bd8f0301ee3a5a322c0f9180a32043228445184d32063298c268c8b301407c864498df159c0df4c5f83360a02322c645184f1e8414f885c8c8b09bc89f40f9989e301407c8c271976191462f8c6f051230dc6568c8098df0a2431d86f3186e15546568c9b18de0a040cd874b053e1da262fc0f9184e0a2462f81f31985320606f8c80998718d41a680b105a9324e74c8f7d01ee3c1262fcc05184e30de64987a305221e32322c0f90c7606fc0f7864498270a2c3c8464581f218ec6028c4f184e32ec3798555186e317c6348c9b1826330c6628469091e191440c847f090a20ec1eb84a51f9933162a382810b96080423386450f45330e6618f0f01563ef2661cea501ee3e1c0588fbc9827330c6098fd91d4a02b40598f0f01ee) (q (ReplayFast.packedGroup 6 0x2d2e2bd8575169526064c08b210112226275fcb5105e22e1a5d7cbaf05ea2e12758c52d0a7614e45a74afd968e2bf45a0470380261c0a0b4c13d03a605a2757c4290c253ab614382b48e0701743814d97890619546cb4ea38c12148274fc077022a470274bc5f90c293a460fc85cc9a8b14546a2468580361a1235ec6bd075d3a3603e8cdc9d0317542e784229533043c54c4e7f81ee03c47514a9980d62a6273dccdd060139a60878e1180e2027a6fac1df058136ae6d58339067e44126edc18109f5371619f8d848d7f01c435f4dbb81ee36ea6dfc1410cc136ee02f804a811f006c07a808e8d0b03dc3424db989f2179c2034db58c12149a6c8c32b1b2136c61908e609b5f06c40264daba1da0d1487846a18ac6335224cd2af0d4212626d4c19b21b5145e2bd85169b4f0cbc19d8e589b2b3654877834721e1365619e8d949b470c9c199833121f50b8e0a082e29b4307348ff4d9f9cda0c8c7304d9da40a0c626cdc37d06dd365e2b3863c8a1b365c734405780ae14326cbce5f064a39e26cac33f2211364e242824c828b17141094143828a050c2e64d91864a39726c3c4e309f5360e2f385db083d342e32b8d3a8a53342c18c45258a52176c2924d81890a2142479c3e5090a23ca6bec5f70c8d352e09e8d4a9a17342c1b74d798bd6108a6bbc099019d35d66ba8dc501ea37d26bac0f701e2370a6b9c15509ed0c460078005062135be2b184f89ad7135c2784c9f88f6327a615c60704b630aa6b1c56b0c79358693681e68597149c16585289abf17f42bd86469ab70a548b74d5583b2062a6a9c4e30a4d352e0e382e28cdb19b41d74d4785b20c8c1894d4583aa0eba022c5710a8e01143de87b91a87139c2ac40ed88c203b20b7c1cd02dd16f6181830707fa0d7a2dcc5b90c6616f2347c11500ee03c43474cd799ae1622233c0df08cd350602380fe9a7718a431e4d398bf2184a69ac3e50c1a17b2699c6590c7934be1798d2d89b213c2695c5c307e9133e24184ce9a4b09548bb4d1d85e214f42784d058a72340e27985c10c290f9e1f384bd08dd340666685c70a9533d62fb861287df171c1f784f484db09b46154cd589c613e2668c047070d23de47b8212999b12442324cc78ae6136c2a54cb78ada06fa640c26500760352626c2950579307603e82148e47137402046778ad6058c0e044dd83da05740dd445f82ba088a114c133020503ee18d85268083010404e87c301f609ac3c580f90f8a1efc2fd86150a721edc06d87bd0b2615d47b8906921823ef432486470a9208a4246845f07b611d43d94367885a185a1b1c03b032103ee0f9826b008231346814081a0ce3b940d69090808b15ec2bf87bf1a0a1ef2020c26b008a1964040804081c7176c3018bc88083011465680fb008209ac66187670e8a038c4f5848110b20d8c41489d319520ad442e8593183a21521b1c767195a1d1410080df06c6317c42a4363890219642af84dd1951038e40280471d8a066c42a80db01c61c8c41440e3908620144e98815060e0ad442e82f5053e3b9a022c0fb040201041358cc3013a1d9c1b389d3105219dc402804519aa2152022c041013a330c13580fb04020d9c33b880513a620a43b3872701b6210c6408745090e042404b878502ca05547c48eb3202a400c07180e5008a00fc0c9819706c5320640280470e47037c74e4677890a19dc42a855f072a33d41c946778ece066c24289d3105217cc5b782810512320406f8745021218f416880970ad207643c2884302aa06ca1b3c041013a1d9c07d8201102a0d9c33b872318fb21542d8885c9867180426d85cc8e47157c2ab84d509ce1734300884a8e331e14341c0890e8919de1ed83dd076220a22d8c201053e2dba1b3c041013a1d9c07d836707ae19dc42a819b040209ac2d8868303b206ca341c65705a20a2413d4677900a205406d855b10860c1c15a885d0aaa0bd414f85af20d63b9c0d690928b63010440288150ece03ec2d8885501b6156c4218307056a21742aa82f5053e16bc667906a8b63010440288150ece09ac0cd867711da158c2d88843060e0bd482981b11d9119de2d7904f08c706c4762436784d6010407d809d0ece20dc100846310b207cc32b826b0b7e156c168836710a9118e40288150776118c42a80db10860c1c17a90b688c7066c831443d8ca619da1b3c28916dd0a76302861c85370ee42d1420589ae1732101c5e70845047623e847081fb043434140fb80821e8404ec26b185d021e329826b010310f489f404184d6330c07c8d01053630cc14e872d0f2e118c020822d0f2901063c9872301be0f74247846700821e4402383671d323a3407e80fb032e021c0408719013901061d180df0e4627ac240879f19521e740cd836d1d323d2c140803d008204742e48205040615343308579249927ae2408cc688c719642f989d308fe1e5406f84628e13055410a44639f363a740cd80470f3a1c243c8429d81f2330c1358d01053630cc14e85f313a6118c63e8cb7103619644f54cbb8272034a65bc0df040232da63ecd01053603e41358c33053a118c1008c7d01be32de1408e9d1e9a06b40d7827d1f4e3e2411581751f1d31f614d829d13a6206c09c863304d631a615a82d288c7274c661873b18fa1ce423f84630bf609ac63487350c2a32dc39e80db19aa1d0265bc5fb0a72) (ReplayFast.packedGroup 6 0x2e845cb8b1d230e2e525d0d277174210b493a8b2a97432e848928a2724a628b25d0d27516d52e465af8b9f14422e8458f8b9117360da42fd8617231e0cec918527b96ee49945e0912717cd327664e848f171e0da460a5279973e49de5da8b6906d248a45de52758cba10b45868b1d24a62c925e1cb3f178649d42158c3c993b0f7464e527596f20bbc59f52738bf617e451252718bfe1922937cba1085a2caa936ca41084e2822935c1f90bf608c2934c489246a0a1c2f58c99091249a40848107017e44cc930c0a7226d2b5e9308ad6a4d312242b48392a4cf17e44e1526597820f745cf526387ee2e7a794cf29130e26dc21389a09e53498c794842d12f5498e4bf842b133149862168abea4bf288421589fea46b15a491a525d85660a1292dc5f70bf617e45295259939212444d352578bf6184a92ac5930a4127164c889a9138a494c4e65117892215fc1b49116a4a70da4914524f86d21b82680c3691a01492e0bb861ca493121c049844f0811491e305817109c6148a921c1f7042149062b1893ca477138c18e522786d2489a91bcf0f09f948d68aa84f8a4670da41418289244148c61a08380a45b0bf41ca4cd58ad23352914c491199a170c8ea864aa44f475491052238b920842910c5750a9617043245211841648441414ce599ca085290ec42d2249486e0a584fca433011c1c1521383be169a908c289057548260a5920789c613f27ecc1b1042d2d4e1f28fd896872d4c29c853f16852d4e5fc853d16a548062fb85fb14b147fe2b484f8a3fb05544878a3ca3f7124432551f980fa21428fbc5970b71479e31491e6a3cb05548f24fd9886e3f628f9c92921ce28d28f8c4911ab547be2e581f9199a297a8f4d125149936e60498db8a1db0d0419d832f21d9479e1058d34a3cb08548ee84f4828b051430b51e18bee17e45c351df8c1217b28eec2e700fa101a5f1cbef21722f8a8edc06b1a95475e14a82baa3ab0a24142469b8d361bba8e8c4d91d22238a8e7c2f505e62c528e2c2f507e544be314912e936342e44d851c38bf2185a8dec57f237717f432351b985de109c61e51b782aa448a1c6c3cb07191c3e32a84810e1d46ce07a8384a3630bd41fb51ad885228e28d2c5cf0ba6148288ac4812229468e2ef85e90a411c6e38d8284a33f17e44af519d885226c28ccc28922f1461e2fb8366a30707cc168470b8cae1c2a8c0c127058145662148896a2ab17a41434ddb9bb618728a9c60b04951b0e22286c2a297181430d50478b960b9c8238214a0a7138c30590528e1707cc385514582aa3d428a1c64f221d3f167e28214a2831834052841ca277085c10985cb0b8a0fdc27786148e1f0f34387513182420b0288ac3cd0991444e1e585b4a21f181c12f861ca1fb180491a50f38ae216d2874c1390999439e0aa890ea1bb0fc457a50d785ea3cc41c281af1e0143360a58d86a1933dcc5ef50c182aa085a85cc4db0afe152a859c3cf0b6942be2b88520a127011c0db5091808e0e12842c3ad070541168228214a0d3052c831c1d90379414e0b88526a08f052c2804f4183de3d02822c5cb07ed3dce0448c9a9e370bd47b94f0f82960842745cf0f1e3603cc7455043875a16fa79acf3507ed40ee1db84b0a0732724819c4290cb940b62489027852a45ea808c1ef037d403e053841a930b14e429e8984a01314e429e889aa00312448bd4ff98a7214ec5aa4ff78a7613da7facd3913853fce0fc82149fdf0be41c64fe78bf618527f2c0a51e0d3f7e2ff82950c913f760b885249fb3181420c4fd5811223fa235c46b0aa13e3e4cb8f8f13392ce6214842b16713f4e214842b16753f3e2f385db08313f1e144864899ab0be466a4fc58b960fd27dec5390b493ec660a8f8117a53e3e7c789a29f5b051430a4fab8b8e15427d3c4e31f113e860448f9f824e03fa7cec4d70a5a13c27cac1ed1e813e3e4cf8d0113313e1e7c38bb29f1b05cc0c64f898c0614827c3c57b17552d362ba857f16993e162ba857f17593e061ee8ccc9efb02246744f7b892240ea7bac127095924f62f7893c9ee710a41fc4f718ae62ec27b5c5751af93d8e0f681c296972d2c5a94f5d85f213fa7adc8cb01122ee27acc57b23253d560a582169ea3022410b4f4b884e10a45a34f4985e62bd27a0c15f03853cf629d8d2e9e2702240938f129e6f0fd479ac5cb04253cc626c85509e5f17dc2fd89669e5b33d4795d12512cd3ca62138429130d3c9e09384b0803f045c00f4e978a5e3a5a342c05f0d09145e2fe85169997333c6654ec980ca04aa6dfc3ad1d91023e039808e9b5f00746d74da3805636fa6c8c3331b2136566d18d949a0315d468040ed823203b21f3c47f07cd34d62f98d34960714bc58146ff80ee1bfa22ec65508b91c2e2b2870a9e4b073c92046c980d61b22688c3a11a211b1e01686c699e711fc679458188f216026ddc01b1b750e36244838c995312046544f238a5a291a36cc05d0db11ade32886b69e4302446924cc38c52330a235c5c708d53c7e21a824c9e3b18ec3198f109e2f136c2a84f1582aa06da788c44709913c26301826c9e0f110c20d4f058bd2149a781c4e50aba13ea336c20905050c46188866c82df05040b74f0185ea2bd273fc2f519a1307e73f8c1f1f093bfe23f84029ddb14ec29a853f17e93b261968daa9d8b2d2c5a8857316ad)))) (q (q (ReplayFast.packedGroup 6 0x209c8198916904f209c8738429143d48de2148826931b05544c65235891a12b24c6c217042201f42e4898d080d48c62438108a45310d442850dda24a23aa86bcf2b224a4374475498b931648a2853c47d08e540e61358642931726a43b38839135248c447a828703ee082c91a90a721ae0f7426c90390b9a12242ff898b12c948d64e790e714bd40e686b8bcf207120d623e88348dff183437f523387d20ec2672c65719c948c64d488f5134224840aa890f0e2a28aa6aac2310576059c6aa522980a226a442150dd82aa430486e91228dcf17ec37352278852448c61e84ef0c3147ce2149125119d47be29c8faa904f46dc41351db80760d728c8c5d7050d435e8f989aaa14f271c8738a56a073264c8738a1a9fbb185c7d8c5c109e53eae66285a5035625d248eca27123a439c3ba4f8fa24a256a7c0caf507e2085a672c565225d2c5e17a82f3162d32762ba8fde98af135427a4a21a1ce2882619c48d0c952a16542854c979f0da486b422180fa052c1104bc1a4860a1a4e4c31b1fb927161dd84b09363082c1418289159d1106220862093531114302899c934f11144cec2710c41263617384f49317055467249838aea077c853497f80fa042a4bac4d90a9925c61b491a692db055410848d38a62291a329c4a50701186e17a8d2c8a87128420e40519072014224ac47d19310e1e214861880a30144307898a80a31254028838711ea26ca1c3c05110aa0e1c24a899d24b2194c24a89c912ea356c38a896080a312540288543134a26745e04543870e186c028898b070e12544ce898d135a150c4bf89a88a8715d41dd865311a6484c4b8405180a2262c24a899d0ef101462a1896d00a208248c8496d8a86194c1c34543870e150c30dc2f92469150e2a1885d092a26743c4454393160e1c24a916d133a150c4bf89828a870f744b685df0bd2082c4d389c50c3635bc2128542934f1244896895912a925b64b689c512ff193c348496d892248cc4bf896c933b0824133852a931f058427e466d851219b21c3c387131723d402849839316265c4ce83691f1d0e1e3148387091215a49208bd4870f0e1c24a898311ea263a4c1c387092a260c47a898c93070e1c04e849511ea26544b6849112ff356c143820b12a90e1e04e849522da23d41c3497d884e0fca270c2670c390e1e1c389b912fe26cc4cc89a505de0da461e89b1084a489c2be89b4870f0ddc1c389a7135a234c4be89710d860edc3278bcf13890e1e1bb84e1070e2672270d1b913060da41ee922909c22622329c6530d2112568aa828703ee084c24a821097cf47543244be384be18825e7c57524252f0e0a5890e974305dc2934b9783be16925c8c63b02092db608991da967718cc16b4add885212b24acc5750bfe191a41cc47d050e20d62f5847281f712346be405180a21ddc02880fb0f09150e1738c3c81f749a4028916d0ef203ec1c38429050e17a41058f2b092230f41738d6f1ed627121c3c98b24a6268a07dd0391339039e30480fa80a349a41c3805101ce20a226fc31b06bd039e07384df10aa10941ee8835193a1c542a18369225a3e048f7848d1072297a41acb7706d244b45f1848d10691bfe12e917e89bf039c1ee8c3d05ce137c37f8c9d050e07dc105854306d244b47c0848d14be110c41ccc33106a303a37fcb7717de0da49138be30d422faa26fcc3d17ce30545c48fb1092229b2073d16d24f10146028881b01ce10a42dd842907e60b9c32e86170b8a17e45e784e3246d039e8b6880880a349a41c3805101ce10a461e82e70852455490d912282870c6c75140e789be1c543fc83dd224e03bc1398817084a1bfc0a18839148607e42fd82350422039c1094143a25a12341b480ef04e617dc4ac81f9046a0844109802b01cf050c01080e692b342e451d88358636182414385eb0831205e892865d14851b7e30580fa8b07158c6c344df87ba2fa42fb8715147a07e42e682110426135424ac14b00fa13ec31d8108829b158c280405189be160c8b680ef04e61c5436f83692452248c40b8a2d03f217ec8928213084a08440a9814d092a039c17383e300760d8402890848dbf48045db8a27092207e4892864b0426109414a807d15ba04cc01d86dd84d6036226fd16d0fe9039e89685cd224e046426f807301cd160e8b6880a870f49a41c3916d1e52160c4c9898713421b7c4d54583870e49a48b687151e52160c36e8827a24a256236ec6dd0dbe44944a946dda24a25522c1c38722da1c54794912512ad0e1e38a9269070d138621386dc88d716ec1f94051842608440a681af08d601cc028808e892b0da41c08385094a06bc7d58464870f45b45c884e1106a2cec5988a3517a6209c4948b6d17b2109c17783b703f20fcc1fc838709560e042e383df07c2022c01f83a3092a08440a681af0cca15342c1920a967732742a191b916ba315c5aa454397122e3c50d92290bfe12440fc85e30a86191a41ac429224a20d432e8a36906b10a48928c3d106a0bbc5058c57140920d650e89f919ea124419b84aa89c345b45c880ef04e62cec5208b77167a2fbc41a926517822f9c93d81f905de17fc89685cd06d20e14931811909c2137c00d808301cf039c8e9866896772f0c5cb842b1672497c5888b2d06d2489c0fc90b91676084459b856321992e5e8928a1113fe1b7c5174b919722) (q (ReplayFast.packedGroup 6 0x12242b1876b05fa36e23b5c85f0ed6179c1d8876b19ca48ec25088f08ed7217c67285630ed612242f884fb196a0e4a724c0a5228217ac4774cb5856201640a580ef16c2042408385b3017602f465a8e491e52487c53a4e499dae39223b5c4890ed5339642f85f119ca1c6a42fc5631e82217a92fc0f901ad46261808500996b1e1490f87c2951713942cb4929a37e0162444c7d30a6e1f1a42fd16d0ac6498c18086a110be22242b183010d42217c8f2863509f2178418e8929020e2d84289900e925318d408448898caa462242fc563060213e42ed85e90a02217c0f981750302409c2b183010a0207cc27c85e10296217c93186a10be2222492f8495151632d492d8928a4ff0f741fb4f2b818a030c0c74a8b9516448c7954cb5996a185c494527b8c16149a92fcf29121e40b265ac6171969217e8b685630be22b9c02884e510bd40b692f902ca4d3165c2da50b9a4d22c2a847c3d30b71419610590dca0b304d4081504f8336134213fc19b04fd404e0cd81b2a0170da485c4493a316124a573c62911112a6e0d582ba936f10fc24f84cc92532b9c54d927b136e0a444944ee38ac613ea231d04f08c6400a76bd065211e06b47714ecf9996414476381b1200923c62f385db11e203e42114eb99d72416476b81af20253ae675c81ab03623b3a75cceb9035a402a93bc29104f947462898470a2d3162c2a94a8ba2d22a2a54dca9123a230f454d4a8b977a30f45ec4a7594ea29e42158a8a94eb10a453a4cb5977a32d45f746d186f61b420f8c1f1038545a68b48b8e80730e8c01c4cb596ba2e3c8dc8bd8925324a42488cb50c9617142fe8b6f180d24a6489892924ee24824dbc9b7243e2a7a93dc9ab243e2a6a92fd25f085a494a93bd1b9121549be14488eea45748ac4a748818bfe2202934cabd0516297a933c4250835499614882bca4c713942b185568dab081c36a5259833606da929c9fb13fe10a450451e587a616fa699cd3323c929d62168a74a46f2b841488a90a45730540cd8abca3fb13ec2f4821aa3e724242148906a3e3496c30b51ef921624bc2138920a3cb29c414f89f4a04f0ac4123488989062222573cae715e13e3e8138f8f24dd4776052831d083547465488a8905de29f28b4cb5d05de2ef286ec60d22fd091605282449c9339243818ee2a1af0244111502da4da28aa56bc42913a92b0e5618ac915c2109c5784ac395ae10ac2148ac2a04f2d745de842717dd3e3e2158429167d3e06148827a94c7298c14f89e89a670a5414889e2996b2a4454d8a89153e46e453e4b61820e02fc0844ae795aa2b9c57091b9159129661488f5893970edc4e54a218c2a463c93349cb85de109c87a49c782be07024e0c5610aad26ce2418d32934b0c1c1ae499982aa34124cbc135014a097465a498d8a72463a4c5cc7900a125be2ff89de92c31824291495989b23472496c5f70bf62972495c52f0a722702492c07d042d0c2e2988c0a826f04dc185491d84c2190a40bc2f5102d245e21d888491fb252c0aa89ca91c3097c53248df807620e622a836088a7180c328845322c520d614a8f58902f0bcc58c4051902e014441688171352014441a8bfb107210a48b68ba2906b45b441a483980a20a1c10591dd102e209a41ac051106a0a1c2eb820b23ba205c46f88390cba10a45c9849124a62d847b58ce51749237e5d48429104d20d68ee881700a20a1c105883522da209c2148a2317522b648f88b92904f449432e8a4c902f209c1438209102e26cc496820b23f9205e41382870bd6205c24388e1084a100417388fd11be1d6a47ec287104e08243bc48e1922e238440b848709b2209c14381f70bd623f48b44917850e082441388e104163e3a470c9a9104e0a1c10489b70bd6205c243892f03ee49da40bc8e1102e262c4138287041620e448b891911c624942fd83dd23a1245e7c08a2091c3262c26c8827050e082c10481f712b626642fd88392456269240bc98b104e0a1c1058816904f0a1c2f58917090e209c21280930805209e143882711c2247410581f704220554934491d91c2209c4d48947122e121c14385eb131923864138287041226a447089c6922f209c143820b0412262c48b84291239245e143820b1316209c892865d14b12386105912512c1209e8b6882691bf055457a48d185ce0e02413c8d11072209c8ee828704162384214892b1246245c46f813309222564932492b9256439c8f78133207228a2495d0e7145923864688839104e4774143820b03ee25b486e912511c21244099892a91a345b441391dd050e08244b7842911a2268c8f7813324b125be41391dd050e082c10481330cba40e493d8f2c925723ac7b59262904f45b441348fd890e4792413c287106a4774105820912de265c413892b0922197421488fd204e237a495d2271245209e413892a932f25bc14381f712d925be14391dd041608244b791f311a125be143883504124774105899721ae10a44d1896f205a255a86bc65d21ae268a4cbd237132d49f60999038a4f714e44e6527983ee084a93bc4d923c9197e2d0865ea3bb45b44c5516987ca4774484843522d221428eec53d1a5a477410942c58aca0bdc1624f8182aa3e0293ac03b031949a689288e4a4cb40e448f5263a072239a92cd039133d47be2ba91eea487095c8c1c657230549061f2898c904f) (ReplayFast.packedGroup 6 0x35ce2f885f3085614f465fc42d17311a7e7048105084a32fc197834106761a7c7354cbf9c12041421285f3197e0fc43f04cbf8c72175c3188d730d3e1324269849f026a0a1c3f18733195e32fc06f87a88d3f17c42e785f30baa0f3417f8d851aae1a7c25e80b108391a7e12e826b0b3201f431c8631099a336420b80d11942061c7348d3d0d3e0acc8f186c91ad935ce2e785d5061235ca735c5f10be60c146c449818be217cc18241058e3217c42f981051cd614f429f8ba4820b01f42f885f30bea10ac2148e87166a260409a81049d0f14e43f64e6b8be217cc5908539164d38360fc85ff052a243c0a58d548dbb04cc36e4ce584ba3392704c07d0c7217c42f985f50e32382418d81091c1a14bc406877b01121cf2706c07d0c7204242f985f5101e1cfc044877c975b2e942978bac9c1310942e785d51ae7107c0528d188e3301f431c85ef0be617d40848719102934662eb8c58995f18e42f885f30c6e0e4c1834c59850e03e262ac5ff1a3129de130918294e705546814a6b8a7a34b24f8c56b038522de0af889b8ad613ea17ec48505fa100244cc53d19e9002681f90412056002475e4821860e111c181471d83fa084a36dc1d1039a071481746d787ca1834052841e8d6b0f9436d46b1814a0352355c56b1e81043e2738dae81431aac050810e8d5f15a42804407890e101a0adc25302b5041631c81048d5703dc08741d3a156142c818416d8a16074c0b6468b960229ac14f89f08b67066c539836914ed112602e803287fb095c1e3c17103110ba617884f083d31944224916283b7076c81e85072091076e2858509220106960d28caf01ee31520d2c0f501e23162098c7af01121db2097ce871e1a03cc78c410f9d5603c474e40a181ea3dfa02bc29f1845013e421876702aa1e12014c68b0dad00060908cdd0052017c00082b7094604c435891f501561964027865908fe0ff426985f30c7a0b5c1c583c70b6632b43a1831f05f61adc0ed873d0e8a14e4725404f8c52016498d80ab00ae0b5a025ce6b08c23992014ccdd00be000407982e9009e0c7c02581210cb20adc23f85f307fa1aac050827305ae02ac02f84a3113600a4087812f0d621abc35a86ad23ea46848f1871d1bf637e40d681c5034a1a940f485410aee16642c98e0c814311fc32c812107fa17cc025804f063e017c00080f305d2226435582b709460b5c055889b021e04bc35891eb1042028244dcf531bc20d1c7ab48998cb204842f9847f0096013c18f805f000203cc17482d50d5718f41c583c78b660f521aac0470ecd013e32c812119ba0ff4079805f0002128c1f5804f06aa0b5c0558de11ea6076c1e3867886ab128c02f800119ba0ff402780f30d56076c33c82b70d1604bc088889905860d5244cc8991f711aae32c86ab058637f2355c12105a602ac6f0404f99ba0ff402f8001056e128c1f5810f013603cc02f804f025e1ac4355843091330fac1e3c69508610d560558f4e83d70b741d0831483b7004c019404f80be38247a98013021e4a0c097404b8242196423f843309a5000623f9037089609ac42880a91d1e11fc32c8121056e128c7a6810d025e1ad48f186af0cc61ab422584d310a202a404a916d013a40dc1358355075a0b9c07981eb06ee0f3417e804f2576012c000889b03b622747fb88b883b73dbc0ed90090a7e22620edc5a90b46076c1e3489b90d6226c45b88cb0a7a35ca0f5c26b056e0f542cc81f31ece3d840e281ea9e9b11fc2258851015240dc1358f4ca57703cc00e804aa06f048408782b7094604bc35891eb014211fc32c844b09a609ac16b822506aa196423f85f303e607b41ea838b1a7601027ffcfff0a16406427790ca97c7181c5f14fff9ffe13bc81b469b8a0e0c6434d85889b47158c47646bd9b461af295cc56703794ade1359182a56b029406b52b3812a088a958c55b11d94ab60338d61006511063028440a557099c0b0821b2553177c2f4861d0c6613ea953c31b0a413c4623f83cf0caa3c42952c03b21d14a8e29c8fdc90730f3c41c52a1812a10162278404a53f179c239529d846208d408d809ea53717ac2ef841ca47b05c4305923ca53307b437a529782c21a8a545c1f30cae160c2db8a8b09f54a56299918ea5270c6c20d524d84b204cc1674c9f84a245da351c25102b519fe3138c9e834712ac2cd8646809b0b741d0802d022a4abc92684b92342198c1b781a101be013a004c54703960e941bd8009035a001c00283710346494437d400986f606b42a381cb00de0e94004804d0cfe483c35181a501be0dca334c2db004a19a2948c0272535351e1d38d46a51f0e8416e8312a51b01cc08680e881c30cf41be80e09d93129c0898ec8a51705940c5528780ce00ca942c4e7044d48961458c7687330e649125283a41a00ca940c32721f1498e17d8d6ea2d310948f8514184020a2c11842278ac2154a0b4c13d044e05a201cc48d007136be2ad9168858b121416247b18ad21ec24a4c0611b5d0e4623c8948871f0e4431d838e8d831b0433c8abb000a0eba573cae700a13f667ec82c09db70aec0d68edaa1d30c6c221835e9e83057c6c34db9889643a2689c4e31a25339601d80a50886035259ccb39164a10b45cd4cb5892245ba3b5c5630ed623c60b0826523f9217e14886488ed7217c4f5876a8a1b3654286476b90be))) (q (ReplayFast.packedGroup 6 0x38ca05ec07913a6180c13b8dc31c0a02f4328845322c60c1425b8e0102370e3c6c88e10817b01e4289846d088a107a04fc07913a6016404f85130c6a11ec348828507a60c1c6c887a8813f274c301865108a611dc8b1830508e612dc2f58d9105061ea203cca870941014e0a08d511b7607a408d8503005a014c7398dd51c1638ec1d08277039e01e437492052396482c54a805f01ea385405e8ddc80f339cc16e83a10631014e08d86030a060e9c0298e051c6e09dc0e7807906320c5c16c831f1cb62d4c18240799c6e37441d3802d0dd248148d0920b152e018470f81811c81014e28186c70dd2472c03c80531b8609dc03b80ec80f31b1c3768697229e0e9c08d8df900ee11843448079053e1272029c5030d8e48141d3811b005a073c04f920b00c2018c6fd8e0702f6014c29241e98a0639446ff81e91bd2027c72a4dbb850a03e20f4ce511b9e180c6dd865108a607a48b18305096e3644726838f1c230df43ef4dbb9ca2373c02c8513094218d423d89d30d220f4c1838e531b1336441bd87de813f045403b86c70dda453c04f4d518c06016430e86330c6a194432786f30a260a147c480f90405337e0e081f48283180c12f816c811f140c025885d19be050453787c302e209ac3ed82911ca238c471183a105ba023c6d0414199be217428181410095332e1428d1682831e8413587db052a332c3c281f91e1e332c7188e1b009e0a140dd81ef0f8603e40bd81409997394416e83a11c62373c10783190dd21bbc33791a91b42388c0bb817b1c36332c00e813f02b1337e42e8cdf0c1605b266fc7a118ea131c3ed4c75852a390a263c285008207b42638633037d05b60b885270bd2091a0a0c16d1b9e39446ff8de91c46386c16e8077039a050400e86bc82db09dc6fb8e051bc20e8416e822b0f321e7c29d816c92f712dc1ec40799bf238ec363807901d924ae3b1885303361efa410c35b08e11b666e58e17036238b224dc8151086201418382f506d2396a1adc47713a611ec1eb830706b5012e36c804b1c8a208431d86eb09362152410c82108e620a47018e3512f6182463a87c31256336e13b8e4e98eb0a1c2f482090a4e05dc0bd8e1d0376013a410c5dd0bce17ac29389bd1c0638d47278283104126f611c8eac92571f0c15880df195a1d12410c2770f85126e71a8e650a8e39bc421897b0de627ac410880513761fc41788e588097380c71a8e650936180c138861d0c6618d4328864f0dd61bcc2898e6f009611c449546d98db226f41388886937b210c298852d0fe22164410897a93772014183836913a620a2410c3cf13d60d7c410835a92f7210c24d897b0a26128423d89d3100a0c1c40a82f51cb125ee701804b105224f61f48474910f380c71a8e650936221c30e86330c6a194432786f30a2611c47378555009624ae2a38822910f038c303859702e61c6673785091c491b6636c884a8e0f181431046d984e239122bec5930afa165a34ac0db1c6a3994737854710aa3e9c42346798ace24f203fc1ff00fe084a331c443110d042e625810b1b59174692286d8886318e42e8851283ab18c431b85be82170cb46cc4105858e091a063c92b137614cc4de40b58512464a047d203063101c60388981021601c4047810503aa3a1c0c380c7030a02d46c78d4d19ce33fc65583351cd236b434c83d50cc60ddc4a48c7e83ab04146c7810b00e204142f885ef0be617d41f88b2912f62c846818a730296241c6b28637030e06f2085c071020a17bc2f987191d0e097408581d50862363c1f88b291fce27ea218c33d068636220eac0710e323a1c085810503aa0ebe19e8d8e83ab01c438c8e870216023c3838105006e19e434a8d8f07e210c425183d8834b07540e38d50827b04f40e383ae8217023c38384250b9e1754786810b016244f420e410b8be617c417f837702160cc40d28e8f19b631c433a86631b75069603e8639084a03443188417099a0f62085c5f30be20bfc03e86390216109406883770c6217bc2fa80371c2219cc33a91c70cc631d420b84cd1e523af40d28429112931d663a8dbb19bd31d6638928f18e93c362f985f105fe18e431b83929d7b2c7c04488969d1f00dc55d833100ba31c2743c1051ac91c1e082870681c308f401b4071807601c418f81051896005401b86730cea471c3318ce718fe36940328dbb01ee4a3c070837b1b3232bc6d64cdf99b64a3c66f4caf8692363a038c42500fa173c2ea8ce500e2346420f4707802a312a038c70700760c7c08280708e3304146254707884a04142e785d5083a02c46b240719896005401b867323b2105c65580710e0e3322047c08f1cd61c6401d83cf195e20e2735c13920711c6608287190be2175c2e885f3060a363c6648d311afe0fc413b914c9c2317bc2f985f51652261c044889c8e33175c14382b0811f023c38c4c73916a02245cf47198be601f431c86370baa31cc08484730e32321c74381a51cd60e4c39b873523721cea639c07d0c7218c431b81091d0e31cc09d408f820a01f431c831f0076312c00a80370cea46bc0848719199231fc07a808f08521cea704ce11195535ce5d38f4b17b932fe2158cbe8d630974358469f966a3d2c59041059c121a7c08287191ae639ac743c6390be217cc31b8305072a0f4a735c07d0c7218c431b85bf03e60424399813b0349) (q (ReplayFast.packedGroup 6 0x2be3ed80af051602f614287c2815f074c0c2826e80af015c42180bd109600ec3f8853b10b202bc134431980820ab2057c2b31d5a17ac2ef9039015e032420f42698f42332c3ed885d052a09a40be817904df06ec767876684d314942b88fde816f177c78240578632193c138803b0c3a44fc06485df0c06038c22b80b7018611440818ead050605cc2cb8305199609a41aa818304de0d6c39f884f0f72015c3cd435b8a623ffc1abc78f0f520a2c3e3426f82061e6439e826f0f6d0d560c485b90b6e05942b683d284d3193c138913f018609a430e43198c0a0c62197c173103e1ee43cd87fd108e309c3af43178b1a0c5a18cccc306320cbc30e86330c6a194437985550a2608fc238831704da0acc197861d050a03e466186510c6a144c31986f30aaa080e1019254865f033418cc26d0566330c8b18dbb0c6a1944289841a81d7000407591430c0e443c12f86330c5618d432886210de6144c2aa847103d208fc18bc2e3062e1fec2968802862f0c5c42d883310a6445c41243178a5a2114416883f1a022072171c849105e211c427881f1a021ff211fc39306ae2f52075c84301d62164296884b0c1607a60b882ca81d7000442180eb021e02f4425416f8e361f0a075c00110ba2154075816f14de1f0c14881e904a6081c507876703361b540b8884b0b2e08ae2bf907683d329bc3e181e902ca060c63741e98e021d9c027819b200905be15b81418e2a0ac2075c85510ba1f6c53d81f319da1f0c3b3819b01d6013c0b283fd1096165c2bf900c81d71f6c000891d0176327a05ec53100761fc204fc17908c501ce2b3901080970df4402403d9c4209dc6fb400180e6000404f804b1096213c3dc8c2b05621f4c1488e512286165401e8847221e18cc2aa404b813e01cc000804b0a0e02f429680eb10ba21640a08257016a460a0a0c85d0f861f6c08dc291232503ae61591430562165442d87d90f7e0a4472b40bd908621143db8c2b05621f441488e572286165204fc71500e70004025808f003e142c4258073013e211c05e828504da0aca05ec2b50015027e2aa8633013e458a039c84f0f3605cc2ca85970a822f2400185e907423ab466582830fa61ee414a92651b9e37fc718810d00be0734171401f82e638846fb801f0b2a165c5e485e91d5a388c665828304ee2f4200fc1731c4e0e846e48df71c4200b403c8e2b0a0e212c42385550ab218cc2b0855f0bd2458c3af87fd1d5a01cc023803f003e388a04fc50b107a1a4421b87e9060a0c9429d8e331cb6398c0e683a105ba151c34d40739bee01cc03b8dd7015a378a047c5db0bbe05cc756828300162f243ce884710ae1ef4285829f1c45002e07c81730a82165c005803d00f2142c3cd884f053e1ee203cce210a8e38aa01ece310a8e395a005c1731ca237b471381db04561e6a000c00b0002177c3058eac800300f403c80010136080c01e80790002026c6bc8527011e002a01ec00b007a027c23a403d801602f401e89d30c4e012c28984310c7618d4236847b0c121bac075835b07ae1bcc6c885250a421fc42f489bd0c3903ae07585e91d5a0a1c1588c2b19da210c40a880510aa1f0c3b382f5033638ca075c5270bda08fc15982b519da23d4784804f108620544028f0110a902f623b8473013f17742f385eb0a4e023e0b88eac807b274c91983068003140c025803d000201e44e9845b1bda0b741d08dc107d20c641d886e9060e328c6cd8dea80f3000402584a100f21824047809f087612dc1828d910fe1027e42180eb0179023e1f28433083d0006005804b0c121054207808f094201e425188431052027c07580bd07d610044288303015616f418f91330236374c70980010e99046e2178705238e4a3c72340eb93d6216429d87f107920d7a05ec8151086012c183880506ba0bd43f8832f1cbd027e31d848108fe1bac24d8854811f274c64c822d076218d4183916306ba205441b88050fe2014e1e989ca807b002c01e8df91c6e379471d8461013d00f6005803d013e014c6e88dc308c23752029c00b013e014c739808f05663ab404e85eb0bbe217420c8491087e20da047c23b1c8d014e005804b011e027c304805309ce1bac293856104860acc6418f0906aa1d1204fc09f05663ab404e85eb08ea20a204fc60b0476090c292927b0092179c23a91731051023e02582dd0742002c281852905ba0e84281808f0dee0dc42a0805385ba0e84281860906321bbc8d4805305663ab42f585e908323a8c05c80b30c86164a047c2dd07423672029c225048605bc6fb84611c5100f6281804b1bc237c46f68461074e0b7402981d1038a37cc6f385291be237b46f084611b820ddc1bd837d1bde37ac2d7803d0606208441440539bda0b746f08119074e11846e08503017a37bc029837506de0ddc1be803d137637aa029c3a71b3a1bda01ec6031bda37041bb837d1bd60c0c183845309960f5a005c503009600b404781411b7607a404f839b00a637846e08de51be237b423081cf074e0b7405e8def001634441ba836f1be615041bb837d0afa37ac1a983028017073c23082770df61be425c925123a64abc07680eb007a002c79240bd805a018c210409f828236ec0f4805900f2274c04f80bd1b9638dc08d85130c6a11ec34883d3060e362471c411b9c6e372c301865108a6458c18284b70236) (ReplayFast.packedGroup 6 0x5b6000803d009a1f6c3d087c305160ab405688590f0a1d140b6818503be16843b387031dd632dc63c83d6830b41444878ed3199e1c0a0b6c7db051645e2056c001007a1e1402687db015a027c3e187a103de1d9c86d819b10aa036c873884282331e1406f882913a63df440a40ad800200f402687db0f421e146378767013e1f0c156828b17863b3a04fd25d009b000401e87a1005e03ac1358289013e0b1c0c8804d19da05946d1885d0ae249c2026c26b000200bc075803d013e0b1c0c8814b031e05cc09c80ad0082059414380db09c60132056c859000200bc67881bf0ac215b44218855100a0f5c29d8f010fe22054227835e813f190c42c80eb05121e8442e8ead0bfe177c2f48f590c9242bc425409d84d632b409986430c8a041c31a82d703da010403cccb900a1018e14882950f15010e7e0850b1f2100f604e802f04e21c6c158803d00c6181c8a18be302da1f6422c87d30a6a1f1a01ec09d04e21c6c017803d00860274138871b0562181c8a18be302da1e0422c877d0a6a1dc201ec09d04e200bc03c8607221e450c5f188e1007a18cc31a845908a202cc61480ad07b22f54180802b0fca1ccc78987e080f3027413880638e36010e07c8605007b188430e845708a218d45b0813b1aed00ae1998daa803f10dc5f1400b8c0645cc16540098ad20462000c079003e002c00080db007a30ac303910f232e097c8a186330c6a1944310851308e21c5408c82e301b633c4238811900560f5c15880090b22061c0218185013e141c0eb8e3520fa4154765907b02f2166c03181a7200d027e82d8fa51da241fc843908b0392045c030802d07420cac2d0837b0785010e23880db125614d404f817f0bfa15ec021418789aa141427d8179110d05fe3e2819b10ad04665ea82f90729027e22c87528087023c0218ea5035a3eba047c7b30336208a021c2b100861e9c3de87c50f6a12444c1404384ee09e42f190e080571d843b187690eb61d646808754801311c42c8818f047e0f5c17181db00861b6c0048057005600b428583a11f2e3b04826904b00c206b408c865e805741047e58ef32216441c0158061035a04641d1865e8013010c0ed85090a0e00247c94043811e14242839024807b000403c8cf1003e002c06d885510961d9c021809f0f86066c12e803c813f1c540054043800201e4678876701b6215400587150f86066c04f804302ee38ba04fc17f013d061671881791d9d05f63e187db10ba0ac42bf829120ed023e047907e80f3007c005800101b601e46158a7b03e607b442a884b0f86164442c8767033615cc71e907f02fa023e285902880f3007c005800101b6023c42a884b015e158c0f7876700f213ec2f482870f86066c0c2817d030e00f20c2ce350a0e165c71e40798002002c047801f1096036c42a81750306165c42e81db0afe01e42858e6e817b29bc1448bbf10b902be13481f4811f443c8a18633138e07d201ed0230a16417a00fc00b20a60002005c00101b600f4005801f030605f42c180bc803f138c45b808f030a07d400f858302ea02ba0c2c4e301b60a1475685df03e64952047c4e3011e22dc02040bd8b261492047c4e3055a22dc00fc1f50b0606040c287a10fb631d442e400b84da023c18c8001007a02f406d8597003e002c34a408f800209b401e819d03ea158c05e8355011e0a0c32785df0bd2376a1aac2b3033b000401e826d017a01040ce828684db09a400040bd817a09a62b589c6817b060c0c380bd03ea158c27d85e90bb609a48b982ad02e61e843ed87c310960a2c0e9426985660a0a05ec4c703e601041448287255221744258f5910b100f600080db007a0a2405e82b31d5a177c136822b90aa21745df884a833b007c2ef826d109502f601e800101b617c42718cf106320acc75681850bbe1d9c92a85630d42195c69d8ae705ce16fc3a283ad0712334440240af816e3ab2026c5df24a9010e36c80431b8e06ac6e64043835a06bc70c403d8002036c13480af007a1c9c3d088550fb60a1407c87c304560a2c6ff8e311b9e394471f8de9033a066c0cf806107420b7408a8077009a1a348e0836923a6010c074408f8fb61e844258173017a08ac145850b1c4500f600080af04d2023c0c281730fa60a143d3822b0a1600f4711426f8f6a23d414192790ef1023e00080af01b606142cb801f04de193c2b185b6803f000406d859702e61c64047801e84df165c424884f0f36211c2ba82951cad061606d8fa70b26158c32781848017000406d800b011e007c423422b9c6a336c701401f8a16007a0c2c4e30c06149c9258d86815f02bc1378355050a06143029163019a18720c2ccc301b618cc31a86510c9e06fc289859308e23e9c0b9822b0f46216c3b488570516077c0c2422b852208ac1ad875b0ebe3dec3ac422b92562124115885286b70a440ef8a83213220c4248882286ab09bc1428cc301b61ef41aa86330c6a194432781bf0a261ed43e285930f7e1d3c2388c1b13050d5613782850f1609c430e87c50c060a540b981d30f7109be14282690f4e09a406d87d50f1a0804678875103361f7413d4269850a33c402040af81b621543d080eb0fb633c43b380af02e605e42c18859050a077c3e1828b030b066c82840af81d61e84057884b09c636d2075c26b098d015e817850b213d000600080eb00ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27c2b2856d0ad221643b388430aea066c4ba409f8912027a056cfa31fb6151c7e8409f87260e541a482e712fa1fc2025c8371052217424880438e2a0a143d0828922dd0036000800d063a09c4220400d8c06269a005c15d03e9000e543800b000600343b38e6b0e3627ac402810f10aa1f0c0cd822d10520da43e187db10ba0ac4148906e807b0224741400d800627ac402800b021e2154676800d045a21743ed882906d205bc148803c801b000c2b3865503de16da001c00b00861d9c001800d1962216442e804b10aa15d431d856b0ada210c40291a7247a0da494f8828809715843754043801a000c53d87c310b2002c000804310ba32b43a288590a82066c2ba85931f4a3b4407981391fc5010e42a80db108614ec18d87f0800700340a08002807b15c401e91a7108500f633b809e80070004005800d00061f6c53787c310aa216442e85930aea0a448708fc90aea1934230822d1051000e3ed88590a821bac6a185610abe15c428e87150ece07d4402800310ba0ac43e181df05223b4c1bd9212801b002c3d0800d1a8615c442e803d0f4217fc7e380ea801b215442c800b00020c6c3f8853b108648ec45b8767001a1f6c0fa81df0fb621543d0885910ba164c1598575052a426a006c7a101d60a244b7885c8017212c00587a10c02003442c852d1086036c42a857310ba010c075828913bd010e42e803d0f41003600587a100020c74006855b0aaa217422e857103e600f67ef87da801b27ac40287a1045a20a44258855007a0da40f987db10ba0acc2cb82950afe4382005c00b0002212c18e8309001a27ac40280730ece010c2a080db1792156c2aa8843009e217426a845d0ae217f40ec8519037213d40b3837d0005010e0398767045a20a44f58805109621541b480bd0f86066c78b403d879e47da006c00b045a20a442588590a5a210c06d88550b2215cc42e85fd001a1d9c0af856b1ec602b2006c4db0f0a003405e87c2801b07ec0cd8c5f0bc6421a005c84b00020c7447a82070f86002c3ed8253141e1d9c006885903ea077c296884301b621542c8819b0ae6416a006c253040e283c3b388f50f8608b4414884b13d60f3c0b6800d0ab6155442e857102350036402885509d20da40cd8d291d9a420469a837f060e41e2005c84b00020c7494b88430a5a21640f983cf08ba16e42ad859680030004006803d0016010c0258159007a010c129800b10961f6c94b88430a5a21648c1828910ba2efc42a92b10ae2464a0acc03d11ea0adc158815882db094c103852a82b300f402180e384a6081c3d540af9fc209dc7c140639d2609dc753404b84a64aac88791430c6618d432885950a261554238831708822f52021c00b007a23d40b98049055a010c3e187a70f72099c3e2806303a5010e01e8049001600040178043015e1f6a024c8f50e45010e0058173007a23d4000802f056e0ab402480af0f420804145804304ca1e84300803d11ea0adc156800b02e603e4000802f031a063c0f0814b02c205740ec88430ece135c2f188290b9a0f6c0dc84f50762012a057c17304ce06340c7815d03ea015e327829c809300f447a82b7055a002c0b98001005e212c3cd8267051606340c780af02ba1d7c0fa819b0c9e211c071861c801700f447a8001001a01241338603001618740b886330c6a194432780f90dd6144c101404d809a1f743c6404d80c60a2c3d140498a0600f447a8001005e1f0c02487a1009a14948d1805700821d9c18c87db0516350c42a819b015f3b1c009805d20de0d2c836405782ba283c0bd81ba809b0004017803d00921e8447a87c30a06083c2b8804d035213740ae86770fb60ab40dd81c110860a2c0f785610ada216442a853b015e015c0cf8974815f210c7748eb5137613bc773405780ba004c22486750cde056480c834b2035013607c87a10f86009c020876706321f6c145804d10b207d40ef8fa920a2425476990971ed2065c0c983a105ba01740098e9e809b043c63e404991ea1f0c129820702e2283c93d818f031a1d9c27381d90296404c42a403d800200bc01e804d00ae1f6c057816d0c1605c408c852503e601220b6c001007a02bc02680570fb6095c017816d03e606440b280db0b2e368a0b6c001007a212c0578767009a015c3ed8a7b0f862164296884301b6215405ac4db0ae63292057c04d000200f402b87db04ae00bc0f68ced19e2063c42c884302e214b44254057809a000401e878500ae02bc38a81ef030a1f0a057c2b7009a000401e8785015e182c0b88d53009e487c0b740af800200f43b3884b015e000401e8057009a210c027816502da21542ad885d0aaa15c408d87c3016a29ba0b6c001007a1d9c02680bd0f86066c803850712e902be000803d1096036c42a84db056e013438a87c3033605f42b8854c80af0adc0268001007a009c0178859015e1d9c0fa81df0232212c296884301b621542c885732146427c82d8faf1db2015c1d082dd033606540cc805d00263a7c3e18f6d048629ba08cc60b02e2354c94540af800200f442c804d056e02b4421852d109605c430580b7015e0a2431f40af800200f40268715013e1f0a056c0af19e1027e3c282bb243e07640a581ba809b027c000803d009a1f6c05688590f421f0c156828b02da45e41458785030e04647d4418783be1d9c0c2cbfd0375) (ReplayFast.packedGroup 6 0x1fac01d812903a20e942c487130e2247d4651837306ea0ddc17a8007060e00dc6ec4131800214bc42382dd1792179c2f48475091a40e4143835122f504a6087885701f702f46be40e99022043c407408b81ee324c4e980010a8e022c4068ce90a7a14bc3c987e1101e09740b8803b0325022e64c83e9045a11ec23a848d1afa201c4228f1b1075017e4e981030002017c07d842101d214e43bd873d011620fa074c1030f02214c045874280bf274c08180db00be1e0442987431026022e64980f70112151c220405f81b6274c08180010a66017c2c8873f108e203c3be8c9301ee151c0448e8a80bf000429f80db09c6017c04587bd0fd60a1445b811705121d8456787d48117274c000853f0206017c04580f71926036c2a380e90252051c09887ca828f036c4e981170fc204c6044844082531dc43b7811784d6198a074c001020614fc271805f0116324c07b8547056e22dc0fa80e904ce1dc43a487730076077c0238ea91b9a3a6c3498e7c81d300044e980e90eae3dcc65940e9800214cc29f89d3242637d456783ad024e0a2414287a9026209b43da86330c76051a045c0db0e821cbc14282890e8e17dc4ef405f89c6000429f80db13a6040c22387410e561c7c39b873303f622dc01d8cd50e521cd40cd8b6f09a2045c109808b010603a435391d3049e47d435680371c1e38dc6e5836500be0dec346812903ae484a223c4e31926111c0fd8c9301b6274c45b8453033630dc408445393a630dc3ab444781b61dfc45b819b0e9111062c98e8a885f0bec90342f78ec624ac17b880284e315a413841e9863607a2210c001102614e440640fb830a00043758d430c7615c423880fb02b106160008185108214cc41e4185830a00021aac001021e155416e85710bee0d521b7c36f021e1f5220ac8091936206a207c00101b6043c3bd852f0ef910261f587310762324a1f5cc9f00910ec647a87a70762036c33b87d503361d421d8c8f50f4e0e6c1b783b1021e066c3ea43c38e621f543e687c906e21e9a1d8c91d0ea10e6e2b38ca686e3066c17b436f80021f4429787d286b723d4000855b021e155416e85710bee24741aac64906a300041a8852f0f6e0a443e843518f720a443e943178f5a066c3ff42f7808e3b3474c836901be1ef2171c7390eb2023c649414187960502097cc1f025d0a76000883101b6043c416852f105d03de343829d1f0603dc75042df82961c0216ec001109e14bc42242cb853a324c06d85471d16085c0a585830b2d0a763438f0a84f30bec4eb8cf284e31214916426d842607ec10b87b9219a065a133c0010f0214e429f85330ef61dc466a877c84bf000441285391039090e00088030a721fea11fc47f088e2242101c7b30f5a0da43de41e18ad63e520edc31b20a5074e676828700a217a404641a785821dba0cfc21303f6085c0aa87b6833b158c06d865513d611742db85971cf61a820ccc0010fa214e43ec419780021edc29c87be832b20244118f010fed06162978539109105f694b804882f7000429e852f0fd105be8be873c82b3000442d85391089014e000873f0a5e1cf2021c0010ec614e43ae400d856a03aa001c40d08e90006001804313a61284006816f00020c6c0c2885502fa0d2402183e52542113c45e8351000605641eb89d3105220141b48053090e1d1431d88370d6a05cc0bd82870bd24a6c27c80ab0327063c0c6818783de05920bdc7c301be05ec7e84185808605bc22780530c76274c0018557094217a435a8c59228d05f6021816f089e003402986350c7605644028003106e274c414836902fa22f417382fb108613642a585710b6a1acc42c417d808605bc227805307fe199a0b7c00d0086014c24387450c76056440289d31052000c41b80010fe20c741e983b70dd610e442a83691f9a443477a833b01ea2b941ff8f3e80a700340ac88050086274c4148003106e00040b780530fe20edc1f2843922da214420087450606036c42a83691f9a443477a834701e639c405d8ffa80a7000c006804313a620a441b805302f7124442e4053801a010c000800302b205bc402885d106e274c250805310b20eec77d8fd7095e048407986e30e89046e17d8f1e80a7014c42a810f0ab6046a0b7c3d306923c7a0acc0030086274c250804302b21214001800d106e274c41485f300022174248816f22a20f641f284390d6a159420e87a101f217fc685864b052a1f6a0b7c83713a620a442e8491090a0d241e5834f08120e5416f8859001202542af8165009e21542c9857520410566242800d071e457c1c982f7108615943f8853b10b1050617c838e80971594889404380060034000885d00861894025848d0a2618ec375811b8aaa212c2b891ba8097012c08d85e90bb6139c18e8d0f014a316208dc83710ba027c414849101b6210c40a8bc91b5e0ed442c83d7100a0c1c1dd82f521ed012e2f38bc9076a102c18d804a813f02b423a863b0bce155a021c00d00060004021809f017b123449e409f801a21540008003008602b423d809e815b189c8e8409f90ba24f4206804b00a70c6c8de884a8097201440a88370fe20c04029404390aa20dc42e8815105212441ee804b0b26010c8968804808720541ee84910aca027c3a2804318da1f0a025c81510520f7441b885d0922128402587c3015a037c3a2912d100a)) (q (ReplayFast.packedGroup 6 0x1f8c1328161007614ac0c88207017b01240fa407791ea000405e80db0cee05640fa816d055a03e4121853f022a0a34165803f00ee1d4a165c0770f8d00fe0cd81df007e304c828428d91ea01dc3d4411581b61fac03bc03b04ca22ba01fc19b20ae3e647af8ec320a20d9408a8077007e0a34145868084871f643df879f10a636a43b141e983ea204c3fa87370f961ebc3ab8811008e077c0cd8ec282b305f405ec185084209b41218193017a0124080c60b03d102f647a8197000206640ac810108520b2c23e80bd1eea12ac1dd8742859711c4239848d07b612ac1f983bb05ea21020acc00108ee0564098cc6508e104be1b982cb00fa04c4097424f80be097c2b4816106a104c602f88f5000248cc098881d0a5e093c40f810300e6043c1714373a4660dcc000880904be209421585330fc6335440f4373800248cc4f58c86859700040979233101204c440e853d0fc60f2c1c782e707f104c62b2923300be00040a087e30a6e344c40f412f80be04bc31d847b06a2058412f412f8002326412f88250ad214fc1ca82f90fc50406098800080bf017c0978099092a04020d1c2cb102505ee000817b0fce14dc41e410180be01f43bb8f550eee017c03e821700be04bc04c81010c8a068c1a8c00104be20946c38533103d068e09787770202017c04c864500fa1c043ac8155103a17c406d8ae7034504be02f807d0002274c3bb812f103a14f429787e3103e00ec10981f9042e1e540a5829384ba05c40c6412f93a6017c03e8777025e3d54042c56313a600042c18501103e0bec042412f93a6000412f88250a7e14cc3f1881f089e0bec271915d240e17ac0a58287042a07ec3d9410180be01f400080bf014e04bc080809913a61ddc12f88250a7e14cc3f1881f05f6138c8ae8ce922521e52080c05f00fa0404000412f80be01f4000812f020304d4080809319321052097c05f00fa026464b89d303ae1ddc0978ced0ace04ec32a847f1a76068e47f87b2825f1ce43fb81211a821d6202fc00100be048409789d32466068c1168293092a04ec1f48475091a0d441b9877515ba1de21b9c3e908ea123464c863b0cae274c0008373095a10a440c84af075a43cc6be437393a6202c3fc80fb0eb50d4604584ad0e750a4e6768aa2834700040d1822d13a6204c090883308520fa491a8474834748cc14980db13a608b464c83e90c76164c23a848d0346138c75184f906360c020d1c0010a66203c417884f085217dc0d142cb90223dac40c429393a60c1c1368193052611dc22a8471097a199a149c24313a61084090800107d211d424682930a722b744194293908220b41dd8429096109b6000853d0a7e21020c9c0010fda14e43f34131906614e4416412f80be00043bb812f026227ac0eb8c87049e20740a087e30a6e207c0c98582849f15944f580010a7a1f8c1e5870b0726122409d41d7800209c4162881d0a7a1f8a098c13103ae45b439c41d78262017c3bb812f01de075c676823f99ba04ea0ebc0ef02621fdc02f812100021d640238cdd103604ec0eb881b224a12b43ca848d0d69075e3ac87770002109421687e3117a0bec40e816502aa09ac75941318eee20240988739011233a447f87950e2a1eca098c05f0eee04bc0008135190e04c438081938296448a098c001190e1d648db9123103a052c2c191c3103d04be090800104be209429f85330fc6207c01d8cd509c61fdc45b875901d2202407d8739026a206c64389c481f7011c04480fe81d3113c17d823f07ae0d8202fc0010206017c3bb8739192603dc074825f104a036c29f853310461f8c40f854909c603ec3ca81298b26491a07dc5fb19d207e489280890b9a109440483db0d9903a602f8777000203a440e853d0fc600ec81c87cd1056197470684250f2a097406c40e980be1ddc00080e901f6109466e88c5103610b43f140fb82061ce421c812e81d3040c39c80db104604c440440858a6e1f8a02fc1030002017c04280db01f61cac3bf8c9301ee151c3c485f701d21dbc676874903362f9c3b640fb81b6040c00080fb02521d04045810319da1ca4892872d14f6096439781fb16de0a24464412981f633b42b189d30002324c0948193224a075c04483f9208e0fd20ebc7570f26066c53d87ae8327036c4e98001111e2042094c0fb01b6274c0008193059620442148128832709ac05040fb81b6040c4e980fb0e621f543e5813181120b2a07dc103000203ec098873f0116470a0a3c1ef19e1022e4e9808b0e6d04c606d89d3192603dc09888110596151c050825d0f263f7c40c4131800202247b982cb025308b414e40fb8002036c0818583029603ec00089d30e8220447b9888f053a10942158477110a1faa07dc10313a603ec165808901420974487879281f7274c39b9123011710a4116873a810b040c4e98001010a1cf4029853d0e6600ec64c8443063611ec4d2408593a6017c0008c9301ee022c07d8089010a203429e852f0fc200ec81c8d750f9600dc33980a1241e473412e8da10f2617ec48790e724d60a4c8a08151034103ee000840f0efe151c81c876f0f1203a62fb864905120a44142876c811703dc649805f0002022c207877f0a8e03ec3c4408b80be022c07489d3000220fc406810f1792179c23984771ee60a72074c0f71926274c2cc80010a7a14bc0748131021e) (q (ReplayFast.packedGroup 6 0x17c4098045000214dc2158849187a138c17391fe81d3028400088030ad2011402f881307ba335417c8849227217e426d812d01d10286134805f008a000429f8533014203fc08b8131028a23d453d828701d202742f491ff05f202bc3f441458f5233543dc4131800214fc299814502960114139819b0082404c0ec859d0a9a13542e491ff16de0a0417c828901be4934399411781fe000429f8269014214cc3ef87fd04d600ec08b814b026201043d68171231a404a098ca7b050a1e4414488070bf6277a08bc0010a7e1f7c01d826b0a661ff402f8191031a05c4024809d01d60264163811681ff000429f8269014214cc0fa813103be03fc146819b2026436c0a5814502da1e420a2c5690d5e361c17c87e881430004299853f01421d7a098c7c90fa633543e340ff800214cc29f80db01fe1f7c3fe812f89c6045618d860924a903fe000804501d20b0409085330a7e017c1e080db013202bc2c8880f0e7e022455b40af89c602bc66a91ff0fc20b9c1ee80f781120fda074c2670ee502be3998cd50e6902863aa8cd50ea5022e3af873f0efa1ee406f904e80ef00044298533108d017e050808b00be09c406d804500ee1f243a887d50f8e0da422782fb2492199c39883ad243101de045827104d602bc62d80db0fd6011413887df06d21d4c03b8732815f113c17d866707ae11fc78f408b80be09c406d8045000214fc04587d904d602bc62d8742815f214c40183690ec601de0238ede80bf017c13880db008a000403b807d01260284057831f0a7e0f543c0880310a61d8c3a18369008e05141a08ef4814309c42b580a104f2113c17d83d70ccd02be03b809300fa0adc02f827101b601140fa80af0f02200c42987630e860da40238ed51d9a06ac10b40af8002011429980af0e921d4c3af821705f64822057c27101b6077c0578213042e23fc56781f702960a2414187a9085e1ee2057c77f0ee61cac1b480471da901de8b6808f0142000403b87430a7e1cca050c00101161fb429986ab0fd1022e00085370a7e1aac4244077808a023c00082b704e2036c03b808b0a7e200c4298369047e03da045c7ed03be022a047c44f1189022e3ef87eb05820da409080f680ef09c400087630a7e1d4c01d80e880bf09c406d804508b623d433b809507d605b40fa82ad01f2017c03b9231010a00fc3aa874b0e520da414580df1f8502161e1875080ef23d400087bf0a7e0a3202fc0db0002214c29f8114807f066c01f88030f3e0da4145906e808b017c47a804513a602543d983eb0f9a01dc127825f104a036c33b816d10461d640fa82ad01f200fa03bc05f11ea01144e980950002075c3fb80770eb20994042881d0a7a14bc3f1881f089e00ec0878c81011e03e479081710e7232140c74085808a017c0b0808480ef0e6c02f404580be01dc1cd804480c70244084404580be23d4097800102b204c402281d901161d5c3aa87510e9e1ca40db813b0eb610a40938f27057e018c1bd80ae81170564000805f025e01dc098804503b2065404587c90e6203fc023813b076206d2045c8f500020b2c10f808b008e0282045c8f501161cbc3a0912520261cb40a5815a843f23d43ff87ad062e404c86d814b02b61e42050c8f5059609940da81b90296028423b82b102fe11cc8eb85dd0bd6088410f8249048e029c0b8852b122e05ea050c1b9029606d447a813b02b60ab411082bb05820284145812704dd08863ce819b0f150656000805f025e23d403b8159026201140ec87f70e72011c165808f036904c60488f2118f22a743ca8c87224901160ac805f11ea00040ca80ff036e011439c872f08ee04c43a341b78eb21d3c23b81310ed103fe11687cc808b01dc0ca8159025e017c47a800105960a7423b82b108e211cc24685eb036e011c07f817f22f635f41488571008a42142dc40ff9d8e3b0c15c80fe836f1eb4630880681ff06dc11080fe853b017c47a812f0f661fdc023829d01fe01f404790db036e1e540a582550fad0b2e06d855b06a90a7602f88f50f6601dc0908351011e436c0db879502960d6a0cac07702b204bc02f88f502760d440ca8635015a1fdc3ac8739011e206c3e68047024e3a9a0cac05f000206540a5829d0e72022c39491251d721cb412a82e30fad0a760ca814b00ee04bc02f88f502b20b2c16b87cf053a1ed40cd90db0f2e0d6e12a846285af017c097807702b223d4000819502960b2c09d835105ae049c3e5840908523ae406282e38186064216bc35b075a24442df85b90c7615c464c8823011e25d440e42cb80021d5c3aa87510eb610a40938265032240ec683419580be04bc03b815902760d4400081950ec21d5c3aa87510e521d6c2148f01024e12c43ae83ad1221065602f812f00ee056409d835111ea000416b82e305960d6c1d689110b7e18ec64c819486b712bc258848d127a321a171c05f11ea04bc03b800105ae1ce40458737224a0b8c396435181b60d6a171c001193601f469242d78ff20a743da873b008e4962165c1270f920ec48494159825e017c03b800104c601241f586570d463c8403e814b02b20b5c168812102720a2416582e30e8e350440342e38bee45ec324848d0ae216dc31d85630ab611c40cac19510390b2e3ac87570eb602b421484b10c76410a0acc1f300ef04bc02f800100ee097c41286770a7e) (ReplayFast.packedGroup 6 0x5940208155000214f4005826b03e6064401d817b07fa243c3c7403f80460004020853d001600fc0bd87c70ee20fac0248263123a012e0f981710176063a01fc02300be002c01d803f02ca1dbc13581f3032100fe011800b0002010429788f504ca00fc3e9836f00861e9c3c68201009a2dba01fc26500760004020852f00160fac024891d03e61c2c03e80910242063c0b880531a821ff2011c0010016010402f8045007e008c02580e50eae1d2404992270e521d6c074c483026a245a072c023009600ec01f8001008a002c020852f01ca103c3be877f0eea2f3c3b983cb21d103968db8155084a084410b85c909ea0b9c1f8835d0636203a011c05f007e059400080450016010429e852f02f61d4c3b8810f21ce05543f5878f0422085c57a825d02e207f40ff80231ffa400c80a81cd06da1af2025c05f007e0594000804500160104297803b089e0b148b6804b0ebe1d243948755021e01fc3b083691e62469c0e880e901ca037c9128fb704ba1d2a074c2171d6e03d47c540e5808a017c0058001008214bc3af810f0ec20da426c872109de05440ab838103420eb4365835f0cca0c241f182e480970114005804100be00fc8b682c502ca012c20787730efe1cac0238369070a13bc75b404b889e055410882170b9201f427a82e7117900fe074803b04ca23d400082b7008214bc01f87b90096081c081404b8f1603e489284250f8a035c0908c4c807f03a413288f500020adc02f80410016011416580e5055a00fc26c804b0e9617ec100828b18f6178c856404b980a066c4ba90db0ae21e441e58565009618d41c9403f8ec200fc3ce40e591ea002c00082b705960994020852f040e03fc0728846820705c4305902681ff3c841038001008a03a401d826500be010429780ff0ebe014c06f827f05b903fe0b8860b048e46640c740e984ca23d4000805f008214f4005817b0ea61ea408787eb0336436c021878e81cb05c4305917e8143025c918405f80e6002a020c00b00e601043bd800100be1f4400581650eba02842ad810f0aaa05ec2b8803b01ca21143e88fdf0f3102863ae804102ca1dec02f87d10002028401d80e50f3217ec0fc8d5505120a2c14287b681cb09740c6819102e2076441e82c10576470c0908289084a29bc06c807d033d02863ae883f008205943bd805f0fa20004392804502f61f9c050822504ba05c40c481d901ca48443db40e5833641847cd900320460db4072815302d20aea050c79903f217ec1b39125042620b4215807d19ba203202fc04100160004676826b03e605940c8803b02f61f9c81c83fd02721e6490e882c808323d43db800b008a01041f5891d00fa0244090816e808323d43db800b07361d7413287d1007a1e64156803f85163b6c82e403d91ea099410382b10f55002e000803d030a09b40c980410a7200ec01f88f504ca065c02f81990016059c0b887990bf64502005c18d0016063a02fc03d007e09940c280490087182c0b8820722fd00fe01e826d032600040208539007606143bd8043033209ac01f816702e21e64075828924d5010e01e8001008214e43bd826d032600ec0c282b700be010c0b281f503be062c0b381710f3207e42fd91250582084c212812100fa45ac11a405f807a09b40c98001008214e401d818500be052c0dd81d905760a24142819705160a4c3cc405f807a487c5e08196808301043c088f50f7e017c3a180911e4208a4081879f0fb20484629405f80821e0447a87bf007a0994136819300760614281804501be3edc74e8dfd002601741a5831b1f69010601e826d0326210401d818500821d0c049881300be01f4674879f04ba05c47aa818c81270004044913a80bf00f41368193089e00ec0c2805f033209ac06c81390d760f5c874405f807a09b40c9844f008200ec66e805e80ef13b42e6405f856e1d0c09d883301b203448b3825d051236ea020c03d108201140008041020604d4419922722da204a020c03d000201f4049913b084100fe0c7818d03da059201ec0450002036c02f826901420ddc01f881310a61d8c1ee8369007a0bdc49587431d9a01dc3c080410362415c0fa8229195a01f4628883280ef0244790822904850106134803f01b6017c050804510a60da401e921f0f7d00f63b1881311ea262c3c080990e86011c01e403f808a028406d80010a6601dc1b4803f0e3623d41438a7b050a177c2f482890b2648843d18789109e49ac0b38522807f01140008269014201dc1b485330a7e017c07f803f0082096408b81d901d2066c809912b0aa2052c2cd84d511a213f2074c0e90ebd045e00085330a7e045c0cd87530ebe00ec08cc171031d00fe000804500be09a4050853f0a6601dc1b4803f01fe07d408b819b0eae1d4c1ee844308ca12343af803b0636106c08c80f8822f01141b4912b0b3a415a07fc74f0f521ee43d783dd08ca123407481f50f4e077c846825d063603e478340e981b604a4020403f800214fc134803f051a05840fa86a3009100fe0be804504d202841bb80010a6601dc07480db06d2017c22d81f5010a07a40b6848f063203e406f803f0e5103a606d845b01223c84084831901f218ec689832e80ef000429f80db0fd6036c09780768143036c00080a110a61ffc03b853f19aa1faa050c0a1100603fc3f682f901d247fc8aa87be81ff)))) (q (q (ReplayFast.packedGroup 6 0x25248f6921681a3110c06844958d56257a1b6c53d06d9123e06f922e88db308c3a24469863a360a232c87f011228b2231c3e513c9115e1f2913713c9114e03e8ce488930a2c63d4447824e4992220cb79114e3dcc5b5442f935e21a409389728843048493240f181e2499220ac15f029905165d490c9117505060a0814488230a4463b440f885a254a13dcc7b04f61c348da8da086bb0a7c8b742ad855a0d7212ac60904a900de00c8036808b0cac022408b8be6022a205c56315150be632c82f8881314742c841d3995a074a1f1c01308910f0e21c86d6876303c494641f18ace07c21c4c55d0c590e0600091bf2316353a1a5c06706950dd60b9818e86e7195488a436f812a06621b6c6130b8234721b3c3dd187a29b423243658a7a18621aec05106b715b489743558be2313a1a8c64f0d850cbe241916086330c6c30483e508310c5e09a84ce861717c46b142c5858a2792184c53109ae0ba217cc47f1b710bde215889885cb055452342e385c6302c2bf8c1085c715d42bd8c0685bb303c60b857318290b5e02381b88597121420042c58992498426642bf83f6085215bc4450c410ab62af912e853b0eec2d4417b8aba05ea149c29f11f10a3e25382bc851b488c279427f89aa1704691855284f30bcc1fc42778a7614e45ae426f962e2c9c1788b6684db16b42d5863c84cf0be435742638cb234ea01bc33d1d92483401b425f8caa08fa12ac4430a1d06160c28eed04aa14f429b8bf284ab3bb45ff84eb1dda0c2a128c26521ad093e2b081c084930eec2d142438886476a11fc625128908d62c592848443081c12a90dc843f42c483382771f7507a60ae815a83cb081c351825124720b420ebc47f09a507462158618839b109430c41b7929624bc1dd8912834f0da4234419f83f60554827819b1e2a03d410a419d87ca0bf20ccc43910a1065e2ed85dd0d9906562af856d00a1064e2d781f4830b2bf45818eb116b105fe2af830c82fb009c90a4159804e005c0d5813f006619cc33d920f23c62a4c0d0815903ca0a3c2bb86a482b307140ac408586861294042417b89ca13fa0b7c3d509020f620b4c51b0a3e17b201bc0650065001e36291cd0de219cc18a8007006d05660d581e682af0004744415395d610a456c41498d162ac41458a52828b293457c828b155105060a089ef053e29a20a0c2950522276a098c68b052a0a444ee412f8822102c2f6412d9a6642e202fc12d0522017c14a8ad6825b298c21489ed053e299a08bc94f126210a4491410395c2224c044897681ff183420e40e595d23cea06bc0d71e7e0df474240d786fe0de474140d5830e0702057c069068602161e281490065017e148829513b1013605684a0808b0cb46d84041866e440a01fc0891e69008e093917c801710ac44740018046002c2b188f10046002c000860f00821dac01f8045009a0ddc13889eb00be1a8417380851e5202bc05dc42b085a202a02fc0450002008c005860f0ed609c422d89eb0942158c06d8597063a02ec02f81d90b6e18d41ca871b05ce0214212926723ba03e202fc00100be14dc39991810fc9017e39f9181105d0136011800b0002010401f856301b6013406a85970176017c0ec82bb01ae0a543c785370f35035e000884f0a6e1fca06ac04d007e008c00580410e361a8418084e3198617c4106808b87ca477a026c03f00460974026808b09c605c48f382b10489022e000803f0046002c30780410ed6051c022856301b6165c02f81d901760aec1448a6f01aa14dc045884681ab1fcc14887a881772224000405f8b7216dc32a83d2809b008c00580010c1e01043b580db060202643508597009a0674847404d8016008c2b18041060213e42ed85e9231209740ba917e8083002c011814701b6011422d804d00be02ec020898b0132339205dc0230016013412e80938ac605848fe4041807e0ac4022845b0016008c026805f04ba0004020808505ce35bc2f487aa80830134011800b008a116c020405f814a017a020c25d0076158c06d80930caa0f3c0204093884a1284724404d808a002c011803f0ac6036c22d925d01f2013422e84a10886024c2cb85b90836451c1a484f88127116c2509292810b30f432e881880a705cc0c5404d888600fc01d804508b6002c011925d00a607640f780f900be01342b180e90942451c27d814b0302035c06a812100fa085c0d3405f8ac60bec22782791ade12848a3404d808a116c01180db0016050404280f908860132029c16104ca160c7c6404d813244c40684041a1d249a201fc00b0046158c06d85f1008a116c32b8da303e6244401f8cc3013a39ac31e85970d420e241e982fb091500fe0058023252e29ec01f8da30ae207cc135856301b6011422d80010c1e2a2c2cb814b0d4205c4305818f00761dac052824522520a2402085431e5603248ca817f19261d1a020c0230016195c488843f226e12340008ed70c22192c3c4921f0f8900fe0058ced004600046d18571007e1da42fb8ced1b4615c413580db0ed2165c0b88fc7048900fe6768ccb0e960a242fd86490ed1008e0058001008214f4297805f004600fc3a887530ebe09ac0f9803b031e06440b8804902c900fe02f803f041e059402081550046000429e852f009a1f4c3e3803b00a60974873878c80a706340b8890f0f19013602f803f041e) (ReplayFast.packedGroup 6 0x168c2b88ea30dd303e46c146e386360f5c1ac46df8002186236dc0010c291b66243811a8daf0a7c4ef46d5812a3372366cbb31776247c2d88a8e8d8f30042978c0c863310d418c46c585ce237a361ca3f085228a2227c44f0ccd1af64ad842912ad1abe1738d208d5b07b426646a59472288c4ae8f7310ed1a860fc89e086c310d445e4149860e0d82098c13102911a5e2e185fb0bf249cc34b8a148d3717ec8cf4697a38a2912343c2650d0d1a565d4842917bd1a4e5d8842917c91a468ce899a8d1b28ec2148a248d1700ec13581f306e91a26521842914591a1e01d8095089e04ec06c468584d60d8a340c3ad25490a3e147865c8ceb0b9c84842c5858a3daa147cd5b052a0a3a25cc56d097119be8928a4884a30584128402b8056364472c83371ccd197e4f78877147210b4093903b142610e46c0465382c21422328c2ef16fd14a6500842b144514062d88aa48473064411c818a89fb13f428085e70a51142e216850a89bf10ec26f464f9e3e10d423c85428c7f00ec12e81908b7716ec8e2462d83de1bd2315c4770c790aae15592428c2f10d478f9229226a403a0ebc44b0272075a231c4330606118a276c1ef09d906e634281b88b7b46ac02c45b78876265a2d6c1df247d16ae0b884e70dbd14a631d840089bb15d412444cd84d60d32045c4e7011512c614f8cb4893f2d542d8890a84ff01dc3f8423380ee29f45048b5d159208cc59e827f113a0a7c8b3427f80ee08cc59e8b5d14fa282414f85ff23f6192c598848d023908ce03b8b5d141209fc4c3849f0a52195453e82010962112c23f8ac914120a7c2ff82328963227461b8b28893f01dc13f8a7d1412261c1008213089301f482c427f80ee14a432a8b5d159229f4504829f0bfe09fc2128449113a123c59884770465112632a8a7d1592282414f85ff090608ca13fc07716ba2b2453e8a090fde09fc44e84a3053e17fc2478c4d057631543258123024a072c1d5849884ff17d4294865500ee29f450484830b7a2d5457d8b5d04020a7c13f8b310c4e365c5b7890a87cf162c47642c5891a0b12167c43308c50b1623f83e519ba10cc162427b82720b3a118c49f096101de2948d1704f614a41ab807708921fcc1f3865d084a133410084dd04622b1226ec5fb09ba30cc15e8127245e037c2c08b2c89bb17ec44b82bd094e192a266ca611106459c53c43e7889217ec1ab9125084a13742d5888d0f7611fc32a84cd09920f9c2478ac08b5711fc32a84250bf608ca26ec47f0caa2984119c233057911261ab8a0b13a221bc4f3844922ce27fa224c65d084a17dc32a847f24ca08ce090863e80ef09ec1ab852909ba109403b84490b5629d4561869f057a16b409382328b5b456444a45ab884a0d5c2d682010b6e16ac118d18f0a5e08c456345ab884a16aa2dbc4250b562b12269c65509a516b653085ab857a048432a82bb22f607642468fdf099a15c431d85b6889301dc26e827b14fe227c5658f8f0892037c1168b3280ef13742128357055e14a45058a0113a227ec929862b22f612341b982ff13f20bd403b90a904ca254a26ed12509b9134e1e6848109a5137632e8a0a84f709ec68b852884f745b430b835704f616b431685ab09ba2b0c89244dd8bf6137458f864b091a124408e8b1c84671eec11944dda2de44942148425091a08ce10085fb228208cc74b864902ce026c26e8b368b572c842d591248c5b14a41ab86170c5a09ea31fcc33099916b629483570c2e09ec31685ad224918b62418655224a109409a87bb099909ee53f8b49159643f413d461786ae14a45058a0113a245b431684830c2e254c09a8655136e01de0fd89fb0bee27f41ee918f00ee487a316d2530cb9185e2fa8655090608fc502822d13f617dc4fe85590c96185c4fc848d0e1d14a63f88277800209da13fcb5d053e08042ff8b4716520f7461e85cd0a5213645aa855f04fd0d3632c834c84ef463c50582771fcd18ae116902c8c43024482c42318bfe192c2468231046619240b3809b09bb15c426e4277969209dc5ad4611824e3502303c289256d178e21282e700fa22f21bfc5e306fe0dec1bc8edc86ff42d41bf8ede8bc73b8485d837d216d0ab68c882ac841308241328a0e8b7b17d411f45b983be46022dac5c10c25163e17a858f1d5d16b653a8a7c8b573d2c59a45a182aa0a322cdc3f1042516262b681c08afb163c30a4467891a119a13dc201051617ec8a0827b046515ce0ec8cb68ab313641b483dd05ea0fcc69691271e621844944454981be011c74a453785ea3e72295c3dd03f617e410245299652205c5a342cf84d60b3a292c5610c79148e32a90b282c7058c2b591fc8a43159425c451f8bd63bfa203c28b1536436a04bc097080e17ac10e451b88fe1322022c0451cee4a0488243eb812a0faa022cdbf008a39b228cc2e709ed144e87590df0a8e41d2287cb4317f63fe4608450b97d63f4c5ce45098ad2361a020c3250081141687d91090642446227fc8f5056113b62b3845c878b0e7c2cf83c489bb451c4b044cf96262d8c1798b7a8997019c6b0830e898f0de42a544b98be61e9225bc42b08522422258c3e9083912b631d855685c7422477e81ad214901966078c170a5a300a00ac01500ca2aea16ec2e305b90bf617e85e70f6112ae89683690ca5129618e83c2893b00ec22192b48937)) (q (ReplayFast.packedGroup 6 0x2e92163cb9905de2dc20f2cba305de2df20b7cc010a022fe2015c26100560d34024860d005619640b782c703c905be024802b04c210fc95a416d927214ec4a5402b84c203741308c2f005502fe0b78bd48057012464f802b0b6a05b41c786570aca247453b85210cfe02fc1448305068a0c74196438f809200ac0b6866f060a1c0a0b7c16f071d19be2da804902da081c01584851a6a13a42af8bd48b6b1be4024450d97ea2efc601449391722f1c553848f14950b8e3378a5680570124615804905c600aa1a2c7f10fca1f8c80087f285c71be418e402b80921a8c28683d102da07a437c818507d60884180817500560d1403b82e30fda1f7c1dd87e4868b06142498d39068909fe17f827e8a1b07cc32b85f50a1a08841e9817123ca18ec2da450d91ea345a1a2ccf516a10d061808705068a0d1c19d83411cb90cb62868d951b4e1a5a190c32d06420c9c19c90d8865b433c726832d219503962ad85be81af035c0728f38811718940454705868a1c1419e83351ced1c16730834321f116d611f91f6895316d425482fe868b0d143828337067239e2382ce75067e446237dcb5916320eec59e45b5890e122417f43219c9e0c847294045808a16d2375d11b17162ee44e58bea8d9b1b3450946d78b2a155213fc02b04fd0d1687d90f5068a397a35ecbb505de2e22337c8c7156a310c5e9453784c24312249cb5916522d3c5a3853716310116762866e805700ac02242d189260b42352c5350a7629144998bf70b622a8234bcd951b3d19de546819b123519be5a68b5a8ccf0edc5c5461185e6180e1f985c709e116d65a58b5689c3180c27045299fa614a2118c60d087e029411845298a162c9a05ecb51181a250c05e8b86895734ac30940f1882203c447f404380861bb43ce4069873a01a224ac9e910e6275450f8a2d01be49da1cdc3cf0ccd010e1cd80010c2a010c92d439b80021bb41cd849518f2463c30a85c510fe259c61b8a2c892b0e6c36a86ed00020e6c8c789671d1a3eb2202c14b1a050e6e202839b0dda000424a86de880b0e6c27f8404873712ac1cd84050dda000430786190c2a40b42fc8cd50d1912ae1cd86ed0002183c36f860b205a1af46968fad0c2a0b9c2948d2124e50e6e2028271080a1bb400086df073628e469682e708bd0e6e216839a880b1bb400084050b69125630a85f90cdd101620286ed000245b424a80950cee185430c85c3084a12aa24ac0010dda10148b684950c2a18642e184250d2e184403e84ab91f6023c45e82e7095627e42168a10895712ac43a88e3145e0da484846119f5a256c4aa88650c22233a24ac0010dda10148b686df0d4a1254508842d011e27e224ac42511f6185424a85c3011e22f417384ab10ea28bc1b491b3224d12ae21684ab13f91a9603e84958c2a3eb42fc84948d2f27b44a8842d1f5a279c03e808e8d0f1a5c3094405880a1bb400086150c3217e433780010dda18642128405012a22f41738d2d0f3119be021868c8c1746b451144058dda0004307860b080a185430c86a50bf240b469686af0d19101637680010c3219bc1cdd18f12ce0e6c50583e51f5a0b9c03e84048cdf10b437d89591421182e376800122da16d630c918f0d1114a621483f11a5a1bea27fc48506dd12de215861288bf10e46c944578796199a06ac56701aa06fa0b1c16104ca00ec0c8816303e90f1623f811a8737463c6968a4c865f1dac1e58fee85ef2eac5b28309164909de0a5858884a7138c23442478c1e09da121c06f07890826219845683af196419741a38cb2075a0acc63b253d02160e2815880d301a4042407780ee47ba05ec3b9223d01de8f984b7085a2462025c56909f5010e021839b00861aac132815d2566283c2f4811503d20824307807708be01f4000804b087e03e494d848d017a10ac0d140bd8c2633d42fd87a28097183c03b80010dd21b5c33740438086138c0b0898f1b0e15a413292b3060209940b0816d0b0602f41b140438086091c48e8243193e094c02542478486081c305825302e213fc1234243809223d402182430daa16d421f89eb05fe183c03b800105ee184c67a90fb0bf647a41788a1c85ef183c03b842b0dda14a451682f7141916d601d85b51071090e34380430486183c03b80010e0a1ba63078fe72059090e18d92a504860f2c1834687812a10e48b68d81117a1a1c18146cd85e6283217bc00105ee0bc46968a268cbf0bcc1788a808b6b27ac183404384ca010c2da450b8c1e142a2dac0490cbe000430788f50b6a1bac49686130d9a10ac37482768dd716d432f80010c323f9c36145b58cbe0994000860f087245b404a88bd0daa088c1738687029613dc13b85b5085a2f6a366c6cd145119be30985c30bf60fd451445b5800216d400084f30cdd197e37c86eb0c1e09dc000865f0e3233d48f48711224a0bcc61e870e8e3310ac38887138002463a388c6d510311c3e1168a368cbf1bac307827704ca23d432f86d780021b5c382ccf50c2617ec9008a2d1a5e293236bc60f1f1e29d48168b390bee1b5a32fc001087245b41f58095044622f40a582e709ee1bec32f842d24ad1c0e1ec838e8df73f9c51c46eb8dd61be60b882070c16094c8bf46eb91ea1baa374c4550636182437492548def01347e746ef8076110c18d89a48ddb00047f346eb8002110c18d92a5075a) (q (ReplayFast.packedGroup 6 0x18bc024823305fe07a411680f481c713dc10c80e2820b17ac20140f582960124157812f020a17240c68115040210ac40b84f71dce3ccc7df853b01e904560a581050b8e04bc03e81150856205c1fb4115820a172424a8115043313dc7f3853683d30124061862f0466000c09884e70446086c03e85eb03ee100c0ac818d040210ac40b83f707ba2f640f48a34840301240c684950402045629e8114840307a47f38bbc83d317fc32485711a850636096853d0856056e7f3849482b30bfc11982af072e04b429b90d0826302540ad412f85a2041429b85c709ee0fcc08ac53b1771030e21f80038006030c38340e586ae05040f48130813f0d5c0a08131013e07a2067c1590dad032627b8a471d7d030e2228002817f010c16e8c0f15fe3f7c52840ad954e292c5fd820104d9000e001803b009202b42218002815b04ec92f405f8a72163a001c00302c2052c02480e5046602fc096805f018602b4171838f1e922e7c5de8a2b172a12c454840c38006017c05f8049025a03940b0823302960abc17f80cf018635cc064853718ad030e86880c320e5033e02480e50006058411980bf084a03242f4821d00fa205413c88428193012407280030296058411980bf025a017c08a8609019e0fa431382af0bea03242f64115822a14345fd41158a6e234c57a8c06819f0b8c1c7853715e9017e05f805f000605840a5808d09aa00042798842817f017c0248043021e02fc04685e70bb60c7407c841e817f012402f8043021e45a202fc0490006058411980e502960abc02f812d017e0d1406780ad05c60e3c29d8cc4819f0bfc1e8911b219e41c4061c6bd0a6e187c33b40bf8092017c096800302c208cc07282af017e0bfc1e880c30dd6438c86785371ae5030e02480e50006052c0b0823300be02fc06783d105fe030a067c4d5020a210a061c625009204b415785f50186000c024812d055e032610c82c880bf012400181610466052c07282af0086017c05f80c907a20bfc28590d121c60b4419683bf058d02fe0b0855f060a02fa064c0e5084a0124001814b02c2010c02f823305fe0f4406484e7030a1a1a064c0490086189415785f50192030e10e812f01860c82064c00302c21094072804900860abc2f5821908060b4406780c9184622b44598877196a22ea067c0490642104c09d80ce80bf08cc0a0853d022a017c7c74115a54624b4309400380920394157800309d200ec08a818d02e6043c021812d060e0f2c056916505c62aac28f4307843600ec0c6819102e617a477185df029216bc953411589d201241578521060e04b41a2821b0bd2045416e858d203e41dc777922b035e3d644a0430781ca13a410d85e9060d148607284e90092086c2f48043060f0ed40248163060e086c2f48d21179113a6001821b0bd207dc111807d0092039415785211dc608cc274812d011a09842da80ad05c609b413c8077205a3e3c21385b1153d16d617f861f202e3b9c86885b520d5187e17782f3170114de17882f316d11486001821b0bd207dc2f5822300fa039402482af0a4204b429b83eb068a127c30f80ad0ca60b8c16e858d20ee18ae3b3819b0f85127e5048b5d093e29f229bc049025a0abc1198537068a098430f80ad05c63cf41c7461f87a2446c80e90e31dd641c42dac1af00ed14de0248233025a0abc1da840305fe0f441c786eb203a438c77590cf09de01dc0d885a904dd14860248043076a0fac2018233072e142e816850b091714fc7f340038886000a201c4ad08e5000e212821b0bd207dc111807d009203942018ee3046613a40968003015a0ed4171826104f209b65538b6f127109861308920800703940248223043617ac2f484031dc608cc274812d01860abc17f826d00060f4c190426d8436012415782230bd2030c07284030bca13a4096808d0bea122c171819104da147e000851289d30124046804288db446c37d44038446030c02481f503210fae2ae8556872f0b44290853f230a33d46958ba885a314f41b6861119ea2daa072c049055e025410e85eb0bbe0394168812d05910b4622884030c6a187a164c13b08d903d607a88ca81cb02540248043087208742f485eb095a100a032c0e500c90a2e1e4855f072d02de0bc80b684c32ed45b78a908457189c31541e989ae13c418482f30cbe28341458acc82b7147c10e410589e614ec13784f481c70bc4366409f826214c40a040498056098401d809f08aa04e495a8048815b11ec056409f87d6012494b802b185609848bb807d02b6052c10381e9013e00ec2fa860d08864ad4071822100020b24082828902e214dc16884e90bda0f6c2da870b0cde08ac6448429236220b22dac5b50cde10a43b3885910aa210c16e8faa8cdf203466288108c8710a45d44533977610a45f6410196ea10a45b340e58d8e14cc29c8bf6813f0fac01582610bea01240f492971e4230ac080870b0cae07cc3219183047e0394090828909160eb404f848d0cde20543b38745108639fc402466fa2f612bc41d4101809200ac3068443014a04045e485e70dae05642a146518bf2213a082c175020916d6417882d1e4620ca290cba518822f12280c635059a041a249c52d0a7223046078a51179a123c557438f8926300a1a2c94b18222ae452d85b1182d00ae01580490d4605e4110416f926e05bc524432d8ca2) (ReplayFast.packedGroup 6 0x2de0b780bf1e06010c00080b71b0e04cc322416f817e3c0c656804282c302247d64149829210b47f388da82933f9c47140bf817e05242b58f62829305840a4800102db3f9c0b1d18f08ca3eb20b0c00300020576797861482b702242554149817e05242c181f302e609ac0c441498dbe1094067815b02921bb451f842d140d05260ad86df084a033c78180bf0002274c0a48fe7143105267f38a5510f6239c5038a330292011c1b483350705056e36f8425019e3c0c05f800102c2057436f8425019e000405f8f0302c2274c0ad41618cb205840b18fe7058a28720b1cfe7142d05860b18fe702c20b14505416187723f9c2d1857510fe058447541639fce28141dc8fe711ca21e40b0c2cf05ce33420aec15d085a3f9c4fc415d9fce28420adc00102b600040ae8369198e058490382e70d661b841c28909008e225a0b0cfe7147610b4501415d9fce28bc21689fc82b73f9c51e842d1409052666883ad0345050e2e886d2817302e4211412f8caa08aa08ac56308b9042621c88bc816f186405b8614820b2f7445c812715ed03d6179805681cb14ec308403d889a2f8a001c03d0005033e17d84fc818721543a287c30ece20141b88828817f3c0c0214049860a0e5201ec049007902de2fc85fb0d1902b623f825e8127162c03140918a5e463a031c4e70285000e13280028083060c8f2400380821884001404191ea000c024804100c618ec31a8555008602440498459227d024e00082af10aa04b428940918006012402080630c7615540218ca7091211f431a916d00020c0405692ab0126138430e80e50bba0242056c829100a20dc40a91b9093d024e0499172812f030c7c28f868127177c5184091855e024c85380908127024c04b816f0a6a1a945f8409787a214ec2988b8304de2f841db90ce8127434c875851303ca473c7c380c281230abc1e880450122439486a9077015a033c8e783790b662412048c357055e011405680cf234e435417a8b148083000c020848900c50106001804100920abc07c8aab00c618ec31a847d194e0244021859709c2215441488050ece1f0c61387a08123018c23e84a10c761bcc07c810f011a0c74221914680af0fe41f783f28083000c020848900c6000a020c04100ae000c51880910bd2042425685928083012415780031462094404885e900820234021812d012e024c07c8c808127012425480930465025e0248003146217a4020808d008604b41578443009228c42f4808d0086094411981050127025c04980be8083000c12880b7008200ec07a404180920f442548040816f110c00190d704a228c408285e9016e2f242c64105a2da0bfa05bc097016d03d61eb835e816f0f4405b827e80830d640208232800723d400140e38d3e32fc6b940c397763dc45db4041808243b406190f9065243c2067cb41168a2d24500883515890106282804121ea0cac87740c3866a0c8c88240ad96462c9c5958abf106a27ea032c56b0381000e0018a0f0bbe0adc032409f977215d45de4065800605743808049055e019402180f4812714dc30f8ba680cb000c2b08ca68007000c0328a650126019400189eb0092000c08a80650186038c11982ff055e027c02180ad025a14dc0a48ee7019e052c09740cf8a6e086c80b81f704c241ac0d78d2f128d027e00180650bea097c0618049013e045423b8233071e033c21591f0813f01241198003022a0bfc03285f504be11dc2ad80c3055e027c0ad814b020a052629e85310a6e05220adc21b0bd2155a0a4cee7170a250402388c08187019400181150186038e01d8455079e0522061c04900060454032810f015a0bfc0618232815b010c09680ac81870124021812d000604541578537017f0004869406580060124061815b008601949558161025a086c0fb88550f862dbc3b340658006030c0ad80e314ca012402182dd025a02fc8c9894f00ca305c5cb8b0a82b7045465440e38006299402480c301c6010c15780f5825a000442a85930a25038e27383b48187000c08a8049055e030c0b192ab02c2086c2f483eb008604b4071858d05ba3bbc83b901f245606bc8c9894081c70c0490340c3800629940718049018605040ad800101e9056e5538bff15ee300c52c8bf481eb03d40accfe7149903d67f38a451eb22922071c00314ca000c08a804901c61bbc11940e38186000c08a80011086203442285f7096d033e54688a917522e4c2478a228187000c08a8049018603d4067862301c504be66284f7239e0bda071c04305ba04b405f9193182a2ef4032861b171d033e07a8003022a012407186b7025e052c0ac80cf17910566082849322ae01940ac82f509ea135c45f8aad1796123c5274159975a2ee2082c4f709e6291c2e085c9175e184c082815a825f038c01d80f51f1904161f682f5020a08145d78fe7142904168f08baf0c02286a071c00314ca000c08a80f50092061411981050296038a082c049046603d40c28003022a0bfc06182af0446086c03e85e9020a056404f83d521a60cd486140f58186000c08a8049055e17d407a862f008615bc096812f00760a9c0a484bb24bd04be021812d055e08cc17f85371dce04bc0a5813189ee2bd4287412f8446086c80b807d03ee098483583f7035e171c0b684f0822b112c09840f58006030c07a81310ddd03d600180c30262))))) (q (q (q (ReplayFast.packedGroup 6 0x405e408b99d228e2011c0030046022c389800102b62652045c00300461c4c000857d011626547d6808916d5022e43388a11f5a0fc430c406f8506466437a40238006031c011820b000201bc0f4918f0afa0b9c17889890c2a18642e185f9084a270c1c88319011626b4246912d0efd01be0638001024a00048c781608047031c0f2800100de048c011812480df0004037918f12f107a6000815a83cb00042be8fad05ce01f40f481e50c3107a603e80010afa463c67280b68047463c2be861910da0b9c2128391059e22f44d689b900fa008a0f2c425117905862be8fad08a602da0adc57d0c32178c7d64125a31e08142be4123a31e25aa063c06f008615040ad81e5018e14e42978ad31432228c40081231719031e0f28125000605847f38a1110e23dcc2be8fad141a0b9c06341e580023f9c0ad805100de04942be82f1048e0bd4173918f000607940f48fad018e28b20f4c00312c6256c4328127138a1094371823e83cb25444f480c71f59056e000815b1fce01bc001816114e6010c31688dc82b700040ad857d1f5a0b9c063857d05ea05b68c78fe7145905867f38954824b00040b04123989a0a5415d8123024a46548bd81cb0756335a0b0c57d05ce0b3c0b6815b800605720a4c42d06d904a602383691df1031e03e810880df0004028806f017b463c422406f80021b7c05e80c7231e04a40378b79085a2c6c064c3d7254901be0a481ed0d0a0524063918f017a1b7c037805101922cfc1788d2d25322fa20a4c129018e463c05e800304d60524342927503b205c40ad8fe711d6092c43f415b939a0a744dc4149817a1b7c063918f00de000c028814902b6032621680c882b724c459f8155127d05264dc842d131104a65eb81290dbe463c05e842500de3f9c4278d6b148e0b9c0aa839103ca23aa094d18f00061e22064c201048d031e0f8918f017a1b7c09481f3029210b41358363018e3f9c0aa8a0b04ca03220a4ca73126104a60f98003137210b4342898881ef07cc34240c780de02f40a48265094902fe2ad83e680df000403780bd00a202fc8c78694817f02fc037805119ea22ec0ad8ba8817f01bc001805103d101be00080bd018e04a40f6826b00de02fc5af842d06c62c3205fc42b08520d8c588406f817a01bc063812903da02fc13580f702c210b43f0816f84d607b41b14161973a05841b18b1e82c325641748b9b09aa15840b040f788520bd4693873b0b8e03da094c251017d038e0b89274818f02fc05e826b018e07b467a844106c633d405b846b06da2caa063cfdd19ea055409440bf80de09ac0018051017e031c4c2853906c6267c4c881ed05ea1a0413040bf800601bc05e826b017e33d4001860f1e5205bc07181d91f7a16a42bd83ad254a1a42071c0030c1e0d8c79440bf9372268c2c7899480df02f4028860f04d607cc1b180bf01c60004001806e817f000405f826f04d607cc1b180bd0002014413c8265055629d40f8860f00ee055427b8a47057e0fc426782f1164509e605e800104d607cc1b186e884df02f400080bf19ea3f740aa8ced025107a667a89be817f02f4001860f04d607cc1b18f29000602fc1328cf51fe902fe0018f2c817b02f4735813904ae1a8c11980bf03d20262132c1f307f902f60008e6b017a068c17c83ad091a337403e82cf05ce3eb435680031e5e098413288d9132a09b6668886c84cb192c2d4828903b209ea130c86b1322334446a40bd80a202f40acd18f02b102f602880bd0d5a0946539918f1f5a248c0448862817b1ab4001918f137e463c05e88d8849705540238eba847f1a6c30a408181021da2119c25d093908ae22a839a8447016431482b1058600042f284170bb20ad46b3824a843b0f94327421b8006059210cc3190c2d0216033808480df463c0378ba882df05bc4c8420585ea268a0b7c9b50b1e267a094c931122a163c49140bd8c2a29cc79740b785ea0bc459540978cae08fa037c8bb02b626fa028c0450d5602dc022806f04ba160c0fa83c6808b01440948051008a02dc00180010dbe18542fc869108a63eb2028c051016e1b7c21280a504a6226a028c09722da3c0c022809700a2183c05b80010c3201dc59c8a75033609748334045812e45b402280970b6e02da022c06f040a3c0c05b80010dbe05bc212804523ba12346be80bd0c2905be0b7889a840b3c0c04b860f0ac61dac1e7865524d1058614d85710aa5025e04b80b70dbe109406784a481a7097486240978006000430a85f70bf2230c4e181611761011604b842b008902f62fc80bd160101be069806f016e075e12c81330939034e03780d302531b7c21280ce81a71b7c212806f016e000c01d80990d6101be36f842500de183c3b580d30002316c307820481a70f540eb406f9e06034c03780b703e604a425240d38dbe000430780d3040b463c7c740d3816e000c12c8099017d01be03780b701a608064e981e480df27c478186df016e0894001860f14f6095c20583c70b1a080459c8f291f1e01dc53a852907a202940fd819b0aea2dbc268908b1eca153c82d82a1054601bc1cc420181a602da0f4c3d5034507961f284390c1a02942a1418d8be213ec2f0863c82df029421f825281a709641a640bf827210fc05280d2816f1bb405f80b7090e000c000816f0c3210940c691f91f5906364ad86d9081d) (ReplayFast.packedGroup 6 0x3e4670803501ae03ac021403587ca17cc01a40d78c0a035c4028843105225c442a4035806a000c10640ff807a03fc18c89d309421ab415940ff807a00ec159826b03da0dd2079ccc3007b00f41e186b501fe129407983c307ca17cc0b486fe81ff1ad41e180a504d200f40ba860d07ca17cc12a803501e7088c8e4400f81e6003a01ec0ff007a0f9421c825d256a100431d81c1030606fa07fc03d01fe1ab4119825d0402129207fc269040e03fc181803d046503fe35d84850ada09c40e08bd5030e06fa01ec03d065207842f282cd097200f41948ced07ae096c0ba80ff060633b40f6825703760dfc0a58803100a34143fd40ff886a274c10583e5094203fc1208237040500f62f282cd097217cc167847f05ce18f418585670606086424681750b26274c000803d13920cb419582f6843311fc10c8f1c865b214c42d8803104a402c424432b865621147ce884e865735f46af8575108d0b3616684bf0d690b3631981bf059a0ca68b6813a82eb15840e081750bd2000c06d828082eb14442b081c1030205d486e432793a6128210fc4370c6a45d2101c001043e080c85f4321939e33a452f431580061e02183c8ff0f690c06001877885fb14e442542f9a43e1ed217bc84b1ad62e045e38bfb2016300a09fc1c5027e2aca174c14b05c7000415a42e1857641a490f42d389221932150c2fd00a1078e14a91d7057a078c15042d189ce11a2071c25d01c501160258044808300ec020413189d604c210ec2cf04390b1e03582a0857f052c13f42af9e6a0b9c90d8216854307e47ef8d5b121e456c1d581131a95063651d8be5052a2bb20a3d1a70b460de4278412f898a0f62094cc4b022b36641938d8e81fb33a452040e7854223a206ec8d712420adc79a40078ac6001c2f8812e810302041d183ab2201020687f83a52215003e46388b106d22292003c0db0ac6001c29181150b2e160c271817501cd001e0078a870ed6036c0a380070252020426680428103000412e918f0101001e06d800f150e1dac0a3800703b207cc000812900a2010c0c0818302ea08948338fbb1fe2392c77282af231e0b8415d80fc81af212c42e857f10a901ee0348964801f0f342b19148800f19542b1800f098a16fc00384c10302060c06e8354801f2a1c00380db0ac617c432a800f097a12d42df800113d624a403d818102ea060c06b8043100a0afc86140d7844a430c72590c51dca419c1578343058d003e06b800e825300043b3874510aa2014094882881af158c2f884bb0702035a003c18d0006001a0c6c5830ac6131425e84fb029a179c2ed91350831001e2b18655000e063206bc5f10ac6195426180d6800f130425a8006859323e44a7829112050a861508a4a850327040b241b580ce2a4c00b86fc8367077c0cd80010b4a06cc30a85a90aee15e42e085c51bea15440da8281003a1b42163c71707c5004e2fc8012828706c40a142c588b61282157c00120690aae6488c8f0c79016614882ae80130f04004856b0be20aac25d893500b10aae2b58c9480130aac24480088557122419782ab0cf109fe0939063058107961b4922081c3038415e4157a43e052c15d81d92571038609081e481af016431e40af8be209fa00dc54d0b92084a009c6010bfa297a007c003000f0b1400d86550992120c28d8007000202647a3400780021954264863b0b7e0b1c24183730026008c0038389030d001e1b986550a3613242418477000e004c31d802301c20b1400d82c70b32128c04c815701ae3d0c7a28ddf001e2c3c58a836b015d0b1e1b98655000e146c18042c58caa132431d800709060dcc009802301c2146c1a0401b800e195426484830a361dc43f080890e65004e009801b0caa132431d85bf0302188a070c1830b7d01a643e80891455006e3c286550a36004c26484831eaa1a0c40a4013800e1954264863b002613ec6c3831d1f9d004e54386550992120c1b980070a360bfc009400786e6195426482a50906001c011851b024213b48a58745100a1e1440a80fb0ecd004e3a288050f0a205404c808901ad001e00386550992120c28d85990306060400080991c96431486390c3160a01a2007c0130036377a003c655099218ec22e4005875214540038d45001e00140708314858704cc656810708fa128215fd0bf06f63b9215bc26111ad0ad6890861484b7096c21e404b89c6012c0284293852623a20e6c001024b0f940928487039a1002158c16300850abe2ba92210c9a118420842ab8bc222da153c5691eb90a860aa82a085470abc02c42a180062592022c26700890a76315885485370bec67942838866067213fc6250aba26ca13dc4db0a9909e61db84ae84df00042ba84dd0b4a15cc40242619242022443042518c6a0b4a125c46d17d6199c5ac424582e2454a11fcfe507d21282102c6250a4908060b8824520ca0ac20f8c2f305e22b320b0c20103e205842f981630086157c0ad84890c4a12ec08341f182c605840f88042840305840b18ca9008507c62af914882c3000430c86150bee17ec0b041638002058a0f2c97f11fd058e0b1918f0c3207940f4d16d02b507967f3868882c732b40ad416194861a2421686bb1415056e00180011fce05740ad816280df07dc0a5806e824b0b9c2be40bd800202f2091c17512c1031e0fd86a0817b1014011c02300a2)) (q (ReplayFast.packedGroup 6 0x17f426b8e911fbe33a414a8881057a475c03a85870b0a2a620a3c4d9028d05a63f880510fe21bb43c74159906a078a0a4c779045e1ed209cc48119f90496553815512d1045e0b180bd8002056204cc1b9042d02467ef8d5b07560a540fc82bb057a243c5b6915a80a302440288149059e0b9c66e807d0db617142e08001231e000c10984f1137d0246028814900021864212918f05060f141508003029605ac028803d0002463c04882b511b10246000805102920b3c1738091231e0b8c3c0899522da0ee4136406d8db617e48c7884e80a3014436d85f90b8a17040008619231e04e45d8812508562d44074808117ed014600086190db617e48c7860f017a024436d85f9000218648c7806d013204e46068bb1128626642158bf716a2139417480508133026409b812480db0244000918f0946026436d85f90b8a045c09c8c0d160221345d8894318122b3c5cb8df5223e30dc2bc8111073e01b435c4139813204de12e8200822f024408b8314824b00040018a20822f00048c78099044a045c00189790f0e1dfc5678b971bea447c0d9857902220e7c03682a9092e27ca08bc001231e000c46c40e98b3613c205ecf8f0d26045c0ed80bd016f190c0b44099826e000430c8425027209640528cad19764ad405b81790d46026205bc2210131024636d8001231e0244087865081231c540a489eb012203a4000918f02921864116882b024a02dc58d8b571656156453f40b788562dac5db80b714d504960018007000200f40928165004503a60a48007000218648c787e708562ea416789eb060502460488149079e00ec26f40918db617e4000918f15621b6c2fc8001231e05240038bf702ea186421285c3046220ac07480911186119c1b941758db617e40008619231e000c5a88a21085629cc5d8803d128505260008619084a04dc0a482a1029605d4216800305c61de20bac6db0bf200048c7884f00021864212813702920a840a5918f03b6000c0b5c2e31311052609b803d0002186436d85f9231e05a4216816b0292250c05e8bf682d71f9c05e890c82d32f7c05e893082930c9c18c41378002186421286db0bf2463c3078f8f0d26029418d823f19c10416186884a808f011c7d0408182be011202dc05b035e06c468d405b99d606b4677403987460e9c01c814900b6020409b81a904d6064a040c3a3074e0204209909d20f606b477840818746041202dc14907460e9c246808100b505261d180011ef102062098080826f05ac85e4105a142420c0d68ef680730e8c1ce8f770072104c8864051854e0142080c8cb118e15d446640ff80fa04da06fc6e513bd01be61b806f1ea10246011814b1f61018e0f480631016017c15880bd09d63a5c04980911211024e29e81d08123091c11a8b3680c7018c21485bb00c6017c0b0809120662c6a048c06308520d92031c06300be0584586842d02c2449450640638292017c15880bd09d6091c4838e97046a2c8a02fc2b101be07a474b80ff0126017c8c780df012207a41588e9701fe024c02f85f70a72018c2b8865d0c920a54361405f8202290c516805f14b9040608086e71775040617a857d0a7214cc23540ff83d2024406f80ff05ea202c5d8828f144903fe07f8bb10d2611aa07fc16301fe28ec0c6830105760b1c15e40ffa4b60a3c6868a248123056c8b680df0562058c0488af315c6163c29785391602024c584409182c603fc048898d15bd02460b180ff0562024c0488ada81ff058c74b82b120662bb4049898d15dd037e0ad916d01be058407f81011d2e2e1a080c161206602445b140ff8562024c06f816101fe463c32e8539020103fe5b584290d5e11aa07ec5390629037e0b082b116f2037c049898d16e9037e0b08e9716e502f607e80bd0002037c000857c81bf0b9c06f40bd817a073407ec00114e6000c3bc918f070e268a06fc619084a364a053c3070ef1025e07e80db0866337401a83e5012e037c15280a701fd037e21980fd033a00d400383d4812f03f401e8433033a0b3c01a822d000e0b9c8b6848d00860acc142812d01be025c5c78bd9182e493c60a40978c9617fc326809714ad037e53e8b19166222745aa80df034d03f601e8105001e15b423f85f3072612cc07e41058c520a8a07ec47f001e15b41c9803d04121c6c07c400f820a003c8b682cf0275003e0b4807d22da00d401e800f015610e404a8105059e0e440ba832101fa060c5048ce9130d03f607e87788307060c2488a3519d226aa0c1c18313ea21f450d812704f1060e6ad8ce912ed05d68b68035007a010c01182d10501041601a8302801f00d4181817502d245b401a803d059e10e41c88183038204140f0837f001e0f420f0c8a515aa049c5bb400f86120bc442590b51dba3ecc087800e83830254167807d22da00f40ad80231eaa10ba0c1c7e702b62cf444e8127159105d6755916d006a00f47f581831fda0dec0ba8fed06063fa419b8ff0830700d423183d282eb1f9c0ad8b1882d310e401a8303117903fe20d9151083903ae47d84a0812f15d455c835d14b500d601a8f1f0c7606fc01a844f006a0b3c35d81ef07ad00d607583ff08fe025c01a85610a22070419481810cc503ce8a3855681d70bec1b780d501d5025e01a85f3197a025c075c03501af158465c403581fe03cc01e82fb086a1aec1f289d3050a) (q (ReplayFast.packedGroup 6 0x35246c68db7061e19ec8f18e81001a352401b8d7b0d9202cc6714019801a0d4c1a78425063e1664740809b006e009c69e8d3f00320b641d383130de219f402e8032804f009c0338039074e016c6c78d7f0d52047c0e4867080b70e9c02d8d6d0d5208f4187405b874e019c08f81c902f900e603380271b0a36646b8830f023e07248fa84cb0072482a016c5d50b9e10642e785d5083a00140068017069206340308599006e00b46a48d8d1b6e35ec187867b23c61b240588ce2806f08ec68c402d800a005c030818d079e00b40c680010162339a016c02d000232ba016c02d000236ca016c6390c6217cc31b85f5094e00dc4058779011202ac00082aa803b02346254017800a00340ea4005801a18dc00281bf0109001609c8005002e00046d6401780b60074002802d0002005c18f8182802f0034016805b0002353469881c500c233fc00b81b50a824ab42cf85911b7902162f885f502c9016e0bb818c805b003401680010c6e35940bb81c2805b05c402d8001000a0184016851d1b5a36f40428cff02ee3592042c59f039617c42f98085063e0ce46c782ff06ee126c63f4085802e17bc2fa859f0f02072c2f885f3255a4a1c0aa867d17fe2e9434e892d1d5e090a016c00500c2016c00085030be217d46cc810b02ca00b467f40618002312a02dc001001a353202ac52d05f9014e19d833f188900160008004806324ec29c894c803b003402d8c6718ba06ac6314005989600c4002801d00a60c7c0068d4d19fe00b46cc4053803a312c018831f000a00341a48d4d19fe04a403380330ce6473409e8d151a6206d42a084091b7a151c6d2401d800a140c00e800d00a500c60028031189633fc6d980c302e900c600e8005001a00c4029c23900a500c602a8031189604bc002800d1a9a33fc67391a51b7a104c0e583ab0d9e32aa02ac01d18960014006823902d200342f885f31a9a33fc0c58aab005e0bfc1bb814318fd00c64bd8db6803b0074625402d80ce00b402a401d80c20074002800d0322032c0068d4d1afe005c21286390c6217bc2f986370bea0b5467381110572031401882ab01de18640814061800a33fa00ec00519fe312c08a8d99002e021400e831f0a0600346a68067006600b633991c703d6369200ec115000a05a40b98db302d200342f885f302ea30b461a8c3b039200b41918c3905fe0ddc61f8c190742007403081b10146044408f8c21227a311a0bac169001a17c42f9833d0662361469f82ff06ee050c6384173984a33e41988cfa822b0454042409f813e2ed208acc4b1b660c6c061c16902e60602042c005001a030c0428c4b1a9a33fc6bf8db700ce072400b811f02ea0f240b481151b66063c0c091351b3104560068d4d1896001467f81c9098a339c08a84131b4a32ac1d186ce822b001408a8cfe82eb0014318808519fe35fc0068d4d02ea131416a8ce70572061408ac1151b3106162f987cb0be244d41a78d8f02d20bbc0f88ad082eb030c0028db71afe047c6258cff002e00346a681c900ce36cc0c78d99226a06040ba858d030a34c20c7c331074e4a420c2c541036905d60068c4b1a9a33fc6bf8db71b7a019c00b81c9023e0eac94840858ba618dc2ab808480bb0034033805d18cd04e6006818a810b163400283d9063e00346258d4d19fe35fc69880851b79030e002800d0c7217c42e985d70bde17cc31b85d508e606ec1438557009a04e463c8023018504a60ba8c39004a309208acc4b002e00346a681c919ce044408a83a11b490456625800d1a9a019c8cd4005822a00140bb85cf0ba605cc293800d0be217cc0c980010b1a36646d28c4b1a9a34546de81a50742019c28a8311063e0c12002c00102520c7c08a800d0c7218c431b8005195e312c6a68019030a0aac943867323b202ac655870d199106160948005069e01c46d9400582520c7c08a8c4b1b32061400281771a29001600285951b7906162e985cf174104a60b48129022a05a40c2818f189606040bc81770032104c655800d1a9a019c31c86310c6e3cac0658abb05561afc673418f830a05a419f833b188a10fc1ec4185822a30e40b485f10bde363c0c081851b1605dc28184131942003469e8d09038e05a40c08d8b00ce3cac06586c1191633648a78e68822b04546188d571aca05cc6ac818f0a06141c6b485910327174c31b8556831f355c0b98d59001a34dc0338c6b198235720b9c5f10be60d241824115822a003469b8c311ad2072c00c8d650b3a0cfc9568c6b035a347a08ac00d031e04540c981730a0635940068d37186235646ae80190695064e17386390c6e0e542f885ef02e235946358d5d06fa455a08ac00d0be217d40c784090a220592017c02f011a04520c0c347075d05e66c5833f1b6505d600c801719ed04a6094808d811a371461d408d864a0ccc61c400d811a05d42eb800c82eb02340bc818d030205d20c6c0011ac9023604685d7030f05c437f400d850e0032046c08d0c7217c42e985d70bde17cc31b85f50002326414385571a6236942c88dbd0a8e211c42a88110efe1ef4411852b107d02362f885d30bea07bc000808d030e33fc6988c7f035e165c3b087690ebe15fc6de4183830605a20bcc5d3011a010c0bc4183863a042a0bcc1ef0be217bc2fa8001030e013c67f41758c6e337a0b5c29105c105a64d4816880eb) (ReplayFast.packedGroup 6 0x2c16441cd80160ada034c00b00d1072e00582928393002c42541c780160a720e1c00b04dd070600588fc8377002c13041b980163d6a0dbc00b049506d600582dc8367002c0db412d801604b2081c00b0205013e005804e8363002c91b41af801649b20d6c00b0e4d069e0058804834b002c3c2419d80161e0a0c9c00b0f41063e0058744831b002c3b2418b801620da0c2c00b1029060e00588588303002c3ed417d801621720bcc00b14e105de0058af082eb002c583417380162da20b7c00b143505b6005891282c7002c4c9416180162b520aec00b1715056e0058b7682af002c4524153801622d20a2c00b1195050e00588608283002c4bb413d801625a209cc00b12c904d600589a08263002c4fa412f801628aa094c00b1241048e005894a823f002c497411d8016240a08bc00b129d045600587668223002c5f5410b8016290207ec00b161503d60058c1681d3002c5c740e580162af206cc00b17dd034e0058a5e81a3002c5de40c780162a2205ec00b11f102ee0058ab8816f002c4f140b180162a42051c00b0f85028600587c0813f002c4e7409b801623a2048c00b14b5022e00588928103002c445406d80162332031c00b11ad014e005887c80a3002c455404b80162ee2013c53102d100660058854802b002c00181f3002a07b402280271086055400c809f195a3d4408040458016252c4a38575129d009e00581f3013e009c16e84e300060abc00a4019801607cc04f8003002a0b7400c84e3055e009e00581f305ba15c42718003002a01f404481010266048c5c88d868033002c00181ed03e6005404f82dd0ae2210c00c807d01120404099826b004e011402f8168808b002c07288fd01e9009e03e842507e2036401d807702aa04c200cc00b108607b479b8019001607b44e4806c803305a403b82f302aa411200ac00b139e014c3c0400b8032002c02280510029008e314820b010900668b6800b804609a4028802718f2002c025802301420064040814b00c610a4305815317be1c045ed92950121020600c882701420064487860a8017002c01180a105d205ba013c0270097012c01180a30032022a025c01900460204406402380460116028804502960b8c0504045808a012a045c7131751008e00c880d004631e401340238032008c64d882c8047008c02880638032209a02fc03b08861b72011c051001601f400c802701421094031860b0076008c36e80d102a6026c440402780060064013808b0cba017a045c08b004e1902045c0a10112009c045843f0002034a045c0190115009e0508019085605a4013807d01123394045c6ed10ed009e0508027085605a421480a1003202c40118233011502c6215816901420f243628f348147057c05d40a180061c4c3c44063803202da030c4810145016e246805a8033006402882b100c6056c3128561016232e2018c46f002d006600c805102c500660288031003201844cc81550e36031c10840938b02005a030c01900c100c6028801909d601840498539006202f447340938c2a17dc2fd88ea8033006402882b100c6120c04940618032014407e806101420572030c4eb0006018205ec01d21ce2402030c6190c2a463c0b685c10b8a17ec52680e912cd017e0a289be8047014402f815b0179005600580350d76008c00a820f02c900560ad86ed0029017e0998051001604d402f916d0242018415e871b028101863e580611a1a2baa082ca5b14ae340450d40cd9fb23e7a065c29101c102362b2865701190316203921e818701f411440c18872093205dc051009502e613b921e800b001410240b3800a26ca058c0051b2d02b6002835a814700141314093800a097a046c0050c79021600285ec80db01b410b4075939e07ec55e406d99d2039a025c00b0002012c036404388f6005a005c00b02d214f48c7800b008605a403a8093145901d60b4853d1fcd01c691f81ab1f0101862fb85fb13ed010e005806302c2118a005c6ed02d2293400591871471002e0058cdd00fa05a408b800312ba01845248005015a010a030c53f1f59002e08b816900060184376887712ba002c5114067823a005a030c043104e001421580bb1446120c12f848b17490176246849100b72cbc00b40538aea1dfa024c29102ad005e4d48017105100e60aa8037a44613d2019c5710af60412017c3b902d100b61798168804f3d54011401d80ea024200cc05102b5005e389882a802b000c4ae400d85ea13d2002c001001a01c40c68005019a36ca006c001031a003431c86310c6e0aaa006c0c1000b00140068017079e10c400a400d800a00340ea85cf003210942ea801502d2007419880270186107a013c071082e32340558d58803b05a400c8425130230e40298c4a80330064622802d02d2260400e40198be217cc00c8027005a0c146c5402d881a0052013c01902d20cfc00a840d1b65006600c81690be217cc17f802e803317c42f986370c72012200ac061003205a400a8027030205e2013c0191301005600c85f30be20c1400c816900c20634016833f0196339c0c68019018a05a4030802d067e18e431886370556009c0898019031a17542e780b9082605a4030802d067e005433991d91c1100b60008d8e804f00640308db702d217c42f9833f060a363200cc18d00c2005c0028599001a00b41a783530032)))) (q (q (ReplayFast.packedGroup 6 0xc0118013007a013c1d6801f0346078c3bc81690f01007e011803503b6013c00f80931a5a00643128095011e337403e81db09ee039c67481a4811f008c027803d075a004c0db8485011d025601a8023001e025c32d84b88127013c01e802300260b9c167845f036d013e011803503b6004c1f280030872024c02782e7040a0b2c11e404f8006024c0278023006a13dc0ed40938046024c01a8589001d013e0118035009d024e0018657007a0eb40f980950aca16fa01ec003007a008c01a81db012602a422f82e7071634b465c80188153024c01e83cd0046121401a81db002610e422f82e71a5a0064087831d0dee2f2204ac023006a09040ed8013012a081411e409583b634b400c8d6b017e0722049c023006a004c01e809307a209040ed823d040a008c01a81db1a5a00646b5823a8127008c0d28035059e0b9c66e807d004623dc0ed403d806a00f422f82e7090a008c0ed8d2d0032023e2af839280cb06940f681e88083039c0ed81cb02aa049414f809e807b00d4009802303b600f487c8205034d00f601a8013060500d6011803511e6004c66e803d07a206dc0cc822d0002036c0d3825b222100f621c803519ba2144116803d0c120b14009803519ba158c428863507ca23cc00f841d01f247940f9925c807b004c01a8cdd0ac6214447980db0c6a0f4c93440358046025401a814b003e080a01ad16d01b6008c00c803504e2030401183e5034e063c11a83690cea019408a4035806a0ffc31d801f09f217a462c403587f60ffc31d801304a613e2009c01f086a00f400982fb24c6065c2f48c590439004e21a80130632010466e80ea8027008c0e481db0d7600d4001808f034a004c0748177022d004e00f80230006069400991d50259004e01181db003e00f4009864b091a3c4406c91fb0125023e01e801f0d15021e86081da8083008c0ed8035000601f40e9403d806a008c04782cf078a0b9c0ed803d0392000c020403d87ca10d400f803d011e1b5467080a901560c641e2803502ca064407c81f5010e0a12047c08f0d760322047c4350046000c04780cf02960694492803c811f000c011803503b6072401e807d003e023c0278f22811f076c0e087811fe60242042c1c903b6015412a82490af6045c172809e807b008c01a8435011e22f40ed82e7000600f40e4804189ae13d47ce81c0807b10d4428822d19ba0b1418c40238c0a090a00fc01f037e008c13883c304b2036c01e82fb063a491c2c980070ac6195c0f9840b0082046201ec6b5059e0304162822c8047021430683e50872046c0df80a504a6008c8b6803d19ba066431d8557031e071c09d8c92810b16f421c811b037e029412983e50c1a02140fb807d043f000c10981a4823706fc1f2829b023608b416286b4837f000c0df417782aa085c01b807d02ed06fe0df8485045a121c01e871502ca087c08a80a3034e013c2a4818e843f087c0dfc01f037d074e08a90c1034906560ca811e837f069401e81152482076a0cac1db0ef2334c3da417785ce0d8410241498102022405840798c7601e4051817d0462120c0a481d322e206fc001863b00f20654096829104ea05040bb821306ce01f4672823883a706fc24381490c7601e411880b10f9603441488194837f000c31d80790912058c063816101d2487c0fd863b1f0248fc0b581ab02d9065632582210c96170c0ca41498006120c118817d092218ec03c87b502ee0a443bc814905760b8490f81ab023d065631d912d0c9a15c41868018813b027438d415d98f2057204ec715013905760ca807882b715ec0e4411180060502082cf0303b502ce0338114815b0bd401b407980ce18a438d80b303a601e2033c067195a1c6a033c06702fa04140568287050a17a41448073044e04442b882d2815b01cc00c80ad020a05f4088815b0e2a02420adc15d06d209a40ed84d90bfe097c2e58ccc815b04140568182820b1664082856d055a196c28081be820b05f413481db04c200642ba810512e2056a082c4910b320a1414382890416192c2ff810484c3166406b425f8b9a0f748b6804a809b0894026803080cf08c40268066815b02b432b871a81b303640bb801d021509560b690c102c5021e1448087091a29ec12a425b86d2006212ac17d22de064a07ac0f501fa04b456741e999d2084c10b82550122034c0fb85c50296037c0f44257805a076a12ac201042503fe043800301fe0692123c003034903fe12380ff0112063a126c09f011201b2125c57b1a860722123ce8d0309090e228899c848333b400741cb8396045a11fc48d0061009e0e4802703b508f60b185a102d908ee08781c882d30efc0b44239884e05a211bc53b02d1005e2388016846b11cc00b423388ea005a118c47d002d08b623c8016845311dc00b422587d2005a111c351030908862fe81c88433217c14885c516dd08360fd8117082209f408e8289248507566748162819b058c0ad815702c207540664209924e05a2103c16b0101049e0a18127023908161788168840706944878192840307ec0fc80b683e333a404d41ef82c605540b641eb8422027a0f4c6f50031078e2d081da83c3049c066400b801631ca082c00b0209076e005884280eb002c03a4033801600ca092c00b024901ee005807a8203002c08041d580160782073c00b01cd037600580dc83a3) (q (ReplayFast.packedGroup 6 0x60400180070052002c0048031243e00a4139812d001606040038c77045e23fc15e82bb0356045c08f809b09621a3c440403183f6487c01880d100e204a2018c8ff00fa09cc672876b032a487c3b581db02a223fc041802103f608e461e83f312da0f7c08b818d041a199493286a7076100a6014809d014500a6005800d001200dc058400b800e0024001801d001600a40188037807e0202018c079003a1ed416f80468053000c0c081fb00920b7c0f5400b803a00a40c040078302000c0058135000e04a400e802980c202c2003c00b000604d400381db001200e2005c003034a00240058029007e23fc224806c805306040058273094600242cc8291006e00c40448097005100c61fb927f07b6170c1148c33006100de00381db09461664077921f02aa00a60fd9265247e10447c0806b021a07140f380290255002e00381db001200dc03c809d009a002c05e404d800e076c32a80050032136416f84f48017001c00540378012000c01f80370102055400e80dc808708942468232801700e40ed40098006002c0a0804d023a00740bc80430016013408e87cb001201cc0b0404d8016000c0a082e700ea02740bc804d243d01d6001800b028206a4037c7cb01163f5400681788017002c111406180920342005c247001602740308567001201bc039c2e705ea10540ed400985ce00241c6825680df03a40b580c680c3000c0058061013a01bc04382f880df000c005806105ce052c0a681db005a0bd40aa816d00de047a030c115013a01e41738047009b052c0aa814d03b5011e251821103ee171403a820104ba1eac14491fb0099002e039807b011a0b9c0058003034a0184023802d0472076c0a6814b1f8a0034044809680c3003403040478006002c0d2800d0886115c04b8089008e033204bc06d0102014c0fd8070811b021c03d400b80061de400588ff001a1ed2043c2e7000e08ac12b407b80e6000c0688051026a03c400680b080e7000c00e81a500e6034405880f100a101ce00e8003034a159c039807b0292020415f821680f7000c0d288ff000606942b3807a80e7007400181a50ace01cc47f807b82d600d2039c7b5000e076c276802c80df045c00680bd087610842694061817a047408f8117024e4992029d21f0292085a025c00b014d010e08188fe805708dc3014023801a028a00ec0730023035c00787150032000c008804b0f96034464e812e8023019c0d28011011233a410980910262008c0378018802302a40a2400d813a003c1238013002200ac006856500c2010c003801d03b5010e00381db001e026c0299145025d0036008802b000e076c0098247041e003c0068043003a01ec09780e705ea08542e484f4803b083c0fc8087003a045c01a8708810f083c08e81030e11010e107816f03de243a006c0110056004c123820f01fe00340ea816e801b001c007800d028604a47be809a801b076c0078155008617240fc800d025d010e0ed815501fe0852015c0110026091c314800f0056021c021808d03b6025c055812902aa00dc17382051a421a2a055c2f5015a052c0aa81bb023e03dc1044097841e023c0ea408d8c52021c6d18571256e0a24938817c8087091c00786290026004401580870c5202340218ce9041e00d400585ff0922181c3254087841e01ec029812f010e05bc046804307ba0fd438581ae810f026c07d8121207100ae0078247041e004c015807b00a6042c09881e1013500ae0088247041e003c0fc802b0376040c01a829512da076c5e18f030b0600645df81c8805733a412340118022004c048800f048e06e467440138416091c107800f002601f40dd8ce5014a09743d58035048a0a240e48bbf0032036c0ed801f804e1682009ca7b022a082c00882470026060c00380868027062c052825d11de0a2437f81710392004c0368bbf012e0062009c0a504ba23bc14486ff02e20724007801f003207843e591450025007e5df916701f9004600f80110056082c123820f0156030412382170022025412340c1803e0044015820b0b32091c1078019015643040ed80c10ae2491c0da40c1842e084c2e2801b035629bc14489df057603f2055c00f0206029412e926f159d007e53d802a8023003c12381bb02520634015820f022e007c06e8213042e3cdc17380250b9207f40ff814b02f6076c277802d05da16ac00881c90de2357c6a38516815301b40298159011500f60a581550a12076a015c115007a091c04b802b0031025e10b809582960554082401f8b32011400f409382f6076a01ec247007a0064007820f00f600d42ff804f17cd023e0b9808902ad013e2b8824a807b091c007820f00f600d42ba85ff17cd00d612680d08057091c10f802383ee17140fc80df01a5007e00c8247001e04a40dd801f039207c40a1818d04e630dc79a821704f607f40ff8025198e29ec16d811d0cca1b2c0d0813f039e0aea00fc01f0136082c0c3401f801e091c0dd8ce8802f123400b401381b6076a007c001004600f400f814b006a076c009800f09fe331400c862501aa0252009c01f009e01f4011801300563d540d2404f8046007c0a5803503b61464084403d806a086c00fc003003e00f41d681a30046004c027803d036e0eb4242808f0ada0e4a047c023002600f402783ad0006007c0d1808f024605a408f408f806a) (ReplayFast.packedGroup 5 0x96123800b000a00742b08025040e01b2012c247003a002c00b8025011230dc7ea8f350b96031c17391b10125009612380170112002c2b08f35004a0b9c0bd81db051600b2012c01d000a083c13f804a802f002c00b80250296093c0064025804a005c123800500a2001c068801102520aec2dc82d7053202641604025802e077c00e8128802f091c10780b1002e034200dc239005a00aa005c0050016000c0a08103006223fc0bc400b800e001400580290062091c00c802f004a15d400d40259faa039200dc089042e00dc1488297014230dc01f807f0e3a006c2e480250a960b6c334866b23a6494454b85c50a8a03b432340378c92171461b402f803201b4040810102ae0a4402c805b0c9900a606880070051002e003800b01a200a601480b10006005e3e5800500a203c409a400b800e0064002800b0aea005c01880a10102000c09e8c3702923d4401f807f0b9607f4017801b004a0bac33285a70d9604fa018c007005100be1fb82130b92131a014c0110019005e00380050016005c0458fd50221005e00c857505220794021864c801701b400580e51faa091a005c0fd0022045c4d880d31efa2b3c336809e800b05f40018181002e02cc03c8005017a018c0e880e0800b00bc00c80070052002c03c8561000a196c09b81c91abe1234052843f01e500be0c08017016600c403c802f02c6032c063402f806e00bc0ed80290aea002c7808147029608dc0718054806f060400b80b300f204d405881b101c100be0148181002e00c400581a7000215d405985a30b4a13741d983bd005e07640ee8037017a057c31f40378aea0a4493281e50c9a044c0d68498802f06a4006803700620584014807902f200e400c8575033644ac00b8a84807300dc0888179012a487a01bc029001626c401481df05760a440514031800e00c42af8cb88063000c01880370172069201bc019000600c401480370336069401c804701fa00f488e4047806200a42ba8219030100e600c80b5039100de00c8007008a00a40188117023a000c031805902ba074403c8225047e1932018c15d014500a600381828017002c033800c801704b4003800b048e08040188037007200a40484039800e091c005803103260804096803702b203d408b403782ea04c407e811d0bfe2dbc01b8018801317fc004815b0c9100de0278648806304b4003803102ea04c407e85ff0c9215c42ba857b00324a140e44031825a002c123807901c100a606281228017091c00380bb02f202dc0ac80e4801317fc32485710aea05fc00c40078006069400381810012000c005802904e600c402588ff01ba00d422380968063))) (q (ReplayFast.packedGroup 4 0x6140c58007000a08e40618f36800f0004003814b1e06006413380030b320274002826b026600ec0c881d9002a169c0d9800903f62dbc1448251020d00263da83bb018d001e04e800503ae0022000c00703b6000414640098402307402f4007800a32b404e81db02aa02f40018599022e04a41078005023e09ac099801b03ae198c073804100fa31a462a8009010a18cc2b8830d0089000e001826b0009000e0058003000e091c0a580528017060c0028ced0019001e002927d0305000e0c1800501ee102c00580071cd6076c0168003000a060c6768f2900ee055457a84f7003202fc013400b83060014676800d24fa000c0ed813502520144058819f003202fc00f40078306001407b840b03b600b4676927d000607cc1fc81cd00ae0fcc301802102aa053c2e185cb07be0f84013819d0cc20624132869902ce4a7409c4005800e002c18a8013000a001c00581b911fe004405d4013800e00140058315037223fc00680ba8017002c0098247000a01ba009c247041e00140058103000e23fc008817880170014123800b0026007402940138016005c123800500263d440364013800a002c123921f002e05647a8821700d2004c040400b802e0014123800b02960094006814b041e00a47ea803f017a0b9c0bd8124805301b404085ad0285) (q (ReplayFast.packedGroup 2 0xc0058561002200d403480330bfe191c02e808f077631242884011800a003453d820f00061664032400b801a000c00c81c302f9002600286ad0046001e0c280011faa063a000c00100ce028c5fe8001000a07b41358133167606f2000c0050002001c32c80af099a0b0c18b81d9002a0eb42d38002800f) (ReplayFast.packedGroup 1 0x9a9001e091c0008007014500060028a7b00120004001880b02a63df40854003800200140068a7b041e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36488 : (runProg 6 (evenMask 217) (s36488,get4 s36488 0) p36488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3906 := (m.poolC true [21] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h76 h84 h94 h107 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36488 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4541,(R Z7495 u101 101),(R u1 Z3 1)⟩,⟨(R u57 Z1248 57),Z5448,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2183,(R Z5861 u127 127),Z2183,Z2183⟩,⟨(R u57 Z3033 57),(R Z6771 u77 77),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z447,Z4966,(R (R Z7673 u85 85) u101 101),Z447⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5532,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2388 126),(R (R Z6096 u70 70) u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3373,(R Z6893 u70 70),Z3373,Z3373⟩⟩,⟨⟨Z691,Z5244,(R Z7822 u101 101),Z691⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z5646 u127 127),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R Z2612 u116 116),(R Z6404 u85 85),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3691,(R Z7047 u101 101),Z3691,Z3691⟩⟩,⟨⟨(R u84 Z1007 84),Z5357,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5741,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2839,(R Z6596 u116 116),Z2839,Z2839⟩,⟨(R u69 Z4304 69),(R Z7298 u77 77),(R u69 Z4304 69),(R u69 Z4304 69)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4633,Z7565,(R u1 Z43 1)⟩,⟨(R Z1339 u94 94),Z5466,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u107 Z2240 107),Z5970,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3121 u116 116),(R Z6806 u85 85),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z5002,(R Z7719 u101 101),(R (R Z518 u12 12) u43 43)⟩,⟨Z1568,Z5572,Z1568,Z1568⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6202,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3430,(R (R (R Z6926 u70 70) u77 77) u101 101),Z3430,Z3430⟩⟩,⟨⟨Z758,Z5275,Z758,Z758⟩,⟨Z1819,Z5666,Z1819,Z1819⟩,⟨(R Z2660 u116 116),(R (R Z6456 u28 28) u85 85),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R u69 Z3906 69),(R Z7107 u85 85),(R u69 Z3906 69),(R u69 Z3906 69)⟩⟩,⟨⟨(R Z1044 u5 5),Z5380,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u7 Z1990 7),(R Z5773 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2897,(R Z6660 u101 101),Z2897,Z2897⟩,⟨(R u69 Z4364 69),(R (R Z7339 u77 77) u85 85),(R u69 Z4364 69),(R u69 Z4364 69)⟩⟩⟩,⟨⟨⟨Z264,(R u69 Z4684 69),Z7617,Z264⟩,⟨Z1379,Z5492,Z1379,Z1379⟩,⟨(R u107 Z2276 107),(R Z6008 u101 101),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3229,(R Z6833 u101 101),Z3229,Z3229⟩⟩,⟨⟨(R u76 Z586 76),Z5049,(R (R Z7758 u28 28) u101 101),(R u76 Z586 76)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5590,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2493,(R Z6268 u77 77),Z2493,Z2493⟩,⟨Z3503,(R Z6970 u70 70),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z823 1),Z5305,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1835,Z5693,Z1835,Z1835⟩,⟨Z2719,Z6508,Z2719,Z2719⟩,⟨(R u69 Z4108 69),(R Z7159 u101 101),(R u69 Z4108 69),(R u69 Z4108 69)⟩⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u94 94),Z5409,(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z1127 u70 70) u85 85) u94 94)⟩,⟨Z2052,Z5821,Z2052,Z2052⟩,⟨(R u57 Z2939 57),(R Z6714 u70 70),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4413,(R Z7363 u77 77),Z4413,Z4413⟩⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4935,(R (R (R Z7646 u28 28) u85 85) u101 101),(R u7 Z337 7)⟩,⟨(R u84 Z1431 84),Z5509,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2310,(R Z6052 u70 70),Z2310,Z2310⟩,⟨Z3319,(R Z6861 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z611,Z5214,(R Z7786 u101 101),Z611⟩,⟨(R u1 Z1677 1),Z5615,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2525 57),(R Z6328 u101 101),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3610,(R (R Z6996 u28 28) u70 70),Z3610,Z3610⟩⟩,⟨⟨(R u84 Z905 84),Z5323,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1870 u116 116),Z5711,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u126 Z2807 126),(R Z6552 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R u69 Z4240 69),(R (R Z7228 u28 28) u85 85),(R u69 Z4240 69),(R u69 Z4240 69)⟩⟩,⟨⟨Z1198,Z5428,Z1198,Z1198⟩,⟨(R u57 Z2093 57),Z5844,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2958 121),(R Z6748 u77 77),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R u69 Z4476 69),(R (R Z7428 u85 85) u101 101),(R u69 Z4476 69),(R u69 Z4476 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u69 Z4560 69),(R (R Z7506 u85 85) u101 101),(R u1 Z11 1)⟩,⟨(R u121 Z1268 121),Z5452,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2188,(R Z5865 u127 127),Z2188,Z2188⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6775 u77 77),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z459,Z4975,(R (R Z7680 u85 85) u116 116),Z459⟩,⟨Z1553,Z5540,Z1553,Z1553⟩,⟨(R u126 Z2394 126),Z6128,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3384,(R (R Z6899 u70 70) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u94 94),Z5251,(R Z7828 u116 116),(R (R (R Z703 u70 70) u77 77) u94 94)⟩,⟨Z1765,(R Z5651 u127 127),Z1765,Z1765⟩,⟨Z2620,Z6418,Z2620,Z2620⟩,⟨Z3729,(R Z7059 u77 77),Z3729,Z3729⟩⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z5362 u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1961,Z5748,Z1961,Z1961⟩,⟨Z2848,Z6610,Z2848,Z2848⟩,⟨(R (R u69 Z4312 69) u127 127),(R (R Z7310 u28 28) u77 77),(R (R u69 Z4312 69) u127 127),(R (R u69 Z4312 69) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u69 Z4644 69),(R Z7577 u85 85),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1353,Z5470,Z1353,Z1353⟩,⟨Z2254,Z5980,Z2254,Z2254⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6815,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z574 76),Z5015,(R Z7733 u28 28),(R u76 Z574 76)⟩,⟨Z1579,(R Z5576 u127 127),Z1579,Z1579⟩,⟨Z2463,Z6224,Z2463,Z2463⟩,⟨Z3446,(R Z6935 u70 70),Z3446,Z3446⟩⟩,⟨⟨(R Z779 u12 12),Z5290,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1823,Z5670,Z1823,Z1823⟩,⟨(R Z2664 u116 116),(R (R Z6472 u85 85) u101 101),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R u69 Z4056 69),Z7127,(R u69 Z4056 69),(R u69 Z4056 69)⟩⟩,⟨⟨Z1076,Z5394,Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R Z5778 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z6672 u101 101),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨(R u69 Z4376 69),(R Z7344 u77 77),(R u69 Z4376 69),(R u69 Z4376 69)⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),(R u69 Z4700 69),(R Z7622 u101 101),(R Z268 u5 5)⟩,⟨Z1390,Z5496,Z1390,Z1390⟩,⟨Z2280,Z6020,Z2280,Z2280⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z6844 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z590 76),(R Z5053 u127 127),(R Z7767 u28 28),(R u76 Z590 76)⟩,⟨Z1642,Z5596,Z1642,Z1642⟩,⟨Z2501,(R (R Z6286 u77 77) u116 116),Z2501,Z2501⟩,⟨Z3519,(R (R Z6974 u70 70) u85 85),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z830 1),(R Z5309 u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1845,(R Z5697 u127 127),Z1845,Z1845⟩,⟨Z2738,Z6522,Z2738,Z2738⟩,⟨(R u69 Z4192 69),(R Z7173 u77 77),(R u69 Z4192 69),(R u69 Z4192 69)⟩⟩,⟨⟨(R u7 Z1137 7),(R Z5414 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2067,Z5828,Z2067,Z2067⟩,⟨(R u57 Z2946 57),(R Z6718 u70 70),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R u69 Z4428 69),(R Z7369 u77 77),(R u69 Z4428 69),(R u69 Z4428 69)⟩⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4946,(R (R Z7651 u28 28) u85 85),(R u7 Z341 7)⟩,⟨(R u76 Z1436 76),Z5515,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6060 u70 70),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3323,Z6865,Z3323,Z3323⟩⟩,⟨⟨(R Z621 u5 5),Z5220,Z7795,(R Z621 u5 5)⟩,⟨Z1713,(R Z5631 u127 127),Z1713,Z1713⟩,⟨(R (R Z2556 u81 81) u97 97),Z6348,(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,⟨Z3644,(R (R Z7003 u70 70) u101 101),Z3644,Z3644⟩⟩,⟨⟨(R Z938 u20 20),Z5338,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1879,Z5715,Z1879,Z1879⟩,⟨(R u126 Z2815 126),(R Z6566 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R u69 Z4252 69) u127 127),Z7239,(R (R u69 Z4252 69) u127 127),(R (R u69 Z4252 69) u127 127)⟩⟩,⟨⟨Z1206,Z5433,Z1206,Z1206⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5849 u127 127),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2962 121),Z6755,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R u69 Z4496 69),(R Z7445 u28 28),(R u69 Z4496 69),(R u69 Z4496 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u69 Z4576 69),(R Z7516 u101 101),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5457,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2223 107),Z5869,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3079,(R Z6787 u101 101),Z3079,Z3079⟩⟩,⟨⟨(R u76 Z478 76),Z4987,(R (R Z7695 u28 28) u116 116),(R u76 Z478 76)⟩,⟨Z1557,Z5549,Z1557,Z1557⟩,⟨Z2404,(R Z6164 u116 116),Z2404,Z2404⟩,⟨Z3390,(R (R Z6911 u70 70) u101 101),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z713 7),Z5261,(R (R Z7835 u101 101) u116 116),(R u7 Z713 7)⟩,⟨Z1777,Z5656,Z1777,Z1777⟩,⟨Z2630,Z6436,Z2630,Z2630⟩,⟨Z3820,(R Z7070 u85 85),Z3820,Z3820⟩⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5370,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1973 u70 70) u101 101),Z5761,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R (R Z2874 u87 87) u103 103),(R Z6632 u101 101),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,⟨(R u69 Z4328 69),(R Z7323 u77 77),(R u69 Z4328 69),(R u69 Z4328 69)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R u69 Z4660 69),(R Z7588 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5484,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z5990 u28 28),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R u126 Z3200 126),(R Z6820 u85 85),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z578 76),Z5034,(R (R Z7739 u28 28) u116 116),(R u76 Z578 76)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R Z5580 u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6236 u77 77),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3471,(R Z6942 u70 70),Z3471,Z3471⟩⟩,⟨⟨(R Z784 u12 12),(R Z5297 u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1827,Z5685,Z1827,Z1827⟩,⟨Z2669,(R (R Z6486 u85 85) u116 116),Z2669,Z2669⟩,⟨(R u69 Z4072 69),(R (R Z7135 u28 28) u116 116),(R u69 Z4072 69),(R u69 Z4072 69)⟩⟩,⟨⟨Z1088,Z5398,Z1088,Z1088⟩,⟨Z2032,(R Z5782 u127 127),Z2032,Z2032⟩,⟨Z2920,Z6688,Z2920,Z2920⟩,⟨Z4389,(R (R Z7353 u28 28) u77 77),Z4389,Z4389⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4709,(R Z7634 u85 85),(R u7 Z304 7)⟩,⟨Z1421,Z5501,Z1421,Z1421⟩,⟨(R u76 Z2284 76),(R Z6032 u70 70),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3302 126),(R Z6850 u101 101),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z594 76),Z5198,Z7772,(R u76 Z594 76)⟩,⟨(R Z1654 u94 94),Z5602,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2505,(R Z6304 u85 85),Z2505,Z2505⟩,⟨Z3545,(R (R Z6981 u70 70) u85 85),Z3545,Z3545⟩⟩,⟨⟨Z873,Z5314,Z873,Z873⟩,⟨Z1851,(R Z5701 u127 127),Z1851,Z1851⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6530,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨(R u69 Z4204 69),(R (R Z7182 u77 77) u101 101),(R u69 Z4204 69),(R u69 Z4204 69)⟩⟩,⟨⟨(R u7 Z1145 7),Z5419,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2077 u103 103),Z5832,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 Z2950 121),(R (R Z6725 u70 70) u101 101),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R u69 Z4448 69),(R (R Z7385 u77 77) u101 101),(R u69 Z4448 69),(R u69 Z4448 69)⟩⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4955,(R Z7655 u85 85),(R u1 Z389 1)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5519,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z6074 u70 70),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3328,(R Z6869 u101 101),Z3328,Z3328⟩⟩,⟨⟨Z653,Z5224,(R Z7801 u116 116),Z653⟩,⟨Z1724,Z5636,Z1724,Z1724⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6360,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z3651,(R (R Z7016 u70 70) u101 101),Z3651,Z3651⟩⟩,⟨⟨(R u84 Z952 84),Z5344,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1894 u5 5),Z5732,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2825,Z6574,Z2825,Z2825⟩,⟨(R u69 Z4268 69),(R Z7256 u28 28),(R u69 Z4268 69),(R u69 Z4268 69)⟩⟩,⟨⟨Z1223,Z5438,Z1223,Z1223⟩,⟨Z2151,Z5853,Z2151,Z2151⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6761,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R u69 Z4508 69),(R (R Z7451 u28 28) u116 116),(R u69 Z4508 69),(R u69 Z4508 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R u69 Z4588 69) u127 127),Z7532,(R u1 Z39 1)⟩,⟨Z1322,Z5461,Z1322,Z1322⟩,⟨(R u107 Z2236 107),(R Z5954 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6795,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4996,Z7702,(R (R Z491 u66 66) u73 73)⟩,⟨Z1563,Z5563,Z1563,Z1563⟩,⟨(R Z2423 u43 43),(R Z6188 u85 85),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3424,(R (R (R Z6920 u70 70) u77 77) u85 85),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z720 7),Z5270,(R Z7844 u116 116),(R u7 Z720 7)⟩,⟨(R Z1791 u43 43),Z5661,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2639 u179 179),Z6448,(R Z2639 u179 179),(R Z2639 u179 179)⟩,⟨Z3854,Z7078,Z3854,Z3854⟩⟩,⟨⟨Z1030,Z5375,Z1030,Z1030⟩,⟨(R u7 Z1981 7),Z5768,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2878,(R Z6646 u116 116),Z2878,Z2878⟩,⟨(R u69 Z4348 69),(R (R Z7332 u77 77) u85 85),(R u69 Z4348 69),(R u69 Z4348 69)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4669 u127 127),(R Z7599 u101 101),(R (R Z166 u12 12) u20 20)⟩,⟨Z1372,Z5488,Z1372,Z1372⟩,⟨(R u107 (R u76 Z2272 76) 107),Z5998,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u126 Z3205 126),(R Z6824 u85 85),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z582 76),Z5045,(R (R Z7748 u28 28) u101 101),(R u76 Z582 76)⟩,⟨Z1614,Z5584,Z1614,Z1614⟩,⟨Z2487,(R Z6252 u77 77),Z2487,Z2487⟩,⟨Z3491,(R Z6955 u70 70),Z3491,Z3491⟩⟩,⟨⟨(R u76 Z803 76),Z5301,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1831,Z5689,Z1831,Z1831⟩,⟨Z2677,(R Z6496 u28 28),Z2677,Z2677⟩,⟨(R u69 Z4092 69),(R Z7146 u101 101),(R u69 Z4092 69),(R u69 Z4092 69)⟩⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5402 u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2042,Z5786,Z2042,Z2042⟩,⟨(R Z2927 u116 116),(R Z6704 u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩,⟨(R u69 Z4404 69),(R (R Z7358 u28 28) u77 77),(R u69 Z4404 69),(R u69 Z4404 69)⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),(R u69 Z4724 69),(R Z7639 u85 85),(R u7 Z316 7)⟩,⟨(R u76 Z1426 76),(R Z5505 u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2288 76),(R Z6042 u70 70),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3306 126),Z6856,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z598 76),(R Z5207 u127 127),Z7777,(R u76 Z598 76)⟩,⟨(R u1 Z1663 1),Z5611,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z6318,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,(R Z6991 u70 70),Z3550,Z3550⟩⟩,⟨⟨(R Z885 u20 20),Z5319,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1865 u116 116),Z5705,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z2771 u85 85) u101 101),(R Z6542 u28 28),(R (R Z2771 u85 85) u101 101),(R (R Z2771 u85 85) u101 101)⟩,⟨(R u69 Z4224 69),(R Z7196 u101 101),(R u69 Z4224 69),(R u69 Z4224 69)⟩⟩,⟨⟨Z1182,Z5424,Z1182,Z1182⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5837 u127 127),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u121 Z2954 121),Z6740,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R u69 Z4460 69),(R Z7394 u77 77),(R u69 Z4460 69),(R u69 Z4460 69)⟩⟩⟩,⟨⟨⟨(R u1 Z404 1),Z4962,(R (R Z7661 u85 85) u101 101),(R u1 Z404 1)⟩,⟨Z1464,Z5525,Z1464,Z1464⟩,⟨(R u126 Z2380 126),(R Z6084 u70 70),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3355,(R Z6879 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5233,(R Z7810 u116 116),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1750,(R Z5642 u127 127),Z1750,Z1750⟩,⟨(R Z2607 u116 116),Z6374,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3666,(R (R (R Z7025 u70 70) u101 101) u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u84 Z999 84),(R Z5351 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1925,(R Z5737 u127 127),Z1925,Z1925⟩,⟨Z2829,Z6588,Z2829,Z2829⟩,⟨(R u69 Z4288 69),(R (R Z7281 u101 101) u116 116),(R u69 Z4288 69),(R u69 Z4288 69)⟩⟩,⟨⟨(R u57 Z1239 57),Z5443,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z5857,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u57 Z3020 57),(R (R Z6767 u77 77) u85 85),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R u69 Z4528 69),(R Z7468 u101 101),(R u69 Z4528 69),(R u69 Z4528 69)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u69 Z4544 69),(R (R Z7502 u28 28) u85 85),(R u1 Z5 1)⟩,⟨(R u57 Z1253 57),Z5449,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2185,(R Z5862 u127 127),Z2185,Z2185⟩,⟨(R u121 Z3046 121),(R Z6772 u77 77),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z450,Z4967,(R (R Z7674 u85 85) u101 101),Z450⟩,⟨(R (R Z1495 u85 85) u94 94),Z5534,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u126 Z2390 126),(R Z6100 u70 70),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3375,(R (R Z6895 u70 70) u101 101),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),Z5245,Z7823,(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5647,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2613,Z6408,Z2613,Z2613⟩,⟨Z3696,(R Z7055 u77 77),Z3696,Z3696⟩⟩,⟨⟨(R u84 Z1008 84),Z5359,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5744,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2840,Z6600,Z2840,Z2840⟩,⟨Z4305,(R (R Z7301 u77 77) u101 101),Z4305,Z4305⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u69 Z4636 69),(R (R Z7568 u28 28) u85 85),(R u1 Z44 1)⟩,⟨(R Z1340 u94 94),Z5467,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u107 Z2241 107),Z5972,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3123 u116 116),Z6809,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R Z519 u43 43),Z5009,(R Z7722 u101 101),(R Z519 u43 43)⟩,⟨Z1569,Z5573,Z1569,Z1569⟩,⟨Z2454,Z6208,Z2454,Z2454⟩,⟨Z3441,(R (R Z6928 u70 70) u77 77),Z3441,Z3441⟩⟩,⟨⟨Z761,(R Z5276 u127 127),Z761,Z761⟩,⟨Z1820,Z5667,Z1820,Z1820⟩,⟨(R Z2661 u116 116),(R Z6460 u85 85),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R u69 Z3914 69),(R (R Z7112 u85 85) u101 101),(R u69 Z3914 69),(R u69 Z3914 69)⟩⟩,⟨⟨(R Z1046 u5 5),(R Z5381 u127 127),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u7 Z1992 7),Z5775,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z6664 u101 101),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨(R (R u69 Z4368 69) u127 127),(R (R Z7340 u77 77) u85 85),(R (R u69 Z4368 69) u127 127),(R (R u69 Z4368 69) u127 127)⟩⟩⟩,⟨⟨⟨Z265,(R u69 Z4688 69),(R Z7618 u101 101),Z265⟩,⟨Z1384,(R Z5493 u127 127),Z1384,Z1384⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6012,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3230,(R Z6839 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u76 Z587 76),(R Z5050 u127 127),(R (R Z7761 u28 28) u116 116),(R u76 Z587 76)⟩,⟨Z1637,Z5591,Z1637,Z1637⟩,⟨Z2495,(R (R Z6272 u77 77) u101 101),Z2495,Z2495⟩,⟨Z3505,(R (R Z6971 u70 70) u85 85),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z825 1),(R Z5306 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1836,Z5694,Z1836,Z1836⟩,⟨Z2731,(R Z6512 u101 101),Z2731,Z2731⟩,⟨(R u69 Z4112 69),(R (R Z7161 u101 101) u116 116),(R u69 Z4112 69),(R u69 Z4112 69)⟩⟩,⟨⟨(R (R Z1128 u70 70) u94 94),(R Z5411 u127 127),(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,⟨Z2053,(R Z5822 u127 127),Z2053,Z2053⟩,⟨(R u57 Z2940 57),(R (R Z6715 u70 70) u77 77),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R u69 Z4416 69),(R (R Z7364 u77 77) u101 101),(R u69 Z4416 69),(R u69 Z4416 69)⟩⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4936 u127 127),(R (R Z7647 u28 28) u85 85),(R u7 Z338 7)⟩,⟨(R u76 Z1432 76),Z5511,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2313,(R (R Z6054 u70 70) u85 85),Z2313,Z2313⟩,⟨Z3320,Z6862,Z3320,Z3320⟩⟩,⟨⟨Z615,Z5215,Z7787,Z615⟩,⟨(R u1 Z1678 1),(R Z5616 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2535 121),Z6338,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,(R (R Z6997 u28 28) u70 70),Z3611,Z3611⟩⟩,⟨⟨Z908,Z5324,Z908,Z908⟩,⟨Z1873,Z5712,Z1873,Z1873⟩,⟨(R u126 Z2809 126),(R Z6560 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R u69 Z4244 69),(R (R Z7232 u85 85) u101 101),(R u69 Z4244 69),(R u69 Z4244 69)⟩⟩,⟨⟨Z1202,Z5429,Z1202,Z1202⟩,⟨(R u57 Z2100 57),Z5845,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2959 121),Z6751,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R u69 Z4484 69),(R Z7433 u85 85),(R u69 Z4484 69),(R u69 Z4484 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u69 Z4564 69),(R Z7508 u85 85),(R u1 Z15 1)⟩,⟨(R u121 Z1274 121),(R Z5453 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2217 107),Z5866,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 Z3059 121),(R Z6776 u77 77),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z460,Z4977,(R Z7681 u85 85),Z460⟩,⟨Z1554,Z5544,Z1554,Z1554⟩,⟨Z2396,Z6138,Z2396,Z2396⟩,⟨Z3385,(R Z6900 u70 70),Z3385,Z3385⟩⟩,⟨⟨(R (R Z704 u70 70) u94 94),Z5256,Z7831,(R (R Z704 u70 70) u94 94)⟩,⟨Z1766,(R Z5652 u127 127),Z1766,Z1766⟩,⟨Z2623,Z6424,Z2623,Z2623⟩,⟨Z3754,(R (R Z7062 u77 77) u101 101),Z3754,Z3754⟩⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5363,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1962,Z5750,Z1962,Z1962⟩,⟨Z2852,Z6614,Z2852,Z2852⟩,⟨(R u69 Z4316 69),(R (R Z7314 u77 77) u101 101),(R u69 Z4316 69),(R u69 Z4316 69)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R u69 Z4648 69) u127 127),Z7581,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1358,Z5471,Z1358,Z1358⟩,⟨Z2256,(R Z5984 u85 85),Z2256,Z2256⟩,⟨(R u126 Z3195 126),Z6817,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z575 76),Z5019,(R Z7734 u28 28),(R u76 Z575 76)⟩,⟨Z1580,Z5577,Z1580,Z1580⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6226 u116 116),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3447,(R (R Z6936 u28 28) u70 70),Z3447,Z3447⟩⟩,⟨⟨(R Z780 u12 12),(R Z5291 u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1824,(R Z5671 u127 127),Z1824,Z1824⟩,⟨Z2665,(R Z6476 u85 85),Z2665,Z2665⟩,⟨(R u69 Z4060 69),(R Z7128 u28 28),(R u69 Z4060 69),(R u69 Z4060 69)⟩⟩,⟨⟨Z1077,Z5395,Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z5779,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2908,Z6680,Z2908,Z2908⟩,⟨Z4377,(R (R Z7347 u77 77) u101 101),Z4377,Z4377⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),(R u69 Z4704 69),Z7626,(R Z269 u5 5)⟩,⟨Z1391,Z5497,Z1391,Z1391⟩,⟨(R u76 Z2281 76),(R Z6022 u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R Z6846 u28 28) u116 116),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z591 76),Z5054,Z7769,(R u76 Z591 76)⟩,⟨Z1649,(R Z5597 u127 127),Z1649,Z1649⟩,⟨Z2502,(R (R Z6288 u77 77) u116 116),Z2502,Z2502⟩,⟨Z3521,(R (R Z6975 u70 70) u85 85),Z3521,Z3521⟩⟩,⟨⟨Z864,Z5310,Z864,Z864⟩,⟨Z1846,Z5698,Z1846,Z1846⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6524,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R u69 Z4196 69),(R (R Z7176 u77 77) u85 85),(R u69 Z4196 69),(R u69 Z4196 69)⟩⟩,⟨⟨(R u7 Z1139 7),Z5415,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2068,Z5829,Z2068,Z2068⟩,⟨(R u57 Z2947 57),(R (R Z6719 u70 70) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R u69 Z4432 69),(R Z7382 u77 77),(R u69 Z4432 69),(R u69 Z4432 69)⟩⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4949,(R Z7652 u85 85),(R u7 Z342 7)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5516,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z6062 u28 28) u70 70),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3325,Z6866,Z3325,Z3325⟩⟩,⟨⟨(R Z623 u5 5),(R Z5221 u127 127),(R Z7796 u116 116),(R Z623 u5 5)⟩,⟨Z1717,Z5632,Z1717,Z1717⟩,⟨Z2560,(R Z6354 u85 85),Z2560,Z2560⟩,⟨Z3645,(R Z7004 u70 70),Z3645,Z3645⟩⟩,⟨⟨(R Z940 u20 20),(R Z5339 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1885,(R Z5716 u127 127),Z1885,Z1885⟩,⟨(R u126 Z2816 126),(R Z6568 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R u69 Z4256 69),(R Z7242 u101 101),(R u69 Z4256 69),(R u69 Z4256 69)⟩⟩,⟨⟨(R Z1207 u20 20),Z5435,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2136,Z5850,Z2136,Z2136⟩,⟨(R u121 Z2963 121),Z6756,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R u69 Z4500 69),(R (R Z7447 u28 28) u101 101),(R u69 Z4500 69),(R u69 Z4500 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u69 Z4580 69),Z7518,(R u1 Z36 1)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5458,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2224 107),(R Z5870 u127 127),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6789,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z479 76),Z4989,Z7697,(R u76 Z479 76)⟩,⟨Z1558,Z5559,Z1558,Z1558⟩,⟨Z2409,(R Z6172 u77 77),Z2409,Z2409⟩,⟨Z3413,(R (R Z6917 u70 70) u77 77),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z714 7),Z5266,(R Z7837 u101 101),(R u7 Z714 7)⟩,⟨(R Z1787 u43 43),Z5658,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2631,Z6440,Z2631,Z2631⟩,⟨Z3821,(R Z7072 u28 28),Z3821,Z3821⟩⟩,⟨⟨Z1025,Z5371,Z1025,Z1025⟩,⟨(R (R Z1974 u70 70) u101 101),Z5762,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z6636,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,⟨(R u69 Z4332 69),(R Z7325 u77 77),(R u69 Z4332 69),(R u69 Z4332 69)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R u69 Z4664 69),(R (R Z7591 u28 28) u101 101),(R Z163 u12 12)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5485,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u107 Z2269 107),(R Z5992 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3201 126),(R Z6821 u85 85),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z579 76),Z5036,(R Z7740 u28 28),(R u76 Z579 76)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z5581,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2482,(R Z6240 u77 77),Z2482,Z2482⟩,⟨Z3472,(R (R Z6949 u28 28) u70 70),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z796 76),Z5298,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1828,(R Z5686 u127 127),Z1828,Z1828⟩,⟨Z2671,(R (R Z6488 u85 85) u116 116),Z2671,Z2671⟩,⟨(R u69 Z4076 69),Z7137,(R u69 Z4076 69),(R u69 Z4076 69)⟩⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5399,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2033,Z5783,Z2033,Z2033⟩,⟨Z2924,(R Z6694 u116 116),Z2924,Z2924⟩,⟨(R u69 Z4392 69),(R (R Z7354 u28 28) u77 77),(R u69 Z4392 69),(R u69 Z4392 69)⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),(R u69 Z4712 69),(R Z7635 u85 85),(R u7 Z305 7)⟩,⟨(R u84 Z1422 84),(R Z5502 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2285,(R Z6036 u70 70),Z2285,Z2285⟩,⟨(R u126 Z3303 126),Z6851,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z595 76),Z5200,(R Z7774 u116 116),(R u76 Z595 76)⟩,⟨(R Z1655 u94 94),Z5605,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2506,Z6308,Z2506,Z2506⟩,⟨Z3546,(R Z6983 u70 70),Z3546,Z3546⟩⟩,⟨⟨Z881,Z5315,Z881,Z881⟩,⟨Z1855,Z5702,Z1855,Z1855⟩,⟨(R Z2766 u101 101),Z6532,(R Z2766 u101 101),(R Z2766 u101 101)⟩,⟨(R u69 Z4208 69),(R Z7184 u77 77),(R u69 Z4208 69),(R u69 Z4208 69)⟩⟩,⟨⟨(R u7 Z1146 7),Z5420,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5833,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u121 Z2951 121),(R Z6727 u70 70),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R u69 Z4452 69),(R (R (R Z7386 u77 77) u101 101) u116 116),(R u69 Z4452 69),(R u69 Z4452 69)⟩⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4956,(R Z7656 u85 85),(R u1 Z392 1)⟩,⟨Z1447,Z5521,Z1447,Z1447⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z6076 u70 70),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3351,(R Z6871 u101 101),Z3351,Z3351⟩⟩,⟨⟨Z654,Z5227,(R Z7803 u101 101),Z654⟩,⟨Z1726,(R Z5637 u127 127),Z1726,Z1726⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6364 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z3661,(R Z7021 u70 70),Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),Z5346,(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨(R Z1895 u5 5),Z5733,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2826,Z6576,Z2826,Z2826⟩,⟨(R u69 Z4272 69),(R Z7259 u101 101),(R u69 Z4272 69),(R u69 Z4272 69)⟩⟩,⟨⟨(R u84 Z1226 84),Z5439,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z5854,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6763,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R u69 Z4512 69) u127 127),(R Z7455 u101 101),(R (R u69 Z4512 69) u127 127),(R (R u69 Z4512 69) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u69 Z4624 69),(R Z7533 u101 101),(R u1 Z40 1)⟩,⟨(R Z1336 u94 94),Z5462,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u107 Z2237 107),(R Z5956 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3118 u116 116),Z6797,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z493,Z4999,Z7704,Z493⟩,⟨Z1564,Z5564,Z1564,Z1564⟩,⟨Z2425,Z6192,Z2425,Z2425⟩,⟨Z3425,(R (R Z6921 u70 70) u77 77),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z722 7),Z5271,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1799 107),(R Z5662 u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2655,(R Z6450 u85 85),Z2655,Z2655⟩,⟨Z3866,Z7081,Z3866,Z3866⟩⟩,⟨⟨Z1032,Z5377,Z1032,Z1032⟩,⟨(R u7 Z1984 7),Z5770,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2884,(R Z6648 u116 116),Z2884,Z2884⟩,⟨(R u69 Z4352 69),(R (R (R Z7333 u28 28) u77 77) u85 85),(R u69 Z4352 69),(R u69 Z4352 69)⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R u69 Z4672 69) u127 127),Z7602,(R u84 (R u76 Z187 76) 84)⟩,⟨Z1373,Z5489,Z1373,Z1373⟩,⟨(R u107 Z2273 107),Z6002,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3207 126),(R Z6826 u85 85),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z583 76),(R Z5046 u127 127),(R (R Z7754 u28 28) u101 101),(R u76 Z583 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5585 u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2488,(R (R Z6256 u28 28) u77 77),Z2488,Z2488⟩,⟨Z3498,(R (R Z6957 u70 70) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5302 u127 127),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1832,Z5690,Z1832,Z1832⟩,⟨Z2678,Z6500,Z2678,Z2678⟩,⟨(R u69 Z4096 69),Z7147,(R u69 Z4096 69),(R u69 Z4096 69)⟩⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),Z5403,(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,⟨Z2044,(R Z5787 u127 127),Z2044,Z2044⟩,⟨Z2928,Z6708,Z2928,Z2928⟩,⟨Z4405,(R (R (R Z7360 u28 28) u77 77) u116 116),Z4405,Z4405⟩⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R (R u69 Z4728 69) u127 127),(R Z7642 u85 85),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1427,Z5506,Z1427,Z1427⟩,⟨Z2295,(R Z6044 u70 70),Z2295,Z2295⟩,⟨(R Z3315 u127 127),(R Z6857 u101 101),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z602,Z5210,Z7779,Z602⟩,⟨(R u1 Z1666 1),Z5612,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z6322,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3606,(R (R Z6992 u28 28) u70 70),Z3606,Z3606⟩⟩,⟨⟨(R Z887 u20 20),Z5320,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1867 u116 116),(R Z5706 u127 127),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u126 Z2800 126),(R Z6544 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨(R u69 Z4228 69),(R Z7209 u101 101),(R u69 Z4228 69),(R u69 Z4228 69)⟩⟩,⟨⟨Z1186,Z5425,Z1186,Z1186⟩,⟨Z2083,Z5840,Z2083,Z2083⟩,⟨(R u121 Z2955 121),(R Z6742 u101 101),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R u69 Z4464 69),(R Z7396 u77 77),(R u69 Z4464 69),(R u69 Z4464 69)⟩⟩⟩,⟨⟨⟨(R u1 Z405 1),Z4963,(R (R Z7667 u85 85) u101 101),(R u1 Z405 1)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5527,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2382 126),(R Z6088 u70 70),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3357,(R (R Z6889 u70 70) u85 85),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5234 u127 127),(R Z7813 u116 116),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1752,Z5643,Z1752,Z1752⟩,⟨(R Z2608 u116 116),Z6386,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3668,(R Z7028 u70 70),Z3668,Z3668⟩⟩,⟨⟨(R u84 Z1001 84),Z5353,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1928,Z5738,Z1928,Z1928⟩,⟨Z2830,Z6590,Z2830,Z2830⟩,⟨(R u69 Z4292 69),(R Z7294 u77 77),(R u69 Z4292 69),(R u69 Z4292 69)⟩⟩,⟨⟨(R u57 Z1242 57),Z5444,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2175,Z5858,Z2175,Z2175⟩,⟨(R u57 Z3022 57),(R Z6768 u77 77),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R u69 Z4532 69),(R Z7474 u101 101),(R u69 Z4532 69),(R u69 Z4532 69)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u69 Z4548 69),(R Z7503 u85 85),(R u1 Z6 1)⟩,⟨(R u57 Z1254 57),Z5450,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2186,Z5863,Z2186,Z2186⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z6773 u77 77) u101 101),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z457,Z4968,(R (R (R Z7676 u85 85) u101 101) u116 116),Z457⟩,⟨(R (R (R Z1497 u77 77) u85 85) u94 94),Z5535,(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,⟨(R u126 Z2391 126),(R Z6108 u77 77),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3378,(R Z6896 u70 70),Z3378,Z3378⟩⟩,⟨⟨(R (R Z701 u77 77) u94 94),Z5247,(R Z7825 u116 116),(R (R Z701 u77 77) u94 94)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z5649 u127 127),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2616,(R Z6412 u28 28),Z2616,Z2616⟩,⟨Z3725,(R (R Z7056 u77 77) u85 85),Z3725,Z3725⟩⟩,⟨⟨(R u84 Z1010 84),Z5360,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5745,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2842,Z6602,Z2842,Z2842⟩,⟨(R u69 Z4308 69),(R Z7303 u77 77),(R u69 Z4308 69),(R u69 Z4308 69)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u69 Z4640 69),(R Z7571 u85 85),(R u1 Z45 1)⟩,⟨Z1341,Z5468,Z1341,Z1341⟩,⟨Z2242,Z5974,Z2242,Z2242⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6811,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z5010,(R Z7725 u116 116),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1574,Z5574,Z1574,Z1574⟩,⟨Z2459,(R Z6212 u101 101),Z2459,Z2459⟩,⟨Z3443,(R (R Z6931 u70 70) u77 77),Z3443,Z3443⟩⟩,⟨⟨Z772,Z5285,Z772,Z772⟩,⟨Z1821,Z5668,Z1821,Z1821⟩,⟨(R Z2662 u116 116),(R Z6464 u85 85),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R u69 Z3950 69),(R Z7114 u85 85),(R u69 Z3950 69),(R u69 Z3950 69)⟩⟩,⟨⟨(R Z1047 u5 5),Z5390,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R u7 Z1993 7),Z5776,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z6666 u101 101) u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨Z4369,(R (R Z7342 u77 77) u85 85),Z4369,Z4369⟩⟩⟩,⟨⟨⟨Z266,(R (R u69 Z4692 69) u127 127),(R Z7620 u101 101),Z266⟩,⟨Z1388,Z5494,Z1388,Z1388⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6014,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3231,(R Z6841 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u76 Z588 76),Z5051,(R (R Z7764 u28 28) u116 116),(R u76 Z588 76)⟩,⟨Z1638,Z5592,Z1638,Z1638⟩,⟨Z2498,(R Z6276 u77 77),Z2498,Z2498⟩,⟨Z3506,(R (R (R Z6972 u28 28) u70 70) u85 85),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z827 1),Z5307,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1837,Z5695,Z1837,Z1837⟩,⟨Z2732,Z6516,Z2732,Z2732⟩,⟨(R u69 Z4116 69),(R Z7165 u116 116),(R u69 Z4116 69),(R u69 Z4116 69)⟩⟩,⟨⟨(R u7 Z1132 7),Z5412,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2055,Z5825,Z2055,Z2055⟩,⟨(R u57 Z2941 57),(R Z6716 u70 70),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R u69 Z4420 69) u127 127),(R Z7366 u77 77),(R (R u69 Z4420 69) u127 127),(R (R u69 Z4420 69) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4937,(R (R Z7648 u28 28) u85 85),(R u7 Z339 7)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5513,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z6056 u70 70) u85 85),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3321,(R Z6863 u101 101),Z3321,Z3321⟩⟩,⟨⟨Z618,Z5218,Z7790,Z618⟩,⟨(R Z1680 u161 161),Z5629,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R u121 Z2538 121),Z6340,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3613,(R (R (R Z6999 u28 28) u70 70) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z5325,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨Z1874,Z5713,Z1874,Z1874⟩,⟨(R u126 Z2812 126),(R (R Z6562 u28 28) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4245,(R Z7237 u85 85),Z4245,Z4245⟩⟩,⟨⟨(R Z1203 u20 20),(R Z5430 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5846 u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2960 121),(R Z6752 u85 85),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R u69 Z4488 69),(R Z7438 u101 101),(R u69 Z4488 69),(R u69 Z4488 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u69 Z4568 69),(R Z7511 u85 85),(R u1 Z16 1)⟩,⟨(R (R Z1282 u73 73) u81 81),Z5454,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u107 Z2220 107),(R Z5867 u127 127),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6778 u77 77),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4979,(R (R Z7691 u28 28) u101 101),(R Z461 u12 12)⟩,⟨Z1555,Z5545,Z1555,Z1555⟩,⟨Z2401,Z6142,Z2401,Z2401⟩,⟨Z3386,(R (R Z6901 u70 70) u77 77),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z707 7),(R Z5257 u127 127),(R Z7833 u101 101),(R u7 Z707 7)⟩,⟨Z1768,Z5653,Z1768,Z1768⟩,⟨Z2625,(R Z6428 u101 101),Z2625,Z2625⟩,⟨Z3756,(R Z7064 u77 77),Z3756,Z3756⟩⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5365,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1971 u101 101),(R Z5751 u127 127),(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R (R Z2872 u103 103) u127 127),Z6618,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,⟨(R u69 Z4320 69),(R Z7316 u77 77),(R u69 Z4320 69),(R u69 Z4320 69)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u69 Z4652 69),(R Z7582 u101 101),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1359,(R Z5472 u127 127),Z1359,Z1359⟩,⟨Z2259,Z5986,Z2259,Z2259⟩,⟨(R u126 Z3197 126),(R Z6818 u85 85),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z576 76),Z5030,(R (R Z7735 u28 28) u101 101),(R u76 Z576 76)⟩,⟨(R (R Z1600 u79 79) u87 87),Z5578,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6232,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3469,(R Z6937 u70 70),Z3469,Z3469⟩⟩,⟨⟨Z782,Z5294,Z782,Z782⟩,⟨Z1825,Z5680,Z1825,Z1825⟩,⟨Z2667,(R Z6480 u85 85),Z2667,Z2667⟩,⟨(R u69 Z4064 69),(R (R Z7131 u28 28) u101 101),(R u69 Z4064 69),(R u69 Z4064 69)⟩⟩,⟨⟨Z1079,(R Z5396 u127 127),Z1079,Z1079⟩,⟨Z2030,Z5780,Z2030,Z2030⟩,⟨Z2913,(R Z6682 u116 116),Z2913,Z2913⟩,⟨(R u69 Z4380 69),(R Z7349 u77 77),(R u69 Z4380 69),(R u69 Z4380 69)⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4705 u127 127),Z7631,(R Z270 u5 5)⟩,⟨Z1392,(R Z5498 u127 127),Z1392,Z1392⟩,⟨Z2282,(R Z6024 u116 116),Z2282,Z2282⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z6848,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z592 76),(R Z5056 u127 127),(R Z7770 u101 101),(R u76 Z592 76)⟩,⟨Z1652,Z5598,Z1652,Z1652⟩,⟨Z2503,(R Z6292 u77 77),Z2503,Z2503⟩,⟨Z3522,(R (R (R Z6976 u70 70) u85 85) u101 101),Z3522,Z3522⟩⟩,⟨⟨Z869,(R Z5311 u127 127),Z869,Z869⟩,⟨Z1848,Z5699,Z1848,Z1848⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6526 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4197,(R (R Z7178 u28 28) u77 77),Z4197,Z4197⟩⟩,⟨⟨(R u7 Z1141 7),(R Z5416 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2070,Z5830,Z2070,Z2070⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6720 u70 70),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨(R u69 Z4440 69),(R (R Z7383 u77 77) u101 101),(R u69 Z4440 69),(R u69 Z4440 69)⟩⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4951 u127 127),(R Z7653 u85 85),(R u7 Z343 7)⟩,⟨(R u84 Z1438 84),Z5517,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2322,(R (R Z6064 u28 28) u70 70),Z2322,Z2322⟩,⟨Z3326,(R Z6867 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z625 u5 5),Z5222,Z7798,(R Z625 u5 5)⟩,⟨Z1720,Z5633,Z1720,Z1720⟩,⟨Z2564,(R Z6356 u85 85),Z2564,Z2564⟩,⟨Z3647,(R Z7005 u70 70),Z3647,Z3647⟩⟩,⟨⟨(R Z942 u20 20),Z5341,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1888,Z5730,Z1888,Z1888⟩,⟨(R u126 Z2818 126),Z6570,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R u69 Z4260 69),Z7247,(R u69 Z4260 69),(R u69 Z4260 69)⟩⟩,⟨⟨(R u84 Z1219 84),Z5436,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2138,(R Z5851 u127 127),Z2138,Z2138⟩,⟨(R u121 Z2964 121),(R Z6758 u101 101),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R u69 Z4504 69),(R Z7448 u28 28),(R u69 Z4504 69),(R u69 Z4504 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u69 Z4584 69),(R (R Z7525 u28 28) u101 101),(R u1 Z37 1)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5459,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u107 Z2228 107),(R Z5871 u127 127),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6790,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z482 76),Z4992,Z7698,(R u76 Z482 76)⟩,⟨Z1560,Z5561,Z1560,Z1560⟩,⟨Z2411,Z6176,Z2411,Z2411⟩,⟨Z3417,(R (R Z6918 u70 70) u77 77),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z716 7),(R Z5267 u127 127),(R Z7839 u101 101),(R u7 Z716 7)⟩,⟨Z1788,Z5659,Z1788,Z1788⟩,⟨Z2632,(R Z6442 u116 116),Z2632,Z2632⟩,⟨Z3823,Z7073,Z3823,Z3823⟩⟩,⟨⟨Z1027,(R Z5372 u127 127),Z1027,Z1027⟩,⟨(R (R Z1975 u70 70) u101 101),Z5766,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6640,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨(R u69 Z4340 69),(R (R Z7326 u77 77) u101 101),(R u69 Z4340 69),(R u69 Z4340 69)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4665,(R (R Z7595 u28 28) u116 116),(R Z164 u20 20)⟩,⟨(R (R Z1365 u28 28) u155 155),Z5486,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u107 Z2270 107),Z5994,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3202 126),(R Z6822 u85 85),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z580 76),Z5040,(R (R Z7742 u28 28) u101 101),(R u76 Z580 76)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5582,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2484,(R Z6244 u77 77),Z2484,Z2484⟩,⟨Z3473,(R Z6950 u70 70),Z3473,Z3473⟩⟩,⟨⟨(R u76 Z797 76),Z5299,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1829,Z5687,Z1829,Z1829⟩,⟨Z2672,(R Z6492 u85 85),Z2672,Z2672⟩,⟨(R u69 Z4080 69),(R Z7139 u101 101),(R u69 Z4080 69),(R u69 Z4080 69)⟩⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5400,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2036,Z5784,Z2036,Z2036⟩,⟨(R Z2925 u116 116),Z6700,(R Z2925 u116 116),(R Z2925 u116 116)⟩,⟨(R u69 Z4396 69),(R (R Z7355 u28 28) u77 77),(R u69 Z4396 69),(R u69 Z4396 69)⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),(R u69 Z4716 69),(R Z7636 u85 85),(R u7 Z314 7)⟩,⟨(R u76 Z1423 76),Z5503,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u76 Z2286 76),(R (R Z6038 u70 70) u77 77),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3304 126),Z6853,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u76 Z596 76),Z5205,Z7775,(R u76 Z596 76)⟩,⟨(R Z1656 u94 94),Z5606,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2507,(R Z6312 u28 28),Z2507,Z2507⟩,⟨Z3547,(R (R Z6986 u70 70) u101 101),Z3547,Z3547⟩⟩,⟨⟨Z882,Z5316,Z882,Z882⟩,⟨Z1857,Z5703,Z1857,Z1857⟩,⟨(R (R Z2769 u85 85) u101 101),(R Z6536 u28 28),(R (R Z2769 u85 85) u101 101),(R (R Z2769 u85 85) u101 101)⟩,⟨(R u69 Z4212 69),(R Z7185 u77 77),(R u69 Z4212 69),(R u69 Z4212 69)⟩⟩,⟨⟨(R u7 Z1148 7),Z5421,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5834 u127 127),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u121 Z2952 121),(R Z6728 u70 70),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R u69 Z4456 69),(R Z7388 u77 77),(R u69 Z4456 69),(R u69 Z4456 69)⟩⟩⟩,⟨⟨⟨(R u1 Z396 1),Z4959,(R (R Z7658 u85 85) u116 116),(R u1 Z396 1)⟩,⟨Z1459,Z5522,Z1459,Z1459⟩,⟨(R (R Z2347 u77 77) u101 101),(R (R Z6078 u70 70) u101 101),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3352,Z6874,Z3352,Z3352⟩⟩,⟨⟨Z657,Z5230,Z7808,Z657⟩,⟨Z1729,Z5639,Z1729,Z1729⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6368,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z3663,(R (R Z7022 u70 70) u101 101),Z3663,Z3663⟩⟩,⟨⟨(R u84 Z997 84),Z5348,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1897 u5 5),Z5735,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2827,(R Z6580 u101 101),Z2827,Z2827⟩,⟨(R u69 Z4276 69),Z7262,(R u69 Z4276 69),(R u69 Z4276 69)⟩⟩,⟨⟨(R (R Z1232 u72 72) u87 87),Z5441,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z5855,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6764 u77 77),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨(R u69 Z4516 69),Z7457,(R u69 Z4516 69),(R u69 Z4516 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u69 Z4628 69),Z7534,(R u1 Z41 1)⟩,⟨(R Z1337 u94 94),(R Z5463 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u107 Z2238 107),Z5964,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3119 u116 116),Z6799,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z514 u12 12),Z5000,(R Z7712 u101 101),(R Z514 u12 12)⟩,⟨Z1565,(R Z5565 u127 127),Z1565,Z1565⟩,⟨(R Z2427 u43 43),(R Z6196 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3427,(R (R (R Z6922 u28 28) u70 70) u77 77),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z723 7),Z5273,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z5664,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨Z2658,(R Z6452 u85 85),Z2658,Z2658⟩,⟨Z3868,(R Z7089 u101 101),Z3868,Z3868⟩⟩,⟨⟨Z1038,Z5378,Z1038,Z1038⟩,⟨(R u7 Z1986 7),Z5771,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2885,Z6652,Z2885,Z2885⟩,⟨(R u69 Z4356 69),(R (R Z7334 u77 77) u85 85),(R u69 Z4356 69),(R u69 Z4356 69)⟩⟩⟩,⟨⟨⟨Z261,(R u69 Z4676 69),(R Z7612 u101 101),Z261⟩,⟨Z1375,Z5490,Z1375,Z1375⟩,⟨(R u107 Z2274 107),Z6004,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z6828 u85 85),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u76 Z584 76),Z5047,(R (R Z7755 u28 28) u101 101),(R u76 Z584 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5586 u127 127),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2489,(R Z6260 u77 77),Z2489,Z2489⟩,⟨Z3500,(R Z6964 u70 70),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z814 1),Z5303,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1833,Z5691,Z1833,Z1833⟩,⟨Z2680,Z6502,Z2680,Z2680⟩,⟨(R u69 Z4100 69),(R Z7152 u101 101),(R u69 Z4100 69),(R u69 Z4100 69)⟩⟩,⟨⟨(R (R Z1124 u85 85) u94 94),Z5405,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨Z2046,(R Z5788 u127 127),Z2046,Z2046⟩,⟨(R Z2929 u116 116),(R Z6710 u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩,⟨(R u69 Z4408 69),(R (R Z7361 u28 28) u77 77),(R u69 Z4408 69),(R u69 Z4408 69)⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R u69 Z4732 69) u127 127),(R (R Z7643 u28 28) u85 85),(R u7 Z335 7)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5507 u127 127),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2306,(R Z6046 u70 70),Z2306,Z2306⟩,⟨Z3317,Z6858,Z3317,Z3317⟩⟩,⟨⟨Z603,Z5211,(R Z7782 u101 101),Z603⟩,⟨(R u1 Z1672 1),Z5613,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),Z6324,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3608,(R (R Z6993 u28 28) u70 70),Z3608,Z3608⟩⟩,⟨⟨(R u84 Z901 84),Z5321,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1868 u116 116),(R Z5707 u127 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 Z2803 126),(R (R Z6546 u28 28) u101 101),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R u69 Z4232 69),(R Z7221 u101 101),(R u69 Z4232 69),(R u69 Z4232 69)⟩⟩,⟨⟨Z1191,Z5426,Z1191,Z1191⟩,⟨(R u57 Z2089 57),Z5841,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),Z6745,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R u69 Z4468 69) u127 127),(R Z7417 u101 101),(R (R u69 Z4468 69) u127 127),(R (R u69 Z4468 69) u127 127)⟩⟩⟩,⟨⟨⟨Z440,Z4964,(R Z7668 u85 85),Z440⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5530,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2384 126),(R Z6092 u70 70),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3359,(R Z6890 u70 70),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5237,(R Z7818 u101 101),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1755,Z5644,Z1755,Z1755⟩,⟨(R Z2610 u116 116),Z6392,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3670,(R (R Z7029 u70 70) u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u84 Z1002 84),Z5355,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1931,Z5739,Z1931,Z1931⟩,⟨Z2831,Z6592,Z2831,Z2831⟩,⟨(R u69 Z4296 69),(R (R Z7295 u77 77) u85 85),(R u69 Z4296 69),(R u69 Z4296 69)⟩⟩,⟨⟨(R u57 Z1244 57),Z5446,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2177,(R Z5859 u127 127),Z2177,Z2177⟩,⟨(R u57 Z3029 57),(R (R Z6769 u28 28) u77 77),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R u69 Z4536 69),(R Z7491 u28 28),(R u69 Z4536 69),(R u69 Z4536 69)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R u69 Z4552 69) u127 127),(R Z7505 u85 85),(R u1 Z7 1)⟩,⟨(R u121 Z1265 121),Z5451,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2187,Z5864,Z2187,Z2187⟩,⟨(R u121 Z3048 121),(R Z6774 u77 77),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z458,Z4971,(R (R Z7677 u85 85) u101 101),Z458⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z5537,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨(R u126 Z2393 126),Z6112,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3382,(R Z6897 u70 70),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u94 94),Z5248,Z7826,(R (R (R Z702 u70 70) u77 77) u94 94)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5650,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2619,Z6416,Z2619,Z2619⟩,⟨Z3727,(R (R Z7058 u28 28) u77 77),Z3727,Z3727⟩⟩,⟨⟨(R u84 Z1013 84),Z5361,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z5746 u127 127),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2843,(R Z6608 u101 101),Z2843,Z2843⟩,⟨(R Z4309 u127 127),(R Z7306 u77 77),(R Z4309 u127 127),(R Z4309 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4641,(R (R Z7572 u85 85) u101 101),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1352,Z5469,Z1352,Z1352⟩,⟨Z2253,Z5976,Z2253,Z2253⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6812 u101 101),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z573 76),(R Z5011 u127 127),Z7731,(R u76 Z573 76)⟩,⟨Z1577,Z5575,Z1577,Z1577⟩,⟨Z2461,Z6216,Z2461,Z2461⟩,⟨Z3445,(R (R Z6934 u70 70) u85 85),Z3445,Z3445⟩⟩,⟨⟨Z774,Z5287,Z774,Z774⟩,⟨Z1822,Z5669,Z1822,Z1822⟩,⟨(R Z2663 u116 116),(R Z6468 u85 85),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R u69 Z3966 69),(R Z7122 u101 101),(R u69 Z3966 69),(R u69 Z3966 69)⟩⟩,⟨⟨(R Z1049 u5 5),Z5393,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u7 Z1995 7),Z5777,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z6668 u101 101) u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨(R u69 Z4372 69),(R (R Z7343 u28 28) u77 77),(R u69 Z4372 69),(R u69 Z4372 69)⟩⟩⟩,⟨⟨⟨Z267,(R u69 Z4696 69),(R (R Z7621 u101 101) u116 116),Z267⟩,⟨Z1389,Z5495,Z1389,Z1389⟩,⟨Z2279,Z6018,Z2279,Z2279⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z6842 u28 28) u101 101),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z589 76),Z5052,(R (R Z7766 u28 28) u116 116),(R u76 Z589 76)⟩,⟨Z1640,Z5593,Z1640,Z1640⟩,⟨Z2500,(R Z6284 u77 77),Z2500,Z2500⟩,⟨Z3517,(R (R Z6973 u70 70) u85 85),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z828 1),Z5308,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1838,Z5696,Z1838,Z1838⟩,⟨Z2735,Z6520,Z2735,Z2735⟩,⟨(R (R u69 Z4120 69) u127 127),(R Z7168 u116 116),(R (R u69 Z4120 69) u127 127),(R (R u69 Z4120 69) u127 127)⟩⟩,⟨⟨(R u7 Z1135 7),Z5413,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2056,Z5826,Z2056,Z2056⟩,⟨(R u57 Z2945 57),(R Z6717 u70 70),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R u69 Z4424 69),(R Z7367 u77 77),(R u69 Z4424 69),(R u69 Z4424 69)⟩⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4941,(R (R (R Z7650 u28 28) u85 85) u116 116),(R u7 Z340 7)⟩,⟨(R u84 Z1435 84),Z5514,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6058 u70 70),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3322,Z6864,Z3322,Z3322⟩⟩,⟨⟨(R Z620 u5 5),Z5219,Z7791,(R Z620 u5 5)⟩,⟨Z1712,Z5630,Z1712,Z1712⟩,⟨(R u121 Z2544 121),(R Z6342 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3642,(R Z7001 u70 70),Z3642,Z3642⟩⟩,⟨⟨Z917,(R Z5326 u127 127),Z917,Z917⟩,⟨Z1876,Z5714,Z1876,Z1876⟩,⟨(R u126 Z2813 126),(R (R Z6564 u28 28) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R u69 Z4248 69),(R Z7238 u28 28),(R u69 Z4248 69),(R u69 Z4248 69)⟩⟩,⟨⟨(R Z1205 u20 20),Z5431,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2115 121),Z5848,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),Z6753,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R u69 Z4492 69),(R Z7444 u28 28),(R u69 Z4492 69),(R u69 Z4492 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u69 Z4572 69),Z7513,(R u1 Z17 1)⟩,⟨Z1288,Z5456,Z1288,Z1288⟩,⟨(R u107 Z2222 107),(R Z5868 u127 127),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3071,(R Z6781 u85 85),Z3071,Z3071⟩⟩,⟨⟨(R Z462 u12 12),Z4983,(R Z7693 u28 28),(R Z462 u12 12)⟩,⟨Z1556,Z5548,Z1556,Z1556⟩,⟨Z2403,(R Z6162 u116 116),Z2403,Z2403⟩,⟨Z3388,(R (R Z6907 u28 28) u70 70),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z710 7),Z5260,(R Z7834 u101 101),(R u7 Z710 7)⟩,⟨Z1771,Z5655,Z1771,Z1771⟩,⟨Z2626,Z6432,Z2626,Z2626⟩,⟨Z3757,(R Z7067 u77 77),Z3757,Z3757⟩⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5366,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1972 u70 70) u101 101),(R Z5752 u127 127),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R (R Z2873 u87 87) u127 127),(R Z6622 u116 116),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,⟨(R u69 Z4324 69),(R (R Z7322 u28 28) u77 77),(R u69 Z4324 69),(R u69 Z4324 69)⟩⟩⟩,⟨⟨⟨Z141,(R u69 Z4656 69),Z7587,Z141⟩,⟨Z1360,Z5481,Z1360,Z1360⟩,⟨(R Z2263 u43 43),Z5988,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨(R u126 Z3198 126),(R (R Z6819 u28 28) u85 85),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z577 76),Z5031,(R Z7737 u28 28),(R u76 Z577 76)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5579,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6234 u77 77),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3470,(R (R Z6940 u70 70) u101 101),Z3470,Z3470⟩⟩,⟨⟨(R Z783 u12 12),Z5296,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1826,Z5683,Z1826,Z1826⟩,⟨Z2668,(R Z6484 u85 85),Z2668,Z2668⟩,⟨(R u69 Z4068 69),(R Z7133 u28 28),(R u69 Z4068 69),(R u69 Z4068 69)⟩⟩,⟨⟨Z1082,Z5397,Z1082,Z1082⟩,⟨Z2031,Z5781,Z2031,Z2031⟩,⟨Z2914,(R Z6684 u116 116),Z2914,Z2914⟩,⟨(R u69 Z4384 69),(R Z7352 u77 77),(R u69 Z4384 69),(R u69 Z4384 69)⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R u69 Z4708 69) u127 127),(R (R Z7633 u28 28) u85 85),(R Z271 u5 5)⟩,⟨Z1393,Z5500,Z1393,Z1393⟩,⟨(R u76 Z2283 76),Z6028,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3301 126),Z6849,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z593 76),Z5193,Z7771,(R u76 Z593 76)⟩,⟨(R Z1653 u94 94),Z5601,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2504,Z6300,Z2504,Z2504⟩,⟨Z3524,(R (R Z6978 u70 70) u85 85),Z3524,Z3524⟩⟩,⟨⟨Z871,(R Z5312 u127 127),Z871,Z871⟩,⟨Z1849,Z5700,Z1849,Z1849⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6528 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨(R u69 Z4200 69),(R Z7179 u77 77),(R u69 Z4200 69),(R u69 Z4200 69)⟩⟩,⟨⟨(R u7 Z1143 7),(R Z5417 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2073,(R Z5831 u127 127),Z2073,Z2073⟩,⟨(R u121 Z2949 121),(R Z6722 u70 70),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R u69 Z4444 69),(R (R Z7384 u77 77) u101 101),(R u69 Z4444 69),(R u69 Z4444 69)⟩⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4954,(R (R Z7654 u85 85) u101 101),(R u7 Z344 7)⟩,⟨(R u76 Z1439 76),Z5518,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2342 u101 101),(R Z6068 u70 70),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3327,Z6868,Z3327,Z3327⟩⟩,⟨⟨Z652,Z5223,Z7799,Z652⟩,⟨Z1723,Z5635,Z1723,Z1723⟩,⟨Z2576,Z6358,Z2576,Z2576⟩,⟨Z3649,(R Z7008 u70 70),Z3649,Z3649⟩⟩,⟨⟨Z943,Z5342,Z943,Z943⟩,⟨(R Z1893 u5 5),(R Z5731 u127 127),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2821,Z6572,Z2821,Z2821⟩,⟨(R u69 Z4264 69),(R (R Z7251 u28 28) u101 101),(R u69 Z4264 69),(R u69 Z4264 69)⟩⟩,⟨⟨(R u84 Z1221 84),Z5437,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2145,(R Z5852 u127 127),Z2145,Z2145⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6759,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4505,(R Z7449 u28 28),Z4505,Z4505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4585 u127 127),Z7531,(R u1 Z38 1)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5460,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2233 107),(R Z5872 u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6794 u85 85),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z485,Z4995,(R Z7699 u101 101),Z485⟩,⟨Z1562,Z5562,Z1562,Z1562⟩,⟨Z2415,Z6184,Z2415,Z2415⟩,⟨Z3422,(R (R Z6919 u70 70) u77 77),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z719 7),Z5269,(R Z7841 u101 101),(R u7 Z719 7)⟩,⟨(R Z1790 u43 43),Z5660,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2634 u179 179),(R Z6444 u116 116),(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨Z3824,(R Z7076 u101 101),Z3824,Z3824⟩⟩,⟨⟨Z1028,Z5374,Z1028,Z1028⟩,⟨(R Z1976 u70 70),(R Z5767 u127 127),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z6644,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,⟨(R u69 Z4344 69),(R Z7331 u77 77),(R u69 Z4344 69),(R u69 Z4344 69)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R u69 Z4668 69),Z7597,(R (R Z165 u12 12) u20 20)⟩,⟨Z1370,(R Z5487 u127 127),Z1370,Z1370⟩,⟨(R u107 Z2271 107),Z5996,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3204 126),(R (R Z6823 u85 85) u101 101),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z581 76),Z5044,(R Z7743 u28 28),(R u76 Z581 76)⟩,⟨Z1606,(R Z5583 u127 127),Z1606,Z1606⟩,⟨Z2485,(R (R Z6248 u77 77) u85 85),Z2485,Z2485⟩,⟨Z3489,(R (R Z6953 u70 70) u101 101),Z3489,Z3489⟩⟩,⟨⟨Z800,Z5300,Z800,Z800⟩,⟨Z1830,Z5688,Z1830,Z1830⟩,⟨Z2674,(R Z6494 u28 28),Z2674,Z2674⟩,⟨(R u69 Z4084 69),Z7141,(R u69 Z4084 69),(R u69 Z4084 69)⟩⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5401,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2041,(R Z5785 u127 127),Z2041,Z2041⟩,⟨(R Z2926 u116 116),(R Z6702 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩,⟨(R u69 Z4400 69),(R (R (R Z7356 u28 28) u77 77) u101 101),(R u69 Z4400 69),(R u69 Z4400 69)⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R u69 Z4720 69) u127 127),(R (R Z7637 u85 85) u101 101),(R u7 Z315 7)⟩,⟨(R u84 Z1425 84),Z5504,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u76 Z2287 76),(R (R Z6040 u70 70) u77 77),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3305 126),Z6855,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u76 Z597 76),Z5206,(R Z7776 u101 101),(R u76 Z597 76)⟩,⟨(R Z1658 u94 94),Z5610,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u57 Z2509 57),Z6316,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3548,(R Z6988 u70 70),Z3548,Z3548⟩⟩,⟨⟨Z884,Z5317,Z884,Z884⟩,⟨Z1862,(R Z5704 u127 127),Z1862,Z1862⟩,⟨(R (R Z2770 u85 85) u101 101),(R Z6538 u28 28),(R (R Z2770 u85 85) u101 101),(R (R Z2770 u85 85) u101 101)⟩,⟨(R u69 Z4216 69),(R (R Z7186 u77 77) u116 116),(R u69 Z4216 69),(R u69 Z4216 69)⟩⟩,⟨⟨(R u7 Z1149 7),Z5423,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5836 u127 127),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u121 Z2953 121),Z6735,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4457,(R Z7389 u77 77),Z4457,Z4457⟩⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4960,(R Z7659 u85 85),(R u1 Z398 1)⟩,⟨Z1461,Z5524,Z1461,Z1461⟩,⟨(R u126 Z2377 126),(R (R Z6080 u70 70) u101 101),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,(R Z6876 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z663,Z5231,Z7809,Z663⟩,⟨Z1749,Z5641,Z1749,Z1749⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6370,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z3665,(R (R Z7023 u70 70) u101 101),Z3665,Z3665⟩⟩,⟨⟨(R u84 Z998 84),Z5350,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1924,Z5736,Z1924,Z1924⟩,⟨Z2828,Z6584,Z2828,Z2828⟩,⟨(R u69 Z4284 69),(R Z7278 u101 101),(R u69 Z4284 69),(R u69 Z4284 69)⟩⟩,⟨⟨Z1235,(R Z5442 u127 127),Z1235,Z1235⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z5856 u127 127),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u57 Z3019 57),(R Z6766 u77 77),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R u69 Z4524 69),Z7460,(R u69 Z4524 69),(R u69 Z4524 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u69 Z4632 69),Z7538,(R u1 Z42 1)⟩,⟨Z1338,Z5465,Z1338,Z1338⟩,⟨(R u107 Z2239 107),(R Z5968 u77 77),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3120,(R Z6800 u101 101),Z3120,Z3120⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5001 u127 127),Z7717,(R (R Z515 u12 12) u43 43)⟩,⟨Z1566,Z5570,Z1566,Z1566⟩,⟨(R u107 Z2428 107),Z6200,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3428,(R (R Z6923 u70 70) u77 77),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z725 7),Z5274,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,Z5665,Z1818,Z1818⟩,⟨Z2659,(R (R Z6454 u28 28) u85 85),Z2659,Z2659⟩,⟨(R u69 Z3898 69),(R Z7101 u101 101),(R u69 Z3898 69),(R u69 Z3898 69)⟩⟩,⟨⟨Z1041,Z5379,Z1041,Z1041⟩,⟨(R u7 Z1987 7),Z5772,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2888,(R Z6656 u101 101),Z2888,Z2888⟩,⟨(R u69 Z4360 69),(R (R (R Z7337 u77 77) u85 85) u101 101),(R u69 Z4360 69),(R u69 Z4360 69)⟩⟩⟩,⟨⟨⟨Z263,(R u69 Z4680 69),Z7613,Z263⟩,⟨Z1378,Z5491,Z1378,Z1378⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z6006 u101 101),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3228,Z6830,Z3228,Z3228⟩⟩,⟨⟨(R u76 Z585 76),Z5048,(R (R (R Z7757 u28 28) u101 101) u116 116),(R u76 Z585 76)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5588,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2490,(R Z6262 u77 77),Z2490,Z2490⟩,⟨Z3501,(R (R Z6965 u70 70) u101 101),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z817 1),Z5304,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1834,(R Z5692 u127 127),Z1834,Z1834⟩,⟨Z2683,Z6506,Z2683,Z2683⟩,⟨(R u69 Z4104 69),(R Z7158 u101 101),(R u69 Z4104 69),(R u69 Z4104 69)⟩⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),(R Z5407 u127 127),(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,⟨Z2047,Z5819,Z2047,Z2047⟩,⟨(R Z2930 u116 116),(R Z6712 u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩,⟨(R u69 Z4412 69),(R Z7362 u77 77),(R u69 Z4412 69),(R u69 Z4412 69)⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4923,(R (R Z7645 u28 28) u85 85),(R u7 Z336 7)⟩,⟨(R u84 Z1429 84),(R Z5508 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2308,(R Z6048 u70 70),Z2308,Z2308⟩,⟨Z3318,Z6859,Z3318,Z3318⟩⟩,⟨⟨Z609,Z5212,(R (R Z7785 u101 101) u116 116),Z609⟩,⟨(R u1 Z1674 1),Z5614,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2524 57),(R Z6326 u101 101),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3609,(R (R (R Z6995 u28 28) u70 70) u101 101),Z3609,Z3609⟩⟩,⟨⟨(R u84 Z903 84),Z5322,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1869 u116 116),Z5710,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u126 Z2806 126),(R (R Z6548 u28 28) u101 101),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨(R u69 Z4236 69),(R Z7227 u85 85),(R u69 Z4236 69),(R u69 Z4236 69)⟩⟩,⟨⟨Z1197,Z5427,Z1197,Z1197⟩,⟨(R u57 Z2091 57),(R Z5842 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2957 121),(R Z6746 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R u69 Z4472 69),(R (R Z7424 u28 28) u85 85),(R u69 Z4472 69),(R u69 Z4472 69)⟩⟩⟩,⟨⟨⟨Z446,(R Z4965 u127 127),(R Z7672 u85 85),Z446⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5531 u127 127),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2386 126),(R (R Z6094 u70 70) u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3372,(R Z6892 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5243,(R Z7820 u101 101),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1759 u97 97),Z5645,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2611,(R Z6394 u116 116),Z2611,Z2611⟩,⟨Z3689,(R Z7037 u77 77),Z3689,Z3689⟩⟩,⟨⟨(R u84 Z1004 84),Z5356,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1937,Z5740,Z1937,Z1937⟩,⟨Z2836,(R Z6594 u116 116),Z2836,Z2836⟩,⟨(R u69 Z4300 69),(R (R Z7297 u28 28) u77 77),(R u69 Z4300 69),(R u69 Z4300 69)⟩⟩,⟨⟨(R u57 Z1245 57),Z5447,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2180,Z5860,Z2180,Z2180⟩,⟨(R u57 Z3031 57),(R Z6770 u77 77),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R u69 Z4540 69),Z7492,(R u69 Z4540 69),(R u69 Z4540 69)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36488 ok36488)
