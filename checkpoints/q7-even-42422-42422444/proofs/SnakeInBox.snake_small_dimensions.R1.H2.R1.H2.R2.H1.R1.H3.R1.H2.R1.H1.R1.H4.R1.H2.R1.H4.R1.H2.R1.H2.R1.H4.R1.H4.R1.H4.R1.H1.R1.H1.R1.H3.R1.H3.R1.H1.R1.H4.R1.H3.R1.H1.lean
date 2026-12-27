import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s35254 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293467) (lf 855775194571587622) (lf 57349)) (node (lf 123705863938193) (lf 102265050841116) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953575583) (lf 8855446081551400173658) (lf 12953575583) (lf 12953575583)) (node (lf 14967070935) (lf 6051225687487578062860) (lf 14967070935) (lf 14967070935))) (node (node (lf 614411) (lf 3195211) (lf 7453376422963449479230) (lf 614411)) (node (lf 1368201) (lf 117659287601196) (lf 1368201) (lf 1368201)) (node (lf 56630151012419) (lf 1103492970118201376) (lf 56630151012419) (lf 56630151012419)) (node (lf 135805726941383) (lf 8781343814799604269076) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1204243) (lf 819740903416971292) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 8634058111277509328950) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 5682227753418909384712) (lf 1695823) (lf 1695823)) (node (lf 62129856716849) (lf 720658409657204758) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85232590957989897410068490) (lf 622599) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1098979476296204436) (lf 126457259802696) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103367511405016791359471638) (lf 747672310840082440) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17249001663) (lf 909828290133966874) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 1597573) (lf 3195179) (lf 101166478983210) (lf 1597573)) (node (lf 11476983971) (lf 1116978477548535836) (lf 11476983971) (lf 11476983971)) (node (lf 106115691389105) (lf 1103489669972656136) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345490641) (lf 7453232280287582666764) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 774698310208405636) (lf 3162463) (lf 1071965570348023878) (lf 774698310208405636)) (node (lf 90067113590792198824411146) (lf 8486529189186280128556) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8486466157489772093574) (lf 1103512761596231716) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1925227) (lf 738671708655091732) (lf 1925227) (lf 1925227))) (node (node (lf 1946329107) (lf 963864887317676076) (lf 1946329107) (lf 1946329107)) (node (lf 11215908654132681342992) (lf 1080966172667117626) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972619) (lf 828743704423596040) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 7305703369191469744150) (lf 974947) (lf 974947))) (node (node (lf 15944730714125) (lf 15033491552) (lf 15944730714125) (lf 15944730714125)) (node (lf 7010591510958326464662) (lf 16107044940) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769431) (lf 7231979435594699227144) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105537) (lf 7453277327278972731424) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1409392645) (lf 3473717) (lf 101166881636400) (lf 1409392645)) (node (lf 11611185315) (lf 8855446047466539712540) (lf 11611185315) (lf 11611185315)) (node (lf 13356277955) (lf 1103489670241091596) (lf 13356277955) (lf 13356277955)) (node (lf 7181459523) (lf 1071957875780075532) (lf 7181459523) (lf 7181459523))) (node (node (lf 1302667) (lf 3391851) (lf 1302667) (lf 1302667)) (node (lf 8633913991695749628042) (lf 123157382692916) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 110514274869385) (lf 134701583630378) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726117) (lf 936849887495585812) (lf 15906726117) (lf 15906726117))) (node (node (lf 3691241495) (lf 12214919222) (lf 3691241495) (lf 3691241495)) (node (lf 132504104607889) (lf 9150666026733141884986) (lf 132504104607889) (lf 132504104607889)) (node (lf 101553901350691461298454544) (lf 7231799291609604079624) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2040053) (lf 7674737329858134196246) (lf 2040053) (lf 2040053))) (node (node (lf 2214846487) (lf 981902375839809622) (lf 2214846487) (lf 2214846487)) (node (lf 1531963) (lf 128657222615126) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 936823495189987336) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 828755800930730020) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 3473729) (lf 936857586492899398) (lf 1105927)) (node (lf 10847144907794593103878) (lf 7896044227642150830124) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11953832472922519257092) (lf 1103478675795738646) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906676933) (lf 6272568606372032331796) (lf 15906676933) (lf 15906676933))) (node (node (lf 3288473609) (lf 3252619) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693907620) (lf 109963377180726) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 129206509461699) (lf 134702925807678) (lf 129206509461699) (lf 129206509461699)) (node (lf 13503521126143398363182) (lf 6051225692985136201750) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5972959255) (lf 12886040640) (lf 5972959255) (lf 5972959255)) (node (lf 12550824099) (lf 136352327729216) (lf 12550824099) (lf 12550824099)) (node (lf 5839151171) (lf 6493974564656153624584) (lf 5839151171) (lf 5839151171)) (node (lf 16577781975) (lf 7453223280784909303834) (lf 16577781975) (lf 16577781975))) (node (node (lf 12819095703) (lf 1080990363466727526) (lf 12819095703) (lf 12819095703)) (node (lf 35738356244527) (lf 131956697071716) (lf 35738356244527) (lf 35738356244527)) (node (lf 52232909938767) (lf 7674512144379207122956) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162383) (lf 828755801064947750) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548869) (lf 3277089) (lf 7674737338654227218470) (lf 548869)) (node (lf 1008894837821505680) (lf 7896071240443822080028) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12819325103) (lf 8855491120846208843872) (lf 12819325103) (lf 12819325103)) (node (lf 14967038159) (lf 7010456379322219577356) (lf 14967038159) (lf 14967038159))) (node (node (lf 1663115) (lf 3178833) (lf 8191264200311683235902) (lf 1663115)) (node (lf 12416491657) (lf 126455380754476) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821732469624815622) (lf 1103512761327796256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892581) (lf 828750302298767380) (lf 1892581) (lf 1892581))) (node (node (lf 5570256915) (lf 10469212171) (lf 5570256915) (lf 5570256915)) (node (lf 12819226795) (lf 8634103147273783115830) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 7305541231908302716936) (lf 7449747535) (lf 7449747535)) (node (lf 16175194349) (lf 7453223278585886048278) (lf 16175194349) (lf 16175194349))) (node (node (lf 120407060603027) (lf 125353654517836) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437512784544503578646) (lf 8043744296414825070664) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 118211661586583) (lf 7674611221371986198536) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577847519) (lf 882790195266093082) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 1204363) (lf 3326251) (lf 8781505956480817807402) (lf 1204363)) (node (lf 1351717) (lf 125354795368476) (lf 1351717) (lf 1351717)) (node (lf 106115288670369) (lf 134699301928968) (lf 106115288670369) (lf 106115288670369)) (node (lf 140752589668560) (lf 828755799320117260) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 385041) (lf 3318163) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 100067638165556) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166964805) (lf 1103489671985922086) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630361895557480490) (lf 7674593213570546450452) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10182836931262867980292) (lf 819754097556504628) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106114751783085) (lf 123157785346106) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845519) (lf 7453151213295266594824) (lf 16040845519) (lf 16040845519)) (node (lf 1666396739890462770) (lf 8781442895090918227990) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214830101) (lf 15301959780) (lf 2214830101) (lf 2214830101)) (node (lf 9076653869361651826838) (lf 1026940568519524428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901719) (lf 7305793433487435923464) (lf 8120901719) (lf 8120901719)) (node (lf 17248952545) (lf 7453340377673756033056) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 882802289893998640) (lf 4630683653)) (node (lf 12148121765) (lf 6862999537914772619308) (lf 12148121765) (lf 12148121765)) (node (lf 13624729795) (lf 1103472078591655956) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 7453376395475658784780) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433735) (lf 3260783) (lf 1433735) (lf 1433735)) (node (lf 24741897609229) (lf 131953475846196) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399365) (lf 1103489672657010736) (lf 14027399365) (lf 14027399365)) (node (lf 15906676909) (lf 855765298966937620) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517546408279781031942) (lf 1035927978913873974) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959857203) (lf 981890277923455040) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353737) (lf 8191029983444245594120) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121147495) (lf 8191264178321450680342) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228112411) (lf 1080981567373705302) (lf 4228112411) (lf 4228112411)) (node (lf 1414162721943142426) (lf 125358956118106) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122060489179290) (lf 5534689831825006821388) (lf 122060489179290) (lf 122060489179290)) (node (lf 3383707) (lf 7010555471708161441828) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 3195205) (lf 936859785516154954) (lf 581639)) (node (lf 12282290339) (lf 105564659515436) (lf 12282290339) (lf 12282290339)) (node (lf 125357748953282) (lf 1103496267982045206) (lf 125357748953282) (lf 125357748953282)) (node (lf 61029808136231) (lf 7453160227091591118868) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5436219409) (lf 3449251) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (node (lf 1053955576127045770) (lf 134703328460868) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192090831) (lf 7010456384819777716246) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5972860937) (lf 1116998270033264704) (lf 5972860937) (lf 5972860937)) (node (lf 29140480991253) (lf 8634085138372831739968) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134467) (lf 7453205256490795139080) (lf 14430134467) (lf 14430134467)) (node (lf 206716307161176) (lf 828753601236353050) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1318945) (lf 1117024658312331376) (lf 1318945) (lf 1318945)) (node (lf 34638576148511) (lf 136354877866086) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913153249393488019486) (lf 5682272791614206427148) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3293455) (lf 828759099599880230) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548875) (lf 3309861) (lf 8191264187117543702566) (lf 548875)) (node (lf 1335331) (lf 7896107269240841109532) (lf 1335331) (lf 1335331)) (node (lf 7084410014100092207262) (lf 1103464381204840456) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332690018385) (lf 7010483400919983849484) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81000833945388945089052676) (lf 3293521) (lf 8781541999571487998020) (lf 81000833945388945089052676)) (node (lf 1515697) (lf 8043744281021662281772) (lf 1515697) (lf 1515697)) (node (lf 127008023060679) (lf 134702523777060) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175112393) (lf 7453205263087864905748) (lf 16175112393) (lf 16175112393))) (node (node (lf 14161191059) (lf 1008892087766876188) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 8043645209526441345082) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 8190984947447971807240) (lf 6375989319) (lf 6375989319)) (node (lf 16175194321) (lf 7453232285785140805654) (lf 16175194321) (lf 16175194321))) (node (node (lf 6862900449933387776138) (lf 136348770959436) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015777091735) (lf 9150639012831959007304) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 7453277314084833198088) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753999085790) (lf 8191264180520473935898) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 1597587) (lf 3211569) (lf 891806190613872682) (lf 1597587)) (node (lf 55528894341157) (lf 136349911810076) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231119008) (lf 1103464381473275916) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 140752589553824) (lf 828759097855049740) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 385055) (lf 3391845) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 105565196386356) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933166964745) (lf 134701315194918) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411962027) (lf 7453250299084138692628) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 85771907383428) (lf 981883684142137396) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953460909) (lf 131953878499386) (lf 12953460909) (lf 12953460909)) (node (lf 62127843434569) (lf 5682272789415183171592) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007219) (lf 1071957876451164182) (lf 2007219) (lf 2007219))) (node (node (lf 86322065875085) (lf 15704342539) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526455) (lf 1053965465221333068) (lf 12953526455) (lf 12953526455)) (node (lf 8120901705) (lf 7674737322161552801800) (lf 8120901705) (lf 8120901705)) (node (lf 3187075) (lf 7453376406470775062560) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3211583) (lf 8781587024572645507120) (lf 11074084997)) (node (lf 15369412773) (lf 819749695282135084) (lf 15369412773) (lf 15369412773)) (node (lf 15235375299) (lf 1103489670777962516) (lf 15235375299) (lf 15235375299)) (node (lf 15772442819) (lf 909804096448970764) (lf 15772442819) (lf 15772442819))) (node (node (lf 1695919) (lf 3375473) (lf 1695919) (lf 1695919)) (node (lf 97318390292645) (lf 8634058110177997701172) (lf 97318390292645) (lf 97318390292645)) (node (lf 936859236700815496) (lf 134702926594110) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129856929871) (lf 7674737328758622568468) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 963857191810515078) (lf 963872583899070522) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3691405331) (lf 1116998268757835840) (lf 3691405331) (lf 3691405331)) (node (lf 1080987069898670280) (lf 6272586614173472079880) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7986798647) (lf 6272613645666841002010) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375858207) (lf 1026940571136852058) (lf 6375858207) (lf 6375858207)) (node (lf 102816351084699) (lf 136354072559706) (lf 102816351084699) (lf 102816351084699)) (node (lf 745549) (lf 6124985642184786214924) (lf 745549) (lf 745549)) (node (lf 3293449) (lf 1071957877390688292) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1630343) (lf 3211591) (lf 114361558040656) (lf 1630343)) (node (lf 15503646887) (lf 7896107278036934131756) (lf 15503646887) (lf 15503646887)) (node (lf 125357547602052) (lf 1103472078994309146) (lf 125357547602052) (lf 125357547602052)) (node (lf 15504007367) (lf 6125012668180596998164) (lf 15504007367) (lf 15504007367))) (node (node (lf 14026940557) (lf 3187075) (lf 14026940557) (lf 14026940557)) (node (lf 7449485359) (lf 126456051843126) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921925) (lf 1103503967784779846) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194287) (lf 8781343815899115896854) (lf 16175194287) (lf 16175194287))) (node (node (lf 1261056276323024904) (lf 963880280480464968) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 169328347742228) (lf 9150666030031676768320) (lf 169328347742228) (lf 169328347742228)) (node (lf 981902380672499858) (lf 7305649318299359805448) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17249018041) (lf 828755800259641370) (lf 17249018041) (lf 17249018041))) (node (node (lf 6509830173) (lf 7895981168451274506268) (lf 6509830173) (lf 6509830173)) (node (lf 106115691405495) (lf 8412697199984778100822) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321435) (lf 6493929530858903093260) (lf 15101321435) (lf 15101321435)) (node (lf 3227927) (lf 882806693175001126) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 7674638261661448142890) (lf 1106053)) (node (lf 2886000675) (lf 1026906483658948636) (lf 2886000675) (lf 2886000675)) (node (lf 175926223028256) (lf 1103475376321282056) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510288929) (lf 7453223273088327909388) (lf 6510288929) (lf 6510288929))) (node (node (lf 95118293082253) (lf 3359063) (lf 7674755370644922777670) (lf 95118293082253)) (node (lf 1400875) (lf 9150548925446248644652) (lf 1400875) (lf 1400875)) (node (lf 127008023109831) (lf 1103492970386636836) (lf 127008023109831) (lf 127008023109831)) (node (lf 2040049) (lf 6272631656766815633428) (lf 2040049) (lf 2040049))) (node (node (lf 12013756563) (lf 1116978478823964700) (lf 12013756563) (lf 12013756563)) (node (lf 35737416605713) (lf 9150485882748046737466) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448519) (lf 5903624711100845686792) (lf 14027448519) (lf 14027448519)) (node (lf 17248952529) (lf 828755799991205910) (lf 17248952529) (lf 17248952529))) (node (node (lf 1286173) (lf 14362435670) (lf 1286173) (lf 1286173)) (node (lf 105015642841255) (lf 15033172044) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108003719927611542) (lf 891813890416492552) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 135255903944894) (lf 7453232291282698944544) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 872488965) (lf 3326257) (lf 8781559999676346351658) (lf 872488965)) (node (lf 10773348927599370608674) (lf 8412697168098940895260) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4765294659) (lf 1103475376589717516) (lf 4765294659) (lf 4765294659)) (node (lf 6778806339) (lf 891813890684928012) (lf 6778806339) (lf 6778806339))) (node (node (lf 1187975) (lf 3539301) (lf 1187975) (lf 1187975)) (node (lf 6862972516324592599178) (lf 12080218164) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933703852041) (lf 134702523826218) (lf 48933703852041) (lf 48933703852041)) (node (lf 1071986469458493610) (lf 7453277320681902964756) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 98966516703364) (lf 1116991672963498036) (lf 98966516703364) (lf 98966516703364)) (node (lf 132504104607917) (lf 9150566947541339553850) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192777) (lf 6272568599774962565128) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859795) (lf 7305793441184017317910) (lf 1859795) (lf 1859795))) (node (node (lf 86321998758028) (lf 16107266160) (lf 86321998758028) (lf 86321998758028)) (node (lf 136902151184565) (lf 119861129461846) (lf 136902151184565) (lf 136902151184565)) (node (lf 6107586587) (lf 7674755336560062316552) (lf 6107586587) (lf 6107586587)) (node (lf 3293443) (lf 8191264183819008819232) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 909834889216999492) (lf 13221601413)) (node (lf 1368103) (lf 8855256905078282829868) (lf 1368103) (lf 1368103)) (node (lf 55530236715075) (lf 1103512760522489876) (lf 55530236715075) (lf 55530236715075)) (node (lf 195719848542276) (lf 5682272796012252938260) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 2214731789) (lf 3482023) (lf 2214731789) (lf 2214731789)) (node (lf 97318390243469) (lf 8043618185729653817398) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291179273090748661770) (lf 134704134553680) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833871) (lf 8191264177221939052564) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214780949) (lf 1116994971498381370) (lf 2214780949) (lf 2214780949)) (node (lf 12148170899) (lf 125357211287616) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906933904) (lf 7674539163777948139528) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16712130743) (lf 720660608680460314) (lf 16712130743) (lf 16712130743))) (node (node (lf 14966595743) (lf 1117012563684425818) (lf 14966595743) (lf 14966595743)) (node (lf 102816283967642) (lf 131956428636256) (lf 102816283967642) (lf 102816283967642)) (node (lf 630813) (lf 7010429357724455305228) (lf 630813) (lf 630813)) (node (lf 3244301) (lf 7674737337554715590692) (lf 3244301) (lf 3244301)))) (node (node (node (lf 900799099506311300) (lf 3342663) (lf 1071978769453793374) (lf 900799099506311300)) (node (lf 1368229) (lf 981879282807177260) (lf 1368229) (lf 1368229)) (node (lf 56629748359235) (lf 1103473178908606496) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040911015) (lf 7231817312605183361044) (lf 16040911015) (lf 16040911015))) (node (node (lf 11879587985) (lf 109960223064075) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 8043744286519220420662) (lf 4228243495) (lf 4228243495)) (node (lf 42336231399437) (lf 134706147213400) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 828750302432985110) (lf 16040911055) (lf 16040911055))) (node (node (lf 85231410240267290920763402) (lf 1035937874518523976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1098979476296319140) (lf 117661166649416) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48934106488855) (lf 828753600028393480) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007277) (lf 8781415875692177211418) (lf 2007277) (lf 2007277))) (node (node (lf 106113677910173) (lf 100066027552796) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691372719) (lf 9150593984532266614870) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025162911) (lf 7674521151578461880332) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162395) (lf 101166210547750) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 90117) (lf 3326235) (lf 7305793449980110340134) (lf 90117)) (node (lf 123708011454621) (lf 9150422815860589019164) (lf 123708011454621) (lf 123708011454621)) (node (lf 105015911309487) (lf 9150593986731289870426) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245099679) (lf 6125012663782550487052) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1155211) (lf 3244363) (lf 891817185730150462) (lf 1155211)) (node (lf 12416589989) (lf 119858310889516) (lf 12416589989) (lf 12416589989)) (node (lf 56630687948871) (lf 1103496268653133856) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 6051252713483388846100) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812111379) (lf 837755301658050588) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 9150566945342316298294) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 6272523563778688778248) (lf 5436465227) (lf 5436465227)) (node (lf 202317723713616) (lf 8191075027137100775446) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 102815008792731) (lf 1105996) (lf 102815008792731) (lf 102815008792731)) (node (lf 1499191) (lf 128656283091016) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 7231889363602151653384) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17248936159) (lf 101165405241370) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 1204359) (lf 3244331) (lf 999900283755282474) (lf 1204359)) (node (lf 12013887651) (lf 117658213859356) (lf 12013887651) (lf 12013887651)) (node (lf 106115691389089) (lf 1103490769484300296) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025113761) (lf 7674593209172499939340) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 774704907479523466) (lf 3211615) (lf 936859779073704010) (lf 774704907479523466)) (node (lf 90068884478223274941366282) (lf 9150611975841031946284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486466157489704943750) (lf 1103475378334548006) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076604459) (lf 6272640663966070390804) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3556941843) (lf 981879286095626284) (lf 3556941843) (lf 3556941843)) (node (lf 11216124826914795126800) (lf 1116994970222952506) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040714443) (lf 7010429355525432049672) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 7453277321781414592534) (lf 974899) (lf 974899))) (node (node (lf 1946378261) (lf 15033171979) (lf 1946378261) (lf 1946378261)) (node (lf 9076653869361651925158) (lf 16643981388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288983) (lf 7305766411889671651336) (lf 6510288983) (lf 6510288983)) (node (lf 17249018097) (lf 792721501253402656) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483134469) (lf 3522869) (lf 1071957878195994672) (lf 2483134469)) (node (lf 12148056227) (lf 9150593952646429409308) (lf 12148056227) (lf 12148056227)) (node (lf 13624713411) (lf 1103496267310956556) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 7453340366678639755276) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433739) (lf 3441003) (lf 1433739) (lf 1433739)) (node (lf 1417261) (lf 125356405981236) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 1103503965905731626) (lf 14027399367) (lf 14027399367)) (node (lf 15906726061) (lf 101165002588180) (lf 15906726061) (lf 15906726061))) (node (node (lf 5838725143) (lf 12214255627) (lf 5838725143) (lf 5838725143)) (node (lf 8855301943827497320592) (lf 109964048269376) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709085573321) (lf 7305586267904576503816) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007269) (lf 891795195497594902) (lf 2007269) (lf 2007269))) (node (node (lf 4228128799) (lf 1008923973335646294) (lf 4228128799) (lf 4228128799)) (node (lf 34638576050203) (lf 131955757547606) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 8191291192222633558024) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 7010528450110397169700) (lf 3482023) (lf 3482023)))) (node (node (node (lf 73735) (lf 3522881) (lf 108863999901766) (lf 73735)) (node (lf 10847144912192639614982) (lf 8043618180232095678508) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11953940559313576148996) (lf 134702523662358) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369543845) (lf 828744804740546580) (lf 15369543845) (lf 15369543845))) (node (node (lf 5435957257) (lf 3375481) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907596) (lf 9150485880549023481910) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 129207314800843) (lf 1103512763341062206) (lf 129207314800843) (lf 129207314800843)) (node (lf 13503516619794991923246) (lf 6272586621870053474326) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5972877321) (lf 963875882433953856) (lf 5972877321) (lf 5972877321)) (node (lf 12550824083) (lf 8043744292016778559552) (lf 12550824083) (lf 12550824083)) (node (lf 5839151123) (lf 828750301493461000) (lf 5839151123) (lf 5839151123)) (node (lf 16577781943) (lf 738675007189975066) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966579351) (lf 1117019160485757030) (lf 14966579351) (lf 14966579351)) (node (lf 35738356211759) (lf 136354743648356) (lf 35738356211759) (lf 35738356211759)) (node (lf 105784551419033653416149022) (lf 666609716570521612) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211535) (lf 7453250308979743342630) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548871) (lf 3178789) (lf 891803991590617126) (lf 548871)) (node (lf 1008911880453079196) (lf 8265006121918684200988) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819325087) (lf 9150666047623862812768) (lf 12819325087) (lf 12819325087)) (node (lf 14967038111) (lf 7453178237092054122508) (lf 14967038111) (lf 14967038111))) (node (node (lf 1155085) (lf 3211601) (lf 936853182003937342) (lf 1155085)) (node (lf 1515685) (lf 128654404042796) (lf 1515685) (lf 1515685)) (node (lf 98531217821735768159698950) (lf 1103473179177041956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974503) (lf 7010483405318030360596) (lf 1974503) (lf 1974503))) (node (node (lf 10134659219) (lf 10470121500) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 9150666024534118629430) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 7453115184498247565320) (lf 5302214727) (lf 5302214727)) (node (lf 132507192107217) (lf 738672808166719510) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 120409073885339) (lf 128652189450316) (lf 120409073885339) (lf 120409073885339)) (node (lf 11437512780695877238806) (lf 8265105225299742343240) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804653068487) (lf 765686709349597192) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577847487) (lf 7453376403172240179226) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1335435) (lf 3391789) (lf 7305793452179133595690) (lf 1335435)) (node (lf 29140078338083) (lf 126454307012636) (lf 29140078338083) (lf 29140078338083)) (node (lf 141300197630113) (lf 1103503963624030216) (lf 141300197630113) (lf 141300197630113)) (node (lf 123709957996704) (lf 7453250294686092181516) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 647185) (lf 3342687) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 102266661453876) (lf 129204361732267) (lf 129204361732267)) (node (lf 40136939708425) (lf 1103490771497566246) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407546245291) (lf 747678907909849108) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 99516339626131) (lf 98965106819124) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 125356808634426) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 7674512142180183867400) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 891813891356016662) (lf 2023669) (lf 2023669))) (node (node (lf 1946329101) (lf 15436144742) (lf 1946329101) (lf 1946329101)) (node (lf 9076653868811560468630) (lf 1053962166686400588) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769417) (lf 7674728314962298044424) (lf 66526963769417) (lf 66526963769417)) (node (lf 17248952513) (lf 7305793446681575456800) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 891809489148756016) (lf 4630814725)) (node (lf 11611185285) (lf 98967589650476) (lf 11611185285) (lf 11611185285)) (node (lf 14161600707) (lf 1103473178103300116) (lf 14161600707) (lf 14161600707)) (node (lf 15772475619) (lf 891789697939456012) (lf 15772475619) (lf 15772475619))) (node (node (lf 1695879) (lf 3285391) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 136351522422836) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455598217) (lf 1103490772168654896) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080994218402152620) (lf 7674728321559367811092) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 118209782145171) (lf 1053942377691824182) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557187619) (lf 1008911876090331200) (lf 3557187619) (lf 3557187619)) (node (lf 123709085524113) (lf 5903651732698609958920) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147479) (lf 936831191771381782) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375596059) (lf 1117010364392734806) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276715) (lf 126458467762266) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410617757850) (lf 5682263784414951669772) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178761) (lf 792723700276658212) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122439) (lf 3227973) (lf 111063023157322) (lf 1122439)) (node (lf 15503515811) (lf 8633941012189639344172) (lf 15503515811) (lf 15503515811)) (node (lf 109964384813188) (lf 134700241453078) (lf 109964384813188) (lf 109964384813188)) (node (lf 13208400242012121219142) (lf 675621313871790100) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 9731940489) (lf 3473785) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 119858981978166) (lf 3288719403) (lf 3288719403)) (node (lf 1053962173398212746) (lf 1103503967650562116) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507192090799) (lf 7453178242589612261398) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5972959241) (lf 109960223096904) (lf 5972959241) (lf 5972959241)) (node (lf 169328347856932) (lf 8855446067257749012544) (lf 169328347856932) (lf 169328347856932)) (node (lf 14430134419) (lf 720650713075810312) (lf 14430134419) (lf 14430134419)) (node (lf 25233924214) (lf 7453232287984164061210) (lf 25233924214) (lf 25233924214))) (node (node (lf 2214846493) (lf 6862963500321660567580) (lf 2214846493) (lf 2214846493)) (node (lf 96111964126363120197550110) (lf 131957099724906) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913148743045081579550) (lf 6051207673089068548108) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326223) (lf 7453277330577507614758) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286739) (lf 3162407) (lf 936839987864404006) (lf 286739)) (node (lf 2617548835) (lf 9150485866255372320796) (lf 2617548835) (lf 2617548835)) (node (lf 1581121) (lf 1103469878763061256) (lf 1581121) (lf 1581121)) (node (lf 53332690018337) (lf 7453205258689818394636) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 81000834017446539126980612) (lf 3342673) (lf 909834882774548548) (lf 81000834017446539126980612)) (node (lf 1450121) (lf 8412679162496524402732) (lf 1450121) (lf 1450121)) (node (lf 118211393151171) (lf 1103486373316771876) (lf 118211393151171) (lf 118211393151171)) (node (lf 1974501) (lf 7674566191972782178324) (lf 1974501) (lf 1974501))) (node (node (lf 10403111059) (lf 1026906486276390940) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 900822185156345914) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 8781280757807751200776) (lf 7449731143) (lf 7449731143)) (node (lf 132507191877809) (lf 7674593214670058078230) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8043492070650799079562) (lf 14362001415) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 135802505339063) (lf 9150666034429723279432) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568553951430) (lf 792708307113869320) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753999085758) (lf 7453223284083444187168) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 1597603) (lf 3244337) (lf 7674755355251759988778) (lf 1597603)) (node (lf 55528357404677) (lf 8043744272225569259548) (lf 55528357404677) (lf 55528357404677)) (node (lf 1153027620231053472) (lf 1103469879031496716) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1859683) (lf 7453277316283856453644) (lf 1859683) (lf 1859683))) (node (node (lf 647215) (lf 3424613) (lf 647215) (lf 647215)) (node (lf 102816082649251) (lf 8486367063997741006900) (lf 102816082649251) (lf 102816082649251)) (node (lf 48933703852101) (lf 1103503965637296166) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411765419) (lf 765693306419363860) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 98966516703378) (lf 1026919680415924276) (lf 98966516703378) (lf 98966516703378)) (node (lf 11879686289) (lf 136351925076026) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395977) (lf 5903633718300100444168) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023651) (lf 7453340372176197894166) (lf 2023651) (lf 2023651))) (node (node (lf 88521223348365) (lf 15704612970) (lf 88521223348365) (lf 88521223348365)) (node (lf 136902151184567) (lf 1080987063388209228) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 891787498916200456) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 891800693055733792) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3244351) (lf 909831590682116158) (lf 13221568645)) (node (lf 125906229502117) (lf 100067101294636) (lf 125906229502117) (lf 125906229502117)) (node (lf 8338874188302428700867) (lf 1103496267847827476) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442787) (lf 8781559983183671934988) (lf 15772442787) (lf 15772442787))) (node (node (lf 7600842271574581133446) (lf 3408241) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390292621) (lf 9150639001836842729524) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 134703329247300) (lf 1663051) (lf 1663051)) (node (lf 62129856929839) (lf 891794095985967124) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 963870385950048390) (lf 981886982408585274) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12282405043) (lf 117660629778496) (lf 12282405043) (lf 12282405043)) (node (lf 1008921229322158224) (lf 6493947543058389352456) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986667575) (lf 6493974574551758274586) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805829787) (lf 1053962168632688730) (lf 10805829787) (lf 10805829787)) (node (lf 104466155454634) (lf 125359358771296) (lf 104466155454634) (lf 104466155454634)) (node (lf 745501) (lf 6272559594774731063308) (lf 745501) (lf 745501)) (node (lf 3326217) (lf 7453340379872779288612) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4899020805) (lf 3227975) (lf 1071971072872398928) (lf 4899020805)) (node (lf 8486322024707295297670) (lf 9150485875051465343020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125357748953220) (lf 1103473178505953306) (lf 125357748953220) (lf 125357748953220)) (node (lf 15504007335) (lf 6272586620770541846548) (lf 15504007335) (lf 15504007335))) (node (node (lf 10805715081) (lf 3219847) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 128655075131446) (lf 3154468903) (lf 3154468903)) (node (lf 5436448843) (lf 134703731114058) (lf 5436448843) (lf 5436448843)) (node (lf 16040943847) (lf 6051252714582900473878) (lf 16040943847) (lf 16040943847))) (node (node (lf 1269787) (lf 1008916274136809479) (lf 1269787) (lf 1269787)) (node (lf 101716973740181) (lf 13422395464) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 7453223270889304653832) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 7010528444612839030810) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 4362346513) (lf 8043555121041219354652) (lf 4362346513) (lf 4362346513)) (node (lf 106115691405487) (lf 8486484176279750525014) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195679) (lf 828744804203675660) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277079) (lf 891813892429758502) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 792726998811541546) (lf 1138821)) (node (lf 11476967587) (lf 1035913683047907356) (lf 11476967587) (lf 11476967587)) (node (lf 1441187619047604256) (lf 1103478674856214536) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510223393) (lf 738667310608580620) (lf 6510223393) (lf 6510223393))) (node (node (lf 95118293049477) (lf 3424599) (lf 936857580050448454) (lf 95118293049477)) (node (lf 58827831877675) (lf 9150566939844758159404) (lf 58827831877675) (lf 58827831877675)) (node (lf 7896134315035445444742) (lf 1103496268921569316) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974473) (lf 6493992585651732906004) (lf 1974473) (lf 1974473))) (node (node (lf 14161240211) (lf 900814492534374444) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446957) (lf 12482871354) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966989007) (lf 6051198663690790535176) (lf 14966989007) (lf 14966989007)) (node (lf 16174948529) (lf 7453250300183650320406) (lf 16174948529) (lf 16174948529))) (node (node (lf 18143888236565) (lf 14630469643) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015642841239) (lf 15301640268) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108007568553853078) (lf 909828288926007304) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105593) (lf 747685504979615776) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1409359877) (lf 3375413) (lf 936842186887659562) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 8634058096983858167836) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033730115) (lf 1103478675124649996) (lf 5033730115) (lf 5033730115)) (node (lf 6778806307) (lf 909828289194442764) (lf 6778806307) (lf 6778806307))) (node (node (lf 1302673) (lf 3359079) (lf 1302673) (lf 1302673)) (node (lf 8633859947400709554314) (lf 981883680853688372) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101460473106039095364) (lf 1103489672254357546) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1062978719843958954) (lf 7674638249566820237332) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1237015) (lf 100064618446902) (lf 1237015) (lf 1237015)) (node (lf 132503030833297) (lf 8412724206189379584058) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553310987325458780586000) (lf 6493929528659879837704) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 7453367393773962166294) (lf 1859763) (lf 1859763))) (node (node (lf 87971467526284) (lf 16644104312) (lf 87971467526284) (lf 87971467526284)) (node (lf 16711622837) (lf 123159664394326) (lf 16711622837) (lf 16711622837)) (node (lf 6107521051) (lf 909801897425715208) (lf 6107521051) (lf 6107521051)) (node (lf 3318163) (lf 936836689329520672) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 936856486981271620) (lf 11074183301)) (node (lf 56628540137507) (lf 9150404810258172526636) (lf 56628540137507) (lf 56628540137507)) (node (lf 55530505150531) (lf 1103469879702585366) (lf 55530505150531) (lf 55530505150531)) (node (lf 195719848542244) (lf 5903633724897170210836) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 3288473613) (lf 3539313) (lf 3288473613) (lf 3288473613)) (node (lf 130304007577741) (lf 105565330604086) (lf 130304007577741) (lf 130304007577741)) (node (lf 99740291233317385855918090) (lf 16443179096) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076833839) (lf 8781559987581718446100) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1543675913) (lf 900825487650652224) (lf 1543675913) (lf 1543675913)) (node (lf 12550856883) (lf 126456722931776) (lf 12550856883) (lf 12550856883)) (node (lf 1080987069898621072) (lf 693629115311538184) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2023655) (lf 8191075029336124031002) (lf 2023655) (lf 2023655))) (node (node (lf 10671579287) (lf 1035953267681312868) (lf 10671579287) (lf 10671579287)) (node (lf 855786745484361882) (lf 136354475212896) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1567305452923486236) (lf 7231790286609372577804) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3260685) (lf 891802892078989348) (lf 3260685) (lf 3260685)))) (node (node (node (lf 106507) (lf 3457353) (lf 7305793463174249873470) (lf 106507)) (node (lf 12416589991) (lf 1008900880974053420) (lf 12416589991) (lf 12416589991)) (node (lf 47834058006599) (lf 1103475377931894816) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 7305604288900155785236) (lf 16577781959) (lf 16577781959))) (node (node (lf 14027071633) (lf 117656804573195) (lf 14027071633) (lf 14027071633)) (node (lf 7449468967) (lf 8265105215404137693238) (lf 7449468967) (lf 7449468967)) (node (lf 5436448837) (lf 1103512765488545886) (lf 5436448837) (lf 5436448837)) (node (lf 16040911023) (lf 7231844335302459260950) (lf 16040911023) (lf 16040911023))) (node (node (lf 85232590831888008332066826) (lf 1053952273028038728) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1098979476296319124) (lf 119860189937736) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 47834326425623) (lf 7231871349203642138632) (lf 47834326425623) (lf 47834326425623)) (node (lf 17181868268) (lf 7453277323980437848090) (lf 17181868268) (lf 17181868268))) (node (node (lf 123705863954589) (lf 7896026204447548293148) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691372703) (lf 9150666042126304673878) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321423) (lf 675616915825278988) (lf 15101321423) (lf 15101321423)) (node (lf 3195163) (lf 999900283486847014) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 155653) (lf 3178785) (lf 882796792335859750) (lf 155653)) (node (lf 123708011454609) (lf 864776895462899740) (lf 123708011454609) (lf 123708011454609)) (node (lf 105015911309471) (lf 9150612001129799385178) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967070927) (lf 6272586616372495335436) (lf 14967070927) (lf 14967070927))) (node (node (lf 1269899) (lf 3260747) (lf 7674755366246876266558) (lf 1269899)) (node (lf 11879620745) (lf 123156845821996) (lf 11879620745) (lf 11879620745)) (node (lf 98530627489893313900199942) (lf 134700912541728) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 6125039689778361270292) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5570207763) (lf 10469212167) (lf 5570207763) (lf 5570207763)) (node (lf 16040468655) (lf 8855446061760190873654) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 6493884492663606050824) (lf 5436465223) (lf 5436465223)) (node (lf 202317723713584) (lf 6272631657866327261206) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 120407194837147) (lf 622603) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638307581975) (lf 131954818023496) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 7305676339897124077576) (lf 122609976631495) (lf 122609976631495)) (node (lf 17248936127) (lf 7453340374375221149722) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1335431) (lf 3260715) (lf 1071957877793341482) (lf 1335431)) (node (lf 15235113123) (lf 119857237147676) (lf 15235113123) (lf 15235113123)) (node (lf 106115691323553) (lf 1103492968507588616) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345490593) (lf 747674509863337996) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 774704907278172292) (lf 3244383) (lf 1071967769371279434) (lf 774704907278172292)) (node (lf 90068884532267570048622602) (lf 8634112148975479734316) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1646665) (lf 1103478676869480486) (lf 1646665) (lf 1646665)) (node (lf 1630363545429098570) (lf 828753600833699860) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 3557007381) (lf 1035922481355735084) (lf 3557007381) (lf 3557007381)) (node (lf 11216124835161333678096) (lf 117660227125306) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966972615) (lf 7231790284410349322248) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 7674638250666331865110) (lf 811059) (lf 811059))) (node (node (lf 1946378253) (lf 15033524320) (lf 1946378253) (lf 1946378253)) (node (lf 9076653869361651925142) (lf 981902372551442508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882121) (lf 7453340364479616499720) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249018081) (lf 909828290536620064) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 7453340386469849055280) (lf 4630618117)) (node (lf 15369281699) (lf 8855473069064303984668) (lf 15369281699) (lf 15369281699)) (node (lf 14161584323) (lf 134699570364428) (lf 14161584323) (lf 14161584323)) (node (lf 15772459235) (lf 7305793435686459179020) (lf 15772459235) (lf 15772459235))) (node (node (lf 1695883) (lf 3457387) (lf 1695883) (lf 1695883)) (node (lf 26941055131685) (lf 126455917625396) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614601) (lf 1103512761998884906) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175177957) (lf 1071957876316946452) (lf 16175177957) (lf 16175177957))) (node (node (lf 5838921751) (lf 12214951990) (lf 5838921751) (lf 5838921751)) (node (lf 1466419) (lf 9150485886046581620800) (lf 1466419) (lf 1466419)) (node (lf 132505178595529) (lf 7453160220494521352200) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007221) (lf 7674755344256643710998) (lf 2007221) (lf 2007221))) (node (node (lf 6375612447) (lf 1035945571099918422) (lf 6375612447) (lf 6375612447)) (node (lf 1414164371814629418) (lf 136353804124246) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122060489244874) (lf 999873890375893000) (lf 122060489244874) (lf 122060489244874)) (node (lf 3514795) (lf 7453250307880231714852) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 3547567) (lf 999907981276201030) (lf 188423)) (node (lf 10847144912193109417990) (lf 8633913990591875072044) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907571876035) (lf 1103489670912180246) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074083391570215076) (lf 7010438369321756573716) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3288604689) (lf 3408249) (lf 3288604689) (lf 3288604689)) (node (lf 1062944631225090188) (lf 12214435894) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 129207314768067) (lf 1103490773510832196) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090855) (lf 6493947550754970746902) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2214764553) (lf 981890277923356679) (lf 2214764553) (lf 2214764553)) (node (lf 6863008549520194945170) (lf 9150548936441364922432) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12470404365078690807826) (lf 7231844327605877866504) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577650871) (lf 6272640667264605274138) (lf 16577650871) (lf 16577650871))) (node (node (lf 14966841503) (lf 1117021359777448042) (lf 14966841503) (lf 14966841503)) (node (lf 35738356211743) (lf 128658296356966) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913153249393756520478) (lf 8191020978444014092300) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3244303) (lf 765703202024013862) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 7674755353052736733222) (lf 155659)) (node (lf 1008911880453079184) (lf 8412580074508629049372) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12819292335) (lf 1103458883646619656) (lf 12819292335) (lf 12819292335)) (node (lf 8265145767599913156766) (lf 693631314334793740) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 42334217805837) (lf 3244369) (lf 7674737355146901635140) (lf 42334217805837)) (node (lf 1351817) (lf 131952938975276) (lf 1351817) (lf 1351817)) (node (lf 118210990497987) (lf 1103475378200330276) (lf 118210990497987) (lf 118210990497987)) (node (lf 2040039) (lf 7231844334202947633172) (lf 2040039) (lf 2040039))) (node (node (lf 10403094675) (lf 963856091493089308) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 864793388137316410) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 7674476113383164837896) (lf 6375989323) (lf 6375989323)) (node (lf 132507192107185) (lf 6494001593950499291158) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 120409073901723) (lf 131950455947340) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107957911) (lf 9150548940839411433544) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976533143) (lf 7231916385199915925512) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577716415) (lf 7674755346455666966554) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 1597579) (lf 3522861) (lf 882798991359115306) (lf 1597579)) (node (lf 55528357404707) (lf 128653330300956) (lf 55528357404707) (lf 55528357404707)) (node (lf 869299194036617376) (lf 1103512759717183496) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140752589668512) (lf 7674611223571009454092) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 385035) (lf 3490145) (lf 385035) (lf 385035)) (node (lf 102815948431523) (lf 9150422829054728552500) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933703852103) (lf 1103492970520854566) (lf 48933703852103) (lf 48933703852103)) (node (lf 130307900137643) (lf 6494019607249497178132) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 99516339626117) (lf 12080701492) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953460911) (lf 126456320278586) (lf 12953460911) (lf 12953460911)) (node (lf 44535523156041) (lf 666607517547266056) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007267) (lf 909828289865531414) (lf 2007267) (lf 2007267))) (node (node (lf 88521223397525) (lf 15435874315) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115288719541) (lf 1080983764853276748) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288969) (lf 882780299661443080) (lf 6510288969) (lf 6510288969)) (node (lf 17248821441) (lf 7453367399271520305184) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9463472261) (lf 3440955) (lf 909823887658270768) (lf 9463472261)) (node (lf 15369347237) (lf 9150395803058917769260) (lf 15369347237) (lf 15369347237)) (node (lf 15235342531) (lf 1103478675661520916) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 8781541968785162420236) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433759) (lf 3309935) (lf 1433759) (lf 1433759)) (node (lf 1351106279510458404) (lf 8043744285419708792884) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13490495625) (lf 1103496269726875696) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 882786896731209748) (lf 1957999) (lf 1957999))) (node (node (lf 118209782210711) (lf 1116992772206690358) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959873587) (lf 1026926274868248640) (lf 3959873587) (lf 3959873587)) (node (lf 132505178546321) (lf 6051225685288554807304) (lf 132505178546321) (lf 132505178546321)) (node (lf 8121147447) (lf 1071939182068957206) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228112407) (lf 1117010364661170262) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276699) (lf 128657491050586) (lf 105015911276699) (lf 105015911276699)) (node (lf 999919527894007962) (lf 5903624713299868942348) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211529) (lf 909828290805055524) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1237127) (lf 3342661) (lf 999910180299456586) (lf 1237127)) (node (lf 12282355879) (lf 9150449846254446313516) (lf 12282355879) (lf 12282355879)) (node (lf 1026930679425286276) (lf 1103503964563554326) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13208400242012121219110) (lf 8781325800401094754324) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10805715085) (lf 3506553) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 123157516910646) (lf 3288719399) (lf 3288719399)) (node (lf 1053962173196812426) (lf 1103496271203270726) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194343) (lf 7674539171474529533974) (lf 16175194343) (lf 16175194343))) (node (node (lf 1261056276323024916) (lf 13422878792) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 169328347856916) (lf 8486529200181396406336) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698569923) (lf 6493992579054663139336) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161176) (lf 747682206444732442) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 4362346527) (lf 774704902915325980) (lf 4362346527) (lf 4362346527)) (node (lf 11732417495893935505438) (lf 136355146301546) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025195735) (lf 6124994649384040972300) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195157) (lf 7674638259462424887334) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548899) (lf 3211559) (lf 828759099868315690) (lf 548899)) (node (lf 2885984291) (lf 10469605404) (lf 2885984291) (lf 2885984291)) (node (lf 35738356162593) (lf 1103472077786349576) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 720652912099065868) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 81000834017453136398098442) (lf 3277139) (lf 936856480538820676) (lf 81000834017453136398098442)) (node (lf 1515657) (lf 8634040091381441675308) (lf 1515657) (lf 1515657)) (node (lf 127007486173379) (lf 1103489671851704356) (lf 127007486173379) (lf 127007486173379)) (node (lf 2040037) (lf 720657310145576980) (lf 2040037) (lf 2040037))) (node (node (lf 12013723795) (lf 1053928084040663068) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622125) (lf 109963645616186) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449862223) (lf 5534689829625983565832) (lf 7449862223) (lf 7449862223)) (node (lf 16175177937) (lf 747680007421476886) (lf 16175177937) (lf 16175177937))) (node (node (lf 8043618172539944263818) (lf 14362402902) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 101717107859607) (lf 14362001484) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917328870719638) (lf 8781442887394336833544) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140753998954686) (lf 738678305724858400) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 7158066364012550996100) (lf 3260721) (lf 909820589123387434) (lf 7158066364012550996100)) (node (lf 55528894275589) (lf 8855401011470265925660) (lf 55528894275589) (lf 55528894275589)) (node (lf 1153027619828400288) (lf 1103472078054785036) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6913040483) (lf 792710506137124876) (lf 6913040483) (lf 6913040483))) (node (node (lf 81605370723245044590002182) (lf 3457381) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167055019) (lf 9150449850652492824628) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535120437257) (lf 1103512761730449446) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071986469458690250) (lf 828759098391920660) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 98966046916740) (lf 1053941278180196404) (lf 98966046916740) (lf 98966046916740)) (node (lf 16174686381) (lf 8043744288718243676218) (lf 16174686381) (lf 16174686381)) (node (lf 62127843418185) (lf 6051207670890045292552) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023635) (lf 855766398478565398) (lf 2023635) (lf 2023635))) (node (node (lf 87971467575444) (lf 16107233392) (lf 87971467575444) (lf 87971467575444)) (node (lf 16711622839) (lf 1117015860944044108) (lf 16711622839) (lf 16711622839)) (node (lf 6376087635) (lf 8191246156226359771144) (lf 6376087635) (lf 6376087635)) (node (lf 3227907) (lf 7674755349754201849888) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3277119) (lf 104465953390654) (lf 10000375941)) (node (lf 125906229436549) (lf 8412535047308448284716) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 134700107235348) (lf 1613893) (lf 1613893)) (node (lf 8634112179769926238370) (lf 936825694213242892) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1187857) (lf 3441009) (lf 1187857) (lf 1187857)) (node (lf 130303739125925) (lf 837769591349788726) (lf 130303739125925) (lf 130303739125925)) (node (lf 58829979623499) (lf 134703463465030) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856897103) (lf 7674755343157132083220) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 963870386419851398) (lf 981886982677020730) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12550840499) (lf 119859653066816) (lf 12550840499) (lf 12550840499)) (node (lf 1080978823360086160) (lf 7231817306008113594376) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2040055) (lf 7305631313796454940698) (lf 2040055) (lf 2040055))) (node (node (lf 10805829783) (lf 1053962168901124186) (lf 10805829783) (lf 10805829783)) (node (lf 104466155454618) (lf 126458870415456) (lf 104466155454618) (lf 104466155454618)) (node (lf 794701) (lf 6493920523659648335884) (lf 794701) (lf 794701)) (node (lf 3178765) (lf 7305793448880598712356) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740205138888510980100) (lf 3260743) (lf 122058139484248) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 11543347244) (lf 11879637157) (lf 11879637157)) (node (lf 1630279) (lf 134702523695130) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 6493947549655459119124) (lf 16577847527) (lf 16577847527))) (node (node (lf 11879456905) (lf 3416479) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 131953610063926) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921869) (lf 134704133767248) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943823) (lf 6272613643467817746454) (lf 16040943823) (lf 16040943823))) (node (node (lf 50031738724379) (lf 1008916276754251848) (lf 50031738724379) (lf 50031738724379)) (node (lf 99517816152213) (lf 963880277192048712) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775721031) (lf 738665111585325064) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105589) (lf 7453250302382673575962) (lf 2105589) (lf 2105589))) (node (node (lf 6510092321) (lf 9150359765465805717532) (lf 6510092321) (lf 6510092321)) (node (lf 106115691405471) (lf 8634058128869695373398) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025162959) (lf 7305586270103599759372) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293463) (lf 909828290939273254) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 909828291207708714) (lf 1204357)) (node (lf 12013838499) (lf 1053928081825824796) (lf 12013838499) (lf 12013838499)) (node (lf 1441187619047604256) (lf 134702523547656) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332287299617) (lf 6272640659568023879692) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 6346382602072256233604) (lf 3178845) (lf 8191291226307494019142) (lf 6346382602072256233604)) (node (lf 58827831894059) (lf 8855446056262632734764) (lf 58827831894059) (lf 58827831894059)) (node (lf 8486430125394151096454) (lf 134701180977188) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2040009) (lf 7453223277486374420500) (lf 2040009) (lf 2040009))) (node (node (lf 7748434236364146507923) (lf 94567060308012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695672337) (lf 963872580610654266) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040730831) (lf 6124985639985762959368) (lf 16040730831) (lf 16040730831)) (node (lf 141303419117745) (lf 7674611229068567592982) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 18143888236557) (lf 14630871130) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015642742935) (lf 15435874380) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 936849886690279432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105585) (lf 7453250305681208459296) (lf 2105585) (lf 2105585)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 909828291610361904) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 8855419025868775440412) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5570601027) (lf 134702523580428) (lf 5570601027) (lf 5570601027)) (node (lf 7181492323) (lf 936849886958714892) (lf 7181492323) (lf 7181492323))) (node (node (lf 1433745) (lf 3408231) (lf 1433745) (lf 1433745)) (node (lf 8633913991695816810634) (lf 117659824472116) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912455614661) (lf 1103490771766001706) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071985919098699946) (lf 882806691967041556) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3691175955) (lf 100064886882358) (lf 3691175955) (lf 3691175955)) (node (lf 12953460881) (lf 8634085135074296856634) (lf 12953460881) (lf 12953460881)) (node (lf 101553901283135817486237712) (lf 828744803935240200) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1728691) (lf 882787996242837526) (lf 1728691) (lf 1728691))) (node (node (lf 1302559) (lf 16644137080) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 125358687682646) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 8191264170624869285896) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326211) (lf 828753601907441700) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 107764488273988) (lf 13221666949)) (node (lf 56628540203047) (lf 837764093791649836) (lf 56628540203047) (lf 56628540203047)) (node (lf 55530505183301) (lf 1103472078725873686) (lf 55530505183301) (lf 55530505183301)) (node (lf 195719848296484) (lf 6051207677487115059220) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 5435957261) (lf 3359091) (lf 5435957261) (lf 5435957261)) (node (lf 130303739076749) (lf 7896071254737473241142) (lf 130303739076749) (lf 130303739076749)) (node (lf 99740291233317385788735498) (lf 134705074077790) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110620845065368920025317422) (lf 936830092259754004) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5972877333) (lf 12885426183) (lf 5972877333) (lf 5972877333)) (node (lf 12282388643) (lf 128655746220096) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 8781343808202534502408) (lf 1728595) (lf 1728595)) (node (lf 2023639) (lf 6272631660065350516762) (lf 2023639) (lf 2023639))) (node (node (lf 12819095707) (lf 1117018061242564708) (lf 12819095707) (lf 12819095707)) (node (lf 1564735) (lf 126459138850916) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 7305577262904345001996) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 909817290588504100) (lf 3293453) (lf 3293453)))) (node (node (node (lf 221195) (lf 3490121) (lf 7453367415764194721854) (lf 221195)) (node (lf 1450151) (lf 1053936877918847020) (lf 1450151) (lf 1450151)) (node (lf 56630687899719) (lf 1103478676466827296) (lf 56630687899719) (lf 56630687899719)) (node (lf 15503777959) (lf 7453178241490100633620) (lf 15503777959) (lf 15503777959))) (node (node (lf 14027202705) (lf 810733703893778460) (lf 14027202705) (lf 14027202705)) (node (lf 7449600047) (lf 8486466144289054965814) (lf 7449600047) (lf 7449600047)) (node (lf 44535388872717) (lf 5460866824533992112136) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855513644349823500462) (lf 7305631311597431685142) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85232590957989897477251082) (lf 1080973870792310856) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9002839869819446395028) (lf 123158724870216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641372183) (lf 7305658325498614562824) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249001711) (lf 792718202718519322) (lf 17249001711) (lf 17249001711))) (node (node (lf 123708011454623) (lf 8855256896282189807644) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575607) (lf 8412724223781565628506) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 8781325796003048243212) (lf 15101321375) (lf 15101321375)) (node (lf 3244315) (lf 1071957877524906022) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 286725) (lf 3211553) (lf 7453376409769309945894) (lf 286725)) (node (lf 864779649745649808) (lf 105563585773596) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12819325111) (lf 9150639022727563657306) (lf 12819325111) (lf 12819325111)) (node (lf 14967070879) (lf 6493947545257412608012) (lf 14967070879) (lf 14967070879))) (node (node (lf 1400971) (lf 3342667) (lf 909831584239665214) (lf 1400971)) (node (lf 1450149) (lf 125355869110316) (lf 1450149) (lf 1450149)) (node (lf 98531217785703672605851654) (lf 1103503965234642976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175128805) (lf 6272613642368306118676) (lf 16175128805) (lf 16175128805))) (node (node (lf 1812127763) (lf 10470088732) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 9150593966940080570422) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 7231754255613330292744) (lf 6376005711) (lf 6376005711)) (node (lf 202317723467824) (lf 6493992586751244533782) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 102814874558611) (lf 1138764) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437512784544503578662) (lf 136352864600136) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122609976631447) (lf 7453250292487068925960) (lf 122609976631447) (lf 122609976631447)) (node (lf 17248805055) (lf 8191210137324945391642) (lf 17248805055) (lf 17248805055)))) (node (node (node (lf 1597575) (lf 3309867) (lf 7453340383171314171946) (lf 1597575)) (node (lf 8338730055520019054755) (lf 123155772080156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 141300197744801) (lf 1103496267042521096) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345375905) (lf 6494019602851450667020) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 253969) (lf 3277151) (lf 253969) (lf 253969)) (node (lf 90068884532267569981440010) (lf 8855473077860397006892) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120453701) (lf 134702523793446) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098538) (lf 7453232284685629177876) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3556941829) (lf 1116987274916986924) (lf 3556941829) (lf 3556941829)) (node (lf 11879702701) (lf 119859250413626) (lf 11879702701) (lf 11879702701)) (node (lf 16040714439) (lf 7305577260705321746440) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 792716003695263766) (lf 679987) (lf 679987))) (node (node (lf 18143888187405) (lf 15301927012) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076626847213796245654) (lf 1008923970718318668) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401673) (lf 855758701897170952) (lf 5973401673) (lf 5973401673)) (node (lf 17249018049) (lf 101165807894560) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 7305793455477668479024) (lf 2483200005)) (node (lf 125906229436579) (lf 9150638988642703196188) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235326147) (lf 1103469879568367636) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 882782498684698636) (lf 15369789635) (lf 15369789635))) (node (node (lf 1302663) (lf 3244399) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 128654940913716) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512009) (lf 134702523875376) (lf 13490512009) (lf 13490512009)) (node (lf 16175177901) (lf 7453340371076686266388) (lf 16175177901) (lf 16175177901))) (node (node (lf 47832447049751) (lf 1026920779927552054) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691421747) (lf 12885524544) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353743) (lf 675614716802023432) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023543) (lf 909809594007109654) (lf 2023543) (lf 2023543))) (node (node (lf 2080595991) (lf 1053959969609433174) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371814629402) (lf 123159932829786) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122060489244826) (lf 1071931485487562760) (lf 122060489244826) (lf 122060489244826)) (node (lf 3547567) (lf 765702102512386084) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3178821) (lf 1071965575314260038) (lf 319495)) (node (lf 88859811120685952352403462) (lf 9150422824656682041388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907571875973) (lf 1103490770423824406) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 7305586274501646270484) (lf 1892455) (lf 1892455))) (node (node (lf 5436088337) (lf 3424633) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693858444) (lf 1026920777310109750) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 981897982089117834) (lf 1103496271069052996) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194347) (lf 828747003898052630) (lf 16175194347) (lf 16175194347))) (node (node (lf 5972959253) (lf 1008911876090232843) (lf 5972959253) (lf 5972959253)) (node (lf 1482805) (lf 8412697187890150195264) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 7305631303900850290696) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 6494001596149522546714) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843104918) (lf 1117024658043895920) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638576148527) (lf 131956831289446) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913153249393756454942) (lf 8781316788803793485836) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260687) (lf 8781415882289246978086) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286731) (lf 3227941) (lf 909818390100131878) (lf 286731)) (node (lf 1008911880453062800) (lf 109961632350236) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12819292319) (lf 1103463281693196296) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 6272613637970259607564) (lf 1843297) (lf 1843297))) (node (node (lf 80999653353768227677749252) (lf 3260753) (lf 891820484265033796) (lf 80999653353768227677749252)) (node (lf 12416589961) (lf 136350985551916) (lf 12416589961) (lf 12416589961)) (node (lf 118211393167559) (lf 1103478676735262756) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892553) (lf 7305631310497920057364) (lf 1892553) (lf 1892553))) (node (node (lf 12013707411) (lf 981870490002604060) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 105565599039546) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 630578720528236552) (lf 7449731147) (lf 7449731147)) (node (lf 17248952559) (lf 828753600967917590) (lf 17248952559) (lf 17248952559))) (node (node (lf 120409073868947) (lf 136348502523980) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015777091751) (lf 9150593976835685220424) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068439) (lf 7305703361494888349704) (lf 135804653068439) (lf 135804653068439)) (node (lf 16040845503) (lf 909811793030365210) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 1335443) (lf 3178801) (lf 7453376411968333201450) (lf 1335443)) (node (lf 55528894275619) (lf 131951865233436) (lf 55528894275619) (lf 55528894275619)) (node (lf 1153027620231119024) (lf 1103463281961631756) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214564843680) (lf 765688908372852748) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 385031) (lf 3514795) (lf 385031) (lf 385031)) (node (lf 129204227498147) (lf 864790089602433076) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535120453641) (lf 1103496269055787046) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962059) (lf 7010528441314304147476) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 810733704834072708) (lf 12080734260) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132504104607919) (lf 128655343566906) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843434573) (lf 8781316786604770230280) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007251) (lf 101165136805910) (lf 2007251) (lf 2007251))) (node (node (lf 88521223397517) (lf 15436177510) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416639157) (lf 1117012562409111628) (lf 12416639157) (lf 12416639157)) (node (lf 8120967257) (lf 8781532959386884407304) (lf 8120967257) (lf 8120967257)) (node (lf 3162371) (lf 882793493800976416) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3473723) (lf 936845485422542896) (lf 10000343173)) (node (lf 12148056197) (lf 7379517379178834346028) (lf 12148056197) (lf 12148056197)) (node (lf 14161633475) (lf 134702523645972) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 7674755338759085572108) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695903) (lf 3342703) (lf 1695903) (lf 1695903)) (node (lf 1351106279510458380) (lf 8412679166894570913844) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027399305) (lf 134701986283568) (lf 14027399305) (lf 14027399305)) (node (lf 62129856929895) (lf 7453376399873705295892) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 819742003734659206) (lf 12483387450) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691405347) (lf 1035933474257207360) (lf 3691405347) (lf 3691405347)) (node (lf 132506252353681) (lf 6125012661583527231496) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986798679) (lf 6051252716781923729434) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375596055) (lf 1026940568519524359) (lf 6375596055) (lf 6375596055)) (node (lf 105015911211163) (lf 131956025983066) (lf 105015911211163) (lf 105015911211163)) (node (lf 794715) (lf 6051198665889813790732) (lf 794715) (lf 794715)) (node (lf 3227913) (lf 101166076330020) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1368199) (lf 3162439) (lf 1071967774337515594) (lf 1368199)) (node (lf 15503581351) (lf 109962706092076) (lf 15503581351) (lf 15503581351)) (node (lf 1026930679425286276) (lf 1103512760656707606) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13208400238163494748198) (lf 6051225691885624573972) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 11879456909) (lf 3539321) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 125356540198966) (lf 4228259887) (lf 4228259887)) (node (lf 8634058124478159274122) (lf 134703462678598) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 8191048005539336503318) (lf 16175194319) (lf 16175194319))) (node (node (lf 1261056275651919880) (lf 13422911560) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1387137825643986964) (lf 9150611986836148224064) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569875) (lf 7231862342004387381256) (lf 14698569875) (lf 14698569875)) (node (lf 25233924184) (lf 6494019610548032061466) (lf 25233924184) (lf 25233924184))) (node (node (lf 4362346525) (lf 94568469331996) (lf 4362346525) (lf 4362346525)) (node (lf 11732412989545260630046) (lf 136355548954736) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195727) (lf 6272568601973985820684) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277077) (lf 855785095410728998) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 7453277332776530870314) (lf 77978150488493595035746308)) (node (lf 3422855203) (lf 963856087936237596) (lf 3422855203) (lf 3422855203)) (node (lf 175926223028272) (lf 1103473177297993736) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510288977) (lf 7010501415318493364236) (lf 6510288977) (lf 6510288977))) (node (node (lf 81000834017453136196747268) (lf 3342675) (lf 1071964470836396100) (lf 81000834017453136196747268)) (node (lf 828759099600830600) (lf 8855401020266358947884) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 127008023044291) (lf 1103490771363348516) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876169) (lf 8781370836397368541204) (lf 1876169) (lf 1876169))) (node (node (lf 14161207443) (lf 1116978478555529244) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446959) (lf 8855337977568157040698) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027448523) (lf 5682263782215928414216) (lf 14027448523) (lf 14027448523)) (node (lf 132507057660081) (lf 6494019608349008805910) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8043618172539877081226) (lf 14362001419) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 135802102669463) (lf 14630469708) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951382) (lf 882806691161735176) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753462083774) (lf 828753601639006240) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 1089541) (lf 3309873) (lf 8191264189316566958122) (lf 1089541)) (node (lf 10773132750418740527108) (lf 9150548916650155622428) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1597507) (lf 1103473177566429196) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 882806691430170636) (lf 7181475939) (lf 7181475939))) (node (node (lf 1187979) (lf 3506533) (lf 1187979) (lf 1187979)) (node (lf 129205167022243) (lf 109963242962996) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933166948361) (lf 1103478677137915946) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071986469458690218) (lf 7010555462912068419604) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 810733704834072708) (lf 1116991672695062580) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106114751766673) (lf 8412697184591615311930) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192781) (lf 6124994647185017716744) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 8191210135125922136086) (lf 2023603) (lf 2023603))) (node (node (lf 87971467575436) (lf 16107044875) (lf 87971467575436) (lf 87971467575436)) (node (lf 12953526453) (lf 1117024657037197388) (lf 12953526453) (lf 12953526453)) (node (lf 6107586635) (lf 8781541966586139164680) (lf 6107586635) (lf 6107586635)) (node (lf 3260675) (lf 909815091565248544) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074117765) (lf 3309887) (lf 891820490707484740) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 8633895976193365557292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336097181763) (lf 1103503964429336596) (lf 42336097181763) (lf 42336097181763)) (node (lf 1876069) (lf 8781587004781436207116) (lf 1876069) (lf 1876069))) (node (node (lf 1140957193) (lf 3457393) (lf 1140957193) (lf 1140957193)) (node (lf 130303739125901) (lf 102266795671606) (lf 130303739125901) (lf 130303739125901)) (node (lf 99739700883462732043010058) (lf 134703731900490) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856897071) (lf 909808494495481876) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7896026205551422750854) (lf 1035930177937129530) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12148170915) (lf 123158187999296) (lf 12148170915) (lf 12148170915)) (node (lf 1080987069898670224) (lf 7453178234893030866952) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712130775) (lf 7453205266386399789082) (lf 16712130775) (lf 16712130775))) (node (node (lf 12819112095) (lf 1117012563415990362) (lf 12819112095) (lf 12819112095)) (node (lf 104466155389082) (lf 128657893703776) (lf 104466155389082) (lf 104466155389082)) (node (lf 794653) (lf 828743704692031500) (lf 794653) (lf 794653)) (node (lf 3195149) (lf 882795692824231972) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13490069641) (lf 3293511) (lf 130854232637528) (lf 13490069641)) (node (lf 12416508069) (lf 963864884029259820) (lf 12416508069) (lf 12416508069)) (node (lf 43435608825923) (lf 1103472079396962336) (lf 43435608825923) (lf 43435608825923)) (node (lf 16040911047) (lf 828747003763834900) (lf 16040911047) (lf 16040911047))) (node (node (lf 14026940553) (lf 3383707) (lf 14026940553) (lf 14026940553)) (node (lf 7449468971) (lf 136351656640566) (lf 7449468971) (lf 7449468971)) (node (lf 5167996997) (lf 134705073340504) (lf 5167996997) (lf 5167996997)) (node (lf 16040943791) (lf 6493974572352735019030) (lf 16040943791) (lf 16040943791))) (node (node (lf 50031738740763) (lf 1026930675263766600) (lf 50031738740763) (lf 50031738740763)) (node (lf 101716973625493) (lf 1117002666804346952) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775720983) (lf 6494001586253917896712) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105581) (lf 7674611231267590848538) (lf 2105581) (lf 2105581))) (node (node (lf 87046201075363972919820304) (lf 98966515908636) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953575611) (lf 8634085150467459645526) (lf 12953575611) (lf 12953575611)) (node (lf 15101321431) (lf 7453160222693544607756) (lf 15101321431) (lf 15101321431)) (node (lf 3490073) (lf 936849888703545382) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 936849888971980842) (lf 1335429)) (node (lf 15235063971) (lf 1080949679992700956) (lf 15235063971) (lf 15235063971)) (node (lf 175926222913568) (lf 1103486371437723656) (lf 175926222913568) (lf 175926222913568)) (node (lf 12986944728738332016672) (lf 828753600296828940) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 702640716170477700) (lf 3277149) (lf 999907975236354118) (lf 702640716170477700)) (node (lf 58827831861283) (lf 9150593961442522431532) (lf 58827831861283) (lf 58827831861283)) (node (lf 8486466154191170060422) (lf 1103503965503078436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664420122824) (lf 7674584206371291693076) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1220629) (lf 11543863340) (lf 1220629) (lf 1220629)) (node (lf 62126769446929) (lf 1008908577555447866) (lf 62126769446929) (lf 62126769446929)) (node (lf 13893198023) (lf 6272559592575707807752) (lf 13893198023) (lf 13893198023)) (node (lf 9445818464107209818288) (lf 765694405930991638) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2214830107) (lf 15033171975) (lf 2214830107) (lf 2214830107)) (node (lf 135802505322647) (lf 15704342604) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348809) (lf 101164197281800) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105569) (lf 765699903489130528) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 936849889374634032) (lf 4630585349)) (node (lf 10773348927599370608644) (lf 8412724189696705167388) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 5033746499) (lf 1103486371706159116) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 101164465717260) (lf 6913024067) (lf 6913024067))) (node (node (lf 1695889) (lf 3457383) (lf 1695889) (lf 1695889)) (node (lf 8633913990596238000266) (lf 119858847760436) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13490512069) (lf 1103492970789290026) (lf 13490512069) (lf 13490512069)) (node (lf 16175177963) (lf 909828289731313684) (lf 16175177963) (lf 16175177963))) (node (node (lf 5838659603) (lf 12214255623) (lf 5838659603) (lf 5838659603)) (node (lf 16174817457) (lf 8855446063959214129210) (lf 16174817457) (lf 16174817457)) (node (lf 101553901350691461298487312) (lf 7010438362724686807048) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1108019663920054450) (lf 7453376400973216923670) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 2214846491) (lf 981902375571374166) (lf 2214846491) (lf 2214846491)) (node (lf 1116998273120780468) (lf 126458199326806) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 122610245066955) (lf 8781559980984648679432) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 7453232293481722200100) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3440961) (lf 909835988728627270) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 102266124582956) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55530236715013) (lf 1103473178237517846) (lf 55530236715013) (lf 55530236715013)) (node (lf 15369789637) (lf 6124994653782087483412) (lf 15369789637) (lf 15369789637))) (node (node (lf 2214731785) (lf 3391859) (lf 2214731785) (lf 2214731785)) (node (lf 792728653582860428) (lf 9150449851752004452406) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120410416439491) (lf 134706147819630) (lf 120410416439491) (lf 120410416439491)) (node (lf 13503521126143666798638) (lf 1071938082557329428) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 2214780937) (lf 12886007872) (lf 2214780937) (lf 2214780937)) (node (lf 12282388627) (lf 131954281152576) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 6051252706886319079432) (lf 6107619411) (lf 6107619411)) (node (lf 2023607) (lf 6493992588950267789338) (lf 2023607) (lf 2023607))) (node (node (lf 14966579355) (lf 1053968765702455398) (lf 14966579355) (lf 14966579355)) (node (lf 35738356244535) (lf 128658162139236) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034767) (lf 7453151215494289850380) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326221) (lf 936838888352776228) (lf 3326221) (lf 3326221)))) (node (node (node (lf 352267) (lf 3162443) (lf 882809986475393086) (lf 352267)) (node (lf 1515687) (lf 1116987273641558060) (lf 1515687) (lf 1515687)) (node (lf 47834057990211) (lf 134702523744288) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407143526599) (lf 693635712381304852) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7674638256168252833928) (lf 810733704162213916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702699) (lf 8412697182392592056374) (lf 11879702699) (lf 11879702699)) (node (lf 5436448781) (lf 5534653800828964536328) (lf 5436448781) (lf 5436448781)) (node (lf 1974385) (lf 7453205264187376533526) (lf 1974385) (lf 1974385))) (node (node (lf 85232590957988797898440714) (lf 1117002667811340360) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1098977826827436180) (lf 125357748158536) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038939215151126) (lf 7453232278088559411208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249001695) (lf 8781442897289941483546) (lf 17249001695) (lf 17249001695))) (node (node (lf 106113677893777) (lf 7084387479601361141788) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575599) (lf 8634085152666482901082) (lf 12953575599) (lf 12953575599)) (node (lf 122610245099727) (lf 5903651734897633214476) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277083) (lf 7453340380972290916390) (lf 3277083) (lf 3277083)))))))
set_option maxRecDepth 524288 in
private def p35254 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c3f188310fba01d405a83230642023c0f784a50a021bfc2988eff1e8a477607d855490af22a442b485385f2019c0e491dd10a645028e7d1cf1035488617c81c90786450490fc3ef10a7205c4708852a43b3fd490dc3851e59221e42c88868ff323c43fc521980f6036c1658043011d46de00b91b71035485e0ea80d2a333466415350bf810e42fa265c053099548560338260a42703a428380b48fcf1f9c05a5211809a03ac8af520f833205e2906c0fd0a32034a905c0fd2413146c0695207806211c2902c32d01a51fbe46587ee8a7b1c0429e5203870a4502900c86f0f9547fe46d886510c6107a882c063220947f60cc8206a3f71bfc2aa51f9899215528fbc199013d47d605a88810fc5099613280b4a3e70bcc8a0488191e62202439c08705fe034a3f0c063016a1f8447887cb00ea001c8a2433b8676034a3f2c0b50fc21f9447888e10f9621cc8f9848489df022427751f3801201d28f3d1e709dd47c601c8092a3df464c4115105864a44148a051eb8a06018c21f91eaa3db018c8f5c4af090d47a68bf808ea3cf009c069514ba29602d23f5c7eb0169479605a87e111e21f2c03a51e382f2174c0c050d38c2a434a8f0c7e10169477e19f8432a28b451413051d9a3b202d246fc8f511be1ca28eec3c307d5476e8c98832a2cb015404f4265a2ca09928ecc7e710ab232c42a5151802e02d48a887b2a3af22a441351d3839201f48e9486b91c221aa8eac10b233921e642c8878a3a70fac0bc91d190ae473e4548800a2ff45fc05a51cd8fc602d28a9c3c3016a454c0bc50d3816a150486987e0a39746fc20f51c9a3261f62150c07f0541212e47a884aa38f232c41251c5912621643ef51c3811e470641388a90fb946fe473885e8f771eec44951bd958e46ee0928a2ca373209c00b91b791521ee2895c4c30aa92126895884891cf23a447351b58fd202d28d9c34906d9440e40f9103064146c610c9189a31245028d7c291074546b620b87c98f92212213ac275074546ae897836aa353080c21951a786920daa8d2c2910865468e31a90ba91af03b446b51a18a3a034a8cfc0eb22f5467603681e10722053a8cdc42301e6081a8ccc0b522a220828cbc8f1103d46564708816a32723843e7516780ca02d48b38148a32344bc3b5518f904245a419150f9809e43e2898d1310ed51f5e47987d6a27b44f419140a1810602828c6c0570139462e03f8067043245cc8c4c2a3230f20548c2c8f3104145968b28816a307080c21a40a181e202828c0c06722e513ae04484eaa2ff1f8447887d4a2fb036c1658322a2f7020c026809ca2c7022428b84ea8f7f21e43ddc0b50f7e1faa3d8c81310361ec43dd87cb10ee458a8bcc7e50169458e8b18074a2ef23844395175903622a443b5173843209828b8c2a322df0b0c050516d811e0c848b5c7d722d323cc41847f191c21fc28b3c7f122cb23843f248378f7620da8b1c009090d458602b915f8106028246bc0830366235a8aec8cb0ffd12f625e846ca2b7020c04f514da29a204a8acc8f11025455e47987fa90df23c44375155816a454e3fd915191e61f8a8a5d14b0fd106560428194a29f042c0a747f38fe6232c40c514d91e21f2a3f6c8f30fd9450e0439142a1d70224875514b84be45263dd881aa28f080c31748c191ea23028a2c81b016a1eec3f4514386120af20cbc085032d450610c825e832f044c0cb513f864244f605a882f11e21f8246bc05501391f0e3e188d6a27709448845139810a065a423c79d0dda1e4a3e3c7c7108d44de3a48768a247448c4245135869244ce3b6913186da44be472883d91ea20f2896c74522591f0647387c110be105a896c35306f50ece3ac87410f4e0ecc3b9485b843e00d23e4c7c910b544ae3e4885b083144a642d884591ee2112893c34706d944960a283888fef1d543c947c58f8a1fda891c8f711c544861018630913323dc44c511f87aa0f5c1b082ba907f23a441f432f86820cbc069511d8e121dea88dc02f0062195288cc22506160aea88bc7530b4605142bf511586120ae2889c31f03e6107a888c3070575156e230801710ce23c43d745518aa202fc2ad510f803a00c4235510d9c8e0b2c824411d8b1a161408e459b8892166a885c0890a3e112427751098e8a0edc1bc5107821604ba882c813220723c44175101817602fc306875d0b3143fe3d0877aa1fb02fc0678208a1f701c424e8761093543e603580f300f143de46587f2a1eb1274879c6710cf61cfa878c35506f143be06280cb0069087e10e821f0e7d43b6038851f093543ae29084eea1d303cc0ea8206a1cf14a406950e5822215c2871c7330e72165a870c51b21bf076430650dd81e6075410448a191e22282107c10b0261082e10780bb0415436e3a087550ee5436631190d78a36156286ac0f90685434e47888888b37022428f84e68b2b166c39a8594a1a3189c3bd50cf83b24336103820921971eb43bd50c98a3201c425e84410939132e03580f7099601e2863c519098a126a862c5690ad61cf43978379218709541238034a1831d342d7876ca17f0c2c15e50bd84420ae285dc76b0cb642e647288b191ea22c285bc5430a96034a85ac74b0b521db2859c11b032542c63a6876ca15f0c6c38350ad869a0f7c1e250ab84420c1c13942cd86360b32854c5350a722ed2853c47d0975) (ReplayFast.packedGroup 6 0x78c7c880e1016a45cc333900f082a3ee490985111f6a3ec48648fb71f5a00fc25b8074a01f07249114f9183920bbc9198d689f170bbc03f821907860a9c41088f30fc6208c47088170f9e1ed40e480670206478c0cd8d6901c200ec05a9173002e01d42808667086e11e4252849d1f61207e177807f04320f0c153882111e621440e492331d211fee03f82ef00da35fc7b58f9903920f0c20a81651d4e042c0a780bb103e23cc3fd8821054e3cec009920e903f21441f6481382d6403a1f4c17d04c248f410c81d505de01b40a78155003a00c4080810b23ee355c73e80e1007645c410c806700fe07447c8858d1f163e3c25880750f9623c4409881f22820fa415351719aae00ec070821901da01fc177808300da45c491fc21900ce01fc411882111c223cc3da87cf102e1f8c00b807522e602d423c84a50cce140424e8f8aa3ef03b404191f723c548f60be82611afe0754036814f02163a9c3ffc169201d05f60be87fea47701b40ea814ea47301f4080810b02f2068475c47ff852a40f20bec2610ffe05f42ef4a4985123f122efc295203905f6177807f043229240be85df1c163d5c163922d854620844798831100d177e10c82ef0bbe38ec7d2920381b60b1c0ce8f92a2f7040408591e322f606740cd8ddea2f7384c0d08e908bbf08642ef82c7058a0a2470c45df85de01fc1e182a7104223cc418882311c2203c4038e1301b63e4c0d085df009e3a427c9c07f07860a9c41388a90fba478c002808e900f0bbc91645df8332384c0d08e91021604bc1b383771f26010c11b417da406086403f806705de07241e182a71042209c47988a90fc6201c400917b23c605f4080829505de01b47d280e5082a07dc0a780b503c6177c836517b81d606648bd82c3052a2084479883105de3e94916c0e5082a0c82524c21900fe0bbc03680f303aa053c080811502160f6c9168a491c1639f406d82c7008247f61518821104e23cc45488310fba0c84047841323f9292610c807f05de0f0c8f182a70332208487488f31062292471d81a11d7d29262098289076e0b7c5249231858e0b1470c4a498642292406d81251bbd48b603681d5029e0074080802904320bbc04f819923c6480e14a8f80a3c701fc0e483c3245a05e204fc0f3013d1ffe1778fe31ed607241e187ff1f32470e20a80e507860bbc7fa807f05123efc10a82c522060a9a8b4d16910411ffe03f806d03aa053c014801d0202042c75387ff1c42036c1638041034245be8e182a48fff03cc04f87f581e601fc0cc81790ffe232c412916f0549098613087f5218d476616282891fa546267e9828920a5431e14a90528feb1fd47bd8feb202e3c8c03e81c907860be410c8385054e206e41088f310a20fba3fac2ef23b2401c8c48f751e3638ac03e81c9020e0e1423f87e99f8a0a2480e447f81b6019c03582130596010c12f881b102622a447887e90f721f743fa882f016a005c0498149064610dc23f852f0ae640bc8639032a313478c1c2821900fe019c17792031c160b1c8c45203870a086403f806705de0f0c918500785de3f8c7b58f111c4201fc0e483c300ca041c06d82c7054a208441388f311521f8c4188801016a05e40cc819d03423e6475380f321f20c84209820703b240449098511201a131480351d9a3b2480c78d92391f3a058481a523990ae06cc758815d2069480e17792031dd60e1410c807f00ce450440b88e110460a8c162922f9ec20a247c05203843201fc03382ef07860a9c41188e1102e480c8f1c2951e5947668ec8f6aa1c3188c87051d99e22041c0e48fe3078601fc1778857033205e43ff88cb104a0a9c10a8fbf05123fd242bc04d01d6456a130c2611b4a215c799518d810603b404f51658cc611b283ec08322dd215e0b1908688af01f4917426188ae09847f58fe31afe3dac788807f07860724083885723c53cee03f8083054e0a9410a82c3231a3efa42bc3c300fe0bbc3ff88cb104a0a94161885702be3e6242bc8d702b63a9a2f0c5e102921fd442b83ee8bc317848ec83ee84c3115c03382f920fa0e147758f231a8a3c6c03e81c90786086415388231042209c47088f311521f3c40b87e31062214440082610cce3cec7a491651dfe48ce20a83eca2cb072407681d922ca104c10391b180fa06640d98179020639a28b2c0e105f20c8416188d71cd23cfe0b48f469e77038405a92130a223d1479f90c91e7600fc03a84b71e8d41f617c806720fa355c7ba8eeb00fe08640af91411eae205c0ad88e11cfa208c46b82c3054541f617c806700fa48cc0418f1b1b0e057c7ce80ed02b63ac40d9916488af115c83e91b12471488e17783eca3630e149118eeaa0fb115c8d8845720fa48e66bf92379e2248d60b1900e894701c4251507d85f2019c03e907d24670f0c10c9231854e208c4708817228141f69158f1a88af3ffc8228f85204e36947998e4300ce0bb403e821901c2071c0838039058e0a8c8c588231042209c33388e111e622a43da87cf0fc620c43ee801700ea02d4191809308ae11dc298907d2102432484251b19ed63dec7058f7500ce0be403d82c7236148be0c0922da38e0a9a915cd872453058c81a52278dce48963ce8796a38f471c3ff5223839201f403382f9070a3c8c6a28f1b1bee03841e1821900720b1c15388231042209c47088f31152)) (q (ReplayFast.packedGroup 6 0x361c7dc881f07d301541f44481813e029405a88f71f1636942408fa890a30a9c8c288509f1708641768383216620548c282a707863e2a79dc765074523de10c82ed070603b447b90b3102a461415182c3058a45847e948f7870603b410c82ed216620548c282a705460f0c16182c522c23d8247ac103119d029604f80b507060294479d0451ef6405c3fac2f5078608642efc2a70753208c8ca825e87430e8439b83a8814b02942ef47e3a2ea121a052c09f05da02d41c18219216620548c282a705460b1486383c3245d027e05a83831ed63ffc7f18feb07860bd404f8e21058e036c1528823104a46148eb919310aa20c43ee90bd082610547cc8ff5014a35fc01c88bb011e066491a8f1103aa081c07d900d064614d403a40a59c42036c7f182c71ed6401c14490e91f7e066410a88f2813f3dac7ff81c91fc60bd41e18feb016a0e0c04f8d7f0fc63e6420a83eb02ca2144753918500aa0a9c15280130586474c0cc80a48fc73dac91a8f1103aa07241e187e30ffe06cc75347e381da0bd41038f3b0826209442a83ea813f020c7b58fff03923f8c17a83c31fd6470c0268f99013e1f8c75381030fe917860e885e08f9f0bac3e748f385ea3e4a478c07b22d923a6033914484cb019c13248e180e243d246ec04f0269236617691048f6301a43d848cf85ea478a466c0672441232e28a85ea918b01c490648bf8a0a47b245dc07b23e122ce179918a80eb018c03a417980fa05e212fc06704bd024e03d8092812f01ec04b42a380fe0a8a0bdc07d02f5060603e8180891301a4244448780d2121a047c07b011d136604084d8890b01a4242448b80d2122a131c06704c5099e0338266829301940a444d78102135a26dc08109b5024603d8090812b01ec04a42a780fe0a9a26ec08109b90a9603f82a482ff01f40bf489b91d2226a457c8e9116520ae47a882a8f6b23843da480f91c2203a43fc8f123c11ebe47887ae90cb23c443f486390ca218a421c865108520b6432882c915b22bc456487d915e21f245ac8d9118922ae46c88be90f7236443d48a991b222d2394c8f70e51216647b88ba8acb21642b248a790b2233a44fc8591155224e42c889290db2164436489d91522332408c8a91021225646588948f7b232c3de48979196229a404c8cb10111ece47987b290d323cc434480d91e62032394c8dd0e51176e44e85da912b227c2ed4565912e15923dec8950ac9005e3de80168f731ee400b47b78f6e005a3dac7b5002d1ece3d980168f5f1ebc00b50bd8786072417a83eaa167019c8f950ab86ee016c0975035837e40d2840c1d723353ed604391189f23021c8884f85810e4452724c0fb21b1139e04484e6814b020c052437d8e8a0df21bfc74506fd13a604484e889db0224276427380de09ca160c08705810ae604382b88577021c15d42bd810e0af2719c08721790afe04382be893b01c424e414f80da053a0aac06d02a9055e036815680f301ac03c409d81060272051c0830145054e036815282a301b40a846658e8619921bdc74506f50e063a2838086f31d141bc47738e821dca413c0852165064e0428192832302140c8449f80e2127a250c0710941126e038849a90431d148784817889243b2400c06f21551f8e02683e983664632130c79f0ef5048618891a0816b09840908fff208a3e1481382ed00fa08641f48fa901ca02d472182c7033a0a8c41388a90fba023c01c80432312369205ac3e91f5202d42408da48f9f440c151448182d6421a05ac3e9016a3b1c7d48167210d02d6026806d01d601e48228fa901ca3e140df9027043201f417680670216053c0f19089016a1f8c47988210546476482940b5816a484c2889085098a42021f4d20f1d8e431c6d2817d82d2421a090c26102fa0fa40908f7b1b223fac80b8e3300fa072417c83c304320a9c41388a9100248e491d917082430bbc09084811ed6382c7ba8f5700f60b1c10c922c890312043e78fb91b0d1f3e03381c900fa0bbc03683c3043245ec153814f1046208441380bb019e238447988a90f9e1f8c41887dd1c92038405a8fb5102e3e427dac0e100ce01f47c88039058e067403a91f10646129429686ff0aaa3ed27c8ce1302d63942724c2ef1ad2480c6854817858e3e4a240c07d05de3f8c6bf8f991c420f0c070819d00720b1c8b7412182423e446c34121a41e0754177806d00fe120473e8f6b1aae382c01d80670432038416382a31046208441388e111e622a440b88310fba4504190808f02420f940a78031247d120690781d505de01b40e483c32446053c177807f07860864153882111e61f8c41188e1102e1f3c3da8067039200c408091e32466038405a91730a02199c91e81a10076005c03a8481094a1274724523d8cce14046ef8039002e01d424084a5093a3b3a919cd290342342a911c07f1c423a9c163810303420a948e38178a41f07548a7c06d229d0fa60be826107d23dec6c88feb202e0be410c900f22e33e840b5904ca06b01f4081819b02f1403e03681d5029e007408091f687d305f413083e91b0e3e447dccfad1f393ec632880349f5b05ac81a4f9183aa01b40a7810b103f3ac43fdc16920690fa60be826107d21fec40f8f8b9aae3d5c0b58f8e903f0864033807f05de01b40e483c3054e208c41088e111e61f3c40b87e310a23e2c40f810b029e) (q (ReplayFast.packedGroup 6 0x36ea8f6c2951a16351402091d51a51420610c82ed1f420a546854fa181ca06747abc2c721b13bfe05a82ed1c26027c7d08f751c163d5c10c82c701b6075c151882323ae464c3ee90811aae00e403a88bb223214d477f80fb1f19420614490811ec206648744fa1813e18fc14a8d8724523c6c8ea881e816b3dac05a8fe29c27027c14a8e131b2247b48f78fa0a3fb146424d51f186d620f442e8416a3df05940af8eb923aa3c8a8f6cf4707d23c8c0ad8eb8a3c714642a947198e321c543bd4e13852a027c7098d8723c63ac48ea8f1b07d2057c7ce51e3a3c605947ce51e39e8e056c78d4f47884603b40eb8ed7a00e083216ec2dd0ef5384e76b80f1052a027c8f691ef1dae03c470991ec9daf478c0768295013e47c48f791e301da47c4709c09f1c263b5c8ea816b02be3d1a8f9c03308d947c631f8f56a3c70a5404f91ed23c647be6ab81651cfa47540af8eeaa3c747b48f1809f1c2606fc072821900ce3b5c8ea815f1e8a47bc1458f08a3df0bac03f82c5007a0a8c88c8823230a464c8e6853100e93b5e0b2816b1dad47b614a809f0c7e355c7ab81d7084608341f48e7d200e056c77551e3816a3daa8f0c02f04ad41f609582430069405e0268079099e013431f80e5037e02d410c806705d601fc83e806b010618fc04f901723a7059c835518d8f0e1dea709c09f0c7e384c8ea82951a8a45060b08dbaa0fb46d48eb907ca02f140476a85070a123b6476d81e5202d3a468a084109c270a5469481671b751f3e0d982068c7f02d410c82eb0c7e03843e78e911c260b1c01c82a323ae1f748f04e918f9e18fc05a809f1d2202f407d80e104320bac8c690691c760b1c01c82a32232208c8eb91930fba01d429a88baa31b474c0eb80e105d6108c8ea91c30faa4634163803923c322ec2ec808ea3a7086417591e11c760b1c8e99197054547860eb821905d6108c8e191d323b3377c0b48e50a3a71f2c3ea80e1058e00e445d808f223201d40d085351da9470e10c9159232e466e12f82a707060f042084e918f9e18fc05a809f1d22075c10c8eff1c76463e8ea918d9bee462e0b18e50a31316244704e91816a086431f809f03ae3bfc3e78e911c753bfe07082eb00fe0b1c01c91fc9d23075c21181b9040d1f3e3e78fa50f9e027c31f91891d22475477f81631f6d46260b48fb6a2e305e48e382a68f9f18fc07080b5043201fc04f81d701da45c48bd88d703660b0c10384130f9d45ee75f816920d545d610f8256a2e701d48a690b2a2e303b40eb8423041a081c0d9916fa00e445688a8f3f82b63cfa8b6d19300e9445673481631dad44462938441093941f683e82a29f271d143a083be9ae71ca441d463f8c7e35cc06d8d0b052a38ea6b9c2eb2222342c1638f931ae5444614a828d05d648c471d8f931f9918fe888809f0c7e03a488a8db907d234a46cd80ed03ae108c10686230c4e36ec0ae8d45072246740aa811507b24586208875d22830c443c8511581da013403c80e9052a450231fc09f016a0f7488a83e91a52040c31f8d73a2c235ca803c391200d45861458d9a8c7f086403382eb00fe0b1481b804711660a8c411880f232a1ed411d823704be18fc1a387510832217445888df087a196288ac09f016a0a3488a51459d7e3cb40ae906aa22b03b4026807903ae0a5426384cd222a0b147e6511581da086403382eb00fe0a8c3e788230826081c0d98ebf1f9a417c82c8103008e44526dfc6df1b7d45062679068a22344446b4511985d6463c151511588721ed2888c2951f494416444853aa20703b48af50f7805e04541bd8256a02f0c440694f118782104c20840b5a02e3e6404f80b51afe3fd40b28ea723aa057c78850f5888211ba878c0f10aa943b636182e2a1d3010c10a90d9811e4704151503780fe0b1410a87cea02f405c81b8ff4a18f03ec10450379c4240dc1458fbea15747bc03a503781b60b1c1758f938086085415191d70fba3e4a80bd017013e40dc7fa5045888e111439f5039839621fa81bc39107d23c44753829502b635fa80bd0171fe940be3cd90daa02f02d46bf809f202e0fa47535017884603b40eb820d02b63c44803d19d02aa04541ec8feb88220c447d6c79f0eba17dc3c84a49908a20ea05ac2951fe902964078822813f02d404f80a51ef6405c822821905ea23c61e1847f8706177a1d4c1a111e90296052809f08fe0ea4813901d1f3a23c47d68d8691e338ac7ce84151eea067452487fb85da1fa606d8043059623c223fc0b5013e0ea47ba80a51c5611fc81383830fd2361c3fd901c9f5303ec2a948199e7605423fdc03901b6072403e82ed00ce1fec40a91490fae1f448da80750a0212947d48fc510320244296903301f6154c2aa8623206e145438890389f5300e406d88150fae0b2c7c9c1a5011d1fee176838304be084c7e287fb1d62042c7c5c37711ef016c09a48198332068447b8eb08fd31fa406d82ed0086084c165825f102a45643eb882f011e0c840cc841321d111fe81383a11e360e0c03e81c9020e11fc915447b80ce097c40c914921ee1f448da81490a0215cc03a87b9094a11ec21b849b205d11fe176828908fe3f1247bc10b21550ea604f821905da029405a83830752382c16388f385461206411919521650ea610c82ed07520a9c15183c3058e390a052c09f016a0e0c47980a50902) (ReplayFast.packedGroup 6 0x206e40d82a690a3041c0b1908690270bcc10c842510a10e4e04f844d24c20ea407c8813084a075c106879f072611dc796810b1b36054223bc16320d50e4e1d480f9084a075c10381b303320c0c17991d51d3a071c8cd83a903ae109418182f301f2081c10681990366475474e81c70432041c8b883c108220e4c3cf8163119e1e44280838300ce01fc8c791c3216600e475887d50f9645243dc82c3012201d421b84770686129429690990dda1272467c78f21461424852481381f239a440988cf037a07540ec8ebf20a5233e103819920a6086403381c92332233c080810720d23e64796850702a21634836481385e60864033807f102606f40ea81d91d7e42148448507236a475c15182c311ae390c14182c91fa53afe179821900ce0f0c8cc82a7104646547ff8f48902703e41798207033206cc40982f304320f0c46782a7020e208c8ca925d1d3b37dc75c82831e1139a6179821910a310a4428905287d70b6484043a981f20ea480881d507d6109482f43eb875240440ea90351d7e03e4179821900ce414c1e181c923320a9c280882522ba0fac76d900d1d390fae10c83eb1d390ea675f80f908520ea40eb916f04190ea621480f905e608640338e69040e3b3c0cc808305060ea2734c1bd03aa076479f82f30432019c03f8ec71cd23dac76c45e1820e1782767cedb01f2081c10688c50332188c85e8ec71db23b3c0e4851123313b6e07c80cd060a081c10681990c463b6c85ec10302d2421e46790869db73b1c76d8ed9039214548cc4ebf81f20a4475f842503ae417e103820d037240441818083248e14042fd92330606466a808d0351e593afe148821920a63a74148905301f20fac75f80cd20213afe148905307d6086407c8207033248a21f5c21905e60f0c153882510aa072420983eb0706486c75f81d5029e040c00e91f6a06b056c75f48138506204a808c2f30432019c1e181c923320a9c2808823104a46548ae8fff201a07540ec8f499e8a141c7a4500d8106081c069806d23613ffe1c290b282fb05f476348f59ad206fc694925902b240d447a4fdd9d7e474c7d24e519ca23ae47ee4f99a0a641a482f850523313dae1e18107070a17862f084569d4f133c87c4e218ebe1e42428c3c310a242f26cdc5f70c5136469168d9a9aff0a3c6ab43a98752204e7218eb91fa50ea646783a902063ae46ef47ff9b720a3c834444d9b2235fc3ff88131f31112e226844b0e7d1ffe6c88d7f195a027c7b580e301ae403471087ff1d4e235c0d982db21a210ac1054f6b9ed63fd27dfc87909093dae04f8d911afe1ffc75380631ed63efc7109011033247bc7ff91d5246d47be17a8eb923dd404607c8e19246d3efe21480f9195a235c0d980ab05b60b64867820704163ffc8688fbf202206f480682150a0e46628a9c07f05ea454a8ccc07f05ea0f0c8cc514da29a4852932c8970bd1498e90e9052a01f10a41058f9321a136fe1488fa4918f4114235442b88561dea23fc219078611fc80747cf8a321272055c1d70f9d02a605580a901aa208c46382a305860d0c37f87131b7d498604f82930522366a92fc2931b3549768598383241d12061c18480a4b70a3c47acda511ea34a292ccd29033635a292bc6ef0f21495603880d29f3b06640ce8f9d01f23862929c35306f14946147901ca49f1494251524d8cd212bc3d89180a49712fc24e4e538a12394a924c50710fd491e03681e101a5491602a915ea483188c106523f8eba1e7c2fb87949d3b48fc71d4e1983aa49021d4ce1907523a72921c1e3029d49062148206a47f0ea475f523d8dea1e4281acd451b36475491e8d290782040c8b84ed783c210848ea923d1a520f04153882522ba40d476b8d68a47b078418184210722104291cc6bf246b1b9c35c519b85e6086403f806722f246d48ca91d7233548ce0e5906ca45f48bc6ab523188523e02917c28f1f0148b6149809e9f4346547d05229919e040c75f52238662467a90bc06d242d3cce0e481c71e651c7638e87170ef5488607c85530aaa1c5c86852138b66060285ec413085242f41c1920f243948363d08792a407079420851ef85063efa88cc3c3039205e2874c6c705c936466c88ff4a1cf0fd406950d986060794905463f83ca18fa052c2150546029411d5081826204e40878378a0df187429d503d8872121280bc6e901a53646147809f9b22027c81e412183c201b40904fa1870642ca04fcd91013e40727abd04508dd18fe18890e68a5f14942c684a0816b191435d409f9b223e0405a821905da027c16382a323ae1f7406d807f00ce364431f81bf033a3e848da8eb1012a01146cd9059099641a42979118813f36447c08d911c7618fc6c8809f1b363bfe0b5906a9c27149424d409f810618fc0df80e5016a0bb46c8809f01d6013403c90171c2601ac03f80671e5a0784085814f070642cc8a491b50a02034c188906f0a12144c83484c520bd384e0b0906a9b23027c7098d909d730b248744d91852a364477f8eb923aa3c8c0b1904c9dff05a48264eb18072035c86c4e139c26027c05a82ed1dfe3ac47ba8e0b04323d5c73e91d51dd60a540af8d569eaf03940d380411ead3ac684091ef02ca057c75891d51e3547be176821923de00e47d051ef82ca377c8ea815f1bed420684082951b0d47b627e8090a10342048f68161052a)))) (q (q (ReplayFast.packedGroup 6 0x135401b805f01221f548cb87f902f234ec69a82eb1f3905e60e3810702f1135605b80b9006a11042cc42a59a72071c083817922ba1f6c0488037008204d468f417f833202e405b8173011605fc6c484f509fa361c6c18443006a01740dc417f817a0a940bf82eb05e60bdc6bb8d9504e61e3c341859c854b0b1c164828b1ad905fe06a80bf000a0a841528013000e1a8404787d50ff205fc0bc85b309aa071c2758d44800b035405c80b7104a475c8ae87dd011e00dc0028045006a05fc0bc85b3038e072c6a08d490882440226dc2950846075c40d84db041a082c05b80b9017a035407d80f9033210441e083cb079a0d8c1b08d511ab2354c27a84fd058e0bac6ab8d551a9e110c8eb80350fba00dc04744db852a1cdc39e842303ae136a40dc7370e7a108c0eb881b09b73e6426d83cb079a401c2cc481b8846075c106820b017a035407c819908220f041e583cd1aa2354c16382eb012a47046a744db8e6e1cf421181d71f320f2c1e68d51200e165c3c785ed0c460a441458d5d0b3635646a98d4d05ee355c06e870100863daa0bbc50f0d460bdc06e84f501221f548cb886509b2136c0058015103605dc1534fc5a392023a7dcc0870612034a7d8c11922713e963d987cc9a9f3e741508d4d043209dc6a74fa180be00d27cec21505920a827ccc411062217dc7c7c79f0f213e3632687630e7d3e1e175832122d20a827c0c2eb042a0b141514f6b89ea0b2c049916b06453d8638083249e93076c08981569e8f149425047a38a3e1e8a7a2c1dd079e0c242084f3f879e3e1279bc2db01de457a799c43521b218c2796c6350cb53c6e19884349dff09241bc4eef8f4e1dea774c5670b8d04e60868190826704e400e81329db71afc3bd47a388921272239c7a30ef511a6234802108e53b6602c844308d53b5e421836a9d9f1cec3324ec786aa0f6275fc25306fd3ac612883809d4f1ea43bd4e9d8f5215243184e7d85620f62734c6450d69394610184309c9f062c2e34e438f560cfc21a4e2b90d2222a70cc8e50ed9384e3d5877a9c171924323803486771cd42e2432b86560cea6dfcd910c5d36f637886ef01a636442a7862e9b771bc40694db98eda36968df84189b2308040fd80d29aff07a431742cf86360b3a6b4c3110df934a61ee84189a170ac435b4cbf85620f4a47ac349079123ce10d82ba91e3020403f86a89187239c46148d7866210ba467c78d07a9215628d854f01a51aa631b86a890a3148c37e48278eba1e6240fc06710ee45dc8a49179001e485240dc0810a1e21fa409c08301da034a3ffc05922b50fbe1e183ee8feb1ffc0e387f48fff1ffc77481cf1f0d1ffe0e681c903a23bba3fac1cb03923cda3f8c7d710e11c4e2438681a40201d22ffc1d901f648222e0c64b0d691206240904b096e411a240c4ab0962412223fc3050e2611ee28e86fc88ef044c91d444d8bfe0fae2b385c48753076c08981908727170441342d98ace17b42e2428f821a074c0d68190823711042c68e12816b1b0405a40a98322065408d85c4813f027c0548fe324a2361c7dc901d24a2361c214828f05b232fc07180d7206638ac46b81b305b6434410542d9851e49446c38f75197e0b64715803907263c6c8ea920f1f3a409c1c182f905063f14109825f02fa20548a485010fae1f440488075094a14b491090328727494491542d9885203e403e88d7036602ac16c8e19204e3f1478d8f3305f2084c01e8107070a11ea147d251103e361a0bec07d00ce0be40e4914a8153027c22683930152037c07180d71b7e0a3c0be83a907d638ea1f6c1d5084a08321f5c8d7036601541f543a9a2f605f60be8e0b07da0ea473e417d85e608640be83ed231637dc8ea920f11e2390a1f6c2f30432235c0d982c305b60a8c240900e82fb44548ec82f31e8e11fc0be428f9c9e41a41478f4502c6428a147cf8d05e63d1c23f90848153027c91780a90726113404f84771b22029c1798219051e35a40f986811a8a47546d283c3054e209442a83ec8d030a3c8a0447785e6086447a828f1fb902a66c8844d05e6086404f8d7f01521a0490791d5051e0e0c23b8da48d03027c1c980d5089a0bcc10c80a903aa1a041478ed681531fc41c980a701aa11341798219013e10a44098ea71a8a041c3fa830303ae081c0cc9171078202a47d084108fe30e4c04f87f101ce1ffa3fac2f3043236941e1838510351fc61c9844d013e21443f887f51f491fc692f80a701aa0bcc10c828f085230946a28db91b76041c06e8d0b11ae06cc05582c305b6369415190cf070a208c6de87f10aee0522428d1451027204c428815d051e36ea428c28f1a89204e1478d288feb0a3c6b4468181aa086421482070332496a2f0c03d00e90e4e1c9809f0bc24982313c6531f6117861488eff1f49177e33f86810e7d11de1e185de8727498422682f3013e0e4c1d48e7d246211dc0ea8eeb02c63e3a23bcf8101f2081c0cc81b30506382c75c8f60875305a47c74393813e03e4930844d05e608641d483931026178418181d7041a188c31387f508ee3cb49078383073e1e443898343058623ca3fac0f903ae081c0d9819923aa3a740b182831ca1178604f844d24c20ea440982910fea06f40ea81d920a60bcc10c806700fe0f0c90e906d0bc23cb23fac0f90432081c0cc88511e5a483c1c187f520a5) (ReplayFast.packedGroup 6 0x23fc161801b0056021412b8913046239bc7a781591dc1066e014801b076e04bc7868083010a066c4988e091cea37a40ac8dfe92630edc014801b025e066c14d8083078605d470884211366274449849b39e4626ca4e8c1750052006c097819b05360b0c0448083010e00ac77580b5024a095c4e882311d0606746e74e75858e0b240d38f5305063d3a704c083010a372c16382c91cea0a0c7374e039bd2380c1c28e089c4f020c0438e2703423ab2791c089010e02142e585c90e721af43d0878f08653bc6472883d234d381e041808505920b147034e179c2e0b1c7e44e0f811202142f885c88337021c778819b033a0684743419b9de2020c0438dd30336383a775ceeb12293c7610181b69cb33c7472c84231cc93c864858125125d396672c8dc9033a396a78ece61078639623a9c75322493c4e0418029003602141db8135037138060418087010a38047ae82c71ebd3c360608029029d3c263d087949dbf020c0438ede909f22d44274ef18106021c0428e051ea2069c7394eed85363d423e3c3890f8e1daa775c17513a93b96044808724693b7e19882e29d7318dc32d4e8b84920b9270ec74d1d71384670e8e8b0342384275cc3890eda1f1e3e388ee9cdb1d143bd4e0d811202147064a498e9a0d341b68a490711395e0418085036d394e3ab87729c9b17dc3164e2d8dce1c7a711c7570f4e1dca70ec19b033a3762706c5670c0217326fec223044a1cfa6fcc73f044a0f626fbc07f05d646d26fac0fd0aad37b603382130f5d3656220924a9b13143c21f86690915361e77484ee9aef0204286887e9adb084c11b4d5d8c2217a26acc1dd079e06426abc0f91aab075c0694d5381f235460ec80d29a9f417425a90709a9b149c2504d498e3614642aa4d4583ae0c0c21284109a73014403c465d8cba347e85c876a9a2f1e7c3144d13891a00d226dc06d09b534462b38e4e8d073ee4069808507b105e627a84f11bb5001600283bf02f2075c103820d1fd60a2c1bf91d5035a0f64043875d0f3e1a0a686cbcd0ba22e7a681c8c30d4d340638284d58f8623aa152cda5216105e639b835509a900160eb8207041a1d5c3d284d50ee605e4681873d0e7600141aa83cd06c6401c148869d0d1a165c2cc87a30a4a1e3c35e849d004204d40dc808b054a340457942a5879a0a541528d5b1a62057468b4d0382f21d5c26a81d7041a1e9410383d9010a061c91d86829a034454680815b02d23d343518f1e9a0334040b18e610d4639b2680ceb30d463b7a40dcde302c637223edc4e70d791a0e20485f70f2218a42ca851d24a905e60eb820d0f4a1d5c04385f70f2218a4090817909b701c42ca41798f361d5c0eb820d1f7217dc2ca85270f2102ae07d80ed1bc1001621181d707061cf439b84d506c648ec00280ab02f2136a0bfc2c5054105e603e806308461cf439b84d506aa0d8c91d868307960f0406a80fb01da09fc0bf85970f1e17dc300820b03321f6c7928fed20a240640e3810702f20bcc10c87fd22ba1f9c8b891950db246023edc81b02f245740b187db0b32166c71a904d105300e427a809090373c5c6f88f0d1e5200e4179850902ee3c8c2cd924d1e4114b62de84d682ff108c1df80ed01f6035405f923b09aa0f040bf878f0bee180410581990a5a206c0e3882890373c4c6fc8f1d05da206a414c06302f245740b187db1a0200e44144d0182f21ff48ca915d020e01f472b8e231c5a340410c91810fce1b648b84829811e0b1c81d452d833201f403188290072340c0e381790ffa45748ab91930fb601d4048808f0a5a0b1c8e682ed1a0b0bc47f34d03807216642cd828b0d3a1a3424e844119fe01d43e687d70122023c27a82cb1e1133fe25c84b51e7920a60cc806319fe071c414859b0b3133fe67f8d0100fa45e48e6919522ae05e46f78ded1bfa20a48c0859b0cd237d267fc5050a1233fc2cd8e4c9a030bac1768e1c99ff140c72948299bde37b46fe8df705d6086428487010d460a9c36f88a7105105fe91d8596815700141c184230e7a1cdc26a836324761a0c1e683cb0782075c055820d0416035407d80ed033205fc2cb481b80720b1c10c808f23820a820bfc78f0c0216642cd828b04fe206c0bf8e071ef63dbc7b38f7f1ebe0bcc3518eb882ff05fc17582ed1ec905fe67f8e051ef23ddc7ae8f75007205fa67fcd01007233fa680c1631c1933fe163808f0faa465c7ce81631ec5206e6f48eeb1de23b8c7728eed1dc200e417b817f8e023daa055c38308461cf439b84d506c648ec0bf40058706108c39e873709aa0d8c91d8683079a0a5400282a51a0234c407680ab1a2e05746ad468383ae03e426dc17f041913560eb84111f3202f410642a580fa0a5439b873d0846075c1e083cb02fe083410580d501f603b40cc8cff1a0a340c6868065038e05e4175915d0fce141c2848d110f1e344a0bfc5f70b2d001639d87370e621cf421181d70706022c26d8173000a3e641e58355200e0efc3d285970b321e3c2f6829105161a5434c859b0d7a1dec16f86ca800b0e0c26d82950e6e1cf421181d7041a082c05e80d501f603e40cc841107820f2c1aa836306c248ec0bf82a509aa001469d8d8d02f201148ae87db0121001606a82c705d6025400282a11f3a1f5410c87f902f234d413b8d3689ab03540cc8383017a10441e0817f054a)) (q (ReplayFast.packedGroup 6 0x24764c684a5019602e4038891d0aa63b4248ed00d131a1294013801909563de4765846d00de3aa406380b90cae198c74f803d04262474161823b101e20cc1488ebb01c20bb4190841303ea0834749491d817200648af8de1123a0b2c1488eba923b175448e50539b9a07046e4500d931a129406580b920a601c44c684a5019602e4258900ca0bf3cbc0af8fa6a0a7154c83850518956416a81ac4a51ef140362a99060931b40d425a84b9201a14cc29c84a500e2423c0138019200e2632826c15f1cd540d64899035208f16ac4dd5035a01a01ac0388db2a067108c106502784263d9a806c539201a14cc4c65019804e0064362846ca02347d426b500d894e12bc256806b201a36b2807c43f09ad0f861f083c4a01b009c00c84a5200f1a4c237409f80de01ac6c080611b8e3f0c17d809e9fff20f41b54fed8c6a19627f5c66108d93f9e7f18d988e270054003871282830ce421a413d828204f48a84fe3895e12d482b4f9d8f9621bc24247f18fe202427ccc6c90ef5244e7cc8f9d122640bc1de80c70172083434e807100d6009c00c86951fc636cc253846f1b593f8e038806d095e3d0c4adc15f1f65244e34e8f99018e02e4036806b0046006448983bd077608344ad8f011ad6056c09a8e949f331a747cc4fdd868e47c27e9c07100de01ac25684b91af935ce6b9836a9f93252c7964fc380e201ac6e386691b653e7e8ed83229f3b3a2406580c7017201b4035820d0d3a1a642ac8f991b823d2c0af8fba9cbf01bc036806b1b023c540af8f9a9a6f01bc036806b1f3a34dc0b48e5e9f3b01bc035816302ba34724bac975138616b44b849758b46169c4ba4f99934216b44b64e89877a40ba489c0c7017201b47448f9902c605ac4898ef89f333a2406380b900da3cbc0af89131f4d3a2606380b91d12244e489820c9d133a24036806b1eff367c0b08d3c9ef7056469e4e8980d6358a3f9c7f302be059473147f39d12056c77c414984ce1fcc0a44f79819602e42a94f778e3215627bac18b0369256e4ba81f512b53dce037806d080e0d6c1d54f6f8d92094c767cecf06f13dae037806d06a60e9a480c0cb017224027b3c2ed11d11ec63d892149ecb44a420c4f5f8e721cf41134f5d887212a42424f5384263d4617d92148167121c05992149e9f14ec8b6888c809b013407580789e9b140c27884d708c221ac4414f29a1de1272792c52709393c8e3ce92569e3f110c2734f1d8ebe1e4a789c7b510460a8a786c5bd03013c2603281cf23693bd62b48eeb88a21cfa772c1f51d5f36943b74e9d9d5e2cc474e874d247e101c57a4ee38c52136c85b4ee181a636440788eb7836e06ec08691389d5f0f047518e9d0e8e383c2b385f71dd23eb416c85231d5d3ace29186af08a213a2757d23f1f5a0c442fb879f1c9a165c26d8d9107513a8e5e785d117413a763a58bc29d0f0ec42184e8382e60f1a73acac3024a28a2739c02700323a74236492d920e04944964e6f80da054401480d29cc3239445886589cb31bb4713c75b0f21385e3b2873e9c231d641da87729c1318dc32c4e078eca165a702c75f07fa3c22701c45d0cb10dbe70188a90cb61c84392876b225e0dba701c84111d60dbc391876a9c031ddc8d44dff83ae3ee26f4c1b7248a06d24e8c7650b25119e367863d0d4911962328467006926ce00e9206934b3f847fa86a31ff922be45788d4931718dc32d894b9dae22e24a3c083010e1b2412982e4927b020c0438331126b092416f493384920e0248ad14d00e9213642689151379211e3ad884692630f743c94929859638a248fc089010a172248ac08d12271e9c86d49018e221562426c84d1202244648585d9130d243e3668796921b1afc77249018336269247fc231234d21364a28089010a173c4ce90c11c1a17242e588e3133217742ae8899222d02361de89bd011a253c48f83310106021c17182df0d861b2411483b7109a1dac47288b1107a469c49a8eb912652136390874d1252251c8d388438cb622a4420483f868e04941b6483b810602140dc408d811a253a0cdc083010a3c72046cf130119027e370889d236902361db82c3077a26f47868089010600a400d808700560214097809f0852108c0cd883b053620fc4218e071c0209dc12b8e03016a02344c548438052006c097808307863c846ec82c71d6d20fe14d82c30112020c00d8087005624a44a58125016a382412b8947078608c470b483b884610a4014801b025e020c043883b125204946e9808d127920ee014801b025e020c04380851076389c7908dd3059639647578e99070a09dc751483b9c0a3b8c7b78f73070a0b2c7b282771eb9066e0418087010a240447f834d033620ec1e48e051ede2134165883f234d20ee16180890036021c015829b1c0e245470080b504ad066e06080b704120224043923f121a16a40a2883b05360f0c48a80b5033520ee0438f1e833723fc16180830036021c0158257122608c470b8fc2813f00a400d83b7025e0ef44de8f0d0112021c042819b120223fc3a6834d126226cc14d83c3122a02d44898231234e20ec421884511de0e241c390c1028a0964488890d013e0b642dd890e936700a400d812f010e26cc7438e6102c23aca4d9c08713663bd40ae8f9e936705640b38f1e926302240438085126202d448a829b1dc639cc0ac8f509263) (q (ReplayFast.packedGroup 6 0x3eee21c84889f570b1440347b18a460c2c35986fc8e271c4c3d84f918eba159c30085929ef318047744f778f3e1e527b3c21305f2097a7a8c04f041d3d0632780349e731eac38f4f2b887613c426b4ecb8cee3c92754c6b31b0d3a7e07b84cf00f13a4e1108f909c4338842084e618226467272ac7a91fb138ae0108ef506a604d26e2c2b105c108f6109825f047a36d640688149b3312cc27e80450a0a10e46cc8f5d10e221a42304d99896613f402280dd0b461184715853a9a5f168c2d48bda8f7f01f4034857503961efc7ae4d2b80a6133403c498d8e9218d4730876a923b032c05c807100d6009c00c86970d3611c42ab84d09227244c3b548fb8cd23d42039c07311f601b448e84b10956263479e491d80da01ac2528d47095224746a04d258b8e13ba68ec5c3032533c615091d71bed027e2b8873e80e701cc0ad809e99db032c05c8f76813f01cc0ae809e92eb1e743bd409f80d6027c47d8073094a031c05c81591ad626346d684a71b8225d4106862309b637142be899492eb25d47bc49c58e6a1cf41d5409f80d6271447d898d013e367a633d07920da1a8c81149cba37e1dba4adc2cb04260bb43f4895b08261f6440791951ada097c1b38383077d256e165808e91f723ec4ad807293870c6c20f497584060edc496495b80e201b40b4815b1e8523ee038806b00e623ec6d940d9834e0362480c07f04321eca06cc0d9012123ee035807100da05746a147bb89aa1c0a3b8c2cb01251a1e475876e8c430e0c132461f8f7614fa23cc21304bd11be14d90ac827b027c6cc84b720ad027e25884a91b2d01ce04f85dd09b601bc036806b19da11bc310890100e611e4288813d1b2637046a38d8101d20bb42be88fb05163c246ba91490426097c1c28da71a2e031c05c90330c3d04f623c85dd09b612942ba897509b604f223cc07100d6177426d806d1b6236cc6a186110aee270c09ec6290ee216c44e540738c4201c40368073027a12e40b18f40827b01c475485dd00da426c8258f4301c6141c17681cf05163a7c01e813d1d96256a09ec0c7017201c403086290c561eb410381990366392c03d82cb23d101ce31085dd09b601bc0368511096212bc8098f4b209e0a2c0e7857d01c23f7c47d807304263d9c23c813c88df319c3439035094a12c4255846f19e1319e25280cb017201c40368d1d18ce34aa68ec687094a032c05c807102c633bc6954cf18f3e1dec38a8db4938b01c467684a500de01ac0138019138a418c255905d22ca0a5a4e2c07100da12c467846878d0e3fac7dd87188d0f027c2ee84db094a032c05c807100da01ac6938d151a5a15f42548d250aaa01ac0378d1d00e2349c01380190e2211b469786871389240603889011caa3a4a480c07100d6240469349c58cd22712676c4a5019602e4038806d00d60a443108ced1b3234f46cf8c1d09521c746cb85591e7243440b08d6299db188425280cb017201c4036871b0ab233b48318cf182c63caa676c621094a01b425584b108de417479c90d120bd1886038862119da12c4257907099db418c25c90608c3f177426d806d00d635ac6e08d470c2a15f44e1409f813e33b4678861e9b1f08644744cf1894a12ac258846f0f3e3f4c678446f88de33a2678c4b1095612bc2528027003233d46c7909499db187c04f879f094a01c4013801919e23eac25b84b9211a33b46c74fab80e212940138019213633bc25a8d8f211d39ce179918099e3027c03680711ce63d0c30f8cf10c46256a79cc0cb017240642aa4e73813e12dc30f8cf10c463fac739862300e201b47d5815f1e7139ce3498e729b6b02e46da4feb817212946dac0cb0aa933c625280cb017201c484f8cf1097234ac84e409f8c3e1294038806b013e3fac6d98db1096636a43cf806b00e2308c6da4feb80d6129401380191fd630a46e084a71b5a1e7c6c74feb80d6129425684a91b561e7c0358c271b6b009c00c8d8f9fd61dea310c07100d636646cf84ad1b39027e30f8db5013e26343104831901a20c2310c6230c4135962548d8e8c4301b403586211a8205846b2462180d601c403684a91a8605846b3409f8172129406585550dfe188c310807100da01ac6d98c291a8e35ac0e090071a1e01ec06c87111b8e144c04f5007803202847ecc6c70ef5370e3a689c9a322449a4b1c9c912c60c6c490446f804e00643a1846e9b6b01ac0388db51b8a12b46e18c2b1fa7129406580b91a553eee01180190e8a04d27b9c18b06b60f5276ec98308ba269a768c75f1ee5187e30f89a09d97031c05c8071041208340cc81b308261fec7254ebb91ca20f48934ea980e201bc8058fd320113a7e7ed84b91fb13a4e76884b91da5395625884af1db934ae38c8554931b129448ec027003211aa489c72911c5240669684ad1a55187e307861f1226263482384a500d63de46e048ad8e721ccc2cc413d85da01848da9149027a097a30fc98d094a3a4c25889010ede23b4456861f019602e42a9806d02be3d2a480ce9309622474806898d094a032c05c89010ab20a2c7ef8291209e01bc80982ed00da3d2c06380b902be3eec104820d033206cc20987e91ca9240674984b1095626342528913004e006434589e31d3e401c84a8901212d3a7e25884a5019602e403786690aa6404a749c913208e263425280cb017201c484d8cef1eed) (ReplayFast.packedGroup 6 0x1926042802b2549167e5e2859f170d091632482450cc94b3e29092b2a59b1484291927aa59718f436786a6850710c41418432a5934af41ea92c783ae06d2962c5d50b9e2aea961c3d507ae021c1b052b9810a021c1eb4e57816e03041068e56830f4ab40c392b8971716a42d88b8aa5734ab495c818302a10d861b0836300694b063b68add8e9a1d2c56e511f87ae0f540438737223d4afe1fb8430a57b06d40dc80ed0419447e3d083f7223e0f5c95dc30b0f252bee3a5874d15f54ae61ad84070ebe4a9c1d552b78eee1e4a7dac3d31f6a1cfa95ac7a107ee1e524bac7430d8a25d2959c44309d14ac60ff8432a55f149c24d52ad86b6101c1ea52ab863614e4804527b8f3649ea7ffc31b04623f724a5d0bb11ca1c947ff47238e46252a601c1ad032516760a7859c97632ec45ffc5d50b9e2eaa5d8cbff0ba22ec25dacc030ba2173c5da4c03980617545d752a98c9e1cfa04ec05501de0272953ce9307a54a961ec83d506120aea951c73b07a54a8685c8768a53f0174236529d823e449a5a5c63d2511290e3b0873e9417282c51085d51485282e2ec85d7176928165028b4b0bb2282a502c5d50bae281294dcaeb0b9e2bb294cca830b9e2a1294bc5d114294a5657285d115d54a4e2af8a80a29b1b1c8a65275a4ea173c2e98a26a4eb2f1c2eb8a248f831f043b5516396aa17445a348439086458c93a5291979617445ce5279979217445cd5275908648221edc35b07b5347e68f8e08a4df17445d15209a41217442e78b98a4bb2e742ea8bd4a4132e5c2ea8bc6a31f2afc2e88ab8a2c7458c9044e19868e237c70c518184e24602421c8430eee1de436386c51cb2492c8c7908724ea49744f789f7145228ac4fc926f146149d65458ac717be2f945798bed04621d448d1525da4ea49e492e526f8ea249ba947c5d914e9427655c85d913ed421e84384eb0a4642728c7c755225e463c3c884e91d66113c2e383cd0e7d4a2623e85a525114a360c6840b0b8e1cd43ca5289a5121db2945c85911c54a2647588ab0cd534a60f48d28a50f08c4942c6350e9242ea941c3470ea21ca2940c33f085d49fe3b183a6a4fb159c4e85273819a081a934c231246748cc85851ab868e46ac3b6518b831649a28b8c1e9083d210e8b8879d1cb2492c8c5869324e627bc5168a2b13f228a44fb82310c7a210c935527b8eaa1e42939d17123161a4c93a92590f3a492c269927924ee176431b8a7515ca49cc5d152799cb249dc31b85d914ea2e7457282310ea242ea93bc5d9173549d62ec8ab8a4e708c41a3875524e60daa8c5d087231613aa939c841116a1e4436686a4a4e31d243b5526f846218dc85d526d846249ae1a3836a9dd7113c77552698b8e1cbc3bd523786b60fc41ea51818ec640d28bdc7350b8d45c691b879d22e246043bd84090e5e171c1e7917b24cf499c50a85d5144d499e2eb85d91731498602b915aa4bf28c492ec5d91745496e5a385d9140d49665cf85d9145945ee044918b09d2009c069832b0a9e0b8c409917aa4af145c314465588a2195274bc3dd082d3a067408e97033a379a92ac5170a461c7a928c56f031e171a926c51709d1492e203875f0f294916224851f09d148de0c585c7210a1cbc2b7844f055a384c3bd84e90f5202fc06790ef013648d610681b6a297110c8a55047a08e1e52919c347235548c63ae873ea45f1d84342522d87620e82152c3df054948ae3cd912ea45301cc4bf497b80e625ea910c17311e9487601880210269486e0179138a41b15a401a51cba3961db2904c7a90c51481e07d81b6a4031e7c71351f786561c7a8fac52b0e0547c63d08790922718f43a48912a3db148c18591eca3df1d6c34251ed858200cc277500d8e92403423351e98e721ccc2c951d9874a474e0ed81130325470607d8558a37f46ac3b75145866245128d8c5a10b562de24e5c9cb083d46662b5873ea31f1d54791518b9e461e748b75181881645c26a7cd4f1b3d11ce3a08472a2f71ea431751718f3a1e548b7c72b0ef545b62488f90a2d70cdc1734eef8e823bba8b4c47d0cd5459619882e69d773aec858515383a6034a8a6c3391e71452e1268664a28b0934173514180e625b2110c221060e0b02897c7550f2944a619982e69e9f038c7a74ee58b5e3b9283ec24f20f944960e49152a22b07248cc50f7821643da754c5231d511efe28887be9e9b10ec7a64f6181d23d826aec5071ab90fbe17a83ee91b3038446c50db8e760f526e2c6c31b890fb607c83ec8ee3010c3b8490180ce2402786c1cb1e1935b601e8d6ca19f03748f64d4981fa35226abc3031aad39363cf8e4c919707444654f2b8a063caa06cc04101b105063d58140a17b07540a84eb1876e3ac245dc0d71175408e3d09022a14b0d541e94e698d8239a2729c7a51ca539663ce8e588727077c1c94fb58d623ed23fbc79b0fed38ce1838e32a13f41ac84f915ea1471a2c34d849c89d713ac2748033089e393c15f509f803e008415d80d109d142763bb87910f2e1cd41e785c6a13319a4389508983161722843c18b210b171c39e83d8a0db01f403f88f4a0d702f405f82bb006613a282fc5290616034a823c73707a540d61ad83a2a06714ac318502387fa3c7280cc75d24191f3e22587cea01b230c3b650098e0e401e26a876e9fd703843894005884600127e9c35507a9))))) (q (q (q (ReplayFast.packedGroup 6 0x166288ac21922294cb604c81b6a657364406980991d6d452e2b785c6a10b191436182b10d6e452c0c590850f1e0f5a994c74321fd452e15886450d861aec35b85232296139a873c3f321cd4c9e00c802700d601c423884d0a113393c84493258ada13a2991c5a916a52ee62d48bb8a64316c4537530580524c1298ac5a915014aee2d48bc0a3bf2a042d28a6ea3632ee42d28b7aa10f2f142d38b869fa3166492185929f9b18dc7014e978316172a749c79f0c521c2c3c84e878c5218c42fd8d908f0f3f047e886a31f991c36220849e8d07151c2a78682830f18dc3524025830e1c347499315004a3a5a386c1871d0e009495d90870f0d009627581870f5a080c01287310e6e1dec38684eb030e1eb4012873123613a4e27587ad04060fc48ef4e8789d61eb410183f11d0d0096275818703361eb410192bb25020fdc1e9843305323a4c17f82bb0ede089410d88e5118237e436687970bf60cf4012531589d6061c101908724d30edc7215087830e13ac803c7ad0c931b2c73641878c92061c1ad83551d2f1e1c95d4983828a3cba324c18706b60d5439e92bb09d6260c31b92f90c91260e4c1931c8f0f2b1c545926915e5061e95d81870f0d260e2e88ab9046248cc5724649957e401c541418789d6061c84386491a1a4a0498a85d113062b943a690b111c6226434d8b730d162e7474b8b950abe051423e8580a62b18dc5cb8aeb216223944588e030d362dea74bc5f70eba46aa3c3d0871d46421c98a92bb0f0e3a5c5638a8b046246fc39286869d2f3a5c98fca83263b174453a4e978c6e0c6c74b900784621a1a74bc4eb1d2e3eb436690069d2f13ac3cf8abd0e961da447588ef0f86218c38286cd0d9e2b143ad8e970f251e1e95d931515622d7453482310f0d4c5627593118e8a1b2c130530b99e20de2803d0070e09061e2758407247e061a386c3f708661c343c95305803604d441d52ff8ba22afa97cc5f11c9d45a63679168a5ab0fdc91f4d9b8f3e366a688c5ed1a2144368868fd6a58b09e41d352bba10e4c14937d26f17a14a06205818307a946ae3cf8dbd0f21462e20492bb07a5421e275879f0be24224843918aa31b175457247238e46196a88bc7610e7e3d063268f40a183062c1ea46878d0e196a7c6c3b11daf1eac9404e19863642bc30d841e9ae7101c3af92a699e3090c12780348b5715a47c644eb89d633c42d58bd299e313ac985482da38a14ea166c82d05992ffe43287d48d0f22a434348b98c121e42275c4eb25b648223c3c7870edd226e1758cf089d713ac88f818b1136061c98a8bd717b62a145dd8bc715da18dc57d855f117235cc56049758e9a386244dc4eb223e062c45c889b258a3b5c4ba8bfe9daf173c5dc49758e961684988823110bd22e6275911f0306062c1fb8355214a4be410d91089137447c98a889a89d713ac45c931517ae2f6c5428ac112ea2eea45cc4eb262a4b4445c8ed72182173c962929925362ee4118874d0b4246aa860c79d080e1d7c956924b0f26060c377860c9daf062c95685d525ce2b945ca83470e9a16843b688ef14ea08c476b48b9a62a13ac96888b90b9e4b145ff9299177225d611886370e9642ea45cd31509d64b440c592ad12ea4b9a44dc18b25a9217e3b48787a1723ae2275d20906aa1d1498a85ab03163f4c1ec885f09d61e1c3bd86cb0d361a2c5ed8b9916fa43045ea485f9172157498a818b255a3f4c1ee8745231a1e743bd92ff0bba1a6c345931d222e226c0fa885ea22f2d845a38b5b1686430622e898c90bf217c2ea8419168d226e473889b2182445c5e2518d86aa062c1ec8fd30e8a16ac365918d09d54c7657b8ee515b522e60c58fd306aa1d1445c878d1c9d4c6e378832f26334ac406953178fce225c2f152a786b64a9c81a4d7384620d1c6b951e78112479a98ac7410b564c0e3cd9302916f05cc0da487d90fa22da989c05b23c14b8618d92e0a623173c5414df98c6e1a9a416c82d1d7122e66fc92a4905b20b445c51ffa3fe1c1a987c31b215e218420b512f8f361fdc294912ea61b18242478594a61716ac984c5d517354c1e9368a74a60b1e6c3a093038d3246c291acaef028a2ef28d8c6cb0ef5427e0da81b70b5b015409a45a38b5a168c5bc506b8e9646c2275c5c909d6427c83580cf24694c062ee857ea5ff062c84385c8a5fb16b45c348618f86218297dc0cf0aa54be61fb90a50576034418592f4a5ef14a430652f58f4240643068796a5e71d6c3c952f187ba1fda977c56924614bb61aa913aa5d715a439f52e980b206e2468c31b0e09216642c88d08b571a542d552e78baa2ae2955d2d117b516ae904818b0b56447e1fb911e8b5716ac95592d18baa2e8a955c5ab17b545c629084e892eb25d42d085d5172925d60c585d514ea2d1c5d08ae506360d1c3a691708b5748240c592ad1ef225d434b85aaa2e31db489988ef023e218c8b881b48b57167c2d58afb0eda23ac3e18b7d150a2e645ab8bd90a6a0c6c96845aba5ba17542d58a75168e4aac5d052e58baa2e7a971c8eb115619b2970c1f5083d440e0da910303714b7e00f803308d54b765b985d516f94b6e3008d10a5b30c6c3e04d039a061daa969c74d0e922bc28d8c63d0d9e4a222cfd2d32362167a96bc5cf179d009601282270566034a96ac5cf17a14b4e5dd8bdb0b4a2df2968c70717b1) (ReplayFast.packedGroup 6 0x4e5c95f52558d9e4954233544781320b9aa22c10f0069235e3d083fd11ad510e1fb842ea883101c8c0543f87ba0f12498c4170d9a24c2a1ec2310e4547ce00f91f2a8771bcc811543981e608229a7d34f00694e562949394a86f1d7430587949c6b077c71a54358ace113a781c1c7037e072c7814d4380c6350a1a5c34b06d9350e03280691a8550ce0e381bf1a6520c607082eb042a00f41628321106208daa18c61503ed50be03180e105d61f9a372c64b0dc950b62ec8770a85701540505429821a04442e35427875e494a99ec735267946b67c282bb26d239a412b50998a26426274ac0d700e93a3e0e180e70fd53a3637e85290f293a1618582c09d0314642504e7fa15a0f7c8d64e7b8f424e4c3ca4e798e4e1602738c62901f618b23f1ce810fc6378c73f819d1d291f8ea138e71042639ec3f18e79033a3a3273dce8f033a39ea3f1c5130fc539c6738819d1d09509e6ed8dd11bba144c10987e3887212a43f149dd89aa1c1a49cc9dd124e08c449c483583ee202441a4f7f9efe05ac0af8f2e9a7734ec0b5815f1e4d34eea138d3aa793455c0bd4d359a6a05ac9e4542782c2364a69acd7502c234d2a12c039011d27ce2e889f2a84737f415c54218a423c7aa0fc2c705d60c82a0ecdfd1f09476e8ed8320a83710fc2858486a83302ec0678554a82f145c9595415869a0f1aa09c1e302a93e1e10a82c51f0d504603f82eb058a44faa07c86d0fbd503607981d50419502e3d28630a8134af40ea81b4a6db044c9b6540782aa054c05d801d00f1501628f84490945500e40f848700230044a00c01511d141be256906ea79b1b049e653ff8a2a1b8a9fec06500ce0e2a9fdc04d052d4fe636382e0a7ef17c42e353f58216054a9f9c1e102a94fc62f792570b89252e87390a510e610ba391c94b0e421c8a4a5c94b0ed53e7e0708f9f00e94fbe02f825688a31ce42e385cb08a245c29f6c52109cd4fae39e87370b2d4fa62d78a84a7cf4c5454748af8a6a117438188af0cb1495627887028dd3495437486b4a7cb09449ef53e389ca17129f0c3ad22594f7e1d69252a75f03a4283913e916b18dc45488b5275e196a9eec05f1e014f6e30083ea9fd70bb47f545ff8bfe14642c942b5856a0aa427553d983a6064229ec0e90a79162e2c585851bf9479603191e49073224c41c53d7a6d23e127aec5111eb94f5628285791eb94f4e043830701a54f46285843f0909089615e82b9044a1ad2213c4270ef54f3e21c84a908c14f3632286b6a7971b9c35b53c982be3c2a9e3cff9070a41529e2c0e100e94f0e161808e8af715ec39453c18c96342a9dfc18b0e7a0f52467c7370e6a062c4678e4e84bb097433653bd8a26084c3f153bb8d6613a29dcc349078d4ede42583c489ab13543b553b586921ca29d9c4550a56134285ccf2d217244da7d2cfa500e94ec63ce8f1c870f0d341ef8386a75f37e4114829905c14a8e68582b12545342e3618d0aa36f084c8db8f669ec30bc47b052bf8f424afa372c6bf0dc9451e3d69146a3db1acc8f6477181b61dc26a4c4c31a9142f608590bc92b7035c4ad4dbd8f3a36f28e1c2f323851f8e33487e311f50ca619b832901a54e463cf9390a75b01748878130a757013c03c53a98eb61bec3c953a78f3e18b223fc47f0f2d4e963668702a747017423553a186b20dea9cfc1d7062218a49cec0fb23414e6e3c9830b23160f5c08c8192a73308149c94da59b4a1daa899c349024a44ca6ddc6ef1b754e5e2179395860a354a9c9c40107fe034a9c8c5f10c5d4e3e7618d9f02b63cba8b5c09922d51fee8208fcf1c7e1fec7fc538d810a02242e5538b829616649ae8596a713052c1d35387a0ea15f4831534fa68e4d3a9c2c2031c850e9639d873307494e0e1348226932326442e889d8a70316c45bc537f840606ea226c5c50b9611340ef80d2a6fb074c89c537b837606dc08688f6a6f3017409a535586be44e2975c76525d5095612a9354a6ef16bc5cc521b8dd64dc438f4f7b8bda3ba23f9c7f31ac63dec6905199858a105a372c6e50d6d40563b091989f83021404383d8925340544948fc09f97486c15c4f0181123c0271ac1e507a9386e70d901b1c6a0b247e54e1b9c360b141658e2e9c37386c1638fc6a6eb4d1c70b53738baa2d1a8a5c1892295385e2b38e16a6e30bfc18286b6a6df0bfc15c52fb81764bea9b6c1db02a1433e02290cea6d7086c15f536986aa0dea9b3c1db0226053a9b2c431209b077489c4f01888600d2696cf011d2a4134696536386720b9a780c1591a8e0594780415982b2056c6b5536186120b02227c44f09cd4d7e1d383a303c205428e8c7a322e2164a1f7c103223247441f7535d8a4a12729adc3531c2d206640c83a0a1df15bc0c490ef22e2172a877c5c50b8e13a40c490eea6b306142e3533ba6763b229aad0c326924d529abc763268e1cfa9aac12b06f54d4e2209348971716bc5c55351874e2b4e08b873e955b2ab414d8ad2a69f1d948cc534d8d761bac15c534b825600d29a4c35706b200d29a3c35d06be00d29a2c51b0aa54d0e2d78b7ca6634cc495e52fda5fa2f6a991d32316c14d063b2856b06be1cfa99fc9d10eca4cf639e83a2a6773cd40ad8da6a6730174235813506a6411299bc1850b95043e08781110e7d4cd605f80cf04194cce1af83a2a66307640da532f822a)) (q (ReplayFast.packedGroup 6 0x377c76a85030a75468618291a0aa2b008403c551381c6541aa88cd951bb5543e253903caa1b0e147b34dfd9bfa0b02909c2c109de0f04909550b903633f2a84c0e12a0d0e3e1c78dd8aa0b5414a83d4c519f921d644b8874aa0b378c40d816b03aa3732a81c27b1bad540607191e4a9ff149c25154fd83c2055aa7dc0f9242d53e6281843b09b1459e13e8dd491933754133c2911bad05261e181808027379c380850901d2199c17480d10ae612444648dc900ca07340068dd1060e374c6fb889d0dc100360e68065070a00348bc9167232a004c133400d801a003c0a448c9892e2322569c11515a553de0a78dc89cdf15cc2be8e6ea9a3534467e54f58b1a3792869c50721a553ce6f080ab01ee3734a78ccfd29df05ac6f154ed8e020c8a13bcdd704ee373aa75c6a10581535ea6b8dce9f4301ac07a80d29d3f130c8fe4477a08a3e820f1c1e302a105f610982ed0a0a01a407485290a4637946ef808102fa37340e2917922ee539c74f417d8102141403494e702fa21dc8bb914922f2097c0e781cb0706372423b8dcaa9a3539c6ea80e9007a01d43e5886f29a2379c29485231bca377c74fd4e327a139be0ab8dc882fb10fc28593d1090e05f46f38669050237420bec57329d639bc6e481d502f939be2bc8de282fb03cc0a8936d02aa39bc00e8dcb07060c14188830b061e3a7c6ea8dd91ba637446f080e9043205f2a75c52929c63792a74c0e300e9539e2568de29fb30c2c29186b30f6213a43ce80331fb20aeaa72c79d1fb10e561ca8dd6a9c715d46f1438f871e375a474c0670fd623a4443801509b9363e03f8d8ea9c3536ca6c54df8cd2144c8bb9195090e537600a88faa9b703a417d84af21313cfe176806711d246d489e8211043222741618dd30dba3cfc7c286a107964a92a6cccfd29af0a246eb4891913a2242228c64b08a153567308dd6922b000c0078914a9a74b246eb54d19baa0bc407484af21323744a6882771bad53466ea84af0e0214140748dcf007a01d43e988930a7a17542a054cf84fe375aa66c1e1029e00746f184ad0962378474f8cfca99733f4a64c4b11bc54b260de94c91b9a48ec08a811302aa372c0e581c91bca37642118005017a10442fb92c9041553260df93671b95531e47d8ddca98b0a546eb48c985fa142424d849d0ae616343338de51bc607443708d5d112e232241ac807082a070c41a54c3897e3b2aa60c099037552fe3ce80d31b763c8c28d871ea54f1d7c3ce84070f261b9c95354bda97a36b42579094a97b129c2558dc0a5fb4bf49a1c5b1268552ee1bc912d00b604c2a5cc5d317514a2e2d78bd29e0f49c49458f069ac73e9c6b181631df13c1e31a866e9cb7058c0b4816b1cb537c664d8c9509fa30d26f5cdeb05920b146f84deb9bd60b1c78354b79836105460f54b5a7d22a3aa59c5910e7d52c64f78125149552be3ce94369dab52bc76a84f91bc152be27e84f11bbd52b6282861d095a1502a55c5fb1e4551c602c874328e1526ea4d82e4a95323d460750f580b243d20c6c18d1fa5529e08c8190a94b03dc9d554a38bb22e72a50c73d0b95448e858912321593a2e04180871d1545163649144a93f0fdc95c50e98106021c874549b803600aca4d499d933a17444c3549d8106021c876549b866a095a74dc2c9058e3a6aa4ccec7109939fe14d8e7ea92f0fdc4265495818603044268410a9270a6c49443db810e021420383daa92300b400d846c9d1f21e4747548fa5722132046c087010a0ec41eb808c9d8f021c0428ec688e71b1c23952a98eb64aa2a46ca010bae2ca2950d2a11c11522e59385d31401522604380890169521e12482e0a90b1dd431854838e822fbaa40c0f31a7151fe3988fc1109951f6342869ea8f706643f8538181c6038466651918e9a464493553198e4a0daa8a6d14d09d50ca61949318a5a303c428b855497b703a419048f5a8a21d043a2938111ea2af456585af28f22b0247ac8f50b5e1d0496888f5a70223d43a08bdb0b624d0c3478bd5024e048c93888e50e862f4c5cc86350e822f6c3a4899f1346263485d845b06d208bc3db88df0ba21ef29c0d44f132923d6a2888f528f21d049c08bc491eb1a6c0b38123024e51ec5e188f50d1e2efa47ac741178a1d0c5de943d262a49c4477886311ea0c4c198841f264523d63a18bbd0e822f1493888e510964a1411783690452263431a8749287a4c544cb89930ef20b8414c8b951a06116c95d801705622c9447a88df0b721592a3dd45128f15156a2a8ee3040217d2a3cd23f1f5a366c72683111dc64e72a3bc2030c59219e21e87af002e219c2b285d108c151d621e94738aca005a2fac7750bea034aa38c44308e1339e25b84b919cd51be109946d85da4852672c4b108d23392a35c46919a551a61458c1ca50718d494147f181ba4f4427a87f0a8cf09cc14b546589ea3d3aa26c02d289917e62fc862ca8c71cc40618fc1082151860f2862ca8bf1d0c234545d8e9a3692a2dc6091e4543d63a190f4a8b311a4610545787620e8a771c72b0e5e07640ea85968beb17d47715455a89e1dd431686310bf242daa29c5af17a9514608f874510763c82a27c72b0e5e01b40388598a89b1d0c00d8470a79f01249e7544b8ec60eaaa24c34905360f229cbc6c30c961ada681c63d0d9e340a897c3b907ee44bc91587f70f42) (q (ReplayFast.packedGroup 6 0x143c01480232a0a115c06980d5071e374403381131b9601f408a80ad0ae604746f281cb0b7a1f9c44b85ea8b2301f413294030706533226ec0290046541422b80d301aa05246ec838f1ba2019c0898dcb00fa045c08a80ad020200c40178c2f0f161e3c39f8de5039616446ef850d1aee16f43f391b50fd620bc8ae88972292221c78685eb078215cc26e82c11ba6363c859866707061bf420886ff08260cbc1928dd489bb1a8432584dd29fe10fc6ee45918d5e349222bc38f1ba220942c88dd3043214040a48dd900ce044c6e5807d022e04ec05681012a0a21d46ee85250a3e149c6f285cd1bbe379c0e585bd0d4646d43f5867308ae466c8a4888721661884758869515a229246034875914637841c78dd1104a16446e9850100ce044c6e5807d015a040443a8de70a52148c6f28ddf039616f421f87e70fd64574443817b0bb2135a43ac2190a02044c6e580ad11f619a440e8d8f10f2072c43a8de5087e14846ef48a3904a16446e98501017e05246ec838f1ba2044c6e580ad00521464090851b1bba379c6f286690396363a412d4c519fa03844644591829237642c88dd707224b222c8c501071e374403381131b9601f405687e7236a45e43f5915d229245dc44385911bce209428f85171bba378433494dd10eb1404a738486904b044c6e5807d015a14041c78dd100ce1f9c8ae87eb110e16446f3917922ee02fc0a48dd9020200740178ddf0ce60b041e08f0d1bca149428d8ddd1bc219a421f91eb090e33f425280788ce7377c6f3850100fa02b403387eb110e45e48bb91b5113a1a8473486210b7a3794292851b1bba3784334843f0dba121c29a84d88c431404018801d09ba10fc21d8ddd1bb6149428c846d1bca378426088a319f916462808101005e149c29485231bba37946ef85bd1e1a10fc3394149871e374403381131b9601f408a80ad020200bc1ee81c90c422094465915d0292140429385290a461fac6ee8de51bbe221c2de8f0d087e0f0c43a84dc8293232c8ae8621104a044c6e581c907ba0e3c6e8807d022e0454056802f185e052433385df1bba1ac46e987fd0b221a843598de51bbe14442de88e88d6307240568101006208641e18d8f1ce6060428588150b66377c8c284ef0d420a9a2c8c7fd0d6236220a4c8cb22ba188441281131b9607241ee838f1ba2045c08a8101006200bc7548591222a377c8b887fd21d6374c2d98148a22b00c43108591104a044c6e581c9071e374408a81171d52232c8ae83dd020200bc88a87fd1ba60f0c2dd8180a22b019c61786a10f121cfc35891148b23188441281131b9601f405681c9071e37440338031022a045c75487eb110e232c8ae83dd020200bc6178de5249e377c2de8f0d0786374c3fe86b10d421cfc26e843f1bba1644a7f524f9b9634948b8c0670d421acc88ad1151ba53aa66178ea91bca14442868ddd1bbe361ea7f8d8729653aa661791671bba3aa42858dde9d533aa43739170a2cf1634a7f48cb8c4220940898dcb03920e3c6e8806700fa045c08a80ad004600a4a828c2f0fce140406988cb1bca459c28285031bba377c2c685df2809459e31081131b96072403e80ad071e374403388250fce00a401195050a0253cc0694ea98dfa1abc6c4c7890e7d232e28394f2904b008c014950501aa544c069851d1bc118860898dcb071e374401180292a0a379c31080d52a26034c6f085190a36145c6ee8de51bbe16f4a71882490eb1a843fe8dd2904b362443a88ca8c43379c0898dcb03920e3c6e8806700fa02b47548fa10fce45e444b91770c4215cc4128ddd0cd2500424548258ae6044c6e5858d1bca232c2d985bd0b36377a310c1131b9601f405681c9071e37440338fa10fd6221c8da889d006218846f288250cd23774a02849f1d3e377c25f8de10b7a3cac6ed4825815a4ffc35088248c433e84018924f1bba504c1c78dd10cd2044c6e5807d015a07243104fa1822a044c28a85130a1e37946ee8ddf023a5012754c75b1d5120960898dcb03920f741c78dd100ce0454056802f10493aa63338de70226372c0e483dd071e37440338117022a02b40178c2f0e7e192c412c7fd1ba608641e18825054e1a8c6ef8d8f00621404274482580fa02b40808825230a45748e681810a26143c2d98ddd2216377a3fec3d505810e3e1ca838e8ce713741e094ea871f045c08a802f04e630bca8281550ec219cc39f40ad85d21ff46f3802f015a0e3c33c8272871f02b4a818dd505de0e3a3fec0ad05e2459a168c78f1bc902b66e882f91bb20bb46ea950500520ba40568fa119fa008c6ab80afa9de3732056cdd105f6379c2918ddf0a4e377421f85291bca0bcc6e982ed1baa0be46ec80af015a0ba4080802f0dea0aec16082d107820f3c6e78dcb04263c343fe87b5007a541a6c3c5230d5e361a451c0630a0e1774a8995051bc6206c0b594d51bae37346e583910846467403e8155006204042b98005017a03e42088dd507823574451889722ae1f9ca178f0d05e2374c6ef8ea91bcd4d5e3088507113e166c2d985e3039e072c0e88dc91b9653546ec4ed580c601c430885072a265414617887f11123b5440d80890892147c2cd85b3262e15cc251951b02aa19c400e856f26ad546e03186112a26541498b85772a3305446e450d3838a434aa8bc50905fa45e276ad5130a56) (ReplayFast.packedGroup 6 0x205c1c788c92a12533c6e882ed0ae600346e485890892146461788e1071b02b4a82814f071a375a372c17d1bba146403894c519fa2324a678dd12a0a3ee46e984c30f46199c3728e731bb6456401f87cb278a12dc6f1471389861e8a1c7d4c519fa206c0be8ddd015a54140a8858d1bca141c28a838f1bc10b46334838e82fb05f46f082d1071f099c6f342d1a98a33f446494cf1ba20bb4a84838e82fb11d446494cf1ba20bb4a628cfd2a125414a6d817d095e14146f387130cce0b446e980870616034c0368dc9103e209404088f91bbe1a6c3d8482580c645e48f287e5232a001c0a2825e903f07344178dd885a3533c6e894c519fa2324a6d8de708ea05f440f8dd9062220944178dc9248e02146e581cb05a120be0e782d0904b533c6e8821900fe1414a628cfd095e2324176950900c602b4a8291790fca46542b9825f028a546240fd4cf1ba2086403f8505298a33f425788c905da542403180ad2a0a207c8bc87e5232a15cc12f83852a31207e28294c519fa12bc46494cf1ba20bb40569505039a372440f825f103a45643e593c5001205442b98fbe903f07346e4838329a51b968fc86e5282d1f8616183228c7f12bca74423b842600f4a74823b0a0320443e84181a9ea37220becddd1ba206046e7817d1bce536ca83418185da01a4a898501015a5414a708de70a4614a46ef8de5010210fca73863f236a21fc8bc91490f9645dc2428e6f07060604a6c463f815a54140e78dc9298a538c67e93d110ee21e48a487d30c7e06020bec31302fa5342371c03d01aa01d2358c0ad103646746eb467385da02b4a829193232a09bc40d863f8706053a310c4412a12150438094c31bcd17ae3e994050ae64d5c6f2858d1035177e25884b71bba43246ed43978c8a1992133c2671baa375c1cb8dcd052a53c21cbcde301f65424388851d0bd60e5c6e987cb232e18846e8830f0bbd0e5ea628cfd0a3a02b4617863f00ea206c01b803f007a48ec6ed8dcf072e0e3426486631ead18fe25b84b11bb6377433b8d948c4302b4a8291591ce642cc3338383247637241c28dd90622108c37e86a1238517aea628cfd01f61474043830b242e206a2efd50500de19e49e982790dfa374c6e786a11f01173622094c28b231b0c17344dd838a35da245c0fd2341115e29085c309cd0f0e7a287a11c4d0c1e3598e848023207c008848a84ef37647dc8dd28303060403a426fa78a0606003825e815b02b40a4d4c52a1504761c2825e815b02b40808031185e044c08a81171b9601f408e814904de379c182831106160c3c6ea8dd91ba63744a8483c300ce0c1c0c08ddd22ce37946c38ddf1e1a14348aa4181823a09bc6f3830f1ba206041858dd3017a0c146ea83111bb242cc6eb83830226372c1e195092a0a05541458dcf1f0e104c20a923f041a37320c0c11d04de379c1878dd100ce044c6e583111bb20c2c6e983c304320c146ea95090292034403e80ad020200c440a9195230a455c8bc82a70302142c3508276860f04741378de7061e37441858dd304320c146ea95090622376406881131b96045c08a80ad185e199c2ef8ddd0d62473c90a426f823a09bc6ea82ff0602374c6e88307102a115c3338e7288af0c1c40a811d04de37541808dd105fe374c10c94c7023a09bc6ea83011ba2019c0a481131b9601f405683071f424734a898de101a200c4261849c860f044c6e5811d04de37541818dd905fe374c1e183011ba208640a480d1015a0404018918522ae0a9c0c086a10d4609de2d984ef1bbd09be22b8dd1298a33f403181131b9604741868dd9060e374c1e19509017a0404a82826f1f4244940cc8de304ee05ac20982071b9909dea848f8704ed115ea848149023a03440898dcb00fa00c422b8de50a2a137467e85cd1bba164433384c709391646a8485908b9b54243348591a04e535a26ec14900ce044c6e5807d015a45e48bb91b52292541426e8ddd0cd223ec13280150706122c2b9815489bb05240898dcb00fa02b408e80d1022e04540188c2f0946129447044a38fc24794333803f2a21115e01884570a12144c6f086211bb9115ea8495070292019c0898dcb00fa02b48bc811d01a200c422b8ddd2992537a22bc58d0946126c33384a50fc1052608e80d1017a044c6e58117022a02b401880230052029c0e581c91bca376431f94c5061a379c67e8dd1029237741c7d4c9213105266178148823b044c6e58117022a00c461784570b22377408e81cb1bca05262c685ea823b00a4011950508ae034c2e68dcd015613746f394fb1baa1c0428480d5029237641c78dd10226372c03e811d1e7d17362c88ddd09ba379c01885cd0a2a14246f28de10c43163474f45cd8226372c0df811d0b9a377c26e8de70052008ca82845701a603541c78dd100ce01f40568101006200bc3f391b522ba22746c786e31ba61a84909411d8b2237742e68ddf08ae044c6e5807d022a02b40188667280a127408e84a51b2a130c2638de31bca376c6f08ed519f9164626e8de70052008ca82845701a603540a48dd9071e37440898dcb015a19a428985908b9b13746f380290046541422b80d301aa05246ec838f1ba2044c6e580ad0a1e17346ee86690b2318846e681bf0b21188606a94c50156539c84c8cfc8b9b115c08b8115006230bc2e685eba1e6128a2e6c4dd1bce)))) (q (q (ReplayFast.packedGroup 6 0x2a460458deb1e0a0b2c78b4a498896126a519c01f005e04c24eac30d2405274e05e9272938304b40958f40937f28ac0928ac492ab03b405149538eb61e5248ace910f2923e60f0830d082123a628b84e691b7130c8f1468189561a02296c50d0a59232e31f85051f39232602d805703711a0634093d0914f0a6c965484f822248321e2c6a7109e0f120c0ce0b04a60602451c10d0325227608681d30325225e225849e910f1ea476d47c98eba1e743c9441b87be42b43e4841a90eb17cc9ac482f8d860ac41724825825a003240fc6e70f25206e1ef81ef28b91bae37590168fcb4d241bf4713a7be016c9f046ed8d624822371c1ef1d5d1ac63a586b11f5a1b8c566874d15f21d1c3cf874917e61e442fe8271075e0d4c1d38151021644b2371c6b11f5a1d2c3a48bf30e9a2be43448bf10e8e1e7c3c983fd16c6101c3c885fd0bf610341ee86e30d1e2e22371c9c1137e16c4a1e8eaf152207bc9958a328dbf1dbc0b687c511d91b7612494268d631b8c37686b10dba1b7c904427586a64f7c1d68275085d1b7e36f868f16f51b961fe923e8dbf1e7c37c86fb0e961d3436f89d513a62fd458085f7247e103c73880d28dbf1d3437286df15d617dc70291628dbf1b943a5874d15f22d8c1fe871309121b7a389c74b0e9a0ec457c46e5894a1bec366874b0e9a1c843728713247e2be459a835b0fca46c43b747e591ca2304353829907a51c4e3a5874d0e262be42038b348e271e3c3cf86290e9a1c4c2038aea8e272b644a98955081e4e7472646e58df21bec366874b0e9a1d1c1e086e50a561c0c46d88630fca1c4c6948e4c8e272be44df89c1081e1c4a3f2cf77247e17f44df89c10e273b8436f46e58d9a345c2fb85b10e961c843b788e511d623043e186a50e0613cc5d246e38e922f2a36fca330bb22e9236ec7490de62f2a358ce9d180119ce0188021025d188651781251591177e69785df0bd716bc5dd45e9811214846a845e58eee10ba2efcd2f1789149e1ad935489474e3c2518e6302d234f2251c16302ba3482244c7ad1ca111de17887e8872b0ce4217438fa97a12d46d9438d8ca24baa168c0fd21ad09de7bf8d6284df0d640958ebe84cb1b3c38141818d9219920bec6c30d6905e636182b10d7505260e98fcb26d2043460140af8e761ccc1d140ad8a0e074443f40ab86223552040c0e72491004e02c8f0080234bf4761400d86aa0dfa001c149001a531467e800301f202ba001c013298a33f46ea80031bba16346f18de500221f2c44480811bc2141c25c861104ce18846ed4081801a531467e80fb02d63732008cde3298a33f404084b900223782040c013000637742c68de51bc6531467e8dd50102374400680d50ce622340088de10a0e184429d85410c4205e43808ddb1bbe379c13386770bd500464508013000637742c68de51bc637540408dd105da531467e8573001a035403180fb1b9a071430984dd1bbe17a42f28515098616cc6f387a30de6442a001cdd50102374417680130ae6000c3e5886f22b2004405582d1242a005424440ab802615cc00187cb10de00446ea80811ba20bb4a62800d22b202b46f080ff0a0a121400a825f070648ea008d4c52995000e0569505029e531467e8dd5010237440098573001a035405c80b7015a30bc1c18765000637942c38de309621b8c03a8dcf007e0e3410f84771bb5000e17694c519fa00342888003038a373405594e70c7e09bc0048fbf1039000e00680d5298a33f4031801105a237842578002810302b4a828395029d000e3f280030c7d0036a628cfd10360034009c0ad2a0a0542007c441093500360068dd9298a1ac467e400d801a05f46ee81cd03a20602006c00d1bc20e3c0be8ddd00e22324a678dd105da531467e9509015a54142518dd30026376c01f84b504ce47943e58081001e45646ef825f0a3e0e0c7dc881f1bb1004e2518dd3010e00346f0838f02fa377403888c9299e374417694c519fa54240319505088209948bc80811bbe147c7dc80d31bb20c2c13b866700262454252881684ef05f46ee80811bbe147c6ca42658946374c043800d1bc205f46ee80711192541413b8265093a3ee4069849b1bb20c2c009426584ee00346f0838f02fa377446494cf1ba25424293851f1bce377c38080810bbe127c33382651e7e37622efc5731192533c6e882ed2a12531467e8063071e05f46ee851f1bbe02043f5889f0a4a37940068de11aba378a251c00d1bc20e3c0be8ddd1192533c6e882ed298a33f4a84806300fe363c6fb91790cce22748c982671bb6110413b87a31e4a377c6f386a30e021b7a13bd4c519fa2324a678dd1094a19ca133c03f096a53a2006c2670dca05f46ee8519001a199c7408277185e15548f18715094637940e290d11b99128e2c6862320a500360068ddf1bce05f46ee85192a0a01c437282770e263ee46e986a3299e37441c788c905da39cc40e88a723f61b7213bc00d1bbe02040be8ddd0a320e3c03888c9299e374417695092a0a128c6c7826504ed128e46494cf1ba20bb4a84800d1bbe0204a628cfd071e05f46ee85190946199c2ef8de284cb0e3c46494cf1ba20bb4a8480ad2a0a09941c1881f870a53da389cdd9039a07440e18dc91bca373429788471c911b960be84c31bb900360be8ddd0e2605f46ee866709861b946ec817d1bba) (ReplayFast.packedGroup 6 0x4504038806b128236e626d90170c4a13443bd8661264d25060f4895f00de01b44a083a11ed60f743a38db9132b16a44ca4d8d80da01ac251496d9dba25b26b2cd8d1aca364a77ecd3309563bf29e9c6c71cd94b8e31a92e2a79717dc26d53bb80e201bc32586f323dd4e7e3348f42a65b07fc99642b78e7a3d6c15b83d8a5d3017497442b18d860ac473e83d70e621cec3bd87851a154e6e1fb92b919f94e3e9c98d12a70709e4a3e53638d6a1aec1859422962f0c248644b13a6c62c4c29b8b16a6c714cc29c8b208a631b442988702a6b71b3c3528702966b2cd49c987c8a6af00c4011920320fa509a9aac4f51175454e0429152a07f1dd43144e31a07e38f40748e30a07f036c06e903ea6a71dd421a451f8a3e50d440b4891a3e210422dfc5bf0a42113a26ec61509b91b8698c88910a120bc438086e0a137426c380904aa38b140c27a853b238a024a9a7d2eb269d4ce62af8b548c1b4ce430644638092118a9a8c79f27514d3639f8f5b8ade15b401a4f03a0ee1c0482041c196162dc41ef8b40827704ec0e08f03039e3d6a99cc79f0f254c6e2ec8ba0a63314243808540a59718c40ec8628a5931e7c7bb939f0c591a9e3b588e51182340416286a6a52f22c44608e0909ee119a681c7491a0505e60bc85231a154a362a7871e8433086417982a29a9706fc0e38efc9a6350cc6a581c11a612ece3618653055e1ada520ca41143e175c5d952738a464eea82fc08720bd40e603e903889bb140c07384dd22090f360ee83cd294d493e2578fea8d4b13c43524ef19de21da289bc3f707a5230e89b88c3259522b645690e2a49301ac0279444a48f17645075241873a349257bcae90b522bda74dce9b0005486e3c993950f29485e3d187610b2d484e03f82eb22f1483607e85588fc341dc7e7907120c61f847fc4ad18f420fdc21943ad9c0a0ff41d68ad0a4070ebc89651fb8452469a8fcc6351c0547ae15786532705478e3af85f11eed3d6620693a89eab3d546a584b11eb147660ef819490930f7c424912e947f28fc2e98bfca39f1bcc2e04a1b8baa286a8e1c75d0bee1e5472681d7122939962d88a0e9a47348c0b18e649a2b058468a4b4981060b7a503ca070ba617645a448ada6ba22b28d8c5f722c1143603e85bd0a1a4c5a8d0ce71040e18b28cdc1d7286d45c62e98bd0a2cf4a5c51251559462049456551498e923c1a520c5d50bb22902897c3df2829262e1a4898aa22b159c3008f790eba0ea42cb510b8c023de43ae879521ef077448a50f384fa088416f50ef85f20bd47f050eb900209cc18793cca1af3acc2e250c98e6e1cc439e8dfc90fb0454a7e47db8de61f6a25dc87d0975376607d8dd8823b0be408e50a781ce52b2846d497291d421ea279478a0a7036ca0f50439d8e44ba812c07f285d405e0ec92408a7b142429e46e98d7e1ba2786c02f1e19009632b8024a01f142c80748978e5a225a7f3c7ad28ed3f2e282950e8d63183c35848f9873a23e240fc79d103d3efe060946291af0ec446b4fa186724fe274ac0391d293d762ba8f5c9f3b1afc9e54f998d8e4d8a580c79f160122760d6889c9f0f1d74a2d419783b6065a7bfc7ab26353d4e88793389c571d947154f3f88124e6a226c56708993cce1af93509e471afc9a64f178e964a22786c01d21dd0fbe0e483ee9e0b08040024ee1803a43da0acc15d02b13b563a2935a9d531afc90d4e9f96f2421a748c607251936c607687fe90b7016c42d48fb80ca07348da438d80da021c10d810b00b600d41848f8503c223cc1e5914f071a05423f0c8fb0fc238fa47dc21311f645643e580430c7e367c6e5829320811f8610988fb232a20cc17d822904b236c4820829701d21c043f0921080b30164221846c9b6319a47a991590f963a44004863f1b613a463348f53103a21e445f8db18526367a6d5c30b0d6623ca1c7c38f1b5352f425884ad095236aa1c7c38f1b5212dc2598db09b53423425c8da8871f0e3c8474e859fce4182737c7a50c51225e399873b112d12f622084bc8daf0c5c36b87049ca30f7c6f74e498762344a36fc1450dbd38460a28f4a9c170cf40ff84349a271e846894e078c0a3c8a6fbc3fd085d37be1a687529bd71eb479984889bcf09b413886fc9bcb1d7c956835b080e4762680cd010ed522de08f88b69bc7129c6e94de184e248b26efc143027e45426eec7431f31376e1ee8eae9bb314740554dd78b52260a6eac40d1e39374e31a866a871f0e3c84d43958f560e526e8ce710aaa18a26e7c539214d37368128e41058e410a6e5c8150fae50b490c4dc98ec2166240cc819029d363e6c780d30c0e39ea6c7c6050dea47c26c4c44d09c6034c301c60326b12df63af935e96f316c42d48b788b47168c5be85a717752a465488deb1bdd361e2cc810b1fa1358e15b82269abb062c9524d558f3638426a8cf971e1e057c6bc4d3d852e349618682728ee71e9c1dc83790e6e1dca690c3fd04e9344e568879499fb0fdc56892b4985f175453a4c0787ba1e621cbc6c1072d300e3d0944298030d3446f44d58e9213543814bf5808a1184a07809097e708c4458883d2632196a5f8c06500c605c25e5cb8508ba2e825d2c33d08692e260af81611a1d2cd69c994af1b752c063ad85fb15f31be43c84ad99c0e27440a58d1295a31e84218842f272a1e4a566c07126a5)) (q (ReplayFast.packedGroup 6 0x894227941c927703bc0db46d1a4721b447ce43ad802a1d7c1d64937802a1d6c3cf920116023ddc366831123ea36fa227c735089e16fc91e492d8c961bcc35e492ba5923eb2492cb730ba22dea490d3bf1d2d232600a818b1192393c09682b6923b234c46846ab8fee1aac1eb491b83d23dd248bc0151eb64f8c01a48c9801a0d540c588c91cfa440a357c5f10e721ccc2e286af107d241e313873e92070d8c1aa812e8c4f005431348fd802a17c470792c9107d22fe727818b2661218637993c0907f17c47c74725802a4c2a382c015048633c4328934c8813102437b87928dbf270c43088d08da319449f6463ba56a1cac39a87a107ee254c3cb89d7208d18ce3798e26885317c49d343bd8d861dea0cac6010b2d04de32586f30d6e1ddc71340cba6fa06ea063c1d3035a081a037c3cf032901b600a812d269501ae085815080332b4c0a84015802a00641de902f0031009e31e91688033009c1488015228201ac00c806d04ee080c48e40238f5a448200cc023003201bc00a83b702623632037c027002a0064011812f00da01ac49684a300de10a431940b988721182039c439277901c62d486de80df0054036806b094610a4696402780de1b44013807122821a6c47e93cb002a080c036806b0046006409a89951a5901c6914806f004e005406580b90d36263c2ab89211fcd01be36880270a560054038806d00d6008c00c806f122e24dc09784a3024a0ec403992290c762534063869b107e278c4f388410f861c0c3348d271da6058c733406f8da20054037806b026e08a4496829722820ec4382892b00d608a40378297002a0ec4483876b11ca20f4893893a826f1b4400c8023026e01b40358725051624b468d8ea102c63972392c019004604dc6c646d1802a01b403583b70e4a1b442514725804e26ec0358015076e01bc14b822904a222fc347872512361da447288b11205246e2d789a09207269c79689aa917f1d14676480d84a60b9a392c7471ed61c163a687490d1e2522013d14100e201ac38284d1004e006423847058d2e4502368c0150046006409887ad23051a9636186b68cbb0494898463b80de34dc75546339cb6345448144db86aa44da16acd611dee058c7d142178d9e23420a1d1590f964f12064c31723950186145800c802b01cc06580b9002a246c064814312f2031c2aa80608287005434789aa819325f434789e0818f1a34347897e80c30b54039801502860a4406580c9018e02e4038806d0ece01844d586331b92136c2b393bb0bee479c10b46338d1e25c20a1c6890d2e25e2030c76712361a94368863300e201ac26884550d1e1d2c3b588eb0f862394458801500e601c4037806d00d626b44ed865d0b52196438287030c7618e407480611b6636046a385050286409a030c07100da018401e94e91f4a1f2c09f886f117e3d0a319c6a505aa1d2c3b588ef10c60a44038806b12c6134422a85a9101a426c366895f05aa1dac472884b11620a4400a807300de01b4035806105161a3c4d689db124a19744ef86590d86371431987250c7618e435b8957277a0a641e48d811e2a037c083803d1f49258e3b3891b0da31a7c9dd897a8d4b0b543a5876b11ca22c4148801500e601c4037806b12c625dc2d48eb91a3e1a94368909b0872121c9de88791b02404c3e982668d4b1dac47587c30d4a1c0a4b1c07100d6134422a8d1f0d1e276a352c76b11ca230403989770c6e347c352896a924317c44b1491b802a01cc345869b12f1085e06380b9041a268400a807312be07d410b85af1375085e038806b1cbe35ac7d98fb71f46142c7f54015802a085c4dd490380da01ac72d8d3302ba346210bc69d2281005600a8217136a240c16a829100e625dc4b587490ed623bc431880d12361b243a185d504c22682481c697002a269a406c95f00da01ac18d8d3b1385085e00a80730d361a4c4bb4015802a085a3f1c5b928e515ee1ef9199215913562d481ef0dbd085e93888e5116218d432b8659136a1a6c4b6401592be0b5493888e5116218d432b87670cce01c403586ff1e5a196402584550fc60efc1b38903063e0c6c34f84d10a56135436686d50d9e2484366927111c618d43a48073138e3b4403a87cb0f9a21bc40682371ada005410b8f070af61212768c06f00d63f0c6c049c780e201bc036939f1e2924862d789a10b521e7c7d68921138e1b0c73649038dfe195c3a487670cce3f6434f47e38dfe195c3b386670d3e0b5493888e5116218d432c84551e5a1bfc038806b09a214ac1d784d50d9a23f476887e291fb032c05c85568fc701c403584d1107a00640118135018e02e4038806f0ebe1e7c3c890170be244e40da892d22b61f8c48191b311f9472e3a486cf1a01197632e89da925723f42ec892a9fb301c4035898d2766277276ec5f724e936e63cf92f29277176449d49d79fb217124a0c3dd247d037e06f80e123950b5616a894092c717444eb4951a78e3cba4a0c06d00d6008c00c813509450b56036806b05aa09da20ec35521810b5681789bb018e02e41038d8d035a047c10681e90e8a257c06489410e9a36e413089950eda254447688ef06aa20841ea83d90f8a218c1ee82d511e605b420e86bf028a258a4a8c74d0eda23b43e2816d028a0a944a84db9818e02e41068745228201c40358db89283031c05c820d0e8a) (q (ReplayFast.packedGroup 6 0x4e7614d912293774b6c4dd539ba6da149e29383aaa1af1ce42f890d7107d4e662e88a82a72b02840db5393821e04c202bc05700b606ea9c7c75f075609b42e1538b8ad64c9a9bac40d0de24ec29a7c17328914d361289426a69716bc5ec4d1b886218b468d8630a6934fc4274534782224de2406c6c9101917ce2f9862ea68304341ea532b8e8619149a053278eca4e2a50dca1b17a9498693082e2a64b367c76181651f4d22b632388aca61717445e452f7a236043a979c75f081e17f43ca52c98b522ef293bd27714514b1e2d48bbe9ee7528c5154d299a523dca238c05d08e1286e2eb8a1a9f1b0fc47c652c3803a457a301c5670c0549f635a86b709ce00cc15c4225844a1ae2926d23d074d491e73a8231296115362a2854d01a5101620680d28807100c20280d2a47b0d4c1c8815102160dea91cc5a91579436e9b690daa4532f642ea8ba09eeb2b4c4da4d299a523dd2913ce050a52408a90dc5f71805485e2f6927ca41708141d8833d0859286651c85d11431283650685d316cd300e3cf8c028bdf1e7c4da862d0bfa2b4a26fc5ef0b8a451c26f84e3249948169848bd2a3ef4db41d551e7880e3dca8c0c3f1076246028d5c5890e7d460e1a993e1230646a608583a69e673ccc9af519987f6034a8c1ccf127bd290e4278a42a2d315a47685153840a2e92781cf0320e14536890831313b944de1aa83b71dfd0fae7748567226e0faa8a0c4e50d6944de9b392170b2944863d691a8a22f0edc49950e7863622ca6f5c203033637ac7f349df83ce034a4a4c9df0b811b463ce86e70d7e1b4440f45bb8b761aa2368c9490da1170e7468792831b170c0c650d98eb63dfa862c79f1d2217c48d050c383de270a82dc0190741106e14d831b08354166193833301a538863cb81d71c41284e5bb85d914253e563ad86f30f313bce0ea81549abf02fc06782068c1318240694d359a6a357c7ca81631de5357e69a8d5e9e0f1e842128f069c77416c71bce3b09ea13c471b4e3ba0b213f471d505b9c7a41a427c905aa16f0ff4a4a8e5ea13717f483ec6fd0f2d417e82691390bfa3dda57cc75d0c122be2065c0cb0371411e89c81b6a08717ec2fe83ff1b21405e2fe8d9096eb16a45ba4feb881a4d427ecc7551ed649ea7b2c3df03ea3d946f74fc384d63d7a7dad0bf22861e6273dc6fd0f3133b69b3940898073dac3c84b7b83ba4b1a5b9ca3306fd27861fb92b90f424ac44f08b359f0e2cd24f0c3f725721e8421992b113c207e44678dbb0f2527861fb92b90f4210cc95881f91b76278497a87970e66146c374914c93c30fdc3d092b525ee1e4a0c6c3f7076e052460192bf031a0cf4104497fa5720e4e19e8e7a83270e4c0c983631f6918ee1fb92b90f42080c568832d1fce18c42fe8cec8b87052426dc5f10c7505261fb8fd309b60d541db8c03257e3bfc1968148856f4b742e1897f12de2dcc2e8924713c22dea00ac015056d3ee600a905e9f6f00548a94fa3802a4e3a7c7c01526993d6e00a8f5a9eff00549cd4f6b802a4b227a0c015269d216e00a885a9e0f005490d4f01802a4b0a6c4c0151b11376600a8dd89bd700546f54d8f802a363a689c0151a2533f600a8cfc8fcb00543f24181802a06022f4c0150bd1213e00a884e9b7f00546df4ef7802a3d02768c015222d270600a89c095b3005456c46eb802a1baa59ac0151669004e00a80129d2f00549ee448b802a122a055c01501553a1e00a94be8beb00542fa4329802a0ca2741c01528a939ee00a92049ccf00548214e5f802a4e4a72ec0152731396600a939c8bff00542ff494b802a252a6ddc0151b75392600a9394889b00542264e27802a3c02703c01526e9095600a82549c0300548734dff802a46aa6e4c01526911a0e00a86829b7b00549a34d91802a4caa6c6c0151efd33c600a8cf086c300541b04465802a11926bfc0151bfd21ce00a88729aa700546a94d61802a3ee26abc0151aad0cae00a832a902700544094d37802a3642693c0151b79215600a88549a43005483e4d1b802a4362676c01524150cbe00a832e980f00548614b15802a4312069c01501a52b4e00a90b6806b005401a48bd918222f24f3c2870e3d278e203923e93c300543ce85f1119e3a448d549db941e17645b9492b802a1d542fb892a93af194497748c99d8e17c446449c79f5a17dc3cf8d9b0a3a37424dac0150f3e3a1a492c5f127ee4c942e445c392fe1a644bf8b15124a2dcc92385c316e6491c5c38b43136a2e0c96e896f0be2271c72c89d71caa2e045708a6f069a0f7c938829b13b5277e40b868493b74edc47245c38e2e4b721a0c0150f3a1b9c35f890d1db61cac3968e07103e47c435a93930b860d040ff81b5265a06dca15871e8e2f00542f88e0f228e271c13087170a9e151c9c98e0093af00543af8f77081e46aa4e3c0151c1e17c4397872b10ea46aa4ddc567247e21d48d849b5934e4b724d5c7451db5269e37385f1107e1abc91387350ebe3e747a293f6878b0a6c1e249a187224fca054c0a90b9126562ae87271d064fda4b1c75f12c5263e3668c0692f717c44bd497f924a4b744bec5f10f3e25ee47e8dd10e6a4fc24bcc75f11f925de00a875b160239ea4b8c52b1afd25b63ce93d292d70f7c7ee4963802a0ff4724495f8bf6451a4abc75f1a41253600a879d295621548fb49498612) (ReplayFast.packedGroup 6 0x2c0480b881a93ff4f1c40d49fb8e7a30249fb49eba08a11c240dd16310362eb24efcdb524290fae4e383ea92cb1dbc91a88e308ba21145a38b9516363944572495d8f061e144ef445f8d12117a498d38d1339239e82293a287d70fac904445f8d16117a442d2770e432e6c96d930a8a63117458d445f88be14c43b1835304e20ebc1d183a703c222149ef923d1dc226e439048858a620d4c3b183af04e20e8c1d381e108be48f41a983af0e8a16ac44287631f5a17dc4dc8f6a910b221452048d380961902298c53108be234c98893c9148213ac46acb5f15ea2fac546939d1661234e988868f056e117c2d88a41153a0fac96b47bb8c9a4bba390d3df04861c4c9f0884f0e260d4c3b183af04e20e8c8c18ef7092e27443c7922e8cb70d4c3b183af04e20e9c3a2814b0b5633c222fc65b08be0ebc13883530eb60e8c207924c8cb7117c1a9875b075e1a3c3dd8fad0d9a22546cd921b0a560de4381822911a6235445888e70ed21c8432d89a8912b16c415b47bb8e8a117c1a985ab075e09c43ad83a307fa101c3dd88859cae435a22fc53108bd162e127805d070114c63d0864888bf1a3c2c5845f262213ac442874b0e9a14c457d4885971613ac15b876911d61f0c50288850bae14e485789ee910b1da4477886309d62a148618a268e0f173c2eb8a388a63175c4fd445f8b161d6c34782b70a622de447e845f15b61e7c574870714a5117e3ad879f0cce2d5422f888516b91c1e36990b488bf1d343b488e51182238c3838a0d0c6e217c95088f108be22542e98a0913fe157c60048958e9a2d8c5888965069a30042b18640910b1d343b488ef10c6238c42288e510962eac3698a648e0f1d343b488e3108a239442589f10da627ac2e98a628da723bc43188eb0f860c6c49888d08a630adc33385b1063a2bcc3a6876911d6238c3e18845167a14e45ae90af26710c7659b85b31476066418e8aed0a722b6c804831b14a50c763a6876911ca23ac47188b111821f0c4228531167623c431b885f1c12380c22f84591c324ce43548df9045a135c3698883110a465444a92150a721c1c857831d16a62c3c4ae8ddf069a0e2a59dcb59150e1d343b488eb0f864e74857853916752cde8b3929b25321d343b488e511de212c4608863166e2ec42dd8b0f25c22ca259bcb5922462cda2c5c75b0b160edca4c8cfd27da1e846898af9216e0cf421a81ff0f77445493a458b8d1e162c98884eb07d649d22c5c68f0b161e7c91f91b123363eb436685f70f3e0adc2d8862f0ede14ac3dd458b8eb6199c51d8e570b16435c01884972765162e72b875b051609fc2c58033092e361a2c5ce570eb61d145fb87390e7a0dfc0368227217e3ed42c5868497ef395c3ad8bf706e633b42cb860b0c023ec49984bf78e8a4aa49a743eb8c020faa59bcb3b0b9e2cda5b4c6310bbd2d563a6876911c6226442288eb0f862394460884b26722da49db85bb16ba39445e045bb869a11bc14d83c90b762d525b4cb25164e253c2af8145260224da59ecb6917ee394459e4e198ece177c3a6876911de218c471884511d61f0c99c8e1917ae2d745e08f65165d4ce65348a5f1ca22a0270cc29b161e38645945167a5322ec414d8b270b9e2ca2873c79f238539e60a28e790ea538d60a28bc08817102c71a8952a14b4ce45a94bab8e9a27c489183df070e439c20b481ba2ce206ca454a3ba73e49d4502948d0e9a16cc1ef834d0ed6517447288e310962114856912f214a0e1a50ecbab1476174450e4bab8ba617645d549f1a73a44bc1ef82a5033e37bc4f8537f84064dfc08681b6855b09ac156432995a21e841fb919b15f24ea419454098246190642281450ea60e2c10982f9242a20543d986410ac21ca2844c79f16021d6c2f89089124a061448a4247848e2dca972d2e517ad500e2d48b94a4670d1c4d6874d258e48cc75d876d008e2394471884527fa2efc09181450ea60e2c10982f9242a20543d986410ac2237aa00cb0112494ffe2fb862aa7db1e7c9f653f98bda1672090c1211b354fb61db8ba4a7c705549f981d508614f7601884e8974b1d6c5808ba4a79717dc91f84230c55286650c85d929710ab61568226a79316a45e153c78eb623f29e0c5af15d94efe3ad93bd91fa4d468b385d90ba62e5a090c5430242124223fc47f086549862a1854b1cbe25dc2fe935115a535a628d851d1121124691f8d691f5904862a58491247e17dc7d681210b293f0e1568fc2a14b39cc1c481c7033e041c9e488149fa73f4c8528183056a034a7d0c6c724c23e823e4c79d286e36ec3e453bba412180e301860112294ede5778bdf150e11bc5ac4afd8e922bf209cc3cd03ba04e41bd4e138d8a1d0c70952e7a5ce2b028c6d18d15d9435e9d3824f0486435a2cec6030ace452c2ce53b38ad23f426c3d3b106fe04b44278d86a7631cf41ac8fd0a74f0de41c0812d1b914d3e036837ea1af01b46e4837a8be707f42f946e181d21b825b9c35716e52eb657285d913f12bf63a5874d15f928f639990d6943f2eb450f85d114792eb62ec85d3175930262f88c08a63744d43b6811f11ca06d4425934e98130f347bb419383be064a573cae70ba22bfa603d31b145d2dae82f81850be2245259fc3b71bd52c162b58c06953b13ac6048b6b160a2a749ce8b3ea73f2bb42eb89f8974b344c7d18e5d1749)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f0c12d801707170fac34d8126846f08dc4088876824f2f0c5df863d042e340c8e58a8105320c4ca438b950d924d6c7048bbc802f096c85888e5107a2af49359127024e048c00b86971779005e4cb89930e9a18dc950822f12ea10f400b8b950ba215921a8cabd150250f45de86c51d4d0d3e030936884b711d42ed83eb094a1a6c34b825a868b2cc420e8bce84b7096c85888e3108a3944472874d068a26b45968bdd06aa217c31b92a10452237c025837f06a20d3c08f87a8868b1d340a290b111c622642bf85810a2223b43e288eb115609740f68913136e2f841a2885f254208a4025837f023e05ba12dc3672162238c422874d0e4e158c9fe825b135a2f7442f88d32541096e3a681452162238c4228727071615842b188ed0f8a07b412d83e3136e2f845b1885f007a037c54e43e383da2f843a681452162238c42287270716096c47588ab121e1d4c1f193fd0ac2158c47687c511ca230442f92a111e2012c0b787b70fde04a22edc68f08ea129434d90b111c62114472883d0e9a22fc0f689ad0bb62b120f6c1452162238c4228e5111da1f1447587c311561d3431e825d121e085c68186cf23960994336831f00ce096c44d82a103da208c0388171232600eca7448bf9ca22b245f38b31068e449c489811f0c4215742af8bcf25f222fa23acadb0ece11d453083eb077e13cc5a94a6196a62b743b4847511d622ac5308b5b16be009c5a14a618d261da44718899108a05145ac8b5b168618dc23e92891cf2160c2eec6cd07ba177491244f394c2501c6eb447595b61a3c531869b16b62d4c31e869715ba1da447587c3115623944588b79052a2d7c36782650cd614ac23a84f309a12de66eb8a6102a64fd408a828d06f9298e34d8b530ece0efc6eb8a6102aa133c140828d098e033406786fd0fc129866eb815527ea07549924a178e8a3a9a279c4551c122d620f9c6cf08ce13cc381416f828a01c40b781ed03e64792487c63d0db2120c335425d8c7a1b6c12e47a98ed223b43e288e311320514038858102de07cc21c8a9c8c83093459e45db91ca20f4471926b0c82449a2dac2e105ce20049fd4319845223c431e81ef0dc6107c5f883e507c60c641ee87a90b6a29845318f170be2243a2dac00d16f229da287c63d0c1e285c23e81451e2e39e42c185810db20f942da85e71142176a18cc319058a1aa46fc850f20212de608f807096c707bc371838502e12cf631e8d030d9e472c14c866d06260b7c12c93fa96771b3c6f182648bff03442ff48ad8c8622b259bc75d24352c5e3d4928c962303a498c4a4181ce29023a7c0e70e9d27ee39b89fa80df07740374b0980623c3257dc79f25e52bb61e58b1690fb0e6c43e4acf843646b255dc067236d2a760318fa4952b00c4715495b8072256a535c353297517fe06285fe92973b1c4a54a65819a3cfa465c5671b1120d625788ca8d0300fc3404081838a0202072c0e51069295e9638be894870bec84c4a418a0a41ba3a7c1c5286106064a38180804f1d3c013425584aa4e9a51dc767077e1a1c7978469126241721b4c3eb03521d9c1df868b0d120adc51d866706d229049e3927894831d343b788e5118222c44718eb911e23f3475d864117290da65ef876f11ca20f4893811f06d211a40fd905d02aa24c47974a3ba60a1dbc47587c311ca22c43b383bf158e28345f08acf1bae504c49b4a0d9f9a2ae231cc76f11c62114a1e863914d51a1e9fa8cec8cb32c24a1e8a568c83011c422834727fa502231cc02514ae2a547288a6488b3116431c865886d306ec0da804d26ce1fca0d4c3eb02661d9c1df86671d861a2473a91bd0c6e04cc3b383bf1d861dbc34388e511c623044788a0906d206a40d581a31f4e38fc7c189d31abe074c409436986d2011c51189f9120a048c3a58640941304cc76189f715522af40d18dd726ce3e0a4ffc5d3157524f602e90808f334fd49d081528df709243cc90808df32f5c57981f500e1117e2d48b2487d7117c12483eb001a20841aa8ec70dba1a24161874506ce199c3b3868b0d1e0a54148827f056e27fc0cc882502562704234893d055a4fd474f806d0eb64a04225838f0d0a154437d86f90c1e1e7c72c80d31ba203543c78a0d12ca281683f9049106a3eba4ffd3bf24cd277e135822692cb48d4498c45d12622b9249eca431f863b42498c14517290fae22f868f056e0fac12483b7222e0cc43cc893d0d1e1a24234896521011e6602a804f21e60a5a1f5c45f0dba1a3c34583eb0d1e117c34484690f323bfc39b873d0dba0adc4988a0512ca27fc93349659dfe1cec39e89330d1e092486b812d13be2592502c7670d1e3a7c34484690d160adc1938293140a15446a749df8d1e1a2c879867d0502114c968838e92cb3bfc1248297009a01e449a80bd21911e6622f868b0dba1a3c1f5879890370b6492293f88f3309fc148829508be1a2434586dd0d1e092415b875b08d21d143cc881b14920e3c2a88555016e02f4502481b8ece3a7c16183670e7a0d141ac83731262054c4b293c71476206a4b2c7671d3e11a415b86670aa248a48c6838f0cee28244b289df1c3928ee3ad91632412417c3cf8a05036a4ea40f48dda8f331d6c06880cf0df22c0420887990c0a4822506cf3513bf3c2c7938f151a8e0bbc10989df1ad9282684a90490e02425a502d3c71806) (ReplayFast.packedGroup 6 0x5c411982b704ba096c5e9879f137649e212ed0b111d61f0c45588e511621d143a692a11f9a2e7459d94e5174108ce06483eb02e2005c11989a904b62f4c34d812084b73b941ef8721165508ce25290b111d61f0c1f5874d002e217c950804b0d3608b4904925d245216cc8068f4d04c908b659b80c5092105c63a68b5916b618dc3b488e511d622c446087c31c122d1c7e68b430d364d6c5af416fa162238c42288e510961d341a6912f22460a7c60093fd02121f8a0b6c737276212346e440c98e9a005c3b488e5107a212c064816d02de2b0c54393b7224e2cac08f8e7509d626a43ae8fad0f3e48fc2fb86d316f6349c5f0416f8e9a1da4471884511ca2304425883d116215cc7048eb902de292c2378aab004a27dc37185d702e105be936816e82db2d64534926d156104fe26993da81931d343b488e5107a005c09f816d01922b0c8938e751736175493c8bd303531d7440d40c98ae603220b8c3dd247e2b02064c74d0ed223944588eb91c120b0c47188451182212c41e80c902df012c47886370e9a0d1c893822f12ea4ff421e81050f721edc8eb87bd0b6e16e40c386a9225e0bdc150416d82da26a49848b3717a505b6252874d0ed2238c42288e5118220f445885730c6e23c47048eb902da24bc59b92e682db012c3a68347224e08bc4ba93fd020a219a09fc961168e2cdc2ea8b5681bf182c3044071866a1b1c2da401780e2005c5794071802e2f0400b80df07d62bf43b488e3027e23ac3e1884502da09445ae8a8b1ca22cbc006811f0df201c40f4869317d642bc29593911a1905b606f813f04a20fac57e80170ed2238c42286c90e8a2d745e08e51165e003408f82610df104fe06f83eb15fa005c3b488e3108a2394458813f17be2d745e08be51e5a39441148b2f004a0034516811f09a904fe06f83eb002e04fc3b38afd0ed2238c44c884511d622ac5ef8bc117062f9471a847d1ba639e42c185dd0d3d04fe00b80df07d62d742528afd0ed223b43e288e3108a23ac3e188ab11ca22c41248bdf13622f045f28e510c6a2cbc006811f0d362fac36b8fed1e5a012c0b784830daa19aa06fc01715e6005c3b383bf01be13cc5e040df8d2e005c56380df0cb22b1c3a683470ed2239441e836d237618e45ef40df802e2bcc09f80df0ece1a7c0d482b7002e0da451d8bde827f005c57984a5002e037c3b788ef10c623b43e288e3108a239441e88b1158e0d1c5ae91bf224e1a3c02391bb023e2f7c5cf89b117822fac5f28fed045e174422d8e51028a444c0918a9d179a2cbc48d817081bf005c5798767077e1a6c34586c7066a005c5638347237e08a42da4017827e096c1f580df002e0c6209fc25b07d62bf43b488eb01be005c12e816d056e2bf43b488e3113223ac45588e5116224fc4a18ae915de2bc4529885f0c6e116478b847d046608b436d866f04be20543d98563027e16020b6c745066a1b1c57788b50d9a1c640b6425b81be005c12d868906331a4c12ecae115d22bc48358af484b7037c12d8aa915de50f4529425b8ece005c06f825d0d3e06a4577825b15e909763b383bf0d161b1c19a8afd0b6a08a442f8aee83db1d341309229167a49720b6c79d0e3d037e23a90b111de218c471884511d61f0c47288c111621d343b3801701be0fac0b68127028a13cc728828b052a0a4413f869f04ba07b419183e30632301a191cbe715122cb44e1831b001a4fd469d4319a162238c4228e51113223ac3e1874d07c611f45d08e790ba20f741a241ed970207b45c2425d86ce0b0c3649487053209740a981551e924fcc08a802f019a1ff212ecf0b1e4e3c546a3821305da35b4070880b101e456441992151a060c8a0b6c69308ea05b412e80df07d6005c18c431d93a6204a18cd0b111c62114472884b13e223bc43188ed0f8a226446088b10e9a49dc7b989db24ce4d4442f8fcd08b2143c2d9831884bb1a4c0b680df07d611d485888e311322114472884b0e9a005c15b825d177a2f749db8b2b24f211f420e83dd1cf109763a6834b254105b64b680df88ea42c447587c311561d343b38017077e037c12e816d026606a4761869f137e19041f1416d802e11d43b383bf01be097485888eb0f861d340b6831d0d1215841f1c63d042e1b3c537928915010c7612e87670d3e0adc1f18667004a0c749e38b5482db005c3b383bf01be097485888eb11561d340b68689049a2cf42b0d233158909762798bc282db037c3b38017077e1a7c15b83e306d228ea06fc767002e11d41df90b111c6211447588ab11ca23043a686ff0d161a4c1f1885f0c6e4a84478804b02da04cc76189bf141209741a3822f287a25d492393fd087a041419a87b9208220dc191917d01be38fc0268d9e82db1d343b383bf07c64a840b6834a87c713cc5de434ba162238c42288e51096009415b933908de14c20b6c767077e11a482e8cdb1caa4b7434389651e5d03265068ab6802f03241f5801715e218f457e876911d61f0c47288c10d362bd434b8aef15ca4d6c95040c9802e2ba43a5869b08ea1dbc477886311da1f1447587c31156239441e801715ea2aa44a1911307c606a44fc8af1024a44cc0f786e3121e032410b8d0306960a840b691d711f50f8e00b869b15ea096c34b8aee84b71dbc4728ae5231a174494b8aeb21122bc200bc4752162239445888c111d6)) (q (ReplayFast.packedGroup 6 0x514689840102723b9c0ba8bcf0be202a4966892483e30edc2d187a1075a173c0f8843121fa03e410480cd03b2254c83e41f18b460eb481787a108020ff421281551f4e3cbc0f882d1142507c65fc81f1146d0b462ed853920e216dc1688519270d176e0a28b068b9f1e84217843520820ffc20090fd041216dc07990711e06367c3c786fd20ea199c33c86770a0e3fe49279062875b40bc4f48bfb075a1e644c18b0a8b770a6c54745b9a2e228c2299c533176d16de90691c1086916967f184a71b2d168607d8556841f0de41bd805b041d160e18286fc8aff367c25590628acb24f41c045618662445c89b86fa8a1f0ee49ef93e106a61d64535810b258913ce1508027174d135694789ee891b120c2ec89f2890727b42e98a7888eb1d7c41f43e18e962d2a14ec29d07c111be2d78b5687c74b6c1f14459861e1e4a20fc2290e451076043808305c90f8e3ae8602871707a472642e38d8e021c041949b05c50db6904836ba7b649147c8432ba1d20caca2380d286d32adc2d28abc86a32e642d08b9486971b4c5254345899218a219ac5d51635049e09389f684b72c7c5908a5d162642ba093c5d913fd04861f281470711032605b80c30685005e0648af30192005c2d78121024e2d745168bd703de2504a2e41278242005c2d780c916ba2f5c1b48b2f1a223432090c0170b522f04064c01701921d9c57b93c1128a2cda064c0170192048412d83690b5e16a45dd8a230ba60db2090d25b01930cd400b81210b5e0da41c580c9024e05ba064c0c90e86048400b85af066a0da41c5874d0ed623bc43185a908be0d1454087671d3e2e542e88bb9083a0f74348841706364f221a2c5a915021d343b588ef10c6239441e923906a2449c1a293c88193005c3a681210b5216bc19a836906960e2c1b580c9287a049c55c8aab0ba2344455f438b89d62ca21b5d3e914be344498f434b8ed623ac3e188e5118222c43b38e9f15024b24a1e838b15790d160b389c282430d1409086c9069605c63a282608243005c2d882b7002e0dac1b4874d069616a41a2812102e207bca2e83dd0ba648fc1b6c45f218a2ee20b8c76b11d61f0c4558367058628a431b8d1f21760fac34d8a2b02e228ba1b5c34b002e1d9c9918961166d0d2e00b85af0242289c2ec9376868b048400b834b0b520d141b5892f166d0dae2d483450e9a0d1c8988f21166d0d163a68abd068a288a1a5c0170b5e04843a68a2715820d161a3865c824f2cdc76390e682431d341a28335002e0da41a585b10b521d140938121129e2cda090ce551d8e048415b41278ed623ac3e188e5118222c43a28e5507d6049a1a5c01726861a5c00b85af0ed623ac3e188e511824a2c31b8d1f07d64ddc5ea935b12da2f621a2c3450e861b2400b833506d209842d787670bbe2ca49bb85d125b62f1a1a2c017068a16c41a582b686d31d343b588e3108a0d341ef838902c251721a5d30506962cdc91c434b8b521d343b588e5107a449c47a8e55166e1d9ca018bc3177a4a5c3478a56868b16bc2d4874d0ed6239441e928b1582268c4cf86371a3e42ec1a39127009608bc46f812326ee1744a3a4335802e16bc3b3932312c22cdc5ab4313892e3f4217bc5f1126d097e58d85371651032693c8d111655005e0648af301922eb417b80170626097c1f5822c85ef1a4c06480170626097c19a82f714a62bbc56b876f053623944608df90d9a3eb217bc0170626097c19a80c90d260bda19ac7451ca90bde01282f686471b24130431384be05bc00b42f79a222b9a12fc0c9231906a617793ae819306a406492588353032400b92e50352343211bc439106907b688d9230827f4bdc09840c983da032400b82370d12301c09f8fad092214746af93fe827f286c93a813f201907b600b80c9046e07b418983eb05ee1d343b488e51096097a189c0c90d120c4c0f6874d046e1da4472884b002e097e12f923f1f5a12441ee851d1d5e07a49ff425f89d6097c46a900d1186134c9ed9166862707b40648767077e1b2412686970d1216d4189874d0ed223bc43188e5107a1d0c13082931b3e107c0b2912703ea2b020f6c74d046e1da447280c9002e07b41f582f7045a2304275831994d22d7c5ad88a7161d0bde3648e8b04a21d7417b82911d9e09541bc844127610bde13786c91d161a5c128880d0136060496f846b0882361a150c53904c907b60f6874d046e1da447587c311ca20f400b825d1f5a17dc5348b5f12c22ac4366834706d61a9c49b863d16b509769b98b5683db1d9c1df874d046e1da447588ab01921d0c12686c90d121a5c0f642378d260322119c7670d3d05c602586cf1a0609943358215046e3f2a0b7d305166d01c634d80708193005c0b890b111ca212c06493b7110a2caa064c01701920fac0b8823302de097214fcf910f464f6a12ec01704b7244459b926682df1d3442f92a1009642c447288c111e218dc47587c3109622c42b9802504be096c15b845902de14c212dc4a5004a217c950804b21ce096c12e88d484bf2a242378b2c84bb085c8068265150a173c7a6425b8eba1e749dd423396b21d343b488e50466009492d42339182212c5348b0f05361aa409f85ba82e303241f58171216223ac93b8233056e1d3495087c31156096c59d8f7284b725b45e5423387d6005c34d822d24cd05c606483eb002e) (q (ReplayFast.packedGroup 6 0x435a107c3590e6e1cf4a4c809d076e02ac86b8e23041d124e38a82971fa219f434f448388ba29d211ec44d2411083e2498fd0813b02740558765076e0d4c10783a704e229ac018938a813b02ac1db9267047a1eb421a8205013a526459a423d867e027604e92670f5a0edc0559499090610d40fe86a7047a0dec39e873706b216641db80ab1ca609446788493892e1a7a11ed2670906526404e805b076e1eb421a81fd0d4e02ac72982510486213c34f87610479120e143809da4ce0edc055848306620272241d49906f21cdc39e83810f5a10d4335920f047b12542cc409d876e499ca4c809d084a1c9a04ec32d076e0e0404e882106f20d5c9b792670b4a52641ac873b0e6e1cf43d680ab1ca6183c2b983670862483c14781fd0b323dec0698499118a1e8c249858b1e4a4d741398f290d7a1fd401b869f0cae496463389a50ac21e1c0338e37090608f47148f710c82407406e850c847b0bcc11e926305921a8c72044958e8a1ee402d8375048619c424a47b98cfa0a5a37cd20f0b311aa687e81f08b17162c56643259d2a1f4441b832520a63412353d20f2742053a32ec6310c5a03f438e864d8a36155231cc74524624bbc58245a39f5a14742484495a02a45a401a446ba6422a3a09cd4810d4d02ae23583b7015604e41c09481009a06ea235c3b7015604e409690f9085701e419e81f18f4210d2055c1f101550fee7a58cff1a8d0ba62a8849481570edc05584690cc2198c34480ab0b1604e4235844127be443c0a9838125be37ac2d185510b3e0664209874506ce09dc1f4842b228a0a5c139880105d2386c1fd849514e2375c52743fb8bba15941fd87e90c72343a2b2cd93209e12bc82543fb9b8220c481d423b9bf62e2470a40ab81564d340558139076e526412a864704761ddc1288664847702ac09c83b71ede526412a802100660fec011859f0cae19341288689072e3b3c2db85651e6e09f46cf90711f9e408471f8ff9059208ea326c139076e0fec011865c892b2e3457187b71c210fee09c8b3f0b461542055c5a301560fec1db87ad0cba0ada1fdc7ad0aa102ae09c8b3f0b4615443a281390ef61a7c1db83fb2932435c37c8287049210d421786cb03fe1aa43268033102e125405546f98b461a7c1db81392932435c326803310420adc1c788170cee19f414b833126de1be23dbcb9316ee14dc5c745a38d2611a41db81391bd6168c3a287191a9e0ada3d4c145152111fe72f847e8df31af43654687a6da0e8231cc4b9095e392a2edc6871af114fe41c853e87f709c41fd45c18536340a2b2c2bb057e02f406680d1129506963658426827304e41db81a507021d1431c8378834b0a3409c40ab9c023e1435d86bd0eee02ac21a413982721d1437c85db076e04e42e081a527be2dcc2b28715072e1a7a0d2c25108d206944ed47739ff2058c78741a582720edc2ed85c1049e09243b981a5071d1dce40b849f0942353444b803101a21ad435e8131159e17920d2c3b70b823a0409ec13d03491d666be84a91af517062ed83b70272192c2e0856506f220841c08297056e420433e8679004201541c787591c661af447489fb0aa11d6636191648b831a2423482b70eb20924121824f0272176c1db838f102e192c3a286770cf6170435e939327ae17923acc6890d1a3a7c1db85510b4a11a42aa8519034a0ada2edc3b702720cfc198828727be2dcc2b2837910420e041cb87370e764dbc84080210eb2176c3b9869e8f3354048f280d71c79176ea4c833f056e0e3c13e94190bb51d6640b92af0d791c9e3d68d1a8e4311a46a747158f4e1a342db46fb872e389c05a46f98f563b6a371c4e101a51b6e8548bee8d8b36c440646879fe612bc7fb43b98d6e1ae4044862685130ee43d38434827304e4144868724d20edc353d0f907011a1e1448b7327be04e43d583b7067e1a2c2db45dd9aea3f7c2578fda851304e42ee82892902390a2eec3b70bb919be1028dba8bbb04e4343866f0f561d142ee842f03ae1a9c349868b049e128c23481310062127c354c38f056d1a9e38a90d1218d1a1e19f81388cdf49a409c466b86f20d5c2db465d8b3e353a304c6091b0119666c0900b095e404a320c2f305f60be48144139a4b21d1409c83b7051a44241c086398e6e1cec02793928c0700c40108130848f42041c041398272180c12383eb076e094475893e522765264840873700ba3b3c3bb85b724ce3c1c68d4609a00a12ac80546038ece0fac34f45dd8f32083e1a9820e8bb7122c8fe868487f70d4c3b183a307f60d4c3b1924c8b9f12841c745b79a7a10ba2d2c7ad22a515fe74285a520a236722b0d07320d21a8c80f45358426372ca36450fa15241c2229c57d20cd0f1629a8539174d0eb639d845285a33d1c6a6927a827304e474f81f1877240ba09cc1f10272284c1db81f102721eb416893ed12ae5262168c69f04a23ac4840802100ba013c24f81a58afe417209cc2b70eaa0ee473382d10a1e04e45748b2513320d3468983dd07721a342b08bbf075a2a0209cc2d10772143c3cc87550772399c287868d293215846899143078a051478c813914020a6c4f741398772399c3aa850f2932344c09c8ee7034606940cf8e631be60fa477c43c595e22b5c5298027117a229a1d6c63d0d9e0f12168c3b90a1e1e643aa8e67145e2bd45e189b91662) (ReplayFast.packedGroup 6 0x470c99193150ab22bdc22f874d07be4b620cfc19f0b962b5c3a68b310eda23ac47787c310c62c3c3cf8b1b14be174485789c3164e17c44b845cb8f3e005c2e5916315b617c44dd8633258223ac47187c3108a2d7c5a98b4716b637bc4c683dd09f64e943cb45cb8f3e005c35085cb1d3a3a8c3b689bb11c6211457a8e511785172e0cc876f11ca23ac471884b0f8621143028945252a294c57282f7215e172c57846058e9a0f7c15292d926390a963a682a5069a448c1ef912f070e387496c846f837e041c0bd91c70431067e92d8c07175a1dbc472884b033e097e50085d91635067e3a682a507be44bc96c819f13dd042601683af002e0184084846f26964f049f4874d06364b644ee83df04bd042601683af002e01849149205075e46343a6876d11de218c4718845005a005c350825d0212157c89183df070e4b6445941098e9a1db4477886311c62114472884b005a0ebc00b86a10c6a2634942804b0abe15ec891912f069a30041c3821900fe085408493fd087a46e22afc55f0b031754594455f94ba4b8458f40618e8a0edc44383b71d8e18144648061166e094e5dc85d12805018603092790c0a0edc1aa8ec7005a192405cd163252a3a8c85888eb0f86094c85888ef10c6238c44c88eb0f861d34948898d250a012c32785d114ea2e544c2898125b223448579113028a157c1f295170b0221ac23e80b88c9f2a0c5cb84fb215d094e3cf875d0bee3eb4129918b0d9a47d46df46499d8e04b4095862706ee0d543a2875b0de609ac225827f23dd19062f89251122d18161db802d218a4d421dbcec724ce18141db90d68c7319443ad86f3089609e48f7460580c2499c3a28ec706aa04b4095862724120056467818b002a1cfa2e5c4fb131916ee4aa80028b6f165474f43d9a54a16dc45143d387b20f4c45145b7819a0aec1e9458b8b8a49ba156c64f055915a643a80d28ac3176459143d387a607741ec426b9d8e01b4325826a8ab34f245f745218f46444435a44978d86521a135c26b1ac50c4e36d8275212907c63d181f100660c4a0a4c521092e0522292c69508d1148683d8da1096241fa215d0f90855125e25b84a91b45096e12d8b0c892b247c7ad85c689273574937444d9dfa3bea21acadf14da1ea45b2442ba94a18c21dbd209075b062c2b684e50b9503fe1aa8ec707aa3f4c0d881ad01fd01c63458070847f2fb42dd8b3284731cf41d640078472001c11f4071849201c21bac251072d0d0e044844921ad0c4e328818c85131c3c88e427597c611745d1426fa1521eda12ac3970d82389c9b14111819a02ec0884225a116369c257908281571d14055804d01ea027605e809c83e3127479287a301a208920c6c6bf1e461ad20bec0cd01760d0a0a4cda70956420a088c34328cd00b63d0895700560edca4c802d0b4a044424483ff0802397c569895e82230edca4c802d02fa093c0a48cf11b920dec088810d27ee4d420bec149031a0edca4c802d0b4a4fb43d087450702442439b873b06ae344c7d192490b6e0ffc2008d690bf63c1c3174149876e00aca4c802d0b4a1a6c018802102621a5c499837b0e6e05f4803402d80561a6c3d0802d04920524128864882fb19440198fa303e21bd4270817c83e33dfc6898fa31f0a09520a4c02d0492090ca4c83b704de499c86b81f1119e05220f8c7a11c1609d43c58f8503e2397a13ac287085d09be0168249048652643d083b71efe344c7c2926721ae382c7d182558dea07c627081f084a71d7437a88b8841f28842e98bae83e3194435e4139a8a62634945402d80561a6c3a283b707020de439b835727be526409c802b00ee1a5c39e882103e21e8468983ff1f4610d435481b31cda02747c2802d0d9507c61498138834b18142e2413980561a6c01583b706f21cdc9ef949906ae04e414b868f1a4a344a09cc02b076e0de439b93df065a5264410835706620ae419e86970f423e8c324802d8e761cdc37a91f10a421af2015c02d00560edc2d280ab9a7201e40278380805b0edc016409d85be0b9c3618dfc805b00ac016828d27bd00b6933949921ae00840158139085500ae1db809d1bd60694349809d03e24f840d2812b01561d941a987130e8a3d5c107802b005a02dc062868b1e52154c1c7896e841f02740f883b706a602ac3b28745034a4f8486b92690ad23bd40d685cb241106960f886dd03e24f940f880ab076e0d4c38993df0e8a06943b28f57016e03142ac802d25ba0e3c3b2827923120e9a0d2c1f10e260d4c0558765013a0edc3a293e102564f7c86b92eb0ca212543d38275050e069414441f1813a0edc6f5809d076e02ac0f88255041e094c1378f6f128e2c541bc93a708821cdc7e842558f564f4a107d49903e202741db80ab21ae092477f8331006600c42b48737092507c610792ed293202741db820f04aa00cc0558b1503e20c4c1ba82510f4216da1bac0ab013a0edc107949903f21a9c0ff832d2276034c39b93eb0a4a4ec20f8c3b703e2083c7589499013a0edc107825500664dbc3238021006202ac1ba832d067a0a1c89d87372762162c9228665089a1ddc9b28de8862700c43b0831286eb1bec1ba8638841f083c34c820f056e0edc3a292fd0e321c82107c09d076e083c1bd812d02560de4a4c80ab0e8a12543ab8eef1a4215a439f86510d9512563a2869f22d2)))) (q (q (ReplayFast.packedGroup 6 0x3a2c096812b0c4e09243a282e7092e0fa404c81b1055e0aac736806d016a3bac0ab895d0d69067e03086dd0e8a00b400b86c302220984745824906fe1cf40cf8327066648240b880d309c606920cfc0610dba09241bf873b0e7a1d1401680170d8604441308e8b05ce125c04c809b05561f940ab80d3241205c6303935882af138437a86b48223499c030802d0dba005c3618170816b1df43bf87810d6a079c3714013805a018436e801706ea092400980b506f20d5c02e83591c4e39a437a873d0d863a2c34b87450b6a091c82c8261022102d601680610dba005c1ba86970e8a0a441b9880d11ce3b64734877d1bb9004e030802d0dba005c34b86c306ea3a2c3a289331d7e0a4414a92df221e1cf4406849700260aac73486f5016a098404c80d302234cdc90440b5802e443c4068ebf0e6e1cf432286c30a421b143ff80bb029e3f443b38e9f1a5901860308689016903fe3a48f72816b01849a680b4817300f431f40b580c2094401680170d26191434b86c106ea1d1405a835510420034148827f052a01746b1910f275a231c71382611cd2154437a878b01fd02d6030802d002e191434b86c106ea148405c92df221e02d43ae86b70d6a0ae47e880d1286902d688792df0eba1bdc37a82b9016a50d47e840b981720184128802d002e1a5c1ba876702ae4b7c8878e9f02a6067c0968110833f0dd41288697221e4b7c3a286c104c20a5413f82910c8a195c016837f0e7a1cdc9b182551db200dc0cf86b7057202f4066820d0375067e3a2837f0e6e1cf49b181990d420c1c70d877b0f0a067c17980a51d4235d40ad8f0a85e70bd41799000833f3f94717901b1b16256c7e3415780c200b400b869706ea4eb4030802d002e02e414a86450d2e1b041ba86930ece055a0c7ce9b1d31055e0168745221e054c0c7879f033e139404f81570f12508435a409fa08a027a0cfc79f0e7a1cdc9b1844313f6139ca1080cf1229063e74f820b1a5902e6030802d002e094434b83750e8a02e43ae838100ba1914a4492df221e213c12a41579ba2033c8d040b980c2094401680170d2e0dd496f910f01720df402e81118df6389c15c86f71cd102e6016801700c2094434b837525be43ac88786930c8a1b043a2873d0e6e095402e805302220a5c0ab937121aa1fca030c0b90d16018209fcafb1b7501860c78243033e04fc1a980b90e8a1d7c03086052412285c2fb8e9287d715246cd43b9942e1c247d64061831e067c09f835300c21d14166c2790ebe2df488d8f32854b1a1c1ea429b8dd61ada12cc3b9010e189c8a08034833f02e435f813f06a601843a292a70ebe4dd4373879d121a207c3c8840f031e090c12789e7053621549ab9266831f0184929813f817200b42e540b981720d4c0308745027e1d8c0cf413f854a02e40308d7301720d4c030813f003600740108724827f0a940c780b906a60184016813f06f208a412c82cd135e4a144d442cd8ece02e40c7835300c20de412182cd0ebe1d1486b8f41089647a42fb9208827f02e43af82a5031e0d4c0308767005a1d141f5813f06fa08a493a822d04b31d9c22f92bb25924c8c9f3825927910fae1668243284d0eb63af840d04da0e8a1c6cec7075a435a152c18f01720d4c03087670e8a0a94121824f059a0e344eb83eb133a435a1f5c7670172063c121824f059a00b41f580b70182081c726927487d71d9c05c818f0486093c166875f06a61d147a08cf10e72052c76e8596871b1d9c0c782a504524b249428a56859b1d7c47e85df25fa18042b38e0d15b10a96a1380b88537189c01a8eeb0d6a1aec37b82b884b30a6c166418f81720d4c030874524060de40c7876304e249fc1f583a303c248f4325838d0cb616ac70b80c50fb5063e0c780b906a601841bc8229252242e493c418f81721d7c1a98061031e0de41219203025a04ac3a28259054a181670b865527b50a9613c8b7c84b30de401687450066395c382418f81720d4c03087450ebe063c0cfc27124fe0fac37983a303c2192c34291ab0031063e03080b9033e3794956818f14d5067e05c802d033e1d7c1529274833f02e4030819f0c0244b4a148a6a833f067c3a58749177d067e05c80610ed223ac455819f24ee1d7c1a9874524ce11d435786cd1e663dcc12c855f8c6a19b218cc31916b90a963cf876f140e12343698a1e833f499c8f18afb0be211d42068851015102e60308767005a1d1400b819f1d8e0d5441082290abe435c4eb86390c0a00b400b8745033e0d5476380610abe435c410863904860a941278641002e02e493c4605a592295c57e91a28abf00b40cf80611042090c00b82a51d8e093c3209350833f0a943cf802d033d00ce2f88e0f2296435c0198021122d13963cf802d0be210a447e8e7113a6357c39a8fb727ed0ede39a828f27ed04de3ad86f30c9648046dc81371f5a17f434284110d1e205c184892c854b018493382a5005a005c3b392091cae435c27293db0bbd0a960168017076e499c0cc80170d424824914918d0b661dbc47288e311de0974425884510c60a942af41378c961bcc3ad8e33026e1adc4ea92b680c300b41d780610b97005c3ce89aa82131e7437386d10f2101861d7802d002e0184084879f033f067c2e58b2b0f3e49dc93c89bb246a2bbc5ac834d07be38722e5d1c32591067e0cf879f0ece) (ReplayFast.packedGroup 6 0x98409b86890d9501c600383af00e102ae17a80b480e31b0c08840618be2249487b89528067159c918400784e6004c003803306aa3bfc410824304aa124c12a8033000e004c1c6926e806700cc12a8007005a055c36e82491dfe01c439e873706ae069434e879b0156018414b8e6d05b60c9c2e184111a8a07740db41a584aa001c0ab8eff06b21b74009802d25561cdc39e82ae82af00cc3a281570d2a4c0a0cac0b700f1055e0cf8033000e1d14130815706a64d34a1386cb07720b320abc74504aa09843cf8033000e004c01681a504a2093c365819502ae3eb491f85f71f0e1bc438594951b7d055e9b582250a9249bc0ab9390844b11a474f82f5047e40b20cac37b22061cdc1ac819520bd06960168013000e09540d283788067001c81780132556095400382251ca6004c019926e84f71a6495542258e8a08943ce8eda80e31b74038422584f60894003801305d240bc16942e98d3a4aaa13dc225000e004c016869504a24d3434b85df04f60e042a893f50a1e0ba2112c255000e00cc11242f584ea2e1a179c5230f210b4e23482b70b3e15441894273800e40ba12ac007205e032a113c0130b710896817824683db49142ce41818ad607b20abc5f10f3e06b40c08156834b0654937419f80264aaa0cac5f122961cf439b82d282db2b4c317406184e6349422c4059a7ba4f62003c3af032a05b41dd896d000e004c02c819e800f01840b6812d077606541b9827f0516004c3a2800703624aac13082d724de28f42f882270929001e00983bb255601840ca8291126a0eec003869f06e605b400981a524de23f41db8428834b021c94082a91ee9060639a93f6800f0ebc03093f502da04ac09683bb032a0dcc01682c3052a09fc148828b00261d141b386570d921a5c349880d0302098474f81b10e1a231c2a882e91bba19642ee87810426001c1ea81a5044907062fe8410834b36d40e041958776004c0ca81a507724aaa0d2c1950d261a6c15b8061052a09fc148828b0776004c23482751d3e40146d68fd72092497c0cc812d12b6391c8af80a1017e173a0cfd2ab0f3e48fc2fb85a31e0a18ba0cac01307764aac009805907761d143cf82610d961a5c4bd926e80c30ebc03086930d360adc3ce828b001a0a541dd8013005a09d405a910b04a902d62348e9f1d9a36b40b2815b1f5e3bcc79e409da4860692030c28b001a0ebc1dd8013005a0dfc39e873706b205b4157806119da165c300860b033e44e40da4061805a004c1d783bb00b20a2c00680b506fe1cf439b835902da0abc14a82910e8a06540b892bd00c208340d7809c832b065403042af85a649ba05ac28b001a016414a83af0776004c016874502da0dfc39e873706b202d4955419f8e6e1cf491d937d2662165a0cad33526fa437c95e80cd16f639ea0abc91503ae1e5205ac79f04c22dac05a82d322061b2c33081b500421a5c0f481fb093e2454870838f17262d145c88b1914e6106c571406182a6018205ac491247e17dc067916080b30a54148828b075e0eec3a28059293a1b0c24b8591055e0aac0ca82610132026c179837307d206c4095806d12da39b431389d702ae155c9fa80b50896067c82284d10d3d0bce1dd829105160164009837f0e7a065424b82ab293a164404c86c30e76026c3f2815701a605c43a28261176907060e0811d21523d2a0cac74500b21b0c13083bb0026282a02cc05906e6095413f828b0776004c3a2816d025a04ac0ca88fd255506569558735271a1ccc13085f10b8a245c356822680b3095414a829105160ebc1dd8013005a00341bf873d0e6e0d5c1ac816d02e2053c16992bd032a05cc2ef8d2d03d206bc10680bd0572386c02c843485a71e7c5b593f684f72d045b88b0b17f63d9460542558776091e009926e83bf413489c81df0f2d08e6010801f0dee1bd415c84e70d75079e35b86b90ca2139a0d2d19d0f29067e3a283750d2e231a0b6c3bb0197004c92f40618bbe34b202cca671092296a009c061019600b436e80170d86004c8e7864b0eb61bcc430868f00b209f48f789490b360d0c88a405980c2092401686dd002e1b0c00986891d161a2c34782b701960de449986f3239e192c3ad82e725a2016402a8dc908921a14140857e82231bcc9cb91cf0c961d6c379868f04fe25248f7859b0a3e18047ca83c30b8d004e03086dd019601c40cf80610dba00b400b86c302221d9c12480cb06f23a2c499812d002605b434f419f80c21b743a2802d002e1b0c08882610ece032c12485df06f21cec74593a702ae004c16183670d3e12940cf8df504fa0a4c6cf8ff91f9e41c46b6803d0a0253a20cfc0610dba1d1401680170d8604441308767019609242ef80130d3e0de439d8e8b274e055c39e882105ce125c04c88010556155c069829702e21334263823923da1f82065c02d00c21b7400b82490222032c1aa800d1cfa06c441740cb8222018401686dd002e1b0c74582490e8a067c0658373025a04ac4eb862700da48c41578f5f04f6125a065c19f0222018436e802d002e1b0c745824906fe1cf439d8359034a0c9c19988cb0eba1b0c06582d30d76166c7e841a580c209241bf873b0dba1d1401680170d86098474582e7092e026404d82ab0fca055c069860b0e7a1d746768596833f018436e8111033e0dcc9fa829100c200b436e80170d86)) (q (ReplayFast.packedGroup 6 0x113c35a425b832e149a124c765054904b634b80a50ece04b41fe824925fa4484349825a84931d9c09692fd014a04b4372824884b7008c1398fe68493096c2ec8248825b0abc052812d0f420ff43af9023060a0cfc3448e8c86274b0c17442d3840637a2139c0fd0c9908f67c1902110a64152096c689055e0294189823d0d920b8417383b1025a10b402681af052e48dc110412d87f20fc4096423d84e60abc349823d0ede239447588c111561f0c122d22925ca4b7492e81f309e508f6052832305a609cc05282af06260c8c3b280070e860d1433282450e72191c456932723a208f492082972422237421381ba847b10b4057930503fe09b411e4345864609cc0528313000e1d0c88793790cbe0d141a792111a5607fc0dd434f852e0e6470b9208868b1e842174343a666078c1d0432387620292189c27324cd0ba6101937f208d09ce052827307620b4e1fe85e485830ec4399873b07fa0eb42e142af814a52244b1425b8b6216a450842498b622dd211fc6c104e5060e1fe875f1a250296052918d014a4a54349869712f904b6160869725be0912052c0a5025a055c00b412d8306029409682490ece08fc8428645072e522436480070e861a5c34492df221e43ac0d2836501364ba401982e505ce3d247a2859f05222542124c0a502af1b2499440a5800e04b40528689002e384c3a6876b11ca23ac41e88c10f864b9c935922925ca49748e58d0302ae0b146174157a396340c0f98248814b060c3a682af025a1a4c3b588ef10c623ac3e188e5109620f41cb94890d821a8411f80070e86195c34b868925be443c0ab92e7139249ac023922904b6097492e80a52159096e47587c30b02096a0abc77b03164ba40ab42af8d824ca20c1d209025b04b4364874304c104b60c18693047e1d0c3b382af059a005c0cd8023166e18ec096926100c104b67f380230a36080c3d6865d0aaa4484078878f02590abe11f82af002e080c21441838e860c8c11f874d0ed2239441e82cd002e0b4c1748313253a080c3a68183263e4c6c59385d116350cae9cc8a7886270b341698d0c85d3001c169918e8307080c0da87ad07ee2b440c1897f0bf6071c8a342d3859a005c34987ad0d2e25ea166c74305671b0413042af872e1a4c15740a58af61b5c05242af8f3e17c41a2897c855b06d40dd94c10312061404d819f17660692155c2ab05c10aa6050802284e71d0c865426b8a8e11fa12ac6e7279909460fe866e849f001c84e4249858a29ea123c3f70f42469495f42438ad61d749979230847f1a4c34b92670f3e25ec9a84239950a2a045378dcf1511089636083970c8a4b7c88782250dee08e415c86fa844f0b2c725418d806200bc0c686b711d23aa415c4225a79a39a415c80d11e3d086604c920683df4a4431a927883db2a2453783e11501077e3af80cd081e170a0eed0b3230e08620e3c51d0a361e5a0e0c2f520b906de363878d0f1e25320d2c6c302ae1dea0cfc6f70dea034a0abc9170f0609620a5c75d27b618040f641378d8e0caa096c2030f424dfc0ef81b682572f5c29b8b9e82231afc3738f3881971e841ff93a881571d341a687c680e3383c9308070813f02d400b40718be24e44102897680db2b4c3184061a7ce156452b845f0b824aea016c5f11a2d0056200819080271e8406680cf0802426a006c707147d001e0038061001a0ebca20400d800e1a3403083551d8e001c3a280130f760054113802d04920ab4036800c805b1d14003806106aa004c3dd8ec7002a089c86b802d001a209413589c100da13ac4ef82b3247e17dc580879f1e0a0f3c9ca8dbe805b0184763828b21ad00560098f7900261d1403083550ace48c4300936721c5004e003875b00c20d54763874500e202ac4e0812d0026062c00a8f8f04860ab4a0084ea80271d1403080070eb60d540388ec70156270439f812b002600b404f85710196092434481110d1e1a2c16941118d120b0c94081990eb6183c580879f20b2462c0698d3701aa02640db82df1e8a17bc74f82f51409032e0888061019613aa088c06106aa001c3a286490c722082065c74500c20d54003868b04c2032c12886390d95032e03080070e8a098434588210d12192436540ab802602ac50593c7000d02ae0098bb500c20d5403883d31466001c3a2875b0c06439439f864b07b20aa477f82490c864fd4763866700262c043cf840b13d6416445180d301aa1a3c2778e9f14920bd48478fd71e7a3e2484990490a16071c03e902704fe4012038c34f00c3001c346806100e2032c70680aa8197001c03883530e8a01841d785ab0026032c4c890d6819701c41d78353000e09c493f819700c2053436e8013005a02ac0438089016e2464493895912d22764496820703de05d477689e48157001c1a98745075e09c493f85ab02961c92038c02d00c2091c0cf923f0f3e3dec0ee91b080c3001c346819f0156001c030876306a601c4138927f0e8a3ccc9b684508157001c030876306a601c4138801326be00a49ab85b880c300b400380130156018405ac79f0de64e5c3198db905560702055c02d016a001a030d26f0f3e2c043ad806080e3067c00383af00261e7c0888ddd00e20dcc3478295015501c60168013000e0ebc065879f02220924038837f16021d6c0958b6b124a49ba088c02d000e0ebc05ac68b0e8a) (q (ReplayFast.packedGroup 6 0x1d345f981a514be0fdc96a84db004a085c5418a8925264a0a0d2c203109620f48d9811f273206d49c881730a5606941e342258ede238c422824f044a4b9c19882030336448456883dd15522aac6f78b37157908969738ab9049e066c10180cd0ede1e845258ac9155208941238aaa844b1d3447587c311ca212c458834d25fe17c49c882f70a562b1438189dd1e5a1b34162943f0f2d06360c58921218206341eb932d0e7a0ad42f48e4e83f330bc542418d83160f541b1909e8223475473081b482130b4c1899138819b1a6c08486c7049e0cfc06689e1109a1d9c32b82b708d24bf408883dd031a46343a6876911ca238c458884525ce0d1c1c492e51d723824114893122d62cd20c6c6c7067e1eac184840107fe1eac72f8e870e661ba2084c69b0cae1d9c12780cd02120adc97e868b231a1d343b488e511624b9c5f984831c120892088c33f0f56211c76b92b108661f240fc82af244a4d147a38295071d042619f89e10f560d0435f868b0dce0444121869b056e4bec23492fd03e20ce41ff818d02121ccc374927c831b1afc395872d05b222440c6924322010ce60e392f4819b03341274225954a47e453e40cd867e448420083ff04062b440cd83390d1603340db822486731c5c20082e907fe066c12289b48613382c145916a819b1b1c19c87ab0406448472a872d0dd203348b5809926f50336066946101a50b663968cdb19de1ba414a85531b510b064329104849f001c127429b80b647840974273a3e64fba132c41f00e1093e03882290e464272090c79d0241090e39c827280e301c412141798f3e05e20d1c6e71f5905e657d875f033e1e4478e85fb0809048635f8e2c80e3499c0908071142a174c4bc8b96824317442ec807124ce25e451240b5a87a29a204fc861016901c6933826500e2093ca1e8121002e1354430809e824301c40908007002e2eb492d909d1ee61d341a389c9131a4644938822f046a18d447288df130a28544c0884b087a04142e981a30ab644bc0038531130e2ae45cb879f287a28f47488a7502f241646e24121800e01c42ec8c07175a27dc92d8f731216241448492d3166e0d1c391822f046a263493886351446116c27d88e511d6238c4ee88df0f86211418b831f0ac61c0c09086d522a109960388017134e4d42066c6bf019a0c2414d407180e2499a12fc5af1581094616c87a3242d090e030927682db0ff43af8e0502da408c1d886f704da0b0482d416d876209c46f0933303c501c603883b127be018437288d706ea0dca07fc6f31f5901c607f82510f5a4d44038897a81ff097c121800700c205b484e80ff0ece1dac47288eb11821f0c9a885b306ce3dcc92c84a504ca119c93b8723046a3d344c6416d82da1b0c1b2935084bf094474e80070c422bd44e48ac88487018493b8251000e05b43b788e511c62114460884b0586301c84e8f73175a1c8c11782350e9218d44c68ebb068e4ff44ba855d087a04149a885f109b64fdc2e2825f02e6134c4ca83e720da0f242338f1282db001c128806102da08cc1ba85f7247e4b541ff8401109a2b4c843862b1cba123c98691e90486053a0b6c16d00c2001c1b9c76f11ca04cc7618e7529622fcc84e416d800e0944030876702da0dd41bc869e82db05b412880610ede23ac3e193510be20dca1bcd23f25aa4f2c1ff8401109a2b4a1b9c6cd06e614ac3818c0686e7383c3d6939106b20814211819f1eee1b2c8b7416d86e605b42f89350867b0cf4196908d01a50dd698a92c9287a48e20b6c7ad0f2e0ffc200842307ee21340b6437380c21d9c128869e86cf3a7c2f68ee905b24d9c3d185b684a34d4412886c706cb432c39588fc84a3383c2f887ad06ca0944316436589b628f42f887ad0f221e5c11c873507fe10040c885c5005e00c415c8f9d26910d663d685f286ab1e845d2432f800e45d2191c1cb0a190c6607390d2855f1bbc6c642ad86723e82152c36326810a7e48f891684d7120c4c642558d8645ac87f8edf0e56363a122c0f101420b4c00e904c847345ec8f842258336080c3d091470a9e09aa10bc6f31b7107ce0cd84df0ad107b622e82b6834b0f748a6412d9d1e1212052c32f1c0210ba030c6890d2e029403086930ece4bf43b7920911d61f0c45588e511820a7c12240a5855e07b40308397014a04b43af874325be443c7a99209072e52243608743034a0ab404d92e903a644a410641ed825a0abc03086c1072e19142908767014a07b40f9855108aa0894152859f0ede23ac43d821705220a5491492dd0aca097418d8238842f1d9c2cf855120e2418c914925d25ba11f41e241f3814a479c90441ed8c8a1b043af87430f3a4dd412a86e7103e1ad43c884070b7e3774a114061859a07b4116879f1bba029457d87430ece07cc191806083e71e7c6ee82cd03da04b43b788e511d623043e1831922c634349488ea303e6085c53a4319825a1e7c6ee8743014a07b41668afb045a0c8c3b788e51182478c1aa83dd03d23abc18c41ed8d2207b21abc79f0f2211ec31741ed8f3e3774166812d0ece1a4c4e3897b1d3e1dbc47587c31a1a458c9488ea30d9e085c0f6435588ea478c9c8840d08f50d3e1ad91f707a90d1606e91c486471d7c1ad8407271e436c00c42af814a1d7c9de9266854b4cac32294890e8618042b3803306ba119429089d084e7) (ReplayFast.packedGroup 6 0x1c01382c304820e6204bc00725ce02ac8c68027287a025a0b8c027008e097409592290636001c97380ab231a0f7c4b5930f1ffe08a490286970d2a0184112416d804e011c12e812b24520c6c055918d0586499c27592e51cfe0cd2095c27b000e4b9c013943d0d264812055c00725ce011c12e802701564aac34c9229063604ac902836d17e61b3442e92f1082d04ae00392e7053e02ae023825d2412009c9338767287a05b490288e511de018441e886304520dc48d3811f1a520cd2023c027008e1d9c00392e7015609240b68335287a2394902883d23f60182055c00725ce011c012918d012f0d9c9024047869a0a7c90280471dde4aaa023d2ab2412499c023809703160fdc1ba4097804e08c404b884111523cb4346925c812f0cd447f8026808f009c11882c324ce13ac972898b0669009e01381f91d124aac46b8025072d009e93392090156479c19a802703f202ac0b688e502564b94460884b107a482495580070ebe4b9c8d3822900c248140238f7927b618040b984d32772263c0c34047804e07e4055816d11ca04ac41e800725ce469c11491b311624b949558061240a3824117825d10960d2414e906d0706062492e80470d1e07b2023c0ab004e4aac00381f902da239441e92e7234e08a4030838302564b941a491b3109641b412e829d240a08bc0c4925d04e2499c904811f030a22c47048637008e238c0cc8b9913022e543a593b50aba041421e81710f5e1ecc3ea8815012e098c0fa8e251f3606bc95e4189916208a403092051c12011c4898105087a06244c08b950ab61ecc23e881508f245220c4c8b11c1207b494b869b245106160b688e511624b949558061240a3824460920906d60d442cf84f70d361a3c0c392290d9e49720b6d20925561dac3b787490e9649742f5916d25f904ae361920924ce20f44258185000e4b9c8d391b30452047c0b6812b05ca06e414c92208257026c0d793310255061641e86c32412499c00392e7234e46cc114811f083a06d40dd94c10312061404d816d033e0962055d2090b66097401392ab03f2499c0cc8017231a1a843a6876b11ca238c425884505620cd41ef80ab215a44bc1c3846f28b90ac60c582b0874b0e9430d861713950e96804861923fd0e5e1269204804f07e49048397004d0cd619a8b28804f1a341d28d5524ce1e6c1f192e5245249746ee86cf0c7a481434e82b7115e2e640138b94874b1d043cd83bc87331a54902439788e607e21c6ca0f024a2ada0efc1df0ebe034c39f826d081a045c4e243899ac23ee430643819b7a3cea1bfd07908a63cc21bed3230dbe4f9a1bdc43b09f214b45ff8090856b0e0c0a281531e860a5477993f51b663ecc0b28ed282a7129415a870d093e3a04018815307f5097e3a492e324e1063e12f818e81830ff4060437982124d42060c6e50762258c0438029011203040a8922d074a1aec13e85e484930d6c7e0896282970fc41ad824902950a0e3d0820305050dd61eb83d50d5a52821b9c6c10ef50d9e1b39190849b0934030436d97e624721b3c22900c106565808afb1fd6034a00dc01b03290d968658fa886c70544703814e86bb0bb423c434d800e4b9a1a0c49d0cf623842c28a4886770cec47e433984524642194c0bd01761042189c6771a990c2606d921282b334b472d830902b2059c69943099cb6345468c42f79b1640c4255902c85e73ebc7d984ab1ad50b6699d8d2302d2057469f42d38b4e2a0215ac4a1093e02fca8a42af8a2a144c83242ab8ce604bc6de91a885433d1c6a6879084ef042c13b429f8d2a4aaa137c8c50d09095e017801d04ad09163b2824484bf000c74d82cb1d59095609289f4848b0d7c9c442438032446c0a8416d86ba05b2013c2a110b2009a120d2e7046207e2112c26f181614cc5c9422186b6101c65f416d848247aa09fc7ad0dca408c1fe922715f6482c09f816d01a5085e02d8256831b4d8411083a282970fc481a4139810e2d22012c007004904ae8a5829e819b17a41794025819a00940c68217049e052c9bb824f0662052c3b393c10bbe1d343b588e5044a04ac2d78b288257093c3d0833102964f043a6876b11d61f0c47288c10ece177c9a5865707ee523ca1b901925620ca436682ab28a604e4381925502550896121836c842f06341278025287a4fa40a5c14b034b0cc40d2418d804a093c0c6833104be0696101819b1fce44842148ad12085063612792e70297080c7f38023085217ec2fe833d22422b4412282e8804b093c0128331019a1dbc472883d1096238c4228225042e06940c6876f11c62114472883d1162093c8c6874d068e4ff491482551732261458d8b9f234e46cc31b8e09241208bc11a812318022c240a5843d02a62e542ad8145094a14e42a88f4a84ab2c6c121c83d234e08a41219208834b0cc4101819b22422b441ee81a515aa0d1c3a98b371639085e066876f11ca20f442588e3108a08940128217049e09540c6c3f7031a4822155c19f254509563b788e5116220f442588e3108a085c198824f245216048d38229241217541218bd71c124a5c0f6868f17a9090e36182ab04a9085e198824f0406066c8908ad107ba069456b83470ea62cdc59241a5a36622dc9dc40258ede2394112802517e629d2012c0cd044a1dbc4728bf311c6093c5468a53004a17545424025868e))))) (q (q (q (ReplayFast.packedGroup 6 0x2439b873d073604542c68fd08067002405f80bd016e3fbc0fa8e1f00663e5c0798d531af23fa41778ff901b207240e68f691e1e044e0b493671d4a0d6c14740d99af200e403d811b01aa4792019cfef025635e40298ff9025635e407a8fe905de07d470f807b0ae6002408d81711fee02ec05b816702c23a94787858d229e3fcc6de8069086e04b2004cff9001235e40198e1f01da05ac7cb4033801235e47fc803302e23fdc05d80d91fe21dcc0b48d991d4a3fcc2c6806a81b3041c05b80bf006602f406c8f971aa600246bc8ff902e23fdc05d8ca70ee605a4752806b0216163c2c68587208a216c0898ff2820f05c427f8ff681b3025c004cff90066046c0b88ff701aa02ec07580f31c3e3e5c30e80d91fe213f40048199034e06747528f6902e6228c7fa85b30a060b04795400981d6387c0b88ff701b23fc427e80091fe63fe40798f9701ea3fa4019811b219e1f7c449853d1ffa058426383130b1a3c3a06cc0091fe600cc05f8ca7088213041a0400981d6387c03d80f31f2e03d47f48ff9006605c47fb80d5016e329c0b68ff100a6002427a8ff5088616fc967942108ae16cc7b4819d037e03640bd8101020e241c787858f03c5036628280690c3a200c8ae87f911261f9c40290a7062e07da004c1711fee14140798f9701d6387c7fc8033023602ec520888d111645dc44087d701b23a940878009090a15cc2bc806b1e1d043e0758e1f01e63e5c06c8ea501aa02ec048810f033206742d9818791463da20b6c0f31f2e03ac70f81711fee035427e804514822234445917710d61f5c9ea93cf01223c3c75281991ea1044e7f48fbd017247243b8410f81aa02ec06c8091201e07e2019c1711fee3fec01980358c223fe2019cffb00663fcc0fa8e1f006a3e5c079806500ee3fd2032c0f31af200e403281711fee141c08d8f4f01f23fa40798d7900f601a40b88ff70a0e046c06a80bf017602dc65384fd01563acc7f88fe108863c7c17584e90d42043c411918523ae464c8e68f090172072c787805f1ed2044c1b1410f858e0bac03482a31f0208447de8e97036a0c240e581cf1ed2044c787403580ca01ec03481711fee141c08d80d5017e071401a8081239a222409591850a7635e427a84fd01ea3fd47f88fe900a613340c4403580ca05c47fb8507023604ac6bc80f51fd20bbc1758fef1fc200d4446888b22ee22043eb810f1fea10fc27a93d10a5a135c2be8f690b663c3c1e78196821f05c47fb80d5017a1acc05587711f7a086c479830705860f3c0878094815713f493984431fe100d608d81711fee0354653853b0a8213d437f80351fe901967fe806500f601a40b88ff70a0e046c06a80bf0176329c178870116220c64446888b11123e5c8c987d710fe02b481c80f30172073c7f78f691af201dc78780391fea044c05584fd029e4db47f8839f286a087c74b40b99af202e47de4035a4e61ec433a8eea80673fec12080351fea11240198e1f01de05b2019cffb048200d47fa8449006635e407a816d9fd20bc417581871ff900ce01a8ff500663fa407c816c8067046c019888d036b464c74a410f833a3da201ac1711fee141c0da888d1116464c44087d7006a01967f480f901ea019204bc12b1af100d608d81711fee329c17782f105d63fbc7fe8fe10492387c27a87711f7a086c0878ff100be3a546bc80f3006a025c7cb410f9e56433c2d985bd033201bc7b44035817e02dc22084c1006a127487d867f021d09260758d791ffa05c47fb85cd04ce3fc20dac11b02e23fdc06a853b09ea13c470f8ff101de3fa417881b48483002c70f81f581d603b4032c16d1af100ce2cd811b02e23fdc6538b111ffa19dc75980332809002e0b88ff71ff6141c08d80d500f6002c7878065039e21fc3f58889113e14ec27a8ff50b3616cc2f181ed8aee3fe2005c1711fee3fec283811b01aa02fc05e80b700163e5c07994fb1af23fa401c80751e9e1f4c27e88931fe22c440dac5cd1ff901de6bc803902e23fdc283811b28c9002e03d81711fee3fec283811b017a06d42b981ed10ca02040318001001635e407a8fe900ee3fd427a834509b20b0c16582c70d423ef44798fe080ef018c6bc8077102d07b608d81711fee0354444853b09fa13d47f88ff5102e3fe4260816b1af106d67fd81c500f605c47fb8507023603540da887f262e22242d9853b09ea07b20dac1e9023605c40318d7900ee18ac4b9411b82e23fdc05f8ca7094a3fe425c84b3095a35e47f88ff301ea03ac07984410b9a3fa470f8f9709363ff4380861d0ae60bc408d8ffb036a071447081f50b120194787411b82e23fdc7fc84b91af212b47f984b31fe212940798f97023608960b08f0e83f33a940b98ff4836b05c47fb8ff909663fc425c8d7900a612b47f98441094a02fc24d8d950cf617340da882683eb05c47fb850700f6035430f931709ea16cc0f6c59b1fe906d605d80bd016e0d846de88908313110c93984e908da3f8435086631f023ef20c3d2731fc106162e68ff282e706640ce8f69021a34720b8c0f71af203ec0b6cf97025705ac7fc40ab8126024416381991ab23f8204bc0d91d49011e7cb8d791aa205948a78ea4804f011c12e9209004e499c00392e7015646340959229063605b40b883350316025c955874102e63f741ee879b0d561dea0b9c0972556) (ReplayFast.packedGroup 6 0x74c0ec81d708263da47fd8fef00fa011c8cf9223058606a47f4404780663e5c00080410412002e0ea8f0f001235e40ad800a808300240198f9703663a94020804e80873fa4a088fe0808300240198f9703663a9402180411e1e05747fc404380663e5c1018009009a12940198f9703663a940d78f69020601f40cc80351fe61a747fc8d2f00850106004804d00663e5c25281b31d4a06bc7b4810300fa066401a8ff3008215cc02140458b7a3fd2021c069000234ac1468ff11f7a10e40248fcb10e221a43f687b308c608bc09440419ff2002402680331f2e503434e81d5035e3da401a8ff301060004653815502a204549918d2b05261a3c34d8ff11fd2156418f8701062e3ff41be87bf1ff618943c78529077a02bc0ef4035801200d4263804c806b00240198f970053013c005c3e91d49002600580091fe200043b98d2b1af1002e0048ff100663e5c00590bd008d002e0198f9703aa00247f88001008a053c8a7801d1d4a002c7fc81691af2130403c400b9c3e00cc7cb81d5008a453c752804126ce3da40d08043029e00a401a801d0ae6037429580011fe601a40058ff50fe2129403c85da801700cc7cb81d5229e3a9402093671ed206840a7810100620074017800100a23fbc0e491251fc20bfc780800a80a307540a780290606355c1f6875d0f3e0332022c0091fe20114023cea5000234ac0274045848a15cc0198f9703aa010c0048ff11c3e14ac000805d1a56011c0228085010e02247b48fe11fea01440cc8207025e10941a9881880a335e401c80dd0a5620a40bb87d91ffa45dc2e68ff30bb64f42023cd79007201742b9852b088a111c22184411daa3fd47f985db28f6441a022c05d03aa0e04181842507da26d4103404380123fc40008d2b00123fc402180071c3e03740198f97194e35e414b803929d2017c33187cd0fae3fe43b981691d4a42f49079107268e1d940cc93c3065d010e0008d2b1af212e47fc40099c3e037400084fd0012129425384b51fe635e4146807905263ef40108fe905961dc476587dd1ffa20dc17894ec8013387c27e80450086011c004805101123fd421d846080a335e427e804500663e5c01a82671e9e1f343eb85d7219d00260218d791c3e21b40044047808635e47f48e1f036a13f43ec8883111a22ec3b8853d05860b1c7de8ffd1fc2086c6d5830b05763fd435094f88087387c032802100a23ef427e804705263fa43b887df112614f47fe8ecb0085019670f800100f2011e26380439ff236647f940358a12141c7fe8e491ff500ce08780331d4a059c7fc4033825635e400cc10b000e2372005c07b05720c1c1618ffd011e0bf48bf40098fa63a52000c0b70176002439b80351f2e000470f80eb1af2002c0cc8165008e3a941a980550555002e00480011c3e03ac6bc80ef1fd205c47fb80191ff6141c01a8f97038a002c40490251fc2088c0198115017602f40b280471d4a0d6c1a9805505720264097400b8002387c01980ef1fd203ac00c8ffb006a3e5c0b88ff7001202ec3a784151fde0e6c023400180323fec01a8f9702e23fdc30a85070236035403d81070a76222c444888f0fae2024005874f01220004021803901023ef46bc82851fd20c5404a400b80ca3a9401a8f97001602ec0cc819d030d01960b88ff700323fec01a8f970c2a141c08d80d50082069c07a8ff100ca20b40484065801605c47fb80bf09ea3c7c7fa4035806a3a94079804f9af205a47fc4035801600647fd889d1ed2072c0048035043a02ec05e80bf1026387c03d80f31af200e407c8fe902e23fdc00c8ffb0a0e046c74a87990f9a0bbc17882eb0fae3fbc7fe8fe115da0f2c15c86b305864d547fa4035817602f405f88131c3e01ec0798d79007203e47f481711fee00647fd8507023603547de8e950f320b2c3e682f105d61f5c7fe8fe126aa024c0558ff480170064004873d0b66171c0058199001202ec08c819106b600d470f80eb01da011a01ac0090016066408c80bb03220f447f0807f079a3fbc87780191ff6074401a8d7901e63e5c0d38ea5009e240a01ac1711fee00647fd8507023600e4a80400b82e23fdc00c8ffb006a025c7cb80f302da387c00c8ffb01b202c400580771fe601947fa40d982e23fdc08d80191ff6141c0b68e1f012e3e5c0798d7901f23fa409680090bc615cc0b98f0f10fa3fbc17780d8825b06d44524097801202ec04b8fef025a043a0b9c01903da3fea07ac4fd105a433a04bc0191ff605c47fb81730e9e10547f480f5012d05ce00c8ffb038a05c47fb86150a0e201445085e682db05c47fb80191ff6002406a80bb01d603bc0768d791fd23e5c0318615006604b47f7842d082a0bbc3a78805015a18ac4b3412d822a0e6c0a7403381da03ac6a840199ff204b47cb803300121cec39b80bb194e058400c8f0e825b00cc004873b0e6e02ec65380f31af200643b941139ff2044c3b94033825a03cc7cb80331fe61634087c2251ff100ce0198ff101d6387c02281711fee13f42b98fcb10e222043eb810e825b15cc0198ff102e23fdc6bc812d1fe600fc11b412d8b1a1dca019c1711fee00cc2848505030a3ff2019cff9006600240968d7902d61dcc0b48f970736483c752412d80121cdc39e811b02e23fdc07a80f31fd23e5c30e812d0b321104260935d0cce1e3c3708ffc825b)) (q (ReplayFast.packedGroup 6 0xfe48cc40e380e2083a06ece3b131101de9088e3b00ee1fea06cc07b019b313c3bd400983b20022063c14508fa169c0a98f4327ea3b4a05cc69d0a4902de3048759096e12c480140b18162428484b84ab1b8d02c60589091096236ba058c4a9096e36da057c2f9039a0e1490f811c8157009c00a825281530054013400b821a0a3c0d6800a814f05ac0b08d40813312046b2409785d608540bf4005872200144d040959cea117450a81251571024e05e840d02f24e3a048c0dd1051021e28c912a806703ec01940858326476203ec5fd036d01de9bb8ba2809f1afc0f84043894a11aa01ac3eb045900c601e814306b900b618d83a4802b4f1c2148e0f0be21e7c00a802d040206b49fb85c90e6a00d40668042805b00540038132802b25e470785f11fb2005401689a7002e00c42f8860f000e2fa402781d700fa3eb441f80850e6a1cac2e293f7108650141948d4508220344186820700ee0efc0cc8001055e1c6433492b31c62418471c905704ea03d203ec04f00fa00b2042c1d7000e00544d380170be23eb441f87350e5617149fb8843280a3d247a28d45082203441df80771caa0dfc6e68a9880fb075c0038015134e005c70785f11a4e0efc8aa8059989e0a22027c007002a00b44d38e0f0be21e7c7bb87970e6a1bbc37885c527ee34dc4218058805b00c400a85f1009e48ac7bb923f0e6a4fdc7a4802d010a01f434f4085a45601fe00383be80f745541278e74809f17c43cf8e711c1e17c43cf807b03ae17c43cf804f01a218a441f873527ee17c493d8007002a0efc7d68f4923ba01f626784a2809f20fc39a8e0f0f3e013a03dcdd90c5100c62f880310675013e9f880d2806317c401880150f3e1e5c41f873527ee3d149e6804f00f603cc27480210d2e01e203dc0150be200c441f873527ee49ec00383bf1f5a3d242514077835e0c72027c0d11abe062c71040318a4617c43cf86290d261a5c8ee40159c1e17c43cf84db002a10a410181fd1cba081405480d31eee1e5c37b873500b24fda00ac0150be2381426d879f01a202fc06780312722145c0e3851d009e02a2018c79f019e17c426d820324ae02a200ac5f109b61e7c03b81a5002a4fc42f8879f09b601dc0d280150b8a383c01883bd0e561e5401a883f1b1e39743598337272203c487640318be21e7c26d8077002a1714274803103224f6405d835912ee11fa00ac7350ade00543ca40778be21e7c9fb85c904721cbc2b68523077a13a2032c11700623b2c2c9405f8b2a4fac33b87ce80b73994518405588fa0ad2028c20503fa032c58080d2809f2244084873503e501260a781150301011e02a810d036204ba022c0e11f0200f48554043806a34da020c915081a1e5201ac5f1107e0c447bb40338c464d12015c663099211a200dc5bd02f5002e099813100b62082004c52901a5000600080331f2e006c6bc8ff90ee605a40ea8ea5241e00d4004820d07664bf2004c00700663e5c0048ff7003635e43b98ff902d23a9485e920f006a00040ea810b005606640208f7b0c463fec7b4800b1c3e00e406b921d26f23fc41bd88e91fe900ae103802b0265010606381ad0296064201ac0331f2e006c6bc87731ff205a4752920f021607540048ff7000200d42a18043008202140d68403032101060208fe900663e5c00d8d790ee607540048ff7006a150c00080431ac23f8417586231ff6183c7fc81691d4a42f42b9920f0016387c06b8063194e3da47bd83231fea2a54474404380123fdc0198f97006a188c7fd860f00823fa400d8d790ee63fe40b48ea5217a15cc907810b03aa002c70f80d700c63fbc40c933d267e0bbc0214035994e00040198f9700123fdc0058e1f003635e43b981d51ff205a475280411fd2011485e920f0eca00d40198f97003635e47fc81691d4a00043b981d5041a0ff49074045894a035c37f85490a8a083420987ab0ef610bc3858d61064901060048ff7194e1c740198f97003635e43b981d500123fdc00080410a8621cc02284251aae081c0039304808b00247fb80331f2e188c7fd860f003635e43b98ff902d23a9485e8573241e042c0ea800b1c3e035c0318fef10324cf499f90ef0087044c2e3859b1ed20c8c7fa404180663e5c00d8d790ee63fe40b48ea5217a483c3b280091fee0fb401ad33d0bfe1682014c96302a9006e0048ff7099e006c0148ff900123fdc0198f970002529403c8ea5003a001c0ae838d1e1e16c40ea81511ca6455200dc0331f2e00a401a8ea5008200047fc815d1e1e07ec03c801d02a2006c59b40418012133c7fb4035833200247fb80331f2e00a43118ffb1ff2132c7f894a5035a13140038f691fe6072c7ae887111ba48748ab8101285223a4022817a805300247fb80291d4a133ca524029823e00cc7cb8ff902ba3c3c86e940d001620ec0dc818326cd002e0198f97001606cc75280091fee3fe40b48d79099e0132005c0331f2e215c0144009808200240198f9712aa000402080331f2e011c00582070086029c05887ad0826329c0048857006a3fcc16190cd05ba0b6c7f491db0171002e020800910ae00cc0058f968087010400480331f2e2554653800100663e5c0048041008e07f442b8d7901c61eb420980351fe6141403482dd219a3ef416b82db0085011e02080351fe601a400480331f2e0004104820b037a) (q (ReplayFast.packedGroup 6 0x3600681a5001a008c2fe8fe680470034054804f07ee0ba408480f10045013e101819b0f42448404685fb009d004600683fd07621224013400d8022003405480c124e90036006869b01121e84008875f07fa170c061896281131a3c00640718a3a4772028c0c10b850046054812a801b0adc05484130022032c006838307fa408ca1d8679245a0ec48c088d723a6000415e85b1047900360548025001a0094003801100e21a2c044828d05160a1c12b90d9109a01442168401029e0a6c3f9408996021e84145824b1e360d542d2915b23ba0224a4880dc8023038c003876700221a7a095c0251431038e1458070811b10cc218808d072502d6013801522c5015602a8b43016a2d6c56d87510ed623944588b4723f22d64003806106722ac205ac0b50d122d6205ac00715621a345b080e30169015634b869d16c22d6456d874d0ed6238c0138961000e005459b8ab1214a0d1ca1e872914d218d40718b5a809315cc02a402f8ede02ac013879f0bee2bec0178049234104a600a926e804300842ad408180420202056c021015904960109500824300848f2411b804237b208cc0210f5d045e01087e6822b008443f4113804245e2087c0210f69041e010913c820b008489f4095812a336a07acd3b05a903be361801504c245bc086872d0f221a94073c5fb071102963aa87411ca648fc2fb8fad0722017c737402d805a029206cc3f705050296751809b8d360ada016c02d01ce093406c802d01ce029407782b7004e2f2404d841f000e1e7c37f8071260a2cdc5dc80f5015f1e7c3af84070442492c1a78f1d0bf6379a04dcbc90e4608a400386b1179209943b588ef10c61e7c37f9305166e2ee4083875f15f604340bc8195013603442a185fb0b8618bc1ee81e90832458a04dc00704ca4c1457d810d032a05e43af838317721e7c35886ff01a601042068dd507121b342c1830f05be0b849cd809b0ef2090c0498dbd06be10dc90e909f03d204141b791351cd63aac764822f015d0416010876b11d622ac4718b271de208d48b1929103de36942af93b5020a2aea086c0bd017e3642083c79f01eb005c03f8cdb07790296083824d01ea0292083c0ef02ae235c0128aff1b8604940d28a3881eb235c01240e781b22f42016c0d924de03d408380ef065650f415b802d0d9a1a5c0868b66805b039c2038f1d0d2e1e7ca1e8b67005a2ff2073d43d002e1a8434b8b6715fe00843a6831b287a273c1e091910f82370c3b58d0113ba08ac17e83e5023e239447785091056218c4e181e901ce46d48eb82a7059e022c0d381bb1471043618d810d1a01041e06c80ef056e043c34b8a9b180a2ce41188349020d043e07782b70d2e0caca1e9278821b0e9437640f581de036415b8697179203d40128b03068e2a6c11881079f921a3c5f440f592c6248ca1e89d881df001c55f40e3804e027c00b40d98d3a0ada052cbfd0baa2ea2051c0a305920b2c65b40a3991a0b1c647409591ea313a03cc77508663e4a02dd09f0265016633b869e80a73e2c1bb9312809f1e5c245862e809b1a7403f4049800e05ba010c985004e0054010402f8dca009a010c5d1133500766298c4d0e023162008c69b0d320074010869300221a6c34c802f0d263e3419f84130332012423492fd20ba353c17a802516fd00be76b83f507e6390c7c6833f0f56104c07d82090332527c2a68e13014a11a428c8e8925fa417417a802516fe012409e4021803a3b5c1fa83f3205e008434187310e3100862d293850d26183c19f87ab08261bfc34d80210d8e1c240518e31026601ec2348eb51d823b140018ebd1ec2142427e853e80431a4c38f813300f6016200fc13301b1007619f8021005e009c09086990a8e153c00e8395028235fc156401d8042009c34d869301820adc345804f005e0cfc2a7804d051a132c03c8071003a007c019923b0b6e070200fc079003e01c49d580a3085a3e1403d818f151d013619f80210d7e1a2c01386930d36013c3888547009a0a5c139813c809b030440086b70e5a194c692836508590046099807b002100be34c802e80931a6c146828125fa01343fd402f8d361eac010938500ee3b6a010c33f08261bfc817869b0042390c01780490706014c9c28ed725fa128c8208d9f07360e741cf8001052e2364810821b0319014e817869b0d160084721802f0092014c00880951d863a7c02d84a304a20ea45e88e7702ea158204ac8951d85014e345869b0d2640bc8aa89bf071a46f473a87490b621da447288b1012a3822024d02f1c8600bc3498053009201ec6274049909a40bc0108e43005e1a2c34984a303aa01240144053a05e0084721802f0d364e1403b84a31dae1a2c3498052805f1a6c071802f1dad038e099938500ef4bf466d402f8d2601dc21386c7042e00bc47b407787d20cfc34d8413051204cc0cc938525fa38fc7e7904108ee41da029c1e100924fca010ce43051a1a6c0268f9901e601e400f82bf004234ac87c8053205e1a4c15b8281067e13a403b807101c603bc5268a7f1546095422e8ebc81df24a40c781251559038e52389f52926280a03bc04d1f320cfc2098199270a3ea403b4053a05e0a3434d804d05020cfc2098e4300a606649c292fd0ff5014e05f8079019e50e42a38021002a13b402680531c763e6419f841301c606649c2807681d7) (ReplayFast.packedGroup 6 0x330203ec07d18520594642407d805a1dd42198169182652dc05a406b988e303c0b58c5480c300b460d8ccf02d631f2025c3831f2501060208c210096305202dc623004d01663a1874109921a7a02bc4a508d100ae145802a80ab1d0c25e402b80aa00ac6694055983a015413c800100ae130c15b84b719b5015e0168cc701c2337c3a1872d0e561d049c18cd5094a290a02ac02d04f201543958731198e30740008cd501c200fc17684ab08720adc9e2868f0f961f3466d886f1eba33743c783a319a2015c3d88cb922e624041c281012486318a02bccdb183a12ac01f802d198e038466b850b0d0204842b981bd0af2055463140558e861d042618058808300fc01e8c94805b010401682930522307466d87750ef2058c0b48c63217a0332020c02d05220a4c0208c1d18fe1dd43bc874500c205940ed80cd0216016a020cc7f0eea1de460e806102ca01ac066402d805a1cac398804100fa515c02a802d0842021402b8c1c810b00b4212842118fe05ac66d405580fa010401680550e561cc41d38421289501f6020827100a901860428c62808309f4149802d065a015434782b700fa0314067849900c20a44020407d805a0cf402a868f01121d041488076803f1d0c3ba87410ef21d1400f406d91ea3122016c0550d160154396802d019205f413e806d09163524917406d80aa1a3c15b82930522336460e84b919b500b602a802d0eea01b47df807d03ca0784395872f0b2d01f657c9058805b0c9c19980550eea254c06f8287005901b6036814d00aa1cac398872f04e2512c0f2859680db1cac398806d06060c048d7406d80da1a2c02a406d80aa1d1403e80f904e21a3c15b806d040e4c14069849905220a4c020407d80aa09c4347806d290a009a036c0fd00c203142aa40618e5a1cac245826e80ab018402a802680c31cac3ba8303060a1e4a02ac7410e8601541438061005a1a7c044807d00d902263ba8ee30bf10186006805506620cb414882870e861d0434f87750ef21d14648893900c215cc08f809480c303340308132810b30740af8c7e80fb0ccc19385f480db1dd486a806c80c33a0c01340558526015202bc5730032025202ac2910e86307438d869b19b20adc25a946a80a3305c61186691859010660e802f99b212bc66a402d8ef21074064402581b60b2c190401784fe336a006c027001a00940038015005a015c0179305002e2bec0288061010a01043bc807d021a02241ee840d01a617ec02a4089800e4c1459b80510f3e00943c980230f2a170c1858583061e0b841458342808300bc016879f00ae001c9828017010a2cdc028806115f6377400680250486010406880230bf60f7402ac35703d23abc05a4041805e001c0169305002a005c57d805700fa043402a8085166e12940288061070606643cf800d004a010406983891baa1034182830f0126096c1d0835f213e0a2c14a82df03660b640448eab1fca0fbc7b640898112233480d8d8b00623f1a044cf7d1ab600c47b1408595f61e7c00a8f59160201f46c84055802e015415b4017801a00940168057005e001c982879f002e027c6ee87670d3e005c59b808501121bdc2f740898f3e0ef439687911a1617f407740858f3e0ef439681fb0402067c68580ee80ab00bc02b805500fb278c0574061966e02aa02ac02d005e001c982801515f604340ca84a500ae1e7c0178ddd046501461108afb002a04340bc402f80a248fc1ee802f002e03fc006805525a60e2c6d24051805e005c166800700c21d2c00a876b00a22392030ca81157a50f45de402f804a00b4030879f06b6462c1ed8407004634dc3c986cd005e23ac3e1807d20661c0a03ec057002a3a8a030c08500fa00bc472883d00ae1e7c00a800d004a01848b18ea304521b4c8d38a5e810b00bc02b879f001a001c5648025000e0d2c05a407d805e02144724057805a0094046802f11ca02249ba8afb004a52ac3498015000e04dc1718dff1a6e034c6c8807d00ae53041528134811b52ac3cf8015001a005c0d186e7103e1afc3c881e70bfa3d141c4820112762c5a044c693010b0054028c007231e49e45f9931e809f12340938a0714320db450f40418f22010437e402d802a4d4200bc00d002d009601387550252009c012875f0e5600341598016804b009c00a875524de009c00a92790ebe00343a380250eda239400b80270f3e00543ad872b000e00b41de82b7009e2fcc8c7404f84d62a22012c75f001a005c013879f0eba1cac0038025077a00b48ef943d06d100b6013879f0ebe003400b872b077a001c00a8747094a00b43b588e5107a17448c7930725290096013801524f1004e22e84bb23f100463348000801b003412680270152004c00880bf019e0de2008c013004a2134006802700c202a400884011cba4d44174805705510046013801101523ddc2fe804f26a1009600680270d120ff434980110e861e8402880c3027d004e006806100221e841fb92b9256a1e4c009802509d6102412381ff0011009600680110f420fdc3c992b50e8602a40428373223d004e00887a107ee008c95a92b9015203642fe8a6501a608141234011804a00440068061004e1a4c3ad8743015208fc13080d900ae004c75b80a11e6e451c3c69120804b02a49a84011804e02a41019350801b0044012800d2409008e3ca85290f25)))) (q (q (ReplayFast.packedGroup 6 0x19c074802d0e861dd43a08745183a0a2c0208c150042303c0258c1309ba30ac3c78c1f086652dc0e18b4f169a2d4455792870209008610980670e821d14010800d1595008609180208097000c613801718423094278843b005e03a4015874502660fa40cc8bf5181900d6025802b056e00bc0018c270d1e1c0461687b1183251a460a82c5005a008c14b8017182e3e4c1c1803503b9012ea348c1500560adc0178003184e1a3c3808c2d0f62306400b80e9082640dc01ac6a1248a134200bd469000651340178023182e0bb40338c2701d200ac15b87750e8212fc6148c230a0a005c028803500aa15cc2bc804b0ab22da4608831b03aa00a49914055a8e23094614874511ea4f44607917726f2011c1f48113021634c2025c02d0eea1d043bc85730af215d45b493e7182230ac07681d51f720b8201acc29005a008c60a8c17005e000c39587750e821de439782e7181a0b2c6e594b527ce0d74318857307061be4a54401780560adc01184bf1846305c60a8213005e51b429a881d181a21e400b402b8e8612940159459000600ac61384b3185100ae00180350056339c67a4045836604ca01ac4b9096a1294a2f8ce8805f000c0168ccd18364e0401787cd0fae00b401a8c4d02d2333a01ac02d0e861d1490e8133033200d461d90cf08e2332201ac745026600b42d681b3021631f40af8c60805f00b43a1874504ce332401780750076313490e8470805f00b41338cc900571d0c02b40238006008c13f8cd8804709fc13c802d0006024c9c0802b0e861cac3ba87410d3e12940118801006a331c6488cb9005e178402282eb19be1f2c3e886a1061e465c41b86fd1d1a025c5ed80cf1e2100d601682790056024c0019381004620046488cc7058a32e2011c00d0e861d0434f8741192200b4663826904da1d0c3a29483006a008c18d806116dd00d601687751bed008e0168cc70e02337c3a084a5192217843e88837006a2f6c5478c91007a00b4663872b0eea1de417382e10f62335c2818125037a012c6688023082a204c63f404ba4821e3c63181cf19b900d60168cc70e02337c3a0872f05de0bac6688cb90f1e1ec42c5402b8126000c33e802a805f00f43a2870115920bc43a18f9f04622f82015c68f04fe00bc15b4017a8e2506c612400f805a028c61d8c35058a30e2001c00f0006150c013400f801e000c252804b005600d464e84c9098633a402a80171961015601e802d199e4f143e5886f19de10e48c980e100c61cac39782ed006201cc08d838319f204043c78cf70b261444a7e8113207a051c6354035801e000c252804b005600d402a84c900820174034806d00b200b43bc82e110de4564050808d0e8251bc02d8ca919463eec7ae82c50ae632cc617862301562a7a050cc8b1ce63232034c4a501421f2c437915900d2129401680a9011b332c6528cc908720232054c4a528de016c65484391eba121c65985130f1e32d202ec02b0006012c007803500aa1324020805d04fe01b40b58c7e814300b40b593c518f901b607d8d7e80bb017402cc7cb094a4f1402c405d89921294437806900ba32ec65e8f5d0872330c24385130f1e3312034c4a5192e325421c8f5d090e327c289878f19410176437919700c61294016821500ba332c66484391f7604642b98579020231841ce94fc80bb129439587410e5e03841758097058a01d41e087d1106e0c8420988f90d1e166452b40558986000a01ac0270096000c33380550e5a1de42a5805d03ca358435b80350e8202ac094405d8e561dd43c840558e561d043c7800d004e26f4601400f8006012c39587410e5e30a42618c23001e1e3c0068c2b0b2615d44e68dd91806304c3098bf8801f000c261800f01260142007c0030e821a3c0068be8800700ac01687430e820adc34f86670006306c6148c1528be30842548c230a3219f460b853521e23032001c02b056e022428c8003193a12dc64a800f00aa15cc02e806c80071d0c3a0802d0d3e199c044867d0a320284034800f00aa43d42b9805d11ea000c6264069856e1d0c3a0869f0cce022433e80a1096e009c03e80690106003484385a71789028628c802d199e32c429a90f11889022615b874300d701ac044409f88d233aa049c27f1839016e0168ccb28de32aa025c04b0d1e016a02cc4a5005a01d40b5805918fa05a41f48c4c811b084c059405b80b602163a182b7010a30a4044ccef0956021e2348ce8810b0adc3a1806b184612a4a2c406b856e1d0c25b8ce480b700ac3a1851909860adc02d8c15193a12dc64a800f08824a7c2b9806c80b7012c3a184c3056e19f428c866700b6155423480f100d601f60168c1b096e3322035c069096e305c29a8c0c8007312c29a800280d332a429a8c4080b700b4025867d0cce333c6588535188a03c4043404b80961dd4395879480b300b407080d71875012e02c805b009501861188ab4809700ac02087430e821a7c25284c300c20214016807d00d6012c6108c13183e308c60a94b700d210e460e827f182e084c0448833232a043c7b3950d02020e0c9218c1081130bbc4038025058650ac606404b805a1dd4219804b192631dc20a80b480971d0c3a0869f094a00b43ba843302d631fc13f8c79009600c2042cc9d185233846778c8501c20bbc0e1807502421f44289850b106e33e46798fab0f62) (ReplayFast.packedGroup 6 0x6640980d301e2502a00bcaa11526003c52a4011946a27f4522800f8b4e0122006ce89205e0134292400b82c6359a000c00100bd002600083bc800b000472a4003801a49ba000c0010016006400080050012000c39587410e5e0a54263868f0502337c66a8599001d002e00080050012000c3a0800b0ae60a54263868f0502337c66a800f8022295a005c001052a0252002c005001200043ba874125fa3a7c2b9842b01290026000829519b5001614a80008007000414a8027000600b466380010eea1d043bc8631259618a40798fb9197200341468c9105c20b1454740038002133c28e800101ee15543888cd919b600140018cd4800b00042e684c719a612cc15b4003895a026a000c0030d360002001c00300020214002868b0a5d001600282b7001212dc3a1846902c63192004c0091822001415b80030e861d042348c21095209d4611858d0155002600480050006009c31181611825002600282b7000200b43ba87790e3e309c25684b318461734610400598521d0c04382b7096a33d40018089000200cc00d8c850b1a057c63540038e86000c00582b700d6005c007800b056e0024001803500021d0c3ba8519004e183c2a7862d08d2001425b801b0e8a15cc47a8c51243a428a002c71101c2018c395872f19f20bc428a801b0ae6165c0028ce103a2499408b401b8d163a0200bc00b056e00b43a18ccf08d201f2007ccf700160adc0018743096e027a005c00f0069002601a8001001600243ba87410c5a01da004c001006a000c00d80090e86336c00b81d501f615241064009801215142a4802d26a603ec3ba842f03c21cac3a2872f04124c1407593e311b6164a004c743056e11a40048cda8037318c001816319b5005e23482b7001312dc6694003806a0004395872f001230a42cb8002801f0004005c549004d002601a8c29005a306c00087410ef21d14001857311ea303c08585ad11ee30341738c15059652d40218549056d000e3a085df0a923a7a000c0010042000c00b802b005e008c004800b0516003c0b28c82801f00b43ba870102ca31e463b8c8900620e0c03c878f0c5e009a005c001051600240008021005a000c00b938100560adc01780230e8a1a3c0058c79007e322c625807502661f340cc87d7243230dc2d6810b02be317a005c00b005a4e04031874505da003c099801d188e31242f080310f960e0c04080790f1e315a007c00b0e0200b49c087430e561cc43ba87410e8a003c63b8c49003610cc03c8c9307561054085816b0b5a4de46f88051169a42e45a8401b98ee04440af8c5c801f06641768063005a1d043a285e10062256c3e587d1070620dc03f80790826044419082c5001e057c6448c3318f61ec43c78c81190e35dc62380470275003e62d8c6f01021e3c636400b805a1d146578c8318a6326c0998031070601e4088815f18d100260008017005600bc01180030e821d140048caf001e314c099800b033206cc64d895b1885003e0178003004600246578001002e00ac3a187410e8a0a2c64d8031070601fc01b807a801700b49c087430e8a04cc029819903660b0c0208c42801300ac15b868f005e00843808001005a000c00b938100c600ac0118741051600e403a87cb0fa2456441b8009196a3284176821300620e0c03f947f0826108c0128ce3008a02b4a86801d19f631bc0ec80290ae623d467c4009805a4e0403a87cd0fae1f2c3fc87450016322c004803d189648640cc81328013322c01687410ef251440078199243230dc07681af18e6040c0048ca305c20b140068a8e80130c2c3d88009195a32cc0e5801a801f1d0c3a087451cea455412f89be801700b49c080750fa220dc3e580630e861d043a282ed0016003c00f8c35189200ec73a9155250a26fa01dc0ed010645643fc8199035e31c4081803b191a0c2c3d880091932327c0e58d7680771d0485991190706324c211807e803f0bb401693810e8200c41c1807f08260c84161801f006f080c013401f8e861d043a2807b0b75003e17680750fa220dc3e687d70e82003c01880250706104c03f400f989206ac045808f0122007c007400b80ea1f343eb87cb22b200b43a0874502660664005895b011e028c048801f8f623262005c745026606cc3a08c35042600c41c1807f08460112000c021005a000c00b9381005e008c3a1872b0e621d1414b8cd900021c041768cdf006e1f2c3e687d70076002c66e878f0746007c0cc804b11ee06cc12b8c3d05865092025c7750ef2033402580551de5002e283800a8097056c631403b806e1f4441b87cb0006008c0178017004200b414b8cd90e02337c00082ed2702018c3a1872b0e621d140258c7f064202041618cdd04ae1e3c1d1924302be318a01bc0030056005c01693810eea1de43a28e9500ea30f401b803b019a04d41f482768017018c81c811518ea073c0058c6326da01562b9809480a31d0c3a0874517d22acc3918b6c80970c5c18d87d1106e1f2c66c8c7f0e0202044038cdf19ba1e3c668403f8e861d1401b803b007e312c65489b3026901163a28133241e06cc618811d187d00f63a28c37008a312a01cc03b007200f462483e91869010601c8fc51d2900d681f8026802f005c010c741001a2fba00bc003184e005c6108035184a13c421d850300560adc017868f0e0230b40118c1705da)) (q (ReplayFast.packedGroup 4 0x8c00d82b7001203c407d8099016e007c004852b002e056469a811f003219a4005801314a2031c53b401388ba029c00940078dfe001c0cc801d002240bc00287a50c1e1a741488023056e002404c80b10a3a01c46e8801b0f1e03c40a4801f01ca0b4c1794007800a001c74486ff002a013a011c69d0d1a0b42010c021004600941628fd509623f5a012d02b09620bda011c021096e12ac17b82c51fb500860118021058a362c2548d84804735bc1628d82803f026400f80231ade0b2c683402380420b2c68784a91a1100866b884a91ae9007e00f84b70956089c7ed401fa21a12c47ea82cb1c89007614a902e800b0014008c28b205d00261c784d1056d00160028291205d00163aa8139000a0b7c49580091806003600a85fd01cd002634e82b7017602f409c800512560b7c00a87550f4a40bc7ec8699076a0a543468f47001a0e3c07d801100123adc10c83cf0b85002e226800b05e500468178295076a003434e82b70d1a04e4002892b1fb23d1c1c780fb04fe02dca0987550d32035405f80bd05be0b0c00a87a50012170c37e806f016234d407a8a1d05f6350c00c86cf0cd21b6400881071a9607ac7aa40198a6a2efc2d3823a800b04e449587a51fb217f42fd8019017a001405c801ba05e1d5434e868d052a0adc2aa82a1071d) (q (ReplayFast.packedGroup 2 0x40bc002800700021a7415b86990d1a0ed414880230012003400f80f1001500365538a59001e2a5a003c00700031a747d685f7205e1d543d280a51cde0004032809c8017007404c80110eaa007c0108083001a3f62003c6950dfe0074008902f000a1e9400386cd0fee49ec4d085fb0d3a1a341da829104fe) (ReplayFast.packedGroup 0 0x9c00080150005000605c801d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35254 : (runProg 6 (evenMask 217) (s35254,get4 s35254 0) p35254).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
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
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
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
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h42 h46 h64 h84 h94 h102 h106 h108 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35254 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3447,(R Z7601 u108 108),(R u1 Z3 1)⟩,⟨Z799,(R (R Z4969 u42 42) u106 106),Z799,Z799⟩,⟨(R u127 Z1589 127),Z5820,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2439 127),Z6918,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3663,Z7776,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5268 u42 42) u106 106),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1777,Z6326,Z1777,Z1777⟩,⟨Z2656,Z7067,Z2656,Z2656⟩⟩,⟨⟨Z387,Z4064,Z387,Z387⟩,⟨(R u71 Z1161 71),Z5484,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1977,Z6715,Z1977,Z1977⟩,⟨Z2888,(R Z7198 u108 108),Z2888,Z2888⟩⟩,⟨⟨Z625,(R (R (R Z4513 u42 42) u102 102) u106 106),Z625,Z625⟩,⟨(R Z1340 u94 94),(R (R Z5667 u42 42) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2213,(R Z6814 u108 108),Z2213,Z2213⟩,⟨(R u127 Z3244 127),(R Z7356 u28 28),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3519,(R (R Z7648 u28 28) u108 108),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z5010 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1637,Z5998,Z1637,Z1637⟩,⟨Z2488,Z6965,Z2488,Z2488⟩⟩,⟨⟨(R Z296 u102 102),Z3750,(R Z7829 u108 108),(R Z296 u102 102)⟩,⟨Z1044,Z5298,Z1044,Z1044⟩,⟨Z1816,Z6398,Z1816,Z1816⟩,⟨Z2719,(R Z7091 u108 108),Z2719,Z2719⟩⟩,⟨⟨(R u12 Z441 12),Z4218,(R u12 Z441 12),(R u12 Z441 12)⟩,⟨(R Z1203 u20 20),(R Z5539 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2018 71),(R Z6738 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),Z7241,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z657,(R (R Z4562 u42 42) u106 106),Z657,Z657⟩,⟨Z1388,(R (R (R Z5714 u42 42) u102 102) u106 106),Z1388,Z1388⟩,⟨Z2248,Z6848,Z2248,Z2248⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7438,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3568,(R (R Z7693 u28 28) u108 108),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),Z5039,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1689 65),Z6070,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2524 57),(R Z7000 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z324 71),Z3803,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1075,(R (R Z5375 u42 42) u106 106),Z1075,Z1075⟩,⟨Z1848,(R Z6478 u108 108),Z1848,Z1848⟩,⟨(R u126 Z2803 126),(R Z7132 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4330 u42 42) u106 106),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1228,Z5584,Z1228,Z1228⟩,⟨Z2055,Z6756,Z2055,Z2055⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7273,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4592,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1447,(R (R Z5757 u42 42) u106 106),Z1447,Z1447⟩,⟨Z2334,(R Z6874 u108 108),Z2334,Z2334⟩,⟨Z3333,(R Z7502 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z88,Z3617,(R Z7749 u28 28),Z88⟩,⟨(R Z940 u20 20),Z5226,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1734 u42 42),Z6190,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u116 Z2598 116),Z7041,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z340 7),Z3854,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1124 u94 94),(R (R Z5444 u42 42) u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1909,(R Z6586 u108 108),Z1909,Z1909⟩,⟨(R Z2850 u63 63),Z7174,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4432 u42 42) u106 106),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u121 Z1279 121),(R (R Z5615 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2097 57),Z6782,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3058 121),Z7314,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4698,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1555,(R (R Z5776 u42 42) u106 106),Z1555,Z1555⟩,⟨Z2412,Z6896,Z2412,Z2412⟩,⟨Z3382,(R Z7568 u28 28),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3472,Z7613,(R u1 Z7 1)⟩,⟨(R Z806 u76 76),Z4982,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u127 Z1594 127),Z5847,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2444 127),Z6923,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3689,Z7784,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1010 84),(R (R Z5272 u42 42) u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1789,Z6346,Z1789,Z1789⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7072 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4083 u42 42) u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1169 71),Z5495,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),Z6724,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2905 116),Z7209,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z632,(R Z4532 u102 102),Z632,Z632⟩,⟨(R Z1364 u28 28),Z5672,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2230,Z6824,Z2230,Z2230⟩,⟨(R u127 Z3254 127),(R Z7373 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3525,Z7659,(R u65 Z28 65)⟩,⟨Z864,(R (R Z5015 u42 42) u106 106),Z864,Z864⟩,⟨Z1649,(R Z6014 u108 108),Z1649,Z1649⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6972 u28 28),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z305 7),Z3756,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1051,(R (R Z5317 u42 42) u106 106),Z1051,Z1051⟩,⟨Z1820,Z6418,Z1820,Z1820⟩,⟨(R (R Z2744 u54 54) u61 61),Z7102,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z465 u42 42),Z4256,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1210,(R (R Z5544 u42 42) u106 106),Z1210,Z1210⟩,⟨(R u71 Z2023 71),Z6742,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7247,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4568 u42 42) u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1392,(R Z5726 u102 102),Z1392,Z1392⟩,⟨(R u12 Z2252 12),Z6856,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u126 Z3304 126),Z7455,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R Z7708 u108 108),(R u1 Z44 1)⟩,⟨(R u84 Z901 84),Z5194,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1698 65),Z6114,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),Z7016,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3822,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1082,(R (R Z5379 u42 42) u106 106),Z1082,Z1082⟩,⟨(R u116 Z1856 116),Z6502,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u126 Z2816 126),(R Z7141 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z519,Z4350,Z519,Z519⟩,⟨(R u57 Z1242 57),(R Z5600 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2073,Z6761,Z2073,Z2073⟩,⟨(R u57 Z3020 57),Z7280,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4610,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5762 u42 42) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6884,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3341,Z7513,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3633,(R Z7754 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z945 84),(R (R Z5237 u42 42) u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6214,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2632,Z7047,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z344 7),Z3861,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,(R (R Z5464 u42 42) u106 106),Z1129,Z1129⟩,⟨(R Z1920 u102 102),(R Z6614 u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2854,Z7179,Z2854,Z2854⟩⟩,⟨⟨(R u12 Z561 12),Z4464,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1296,Z5634,Z1296,Z1296⟩,⟨(R u121 Z2123 121),Z6787,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7322 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z758,Z4724,Z758,Z758⟩,⟨Z1565,(R (R Z5781 u42 42) u106 106),Z1565,Z1565⟩,⟨(R Z2426 u63 63),Z6901,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3388,(R Z7578 u28 28),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3495,Z7620,(R u1 Z14 1)⟩,⟨Z811,Z4993,Z811,Z811⟩,⟨Z1600,Z5962,Z1600,Z1600⟩,⟨Z2459,Z6937,Z2459,Z2459⟩⟩,⟨⟨Z269,Z3694,Z7802,Z269⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5277,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1799,(R Z6362 u28 28),Z1799,Z1799⟩,⟨(R u116 Z2704 116),Z7076,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4096,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),Z5513,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),Z6728,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z2910 116),Z7221,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z646,(R Z4548 u102 102),Z646,Z646⟩,⟨Z1373,Z5703,Z1373,Z1373⟩,⟨Z2235,Z6833,Z2235,Z2235⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7385,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,(R Z7669 u108 108),(R u65 Z32 65)⟩,⟨Z882,(R (R Z5019 u42 42) u106 106),Z882,Z882⟩,⟨(R Z1655 u94 94),Z6034,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z6982 u28 28),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z314 7),Z3776,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1058,(R (R Z5342 u42 42) u106 106),Z1058,Z1058⟩,⟨Z1827,(R Z6434 u108 108),Z1827,Z1827⟩,⟨Z2758,Z7112,Z2758,Z2758⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4284,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u84 Z1219 84),(R (R Z5548 u42 42) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2036,Z6748,Z2036,Z2036⟩,⟨(R u121 Z2953 121),(R Z7256 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z683,(R (R Z4575 u42 42) u106 106),Z683,Z683⟩,⟨(R u84 Z1425 84),(R Z5734 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u12 Z2262 12),Z6864,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3318,Z7468,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3608,Z7726,(R u65 Z64 65)⟩,⟨(R u84 Z905 84),(R Z5211 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1704 65),Z6138,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2550 121),(R Z7023 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3826,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1103,Z5393,Z1103,Z1103⟩,⟨(R Z1866 u108 108),(R Z6534 u28 28),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2828,Z7153,Z2828,Z2828⟩⟩,⟨⟨(R Z541 u76 76),Z4386,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u57 Z1251 57),(R Z5606 u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2077 u102 102),Z6767,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u57 Z3033 57),Z7295,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4628,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1490,(R (R Z5766 u42 42) u106 106),Z1490,Z1490⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6888,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3357,(R Z7530 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3644,(R (R Z7759 u28 28) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),Z5249,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6238,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u116 Z2642 116),Z7055,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z364 71),Z3866,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),(R (R Z5468 u42 42) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1925,Z6642,Z1925,Z1925⟩,⟨(R u127 Z2860 127),Z7187,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4478,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5650,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2131 u106 106),Z6799,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u116 Z3115 116),(R Z7333 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u12 Z771 12),Z4928,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1580,Z5790,Z1580,Z1580⟩,⟨(R u127 Z2430 127),Z6906,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3425,(R Z7589 u28 28),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,Z7638,(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R Z5006 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5982,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2467 46),Z6953,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨Z287,Z3716,Z7818,Z287⟩,⟨Z1023,Z5283,Z1023,Z1023⟩,⟨Z1808,Z6378,Z1808,Z1808⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7083,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4116,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1196,Z5530,Z1196,Z1196⟩,⟨(R u71 Z2010 71),Z6733,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z2921 116),(R Z7228 u28 28),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z652,(R (R Z4556 u42 42) u106 106),Z652,Z652⟩,⟨Z1378,(R (R (R Z5710 u42 42) u102 102) u106 106),Z1378,Z1378⟩,⟨(R Z2239 u108 108),(R Z6841 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7417,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3551,Z7677,(R u1 Z36 1)⟩,⟨(R Z886 u20 20),Z5030,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u1 Z1663 1),Z6054,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2515 57),(R Z6994 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z319 71),Z3783,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1070,(R (R (R Z5363 u42 42) u102 102) u106 106),Z1070,Z1070⟩,⟨Z1836,(R Z6454 u28 28),Z1836,Z1836⟩,⟨(R Z2769 u125 125),Z7122,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),Z4308,(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨Z1223,Z5564,Z1223,Z1223⟩,⟨Z2047,Z6752,Z2047,Z2047⟩,⟨(R u121 Z2961 121),Z7265,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4580 u42 42) u106 106),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1433,(R (R Z5753 u42 42) u106 106),Z1433,Z1433⟩,⟨(R u46 Z2302 46),Z6869,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3325,Z7476,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R Z7742 u28 28),(R u65 Z68 65)⟩,⟨Z917,Z5219,Z917,Z917⟩,⟨Z1715,Z6166,Z1715,Z1715⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7037,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z336 7),Z3830,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1114,Z5423,Z1114,Z1114⟩,⟨Z1894,(R Z6550 u28 28),Z1894,Z1894⟩,⟨Z2837,Z7160,Z2837,Z2837⟩⟩,⟨⟨(R u12 Z547 12),Z4416,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u121 Z1271 121),(R (R Z5611 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2081,Z6774,Z2081,Z2081⟩,⟨(R u121 Z3048 121),(R Z7303 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z740 71),Z4644,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5771 u42 42) u106 106),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6892,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3375,Z7547,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3651,(R Z7767 u28 28),(R Z189 u76 76)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5260 u102 102),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1768,Z6298,Z1768,Z1768⟩,⟨(R u116 Z2646 116),Z7060,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z368 71),Z3927,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),Z5473,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1931,(R Z6698 u108 108),Z1931,Z1931⟩,⟨(R u127 Z2868 127),(R Z7192 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z620,Z4494,Z620,Z620⟩,⟨(R Z1336 u94 94),(R (R Z5663 u42 42) u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2198,(R Z6808 u28 28),Z2198,Z2198⟩,⟨(R u126 Z3204 126),Z7342,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z787,(R (R Z4956 u42 42) u106 106),Z787,Z787⟩,⟨Z1584,Z5800,Z1584,Z1584⟩,⟨Z2434,Z6912,Z2434,Z2434⟩,⟨Z3441,(R (R Z7593 u28 28) u108 108),Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3449,Z7605,(R u1 Z4 1)⟩,⟨Z800,Z4977,Z800,Z800⟩,⟨Z1590,Z5821,Z1590,Z1590⟩,⟨Z2440,Z6919,Z2440,Z2440⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3665,(R Z7778 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z5269 u42 42) u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1782,Z6330,Z1782,Z1782⟩,⟨Z2658,Z7068,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z392 1),Z4066,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1163 71),Z5486,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),Z6719,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7199,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z628,(R (R (R Z4514 u42 42) u102 102) u106 106),Z628,Z628⟩,⟨Z1341,(R (R Z5668 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2214,Z6821,Z2214,Z2214⟩,⟨(R u127 Z3245 127),(R (R Z7358 u28 28) u108 108),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3521,(R Z7649 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R (R Z5012 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1638,Z6002,Z1638,Z1638⟩,⟨Z2489,Z6966,Z2489,Z2489⟩⟩,⟨⟨(R Z297 u102 102),Z3752,(R Z7833 u108 108),(R Z297 u102 102)⟩,⟨Z1046,Z5301,Z1046,Z1046⟩,⟨Z1817,Z6402,Z1817,Z1817⟩,⟨Z2735,Z7095,Z2735,Z2735⟩⟩,⟨⟨(R u12 Z443 12),Z4224,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R Z1205 u20 20),(R Z5540 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2019 71),Z6739,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),Z7242,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4563 u42 42) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1389,(R (R (R Z5715 u42 42) u102 102) u106 106),Z1389,Z1389⟩,⟨(R u12 Z2249 12),Z6849,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u126 Z3301 126),(R Z7440 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3570,(R Z7696 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),Z5040,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1692 65),Z6082,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z7003,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3805,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1076,(R (R Z5376 u42 42) u106 106),Z1076,Z1076⟩,⟨(R u116 Z1850 116),Z6482,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u126 Z2807 126),(R (R Z7133 u28 28) u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4331 u42 42) u106 106),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1232,(R (R Z5588 u42 42) u106 106),Z1232,Z1232⟩,⟨Z2061,Z6757,Z2061,Z2061⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7274 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4594,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1461,(R (R Z5758 u42 42) u106 106),Z1461,Z1461⟩,⟨Z2336,Z6875,Z2336,Z2336⟩,⟨Z3335,Z7503,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3619,(R (R Z7750 u28 28) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z941 u20 20),Z5227,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1736 u42 42),(R Z6194 u28 28),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u116 Z2602 116),(R Z7043 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z341 7),Z3858,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1126 u94 94),Z5452,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1911,Z6598,Z1911,Z1911⟩,⟨(R Z2851 u63 63),Z7176,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u12 Z555 12),Z4434,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u121 Z1280 121),Z5617,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2099 57),(R Z6783 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3059 121),(R Z7316 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4702,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1558,(R (R Z5777 u42 42) u106 106),Z1558,Z1558⟩,⟨Z2423,(R Z6897 u108 108),Z2423,Z2423⟩,⟨Z3384,Z7572,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3488,(R Z7614 u108 108),(R u1 Z11 1)⟩,⟨(R Z807 u76 76),Z4984,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u127 Z1595 127),Z5850,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2446 127),Z6926,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨Z247,Z3690,(R Z7787 u108 108),Z247⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5273 u42 42) u106 106),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1791,Z6350,Z1791,Z1791⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7073,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4084 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),Z5506,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),Z6725,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2907,(R Z7211 u108 108),Z2907,Z2907⟩⟩,⟨⟨Z635,(R Z4540 u102 102),Z635,Z635⟩,⟨(R Z1365 u28 28),Z5673,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2232,(R Z6825 u108 108),Z2232,Z2232⟩,⟨(R u127 Z3255 127),Z7377,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3528,Z7660,(R u65 Z29 65)⟩,⟨Z869,(R (R Z5016 u42 42) u106 106),Z869,Z869⟩,⟨Z1652,Z6018,Z1652,Z1652⟩,⟨(R (R Z2502 u108 108) u110 110),Z6976,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z306 7),Z3757,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1053,(R (R Z5330 u42 42) u106 106),Z1053,Z1053⟩,⟨Z1822,Z6422,Z1822,Z1822⟩,⟨Z2749,(R Z7103 u108 108),Z2749,Z2749⟩⟩,⟨⟨Z472,(R Z4270 u102 102),Z472,Z472⟩,⟨Z1212,(R (R Z5545 u42 42) u106 106),Z1212,Z1212⟩,⟨Z2030,Z6743,Z2030,Z2030⟩,⟨(R u121 Z2949 121),(R Z7250 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4570 u42 42) u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1393,(R Z5728 u102 102),Z1393,Z1393⟩,⟨Z2259,Z6858,Z2259,Z2259⟩,⟨(R u126 Z3305 126),Z7461,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R Z7714 u108 108),(R u1 Z45 1)⟩,⟨(R u84 Z902 84),(R (R Z5198 u42 42) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1700 65),Z6118,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2544 121),(R Z7018 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3823,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,(R (R Z5380 u42 42) u106 106),Z1088,Z1088⟩,⟨Z1857,Z6506,Z1857,Z1857⟩,⟨(R Z2821 u102 102),Z7147,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z535,Z4356,Z535,Z535⟩,⟨(R u57 Z1244 57),(R Z5601 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2074,Z6764,Z2074,Z2074⟩,⟨(R u57 Z3021 57),(R Z7283 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4614,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1484,(R (R Z5763 u42 42) u106 106),Z1484,Z1484⟩,⟨(R (R Z2346 u110 110) u125 125),Z6885,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3351,(R Z7518 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3635,(R (R Z7755 u28 28) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z947 84),Z5243,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6218 u108 108),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2634 u52 52),(R Z7049 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z361 71),Z3862,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),(R (R Z5465 u42 42) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1921 u102 102),Z6618,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2855,Z7182,Z2855,Z2855⟩⟩,⟨⟨(R u12 Z564 12),(R Z4470 u102 102),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5635,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2125 121),(R Z6789 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7326,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z759 12),Z4923,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1574,(R (R Z5783 u42 42) u106 106),Z1574,Z1574⟩,⟨(R Z2427 u63 63),Z6903,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3390,Z7582,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R Z7623 u108 108),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z5000,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1606,Z5970,Z1606,Z1606⟩,⟨Z2461,Z6940,Z2461,Z2461⟩⟩,⟨⟨Z270,Z3696,(R Z7804 u108 108),Z270⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5279,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1802,Z6366,Z1802,Z1802⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7077,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4100,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,(R Z5521 u102 102),Z1182,Z1182⟩,⟨(R u7 Z1996 7),Z6730,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2914,Z7222,Z2914,Z2914⟩⟩,⟨⟨Z647,(R (R Z4553 u42 42) u106 106),Z647,Z647⟩,⟨Z1374,Z5705,Z1374,Z1374⟩,⟨(R Z2236 u108 108),(R Z6835 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7405,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3547,Z7673,(R u65 Z33 65)⟩,⟨Z883,Z5021,Z883,Z883⟩,⟨(R Z1656 u94 94),Z6042,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2507,Z6986,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z316 7),Z3778,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1060,Z5347,Z1060,Z1060⟩,⟨Z1829,Z6438,Z1829,Z1829⟩,⟨Z2761,(R Z7114 u108 108),Z2761,Z2761⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z4292,(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R u84 Z1220 84),(R (R Z5549 u42 42) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2041,Z6749,Z2041,Z2041⟩,⟨(R u121 Z2955 121),Z7259,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z689,(R (R Z4576 u42 42) u106 106),Z689,Z689⟩,⟨Z1427,(R Z5735 u102 102),Z1427,Z1427⟩,⟨Z2295,(R Z6865 u108 108),Z2295,Z2295⟩,⟨Z3319,(R Z7470 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3609,(R Z7735 u28 28),(R u65 Z65 65)⟩,⟨Z908,(R (R Z5212 u42 42) u106 106),Z908,Z908⟩,⟨Z1706,Z6150,Z1706,Z1706⟩,⟨(R u121 Z2551 121),Z7026,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z333 71),Z3827,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1105,Z5413,Z1105,Z1105⟩,⟨Z1871,(R Z6538 u28 28),Z1871,Z1871⟩,⟨Z2829,(R Z7154 u108 108),Z2829,Z2829⟩⟩,⟨⟨(R Z543 u76 76),Z4390,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u121 Z1265 121),(R (R Z5608 u42 42) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2078 u102 102),Z6768,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3034 57),Z7296,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4634,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5768 u42 42) u106 106),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6889,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3359,Z7533,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3645,(R Z7762 u28 28),(R u12 Z156 12)⟩,⟨Z969,Z5256,Z969,Z969⟩,⟨(R (R Z1764 u102 102) u106 106),Z6242,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u116 Z2643 116),Z7056,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z365 71),Z3868,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),(R (R Z5469 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z1926 46),(R Z6658 u108 108),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u127 Z2862 127),Z7188,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z599,Z4485,Z599,Z599⟩,⟨Z1317,(R (R (R Z5653 u42 42) u102 102) u106 106),Z1317,Z1317⟩,⟨Z2189,Z6800,Z2189,Z2189⟩,⟨(R Z3120 u108 108),Z7334,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u12 Z775 12),Z4929,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1581,Z5791,Z1581,Z1581⟩,⟨Z2431,(R Z6907 u28 28),Z2431,Z2431⟩,⟨Z3427,(R Z7590 u28 28),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R Z7639 u108 108),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R Z5007 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5986,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u46 Z2469 46),(R Z6955 u108 108),(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨Z290,Z3719,(R Z7823 u108 108),Z290⟩,⟨Z1032,Z5290,Z1032,Z1032⟩,⟨Z1813,Z6382,Z1813,Z1813⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7084,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4206,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1197,(R (R (R Z5532 u42 42) u102 102) u106 106),Z1197,Z1197⟩,⟨(R u71 Z2012 71),Z6734,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u116 Z2923 116),Z7232,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z653,(R (R Z4559 u42 42) u106 106),Z653,Z653⟩,⟨Z1379,(R (R (R Z5711 u42 42) u102 102) u106 106),Z1379,Z1379⟩,⟨(R Z2240 u108 108),(R Z6842 u28 28),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7419 u108 108),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3563,(R Z7678 u108 108),(R u1 Z37 1)⟩,⟨(R Z887 u20 20),Z5032,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1666 1),Z6058,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2516 57),(R Z6995 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3784,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1072,(R Z5365 u102 102),Z1072,Z1072⟩,⟨(R Z1839 u52 52),Z6462,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2770 u125 125),Z7123,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z493,(R Z4326 u102 102),Z493,Z493⟩,⟨Z1224,Z5566,Z1224,Z1224⟩,⟨Z2052,Z6753,Z2052,Z2052⟩,⟨(R u121 Z2962 121),Z7266,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4582 u42 42) u106 106),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u84 Z1435 84),(R (R Z5754 u42 42) u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u46 Z2304 46),(R Z6870 u108 108),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3326,(R Z7479 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R Z7743 u28 28),(R u65 Z69 65)⟩,⟨Z932,Z5220,Z932,Z932⟩,⟨Z1718,Z6174,Z1718,Z1718⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7038,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),Z3832,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1118,(R (R Z5433 u42 42) u106 106),Z1118,Z1118⟩,⟨Z1895,(R (R Z6554 u28 28) u108 108),Z1895,Z1895⟩,⟨Z2838,Z7162,Z2838,Z2838⟩⟩,⟨⟨(R u12 Z548 12),Z4422,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u121 Z1274 121),(R (R Z5612 u42 42) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2082 u102 102),(R Z6775 u108 108),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7304,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z742 71),Z4674,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1499 u125 125),(R (R Z5772 u42 42) u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6893,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3376,(R Z7548 u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3656,Z7769,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5261 u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1770,Z6302,Z1770,Z1770⟩,⟨(R u116 Z2647 116),Z7061,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z369 71),Z3939,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),Z5474,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z1935 46),Z6706,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u127 Z2869 127),Z7194,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z621,Z4498,Z621,Z621⟩,⟨(R Z1337 u94 94),(R (R Z5664 u42 42) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2204,Z6810,Z2204,Z2204⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7347,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z788,Z4957,Z788,Z788⟩,⟨Z1585,Z5814,Z1585,Z1585⟩,⟨(R u127 Z2435 127),(R Z6913 u108 108),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3443,(R Z7594 u28 28),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,(R Z7608 u108 108),(R u1 Z5 1)⟩,⟨Z804,(R Z4980 u102 102),Z804,Z804⟩,⟨Z1591,Z5826,Z1591,Z1591⟩,⟨(R u127 Z2441 127),Z6920,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3666,Z7782,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z5270 u42 42) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1787,(R Z6334 u108 108),Z1787,Z1787⟩,⟨Z2665,Z7069,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4081 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1165 71),Z5491,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),Z6720,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7203,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z629,(R (R (R Z4515 u42 42) u102 102) u106 106),Z629,Z629⟩,⟨Z1358,(R (R Z5669 u42 42) u106 106),Z1358,Z1358⟩,⟨Z2226,Z6822,Z2226,Z2226⟩,⟨(R u127 Z3246 127),Z7364,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3522,(R Z7651 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R (R Z5013 u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1640,Z6006,Z1640,Z1640⟩,⟨Z2490,(R Z6967 u108 108),Z2490,Z2490⟩⟩,⟨⟨(R Z298 u102 102),Z3753,(R Z7839 u108 108),(R Z298 u102 102)⟩,⟨Z1047,Z5303,Z1047,Z1047⟩,⟨Z1818,Z6406,Z1818,Z1818⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7097 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z452 12),Z4234,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1207 u20 20),(R (R Z5542 u42 42) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2021 71),Z6740,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),Z7243,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4564 u42 42) u106 106),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1390,(R Z5717 u102 102),Z1390,Z1390⟩,⟨Z2250,Z6850,Z2250,Z2250⟩,⟨(R u126 Z3302 126),(R Z7447 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,Z7699,(R u1 Z42 1)⟩,⟨(R u84 Z894 84),Z5048,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1694 65),(R Z6086 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2538 121),Z7009,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3806,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1077,(R (R Z5377 u42 42) u106 106),Z1077,Z1077⟩,⟨Z1851,Z6490,Z1851,Z1851⟩,⟨(R u126 Z2809 126),(R Z7136 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4332 u42 42) u106 106),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1235,Z5596,Z1235,Z1235⟩,⟨Z2062,Z6758,Z2062,Z2062⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7278,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4602,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5759 u42 42) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6878 u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3337,Z7506,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3620,(R Z7751 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),Z5231,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1741,Z6202,Z1741,Z1741⟩,⟨Z2611,Z7044,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z342 7),Z3859,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1127 u94 94),(R (R (R Z5454 u42 42) u102 102) u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1914,Z6602,Z1914,Z1914⟩,⟨Z2852,Z7177,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z557 12),Z4437,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1282,Z5623,Z1282,Z1282⟩,⟨(R Z2105 u42 42),Z6785,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u121 Z3060 121),Z7320,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4716,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1559,(R (R Z5779 u42 42) u106 106),Z1559,Z1559⟩,⟨(R Z2424 u63 63),Z6898,(R Z2424 u63 63),(R Z2424 u63 63)⟩,⟨Z3385,(R Z7574 u108 108),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,Z7618,(R u1 Z12 1)⟩,⟨(R Z809 u76 76),Z4985,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u127 Z1597 127),Z5954,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2449,(R Z6928 u108 108),Z2449,Z2449⟩⟩,⟨⟨Z267,Z3691,Z7798,Z267⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5274 u42 42) u106 106),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1793,Z6354,Z1793,Z1793⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7074,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4088,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),(R Z5510 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),Z6726,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2908,Z7216,Z2908,Z2908⟩⟩,⟨⟨Z641,(R Z4542 u102 102),Z641,Z641⟩,⟨Z1370,Z5678,Z1370,Z1370⟩,⟨Z2233,Z6831,Z2233,Z2233⟩,⟨(R u127 Z3256 127),Z7383,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3534,(R Z7663 u108 108),(R u65 Z30 65)⟩,⟨Z871,(R (R Z5017 u42 42) u106 106),Z871,Z871⟩,⟨(R Z1653 u94 94),Z6026,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6977,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z309 7),Z3762,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1054,Z5338,Z1054,Z1054⟩,⟨Z1823,Z6426,Z1823,Z1823⟩,⟨Z2755,Z7107,Z2755,Z2755⟩⟩,⟨⟨Z483,(R (R Z4274 u42 42) u106 106),Z483,Z483⟩,⟨(R u84 Z1213 84),(R (R Z5546 u42 42) u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2031,(R Z6744 u108 108),Z2031,Z2031⟩,⟨(R u121 Z2951 121),(R Z7251 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z679,(R (R Z4571 u42 42) u106 106),Z679,Z679⟩,⟨Z1421,(R Z5729 u102 102),Z1421,Z1421⟩,⟨(R u12 Z2260 12),(R Z6859 u108 108),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u126 Z3306 126),Z7462,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3593,(R Z7719 u108 108),(R u65 Z62 65)⟩,⟨(R u84 Z903 84),Z5206,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1701 65),Z6126,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),Z7021,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3824,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5382,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u116 Z1860 116),Z6514,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2825,(R Z7148 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z538,Z4362,Z538,Z538⟩,⟨(R u57 Z1248 57),(R Z5602 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2075,Z6765,Z2075,Z2075⟩,⟨(R u57 Z3022 57),(R Z7289 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4616,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1485,(R (R Z5764 u42 42) u106 106),Z1485,Z1485⟩,⟨(R Z2347 u125 125),Z6886,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3352,(R Z7525 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3641,(R Z7756 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),Z5245,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1761 u102 102),Z6222,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2635 u52 52),Z7052,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z362 71),Z3863,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R (R Z5466 u42 42) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1922 u102 102),Z6634,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2856 127),Z7183,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4474 u42 42) u106 106),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5638,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z6795,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7328 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z764 12),(R Z4926 u102 102),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R Z1577 u63 63),(R (R Z5784 u42 42) u106 106),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2428,Z6904,Z2428,Z2428⟩,⟨Z3413,Z7583,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3500,(R Z7633 u28 28),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5002 u42 42) u102 102) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1614,Z5974,Z1614,Z1614⟩,⟨Z2463,(R Z6942 u108 108),Z2463,Z2463⟩⟩,⟨⟨Z271,Z3703,(R Z7808 u108 108),Z271⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5281,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1803,Z6370,Z1803,Z1803⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7078 u108 108),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4108,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1184,(R (R Z5522 u42 42) u106 106),Z1184,Z1184⟩,⟨(R u7 Z1997 7),Z6731,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2916 116),(R Z7223 u108 108),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z649,(R (R Z4554 u42 42) u106 106),Z649,Z649⟩,⟨Z1375,(R (R (R Z5708 u42 42) u102 102) u106 106),Z1375,Z1375⟩,⟨(R Z2237 u108 108),Z6838,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7407 u108 108),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3548,(R Z7674 u108 108),(R u65 Z34 65)⟩,⟨Z884,Z5026,Z884,Z884⟩,⟨(R Z1658 u94 94),Z6046,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u57 Z2509 57),(R Z6988 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3780,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1064,Z5350,Z1064,Z1064⟩,⟨Z1831,Z6446,Z1831,Z1831⟩,⟨(R Z2766 u125 125),(R Z7118 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4300,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R u84 Z1221 84),Z5551,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2042,Z6750,Z2042,Z2042⟩,⟨(R u121 Z2956 121),(R Z7261 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4578 u42 42) u106 106),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u84 Z1429 84),(R Z5736 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u46 Z2296 46),Z6866,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3321,Z7474,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3610,(R (R Z7737 u28 28) u108 108),(R u65 Z66 65)⟩,⟨Z910,Z5216,Z910,Z910⟩,⟨Z1712,(R Z6154 u108 108),Z1712,Z1712⟩,⟨Z2556,(R Z7027 u108 108),Z2556,Z2556⟩⟩,⟨⟨Z334,Z3828,Z334,Z334⟩,⟨Z1109,(R Z5420 u102 102),Z1109,Z1109⟩,⟨Z1879,(R Z6542 u28 28),Z1879,Z1879⟩,⟨Z2831,Z7158,Z2831,Z2831⟩⟩,⟨⟨(R Z544 u76 76),Z4392,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u121 Z1268 121),(R (R Z5609 u42 42) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2079 u102 102),Z6771,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7300,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z736 71),Z4636,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5769 u42 42) u106 106),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6890,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3372,Z7539,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3647,(R (R Z7763 u28 28) u108 108),(R Z164 u20 20)⟩,⟨(R u84 Z997 84),(R (R (R Z5258 u42 42) u102 102) u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1765,(R Z6254 u28 28),Z1765,Z1765⟩,⟨(R u116 Z2644 116),Z7057,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z366 71),Z3875,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R (R Z5470 u42 42) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1928,(R Z6674 u108 108),Z1928,Z1928⟩,⟨(R u127 Z2865 127),Z7190,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z609,Z4486,Z609,Z609⟩,⟨Z1322,(R Z5654 u102 102),Z1322,Z1322⟩,⟨Z2194,(R Z6802 u108 108),Z2194,Z2194⟩,⟨(R u126 Z3200 126),Z7337,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u12 Z777 12),Z4935,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1582,Z5792,Z1582,Z1582⟩,⟨Z2432,Z6910,Z2432,Z2432⟩,⟨Z3428,(R Z7591 u28 28),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R Z7646 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R Z5008 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5990 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2472,Z6959,Z2472,Z2472⟩⟩,⟨⟨Z294,Z3742,Z7824,Z294⟩,⟨Z1038,Z5295,Z1038,Z1038⟩,⟨Z1814,(R Z6386 u108 108),Z1814,Z1814⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7089,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z436,(R Z4210 u102 102),Z436,Z436⟩,⟨Z1198,(R Z5533 u102 102),Z1198,Z1198⟩,⟨(R u71 Z2013 71),Z6735,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2924,Z7233,Z2924,Z2924⟩⟩,⟨⟨Z654,(R (R Z4560 u42 42) u106 106),Z654,Z654⟩,⟨Z1384,(R (R (R Z5712 u42 42) u102 102) u106 106),Z1384,Z1384⟩,⟨Z2241,(R Z6843 u28 28),Z2241,Z2241⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7428,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R Z7691 u28 28),(R u1 Z38 1)⟩,⟨(R Z888 u20 20),Z5033,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u1 Z1668 1),(R Z6062 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2518 57),(R Z6996 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3786,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1073,(R (R Z5373 u42 42) u106 106),Z1073,Z1073⟩,⟨Z1845,Z6466,Z1845,Z1845⟩,⟨(R Z2771 u125 125),(R Z7129 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4328 u102 102),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u84 Z1225 84),Z5568,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2053,(R Z6754 u28 28),Z2053,Z2053⟩,⟨(R u121 Z2963 121),(R Z7268 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z705,(R (R Z4584 u42 42) u106 106),Z705,Z705⟩,⟨(R u84 Z1438 84),(R (R Z5755 u42 42) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2310,Z6871,Z2310,Z2310⟩,⟨Z3327,(R Z7491 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R (R Z7744 u28 28) u108 108),(R u65 Z70 65)⟩,⟨Z935,(R Z5224 u102 102),Z935,Z935⟩,⟨Z1724,Z6178,Z1724,Z1724⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7039,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z338 7),Z3833,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1121,Z5434,Z1121,Z1121⟩,⟨Z1897,(R Z6558 u28 28),Z1897,Z1897⟩,⟨Z2848,(R Z7163 u108 108),Z2848,Z2848⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4429 u42 42) u106 106),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u121 Z1276 121),(R (R Z5613 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,Z6778,Z2083,Z2083⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7308,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u71 Z745 71),Z4688,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1553,(R (R Z5774 u42 42) u106 106),Z1553,Z1553⟩,⟨Z2401,Z6894,Z2401,Z2401⟩,⟨Z3378,(R Z7553 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3658,Z7770,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5264 u102 102),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1773,Z6306,Z1773,Z1773⟩,⟨(R u116 Z2649 116),Z7062,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4058,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),Z5476,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1937,Z6713,Z1937,Z1937⟩,⟨Z2874,Z7195,Z2874,Z2874⟩⟩,⟨⟨Z623,Z4502,Z623,Z623⟩,⟨Z1338,(R (R Z5665 u42 42) u106 106),Z1338,Z1338⟩,⟨Z2207,Z6811,Z2207,Z2207⟩,⟨(R u127 Z3242 127),(R Z7349 u108 108),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z794,Z4963,Z794,Z794⟩,⟨(R u127 Z1586 127),Z5817,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2437 127),Z6916,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3445,(R Z7596 u28 28),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3470,Z7612,(R u1 Z6 1)⟩,⟨(R Z805 u76 76),(R (R Z4981 u42 42) u106 106),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u127 Z1592 127),Z5833,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2443 127),Z6921,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3670,(R Z7783 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5271 u42 42) u106 106),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1788,Z6338,Z1788,Z1788⟩,⟨(R u116 Z2693 116),Z7070,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4082 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),Z5492,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),Z6723,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7204,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z631,(R (R (R Z4516 u42 42) u102 102) u106 106),Z631,Z631⟩,⟨(R Z1363 u28 28),(R (R Z5670 u42 42) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2228,Z6823,Z2228,Z2228⟩,⟨(R u127 Z3247 127),Z7367,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3524,Z7654,(R u65 Z27 65)⟩,⟨Z859,(R (R Z5014 u42 42) u106 106),Z859,Z859⟩,⟨Z1642,Z6010,Z1642,Z1642⟩,⟨Z2500,Z6971,Z2500,Z2500⟩⟩,⟨⟨(R u7 Z304 7),Z3754,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1049,Z5304,Z1049,Z1049⟩,⟨Z1819,(R Z6410 u28 28),Z1819,Z1819⟩,⟨(R (R Z2741 u54 54) u61 61),Z7101,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z454 12),Z4248,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u84 Z1209 84),(R (R Z5543 u42 42) u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2022 71),Z6741,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),(R Z7244 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z663,(R (R Z4566 u42 42) u106 106),Z663,Z663⟩,⟨Z1391,(R Z5718 u102 102),Z1391,Z1391⟩,⟨(R u12 Z2251 12),(R Z6852 u108 108),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u126 Z3303 126),(R (R Z7449 u28 28) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,Z7705,(R u1 Z43 1)⟩,⟨Z899,Z5052,Z899,Z899⟩,⟨(R u65 Z1695 65),Z6110,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),(R Z7012 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3821,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,(R (R Z5378 u42 42) u106 106),Z1079,Z1079⟩,⟨(R u116 Z1854 116),(R Z6494 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u126 Z2813 126),Z7139,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z512,Z4348,Z512,Z512⟩,⟨(R u57 Z1239 57),(R (R (R Z5598 u42 42) u102 102) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2064,(R Z6760 u108 108),Z2064,Z2064⟩,⟨Z3018,(R Z7279 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z716 7),Z4606,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5761 u42 42) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6880 u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3339,(R Z7508 u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3632,(R Z7753 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z5233,Z943,Z943⟩,⟨Z1754,Z6206,Z1754,Z1754⟩,⟨Z2613,Z7046,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z343 7),Z3860,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1128 u94 94),(R Z5458 u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1919 u102 102),Z6610,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2853 127),(R Z7178 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u12 Z559 12),Z4443,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1288,Z5626,Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z6786,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3071,Z7321,Z3071,Z3071⟩⟩,⟨⟨Z754,Z4722,Z754,Z754⟩,⟨Z1564,(R (R Z5780 u42 42) u106 106),Z1564,Z1564⟩,⟨(R Z2425 u63 63),Z6900,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3386,Z7577,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3491,(R Z7619 u108 108),(R u1 Z13 1)⟩,⟨(R Z810 u76 76),(R (R Z4992 u42 42) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u127 Z1598 127),Z5958,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2454,Z6934,Z2454,Z2454⟩⟩,⟨⟨Z268,Z3692,(R Z7799 u108 108),Z268⟩,⟨(R u84 Z1013 84),(R (R Z5275 u42 42) u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1796,Z6358,Z1796,Z1796⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7075,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4092,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),(R (R Z5511 u42 42) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),(R Z6727 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2909 116),(R Z7217 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z644,(R Z4546 u102 102),Z644,Z644⟩,⟨Z1372,Z5691,Z1372,Z1372⟩,⟨Z2234,Z6832,Z2234,Z2234⟩,⟨(R u127 Z3257 127),(R Z7384 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3545,Z7667,(R u65 Z31 65)⟩,⟨Z873,(R (R Z5018 u42 42) u106 106),Z873,Z873⟩,⟨(R Z1654 u94 94),Z6030,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2504 u110 110),(R Z6978 u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u7 Z312 7),Z3763,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1056,(R Z5341 u102 102),Z1056,Z1056⟩,⟨Z1825,Z6430,Z1825,Z1825⟩,⟨Z2757,Z7109,Z2757,Z2757⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4276 u42 42) u106 106),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1217,(R (R Z5547 u42 42) u106 106),Z1217,Z1217⟩,⟨Z2033,Z6747,Z2033,Z2033⟩,⟨(R u121 Z2952 121),(R (R Z7253 u28 28) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z680,(R (R Z4572 u42 42) u106 106),Z680,Z680⟩,⟨(R u84 Z1422 84),(R Z5730 u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u12 Z2261 12),Z6862,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3317,(R Z7464 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3594,(R Z7723 u108 108),(R u65 Z63 65)⟩,⟨(R u84 Z904 84),Z5210,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1703 65),(R Z6130 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z7022,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3825,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5384,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u116 Z1863 116),(R Z6518 u108 108),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2826,Z7152,Z2826,Z2826⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4384 u42 42) u106 106),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u57 Z1250 57),(R Z5603 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2076,Z6766,Z2076,Z2076⟩,⟨(R u57 Z3032 57),Z7293,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4625,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1487,(R (R Z5765 u42 42) u106 106),Z1487,Z1487⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6887,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3353,(R (R Z7527 u28 28) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3642,(R Z7758 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),(R (R Z5248 u42 42) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1762 u106 106),Z6230,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2637 u52 52),Z7054,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z363 71),Z3864,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R (R Z5467 u42 42) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1923,(R Z6638 u108 108),Z1923,Z1923⟩,⟨(R u127 Z2859 127),Z7185,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z4476 u42 42) u106 106),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5641,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2128 121),Z6798,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7332,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z4927 u42 42) u106 106),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1579 u63 63),(R (R Z5786 u42 42) u106 106),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2429,Z6905,Z2429,Z2429⟩,⟨Z3417,(R Z7588 u28 28),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,Z7637,(R u1 Z18 1)⟩,⟨(R u1 Z819 1),(R Z5003 u102 102),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5978,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2465 46),Z6950,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨Z272,Z3706,(R Z7814 u108 108),Z272⟩,⟨(R u84 Z1017 84),Z5282,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1805,Z6374,Z1805,Z1805⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7081,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4114,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1191,Z5529,Z1191,Z1191⟩,⟨(R u71 Z2007 71),Z6732,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2920,Z7227,Z2920,Z2920⟩⟩,⟨⟨Z651,(R (R Z4555 u42 42) u106 106),Z651,Z651⟩,⟨Z1377,(R (R (R Z5709 u42 42) u102 102) u106 106),Z1377,Z1377⟩,⟨(R Z2238 u108 108),(R Z6840 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7413 u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3550,Z7675,Z35⟩,⟨(R Z885 u20 20),Z5027,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1659,Z6050,Z1659,Z1659⟩,⟨(R u57 Z2512 57),(R Z6993 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3782,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1067,(R (R Z5353 u42 42) u106 106),Z1067,Z1067⟩,⟨Z1833,Z6450,Z1833,Z1833⟩,⟨(R Z2767 u125 125),Z7119,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z491 u106 106),Z4306,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1222,Z5560,Z1222,Z1222⟩,⟨Z2044,Z6751,Z2044,Z2044⟩,⟨(R u121 Z2957 121),Z7262,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4579 u42 42) u106 106),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u84 Z1431 84),(R Z5750 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 Z2300 46),Z6868,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3323,(R Z7475 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3611,(R Z7741 u28 28),(R u65 Z67 65)⟩,⟨Z915,Z5218,Z915,Z915⟩,⟨Z1713,Z6158,Z1713,Z1713⟩,⟨Z2560,Z7030,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z335 7),Z3829,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1112,(R (R Z5421 u42 42) u106 106),Z1112,Z1112⟩,⟨Z1893,(R Z6546 u28 28),Z1893,Z1893⟩,⟨Z2832,(R Z7159 u108 108),Z2832,Z2832⟩⟩,⟨⟨Z545,Z4402,Z545,Z545⟩,⟨(R u121 Z1270 121),(R (R Z5610 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2080 u102 102),Z6773,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z3047 121),Z7301,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4642,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5770 u42 42) u106 106),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6891 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3373,(R Z7542 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3649,(R (R Z7765 u28 28) u108 108),(R u84 Z186 84)⟩,⟨(R u84 Z998 84),(R Z5259 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1766,Z6294,Z1766,Z1766⟩,⟨(R u116 Z2645 116),(R Z7058 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z367 71),Z3881,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),(R (R Z5471 u42 42) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z1929 46),(R Z6690 u108 108),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u127 Z2866 127),Z7191,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z615,Z4490,Z615,Z615⟩,⟨Z1328,(R Z5661 u102 102),Z1328,Z1328⟩,⟨Z2196,Z6807,Z2196,Z2196⟩,⟨(R u126 Z3201 126),Z7338,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z782,(R (R Z4942 u42 42) u106 106),Z782,Z782⟩,⟨(R u127 Z1583 127),Z5798,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 Z2433 127),Z6911,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3437,(R Z7592 u28 28),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R Z7647 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R Z5009 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5994,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2479 u64 64),(R Z6961 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R Z295 u102 102),Z3746,(R Z7827 u108 108),(R Z295 u102 102)⟩,⟨Z1041,Z5296,Z1041,Z1041⟩,⟨Z1815,Z6390,Z1815,Z1815⟩,⟨(R u116 Z2713 116),Z7090,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z440,(R (R Z4216 u42 42) u106 106),Z440,Z440⟩,⟨Z1202,(R Z5535 u102 102),Z1202,Z1202⟩,⟨(R u71 Z2016 71),Z6736,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2928,(R Z7234 u108 108),Z2928,Z2928⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4561 u42 42) u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1386,(R (R (R Z5713 u42 42) u102 102) u106 106),Z1386,Z1386⟩,⟨Z2247,(R (R Z6844 u28 28) u108 108),Z2247,Z2247⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7430 u108 108),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,(R Z7692 u28 28),(R u1 Z39 1)⟩,⟨(R Z890 u20 20),Z5036,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u1 Z1672 1),Z6066,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),(R (R Z6997 u28 28) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3789,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1074,(R (R Z5374 u42 42) u106 106),Z1074,Z1074⟩,⟨(R u116 Z1847 116),Z6470,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 Z2800 126),(R Z7131 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4329 u42 42) u106 106),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u84 Z1226 84),Z5569,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2054,Z6755,Z2054,Z2054⟩,⟨(R (R u121 Z2964 121) u125 125),Z7272,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z707 7),Z4590,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1443 u76 76),(R (R Z5756 u42 42) u106 106),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2332,Z6873,Z2332,Z2332⟩,⟨Z3328,Z7495,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,(R Z7748 u28 28),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),(R (R Z5225 u42 42) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1728,Z6182,Z1728,Z1728⟩,⟨(R u116 Z2589 116),Z7040,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z339 7),Z3835,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1123 u94 94),Z5441,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1908,(R Z6566 u28 28),Z1908,Z1908⟩,⟨(R Z2849 u63 63),(R Z7169 u108 108),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4430 u42 42) u106 106),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u121 Z1277 121),(R (R Z5614 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),Z6779,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7309,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z746 71),Z4694,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1554,(R (R Z5775 u42 42) u106 106),Z1554,Z1554⟩,⟨Z2403,Z6895,Z2403,Z2403⟩,⟨Z3380,(R Z7557 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3661,(R Z7772 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5266 u102 102),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1776,(R Z6310 u28 28),Z1776,Z1776⟩,⟨Z2651,(R Z7064 u108 108),Z2651,Z2651⟩⟩,⟨⟨Z386,Z4060,Z386,Z386⟩,⟨(R u71 Z1158 71),Z5482,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u46 Z1939 46),Z6714,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2878,Z7196,Z2878,Z2878⟩⟩,⟨⟨Z624,Z4506,Z624,Z624⟩,⟨(R Z1339 u94 94),(R (R Z5666 u42 42) u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2212,Z6812,Z2212,Z2212⟩,⟨(R u127 Z3243 127),Z7352,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z798,Z4966,Z798,Z798⟩,⟨(R u127 Z1588 127),Z5819,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2438,Z6917,Z2438,Z2438⟩,⟨Z3446,Z7599,Z3446,Z3446⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35254 ok35254)
