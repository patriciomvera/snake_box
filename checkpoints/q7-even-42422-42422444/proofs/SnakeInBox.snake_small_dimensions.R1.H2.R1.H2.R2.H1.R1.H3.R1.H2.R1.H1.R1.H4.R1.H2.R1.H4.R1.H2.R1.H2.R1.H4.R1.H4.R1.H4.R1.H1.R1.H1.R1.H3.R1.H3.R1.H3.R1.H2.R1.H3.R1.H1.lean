import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s42769 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105537) (lf 909809593470238742) (lf 57349)) (node (lf 103914654638229) (lf 13422878796) (lf 103914654638229) (lf 103914654638229)) (node (lf 101717107957927) (lf 9150611975841031946284) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376087627) (lf 9150621008329054142554) (lf 6376087627) (lf 6376087627))) (node (node (lf 1188963496839159814) (lf 3195179) (lf 1071978769453793374) (lf 1188963496839159814)) (node (lf 15235063971) (lf 1144039658134208523) (lf 15235063971) (lf 15235063971)) (node (lf 69823350956087) (lf 1026930678417883190) (lf 69823350956087) (lf 69823350956087)) (node (lf 8634112179769926238370) (lf 1103473178237517846) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 5436219409) (lf 3342687) (lf 5436219409) (lf 5436219409)) (node (lf 90068884478223274941366282) (lf 9150611964845915668504) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 11953940565911115702276) (lf 1144019866924777536) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1957999) (lf 828739306377019400) (lf 1957999) (lf 1957999))) (node (node (lf 118209782210711) (lf 109961632866332) (lf 118209782210711) (lf 118209782210711)) (node (lf 62126769446929) (lf 8412679153700431380508) (lf 62126769446929) (lf 62126769446929)) (node (lf 7449731143) (lf 1117010363385823308) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 7453250294686092181516) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1335429) (lf 3227913) (lf 8781397864592202580000) (lf 1335429)) (node (lf 6375596055) (lf 9328820300) (lf 6375596055) (lf 6375596055)) (node (lf 9076626847213796245654) (lf 8412580087702768582708) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 745501) (lf 9150666053121420951658) (lf 745501) (lf 745501))) (node (node (lf 1663115) (lf 3391797) (lf 1663115) (lf 1663115)) (node (lf 11611185315) (lf 774702703892070424) (lf 11611185315) (lf 11611185315)) (node (lf 12819292319) (lf 1026920777310175286) (lf 12819292319) (lf 12819292319)) (node (lf 6912794663) (lf 1103492970118201376) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403094675) (lf 3162479) (lf 10403094675) (lf 10403094675)) (node (lf 1351106279510458404) (lf 810733699934355484) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 127007486189767) (lf 126457259802700) (lf 127007486189767) (lf 127007486189767)) (node (lf 110621361574202983892762670) (lf 6125039683181291503624) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 84122774184073) (lf 819749693805658123) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030833297) (lf 810742496027377708) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107603027) (lf 1144040757645852748) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 6493974571253223391252) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 2483101701) (lf 3227925) (lf 828759099599880230) (lf 2483101701)) (node (lf 87045020344130017658339344) (lf 119856096297044) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12416622745) (lf 1080962874132234292) (lf 12416622745) (lf 12416622745)) (node (lf 17114587355) (lf 1103490769484300296) (lf 17114587355) (lf 17114587355))) (node (node (lf 647185) (lf 3522881) (lf 647185) (lf 647185)) (node (lf 1368103) (lf 864774696976515096) (lf 1368103) (lf 1368103)) (node (lf 106115691323553) (lf 8486529194683838267446) (lf 106115691323553) (lf 106115691323553)) (node (lf 7584145509) (lf 134701315129382) (lf 7584145509) (lf 7584145509))) (node (node (lf 46732801155093) (lf 3449251) (lf 46732801155093) (lf 46732801155093)) (node (lf 8707709976289488486564) (lf 900825489059872796) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 58829979623499) (lf 1026940575230492762) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203773452463) (lf 999900281473581064) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12416458905) (lf 98965375254580) (lf 12416458905) (lf 12416458905)) (node (lf 1499315) (lf 109962706124844) (lf 1499315) (lf 1499315)) (node (lf 52232641372183) (lf 1117012562409111636) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105589) (lf 101165002522644) (lf 2105589) (lf 2105589)))) (node (node (node (lf 13221666949) (lf 3326235) (lf 999900283755282474) (lf 13221666949)) (node (lf 10805813393) (lf 1026938371845161046) (lf 10805813393) (lf 10805813393)) (node (lf 104466222497946) (lf 9371927873127721943092) (lf 104466222497946) (lf 104466222497946)) (node (lf 2105505) (lf 1103464382010146836) (lf 2105505) (lf 2105505))) (node (node (lf 1433735) (lf 3178833) (lf 1433735) (lf 1433735)) (node (lf 11208532105) (lf 1080947480969445400) (lf 11208532105) (lf 11208532105)) (node (lf 13356277955) (lf 1053952276853243968) (lf 13356277955) (lf 13356277955)) (node (lf 131407411962059) (lf 134703731900490) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1237015) (lf 702645113813434392) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 963856087936237596) (lf 11879702699) (lf 11879702699)) (node (lf 44535388921869) (lf 1117024662405972080) (lf 44535388921869) (lf 44535388921869)) (node (lf 1153054011731837104) (lf 8191020978444014092300) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14698111123) (lf 100061195714571) (lf 14698111123) (lf 14698111123)) (node (lf 101716973625493) (lf 1144008871808434220) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068487) (lf 8412697199984778100822) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310257855) (lf 7305658333195195957270) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 548869) (lf 3252619) (lf 828752501724708890) (lf 548869)) (node (lf 846764701413228684) (lf 13422911572) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 101717107859607) (lf 9150666019036560490540) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287405265141786) (lf 9372026973210245202010) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 110511187435657) (lf 3391789) (lf 8781650087062056714310) (lf 110511187435657)) (node (lf 12013887651) (lf 7084252369413516525592) (lf 12013887651) (lf 12013887651)) (node (lf 96114251527134608588390430) (lf 1144024268729729078) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1603336999258325028) (lf 1103490770423824406) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10805715081) (lf 3457381) (lf 10805715081) (lf 10805715081)) (node (lf 129204227498147) (lf 8855491081263790243864) (lf 129204227498147) (lf 129204227498147)) (node (lf 109964384813188) (lf 8855419045659984740416) (lf 109964384813188) (lf 109964384813188)) (node (lf 69826572574823) (lf 828743704423596040) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7896026205551489900678) (lf 85770967351324) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11216124835161333661712) (lf 8486529180390187106332) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16040714443) (lf 1053962166686400588) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 909828289194442764) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1335431) (lf 3178765) (lf 891813892027105312) (lf 1335431)) (node (lf 12819112095) (lf 119852807847947) (lf 12819112095) (lf 12819112095)) (node (lf 12416639157) (lf 963880283500363828) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 1103458883646619656) (lf 1826911) (lf 1826911))) (node (node (lf 81000833945388945089052676) (lf 3359031) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125906229436579) (lf 900818891721572376) (lf 125906229436579) (lf 125906229436579)) (node (lf 140200551833775) (lf 1116992771199762486) (lf 140200551833775) (lf 140200551833775)) (node (lf 131407143526567) (lf 1103475378200330276) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 12013723795) (lf 3342703) (lf 12013723795) (lf 12013723795)) (node (lf 97318390292645) (lf 8855247889082935050268) (lf 97318390292645) (lf 97318390292645)) (node (lf 127008023109831) (lf 139651399532620) (lf 127008023109831) (lf 127008023109831)) (node (lf 132507192090799) (lf 6493992579054663139336) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 101715631349911) (lf 94567328743468) (lf 101715631349911) (lf 101715631349911)) (node (lf 132504104607889) (lf 9371756731943835041836) (lf 132504104607889) (lf 132504104607889)) (node (lf 5839151123) (lf 1144046255204073548) (lf 5839151123) (lf 5839151123)) (node (lf 16712130775) (lf 6493992585651732906004) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 4630618117) (lf 3227927) (lf 909828290939273254) (lf 4630618117)) (node (lf 10625612834976808763408) (lf 125353654517844) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 16711688377) (lf 1026919677798547508) (lf 16711688377) (lf 16711688377)) (node (lf 14967038111) (lf 1103512759717183496) (lf 14967038111) (lf 14967038111))) (node (node (lf 647199) (lf 3227973) (lf 647199) (lf 647199)) (node (lf 10847144912192639614982) (lf 109961363947544) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197630113) (lf 8855473083357955145782) (lf 141300197630113) (lf 141300197630113)) (node (lf 197919610028132) (lf 134701583564842) (lf 197919610028132) (lf 197919610028132))) (node (node (lf 99516071190675) (lf 3187075) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707709976289488437388) (lf 8412580074508629049372) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 99740291233317385788735498) (lf 1035953272043389028) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9372026984762365821102) (lf 5682263784414951669772) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10404098780955983101962) (lf 981883683873701940) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1466515) (lf 1026930677746794540) (lf 1466515) (lf 1466515)) (node (lf 14967038163) (lf 1080989262411497556) (lf 14967038163) (lf 14967038163)) (node (lf 2007229) (lf 6125012669280108625942) (lf 2007229) (lf 2007229)))) (node (node (node (lf 188423) (lf 3277089) (lf 1071957878195994672) (lf 188423)) (node (lf 12953329817) (lf 1117010364392734806) (lf 12953329817) (lf 12953329817)) (node (lf 1548469) (lf 9371972909123995729972) (lf 1548469) (lf 1548469)) (node (lf 7181475939) (lf 1103475377126588436) (lf 7181475939) (lf 7181475939))) (node (node (lf 1695919) (lf 3293521) (lf 1695919) (lf 1695919)) (node (lf 12416589989) (lf 1035911484024717336) (lf 12416589989) (lf 12416589989)) (node (lf 13624729795) (lf 105558754033728) (lf 13624729795) (lf 13624729795)) (node (lf 1071986469458690250) (lf 134702925742142) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 47832447000599) (lf 83571944030232) (lf 47832447000599) (lf 47832447000599)) (node (lf 11745452199) (lf 1053928081825824796) (lf 11745452199) (lf 11745452199)) (node (lf 44535388872717) (lf 119852807913548) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 6493929530858903093260) (lf 974947) (lf 974947))) (node (node (lf 18143888236557) (lf 1026920777309929483) (lf 18143888236557) (lf 18143888236557)) (node (lf 9002857884217955877012) (lf 1053936877918912556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 8855464093750886432854) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153061708849987774) (lf 855785094336987158) (lf 1153061708849987774) (lf 1153061708849987774))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 882806692369694746) (lf 548875)) (node (lf 2214846491) (lf 119860190339162) (lf 2214846491) (lf 2214846491)) (node (lf 105015642841239) (lf 819754093328646196) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 9150639028225121796196) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1138699) (lf 3178801) (lf 1138699) (lf 1138699)) (node (lf 29140078338083) (lf 7895909108658213191704) (lf 29140078338083) (lf 29140078338083)) (node (lf 12953575583) (lf 1026920777310109750) (lf 12953575583) (lf 12953575583)) (node (lf 1099008066820260004) (lf 1103478676064174106) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1204243) (lf 3228009) (lf 1204243) (lf 1204243)) (node (lf 15772016811) (lf 9372062965723380514840) (lf 15772016811) (lf 15772016811)) (node (lf 1630279) (lf 9150611986836148224064) (lf 1630279) (lf 1630279)) (node (lf 61030076833839) (lf 6124994647185017716744) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 13745439023113) (lf 1026906483658555399) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953460911) (lf 9371972895929856196636) (lf 12953460911) (lf 12953460911)) (node (lf 1071978770998051014) (lf 1035953265466703948) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8523817079) (lf 6124994653782087483412) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597579) (lf 3326221) (lf 1071957877122252832) (lf 1597579)) (node (lf 14966579355) (lf 126450682920971) (lf 14966579355) (lf 14966579355)) (node (lf 106115288719513) (lf 1117002670831239220) (lf 106115288719513) (lf 106115288719513)) (node (lf 69825364418639) (lf 1103469878763061256) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 95118293049477) (lf 3277119) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148056197) (lf 8486313005409049673752) (lf 12148056197) (lf 12148056197)) (node (lf 35738356162593) (lf 9150548930943806783542) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143297191) (lf 1103490771363348516) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7748434236364146507923) (lf 3391859) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 130303739125925) (lf 900819991501651996) (lf 130303739125925) (lf 130303739125925)) (node (lf 8486466157489772093574) (lf 126457259802708) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 140203907735759) (lf 7453232278088559411208) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12416393367) (lf 1026915279751708683) (lf 12416393367) (lf 12416393367)) (node (lf 3557187619) (lf 8043600165833586163756) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 1035945568885194836) (lf 14698569923) (lf 14698569923)) (node (lf 17114783927) (lf 8191102047635353419796) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 9463472261) (lf 3408153) (lf 7453376409769309945894) (lf 9463472261)) (node (lf 10805829789) (lf 131950455947348) (lf 10805829789) (lf 10805829789)) (node (lf 12685041819) (lf 1116991671688134708) (lf 12685041819) (lf 12685041819)) (node (lf 140202699612375) (lf 1103472078054785036) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1187975) (lf 3227975) (lf 1187975) (lf 1187975)) (node (lf 12282355879) (lf 1035937875659374616) (lf 12282355879) (lf 12282355879)) (node (lf 9445602264933595480224) (lf 9372026953419035902006) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1630363545429098570) (lf 1103490772168654896) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 99516071190661) (lf 3383707) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228259887) (lf 109961632448540) (lf 4228259887) (lf 4228259887)) (node (lf 129207314768067) (lf 1144039663100477540) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584211025) (lf 6272559594774731063308) (lf 7584211025) (lf 7584211025))) (node (node (lf 10671595675) (lf 1080962874132037643) (lf 10671595675) (lf 10671595675)) (node (lf 169328347856916) (lf 94563637755948) (lf 169328347856916) (lf 169328347856916)) (node (lf 16577716439) (lf 1080990361923141716) (lf 16577716439) (lf 16577716439)) (node (lf 69826438225983) (lf 828750302432985110) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1237127) (lf 3227941) (lf 909834889216999492) (lf 1237127)) (node (lf 2617548835) (lf 1026940571136852058) (lf 2617548835) (lf 2617548835)) (node (lf 12953559213) (lf 8855491096656953032756) (lf 12953559213) (lf 12953559213)) (node (lf 15772459235) (lf 1103489670777962516) (lf 15772459235) (lf 15772459235))) (node (node (lf 2214731789) (lf 3359063) (lf 2214731789) (lf 2214731789)) (node (lf 828759099600830600) (lf 8412679151501408124952) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15235375299) (lf 1035933474257207360) (lf 15235375299) (lf 15235375299)) (node (lf 1071985919098699946) (lf 1103512763877933126) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 84023517546408279848181766) (lf 1026904286984699928) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16040452263) (lf 963856087936303132) (lf 16040452263) (lf 16040452263)) (node (lf 5436465227) (lf 131948912214092) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 675616915288408076) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214830101) (lf 1144014369970962486) (lf 2214830101) (lf 2214830101)) (node (lf 34638307581975) (lf 8043744281021662281772) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430052505) (lf 9150666042126304673878) (lf 14430052505) (lf 14430052505)) (node (lf 17249067249) (lf 101165136740374) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 7305658338692754096160) (lf 77978150488493595035746308)) (node (lf 2080595991) (lf 136352864723064) (lf 2080595991) (lf 2080595991)) (node (lf 135801968320663) (lf 8855256909476329340980) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410617757850) (lf 9150639029324633423974) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 614411) (lf 3309873) (lf 614411) (lf 614411)) (node (lf 55528894275589) (lf 8855139800492854706200) (lf 55528894275589) (lf 55528894275589)) (node (lf 140200686117047) (lf 1116992771199696950) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892455) (lf 1103478676466827296) (lf 1892455) (lf 1892455))) (node (node (lf 5570207763) (lf 3391851) (lf 5570207763) (lf 5570207763)) (node (lf 26941055131685) (lf 8412490002516081475612) (lf 26941055131685) (lf 26941055131685)) (node (lf 12027736550504854511622) (lf 13422461004) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 69826438291503) (lf 7010438362724686807048) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1261021641035644936) (lf 1116978478555529244) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11879686289) (lf 9150638988642703196188) (lf 11879686289) (lf 11879686289)) (node (lf 1513271052884099088) (lf 1144039658134208588) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8523800679) (lf 7305586274501646270484) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 7158066364012550996100) (lf 3260687) (lf 909828290805055524) (lf 7158066364012550996100)) (node (lf 1318945) (lf 139647037456460) (lf 1318945) (lf 1318945)) (node (lf 136901614297241) (lf 981883680853688372) (lf 136901614297241) (lf 136901614297241)) (node (lf 12913288357382309134366) (lf 1103478674856214536) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 774704907479523466) (lf 3375425) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 125906229502117) (lf 819738700165857304) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926222913568) (lf 8634058111277509328950) (lf 175926222913568) (lf 175926222913568)) (node (lf 1071983720075411622) (lf 134702523793446) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 29139004497941) (lf 3252619) (lf 29139004497941) (lf 29139004497941)) (node (lf 130304007577741) (lf 8633895967397272535068) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512009) (lf 139651399532628) (lf 13490512009) (lf 13490512009)) (node (lf 131407411994799) (lf 855785093397463048) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10268876937) (lf 819754097288069172) (lf 10268876937) (lf 10268876937)) (node (lf 12282405043) (lf 864785691555921964) (lf 12282405043) (lf 12282405043)) (node (lf 5704933397) (lf 1026940568519524436) (lf 5704933397) (lf 5704933397)) (node (lf 9372063017957162926262) (lf 855785094202769428) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 10000375941) (lf 3195163) (lf 8781559997477323096102) (lf 10000375941)) (node (lf 88521223381137) (lf 139647037456468) (lf 88521223381137) (lf 88521223381137)) (node (lf 12819194011) (lf 8412697181293080428596) (lf 12819194011) (lf 12819194011)) (node (lf 9371950412022486253726) (lf 134702523580428) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1302667) (lf 3162443) (lf 1302667) (lf 1302667)) (node (lf 127005875364007) (lf 83568521478168) (lf 127005875364007) (lf 127005875364007)) (node (lf 4765294659) (lf 963880284305670208) (lf 4765294659) (lf 4765294659)) (node (lf 131407546245347) (lf 1103512762401538096) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 810733705035423890) (lf 3506559) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7449468971) (lf 1080973872201596956) (lf 7449468971) (lf 7449468971)) (node (lf 1053962173196812426) (lf 1144040762612105318) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657386792661942320) (lf 7231790286609372577804) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14698127515) (lf 109963377696822) (lf 14698127515) (lf 14698127515)) (node (lf 101716973740181) (lf 1035922479140929580) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577650839) (lf 1117021358502264916) (lf 16577650839) (lf 16577650839)) (node (lf 14093884494345342271550) (lf 6272631657866327261206) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 9739988966106397196292) (lf 3260711) (lf 111063023091786) (lf 9739988966106397196292)) (node (lf 6644097059) (lf 1144034161180262490) (lf 6644097059) (lf 6644097059)) (node (lf 12684992669) (lf 864791189650931766) (lf 12684992669) (lf 12684992669)) (node (lf 15504007363) (lf 1103512760522489876) (lf 15504007363) (lf 15504007363))) (node (node (lf 3288473609) (lf 3162463) (lf 3288473609) (lf 3288473609)) (node (lf 101166882275464) (lf 9150566928849641881624) (lf 101166882275464) (lf 101166882275464)) (node (lf 46734412128261) (lf 1035933474257272896) (lf 46734412128261) (lf 46734412128261)) (node (lf 16175177957) (lf 6051162634893771505672) (lf 16175177957) (lf 16175177957))) (node (node (lf 118208171548823) (lf 1143997877296545816) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737416622125) (lf 1053928081825890332) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302214727) (lf 1026938369496236108) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 828753600296828940) (lf 2007219) (lf 2007219))) (node (node (lf 88521223397517) (lf 105562176651328) (lf 88521223397517) (lf 88521223397517)) (node (lf 11437512784544503578646) (lf 8855419034664868462636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2039961) (lf 8855464095949909688410) (lf 2039961) (lf 2039961)) (node (lf 2105593) (lf 7453367393773962166294) (lf 2105593) (lf 2105593)))))) (node (node (node (node (node (lf 90117) (lf 3162371) (lf 6125039693076896153626) (lf 90117)) (node (lf 103914654638221) (lf 13422395403) (lf 103914654638221) (lf 103914654638221)) (node (lf 101717107957911) (lf 9150620983040286703660) (lf 101717107957911) (lf 101717107957911)) (node (lf 6107521051) (lf 8855491117547673960538) (lf 6107521051) (lf 6107521051))) (node (node (lf 10268778629) (lf 3244331) (lf 8781560015069509140550) (lf 10268778629)) (node (lf 11476983971) (lf 1144040758250029158) (lf 11476983971) (lf 11476983971)) (node (lf 69823350956079) (lf 1035937877672640566) (lf 69823350956079) (lf 69823350956079)) (node (lf 1876069) (lf 1103478675795738646) (lf 1876069) (lf 1876069))) (node (node (lf 9731940489) (lf 3514795) (lf 9731940489) (lf 9731940489)) (node (lf 10994736874783047434250) (lf 9371972893730832941080) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 125907571876035) (lf 9371909865326282195008) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129856929895) (lf 5903624711100845686792) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 6715326495144419672198) (lf 85770967285788) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11215908654132681342992) (lf 8855401011470265925660) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449862223) (lf 1144031961552699468) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 828759097855049740) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1597573) (lf 3260681) (lf 792721500716531744) (lf 1597573)) (node (lf 6375858207) (lf 117656804573260) (lf 6375858207) (lf 6375858207)) (node (lf 9076653869361651826838) (lf 8486367063997741006900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 696397) (lf 9372026982006338224234) (lf 696397) (lf 696397))) (node (node (lf 1155085) (lf 3424565) (lf 1155085) (lf 1155085)) (node (lf 12148056227) (lf 8412490000317058220056) (lf 12148056227) (lf 12148056227)) (node (lf 17114325175) (lf 1035927976699134006) (lf 17114325175) (lf 17114325175)) (node (lf 61029808365639) (lf 134700912476192) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 12013707411) (lf 3244399) (lf 12013707411) (lf 12013707411)) (node (lf 1351106279510458380) (lf 810733700471226396) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 127008023060679) (lf 128656283091020) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507192090855) (lf 6493974564656153624584) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 101715094462613) (lf 94563100622855) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953460881) (lf 810742496564248620) (lf 12953460881) (lf 12953460881)) (node (lf 5704933443) (lf 1080992560946430028) (lf 5704933443) (lf 5704933443)) (node (lf 7986667575) (lf 828750302298767380) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 855785095410728998) (lf 4630585349)) (node (lf 10625473221738958618640) (lf 125351037140999) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 16711622837) (lf 1116991671688069172) (lf 16711622837) (lf 16711622837)) (node (lf 14967070879) (lf 1103492968507588616) (lf 14967070879) (lf 14967070879))) (node (node (lf 385035) (lf 3547567) (lf 385035) (lf 385035)) (node (lf 56628540203047) (lf 8412580072309605793816) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197744801) (lf 8855464076158700388406) (lf 141300197744801) (lf 141300197744801)) (node (lf 8121016421) (lf 1103503965637296166) (lf 8121016421) (lf 8121016421))) (node (node (lf 46732801187861) (lf 3473785) (lf 46732801187861) (lf 46732801187861)) (node (lf 8707655931444491223180) (lf 864776895462899740) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 99739700883462732043010058) (lf 1035947774485250138) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9372026984762366017742) (lf 1071957875511640072) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12416393353) (lf 98965106884660) (lf 12416393353) (lf 12416393353)) (node (lf 12282388643) (lf 109962706190380) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856248672326) (lf 1144034160575987796) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105581) (lf 999900282278887444) (lf 2105581) (lf 2105581)))) (node (node (node (lf 13221798021) (lf 3178785) (lf 1071957877793341482) (lf 13221798021)) (node (lf 12953329821) (lf 1026938369496236043) (lf 12953329821) (lf 12953329821)) (node (lf 103366039781530) (lf 8486529193584326639668) (lf 103366039781530) (lf 103366039781530)) (node (lf 17181687968) (lf 1103469879568367636) (lf 17181687968) (lf 17181687968))) (node (node (lf 1695879) (lf 3211601) (lf 1695879) (lf 1695879)) (node (lf 12416589991) (lf 1116976278525280280) (lf 12416589991) (lf 12416589991)) (node (lf 13624713411) (lf 1080973874617516096) (lf 13624713411) (lf 13624713411)) (node (lf 131407411962027) (lf 16443179088) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 47830433718291) (lf 810731504870522904) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702695) (lf 981870486714155036) (lf 11879702695) (lf 11879702695)) (node (lf 5167996997) (lf 1144046260170244208) (lf 5167996997) (lf 5167996997)) (node (lf 1153054011731837104) (lf 8781316788803793485836) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 8043492070650799079562) (lf 963870384875814966) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9002857885867424759972) (lf 981879282807242796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 8486484176279750525014) (lf 122609976533143) (lf 122609976533143)) (node (lf 140203773386943) (lf 747680006884605974) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 548871) (lf 3260675) (lf 828753601236353050) (lf 548871)) (node (lf 846763051944411276) (lf 117661166649351) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 135802102669479) (lf 9372026947921477763116) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066955) (lf 8855473108646722584676) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 13490069641) (lf 3440941) (lf 13490069641) (lf 13490069641)) (node (lf 15235113123) (lf 900805697581842456) (lf 15235113123) (lf 15235113123)) (node (lf 11732696719070564040734) (lf 100061195894838) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 125909316706469) (lf 134700241387542) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11879456905) (lf 3539301) (lf 11879456905) (lf 11879456905)) (node (lf 15772000427) (lf 9150638986443679940632) (lf 15772000427) (lf 15772000427)) (node (lf 1026930679425286276) (lf 8486529200181396406336) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856897071) (lf 7305577260705321746440) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7896026205551422750854) (lf 85767544340491) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11879702701) (lf 8634103132980131954716) (lf 11879702701) (lf 11879702701)) (node (lf 14966972615) (lf 1080983764853276748) (lf 14966972615) (lf 14966972615)) (node (lf 2007269) (lf 101164465651724) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1597575) (lf 3195149) (lf 909828290536620064) (lf 1597575)) (node (lf 14966595743) (lf 119856096297036) (lf 14966595743) (lf 14966595743)) (node (lf 101717107974297) (lf 1026930678283665460) (lf 101717107974297) (lf 101717107974297)) (node (lf 52232909938767) (lf 1103463281693196296) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 81000834017446539126980612) (lf 3408183) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148121765) (lf 810731500911099928) (lf 12148121765) (lf 12148121765)) (node (lf 140200551833759) (lf 1144014369366638646) (lf 140200551833759) (lf 140200551833759)) (node (lf 127008828350631) (lf 1103478676735262756) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14161207443) (lf 3457393) (lf 14161207443) (lf 14161207443)) (node (lf 97318390292621) (lf 9150395794262824747036) (lf 97318390292621) (lf 97318390292621)) (node (lf 7896134315035445444742) (lf 117661166649428) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140203907735783) (lf 828753600028393480) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10805780631) (lf 94563637493771) (lf 10805780631) (lf 10805780631)) (node (lf 8855301943827497320592) (lf 900819992575393836) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698602707) (lf 1144050653250650188) (lf 14698602707) (lf 14698602707)) (node (lf 16712130743) (lf 828752501322055700) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 2483200005) (lf 3277079) (lf 101166210482214) (lf 2483200005)) (node (lf 10625612834976674545680) (lf 126452897726548) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 16711622809) (lf 1035926877187506228) (lf 16711622809) (lf 16711622809)) (node (lf 17114587343) (lf 1103463281961631756) (lf 17114587343) (lf 17114587343))) (node (node (lf 647215) (lf 3342661) (lf 647215) (lf 647215)) (node (lf 10847144912193109417990) (lf 109961364013080) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7121298999747529801888) (lf 9150620988537844842550) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 197920146980966) (lf 134702523875376) (lf 197920146980966) (lf 197920146980966))) (node (node (lf 99516339626131) (lf 3219847) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 8855301932278463594524) (lf 1433647) (lf 1433647)) (node (lf 120410416439491) (lf 1053967670552903780) (lf 120410416439491) (lf 120410416439491)) (node (lf 9372026984762097385646) (lf 5903624713299868942348) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 85232590831888008332066826) (lf 981883680853491723) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1482805) (lf 1080973873275338796) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 1117018059967332436) (lf 14430134471) (lf 14430134471)) (node (lf 1941693) (lf 828747003898052630) (lf 1941693) (lf 1941693)))) (node (node (node (lf 319495) (lf 3326241) (lf 891817192172601406) (lf 319495)) (node (lf 12953329809) (lf 1144031962157006934) (lf 12953329809) (lf 12953329809)) (node (lf 1548461) (lf 8855473082258443518004) (lf 1548461) (lf 1548461)) (node (lf 7181492323) (lf 1103478675661520916) (lf 7181492323) (lf 7181492323))) (node (node (lf 7600842271574581133446) (lf 3342673) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879620745) (lf 1080947480969510936) (lf 11879620745) (lf 11879620745)) (node (lf 14161600707) (lf 963875879145537600) (lf 14161600707) (lf 14161600707)) (node (lf 1071986469458690218) (lf 1103490773510832196) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 47832447049751) (lf 83571944095768) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226795) (lf 1080949679992700956) (lf 12819226795) (lf 12819226795)) (node (lf 5436448781) (lf 125351037141068) (lf 5436448781) (lf 5436448781)) (node (lf 974899) (lf 828744804203675660) (lf 974899) (lf 974899))) (node (node (lf 2214830107) (lf 1035927978913873974) (lf 2214830107) (lf 2214830107)) (node (lf 9002857885867424645268) (lf 1080958476085788716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761481) (lf 9371972927815693402198) (lf 1761481) (lf 1761481)) (node (lf 1153061708313116862) (lf 882806692101259286) (lf 1153061708313116862) (lf 1153061708313116862))))) (node (node (node (node (lf 286739) (lf 3449251) (lf 6125057710773940551712) (lf 286739)) (node (lf 2214846487) (lf 125357748445284) (lf 2214846487) (lf 2214846487)) (node (lf 105015642742935) (lf 819754093865517108) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489244874) (lf 9150666049822886068324) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 106507) (lf 3211569) (lf 106507) (lf 106507)) (node (lf 55528894275619) (lf 8412417942723020161048) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114341567) (lf 1035927976699068470) (lf 17114341567) (lf 17114341567)) (node (lf 1099004218327990436) (lf 134702523695130) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1543675923) (lf 3309929) (lf 1543675923) (lf 1543675923)) (node (lf 15771984035) (lf 900814493943431196) (lf 15771984035) (lf 15771984035)) (node (lf 56630687883331) (lf 9371972915721065496640) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826438324303) (lf 6272568599774962565128) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 18143619768329) (lf 1026906483658555403) (lf 18143619768329) (lf 18143619768329)) (node (lf 16174686383) (lf 8634112140179386712092) (lf 16174686383) (lf 16174686383)) (node (lf 1513254010252525584) (lf 1053967664244621388) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 8121147495) (lf 6493929535256949604372) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1335443) (lf 3162383) (lf 1071944679627030560) (lf 1335443)) (node (lf 12819095703) (lf 128649974611979) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184567) (lf 1144024268595511348) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364418591) (lf 1103472077786349576) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 6346382602072256233604) (lf 3309887) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15369412773) (lf 8855247886883911794712) (lf 15369412773) (lf 15369412773)) (node (lf 175926223028272) (lf 9371909859828724056118) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805189808295) (lf 134701180911652) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1220629) (lf 3424627) (lf 1220629) (lf 1220629)) (node (lf 130303739125901) (lf 819740899189112860) (lf 130303739125901) (lf 130303739125901)) (node (lf 8486466157489704943750) (lf 128656283091028) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203907735727) (lf 747672310303211528) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88520954912905) (lf 1053936877918584843) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557187603) (lf 8855256905078282829868) (lf 3557187603) (lf 3557187603)) (node (lf 14698569875) (lf 1080981565829988436) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 6494019607249497178132) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10000343173) (lf 3490073) (lf 891803991053746214) (lf 10000343173)) (node (lf 106113677910169) (lf 131948912214027) (lf 106113677910169) (lf 106113677910169)) (node (lf 12684976283) (lf 1144013269855010868) (lf 12684976283) (lf 12684976283)) (node (lf 122610245099679) (lf 1103473177566429196) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1302673) (lf 3260743) (lf 1302673) (lf 1302673)) (node (lf 15503581351) (lf 1080973871933161496) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933327044768) (lf 9372062982216054931510) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1630363545429098538) (lf 1103492971191943216) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 99516339626117) (lf 3408255) (lf 99516339626117) (lf 99516339626117)) (node (lf 7449485359) (lf 981894680399265820) (lf 7449485359) (lf 7449485359)) (node (lf 981897982089117834) (lf 1053968770064531558) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210993) (lf 6493920523659648335884) (lf 7584210993) (lf 7584210993))) (node (node (lf 120407194837147) (lf 1116991672695062580) (lf 120407194837147) (lf 120407194837147)) (node (lf 1387137825643986964) (lf 963864884029259820) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967038103) (lf 1117019159478976596) (lf 14967038103) (lf 14967038103)) (node (lf 1720444884563640414) (lf 7305631311597431685142) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1368199) (lf 3162407) (lf 107764488208452) (lf 1368199)) (node (lf 2885984291) (lf 1035947770123173978) (lf 2885984291) (lf 2885984291)) (node (lf 12953559197) (lf 9150666023434607001652) (lf 12953559197) (lf 12953559197)) (node (lf 15369789635) (lf 1103490770289606676) (lf 15369789635) (lf 15369789635))) (node (node (lf 3288473613) (lf 3408215) (lf 3288473613) (lf 3288473613)) (node (lf 101166882275492) (lf 8855401009271242670104) (lf 101166882275492) (lf 101166882275492)) (node (lf 8338874188302428700867) (lf 1116998268757835840) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177963) (lf 134703731048522) (lf 16175177963) (lf 16175177963))) (node (node (lf 84023517546408279781031942) (lf 1035911486239457304) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040583343) (lf 981870486714220572) (lf 16040583343) (lf 16040583343)) (node (lf 5436465223) (lf 136347495596108) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 828747003226963980) (lf 2023669) (lf 2023669))) (node (node (lf 2214830093) (lf 109964048203787) (lf 2214830093) (lf 2214830093)) (node (lf 65424633159703) (lf 9150548925446248644652) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711868569) (lf 9372026971011221946454) (lf 16711868569) (lf 16711868569)) (node (lf 2105599) (lf 999900282413105174) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 7453232291282698944544) (lf 1106053)) (node (lf 4228112411) (lf 139651399606398) (lf 4228112411) (lf 4228112411)) (node (lf 7010591510958326464662) (lf 9150404814656219037748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999919527894007962) (lf 9150666050922397696102) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1155211) (lf 3326257) (lf 1155211) (lf 1155211)) (node (lf 10773132750418740527108) (lf 9150287705672744402968) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 140200686117039) (lf 1144014369366573110) (lf 140200686117039) (lf 140200686117039)) (node (lf 6913024039) (lf 134702523744288) (lf 6913024039) (lf 6913024039))) (node (node (lf 1812127763) (lf 3441003) (lf 1812127763) (lf 1812127763)) (node (lf 26941055131661) (lf 8633850931400998748188) (lf 26941055131661) (lf 26941055131661)) (node (lf 98531217821735768159698950) (lf 117661166649420) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110620845065368920025317422) (lf 7305586267904576503816) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1261025489527685128) (lf 1144000076319801372) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 16174686381) (lf 9150666010240467468316) (lf 16174686381) (lf 16174686381)) (node (lf 1513271052884082704) (lf 1053968763756265548) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 8523800663) (lf 675621313334919188) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1089541) (lf 3293455) (lf 101166076264484) (lf 1089541)) (node (lf 35736342749209) (lf 117656804573268) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953526453) (lf 1026919677798481972) (lf 12953526453) (lf 12953526453)) (node (lf 105785658223678075989245982) (lf 134702523547656) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 774704907278172292) (lf 3408193) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 125905692565637) (lf 8412535036313332006936) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115691421881) (lf 8855419040162426601526) (lf 106115691421881) (lf 106115691421881)) (node (lf 1108012517094375590) (lf 1103486373450989606) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 46731190542357) (lf 3375481) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915460010125) (lf 8855256896282189807644) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490495625) (lf 1026938376207237206) (lf 13490495625) (lf 13490495625)) (node (lf 140203773485263) (lf 891813890416492552) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12416393365) (lf 109963243479092) (lf 12416393365) (lf 12416393365)) (node (lf 1482931) (lf 864785692092792876) (lf 1482931) (lf 1482931)) (node (lf 5704818709) (lf 1035947767908483156) (lf 5704818709) (lf 5704818709)) (node (lf 2039929) (lf 882806691967041556) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074117765) (lf 3244315) (lf 999890383050244134) (lf 11074117765)) (node (lf 106113677893785) (lf 139646433132555) (lf 106113677893785) (lf 106113677893785)) (node (lf 12013887643) (lf 8486484157588052852788) (lf 12013887643) (lf 12013887643)) (node (lf 2105567) (lf 1103486371706159116) (lf 2105567) (lf 2105567))) (node (node (lf 1433739) (lf 3195211) (lf 1433739) (lf 1433739)) (node (lf 8486322024707295297670) (lf 981868287690899480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5033730115) (lf 981894682815184960) (lf 5033730115) (lf 5033730115)) (node (lf 131407546245323) (lf 134702926594110) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 810731505810817156) (lf 3539327) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228243495) (lf 1117002669220626460) (lf 4228243495) (lf 4228243495)) (node (lf 8634058124478159274122) (lf 1080992566852059242) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192107185) (lf 7305577262904345001996) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671579283) (lf 100064618446902) (lf 10671579283) (lf 10671579283)) (node (lf 99517816152213) (lf 1053936877918847020) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976631495) (lf 1117024657037197396) (lf 122609976631495) (lf 122609976631495)) (node (lf 141304358887615) (lf 6493992586751244533782) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 9739988966106397196292) (lf 3309863) (lf 999910180299456586) (lf 9739988966106397196292)) (node (lf 11208532131) (lf 1053967664244621323) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 109963377213494) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 1103466581167652886) (lf 15504007331) (lf 15504007331))) (node (node (lf 5435957257) (lf 3244383) (lf 5435957257) (lf 5435957257)) (node (lf 101166882259080) (lf 8486529178191163850776) (lf 101166882259080) (lf 101166882259080)) (node (lf 11953868503918561476612) (lf 1053947873035190336) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16175177901) (lf 6124949611188743929864) (lf 16175177901) (lf 16175177901))) (node (node (lf 118209782161559) (lf 810733703893778460) (lf 118209782161559) (lf 118209782161559)) (node (lf 62126769446959) (lf 1080949679992766492) (lf 62126769446959) (lf 62126769446959)) (node (lf 6375989323) (lf 1035945568885194828) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 7305658327697637818380) (lf 2023651) (lf 2023651))) (node (node (lf 103914654638235) (lf 105558753935371) (lf 103914654638235) (lf 103914654638235)) (node (lf 11437512780695877238806) (lf 9150566939844758159404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136353804779672) (lf 9150612001129799385178) (lf 136353804779672) (lf 136353804779672)) (node (lf 17249018049) (lf 882787995705966614) (lf 17249018049) (lf 17249018049)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 828750302701420570) (lf 155653)) (node (lf 720662262378037388) (lf 13422878804) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015777091751) (lf 8855491092258906521644) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909905995) (lf 9150639022727563657306) (lf 52232909905995) (lf 52232909905995))) (node (node (lf 13490004101) (lf 3260715) (lf 999907975236288582) (lf 13490004101)) (node (lf 12013854883) (lf 1080992560946429963) (lf 12013854883) (lf 12013854883)) (node (lf 69823350956063) (lf 1053952276182155318) (lf 69823350956063) (lf 69823350956063)) (node (lf 6778806309) (lf 134702523662358) (lf 6778806309) (lf 6778806309))) (node (node (lf 10805715085) (lf 3391845) (lf 10805715085) (lf 10805715085)) (node (lf 11745468587) (lf 8855473066865280729112) (lf 11745468587) (lf 11745468587)) (node (lf 125907571875973) (lf 8412697187890150195264) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826572574827) (lf 6124985639985762959368) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7895918115861830975622) (lf 85767007469579) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11216124826914795126800) (lf 9371909845535072895004) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 13893198023) (lf 1026940568519524428) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 855785093665898508) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1138823) (lf 3293449) (lf 8781442900588476366880) (lf 1138823)) (node (lf 10805829787) (lf 119852807847943) (lf 10805829787) (lf 10805829787)) (node (lf 9076653868811560468630) (lf 109963242995764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 696349) (lf 9372063010803357253738) (lf 696349) (lf 696349))) (node (node (lf 42334217805837) (lf 3473717) (lf 42334217805837) (lf 42334217805837)) (node (lf 15369281699) (lf 8855211858086892765208) (lf 15369281699) (lf 15369281699)) (node (lf 17114325167) (lf 1053942375477051446) (lf 17114325167) (lf 17114325167)) (node (lf 61029808136231) (lf 1103512761327796256) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14161191059) (lf 3285391) (lf 14161191059) (lf 14161191059)) (node (lf 1351104630041640972) (lf 8412526031313100505116) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 127007486173379) (lf 131954818023500) (lf 127007486173379) (lf 127007486173379)) (node (lf 140203907735787) (lf 828750301493461000) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268893333) (lf 94567060308012) (lf 10268893333) (lf 10268893333)) (node (lf 16174817457) (lf 8043591158634331406380) (lf 16174817457) (lf 16174817457)) (node (lf 6107619411) (lf 1117021358502264908) (lf 6107619411) (lf 6107619411)) (node (lf 17114800375) (lf 7305631310497920057364) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1409392645) (lf 3162391) (lf 882806693175001126) (lf 1409392645)) (node (lf 10625612834976808796184) (lf 125353386082388) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 136901614280857) (lf 1144013269854945332) (lf 136901614280857) (lf 136901614280857)) (node (lf 14967038159) (lf 134699301863432) (lf 14967038159) (lf 14967038159))) (node (node (lf 647179) (lf 3178821) (lf 647179) (lf 647179)) (node (lf 10846928735012479320070) (lf 8855301930079440338968) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115557105825) (lf 9150611981338590085174) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121098343) (lf 1103512761730449446) (lf 8121098343) (lf 8121098343))) (node (node (lf 83418980732527781374738436) (lf 3506553) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8707709976289488486540) (lf 864776895999770652) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 99740291179273090748661770) (lf 1080983770759037018) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9372026984762366017710) (lf 891787498379329544) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6789122479188201341064) (lf 98961684070411) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12282388627) (lf 963880282963492908) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672278) (lf 1035953265466703956) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105533) (lf 1071957876316946452) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1105927) (lf 3211553) (lf 909828291610361904) (lf 1105927)) (node (lf 106113677861009) (lf 1035945571099918422) (lf 106113677861009) (lf 106113677861009)) (node (lf 104465551409306) (lf 8855464075059188760628) (lf 104465551409306) (lf 104465551409306)) (node (lf 1859683) (lf 1103472078591655956) (lf 1859683) (lf 1859683))) (node (node (lf 1433759) (lf 3244369) (lf 1433759) (lf 1433759)) (node (lf 11879637129) (lf 981868287690965016) (lf 11879637129) (lf 11879637129)) (node (lf 14161584323) (lf 1117002671636545600) (lf 14161584323) (lf 14161584323)) (node (lf 131407411765419) (lf 134705074077790) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 30238650343447) (lf 819738704125280280) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819243183) (lf 1026906483658948636) (lf 12819243183) (lf 12819243183)) (node (lf 42336231399437) (lf 1144050658216755320) (lf 42336231399437) (lf 42336231399437)) (node (lf 140753663541424) (lf 6051207673089068548108) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1286173) (lf 981884783385329718) (lf 1286173) (lf 1286173)) (node (lf 9002857885867424759956) (lf 1026915279752036396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068439) (lf 9150566962934502342742) (lf 135804653068439) (lf 135804653068439)) (node (lf 1153061708850118878) (lf 6494019608349008805910) (lf 1153061708850118878) (lf 1153061708850118878))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 7305658335394219212826) (lf 155659)) (node (lf 846764701413179532) (lf 117661167050838) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 135802102669463) (lf 9372062976718496792620) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066907) (lf 9150621013826612281444) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 13490135177) (lf 3457325) (lf 13490135177) (lf 13490135177)) (node (lf 8338730055520019054755) (lf 702645109854011416) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953575607) (lf 963870381587398710) (lf 12953575607) (lf 12953575607)) (node (lf 130307497435301) (lf 1103512760656707606) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11879587985) (lf 3178857) (lf 11879587985) (lf 11879587985)) (node (lf 11745452195) (lf 9150666008041444212760) (lf 11745452195) (lf 11745452195)) (node (lf 125357547602052) (lf 8634103152771341254720) (lf 125357547602052) (lf 125357547602052)) (node (lf 69826572574767) (lf 666607517010395144) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1253401) (lf 85771235786780) (lf 1253401) (lf 1253401)) (node (lf 106114751783085) (lf 8855464061865049227292) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714439) (lf 1117012562409111628) (lf 16040714439) (lf 16040714439)) (node (lf 2007221) (lf 999900281742016524) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1204363) (lf 3244301) (lf 101165807829024) (lf 1204363)) (node (lf 10671579287) (lf 125351037075463) (lf 10671579287) (lf 10671579287)) (node (lf 136901614297269) (lf 1035937877538422836) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825364451415) (lf 1103464381204840456) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 81000834017453136398098442) (lf 3424567) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11611185285) (lf 810731501447970840) (lf 11611185285) (lf 11611185285)) (node (lf 9371810785588483047582) (lf 8486466144289054965814) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 135805726941383) (lf 134702523777060) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 12013756563) (lf 3482023) (lf 12013756563) (lf 12013756563)) (node (lf 130304007577771) (lf 9371756723147742019612) (lf 130304007577771) (lf 130304007577771)) (node (lf 8486430125394151096454) (lf 119860189937748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192058063) (lf 7231871349203642138632) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 101715094462601) (lf 963864887317676076) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466419) (lf 819749695282135084) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 981902372551442516) (lf 14430134467) (lf 14430134467)) (node (lf 17114783975) (lf 828753600833699860) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630683653) (lf 3293463) (lf 999900283486847014) (lf 4630683653)) (node (lf 88521357631641) (lf 126450682986507) (lf 88521357631641) (lf 88521357631641)) (node (lf 9150449853405433594008) (lf 1053941275965423668) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 17114587295) (lf 1103464381473275916) (lf 17114587295) (lf 17114587295))) (node (node (lf 81605370723245044590002182) (lf 3162439) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 88859811120685952352403462) (lf 981894680130830360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9445602264933595545776) (lf 9150639002936354357302) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925227) (lf 1103486374122078256) (lf 1925227) (lf 1925227))) (node (node (lf 86321931657349) (lf 3416479) (lf 86321931657349) (lf 86321931657349)) (node (lf 3288719403) (lf 9371810766343270563868) (lf 3288719403) (lf 3288719403)) (node (lf 129206509461699) (lf 1080989268317175908) (lf 129206509461699) (lf 129206509461699)) (node (lf 9372022478413690945710) (lf 6051198665889813790732) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10404368998033136959498) (lf 1026919677798285319) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 29140480991253) (lf 1117002670294368300) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134423) (lf 1144039658134208596) (lf 14430134423) (lf 14430134423)) (node (lf 140753864851644) (lf 6125039690877872898070) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 581639) (lf 3178789) (lf 909831590682116158) (lf 581639)) (node (lf 7084274890716363292816) (lf 1144031961552699403) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1548445) (lf 9150620987438333214772) (lf 1548445) (lf 1548445)) (node (lf 7181459523) (lf 134702523645972) (lf 7181459523) (lf 7181459523))) (node (node (lf 1187857) (lf 3391829) (lf 1187857) (lf 1187857)) (node (lf 12416491657) (lf 1116976278525345816) (lf 12416491657) (lf 12416491657)) (node (lf 15235342531) (lf 981890277923455040) (lf 15235342531) (lf 15235342531)) (node (lf 1071986469458493610) (lf 134703462613062) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 84022336846697872777953286) (lf 963853892201398296) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452267) (lf 1116978477548535836) (lf 16040452267) (lf 16040452267)) (node (lf 5167947789) (lf 126450682986572) (lf 5167947789) (lf 5167947789)) (node (lf 811059) (lf 7231799293808627335180) (lf 811059) (lf 811059))) (node (node (lf 15944730714125) (lf 1080963975187660854) (lf 15944730714125) (lf 15944730714125)) (node (lf 1499191) (lf 1116987273641623596) (lf 1499191) (lf 1499191)) (node (lf 2040023) (lf 8855473100950141190230) (lf 2040023) (lf 2040023)) (node (lf 1148553160883421374) (lf 891813891356016662) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 6494001599448057430048) (lf 548883)) (node (lf 4228128799) (lf 126457260073062) (lf 4228128799) (lf 4228128799)) (node (lf 135802505322663) (lf 8043600170231632674868) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060489244826) (lf 9372026978707803340900) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 221195) (lf 3244337) (lf 221195) (lf 221195)) (node (lf 29140078338053) (lf 8486204919017992585240) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115691372719) (lf 1053942375476985910) (lf 106115691372719) (lf 106115691372719)) (node (lf 9003074083391570215076) (lf 1103472079396962336) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812111379) (lf 3342697) (lf 1812111379) (lf 1812111379)) (node (lf 8633859947400709554314) (lf 774704902915325980) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027664488512300269574) (lf 9150620994035402981440) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 69826438324271) (lf 6493929528659879837704) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 18143619751945) (lf 1053928081825431563) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607919) (lf 8855473069064303984668) (lf 132504104607919) (lf 132504104607919)) (node (lf 12396716465226540220432) (lf 1080989262411497548) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147479) (lf 828744804740546580) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597587) (lf 3211535) (lf 828753601907441700) (lf 1597587)) (node (lf 14966579351) (lf 136348502523980) (lf 14966579351) (lf 14966579351)) (node (lf 12416639129) (lf 98961684267060) (lf 12416639129) (lf 12416639129)) (node (lf 12913148743045081579550) (lf 1103473177297993736) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 702640716170477700) (lf 3326271) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 15369281669) (lf 9150395792063801491480) (lf 15369281669) (lf 15369281669)) (node (lf 175926223028256) (lf 8412697182392592056374) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108016365720846534) (lf 1103512761596231716) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 29138736029715) (lf 3506547) (lf 29138736029715) (lf 29138736029715)) (node (lf 97318390243469) (lf 819740899725983772) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512069) (lf 131954818023508) (lf 13490512069) (lf 13490512069)) (node (lf 140203773485287) (lf 8191102041038283653128) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 101715631349909) (lf 1116987274648551468) (lf 101715631349909) (lf 101715631349909)) (node (lf 3691405347) (lf 9150404810258172526636) (lf 3691405347) (lf 3691405347)) (node (lf 981902380672499858) (lf 1117010363385823316) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781943) (lf 828755799856988180) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074084997) (lf 3522841) (lf 8191246172719034187814) (lf 11074084997)) (node (lf 10805829785) (lf 136348502523988) (lf 10805829785) (lf 10805829785)) (node (lf 12819259563) (lf 8855401024664405458996) (lf 12819259563) (lf 12819259563)) (node (lf 140202699612319) (lf 1103475376589717516) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1433745) (lf 3293511) (lf 1433745) (lf 1433745)) (node (lf 15503646887) (lf 1117002668952191000) (lf 15503646887) (lf 15503646887)) (node (lf 9445602263833815416992) (lf 109964048302144) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1630363545428901930) (lf 134701986218032) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 6641530511650192507012) (lf 3441023) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3154468903) (lf 1026930676673052700) (lf 3154468903) (lf 3154468903)) (node (lf 1053955576127045770) (lf 1080990367828803686) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856716849) (lf 828743704692031500) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10537361555) (lf 1116991672963498036) (lf 10537361555) (lf 10537361555)) (node (lf 169328347742228) (lf 981879282807177260) (lf 169328347742228) (lf 169328347742228)) (node (lf 16577650887) (lf 1144040757645852756) (lf 16577650887) (lf 16577650887)) (node (lf 1720444884563640382) (lf 8191075027137100775446) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1630343) (lf 3211559) (lf 108863999836230) (lf 1630343)) (node (lf 2886000675) (lf 1080983766665396314) (lf 2886000675) (lf 2886000675)) (node (lf 12685058221) (lf 9372026952319524274228) (lf 12685058221) (lf 12685058221)) (node (lf 15369789603) (lf 134700107169812) (lf 15369789603) (lf 15369789603))) (node (node (lf 5435957261) (lf 3490135) (lf 5435957261) (lf 5435957261)) (node (lf 96768164659336) (lf 8412697165899917639704) (lf 96768164659336) (lf 96768164659336)) (node (lf 1613893) (lf 981890277923520576) (lf 1613893) (lf 1613893)) (node (lf 15906726117) (lf 134706147213392) (lf 15906726117) (lf 15906726117))) (node (node (lf 100615582834835) (lf 1080947482513244184) (lf 100615582834835) (lf 100615582834835)) (node (lf 8781505959783715651750) (lf 1026906483659014172) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6376005711) (lf 139646433132620) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 828750301761896460) (lf 2007267) (lf 2007267))) (node (node (lf 1946329101) (lf 105562176585792) (lf 1946329101) (lf 1946329101)) (node (lf 11437260579116744491030) (lf 8412697176895033917484) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2040009) (lf 9372062999808240975958) (lf 2040009) (lf 2040009)) (node (lf 17249067201) (lf 1071957876451164182) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 747685504442744864) (lf 1138821)) (node (lf 6375596059) (lf 9060384844) (lf 6375596059) (lf 6375596059)) (node (lf 9076653869361651925158) (lf 900825490670485556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 745557) (lf 9372026979807314968678) (lf 745557) (lf 745557))) (node (node (lf 1269899) (lf 3195187) (lf 1269899) (lf 1269899)) (node (lf 10773348923200854310916) (lf 9371648634557661675544) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140200686117023) (lf 963870381587464246) (lf 140200686117023) (lf 140200686117023)) (node (lf 7449927751) (lf 1103489671583268896) (lf 7449927751) (lf 7449927751))) (node (node (lf 3422740499) (lf 3457387) (lf 3422740499) (lf 3422740499)) (node (lf 24741897609229) (lf 9150359765465805717532) (lf 24741897609229) (lf 24741897609229)) (node (lf 113812943986883) (lf 119860189937740) (lf 113812943986883) (lf 113812943986883)) (node (lf 110621361578709332567638062) (lf 675614716265152520) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1261025489527668744) (lf 810742494416699403) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106114751766673) (lf 9372062967922403770396) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728595) (lf 1080990361923141708) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 828747003763834900) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 872488965) (lf 3326223) (lf 1071957877390688292) (lf 872488965)) (node (lf 35736342732825) (lf 119855827861588) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288703129) (lf 1035926877187440692) (lf 106115288703129) (lf 106115288703129)) (node (lf 14967070935) (lf 1103486371437723656) (lf 14967070935) (lf 14967070935))) (node (node (lf 253969) (lf 3440961) (lf 253969) (lf 253969)) (node (lf 125906229436549) (lf 8486322012608304431128) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691389105) (lf 9150566945342316298294) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365720617126) (lf 1103489671985922086) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 29138736029701) (lf 3408249) (lf 29138736029701) (lf 29138736029701)) (node (lf 130303739076749) (lf 9150404801462079504412) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514207752328) (lf 1035945575461994582) (lf 110514207752328) (lf 110514207752328)) (node (lf 140203773485231) (lf 909828288926007304) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 101715631349897) (lf 98965106819124) (lf 101715631349897) (lf 101715631349897)) (node (lf 12148170915) (lf 8855301941074556616748) (lf 12148170915) (lf 12148170915)) (node (lf 1531270608053633044) (lf 1053962166686400596) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 25233924214) (lf 891813891221798932) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 13221601413) (lf 3277083) (lf 828759099868315690) (lf 13221601413)) (node (lf 10805813401) (lf 139647305891924) (lf 10805813401) (lf 10805813401)) (node (lf 104466222563498) (lf 8634058110177997701172) (lf 104466222563498) (lf 104466222563498)) (node (lf 1826977) (lf 1103490769752735756) (lf 1826977) (lf 1826977))) (node (node (lf 1695883) (lf 3244363) (lf 1695883) (lf 1695883)) (node (lf 11879637157) (lf 1026904284635693080) (lf 11879637157) (lf 11879637157)) (node (lf 5033746499) (lf 1026930679088971840) (lf 5033746499) (lf 5033746499)) (node (lf 131407546245291) (lf 134703329247300) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 810733704834072708) (lf 100064618266635) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7449468967) (lf 1144024266984898588) (lf 7449468967) (lf 7449468967)) (node (lf 44535388921925) (lf 1117021363871088746) (lf 44535388921925) (lf 44535388921925)) (node (lf 141303419363505) (lf 7453151215494289850380) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 120407194820755) (lf 100060658843659) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916265447589) (lf 1080958476085723180) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631447) (lf 1144046255204073556) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204310388959) (lf 7305649325995941199894) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1188959098322862084) (lf 3326247) (lf 1071967774337515594) (lf 1188959098322862084)) (node (lf 11476967587) (lf 1080989263955099748) (lf 11476967587) (lf 11476967587)) (node (lf 35738356211759) (lf 109963377279030) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772442819) (lf 1103469879702585366) (lf 15772442819) (lf 15772442819))) (node (node (lf 3288604689) (lf 3277151) (lf 3288604689) (lf 3288604689)) (node (lf 1400875) (lf 8634103130781108699160) (lf 1400875) (lf 1400875)) (node (lf 11953940561512599404548) (lf 1080969471202066496) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906676909) (lf 6272523563778688778248) (lf 15906676909) (lf 15906676909))) (node (node (lf 100615985488019) (lf 819740903148535836) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737416605713) (lf 1116978477548601372) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449731147) (lf 1053959967663112268) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 8191102043237306908684) (lf 2023635) (lf 2023635))) (node (node (lf 86322065875085) (lf 963875882433953856) (lf 86322065875085) (lf 86322065875085)) (node (lf 11437512784544503480342) (lf 9371927868729675431980) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1794139) (lf 9371972930014716657754) (lf 1794139) (lf 1794139)) (node (lf 2105585) (lf 891795194960723990) (lf 2105585) (lf 2105585)))))) (node (node (node (node (node (lf 286725) (lf 3195139) (lf 8191075029336124031002) (lf 286725)) (node (lf 846764701413228692) (lf 13422460939) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 105015777091735) (lf 9150638997438796218412) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 9150666044325327929434) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 10268844169) (lf 3309867) (lf 1071965570347958342) (lf 10268844169)) (node (lf 15235080355) (lf 1117024657037197319) (lf 15235080355) (lf 15235080355)) (node (lf 11732417495893667069982) (lf 1080973873946427446) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6778560549) (lf 1103489670912180246) (lf 6778560549) (lf 6778560549))) (node (node (lf 11879456909) (lf 3424613) (lf 11879456909) (lf 11879456909)) (node (lf 11611234467) (lf 9371981900930087698456) (lf 11611234467) (lf 11611234467)) (node (lf 125357748953282) (lf 8486484164185122619456) (lf 125357748953282) (lf 125357748953282)) (node (lf 62129856929839) (lf 6493920521460625080328) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7896026202252887867526) (lf 85771235721244) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11216124835161333678096) (lf 9150566931048665137180) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966972619) (lf 1035947767908483148) (lf 14966972619) (lf 14966972619)) (node (lf 1108019663920054450) (lf 882806691430170636) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 1204359) (lf 3326217) (lf 855785095008075808) (lf 1204359)) (node (lf 10805829783) (lf 119855827861580) (lf 10805829783) (lf 10805829783)) (node (lf 106115288719541) (lf 109963243061300) (lf 106115288719541) (lf 106115288719541)) (node (lf 630813) (lf 9372063014101892137072) (lf 630813) (lf 630813))) (node (node (lf 80999653353768227677749252) (lf 3522869) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125905692565667) (lf 9150359763266782461976) (lf 125905692565667) (lf 125905692565667)) (node (lf 17114325151) (lf 1080963973643927606) (lf 17114325151) (lf 17114325151)) (node (lf 131407143526599) (lf 1103473179177041956) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10403111059) (lf 3309935) (lf 10403111059) (lf 10403111059)) (node (lf 1351106279510409228) (lf 8486313007608072929308) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 127008023044291) (lf 136352864600140) (lf 127008023044291) (lf 127008023044291)) (node (lf 132507192090831) (lf 6272631650169745866760) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 88520954929289) (lf 94563100622859) (lf 88520954929289) (lf 88520954929289)) (node (lf 16174686353) (lf 9150395803058917769260) (lf 16174686353) (lf 16174686353)) (node (lf 5839151171) (lf 1117024657037197388) (lf 5839151171) (lf 5839151171)) (node (lf 16712130791) (lf 6272631656766815633428) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483134469) (lf 3211543) (lf 891813892429758502) (lf 2483134469)) (node (lf 10625612834976808796176) (lf 125351037141003) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953526425) (lf 981883680853753908) (lf 12953526425) (lf 12953526425)) (node (lf 17114587351) (lf 1103503963624030216) (lf 17114587351) (lf 17114587351))) (node (node (lf 385055) (lf 3195205) (lf 385055) (lf 385055)) (node (lf 10847144907794593103878) (lf 9371810764144247308312) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 106115288670369) (lf 9371972910223507357750) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121098341) (lf 1103478677137915946) (lf 8121098341) (lf 8121098341))) (node (node (lf 86321931657363) (lf 3539321) (lf 86321931657363) (lf 86321931657363)) (node (lf 8707709974640019669132) (lf 7896071240443822080028) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99740291233317385855918090) (lf 1117012567778066522) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8855513644349823500462) (lf 5534689831825006821388) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1269787) (lf 963869285364187188) (lf 1269787) (lf 1269787)) (node (lf 1466531) (lf 981894681473007660) (lf 1466531) (lf 1466531)) (node (lf 12618104419007622332438) (lf 1053967664244621396) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007277) (lf 909808493958610964) (lf 2007277) (lf 2007277)))) (node (node (node (lf 73735) (lf 3244321) (lf 101166881570864) (lf 73735)) (node (lf 10805780625) (lf 1080981567373705302) (lf 10805780625) (lf 10805780625)) (node (lf 1581245) (lf 9150611980239078457396) (lf 1581245) (lf 1581245)) (node (lf 6913040483) (lf 1103473178103300116) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695903) (lf 3260753) (lf 1695903) (lf 1695903)) (node (lf 12416508041) (lf 1026904284635758616) (lf 12416508041) (lf 12416508041)) (node (lf 15235326147) (lf 1144024269400817728) (lf 15235326147) (lf 15235326147)) (node (lf 129207851638955) (lf 134706147819630) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 47830836387863) (lf 109961364430872) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 1035913683047907356) (lf 16040468655) (lf 16040468655)) (node (lf 5436448837) (lf 117653516222540) (lf 5436448837) (lf 5436448837)) (node (lf 140753663525040) (lf 6272568601973985820684) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 18143888236565) (lf 981884780365135883) (lf 18143888236565) (lf 18143888236565)) (node (lf 9002839869819446395028) (lf 1035922479140995116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 8486529212276024311894) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061708850118846) (lf 828755799991205910) (lf 1153061708850118846) (lf 1153061708850118846))))) (node (node (node (node (lf 286731) (lf 3326211) (lf 8191102050933888303130) (lf 286731)) (node (lf 1302559) (lf 119860190306394) (lf 1302559) (lf 1302559)) (node (lf 105015642841255) (lf 900819993112264756) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 9371981942711529554020) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 7379382255801213173892) (lf 3522861) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1351717) (lf 702645110390882328) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 981884780365316150) (lf 12953575599) (lf 12953575599)) (node (lf 1099008066820260036) (lf 1103469879971020826) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 792721505079361672) (lf 3211625) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 129204361715875) (lf 9372026936926361485336) (lf 129204361715875) (lf 129204361715875)) (node (lf 125357748953220) (lf 8855464081656258527296) (lf 125357748953220) (lf 125357748953220)) (node (lf 69826438324327) (lf 5903633718300100444168) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 18143619768341) (lf 963856091224653852) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849709) (lf 9150611967044938924060) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040845519) (lf 1144034160575987788) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 1071957875780075532) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335435) (lf 3260685) (lf 999900283084193824) (lf 1335435)) (node (lf 12819095707) (lf 125351037075467) (lf 12819095707) (lf 12819095707)) (node (lf 12953526455) (lf 1080973873812209716) (lf 12953526455) (lf 12953526455)) (node (lf 69825364451407) (lf 1103466580228128776) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 95118293082253) (lf 3522871) (lf 95118293082253) (lf 95118293082253)) (node (lf 15369347237) (lf 8412526029114077249560) (lf 15369347237) (lf 15369347237)) (node (lf 1581121) (lf 8855401025763917086774) (lf 1581121) (lf 1581121)) (node (lf 135805726941351) (lf 1103486373316771876) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14161240211) (lf 3359091) (lf 14161240211) (lf 14161240211)) (node (lf 95119232770189) (lf 7084369465202851627036) (lf 95119232770189) (lf 95119232770189)) (node (lf 8486466154191170060422) (lf 125357748158548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507192058031) (lf 7305658325498614562824) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10268893321) (lf 1026915282100977708) (lf 10268893321) (lf 10268893321)) (node (lf 3691421747) (lf 819749695819005996) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1026938369496236116) (lf 14430134419) (lf 14430134419)) (node (lf 17114783959) (lf 7305658332095684329492) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 4630814725) (lf 3326231) (lf 1071957877524906022) (lf 4630814725)) (node (lf 106113677910173) (lf 131948912214023) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819341483) (lf 1080962874132299828) (lf 12819341483) (lf 12819341483)) (node (lf 122610245099727) (lf 1103469879031496716) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1187979) (lf 3211591) (lf 1187979) (lf 1187979)) (node (lf 15503515811) (lf 1026930676404617240) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545760) (lf 9150666024534118629430) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61030076604459) (lf 1103489672657010736) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 99516339658901) (lf 3359103) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719399) (lf 109961632383004) (lf 3288719399) (lf 3288719399)) (node (lf 129207314800843) (lf 1117018065336205412) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 6124985642184786214924) (lf 1974385) (lf 1974385))) (node (node (lf 87421711769747) (lf 1026919677798285323) (lf 87421711769747) (lf 87421711769747)) (node (lf 169328347856932) (lf 1144024268058640428) (lf 169328347856932) (lf 169328347856932)) (node (lf 14967038151) (lf 1053968763756265556) (lf 14967038151) (lf 14967038151)) (node (lf 2089087) (lf 6493974572352735019030) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122439) (lf 3195173) (lf 104465953325118) (lf 1122439)) (node (lf 1335331) (lf 1026940568519524363) (lf 1335331) (lf 1335331)) (node (lf 12953559221) (lf 9371981916323250487348) (lf 12953559221) (lf 12953559221)) (node (lf 15504023779) (lf 1103486372243030036) (lf 15504023779) (lf 15504023779))) (node (node (lf 1140957193) (lf 3490133) (lf 1140957193) (lf 1140957193)) (node (lf 12416589961) (lf 1143997876692221976) (lf 12416589961) (lf 12416589961)) (node (lf 14161633475) (lf 1026926274868248640) (lf 14161633475) (lf 14161633475)) (node (lf 1062978719843958954) (lf 1103503967784779846) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 84023517438318590189256710) (lf 1026904284635267079) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226791) (lf 1144000075715411996) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 128649974677580) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 7453160222693544607756) (lf 679987) (lf 679987))) (node (node (lf 18143888187405) (lf 1080963973643681803) (lf 18143888187405) (lf 18143888187405)) (node (lf 30239992635415) (lf 1144008871808499756) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761433) (lf 9371981935014948159574) (lf 1761433) (lf 1761433)) (node (lf 17249067257) (lf 909828289865531414) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 548899) (lf 3514795) (lf 828753601639006240) (lf 548899)) (node (lf 6375612447) (lf 131954818211952) (lf 6375612447) (lf 6375612447)) (node (lf 135802505322647) (lf 8412535051706494795828) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489179290) (lf 9372063007504822370404) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 352267) (lf 3260721) (lf 352267) (lf 352267)) (node (lf 55528894341157) (lf 8633778871607937433624) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691372703) (lf 1080963973643862070) (lf 106115691372703) (lf 106115691372703)) (node (lf 1099008066820014244) (lf 1103473178908606496) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 3422724115) (lf 3359083) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 774704903452196892) (lf 1417261) (lf 1417261)) (node (lf 12027736546106338197510) (lf 9150666030031676768320) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826438291535) (lf 828744803935240200) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1261025489527685140) (lf 1080949681536499740) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12953460909) (lf 9150620974244193681436) (lf 12953460909) (lf 12953460909)) (node (lf 12396716465226540220432) (lf 1117018059967332428) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147447) (lf 7231799298206673846292) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597603) (lf 3244303) (lf 828755800930730020) (lf 1597603)) (node (lf 14966841503) (lf 136347495530507) (lf 14966841503) (lf 14966841503)) (node (lf 16711622839) (lf 963869282075770932) (lf 16711622839) (lf 16711622839)) (node (lf 12913288357382577569822) (lf 1103475376321282056) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 774698310208405636) (lf 3350935) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 99517413499013) (lf 9371756720948718764056) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047604256) (lf 8486484158687564480566) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1108016365720846502) (lf 1103478676869480486) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 29139004465171) (lf 3539315) (lf 29139004465171) (lf 29139004465171)) (node (lf 130304007577765) (lf 8412535038512355262492) (lf 130304007577765) (lf 130304007577765)) (node (lf 110514274869385) (lf 136352864600148) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411994831) (lf 6494019600652427411464) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10805780629) (lf 1144008871808172043) (lf 10805780629) (lf 10805780629)) (node (lf 11289650596080848748562) (lf 9371765739143089799212) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 5704933445) (lf 1144031961552699476) (lf 5704933445) (lf 5704933445)) (node (lf 16577650871) (lf 828759098391920660) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221568645) (lf 3162395) (lf 8191264187117543702566) (lf 13221568645)) (node (lf 12953329823) (lf 136347495596043) (lf 12953329823) (lf 12953329823)) (node (lf 12819259547) (lf 9150548929844295155764) (lf 12819259547) (lf 12819259547)) (node (lf 140202699579551) (lf 1103478675124649996) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1695889) (lf 3342663) (lf 1695889) (lf 1695889)) (node (lf 127005875298467) (lf 1144024266716463128) (lf 127005875298467) (lf 127005875298467)) (node (lf 1597507) (lf 109964048367680) (lf 1597507) (lf 1597507)) (node (lf 1630361895557480490) (lf 1103503966308384816) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 702645114753925252) (lf 3473791) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4228243499) (lf 1035937875927810076) (lf 4228243499) (lf 4228243499)) (node (lf 1053962173398212746) (lf 1117019164847833190) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7583965233) (lf 7010429357724455305228) (lf 7583965233) (lf 7583965233))) (node (node (lf 120407060603027) (lf 1144013270459334708) (lf 120407060603027) (lf 120407060603027)) (node (lf 101716973740197) (lf 1026915279751970860) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430036119) (lf 1080992560946430036) (lf 14430036119) (lf 14430036119)) (node (lf 1720444884563509310) (lf 6125057705276382412822) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1122313) (lf 3227943) (lf 1071965575314260038) (lf 1122313)) (node (lf 3422871587) (lf 1117012563684425818) (lf 3422871587) (lf 3422871587)) (node (lf 12685058205) (lf 9372062981116543303732) (lf 12685058205) (lf 12685058205)) (node (lf 15772475619) (lf 1103503964429336596) (lf 15772475619) (lf 15772475619))) (node (node (lf 2214731785) (lf 3391835) (lf 2214731785) (lf 2214731785)) (node (lf 101166211170440) (lf 8855419023669752184856) (lf 101166211170440) (lf 101166211170440)) (node (lf 55531042086981) (lf 1026926274868314176) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906726061) (lf 5460866824533992112136) (lf 15906726061) (lf 15906726061))) (node (node (lf 100615985504407) (lf 1116976279532273688) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450033) (lf 1035913683047972892) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 981902372551442508) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 8781388846397831544844) (lf 2007251) (lf 2007251))) (node (node (lf 88521223397525) (lf 105558217064459) (lf 88521223397525) (lf 88521223397525)) (node (lf 11437512784544503578662) (lf 8634058105779951190060) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1646745) (lf 8486529214475047567450) (lf 1646745) (lf 1646745)) (node (lf 17249018097) (lf 7305766419586253045782) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 8191102054232423186464) (lf 1204357)) (node (lf 4228112407) (lf 5637767179) (lf 4228112407) (lf 4228112407)) (node (lf 9076653869361651925142) (lf 864790090139303988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 745549) (lf 9372063008604333998182) (lf 745549) (lf 745549))) (node (node (lf 1400971) (lf 3375413) (lf 1400971) (lf 1400971)) (node (lf 10773348927598900822020) (lf 900814493674995736) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819292335) (lf 981884780365381686) (lf 12819292335) (lf 12819292335)) (node (lf 7449927719) (lf 1103490771094913056) (lf 7449927719) (lf 7449927719))) (node (node (lf 10134659219) (lf 3539307) (lf 10134659219) (lf 10134659219)) (node (lf 26941055082509) (lf 900818891990007836) (lf 26941055082509) (lf 26941055082509)) (node (lf 127007083520195) (lf 125357748158540) (lf 127007083520195) (lf 127007083520195)) (node (lf 110621361578709332299202606) (lf 8781325793804024987656) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 88520954929301) (lf 819749699241558060) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607917) (lf 900818893063749676) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167571) (lf 1117019159478976588) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 6125039689778361270292) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1409359877) (lf 3195157) (lf 828755801064947750) (lf 1409359877)) (node (lf 35736342700049) (lf 119852807913483) (lf 35736342700049) (lf 35736342700049)) (node (lf 136902151184565) (lf 1053941275965358132) (lf 136902151184565) (lf 136902151184565)) (node (lf 14967070927) (lf 1103489669972656136) (lf 14967070927) (lf 14967070927))) (node (node (lf 385041) (lf 3473729) (lf 385041) (lf 385041)) (node (lf 8412526040113556504708) (lf 8855256894083166552088) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691389089) (lf 9371927874227233570870) (lf 106115691389089) (lf 106115691389089)) (node (lf 9076870067985174806694) (lf 1103490771497566246) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46730922074117) (lf 3424633) (lf 46730922074117) (lf 46730922074117)) (node (lf 6936768500368374268044) (lf 9371765730346996776988) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 1080981571735781462) (lf 1663051) (lf 1663051)) (node (lf 140203773452495) (lf 101164197216264) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10805780617) (lf 98961147199499) (lf 10805780617) (lf 10805780617)) (node (lf 12148170899) (lf 9150449846254446313516) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 1080983764853276756) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 909828289731313684) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 11074183301) (lf 3293467) (lf 101166478917674) (lf 11074183301)) (node (lf 106113677893777) (lf 981902375571374166) (lf 106113677893777) (lf 106113677893777)) (node (lf 104466222563482) (lf 8855419039062914973748) (lf 104466222563482) (lf 104466222563482)) (node (lf 17248805025) (lf 134699570298892) (lf 17248805025) (lf 17248805025))) (node (node (lf 1302663) (lf 3342667) (lf 1302663) (lf 1302663)) (node (lf 12416508069) (lf 1035911484024651800) (lf 12416508069) (lf 12416508069)) (node (lf 5570650179) (lf 1035937878343729216) (lf 5570650179) (lf 5570650179)) (node (lf 130307900137643) (lf 134703463465030) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 810733705035423876) (lf 9060384779) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 7449600047) (lf 85767544733724) (lf 7449600047) (lf 7449600047)) (node (lf 5436448843) (lf 1144042961635360874) (lf 5436448843) (lf 5436448843)) (node (lf 140753663541484) (lf 666609716033650700) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14698143899) (lf 100064618512438) (lf 14698143899) (lf 14698143899)) (node (lf 103916265447573) (lf 1116987273641558060) (lf 103916265447573) (lf 103916265447573)) (node (lf 118211661586583) (lf 1144050653250650196) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310388927) (lf 828753600967917590) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1188963496369373188) (lf 3162411) (lf 130854232637520) (lf 1188963496369373188)) (node (lf 12013838499) (lf 1080989262411497483) (lf 12013838499) (lf 12013838499)) (node (lf 35738356211743) (lf 981894682144096310) (lf 35738356211743) (lf 35738356211743)) (node (lf 15772442787) (lf 1103472078725873686) (lf 15772442787) (lf 15772442787))) (node (node (lf 5436088337) (lf 3318163) (lf 5436088337) (lf 5436088337)) (node (lf 10994466657705893576714) (lf 8855464059666025971736) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 11953940565910645915652) (lf 1116998268757901376) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1080994218402152620) (lf 6493884492663606050824) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 118209782145171) (lf 109961631989767) (lf 118209782145171) (lf 118209782145171)) (node (lf 62126769446957) (lf 1144000075715477532) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989319) (lf 1080981565829988428) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 828755799320117260) (lf 2023603) (lf 2023603))) (node (node (lf 88521223348365) (lf 13422395399) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015777091763) (lf 8855464070661142249516) (lf 105015777091763) (lf 105015777091763)) (node (lf 6376087635) (lf 8855473103149164445786) (lf 6376087635) (lf 6376087635)) (node (lf 17248952513) (lf 8191246163922941165590) (lf 17248952513) (lf 17248952513)))))))
set_option maxRecDepth 524288 in
private def p42769 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41405a453380ea14ca8f3c5ab0c3122ce392887b8fe21faa42fc8ff1165134e42f887a8997134c3e284ca91bf22dc46f48579292215a8f2c09301e60c7c02380a6a3c7044c0c7816ca3c300d428651df844e03aa8eec0370a1945c68b88302a3b7162c35f4e0b8d0e382a163c06b058d20e603791da819b20e406651db8bde17ac04751d9862e475e0288103016d47561c880eaa3a70e4c0754843924a210a8e8c7550b29473e466881ca39b230c46084b8a397216446751c9886a10728d5c4dd235545368a680cca23f0d5488f48db9296236a8e2c09f06c203aa419c067019a20cc4a4881d00fa001c89043a1874203aa8a7c7d10c752346066914f02dd20de0668833106e252449c881d11a2471428a455b8142156a8e3c07306c603aa8dfc21b012a46fa8e2c00900f9155e05085870aad470e2588b40a3830fc489851bf82360fc48b651bd807a02aa8ddc821110546e607c8579101146de2b8806709ba145a8dac0670a2d46ce4708594a36302842c48556907b20f4066448b8fa2122a8d7c0cd1066252440e807ca35b019c0c9816ea3571b3c2a451a990422392404c0671011469e41980cca34b0e942685121a2420b1a498c94d12621dc28d1c4e10a1146660339198a343208444a519f8326467607b808180ce02028cdc1bb040d46660208078a32f064c07b834f226146560339144a32712c41c3513180ce455c47f887b058a004c0039130a2af019c412884d22ad45368a682caa323079412148b1924a22c289ac0cd226a092289cc019019a44e4403488791fe221a8c7c3670e9146361b3874ca31701c411a85d30309232649c88c8a313047c8b948d7916e235a42fc8ff10bd20d641a80cca277033489d81c8a14f03348538592a30f03342cc90a7a14e20ca8c2c3670ebd460e47784b8a30345bc120517f904220b217fc09705fd45f647588b7106123be49f88bc902f205c47748f7929a23da49fc941127d20ee41d80cc92b323d4481895891db2534476517b831e0f42885d10b079d45e613184d0a2ef251c8485175879e229c46189470f7924ae082892a929f25444a7910e90e7040c439517380e208cc2038182a2e3033489c888090ff252443f4877927221da8b7c867104324e4410516d80d203348a78172a2d722048a983848367014c0d9482b929620aa88dd11b0709206e40d894f0fad45a64a58880a29b453443b516784c613528aec06b22b94526050855690e7026c02880b290230144029820a901b235c066881110792016439887b100a203440e88d52291459641b80cc901303344198837100a202440e88d12293452403e5163819a145c41b9161927223428afc87b11fe23528aec275058d456e0ff826ca2b313742e0851aa2af01e4002816ca2ab029c1c1882b22a7252c4495151a29e03328a5d14b0199212649c8848a29f21248a6c939106d452e41c90bf02d922664068898a293002428b40b7813602da495c09b03fe24aa422c9491089451e034804101ee064c8a2c0792233033488c881c90bb249442e5143813602d2896d12d10e5450610c816ca27f2524439485992962162466c949119944f60e580cd2277216489cc94b106944de4318242a26b44644315133823e060a425c84b124a21e2898c16d00f244be422912d92922072895c865107f252c41f50b7814242da894c80d10f5449e1318662a24b254c48cc94d1231448e07f8240a24321ec066880d1075447e13a82c4a23b0e0c88dc0cd112244664a48832925701640594815902a24aa88bc61d1785445615990d0915f1fc439587e6903320644575113850a0a1c3c34817902e2512884d109129d44460bd8420a21f1e443eb510d8f7a0f44885c93d1143253445051058f1a4412409c93f102622f42595109903624ec3de510786ee12ca882c3b907c9440e3c487f70f7d44063c887bca1ff09fc01c50fd8f3a1f5a87dc46d029e43ea45cc8b91153254445450fb8f120eec22283e49147228c25a8813117943e64a78951113d43de1d783d0a1eb05a41fc493392661dc2879c7a50fcd43c6097812d0f0d43be32583a890a7205c42950ed902622b41fc48f192a223c2875c45f08c20f1c18a50e99282228a1d4c3a9072a03aa340c033006a1a02873c28b06da0c52872c1690b890e061c0823f0971438e1b48314a1c3006446289491005437e3f787bea1bb1e7424083f6a1b7007c01a8508a1b3117c231809f04fa0dac18a50d78926117a86ac5e30bb604c2851c4e92145434e050858509d2156a868c78d087611bc1f150cf833e047c0aa50cda19a433c36086c71b3d433e6d386c31b3943366cb8d950d8a3642865c00700020d3c163838510e6252444850c988d6118a863c7f5218b11c43e650c380ea14b43d9852a836701bc08481b3011d430646990bf924a212a85ec46907760f8a85dc09f08c50a0606e80e3007109fe13f82810f0d42e603a85850a5542de2c3855aa16b163c07550b3824a16d2858c5710b2d42be084806f037e14ec04748f9929223e2856c11f02ad42ae08683aaa153164c46690a792922382852c3670e95428e05085850aa542863c682b30d2d0aa615e82a90071427e23987cc920b2534482509d8d62423284dc7d5213324ec84bc951129d42563ca87bca12704bc0f150918f2e1ef2847c7bd0ed60f3a846c28306d20b6a845c37f0641) (q (ReplayFast.packedGroup 6 0x1f8422f52c9927e1ef2963c6690dad4b162c48746a58701ac46a91612252459400782c6a58302642be8902a57f026c08280eaa57b138429a852aa57701748a152b99056233a95bc4dd256b145c959d1cf00f9183611282610c19121e1a884b1090d4ac602192af81f201f2956c6770dd14aae1a884b11076217c24352a98086145c953d1cf00f547ae09391eaa1270274325864101d6009c0f1464f8c9e16ac309460d8c1a424a952c0d701aa487c951c6770e914a863a8869d0e3501e6258821500f14a7e10f83f102d94a762d5863d0c254a6e2e9818aa45f13842f1922ea53303d40248569015548ce37a9232a2d70c64139916aa2b7207403e44c5821a13148ad529780ba02da94ad25105ed4a4e020807ca52300f40f480a8a4631d2c9188748a3e319fc8f852478d4e1ab43c344c5898a131c49581ff00b20cd4923528f86ca0eaa946c22904d913b627684eb0f0d4a2e46b8514a277025c1ab913aa513055c943c47707c545c604b835722e14a1689682c6a50746e42845281899213143e6527f8e621f9293ec5d7030d49ee138919924f344b416252778ef61efa93ac3b907c549ce29c808ea4e3162c299526f8aea240a936c071046603aa935c059016d49a63d787f30c8e1fa2933c03d0ad201ec932d17f0151498e413926191d6166292fc227098e49760d4826c917322e4259525b8ce21a3a92cc6f30e4a1bb2926c4ad08da49328efc07123bd495e3338688a4ab0d648b252538bfa0732928c10700b60cd405b524f84360722926c3c108c5492e24880eaa49308dc85a524782ae057c09183e2a48b1d2c3a492438cee1bba920c4d90a2948fe39380eaa47b047c0c5523b830a00d42955239848602a44158864a46f0b1c00b8516a45b163c9165235869e1a7c3a9871aa16b0dcc85a52338ce21bba918c6770d7545be8b78242a45f162c295522d8fc6487a915c569015148a603091a2a44f0f3c45088bb09650cf630c865886770cf419d87cca44b173c295522380121452910c5c102e544de4819136a367240c8d9521f86e61d2a90ec033057d486e0a582a30071210e2e9818890170514421880aa4331bbc338867f057d485e2708532a273136489c52158b7e1a6429952138fc61962908c27f057d483e410807ca41b1634270852ca4171e343c4844ca413203c44f52078d42481626c8516a40708cc900c11f030547fe1b983438b1a03aa19fc3430f960cfa8b5c34d22d60c028fec8e10b2547ee3f18373095947e608280b691eb00cc09483e5057d227647a889ca3ef208404051f38dee0d128f1c1e510e546fe8dd807ca37b230425a51b989ce13943c351b5843a240a8d6c05b067a02da8d5c07b225e45023edc3730fb612b28d3c7f30f5e191c3f2519787ee464e454889ea2b3017c8ac514d81e6011c18f914ca2ab45540c2515f8326450205ac059016945661f0815aa2ab1edc20e44238bae14aa20dc41b0efe108a8a7c2cb22be145a8a6c09322a944860359120a28f01ac8a650bb813246e2402c06d100925461099146929b03ec2c9494b8aea16624a4c3512325250604c91aa9273160c8a7493786b646fa49ac57b22b124ce04e90ba925f084c8f1492d842646b2494c213232d249e2b991b4924b024c8de407d80ce01f203fc06700fd01ee033807a839302540e442c580d60b12055c09301550c0604b8300839702540e541cd812a073228bc06d0a2d029e04980a68a8b02642a2451580da145228dc06d0a3514660368518859301ac16442cd80d60b32165c06b059505ce034817282df01a40b7417180d205c20b6c06902d9150e04c85428a8f02642a340a9812602a2056c09301590c0e04b83028a9302642a44921928224ca456c9411159241e4a0890691132534444491192722442438c93910e1210649c8840920725248d348039292200a46cc9491241230e4a488d89183230c46048a79186229a447c8c3111d2156461885491eb240c47a491d925a2472484c92d1211203e4a8880e922f254448b48b7916e24a248ac8b71229240645b890091d722dc47548cb916e232a47fc8ff124d244e47f891291fb249447e4869924a21a21dbc94b076d201e4a58806918f252c463486f929621ba3b8c9370ee1227649a8770901f24bc3b843b7913a0eda00cc80f0031202e4058018900f201c00c48039006006203cc0f700ce01e288fc06b223d450608d80692281462610891f2a1cf027c87350e3813e438a86fc78921bd154e05085528177026c05d46918f161a421f3c78d07cd0fa63c683e8a13b01cc84e4555814215522acc0a10ab10b6e03982da862b027c18a452d80ea14b20c1c071030506260388188831701c40c5408f80de023a059c09b016502e604d80b8830f01c40c3418580e20612347c78b0d1d1a5e3c586968d271e2c34946958f161a521f2c78d07c90fae3c683ea87c71e341f147bf8f121efa849c09d2125078e04e81e28a5f01d4297453180ea14c2295c0750a55068e0d19188a17b1e3485e50b989d242e2857c057215d4236039908c816b07fc05a51f58fe61f328c0c071044e06a40c14079a30201e2899c22700e2067c89951f3812a04540f381c8a3e319f401c43758e7a0dd28f7c8a5111b24b444651ed80b2450a8f5c071044e069c0c1515386a203f425883829103454c44051e980a2040c8a140b58136) (ReplayFast.packedGroup 6 0x154aa14c7b10fcd509e23687cca84b181c0e6448b84460d7c24554238432046c0b9542180d2088441d541f820a07e4059541d89e21e1a0cfc19f0309506e30790a2a8330d54166541780c21432a0ac12b0bbe062aa09c21f02e55046a0592690f2e128c323941116764dfca065411a8161e5c93484a30c4a329aa07c5890dc213c42aa540da81a187c30e8d70a81b36fc3118d8aa8171e546d986231afd502621784ce922f245c44f5407830a1092999c46726652abe5579407152605045ba54078272050c5734aaf955e2c9409d8c48a80b25844b5814312c5500ea01897b02822622a01c13b0272270aa00c071030a00b40754abd957a1b0c55d53ff88ce1f329fec72b27f71eb43f253f98f6e1e1a862c80121894fde215933ea7831ec424c93c0a7eb16ac309931f0bd145e63e587c322f14fce114935aa7e311249ec53ef8f960824935d26b040d4fb6337868ea7d71a443478063262d4fa628185050071478600f91e0a7cf120425a53e580ba02ea921c0a1013e490a9f1d03f20921b3c82753158f4e4f62485d31512154f8604d809f0dfa0ae41a35285a50a01f29efc8f10b8922be3d688aea7bb11bc1f14ffb863e3dfa7b8c0a1013a185a7b6cffb1ee215747b64ffb8ac215947fd53db8f4e1efa9ecc7fb0f7d4f5e13484d4931b18943138a20930f26343118986a7ab1be43e653b9813602749dc53d3828244329e8c90911494f3e157833ea79b026c04e820aa78b11cc04d809d27894f2e2be93c98e3e23fc41d53c7814202743208616a78b098c10453c38a821b4287ac7a321e94f063fa87e8a77f00f495bc579256d4eee3cb93baa1db43b44aa53bd813602748028f7303de3e729ddc3f90f7a20644a353038f1a4c0a8f3c0a1013a479a9dcc47304b608229dbd19307f14ed604d809d04ba0822996c47126594ece897816ca7630a241458786a75f1e1c1458462a75b025c1a6883aa75701ac1388802a753046c46853a782be156a9d2c0990af6240a9d1c35b0446459214dc27105354e860a883eaa73f01649cec107065602da9cdc7990fa94e660869397845203aa9cac10d272708ac07553918b1a14c29c7c4b5271b22ec45e88a1127e423a9bbc055011d38062f6822904da4ddc2f5865d1c021ebc9a84e01845219749bf844d077611dc25680db01c20dbc1b2836b08c607dc0ea83e905620a8c1598039271a38043b2c7fd0ec938067008d4d1a924e2e3638d549a9b1b143618d4c9c034e2c700861d1ba54e363d986790d6d4e2e6a786c11ac14e2630e8e06929f253c49d53878c3a35029c2c6231b554e0e6b9861f1b814e0669886c51a694dde114826d23f64dfc2f59376a6ff16ac97a537784520dcc25687af23f61f6c2f6844d077609b423b847b04724ddc499937f25ce4df42c6873b0e7e4e041f481a3029607dc0a981b30bd2118c2d6908d00720bd418383aaa70311dc3c682290fb61f3415582b30dfd4dfe4ef89f926de29529bbc22908ee0dcc25693770e624dfc9be537b8cd21a229bbc22906e612b43d784770f1a1f6c3e691fb26ee1bf437a82b307564dec1f4937d03ee06cc39f8463211a0bd29bbc22908ee1e343ed87cd06e612b49bb8463013a07dc1f482ab0dfe1cec075937f8c3a283a9bed35b01d60274231537b80e201cc03a80e30bd21d1c3c086baa6f315842ae8f58a6ef08a436e86ff06620cb41f481b305ea01cc846873f26b54dd66de93738c3e35ba9b8c6231b194dbe4779090a54f4a9c28a476b820a3d7a1fec573256614621fac3f50ed60ff29afc4bf07da07049af536d86320bfa8b5c6cf22d54dae01e856101514da63038542a6cf017c0ad53658d620b6a9b1c85d105e02a29b0c219023607229afc3bb0bda11328bfd17f014d4d76367871ca6b7027c1b580eaa6b3044c08d8f48a6af02dc37e850ca6ab201c40f48d180d223428ddd1bb05fd4d4e0318038a6a31fcc3f2534f821206fc047534d8cf21ed43c3534b81ae03543f1874891030d341c1888105fd4d261a6827306320c029a3c5810d3a145a9a2c22d024e062a9a1c5cf2683162c298531f8b0a4c7a8a8c21322a205c299fc3b908ee0f9299ec6d308f60bf422e533b88ae493299cc5eb0a114cde19c9335820e02da999c48d26630f0422e462f8c5e1c4c3e9532f8b1e4292222c44507c94cb61cb84d4a657053c1f2532985560f8a993c7ab2205057e2d5861482b3057c00f8158a64b1c143ea532386d612b2990c6f30f994c7e274852ca63b1fdc3e6531b8eda1a22287c6f90ecd141e28380230a1d4c6602e931789c6142298ac8a7079d4c4e1dd84628c1318b4304531185720fa2987c7b70bd14c363db841ea6171ffc1d28760a6131ff43e65307875e12041fc53058f021a44347806309ca1422981c46f0f994c061dc83e6a5ff11bc1f252fd8616432236ac7050da94bee33886e8a5f3098c26752f788f6117a97ac1d90c294bce3e587c50ebd4bc63ff83a509a94bbe49e87bca5d74bac1e852ed8cea19cc01c52eb8ed61ef21d0c099012e1b521c7c38f07414ba623587cca5cf1ccc39892e5a5ba198a971c73301d54b863ca92df8f7a23be47784b4a5bb098412880ea949b0dfc1914a319462188c52652db85660f8a96cc47b09694b5e3ba86e8a5ab0c2c37552d386161172968c27d06294b3e04c8097258d4b361cb84cca597))) (q (ReplayFast.packedGroup 6 0x56162c48748ab071e6438487d2ab030be419482f6aaff43a41ea4c0f983a1204607557d8e0a1c3c6aa557b82d23fd2abcc7050e1e374254ec14302822a72abbc6bd127955d601c83c92ae716bc3c355718f4a49faab7d27f0fe2559aab6c5af02fe4c3aab5c10123654c763c4931caad31ff433155678ee61f32ab2c4ad036a10824a7c94f0f79558e1cb8348a93b52748484957923a255c3ea5099a1324242ab0cfb91f8a1f447e14921875e248448d555f8e124e6aaaec22501d5556e1578694aab30abc34b555796b61b1c5ac5555855e1a42aa9c36d0ec955463d287e8aa9f04840ae554d86da1d22a1bc0fb286d4a6e11a929aa4370ac490d513b843644ea8b8c21b22e123d608f88f4a9e31624a78523981e248e2a25c0fb28954e8e03593a287fb03ec1fe52a18b024a82849c231212554163ca9504a16b026c85a54e98dee53a2a5cc0472971509610e9424a7171b0c9c5522b81ea48aa9ccc365273118262d28608aa971ff43b3526781ea499a4a5c0ff1295252607e8948928315e44a04939844624e249ac06d126953d62b894f4aa9308c4a6b532b88ee4caaa63c045298d067e113819ea87f049ca1f536586e24d92aa3c48121f947ee11b91faa4bf043492f492f80d224ba492c0ef1249435e23390d6aa431fd4a90551f8776547a97dc6f525f54f8623a93e0a7ef053c9fb53fd8fe24ff2873c6e321cd43ce3f790f2aa8b1b7c199952faa5e54fc05b554380b60afaaa0d1490aaa13bc97a553f8042008ca9ec31501d21552a9dc7c30fca1fac3be84590c2954e63528804aa6f076430b55358f9654ce0ec95318c2a1e14231552f81aa035c18a80370aa954b62c7836d01d554ae2c585cf257954a63bf845caa4f0a5c19249b3aa4e26c437a89b2aa4f1bf437b8a7aaa4b0f0420e552389261f9aa90c4992851547e234845caa3b4ad4164551b8f061aeaa8cc6710dea1a42a8bc1932381545607c8804aa271e142105511a25e01ea700c4bf1c0101e60ca803f00f1543e1dd846908bd543618c9152aa1716241b686e50e8d201695a8804a83309d4a0c46518ca2057aa84c7f30fd12d8e30e8b62aa0f13dc9bd55058b3e171a5b1c6250c462d8aa81c79f0f2a1e6c70f55018f6e1ed429754ffa9fe35643818d5ea9ff1c243828d5295ab19bc35a4ad195aa1b1456854fd88c60ca486c4d4f8d821b1c6ab4d4d9a9e35346a454ef807a53ba85ac06f020642d2a7dc27106b60b12a7cc787237253de33d8038a9eb136c2ae8542a9e712b42338462a9e31b949d350e38506438aa77c0ef22fe01eaa76c04f0d0e13f2a75c12722e5529623c87fd29491d1613d82da8e871d0c0748744a9d30c2c1a054e784b611cc3fa84cea9cb3edc78482eb1f55538e1a881010eae461aa70d0c504d950e63529438a9bf20b4438829ca9bb1ddc3b985e8a9b718542ad5109a2121f4a91cc045247153660f88242a9af183c0f154d585fe221c9d650818b921e1a83dc5b50f0d4186840907b0d9e4182a69c221229b17040b7429b863e09c41a7914d29a612bc416887110ee0a6c16283cb07da1132a69c31f014d53464b5862312d1533e1bf84b8a99b0ba434854cb843e4702a64c82b014d52ee10980f72975531e0f780f1015148e60f79238a98b1f0c33154c380ea01cc3d986baa98301bc013801b0f1a38ac0dd815aa97f009c00d815ca97b0fc449454bb832645bc03d54b9863e02aaa5bc6f927d952d61f69146a96723b42de54b184e20b12a57c1f9228552b603a80710f021dec2f454ab8e1212049cd54a981c2037c40087f30959529e13a9120a2bb0d548ae54a58df61f32a51ca6713fa0dfc4d654a183b20f0422f545d8f625172a4fc7b728b5527649e88a121ed526e307942a84f309e413b880ea933234c8b090bf22ca00340b754978cde1a428e0c35b238152563ff93fe8d7b22841ea46b98d7a1dec35c50038426400aa49c0110a3552463c887d2a2a30fc41ad9150a91f09c4a2354618f5a5182a45c0e30056522aa46c4dd0a854ea610c93a8a9171bcc2aa5489886e51ba95ac017000e4ad2a43c6f90d1d521627e88c7103d51d6038806f28e9520e40e88cd0a29520695c80a8a18f1bf486344338f5610cc9ec547f8dfa1f32a3ed199103a0b0c4815227875e489a954c4d9255151ee8d08384a8f311ec21252a38d764a8c35e5475a8e251d4784807100de51de0c78f16a8eb01c4a38806f1e4951ce013801b02ae11dc0ad5471a8e2064c0ca8f94a8e33e8c0c88fd09e3b0b3442581729e1b3c740c78f0ca05f064c817546f80e601c43d583c1084151b6259946b9182256aa34c46d28cf0764103546591420f42a31c6a11f313e6e0c981951f35518603a80730e561af2a2fc493280b119c2685403a8065012a2ec07300e2128ca2dc3c1084951660b489eaa8af01d4038806f1fda3cec0c99028a8ab01cc03883b90841514e038806f1fe23cfc0c9902ca8a3112c86f544f80ea01cca26c66f0d75437e3d290dea897208c4698515001201eaa24c6e50dce1ad2243c215090d511e1a79120900b201416354458f021e141465443862a0f04a20c46b08bd50fe116943d8bae06bc0c2543b84e250e61ae82c6a86f164c907d20f11c950d60288103011d50ce2c6852ca86319dc378527f8fe249faa17c7370cee1ad2a16c0d701aa1f8c3a6542b89c6) (q (ReplayFast.packedGroup 6 0x2dd45bb86c316f91af65c995cc8adb0f4c19086fb2c025724a9d83210df658041e986bd16fe15b45be85f516a115b637c8b750cd21bec58b82972b7e522c3e3853f0ada1b0c5bb953f2c0e2cd438083af0da2245c1e7456d8df22dd437d87cb0f8e1f0c29f8b450d862d445bb856d05fa54c4331861103be17dc11c826d2b42035c59a95b70aa9578e2e08f608d7b1af41e986271ae617d468c46bdaa760f4c19086f92bc6189c59c8d750f220a5c68c85f70f7a2b6449e81390d79578e37d95d38c4e2f42a9dc3210df658041e9931b986a189c59143d386420f4ca9a87c30f8e423c312931b16db188c5b6531ba7fa522c050931b0c46574aa9ad5352a821624a9d55d38d862d9a98dc6f92ade1f0ca9a92e72a75423e3d295512ae21f942aa940f09de185422b878687a70c8437d960107a618943118b6887a7188c1e9491b922623521e9d60b2c0a0c8437d96010c4a0f4c5b685f5169d0f4e29f86f926360f4c5b2829716de1be45b286690df614fc84795e312362ccc36887012bf50f4e37c8b65052e1f0c5b395d3123643a41e983af0d862ccc21b8b6ca6370504546931b0bf22db298dcb65052e2dbc3c8931aac170c8437d96010c461becb04c6251629581e1d28764ac0b0c8437d96012c07188c3128b20aa7f1ed405095df26661844a9f93b12b6e00e2b00c1b52a6957fe3118c3aabfb188c61e4c458c463112afdd5b52b2557e60ef84a70c2a1df43f455f7995232843618ca2a5b308e496c55f5875e1e8440755f3874e1d9aaf8c7910f7a251c46084b906ee1d9aaf7c3a509994f469e883d4a30b46143b355eda8da56528c6d18d0ecd57ae1e095e98f6a1082af3c0e504d9578e33483af0f3a54f4452889f1212203c2db937aab8f0504545531b8f7a24f448288a107aa0f3c2dd931aab7b0a5c885d10b212145d61d79174a3a70e9c07551cd8f7a24f448288a126f616ec1ea4b7988da0764ade4b618fee10da490d0e32a49223e1b6845c8d130e9c8e944378f5610dc3df4321ab8e14fc19087f127fa56e45b089210d12223c58b8b7916ee2cd45ba8b23052e19aca9e88a5123a1b44361870116fa2c6e3d287e4911f571c1908b610fe224843448b1b2b921fc4adc853f17262ce4313866917a2322c4478d7297274ff459c86270d8635b259cc6271ad52c6e19087f112421a243138c348d13571c1908b610fe256e49fe8625239a578c5b48b1b17262ce45c584f7052e199c1d7890b0d11578e29f87f12b722d84af387f12ade188c3348b1516662db4447c297075e1e9444783ceaadf188c5b251cd96c2188c5904b6188da55bcaa0488f914a24743f287010da10c863fe8921064211461d2954a8643571c190953308a2223c5ba95c90a7e2d845a2488f8ffa2484ae3832108a2189c61a8bd12a66572429f8d6b0cd22d84ae593332bc6229448e888e96c319a43fe954b0ebe55a41bb8701047247343684451aa66188c3128b210ffa1144490d58b2baa1552228d5330c4a188c5b78b690a7e2d9433495e916da1e2498e95d70aaa13bc27885ed0c2a2d84228859f0f361e1c3d587a716662484ae955e98c4a579e3118b650cd21ff4847891b0da21c043af55e580b602eaaf1cd6b2aca322aaedc3770ec9574e5b7890716cd559614b953d875e0f3a447c88f0da154ce2369532a83b13bca0e530ba92e1ae416e8764923f0a5c1ea49078cd61c3c368488f8e024c2a229c2392ad10c86ae3853f05fa54f4ae98453064257940da856d16f106d6a9e953f2a5e438c050954108da07649bf820901d2039c2a582810c2a082c87582890efa056c0cf81b504b657a22b6cb1716be2dd414b92c71236247c483888f26f615b4192432183ca189cae48bd1186a35ac9638297123e223c19083772a95114e22986230c4a578cab295db16d1578e5b695db88da07643fe95bd8c2a1ddc3e655658a7e0bf4ae3952f2a7e54f4ae986230c4a576c963891b0f7655943ff95e32b795596a97953f2a7a188c31295e721c60284847954108da07649bf820901d2039c2a582810c2a082c87582890efa056c0cf9564abd31084256508f927e43a43128623162a0a5c84755dbabb62d92af3d5db16415796ae3953d2a7e54bcaed8b22abc707649ff87770c2957862c480eaabbf119c1e0848d08bd57763da9524abb711b40ec820b0412576612e815a88a7575c2aa84ef263a114c30a55d78fee57562c4875eaa7b00cc01a953caba754fcac5855505160a02ae8c05b2285573e5be95cd8c4e35caae5cce90c4e2d12ae4cd6f0c4e2de2ae3c39b2a9557169e883d2ab870b5435d439f873e1d9a451c481114547368e6891eab8316243b155bf8b66078430a55bd927e2db48808b6eab771dfc86b55b989461ec43f455b787824d32adac4e90b0a15528ded1bd12b5556e271955aaa5354a43f455b3993e12046e155b1a192117411781e2a2170ebc88555af8f5e1e1aab1c4712ac556b6abb87bc8edb1db436b55ab8d8e30baad4c0e70959569e3638d5cab4b10bc20d55a38fde5542ad0c48126dd567e01a802302b556761d783d2ab3708e425a55998f121fe43e655978b5a00e28c1d1830f7956563ce84810fa9093612680eaab270b5435c559183a20822ac7c7f327f556363d686beab1713c4271868e85170a2c13e8690ab13107cac3c22d024e078a451c8a321ed) (ReplayFast.packedGroup 6 0x169431685c50fae0584a3c570988f65c1e0ec845eadff1e4423681d908be118c23d82fd2dfd5c163cd81692a8e5c0e4ac85c4ae035bd45f542ff8cd21b4496382fd06b2117423d968304ea0bfc44188770d8645724a7c791129d2fc621795ee97632f8c5d88bf10b3e54eaaf7c7ff2bdd5bfe3de96fd927a24ec48c9097258e443c29f86290c2d58f69c7963d2b5932feade8cbe9217242c9bd5209852e0ebc90456fb85460ac401c56f98f6a0b5433c851f0d752ff686c81f707c92ea65fe85a117512ede29086ba97532ea4a9d8bb6adef12b41b9836f0d715bc623681d92de15bd622392f0ade716b49a656f1a1b210a485e56ef8c3e365ab76d17d0b255bae4618828a9ab0d34a6a56e982021d541a9911aaa771e5ca9d56e7874e1d92af6c4810e0a57b2479c3d111e61712b72c0cd11fa18d2a36c37f28d9599e23680332ccd58a62369628adc718b4aa352098f464824a9e56e1875e05041e8521d80be4872b6fc44926295b76aa390f92a79255e4ab96db8cd21b4aabfc2972afe0c929d7d3af2c4d06d60ec81b50c2d5b666fc861d1b9121464508850adaf1fbc879858f2aa10d0e03a8342adab110c86f56d389da14cab68c6ff0f995ade01080332d6d5b3e10382092d9b01640ad509ba1361ef2b65c5ad05515b260958186ad8f1eb43f356c58b5a56bab61c3bb2d83110499556bf887a4caa96dc44325b55af61598692ad7716b43c356b982a60af41f456b782b647e2b5ac44925e15ace8fc96b180ba082a225c44b0f7d56ce6df8be319ea1c14ad956afa7d21a3ab56c7052b295aae27686baac534c8c069822927dd4c8e231932308bd466e28286928bbb07048cd44398fde11b41e084a32c5258e4adc90f30872439c2ee95aead530df41bc80ccad4f0d8422e56a58e0a1e743e9565b8926596ab51c4ad21d55a862c38554ad3f1e443829108ad3b16acb22569b85fa1b4ab4cc7310ebd5a363d9968cad2f0b3c35d56958cde1a4ab49c3af07f15a463da968cad1f1be4a4b568d8a461aea8fcc20723f2082ab45c021006e1422b44c05705e95a1e15a8696ad0b22a41609683875e1e5c1fb564181b25902b40c09d004a59aab3fd66508b959f629586b8acf702740179626acf3075486c56778b0e162458d56758cd61c0c3695673899e0ba4268567188da589c103820b0042097c05b566f8452081ab36c0b7041959ae22f8461013e5992b34c09d013e1182b33c1d52c4d59961e383c90071596e230845f013e1dfcb2d55bbab76595ab31c493099d59861bf84b2acbf0d8418a565d856a1a4ab2dc7f5092643ac230965986da1f9ab14c3c109461ec4b148424a25705148958242acaf1fd424987e8acab138c2aa56538f224432b28c70529214e6e3c583c70cea1e1a99ec66b0e1e4cf49cd564f84be1342b26c7b505aa19bc35b564b8df24c72b24d46d0fa9591e3169490ac8b1aec35b96438b1a14aab20c0e5046e43aaad9cc9f06fe56ccaf6563fab2a1204a3644398f560f04236845d08be438c0e881d508710c8e236888b117a12cc25c847b0472117410682fd01460c8aabfd57f111558f60998239040d58ee1e084a308bd58e61e084a308b953e63d694f892434ccc246892091e722844794b1b8fde2c6ab1bcd5b0d8e352ab1ac37f052e489ab19c1f703c558c60c185e8ac5f1bec9744439884a549421c8184914704e411e88a2ac5b0b9435c562b8f6a19ec3c35629a1c61172b10c7810efa5882b13c46308be0dac18a5625875e4432b11c2e50ec9588616b86beac3f1e0c22e561d80c2142ab0dc13321ed586633a82a50d2155de3de828f2aed581e3d98786abef10d48474ab7a7a24dea2acc6f92b150c861908ab70ab24dd2adbc70f120e44949cd45598642156455b85f51a5a21ee30f8d188ab31564190887b22914e0e30f8b5e922f322c30f8c9e90f71624b0345598ab22adc19096128ab315643f88321122e156455b83210fe256e49fe91490b1221ec23d93832ad257dc11c936e8ab30c842ac86f92b6d156655b83210ab2584e67a95f18c3e33a22acc321156e15649c155c1895a11722acd61306422adc3fe90d30a7e45242ac858909e258543c886c32c2e55a411c87bd127a251c48c88c1258e12e425a82fd06ee11ecae087cb2be1585e6dd861f1ad958566e1861f1ae9584e1908ab72c2336e4b07c61f1ad558361e08464ac17120491356018c3e35caab8cc472363187c61a4ab7956e46c4b0083212ae245228d8c7f10642124c8d887eaac0b18945a4560186422adcb0091489bcb167c6f256018b1221ec23d87f12b7255a411c861d0c46323c676936f1b19245e37c8916956f0c8455b85f52bf7188c30e8d1cab9b18743118d84a663188caeb4ab7ab9a0c8455b87c30f961bec37c91492ad2572411c80e90ab200dc18a861d0c462d8c6c68bd51b0a449c14b8ced2b424e3c9988c8eabe311743bf86b4abbb0504ad655d58c3a188c6c44ab7abaa0c8455b55d78c3a2f52aeac3210ffa572430e862316c655a46c6823904c657c467655cd86422e4e30e8b92ab9318743118d8eab6f562c2ac533188f64cc2a9fc70f0f321f4aa9dc3af25df24c4977508f85aa57725c9c62318712adeaeb9148922f562caea855a8d7b00cc18a456d82762ada1e9c7730eea1ad2190c3210f861f1c37c83d30ada4ff484795350d7a)))) (q (q (ReplayFast.packedGroup 6 0x5aac5f14563ae2a38221dace2318150c8e21c81b507820eecb1e877908da1bfc3e687f31b7a1b1cad98beb0bfe329a0dacc0518ea0c8c1da8563036a57522b1c7fd08da1e343e695352ba90ed61da81b526e90ed63fe846d0f1a1f341da81d926e90ed62368fea864731d4602843906460ed40da93310872301463a8323076a06d4ae487912e162e4a1dac7fd2cce11b4b3d878d0f9a158ca9a83b50c3a188c6c78a270f221ef449e893b0852246484b83e3267a5bec68e96f91b0d0ed699886230c3a19a46c78a29144a323c1da96c115b5158e3fe878d08da1f34a9a861d0c4633b2191cc75180a10e467481b52c2631c421c83232362187cb0a8a1f0c5e34642f58d66864719a46238dc3052e1e443de95ad127a24fc099890512320c8c9bd83770eca35a438085630da1584e67481b52c2517fe334861f2c2a17fc61a56ab988e56f464f563d983e2eecade8c78836b11b40ec81b526e74dcc9914ce98ffa11b4b3d878d0f9a33a4a9a963d2dfa1e34236861f2c2a28743c887bd127a24ec2148919212e0f8c1f2933d2436585c33c87b505aa5aaab7ec46d1b8628f43c887bd127a24ec2148919212e0f8c1f2933d243634b4b7c8dbaac7b5bf4b1e861f191558f6848963d2c295bf66e18c9f2ce34244b1ed0fb12760ddc84b95950e021d92a9ac46d03b23fae86c845f1fd60f8a674cd0119d25bfcb944c5d8c3a2fde5fb8c5ca3a731345f4cbe92b7a329263ac43918ea3012711c61f186a0a5c8858c8a9c13311c5f1829722161b0c64f8dbb1c07128c4574c75aa6a11b4b3d8c750c3a5c4c3118a2718721b0c6c34c7588da54d4b3d97131c06187c50e8c749c075c4c51e8c7598721b0cb0b4c39a7fa1cac457864b0eca12948e94c05887230e46028e232e5e5cacb1e8e0318ea0a5c30e91cd0f223822711cc05187210e4b9794112e5658f47118e038c3a380ab1ec61d17f1388eb858c758c3a317a638cbe31817187c5e84c05987210e423681d92a6a5b7422f84632ce211ec17e80a32c7a5cbc6059101127a5bf44448c712a4e3012605cc751816388c6f982970f2a4732b97c6c7087158f6b5186c71bba2fac62782970f2258f261cc43918725cb6b96861d0c461b1c6c5572d8d8e5cae6df861f1ae15ca630f8cf4ad535bec1f143b58f221ef44a388c1127623c44549097127a568424095472b2a5c8c11f823b0e2a1c4cb54883b11fa44a431a859f02d224c4a8283f5076a50e2b91c481096543ee24090faad471b1c67e50e58b4a439287dc813212130e6236967b03b254d486c845f08c60f8c1b5937308525a8a21cc46d18721e143bc83c9077610e487d87fd0f9a5c8c6b785dd83b21864a4593c504c611b40ec92f50c8618fcb6785dd22715c9e24984d10eb61f9ab91c77908da1ff43e687852e4657646b75723ae2a35bab8fc64727f943ee61c84390ef211b437f87cd1ade36f640087f307821e1423681d925ea1864321863f0cbe02842aa82092d46008c6bbc0d5016d10e62f6846d2b321bfc6de843908da5664aec90fb2baa11b4acc843921f657641dd861d1aed43ee2fa846d2b32576487d8d2c88731e14b8a8438abb30f041dd83c90f0a11b40ec92f50c32190c31f80a12d46155406a802327de57648fc4c3f987e188c6265571972655c2b8ec01d02b64f32b8ac64125e95c462499268987330e42f697059ade5b7631e937ead6f302414b8c72ace3599c23696270412082c01095d8ac531e743b8c4812e3917fe14b879d2aca5b741d788a70bfe1dc2ad9d5b31b853626400826308da589c23182092d6e00849ce85dd09a930e661c8d892c5259c4b78c1d91add59c6400826308da4364b1384632ce20824010939d09aa06ec86896b6ac5335bc23681d926e64c8cb7881b588da0764b13802123f2118c87180372d6e06d431f8555034a06ec30c877d084155063118da6a6e7039c3219209aa8254da7f5c4292c51362623695990dfe36246dec2632d6936267f5971f03b2362430e93729b1336243118dbc9fd75c7c0ec8feb1aee187487dc5f510f535de6bb86690ff25c5421b859f0c462e4c5ea9209191d3faeb8f81d903a2599c87d81852e465c9c7f597050c3a187c6b357058c3a1694316861f19162b64b828ce89fd73fac6bbcdad0c4635da7f5d0fb2e2a188c56d8c8f02d217d428397111fd55c9eb8f81d92e4b5724b0a57238ff21eac21687beae4357246e1571f88da566486c845f2c4e58a42fc96b7085a0f8ab20c46d03a25902b8ec70506fe5922b8dc629224d3fae2218feaae3312048de9594ae2f236c471537181ae196261cd535187235be6b7861d2c0135be9b88dc0987354d421cc789087230e430e861f1ade2f446458d670cd2169490496d5186930e63c484392e2a188c6c48c8f1aee2f54334859f24125b5461c57158bea34b2b89c46d094e074422f571189ee3472b87c7f325ce1f92b2cc5a10b4a36d2ae2c4a52cb21172a9ac7f30c8254dca9a8b789973438ca8f4bf7997256f45fb52ef852e57149bd51398ffe0ea426a4ba997522fba887c5a125dd18be31685a5052e1e4433487bd2b5a24f449d893f02662414498909711e20c8c9bd83b1076618bc88785c306f20df4026848500da44e2b86c7b30f0e53de33c94f6a80f599c236845d08be438c0e89406ad2f19ecb4b570b852e4732a3cc8f1212e) (q (ReplayFast.packedGroup 6 0x37ba5f4c46f17d15ae623b96b8a24f200489355598dfa556285ac237216953a623594e8a97303cca5c55518fde5542b5dc6fd2d7556ce23495b2833f047c0cf429b81de0a6aa3ec06b28f94b9e3f892e6a2a301ac8a853cb81324f2a8a5c06922954aae10a92aaa93301a4a4c575f842654d2baec04300f54a9e0c9944b217e24b400a8005254d4ea604a93a8873b1c8c2aa438d873a0e3407557478fe65d1a86dc06121b6055aaa8c7a50fca0dccaa8532988ea4ca2badc7ad0e821f9abacc68f2c324fa2babc0610a115d563268662aea70c1423057518fce0db4ae28461025a078aba7c13922194b8e39892e2ae9b1334ba5c36727295d2624e849b01d545e63f9849b0fce0d9c8bc57478c82198ab31c4672cc546368c6875eacbb0f141e187b5289e19bcb7c93e92cba426aba2c0d501ae1d22ba1c0e501ce1d22ba0c09d01421862b9fc7c50ecd5cf60bf8420ae77107c16f8424ae7315ec303948cae6f05d4210573587261cbc3b257338efa1dfc098573187261ca43b2568188da027404f80d901b64934b4054778f6a0b54b224cf588e6098c9784ceda8ee33b43118cf4945718743118a2aae5f1a5c34886730a114efe07793beae5306540c78f14ae4f216440f571d835e106ab80c6af0f0d5bfe239826304195bf630986190c9e08c407556d18f6a1aeab65c78b0df2599ab5dc675054e1a42b55c20d041204849b3569d80c2056ab3ec03903aa59aaa81c7b72d753186a818c60acb311dc1068209029659629a6c3b9269959ee39486eaabe318f40af54778c3a57c2a38d4711e4a51dc784566788da4c22ab9c7b32ae5596604e8038a0bb1f1410650378df21a427fdd05d1ff640daaaac0a12aa958f611b845eac2b11dc0ea814b04154fe684d93f8ac271df4b4e4c7183ae31c29fcc5ab27f157665e3967cabab0d841b386eaab9308b40c2522b809248aaad9c3bb07c9556e1168127030555562718038916b1c7445b88b4aa6b044c0b745598ab2154aa4ac4ef0aa551e6210841d281308cc0c2537b8f164c3c3c591112d954dc60699370a6eb0dcc3a641cf839e081c1138130a60f1e7498353318b824ea2987c3b927f145568aa841aa53716cc0eb929b2d42186294dc6130c2a15540eb82809bcb59646f28dc0a32754f48c9930683a7074c30a524b8f6a426c3c351d3807e01ea8d8d29b03894696210917182561e1a888c7b72ae5443e34887830ce619d41f49109829600e2877c3bd077e00e284dc3c32135100e2018786a1cb035406b874ca1370f1401c503d8f22426a7f5c7912211388e3db85af078a1e1a704c7b7222137ce0bd841a9bdf053c1f54dc38f0a10720c0c181261d36f645689549b1f048c09287869b131e9c35d4259878a1072126c259049933a633886f72aa932fe13a917098eb02bc1044c718b661852630c7931bdd317623c86710dee0c2c3758c5d18e20764a98846106e61f8c11b924c98bb19c437b830b0dd61bbc2c480a108f21e2c62e8c610efe31c40ec953108c25254924944f245931c618586710dee1bbc37585892ab6154a247c48f249531ae37b90c498c3028423c90c908ba07440ec848f01d600ac2a94c5d88f202bc1ce834497fb11b45fe83e2982b16c42aa4c058c3a35125fbc02d2e392f1e3d986b697631e443ca8df297531e443cb8cd0974b4d141034ba38d861b1c6354a2583b21862482c25103ee4c8a317c7552365181637f95988bff2be430f8ae28bbb035406984ac8ac70dbc1784439a06e40f4367903886470be49bb82f285ff1e6ca3c41b5836a0c8c2ff81b506462fdc2ee82ff0ac610e22eec80108da30143c28779079217743e64323836a313417f81b5100210e4236862f0646474c6028c5c872b18b487242ff8cd206d44008263087211b417f8785075a1de43bf83c907760f043e683952e4e17744828a2517521e448878604944b18745c995bd144924161e483bb100211b43bc87cd0efe098cb93874f07822414b8083a52d9e115c2684395836a200423682ff06471de4b6842ff8cd206d44008263087211b45fb8c0506460e542ff8c1517520bfc30e86058cd22e945d885eb178d0bfe3c8866917c62e8c5d7953b0f7a0e9449e893b09a2246484b88a908f60bfc30287d6982b0e5460289050c3a31843c88c712e163052638d5bd1725318665f8c608bff2004131846d0bfd24164828c0b8f222004131846d074a13443de847b1276425cb8d87d6920b314cade8caa8bff12348d24323836a2fdc6028439189a302c4828c05189a302c30e83232b7a17fa605cc0b0d8e2faa626c80104c611b424694089817302c3638ca6981756f43638c4e980b07646c44bf7836a098c2368be90c5d0e569e2880104c611b4b89849308ba13441ca8315224e00a48774be988764bc2317c1b5076b200437f930286471b1c65d41b5864606d41e083bb08720ed43178562876b10e40da83bb07820c8c1da856397ee158c30e8be88ac718746264323864606d41e083bb0872158c3178b93180a0a5c9984c05a216289e30e8a258c46323a317c77908da1ff43e687852e2a57622b1c323036a0f041dd84390ac618bc30e85fe8c5f18bc482c61d0d8e2fe2317c29722161b1c30e8cba8bff1b1c62f4563836a0ed63bc846d0dfe36f43e64323836a0f041dd87790f0a10e423683230ffa1f341da85632bb2) (ReplayFast.packedGroup 6 0x118c1ec83c902b55f8e3e58208ae0746848cc47d78f365c0c3eb512b8226084c89557d98e0a1b4aaa4c6f70616118422e8783025a552437750058b1e5f127b9d7d9200a3dcabf0c121024a1852befc42924e95f7639192acafb71f2410357d983de3dca835d06b0d42410abebc35b0595370e3be8dc2afab0d3cbe9c6a117a15f463d996972f5600e2be7c6e5062954e62c09538a90b010c26d8565290a5f2abe6c31d0aca10b2be5c0ef00f95f263a187470b1e1fa2be3c42f05aa0bca841d46b27cd416684190510d3a4162841c6a10d3e420a7b9cf7503ce3dca802c1ed2009537e023831f29be52e2be2c3730e91225e1238869112d5f0e08d816eaf83046c0e5430f8e720c3c37557b988e60822a4dc587293552ee01e94baa34346841c1513586a244d2bdbc6a110095e2e26e85790a2d5ca601e807aab932f340528d269f2708d40c44f079f265ca4783488184e60c644405465831e3d5288ec097069a0c6488e540780ae14ec04752f3919620c293bc6fd0d1d438623c86f72b312f7609395c897b7014c0ad4bd98312061c069801f011d2f5e2c284e90a652f4e34f943b10fa24543644bd1a586145c5dcc011175b005c8904ba18dea5e2a58ac5830e412a86034806b07f526a622395ee934b190430a49a3823e061a342c233031116a60a09464885b26944d4927717be16a45ee86c70d8a2f5c5e08bd90f1619bc3428693051e0a9415a842d175a0b543da96f92cba00e48d2843525e510b693b8bdf0b522f743638bd70d8a2f64342866f0d260a3c216910b17411a1693b8bdf2f6e2f022d4cbc124ee2f7cbdc8bd30f2a10b45d089a7134617dc55086851772425449e893b128e23b447888c125e61ff42d48377097208e4331862917a2167c0a085c50b8616f4886816309b2013c34384fd076243822d4c5f725e60a3c93b8bdf085a2e8455097b9134a26a4aa587650de61be43808bdb17ae19a4361829905262f642d4872b175a2f8416a87b52df20bd4be0903d010a2c5423d909b280d5f063128bd0af7f03e4a3d807ca5e749dc5ef97b917a62a842168ba10f2a4bccad64685874a1ffc342850f17ad1a161d2927717be17dc55089a513521b0c5ec8685175a10bc16a87b52df20be417980552136123420e4685a4ee2f7c361842d17425efc14c82930d0a16a6bdc8bd302d210b45d083af24ee2f7c3ca89a7134642549dd893b11520fec1ad82c710ea54ec2d385a9100d5efe2168ba124ee442c5ef57b797a213d4bdc8bd3085a2e84bdb88178b3e05042de881721295ef62cf953b0d0a442a8eec06323ba0afabddc25b08e65bd2704d7ab21363822bdcc5eb17815ed6147910aaf63018c15f52f382822f4296dc72d0d6d10b62168bdf24ef17d45e0509988860acc84c83e30f961f1493b8690a1331dfc3c187bf0f861a42216c9a5135210b45ec86c30d8a2f5c5e08bdd05661be4a8c90a12c32141428193e917a218743128bd525362c52216c42d175a4b6c5eb86c717ba2f0484c97b117720a8c15897b525e65ede2fb8aa0a5e726944d487fd2e6a4bcc3b2875f05ba0ba437986b917b60c54291851f2b6a2f4c01c816911ea3fbc7fa86cf1fcd5ed6380872b17c25ece240903caf6326944d4846f074a2fa421d95ef04521d94396872f04d603aa84cd0991772575e1dd90d0a1332eb4aeb90990f5a2f8424097b12a8e18a43fe90910eca198c4a383770472230425b55d7975a575c5e890911276425c47897b10d6a14442918bd32a0a05a485e844115415ec6380872b2b2a2f82aebd5d717a15eb623483e8abaf19dc5eb81b52c114b6e2168bad0f1a26944d482b30cde1a4c34884f50f962f04282850321de2f441f48133212224f447685bd0b3a167c3c387b317a510b6aeb8bdf085a1eac3df87c524ea441402f97ad17ba0ee44d289a925b62f5c3608bc117b25be416a96fb11ea1082aebc3b908525ec4aeb8bd8af6310a41dc89a513521ed416a84212f5e2f04b7c90bd05625bec23488f4af5f0acc33783e30f961a42bd6c42d22055eae33c85270d75575e4d289a90d861b145eb8bc117ba0acca8c86f907ce1a4434b961927d204845e895d72f531e0430a861909e25a82bd3c5870aa54d363c6934caf4b157c3ac57a38cee1ada129c253092e132abcec46f2f395e862a88612af3f109c882579d884e49d2bcdc0632aa9464e3ce9192aa2b0d3ca8a50ed8f3a43b487e51d1820247428d7c067235d5e6608083850b2a23ac44d5797807e04540f380f72f2b072cb93807aaf271574a765791813e0da4075578f8af2137428a522184424882bc6c6e52a993e4e0ca81931f255e2e33886eaaeff1c9437551758f2e5dfc8ba578988f65d9abc3c82300f55e1646484fcaf0719dc96a578183b21e1422f52cb8efe1df40ec92f508da4b2abbfc28f05e940be08985a90b8927f64fe848113c53d067f9902f1e815df60ec977b88da117abbcc6e50aa95dde23d894eaeeb050c87b5773875e5d3abb8c0e301c21b6c3a3576f8f6e10a4a2a576d80e601c49d5c7830ef610828adc0412756456abb5c57f0c6d4d569aa807caed31fc4a14576780ea01cc03887b52ecb5b443c18424a5a711ac96957638f6a51526c4c66f00ea01cc6c4561fa5aa0c2cb0f52d58dee4b52bb0c36d2762510aa25c57328955d7e0c7975eacc71fd4b314def88ee))) (q (ReplayFast.packedGroup 6 0xdb42c486e50e9a542c2aa87f1006e58bc18a58cb88123d52c64c69d30c24d1cc63c91b0d9163161128f4ab18705dc20f58c1880a3d52c5fc06b107a448446f80170a91529e04b94a6b17b005ca1c58bb83863d52c5cc10106ba54e2c5bc5731ebd62d630790d2add31d4c34f834f00d609bc0078017000e09d47a8836b062a0c5c22c83851e9222548b08821268e01f47ad8ef72dd23d842c1821d31595ba603a858b046e4d6c7af81090aee5ba41088f4ab1671d4c34f98ad3163025c04a98af9ea211647a458ad869e01ac890883b223609bc13a88ff062e3d4438d844f08b21b3422a9626b10f1a7c9429886afaf161403a87530d3e0d3c9ad8f5122ba21f445b871b0d9a56d2925c2ed1ea906a63a9869f0192083c1a78f5f25423d6c03a858509d2428c9258f5703524d6c7a8915d10fa22dc38d86cd0aa9492e111821b1ec2183c7a441a99ebe4a847ad84e900ea0ddc3a9820f004a0b0472597d71e92084410c821d1e963d1c7b085e30c162f5c0d481850312007c92586772f5106a608481a905f15f5e34f80c908b23d448ae926110f952f67af8699069e4a14012807706ee392c41985730aee15d47ad8f631ec201d432e8f4b021e49247ab94bd1e8e08d42f197d721714a16001800f250962ae04c857110655f5e28f8523004a1a9c34c807531560fb4beb913f103a020403e818d00760614095924ab157062ca0a8129248d4a8634e8755020215cc950851722c262aa950c755020215cc95098ab91ca1662950c01700121d541a9810131560e1418b869d0ae6208443b807d058e3bdc7a782e11e9a0c647a890e30d9a4a8446c88e10b3162ae3aa81010ae6498444d52639ea60d4c08095391e9e498cc54c2df1ea9498e7a987550ae604047a6804124c601f2c53c2331087210cc52c1b11ea9628e1b987e330ee4dd2c50c581281e3d8ac4fc20f313e3d2c8c081a9024e06247a4821d04363d847ab84bf1c02191c2ee589f84223d240d8955ab13b1d447af589ba2a6225e2588215112d626632e85e8b12f11e4057820cb0ab1bec1cd9854b12b17542e587868bb7176c2f09112b0f71d1417d4fdba122331a7b4c46b30f53d967b2831d06323da27b2cf6506363f6ac49c56d15dd179e2f387868caf1fc432b4fc7b1263f1c2b28f5eb12715a42ae8f5cb1230d448d7520f81f6483cc44588f832605c2c46c4d9268d49fe325927eb117018c286584180ba1e2cc2058898aba42c2c43c35d1065621610c88690485620e8d4807a9d7f3afc34f86a11de13afe762869d1d7d62068be8594a6bb0d649ae57a38e465e8ac3fc8d1293261f600a8514b0f74324117845cb0f32a545bb8141164d15b654e856d165961de3c186e329e561d68bd84b49a3734ac3118d1ab0e7188c63d58719a7261be3118d28b0db34c430e8d42acb331ec3138b30940328143118a009adb18943138d6c94830b6c17a498785aa0be2012cf37004905762159300804b026c016801d013a261c012815d144311b41044025804a09744c3802d003a05724c3ca21013602744c34a2b8142027c04e84650f0a1862012ca2100492636159968e804b026c04e8025130f08144c68986944359645158a410c3e2882c35c26302ad596632e8f70a107420caa34025804a026c018802d003a00bc0ab965902b53ea618e831b1f5161a62338932a8630e6c3b051cf807a473cbe553b78142027ca184f29a48a1bb277fd02703263fa277ec7a302d24eda77ccefd1e523be418c8efe9e530c6c18e8f28b0cf0b9c35d551b8efe546ac32c91510f9618e18c8f52b0c33d343438f58b0bf1fbc21b585d83d2090a966c4712599616e16a86bb0f061072989c09f013a472e23384609e6f027c04e8469262524d649a8f27a396509277ecefd1e4e0c7c79b57f98f5a19dcbfc531d8df64c72c2cc671006a0c2c1e492d5246643242c481e10aa5615e04f80a12465615623a82ab068104de1d9813707a160463c4878d18e660446ed55c382124dda632c7750ee6148cae14c638f821f1c3b34ba39746318c3628c64b0a71e2c3c68c2b0d8630b2c28c113044205bac27c1e5306d613607d80f91da9612e8e386b684ef09c413b83ceb09309c416458478b0e163c374584583b2577ac21c62715b16106271850cb07f09c4c1ec34f058d60ee46688c4b07315cc854978eb06f03d4bc78561290160d63c587c909c650ac286860f2d6160ce10f9534b06304341a4582f81f65d72c16c27d2f3560ae2b09436acf71dd43e3967ab0531de43e48932b04f18945ab58259a5e1b1c69a58238f161e24c0e58218d8a2bfac0fcab5052e2c02595cb7d02822caac0ecdcb1bb61b046e9581b830600cc16d58178f16605cc0cc6c50d8e3712c0bc78b302b37243618dd0b0272e5c3608b9ab0230504586580f8f6a1092c06c6f70cee1baac05d58b0aa9602621d95eeae9b08ac11295baadaf124cb6b95a321e6119c3fa974d2cc5601e29c852ab00b173c85c580389de182c2ad58019b1e00e2bffc49309995ff69d88314aff70c1c86457f98e6a1ad2bfbc6fd0572525abfac2af0dfa1a42bf9c7f10e565fc2ba5c58f2e95195e3d786570fd15fc637c875eafdf163c2c392acac7b08c4b1e57ed8f5a1cd435b57eb8b5652527eac219042208747ea57e987620f42787c21904223c3abf3c06701f20d3406657e588da) (q (ReplayFast.packedGroup 6 0x3e49d4d8611ea548d65e982371ec2160c1178f49012a083c0738ef701ee4ea491a5157b0c2455a8afd15f1e91455ec738f631dee03dc7ab820f01ca3d4cb8183ed22ae121e42f8486ae073bdc7ab84b106a203dcc548f4d00825c0c18b83191ea20a0c84e908d062a3d6c34c86e5256e3d72c73cef701ee3d5cc308f530ea6252444a98a9104246647a6586185c63d52bebc753070d4fce04a820f31ce465291ad331246a3d6a9d4c0e701a6039406f8ef7017e0d641af83531ea23d5c7a9828327e608cc11782371e963d1c7a493591ec2064c16e8f4d008201ec8d5881d104a0fb4422891305b624b4a6986990b7e3d6c95e9861313a1b2291ac095275246542df8043257a3d628ffc075004a03ac9ad834b06de0d947a88f4f1ea609d48ff82c710fa22dc91a86cf2fae3d72af1c56f1ebe03ec2cc428781f646ba0b8c2831ea209ec7a6802f005205c435882872bc63d6a0b8c2831ea209ec7a685bf006e00bc01499031eb617047b0924902e2643632e810eb207163429958eb8466062ac73c04131f95476350951cb193189c1215863821a477aab5c57109b61512a11c2e525423d4a93dc2c917a70b9c7aa42c982123d3c5e981bf215e0b247ad853928464d3c9bb8f51004600ec7a6986104ea55aa164c65d1ec242bc7ac8bd31e9e009408486a109b215fc28b88d522c244a4472915d1ea20db41648f4723be16247af8f5d31a63d4c080875731110b267a786a1215e3d6426c865d1ec215fc28b88d5225245747a888d3217e2f4c16483f11eaa3d5c17682ef04523d3493d8f5285930b240099220aad750cc34c915d10ea21bc7aa829d05de618a5e9d0af1ec655ac7a78bd3037e04249bb85391ebe63247ad556b8ea663525e9cf4d30c22f4a48dc91b0d95508e2c6810900de027c9f9836d1eae03ac8ef835b044a3d1c7a483f12846213489494b12495508ea1185bf0a724d3c0119642a4f70db404f810900de3d7cc7380eaa3ff0094350869f1eb647fc7b1517186d23d4404b83631ea60dc47b18069069603a407281010aee1d5441e8835116e216438d871f0d9e1f3c3e88f5d1ec219642fe860f1e924d640e644239ec61d542bb81010d320d2c07485bf0a46108c7a38069043e0b347a783691ea24eb447f871b0e3e1b3c3e88f5d1ec218f485142cd843e01a41f88f1d22ca45b443b801305993c76006800f1e39108e2938422a25b1d54ab549518b9e3d82357d909049110567a384131ead0a1e04b86b11eb601b407680d701a6035406782871dee0424c7d8f5f1e963d4c2b98757069a0c6488d821731d63d82143c273051e1ac47ad869901da035c020807d256e207440f8f5d10fe0a1c4378f5306324d2414e86cd2caa6182143cf5f050e15cc2bb8f5b0d623d8a143c10d1e963d7c07680d3108a23340208699012e392c1438f5b07fa249cc6c85bf002a208c4348415018e0d5c1ac8f571ec61aa435789511e8e064c2e0816d1ec20fb48fd84af04912546209818b0bb704a48b8441580ce25444818f47042208547a48f5708264d12143c10d1e963d7c07680d70082019c04b86b11ec60d644a8890331b23d1c10b99030d320a3c40e8825227e244c1438f4f0d623d8c3a886c9257a6182143c27306aa0b1a142d12d00f905c60858ef7008204347a58f5f01da0354109819324f63d3c0b885710ae6176c7ae8f5b05b62f5c1f685bf00f644bcc47417181da042c77b8f5f021a3d2c93d8f4f0326084c020809701ae035472582871eb60a1416d83ed00f6254440e8357108a3d5c0b8840f082a16fcb694287821a3d2c0858ef70326084c04b80671ebe03b495385c123323d8440e88271042240c47598f706b23d5c7b1922d0e9e1662142c0ed02163bdc7af810d1e9649ec7a78285050e00dc06b8e4b312a14ca2edce4b0ae215cc2ba8f5d1eb63d842ed8bd6a4f7025c0c9821306aa49ec4a891c107da15d42bb8f551eae3d847b1990b897a47eac84c18d032663760c18f46a6db0d349b6581b8b7e1704c6e51eb8442087410b8f471e923d2c8f5981b1ded641e1b78e4b006604b4c83878722221ecc16d590780660dbc35498c105b5641646698c1213a42347ad86990a31640e2f18f60a30f15d48c359018aee3d7ac7fc2370fc61b9419e58fd9eaa0b7c7a6524ba4963d32c7dc06f021603aac7cc21506a2240ac7bc09706ae4592c7ad12d059563ce3b598f18aea63be32e8f60a6a746e49a958ed9eaa10247a358eb841e084c1088f471e9206bc2e98127030963a611a8184b1cf09c41a785730202163c2c48f611eba0264c738f4b042e1a84a2358e7813215cc03698e711aa45848949165058a088410e83ed1e8e47ac7a458e789ba62463508516b03701b47a98101008201f440e88cd227e606c7a7834f04e262e41628f6307da163c2c48f611eba4e94bc78221043a16fc7a393451e91606e7a98101008201f441388eb103a23342b798e70d32498c7b1858f0b123d847ae80992f1e16fc2e08f470356606c5ee84131e923d5c10d9890b1cf15bc08091b71eba16247b198e58eaa1662c71c1090ed63bdcc70c04131b1637e02092b6b1bb062c7a355e3a492578ac6dc0130589636607d807cb1af0d447ab58c7b18e145ac64d0af1eb213647b192a10ea23d4c17598c8b1ab3d4cc69c2ef1ea9634608087570b31633e35082c6b19b) (ReplayFast.packedGroup 6 0x101c8b98f490312044409485af0b7e175c2ec8f5b0f0e48947ae8f272f1d48968b980350186101c0c494eb244a3d4c91a8f6306ba0b8c7a752358b121b849d3522586a60d347b194f11ea1481e111989f080e3d5a889c217230d00be34f835d058e21f447595e2805319ec38080370066030c72580291e8e062ca0a85290f66148c88995d880531a6401482cf1e9d00a690382c304de00bc01480c306ba489404b80991ea23d741b0827d0b0a3d34c7d80eb1dee04347a582c7032644fc40e9198a44b0d742bb82c304de4482903c02f00520884109821f1ec23d2c7ab858b2731457e1e196212c5545461ab8f50a29b1a6435889271eb544be2bb835f22c92f663528516926f0d3c93d8f4b01fa1634109806b0a72195c34c852d263e4d0c26b84e11eba3d847ac93a526f22314a764657869e03f41098271058e21d443c9129118e23f432b8f610aea5084a5380991ea23d7437290b921a616fc2fe86348caf16342e798052a5614ac7ae8f5909ae5e4a0f5cf51012e0c6488d4179a93214520b8c17109d213847ac8fc731762b220b8c58b2449030e7af82c3018615d47b08171229a3bda0b8cf5f018615c47ae85751ec224dc7ad85393009030e0f58ef7317607ac77b89371eb614e47af82c302f2030c0b88f4f041e039c0699377011e3d34011805704e214ac7ac912106ba3d8c5ec86568593008c04740c39ebe0b0c49b8f5b02e23d3c0738099012a030c7ae8f4909d208b41178f471eae0b342df980683d70b247a58f5f058605c47a781eb012a000c0068f49045a08bc7a38f570326544494f41eb85923d2c7af82c302f205c47a7820f10660d6c7ab8233045e48d47a38f490102208c0f59884870723ac2c942c99ebe0b0c0bc81711e9e083c164822504523bdc7a48f57012a0d6c41942c381f603fc1c141798d3224dc7ad82c31dee14e40bc4bd9926e3d6c27481711e9e0d6c1aa8f571ea208bc11b94f08caf3d7c0b88f4f00d6083c0728f5d1f8e136c2c988e511c6238446488db12065e4c2a28355069e3d343668f511ea609f4194831482f349ec7a589371eb63d7c0b88f4f01ce034c2968531263e008c27084eb0b7e3d74047809926f206340bc8f4722a23d5c11782371e92186c7b086071a390b0e34c89371eb6083c07382c30cae14b498f84e11eba3d6404c8bd8858705c47a7835b05863d5c91a912f22bd195e34c89371eb605c47a7820f01ce039429a8f592356010c7b191af012e026404a8f511eba3d245eb950b0dca08bc32b874c97b3010c8d7493782e23d3c49b8f4704663d5c1ad8f5f044e3d2c07f8bd91dee15cc40286a51ec63d7c49b8f47044e3d2c07f8573045a3d2404a820f02e23d3c03582331eae0d6c11a8f6117b23bdc8c3874f019a23f407380e50d321d2c3e786370bfa181c7ae91af2856010c7ac4bd982e23d3c0358f5f126e3d1c1138f4b01fe15cc1168f49012a083c1198f5706b6459443b916101a6481c0d7950d011e0fb402b8bd91eb216fc92052079ebe15cc49b8f47045a3d2404a820f02e23d3c03582271e9603fc1198f5706b645948b09206926f3d7c2b981711e9e01ac10789371e9603fca8b85c11ec208dc1188f571e924d641ad83f1012a45948a5916110ee06340c98ef72a1a481e29d92071eb154360b88f4f01a64ddca8655179ebe24dc7a580ff0ae605c47a7806b041e5f3c7ab822f1e920254c43951722ca458428c551782e23d3c1a78f531ebe24dc7a5857301fe4a9ca8b588782e21a847a757cf9ebe24dc7a5857301fe05c47a7835b0d420b3249bcf5f0ae605c47a782c9044a08ac1148ef71e923d847ab80fb0b8224daa8bd8d31ded5436a7d8f4ca25f44bc0405235845208cc7a581931e8d46ae1ae9886a29b05c47a7820f046a08dc1158f47229a3d5a8abc6e524a6156a8a6d5171e9505c610781711e9649ec112822b04523bdc7a48f611eae02547aa82e305be3d4c7a680f906a20104c888f5e82e35c0c0b8820f03263d1c7aa8233045a08d41718f571e923d847a980951ebe019c2ba94e282e34ea40b8914181fa03e41c1cf4b24f63bda0b8d917041e03947aa82e705be3bdc7a68067322a643c4128f61113205c47ab8351274a3d741c18f47044e3d2c258950d22a65f5c7a883171ec60a0cbe743839eaa0b9c0b88f5706a23bdcc8a88251132643c7b0882100ce46ac16f8f4d322e215c422923522ae3d8c7a5822522824d641c194d306323d6c84e8f5082e3645c42291ab041e08cc117914d1e8e4d647ad923502de3d8c0b89364a283083c1138225045245047a38f4926b23d5c23e816f012a07343159164a29b083c119822f046e3d1c9ac914d1ec1645e40e99152e055f5e1a997d6b22b4ea4c62c0f9010146aec548f4d23564ea28a0c227044a3d1c8a08f48a3572f4c77b804107da03e403d881d108a457c7aa84091e8e46ac8ab98c51e91457e1148233045e3d2c8af8f46b22763047ab59118aea46bac87c235046e08ac7a391571e954fce2e08518a46b4fcc1148f4b246a639e0c9970397a63bda9f9cbd31dee4fcc04a8f49044a3d2c0c99156a7e73bdc7ab835f041e4fcc0c98f551e960b8c16f822b1ea63d347b080f90082160c8d753f39dee3d5c1af91571e9608941158f491ec2160cb8180411e9a0b749f980f91ea55c0e1158f610b060d7c034820f228a))))) (q (q (q (ReplayFast.packedGroup 6 0x49c7a48095025604a405f8111006a392c3ef87e30f0e3d8410e8cbf29333d742bd9253819a2174a124cbf8dc2536a49cc7df082e53ca442d2250c063d5c4428f55080e627a442c56f071e3d3c03581271e92025405f80cd1076459442e912922c222147b189390b0a3d6c35298bd0ade145a49cc1271e92025405f856f071e3d3c03580cd10ba22147b1916522c204447ae94251ec2162c7ad86a509ba145a442c111197d180e0938f490222221449c885d0c0632fe2c785892425180e49c885d110a48940938f49043611ec1c78f4f012a04ac09480bf0066030c72586030d32491c7ad92351ea24d6465f86cd0dca3d847ae857f0c0e62fa91ac21b017e044401a8275294e45740e6857910ea17f47ae9169216f156c3668302997f4d6437186e50f0e1864a5a4603927221744429225024e3d2410d838f1e9e04ac0948111006a48d4a4c86031eba32fc92990b68c07049c7a4821b127221740888603039952d63ee85e50cb152664429225024e3d241c78f4f006a04a40959235127221740888f6122a23d24a6d8cbf80d61b343728cbf1ea148d672594991ec215fc2bd8f5b1eba179ec8192350bcd52665d69415b16e3d6a5d6c5e3320524e64429225024e3d2410d838f1e9e01ac04a812b025202fc72580cd12723d847af85730ae23d6c7ae85e3248e2f5a49cc5751ebd22169128f63024e3d2410d838f1e9e01ac04a80bf282a5264066916511fa458444285bf12723d6c3528b15975a146a49cc5bf024e3d242f18f61127217f430390a31eb922160938f49012a02fc10d838f1e9e01aca4c883b11fe52d47b0869f0fa202fc58a86cd110952d6a4c803524e23d6c7aa94b503623e4aa5ac38f1e9e1a940938f49012a02fc10d94b4a93304a409385830b0215f47b08f5b1eba43545eb54159ec60e3c7a7806b024e1a64a0a87b30f5a2214c8086cd0d323d8c7a4821b08f6025405f8035003e009c41d80cd11fe217439087d11ec25264bf787cb2cd5526610d81110186494c32c4885824e3d2410d847b071e3d3c0358129017e00cc44254158d323d8c0938f49043611ec1c78f4f00d604ac09480bf0066392c3c38677110b4d647a88275110a0c0c3678f5d294e00d42b78554910b025405f8111110a45a442e8835039a16042be85fd1eb6434c7ae5359a8820c521c7d8cb071d4d2e2c0942326873bdc34e8808871f04ac09480331c960b6c1c78f5b08331aac3598786871f392c095812900660b6c49a8f63024e3d2405f8511071e2f4c77b9225083208747b085871eba3d7c9a59262a44b0b0c7af44199c9624d45e98ef71ec6160434c809510110e3e725812b025200cc16d89351ec60e3c77b94231ebd0e3e0168027018603ac0768e4b025604a401982db126a3d8c2c08699024e3d2404a80bf101200b401380c301d608741088f611e961dac9ca9262817f00cc725834b071e48947b1935905b602fc7a38129025624d205fc02d0696009c0618419244a3d8c019838f26b20b6c39b80eb0e461a649a18f5b0196031c08880bf274e505477b949902d2064c28c8f551e96235c16f882731c63d32a4cd4d31ec21974c30810ea82b49ec17382e50116021c7a58f531ebe51943ab8ad2a74f48840b68f610cba639c7a540bf869610649128f6300660e3c9ac82db0d324d0c7ad80cb017e00d400f884f217e235c41185170012137426c807d1eba3d6477b86db0a1a0b84a4b5359871e61847a9835132254d2e7ad82db05ba1a64b168f4d31be3bda9a1c419071e392c9a18f5d222248947b15111806a00cc9b286b10dc20f148885225a44a0e3a9a1c38f2686644c1e28419071e00d4725835f06ae3d8c7a886b10dc644468889902a68714fc20c838f006a007c01993651ec64bec1a98f53313a0b741728f5f1e9a3bdc020920f0a1a3d6220cc38f08323d8c912c3532751484e7b09151a84a3d722a3d15102e510661c7834b022200cc2a3858d0b1e16247ad8f611eba484c16d83ed08323d1c2e0922122a34304bc7441980660e3c1a5921305b6392c093812b0832104c7ab976122a1484e2a3858d1eb616247ae84dd0b1e3d841c780cb022200d400f8027005a392c34c8517119e2164b329425126a04bc7a45173874e1d1a2a3c02d0696009c06180eb071e00d400f80331c9659942a3893505b61d1c3a683a70946635c7a949358d525c022a3c035005a009c00f9665071e0d2c0888033018604ac2d9812f0b5e3d1c2ad8f491eba151c34c86b11eb645cc49a92131ec145cea2090e308c9151e16d874d0946510cb06438f817e0d2c0888035003e009c016803301863d3c1ae835b069e0d547b18f571ea63d448b9939901d663ec7a58ef72cca11642278f490a8e0c54a7e838f1e9a4d2c3a4874700823d843ef9225025616cc7a3855b03263d748cc97272849489634c80bf1c961e1c9238f5b256e503c7ae45479e9e0d547a8835b1eae116401a802d004e007cb32917306ba3d8c01980c31c961b8c2a38f610a9216bcaba85e5026115263f198ff0b6619622a3cf4f06aa3d441ae8f630dca3d74366835b1eae11647a491731ebe032c06381110c0e509443088df120215242a3863509ba4de42df92bd1eb545ce7a7835d1ec616247ae858d1eb613742c78f6106aa3d441ad8f570196044422c8f49284a216c8b098909e4f18a40618e4b29d6) (q (ReplayFast.packedGroup 6 0x3d1c2b782211ebe0b0c05f85851eba0264034883d11d616347b184d38ea216620b9cf5f006a05cc2958951058600d40b9852d0d3214ac2d785bf03523d1c05f81111c9608842ba916d012a3c747a48f4f025a10620b9c173217e208c29c8ef70fbe3d3c2698f530a6a4ac47ac45e7835200cc72585770aea3d8c7b0936522220f14c5a98030261134e01680c31c96134c1b191c73202179c7af47df8a723bdc0b990bf1046213489480bf110a1f7c7a980c109a51f7e05f87df00f9221695787df800e0b120b9c1a91e8e00d40618e4b110a3d5c0b980bd0192088410982191ec23d2c7a4812d025e1f7c7a785cf0a66248c923876b127347fc7b1492389a63d4c05f80351c9614cc34c924705963d8c43e875524c11f7e1b787de82e722147ab81a91e8e02fc0888035004e00b40b9816d0b7e14e42998ef70d32064c95e8f4b1eaa3d647af939900860b0cc788f5311021d5c7a791af0d6210143b289ee910b06a47a380bf022200d410f941302da16fc29986990a723bdc0c992bd1e963d647af98f100860b0c26988811ea63d3c3ab86b1235e1d9416a89ee91034a148a344d383523d1c03480bf022200d4440836306ca0d847a78f571ea2087c04b84d3244a4592440c1a91e8e02fc0888027005a030c07598fb01da043477b8f4b0326084c0b6914b108742fc00197868fbf00b401380c301d606a47a380351c96088410982191ec23d2c7a4860d025a10642e785328c0761847a745e78ae23d8c7ae86b1222245ca2f2c10d1e96064c89844d3909221dc0b9921528310e3e2c585851ec2181c7ae433d87e20b120d4c0bf022200d47258127025204ac7a4809503520e3c19e8f6306ce0dc47a98f4f228201ac26985e51eb62eb47b085e7293117960d4833d1ec60dc47a785e506da3d4413a80bf319d17960d4833d1ec60dc47a7806b024e3d241b68f5104ea0d9c7a99141071e03a404a80bf022200d443a887722d221648b28303039a15e436685e489a706a419e8f6306e23d3c1b68f5104ea0d9c7a9914106e63d5c07481271e9204ac09480bf1c961a649238f5b246a134c163433d83520cf47a9812706ca0d8409484648bcb17f42ad8f5c867b17947ad833d1e9e06a4074803505a6175c29945e5867a3d3c2f28ef700ce049c7a481a906de3d5c1b48f5122820e3c06a8095017e04440618581107644ec44c81e50c0612bc2588f4b24ba3d52301d1412fad17960d4833d1e9e0dbc1b48f511eae49ec7a584b1228222041708f4c867b45041c781271e92025419e8f610b06179477b869f2282180a390d1410d4a180ea47924a8bcb0e3c8d5433db20201ac8a0838f0352049c7a48095017e20ec44c9129067a3d5c2f28ef724f63d2c3a989488bcb0e3c0938f49012a02fc0d480e9006a030c2f28f5b0d4a451c1f688428bcb178c299869910650cf607480d506d63d4413a9439067a3d6a1c7c1a901d203540938f49017e009c01680bd01920874108821b1ec23d2c7ab924924f60dbc7b18ef71e9e0cf4a9c8f5a867b030c8ff41a9804e00b4061838f1e9e221407580ed0bca3d8c19e8f5d0fbe3d2cc318f53035200b401380c3110a03ac3ef8f4b0ed617947b198631ea61d542bb80ed0c063d5c1c78f4f024e3d2404a872131591f7e2f28f6332021f7a390c7211eb60cf47ae86990bae2f5a3efc1271e9208441c78f4f0bca3d8c34f838f1e9e01ac0938f49012a02fc01680270186221407580ed107623fc066885d067a3d742f28f63022200d40e685fd0ab61b34c4e871a8e430cf47ae85e51ec600b401380c3110a03ac07686031eae0e3c7a7806b024e3d2404a812b017e044401a86a50b021f7c7a58211019a20eca5a92c32242217447f8f6129b6005c366851b0e4218b40e6433d8bca3d8c01680270186221407580ed0c063d5c1c78f4f00d6049c7a48095017e04442be833d1eb61a943ef8f4b04220334a5a885d284a3d823efc0ed24f654e477b433d867a1f3c2f28f630afa00b401380c3110a03ac07686031eae0e3c7a7806b024e3d240958129017e00d472587df0a661a643d687870cee62749e5871f0422248c7a5887730c60b1cb748f528fbf0cf43e785e51ec615f401680270186221407580ed071e3d3c03581271e92025409480bf0b7e43547b0821d0c0e033447e863a867b17947b1857d005a009c061888501d603b41c78f4f00d6049c7a48095025202fc08887df1eb60cf486a8cbf1ec10cf62f28f630afa14fc01680270186221407580ed071e3d3c0938f49025602fc0889253067a3d823efc5e51ec60e3c7a786a529e1179606186031eae0e3c7a78127025604a405f8e4b0fbe543436685e50f0e1b8cc3b8f5107da09d488f887522d20c0a2f2c7df110a545c3a5874f1c96030c09381290256180c7ab950d2a223d74016802701d603b47a480bf0222105c49c84ad095e0ea47a9838711262164a128f610bca1522a8bce4b0186049c094812b0c063d5ca8695111eba1a6492394f11eb5544637086e512721e1aa86c7df110a180c7ab812b025200d472593750d32491c7ad94f10aaa3d72a78c02d004e030c44280eb01da180c7ab838f1e9e049c7a480bf022215e49298f61296a08447a5927b100a3bdaa5ac095228e0fb4c53525380d6025465fc21d24a51f7e01680270186221407580ed0c063d5c1c78f4f00d6) (ReplayFast.packedGroup 6 0x8840608f5b017e4d2c7af463b8a3606a47a3822101823d6c2e0816f1e9202fc088922522da025c5d6451ba44a3d5c39080c11eb604440d48f470c76488442788d7109215247a782210b8205bc7a4812d00d202fc019916d31ee00447a8851b06d21a6429982db1ec6107c98687b10fa229b2390c63b01823d6c08881a91e8e488442788d70a923d3c11085c1017e0b8c7a98515228200448b6463b8a923d3c0d48f47044203047ad85c1017e0fb4c308f531eaa450417382df1dee3d34020807d104e248c8d788d70d32524a2a4d2250a9114ce0b78f49006a025c04c8f510a663d722a4c1a91e8e08840608f5b0b8202fc25dc6a1097514ce2c486e503c2156a25dd2c31772146a0b7c0c11eb606a47a38069017e025410c816f1e9e18ec7a984bb22821a642998f610b8215fc41e88d7162914ce31d84bb02de06a40e3973301823d6c29985791eba628435d45338e423d8c2998f570fc600b431d8f53197e009c06191410a9203ac0d48f47043202540e38069017e044401a801f106a2164b3281cd026217f42d793708a6718ec7a9816f1e9e06a47a383f10a6518ee3908f6302de3d3c0d48f47043202540608f5b017e0444013802d01860d9c912854901d663ec0868ef71e963d7c0c985731eaa4cc48a58f6107da0fc4c858f568a931c847b181a91e8e086404a80c11eb601a405f856f0b12163c41e8f5d1ec2235c2a444bb8e423d8c0d48f47043202540608f5b00d202fc7a9914121aa20f446b84bb0b12163c7ae8f610a9313742e0851489773d4c8a081a91e8e086405f809500d2435441e8901106a45a40b78f4f17a63d541f88f5707da32fc3908f63038e5ccc01a801f004e00b40618e4b09763d842a48f511e3a05bc7a7827501823d6c0d48f470b82086405f80350f9e18ec2fe8607216e3d722a4c0c11eb606a47a38e4b0186071cb9987211ec63d4c65f8bd307da05bc7a783f11eae3d5425d8f610b8200b401380eb2282086405f809500d2435441e8901106a216408880350a921f3c31d85fd0c0e3d74372855a8a9343943729150897700b401380eb006a007c019942d23f6628c25d96652aea152423150d583523d1c0b78f4f17a60fc47ab83ed1ea632fc3908f63038e03047ad8035003e009c01680c30ade15fc2bc80eb1ec23d743f1942d0dca3c76b3294f297a703047ad98b71ea614cc7ab91410e423d8c0d48f47043202540608f5b017e0444013802d22da17047b09249245a50b4379865b0ecd14ce8a08bd30a6532fe8a087211ec605bc7a781a91e8e03047ad83731eae0fc4c5b85328e4348940608f5b0b0205bc7a786a503523d1c10c809500d202fc41d883d2252235c65f8f1d1ea61c84a1c8ef7002e001c28d816922893c760d48f4702de3d3c7aa80c11eb6160410c80bf012a01a441d91290d4a0ba4a1d8f4c997f03047ad858103523d1c10c80bf012a05bc7a786a5228d05be9128bd303523d1c10c809501823d6c05f816f1ec63d54173934282df02540d48f47043202fc034816f17a6033485f80c11eb60444019837105b60fb49d34bd381825052404c7e326e114ce0608f5b03523d1c04a8219022202fc8b685c11ec201a495581718cba3d2a0b7c0c11eb662dc912869903523d1c10c809501823d6c05f8f5505ce202477b40c183523d1c03480c11c9605bc0b88f4f02e63d2410c80bf012a489441d88ff106a21643588f630d661aac34c8111006a007c013802d0066030cc4e96652aea10642d981cd0e3e1c6c1c786cd21a61f3c32c921282e704b4097841882e305c477b816f0d3205cc0d48f4707e214cc7ab80bd043205947a484591ea2457489f8833903a0202299c1a91e8e05cc1f88f57017e05bc34c80c102e23bdc7af82c3294e14cc7a847dfa50a20ca299c4591e920254419417182e606a47a387df0bce05bc06081a91e8e49ec7a582131ebe0b0c34c8e4b1eaa0bbc1768f531e9a523cc5980951ec63d2435686a721e103060608ef702e606a47a3853302e21f7e7ab83f10bcf2f4c7a7417181823bdc2b78027005a030c0b880eb06e6179a0b8c08b02e2195e7af85751ec114ce0608ef724f63d2c0b7869903523d1c29c946505de0b9c17699011ea63d3c7a68f5f0cae3d8a060c56f02e60fb40d48f47004e00b401980c30182064cc808f4b1ec64d947a783f11eae0dccc7980ea818314cc06080808bcf64047b1453380ee15bc0b983ed03523d1c40e913f1ebe15c42bb857531e23d747b18f610bce3d3c1f885331eae3d54c85810e8a6705bc34c817303523d1c01380c307e245747ab935b1ea105be7af80350fbe14cc0b789509087010c907941b1eb905be16180350fbe14b40d48f47044215d40b785391ded05be01a87df0a6616fc0d48f47017e044465f816f1086234265fc0350fbe14b429985af02e60fb40d48f47017e064c29a8f551e963d6402189231e9e0fc47ab91af26be025c0988bad88b23d42491c0bf211a3d4404b91ae8fbf05cc1f681a91e8e02fc0888035003e00cc07480d70ade162c2c2858d05b63d847ae8f5f1ec63d3c110809905860fc47ab8f550fbe23440c689230a5e023c7008ef703263d2a491c53923563bda3efcf5f058606a47a380690ade162c7b08221017e16147ae8099120620740b980350b7e05a429785350a723d64bae8ef682e705cc2c58f610352))) (q (ReplayFast.packedGroup 6 0x3d7436781a925623d64031803909c2139c7ad86f10d3a0b4c6a9428385063d7a20ac55b1ea90a0e039802906ee031477b80c3004a03ac24486af1eb64a847b182830b1e162416d8f611eba0fb420a98ed0b82151cbc7800511ae209cc6c4489818a3bdc0149141017e030c4028f5b0d62162c2c285291ec63d847ae82d5059e062c244863a900b1a642b780c51dee00a49508f630b123d748db916111ca63422add207091308847a3402980523d4a1a1cfc7241e136cc6c8703103a230c2a242c3b2123d2a014c60300520094061869f0d423d8c7ad802f86ce0d0a014c0c51dee00a4038807300ea3d1c9128f4f1eb600bc16189eb07e23d5c7aa82e91e9a09c4020807d103a233489f855b058e3d8c065990b27e63d82161c029018a3bdc0398f4f244a0fb41618f4d05d23d52017c0c51dee00a403a80731e9e01c4912951b005e0fb43da842105d23d34161d849050b0104142402f9eaa00a4017807500e61ae47ad80711e8e038405f80c3321612f47b084ad0afe4fccc0d82210f9e234c47e8638805f031477b80731e9e01d47ad92251eae0d6cc5b880480530b0c7b18025018a3bdc061892d00523d3c35c835d005e47140758f51244a0d948ae8f5710f244fc458881d010206342448f47043e0fc4c808880805324b41618f63004a030c8e380291eb60b747a69225126d0b5e0c68182805302fc2c285250a423d7c7ae894100760a0416b80289283031477b8f5f0ea2636490788251eb2244c36486830a0d24b64968602926f031477b80410ade02fc06192b700fa3d7440e8587119a3d8428c93f331da606a496c2c31ec6031477b80c306ba00bc8e28f51244a457489f881d125a3d6c2c08804925b031477b807d00863d6427085350a5900be1ae80c51dee15bc91288051eb6162c2c28f5f1ec23d743a898ab005e087411182751e922eb47ab42c3804a031477b80c306ce3d7c07582c30ade16342c4858f1eb63d747b091b7013223548b088d72252209c95b80411e9a0b747a793a322ba24b47ab8f510e76113c22c845529f924b60628ef7017e030c9d1951d01023d5c1f69909095a13047a54923807220ee27084e91eb262247ae45e786a64592062d8d51ebe179c05f80c3018a3d1c166943d1eb50b361a785730d426344472916110ee48da062c34f228249ec7a58213018a3d6c2b997d2818b49ec7a58213069e01ac3ab9141018a14e4166883b113225247ab8f5531660bb47b189371e990b362b885751eba60147b040c581323d7404a8f49012e3d44062834f228214e485c931f0b7e1a6416684591ead217e2c4836731f51b9e2b9920485070ddc7b1858f1ec209bc03682c30ade09ec1418f4d1ea20c64a6a80e9018610548f546af9ea61d5c8a0858d0b0a3d8c7ae86af04f60a0c7a6916b1ea11abe2c28f5d0b163d842c68f63228202fc16d84150c765c0a20ac2210446105231dc06701320d4c2b7912d235e4de401d84e1050115f6a9585cf1eb22f5c0218f5d30c23d4c3ab920e8ab744fc4669439002e4d1a2a4c34f22821a64c5594bd1eb914ce3388694880706c40c281830b9a1764201451b83560612244c0bf018606140c185e307da122c7b041a9818601ccbc88f51104a226440e88d900ce009407591c706e20dbc7a98f631eae45043a9857d25825f5c242935c82df085c9d240cda3823d3a060c8690d5d02fe01a80c11eb605bc7a480bf0ade15fc2bc851b1ec102fe9128489019a3d3c0608f5b03523d1c05f85491e96084c25d451b8c763d72244d22503523d1c28d8f6114da03347a784891eae03047ad86a1019a3d3c0b78f49017e529c5d6448981823d6c0d48f470b7e03347a783f109123d8c29986a1017e03348a38f4e891312240668f4f01823d6c05f86a5228e03047ad80cd1e9e1a94380851b1ec205bc7a48035004e00b40618097013228c47a88f5d0b0e183c2ad80eb26e21b9cac64489819a3d3c28d8f6102de3d240608f5b006a030c0748489012e02647a88f5d06da183c2ad8f630cb21b9c352958d146112260668f4f03523d1c03480bf22ca21dc2448f6306da447c7a8448981823d6c05f86a50595033628d8f61019a0da47a883711ec6025c05f83631ea645040d48f4700d20dbc7ab821f107a237c491890310c620ec42f9165109203a408880c30a923d2c258848911a224b4a3282e71ded122610f85bf0cb21f3c12481690911248e0b78f4901823d6c2fe860f12823d722a4c51b31dd033628d8f6102de3d24097812d03523d1c05f8111004e00b401980c31c96489406685491ec624d4299858f05b603ac1f6916d043e3d5c3f1990703c24dc22a4cf5f12463bdc0608f5b30c2498a066cf5f0a363d840d48f470a9203347b1892302e33bdc0c98170819b06a47a3854902ce05a491280c11eb601a405f81110a66033485f93a68a933d7c912816f1e9204bc09681a91e8e02fc08880331c96152477b927b1e96084c4918f63126a14cc16d83ed2295248e06094231eb515260608f5b03523d1c7af851b1ec2489405f81110066248c2a48a6d842605c2491c51b1ec205bc7a4803501323d74390c5870c77183c2a9454980d2452c41e919507da235c00482db0d32249a28dc5491e9e146c8a093a88a3705bc7a4851b0c760fb401985491e9e0dbc16d8e4b025e04b449a84591ea2025c7b181a91e8e) (q (ReplayFast.packedGroup 6 0x47ec1f6911f1759073600980291e8e084c7a5876b04423d8410c8f4901ae034406780c51dee02fc725860d039a3d643ab8842839b018c270803904de09fc16385e10d32485a066c01301da03140408ef6801f003c00940c3801a62c4060c0291e8e004c0868f4b0426003e07680c51dee019c4818832801b00a47a3801301da031477b8f57043e00347a9810d1e96064c06693a9001b004c07680c51dee019c0148f471eae087c007916510ee240c40e800d1e9e0fc4442400d801a00a47a38f57043e031477b8067002603b40078903103a03047ac80c3007601047a681a984f6004c06a80d1019e031477b80bf05b61a6401c955509c23d7485d8f5a818700a47a38f57043e031477b8067002603b40078903103a102a060c0c51dee010c061400f801a3d5c0148f470026034405f80970132000c0078f511eba03047a6827d2f363d64061881d227e0cf4c548f4e8187004c07680c51dee02fc061863b00f61dac16140c186ee031414782f500263d5c00680c11e961dac0628ef7012e3d44008800306ee03b484686990eae01f440e8825119a236444c8913229a0e1c3658f630eca1c7cad089ee8183031477b80291e8e087c00980ed017e030c0c984b123320304411400d9eae06a47a781cd04ea3d64009800d00060fb40148f4701ae0314c30810f0816207442294130b7e4af47ad922131dd102e0628ef70803004c076807c84eb0734006800307da00a47a3821f002603b40628ef704ea3d4c0868f4b03264ecc03d4275839a00341f680291e8e087c00980c51dee09d43b58f4b032605b4243884c84eb09d41c7c827060723acc684275818a18ec77b41cd80523d1c10f801301da031477b8067120620747af81cd0c763d620e6c0291e8e087c0628ef7002603b406880cf017e392c7aa8401081607347a68041235d073613d9352835300a47a38f57043e004c07680c51dee47041f680291e8e3d5c10f801301da035c0628ef703263d2c3b5810d1ea606a40e68f59257a3d6c2448003001e49e495741cd808618ec8d7881d001e44fc16241a980520b04a4f402984ea180c01481cd03520c0a1a1c6a10a310c0e13a8603103a004c13a810d1e963d7c01485bf01da031477b85d70ba63d6c7b08573042e020416b818d06b63d547938f5684eb00a40e68303103a09d47a781a9805216fc35085d303523d82181c0bf01860c0cc52818286073d4c13a8f4f005216fc1f683030ba63d82181c34f018a3bdc009857f05ae085c7a5876b31b22214004928b10f90b5e00980ed097509d605f80c3314a632c0c141a98afe233428c4029817e030c2ad40138a8e3d6c00980290b1610547b040298a8e3d6c00980291e8e087c7ab8549018608647a4809d00ea08847b09249127100a613a8f5f0a92151c7ad8075005206a47a7834f018a3bdc05f80c3031606141f6818d05ae207489f911f058a0b2c7a880070d32027c5eb921701d63d747ac836d06863d8a16bc0c51dee00a48a0808084eb004c2a38f5b04ea3d1c110895084eb151c0e6c5d71eb5004e7af85490a8e3d6c03a802903523d3c1a780c51dee450405f80c304ea3d440098f59008618ec8d79285103a02640078699227e3d7498f8bd7058a16141f6935b1eae0fc47a385f10305004e13a8f51013e15242a38f5b00ea00a40d48f4f069e031477b914100ce030c270801322ca02647ae858501d60db47b181cd0d324a120e6c1a91e9e1a7c518401384ea3d4404f8f5f0a8e3d6c03a80290186195c009852d26b603ac2958f5706da108a009c65710ee3d7c2a485471eb600a40d48f4f228216342c28f631eba1d5404c80130a5e1a6416b98ad1ead004e0628ef700ce00a48a0854903523d3c1a785471eb616147ae8099106a21642c58f61274a22447af858d1ec61d541c384af01d209d47a880c30b7e0c0c7ab85d50f9e12b41f68459058a3d24009838f0399175601481a91e9e0d3c8a080c51dee019c2a485471eb616147ae8099107a22dc7af858d1ec61d5488d831701d209d47a88e4b0e3a1b342e585d52ff90c0e01481a91e9e0d3c8a080c51dee019c2a485471eb616147ae8099107a24042c58f610b1a3d8c3e8863884eb3d7c2a485471eb600a40d48f4f069e031477b914100ce025c13a94a7275a459434c8887104218ec7ac84e10cae4c7ca198f5d1ec61b3c1814657818a3bdc7af88210c763d642a385351eb518ee02198d885af152401481a91e9e0d3c0628ef72282019c05f80c32242451c00383ed07e2451416b8f468a93195c2a38f5b0b9e3d7c0628ef70192151c7ad802903523d3c2b88f5d0a922f5a2add8a503090a0e1f680bf018606340b298dc82cf063405f80c30b7e059c14145479ebe00a40d48f4f069e031477b91410ae65eda244c067120645948d78837103a21dc003808102d20b12141c1851e8d06a60148377018a3bdc14183711ec63d7c0d48369a4c63d6a0d4c547050600a41b48f51069645040628ef709120b4c7a6931f0351151e14183711ec600a47af87550aee0da47a8809706de3d5c1a580db00e645040628ef7017e030c2448f4d04f64a847ad85471ec215f434c852305b2062c7a3821f22e1151e0628ef700ce02fc1119911120600ec47089228913010418c8273237601f20d4c27b0052031477b828306d23d441b88f63069603a406d8073017e) (ReplayFast.packedGroup 6 0x7642c786591ec247ec3db8071078201cc21a84209f8f1f8c2c7922d174a4dd27b0c2370fc628840ec858f0cb211b410684591ec248b49ba87fd26421bcc3c687750bde1bbcacf85529ec33d7c8fd87e30b1e08dc51081d90cb21edc236820d03aa0f0404e8f610f8e1d6c7e387868eb753dc95280530eb6043a7e3c7e3046e28840ec858f0b9219627b0c2370fc628840ec91fb0b1e1964236820d08b23d8433b8fc70ddd3f962b992a69fb3084c1214fc7a92a154c9a68f638bde567a7b0c2370fc628840ec846d1ebe163c32c820d03aa5f14984878d0bde2f6c1d3810e9ebf1f8c11b83730b1e49249ad809d2f7249323aec75d0eb61f327aec1952f2d3d6e2e98f929eb31e0c1e283c327d2521a5a2c13902822d127abc7ad0c961cfc3f24f558fea133c266974b0fcd3d4e7b68ff89ea3028c7b28fd9063e3f927a7c4ed0a553d36010803302ad3d2e06a95e69e9315a43438d1e9e8f054c0a594f69e4f61e4793813b02862ac2793cae90272312a78ec10501713bde40093fe9c971eb43f44d6186b60a1a6a7c57b26d13536c6c8573290532fe1048059040d317602f805b04150496092959697a711ac185985918ba56c22a1c44326510ae697682b90a852ee609081e2975b048411281e290a304e40cb885121ed2e963fe9320962b1e34877878694db1624a1549518de61bdc1d549418c86074a406d88d0b02203249cc04901e207a49b181ca926f1bec9f7492da5da1a4a1a3c6f7061611ac1a342b782a60ada491c15302cd237ebac961925da4fa4b4348d9aa7a43e4aca439f8ffe1bec1cf47298e5248fa458c47521de0fa2440c6930d2e1e0c3e583e8885719bc8cd4151877210ac0a883e690ff0e6417a487988f2081a430c5232b25213633c85270d69210e34887cb24e920ee291944c906711d415597de856f0adc0b34805893249a23b5cd1d0e3b188c69646af806a008c0aa46578cae04ec0a08b288caf2dec09c8c4e8c1b028403983712bc1180e0508587272517c63e187cb0999179e7f88fc103223cfa2f2c467099d1756400847325f115f633e95028ab70d54a53454988ea0efc0a593108a8f47bc1e745438dfa1a5225dc6f506264fa492d448981fa446a243c947207a23043808423abb612ca20ac47b2079102e5d281c4880319a4a9d4369875e16a449e909485af1bdc18586ee85870894ad981212c650a0e3c1877b083909d637e82af292d07ae2ba8223120507361b99396835306340ac947082e303f42f340cd9f9607a47b540c988e61342062c05324e5030e2ba80f50ac2181c0e5886110ba237c4178543001202a2060c0ff24dd02fe237979e805335349c58d4f1ac1004e02e9554801f1d0c3a585890ddd00360068f4f30c2031400780be801b3d5400680131ebe00a47a380c51dee003c7a581930196031c07680c11e9a01048cc882310d26324a1b40c1801a0d3c1748f52801f0034009810d1ea60d447ab834d1ea20d4c7b1834f1e9e032c0148f47001e3d6c060881d320a1704c7740c1802604347a9800d069e3d3cc7198fc801f00341a88f57069a3d441a98f63069e3d3cc60909c801b004c00698f3018a003c05fc10f0025003e05f800d019200a47a3801301da031477b810d32023d7c7a58f630aea003c0c98f611e9e3d54c8591c11ead02fe00680c900523d1c00980ed018a3bdc1f680bf1e9e17940068f5f00260314c78810e817f3d7c007d8b71eb6031477b85750aee3d847b186b10af900360078f4f001a00a47a3801301da031477b8067017e06340c98f551e96101416f84bf0ed604347a685dd1ea603040618f6102ce11340668b1b1eb6638c2e08757103a64140f5416787765eb2066c0c3001a003c7a780bf0182004c0148f47018a3bdc0c98f4b021a3d4c7aa8405097e177416f8f4d0ed606340768067089a2c6c84e875703d5030e05f80291e8e03140b840c1818a3bdc0148f471eaa101400981931e9612fc086876b043208847a48f6108ae47ec06083691ec50306009876b00523d1c1108f6104323d240628ef71c9615f43068418817f02fc066881d10fe00a47a382191e9200340078f4f316203047a984591ea263f4139936c817f00340078f4f316203047a980291e8e004c07680c51dee019c8a2803b000a010c020914b1eb23d341f681a8801f031477b800f1e9a09c400980ed001a02fc40e913f058a059c43f80c31ea64db47a882c700523d1cc58845928fa08647a44167801e3d3413880bf103a44fc162800d002603b40628ef700ce0a0cc588902817f003c7a680c51dee0104200400f80523d1c00980d1018a3bdc05f800f03263d2c3b581cd103a18ec7ac827510fa21dc89488d702ce025c04c8f51305a3d720b3c0c51dee004c0148f4703263d2c3b5863b1eb203b403391652842059c7b0952b1eb6488cc6c4275802600a47a380c51dee003c0c98f4b0ed6073440e863b1eb209d4470810d1ea6003407682c7058a1a64141816905ae3d6cc598757107614d4a198f6284eb031477b800731b1073600680c51dee00a47a3800f002603b4033913f3162240c1418219223e62ba007c00d00523d1c00980ed001e12bc0668823039a21a47a582130491073625f8f54801f030c7a9800d00523d1c00980c51dee62c400782190442084c7a48f611e961dac066881d227e07347ad98b91ec6)))) (q (q (ReplayFast.packedGroup 6 0x44f62d981309f734bcc95c92988c23027ca9643438c223f0c7e083430a723ee2869c09523693ee603a85751e1203ec8698fb7021a14d47dd80250c76209c41088eb0b2a1d447e283670b1a03ac9cc82251f723e7404a93a2a1a73c2407d90d311ca208431d85351f75434e2ba871f8eae16521a1cfc10aea3ef438f8f0901f60d0c7db834f2f6d0d0e07d85750686164a5ecc09522790d0e03588e511c623848b088db068616fc2e08f950a3600b40938f9d012a0874481834b06ba618c7e285892e723efa38fcfbd1f8215d48d588cf22c2231c47280770a763eec26c94ed29ca1d5c08085948c233f0c7e085751f4603fc2c988e511c6458441088db105618441a58355069e0d747da8fb71f8a1c7c7de90d31f562f6478491ab8a763eec35086e6a1a709f41948315242a1b347df84dd0a892f6602094368e3f0d747e2835b1f720d3c7db83551f6a01d42c685391e121c7c7ce9221020e4a9c006471f9e120d547da809f06b63ee41a78fb706963e8c38f926d020e4a44006471f9e1251c404046119f823f0c2ba8fa301fe164c47088f911d223fc4729161042e01ac0b789031f7e025c049809500223ed40068f9d0c223f145ec8fbd00ea16148d5869f0ea23c2438f810324425582308c0951f3a025c7da80111f863e8c10b8fc10aea39b430898911f79184637290d30bfa184431a85bf17ae116c923416f8ae203fc0b791fca7ab0d3c07c90cb2f7d4ac607c947b25614f2e249846708b9194e0378053300107760ee865302bd2f16313862316a12eae68f862716a92a7e5e28a9f17562e7c8a68b1296db2db4ae7468b8a9e1a2a9e4c6571532050c55953b38c4e35d25b6c62516d93ea67d4800ca75b387c71386c11c2d4ea6b329322a74f300c60486c118014e9606e854f0c2e186492487810de11a2e31f86168a171a2c2855397a18248d29c9c03f01ee065403d4e25812e0d348b247039c4a1c0a9c5c7f509260322819c6fd20665aec9f4533f88524cfa9c1c43b19e946f68de955ea6f71dfc3c186b6a6eb1cd4956486d900621b414e536d8b12154a975c62516b940ce819868e8adb15b4c498b7f0272314a54dcaed0c4a2a6a5c3c61d170d40ce97682bb0d2d0ab615082ad007137063108dc0a04b12d445d88bd114224fc9754b6fa7062dca595cb7f0c462dba55acab5165604ec09c8c50956b2bb454d814315692e765ce86251bbd30c6ad58c30a04740948118753206540963ab875120494da63c183c52d5d4d8e173842486af0d6c1ab903ea6bf503c309535d9b9a18945c8534d825263aa9a5c5a50c5a170a659c7970f2232ca875d66921d548de10892369ebb08447ae433d86b60cf29a1c57f27e54cc6109988ea623124c989530f88d65522986c4732c9d4c2e04b97e6a3a315dc8e85279806649e293ac78124e906d634181b4a60715e4a4652f98aba55aa979c573248121363d9884c818b06e4062485f8142217a28dc2270a3540163f19004a58719dcbf6430f8cf60c3a960d81730454aae0779728a54f00f4be552a58f665eaa950c5892f194a7ea459770a4e71bccbbf42538862094a018c03124e531863dd8c609eaf1fcc7ab4bad83ee2eb292dc6f524b54a6e37997dca5171294ba8510f88ee443a942c46d2cf946961e291a4a4f703f4955439d8e5a0e7293cc01f253549d62d8961297fb0eec5fe43958f360e5247ac01f11e949ce00e9680a4df1e349874c618f223182931c4672cb549863f896988cab1954afc525d88ce59aa929d87b05f1492e08292baa47f0414a5750ff80be43fa91bc0f130b948d610c97c2a44b15ec2ae94f52e2e2532911c84910ee636c94f457d80e2027c13e811f00be00e41b5823325a21154900857d03094886117935aa42b0db437292d0a29f0d748a752138efa544a907c2230fa24f22903c6f90e5a148498552058d86354a8ffc47b21e947be2239662a3d710bc7aa51c78f164f528e0c2d105aa1d1a8ddc58f0e9146de16a95a4a3375aac1a4519984ba198a8cac78b28fd45ce93481cd234d225e07e8896a0d344b4846845ca0c7418c7c7831b20d138967128e1b0e1e3882712c7050e123862381ce1f1c4e1c0c7124eff9dfe3ce28b8d0311fea064c7a15155a2aa060a8a7c5810d4a453a8b6d6fd0a9e03ac8b5c65303a545762368f6783b247e27b2c80126053d467a88f651ecd454621a842902b145360b48850a2970c4c14651478e6a43ca8a2cbc30c462f028a0c46d03b2589a898d0171fbe064c79542f185e244b61b782daa23f08bc256511187724dea87cc4931eab3d54b2b509d84ca42ea299c6f50a6542063fa84672ffd3d8e2b985949ec3012427d92f301512036036880c9ebf0a0c35b4a218ba62f7244bc89712911d6e2c78237144202747b08473041a048484e8f5f0eb61e347b183a92272043c0dd8bda9ec71d6c84e8f5f1ec211cc1068a211ec61f8c0ec93709ec71f1c3c687e306e6163c31e8459248a3d8c2a9475ba13a3d7c11b87e314423d84239820d024202742c781d908ae19647e38ef70f661d6c84050f18d8e359286acd950c46372285dc3a309a9427651087e3046e163c84e85ed216d42763f1823708f6163c314909d0bd642de0ec8658a13b28647fcc94f14353d8611b87e31442163c8fd846d03b2075410686591ec2006c7fc976f02b53fe63f182371442) (q (ReplayFast.packedGroup 6 0x25f2534d8cd0c2528f619583aa896f085c1214355827e280431185f712d104fe5008d8913ea01d4038806f004e006c0c68355096e056ca38865d0bd604fc4e98a6902820d0e7ca8fbd0b823f0a09fc07100de006c0c6802702b617aca38865d00e604fc51e81411f5a188c1a14a3d80de01c400d818d004e056ca38823900e628f209fc07100de006c0c6802702b6179c2f580750f2e424449e893b114223c4b7089c70b3e05a42e28fed1e2e3e542bf813f200d12de1aa818d140227d403a807300e201bc013801b096e270c0ad895f28e208e42f585e71476425449e89471142230425a847b0836277c87b816908fe04f47f68f171fbe15cc6b04a3d9372271c20d909508f623ba25bcd8914a90d5650089f501c2037c039807100de12dc89894571fa20d5451e8a5914e6277c2568fa294e701cc038841b2ec611ec7ea8a4a947b28f47c789de947b3f9c038806f212224ec47887971e8217ac51d864102d228f4352c5a50b890d567e884b700e201bc500807306aa3d043528a79083629ca53cc6a5096e01bc03883551e823f4450087e128aa29ce2f58bcb0c821ef430e8a5f127627942cf816927bd1a9625b806f00e20d547a08fd1031a009c00d947502ae51cca2b807322621e344fa80e101be29cc77f894f095a5d8c54186a51f8e45c2539c07300e211ec20d8a390c3a12044ae89e4947311ec30e8a7912bb0eecb83435593ea3f440c68027003612dca3a815700e201bc31490392ad2198c53994a91dfe187451c835525ea29e21aac07100de12dc4fa90090c5255a4539861d0cc652a477f9453207227f4240895d13da188c1aa4a398c46417438089db2f6628e282ec7810efa515c038807300de44c403a86bf22e21f443528a8294e740e4314818d004e006c25b947502ae515c038807300de44c4071841b24265d8c90f92f50c3a45c43528a72a07312dc7f3c6290fe6198a7e8cd8920210d56a2b857300e201cc037913100ca17043198f171fa203dc2c988e311c2236c48193030e1a0d547f7917125423f9a25bcd89096e404652a86231469401e3119436896f037c068818d04da56cc0fb813308ee08e43c689f501c2401c3cb9009202247d43de8945128e0eec85e845f08c6214c460847b06624b440cb84b70de605a4a515011a00e0fb406f80d1031a09b4ad981f701c212b4a8750098bd62802803c23913ea01cc038900713be188c4ed50078836515423d878f25bd3fee1f8936e9fab1a9481e4fa389023bfa7cec07100de0714a3889669b1351bc2fa80e101be437c25689f51f3a437c03a807313b2286c50984811b123e8a7ced0df00ea01cc7ce89d91436285c24087f70f7e1e9c7d1d06b14293e7686f874f1f3a1b0450a4f9d81c6038403a80730f4e4a8a7c7c7b128a927e603a80730cee1cd4ac649f593ea27e27c6c4f50b7927d631189f484bf097c63a4f818f0a3db47bfc31308c53dce03096b08fb71bdc18592fd08c21de43c183c1046e1f343ed92d497ff116c3c34bcd88ce124cb3490f897971e543cb89e28d9f5d247aa46b3888e4272329c23f230603e40ce45f39eb61a14ad145af8f164e6caba41dd806a009c99f921b2fbd05ce2b08924819b1ac4b1180cd03ba14ac2c581730f8246648f4417380de020c16780cd013600e435586b30ca605cc8f481bf087321e48eb41dd80de020c16780cd013600e416980870d561acc29480eb03ba55d42d787c90ef2073c8f441dd828e47a2066c2cf05a6021c041806f019a14ac012803901d610e40ee90a288730b8435882e5019a14ac01282cf01061aac359806f087217cc95687c72ae917ce871846b2aea1f1c1a4443980de1acc35582e701060b8435882e5019a14ac2f98025059e00e42d78b1523465a5419f86f11ee62f3421c8c310d8e3dfc5e54439867e3e045ff843920c63fec18c86ce9f030cfc7c08bc8979b0b848d1969505ce033429585f30d621aac37882e51ee60cfc5e68e1318023e068318ffb0ea61b3e3679064979b0b848d1969505ce033429585f30d621aac37886b301060b94167802500de3dcc19f80390b5e2c546188bcd1eff0a5c21c4f73ac6e3844ad38e209e930274aae40cd837e06bc8d182e501060b9c17081b9059e0a0408885850d62162c3559695298a1ba433187c10f8a41740b9834921c63e347c08f831efe3dcc7ce80cd1e92401c7c74f49a0223d248044f9da0be41cc81d97cd20f13e3e7c790711e9240e27c7c561018641845b44f8d801a3e747e08fc31f463efc7ea81e901853dfe7b58f8d04423e2c7c78f6b1efe3e343a8806906b2461a7c1d4231f1604047c1542381e603d483354198f821f2426a51a38a6e015c8d141798ad2012426c86e7307613f2008d87f002205e2305c60b0b0e52522c0c5810a315056235845c99671e54659517d8ae215842c9917d01553e0604b809301323e0295cd2b916f5504e37d954aa7e7233c46384fea2c701b42c09162a0031fccbad4fcb8f0e3db62d98f6c9edf097443c4f6d8b6200e27a9cf6d1ea63dbc2b49000819b3f447e58fef1ed63fcc06682110185401e0b082131faa0884803527b813249ea95ccb632523189c6b8526da992233a910c4e3174215528fec57731c9400e08684c107553f267e4821104323f327e4d0031f9147ce84686eaa36b11ac18591f2a3571624bbc41e183c2) (ReplayFast.packedGroup 6 0x38c31485c12ad229943628a6681c701bc039819b1026064c500813f004e063c782801b02b651cc79994c113ea08fc11c844f12d2038c068802b1e6a196c3e689791e6215542a986f70c1e4fba4bcc07300ea01bc79789790b262394471916111b65e3c98181690c3a10a44ef497981a201cc037802b003615742b08f2d26ae3bea409c19b089e25a44b587d3140204fc039802712f2265c4cd8191102640747cf901f1d2e03eca3991590cb61f34809804131b2207441388cd11d616644eb89af2035275e07180e101a201cc015929f0aaa40844a88755202926be362978a9027079407180730056197482d8fb103ee07fc8078f7d0432046c01e92a7286e20742b088571026415a4cdc07300de3c8432e8f34932f066c22789550bd625ac3e982210b82299451d87930f7a24f447685a3026605044e3816705661b0c53045a38c3a18d447d9161248214542d185bc92f30794071807500e601bc01590531e5e40640c8865d1f5e41540fb81ff044240347bd811b254e030c40e905110ae204e2a9855b8bfa072a227c07500e601bc22785730aea3cbc82a81930cba4062227c07500e601bc7999053032615fc80e865d20b5066e03a807300e2066c7f0844f0ae63f8a227c07300e201bc0cd8f11027e27d42ad823f1402009c0ca8f9122b23f5c020807d104e23ac4b5844f12f23f8a2adc96b089e1e4c3de894510a601cc038806f03363c4403a8fe1032e00fc7f198d901f615cc4cb444f80e601c4037819b1e2201d47f087d30ab6113c4a288531fc6065c5258573007e401a2adc7d300e601c4037819b1e2201d47f089f512d62554500813f004e006c11f823b032a3e442f5915902b629945258fd7085242543ca859f008227ac49d861d00fa22a4478881d07ea171447c84812ed5066e4b589550fa6266c0cd85eb14ca292c84a87950b3e24ec47895050afe1712227c7d312d6156c4aa419b9336066c22787d313ea25ac4aa85eb14ca292c84a8795127623c4a82951523051f7e1558166889f27d44b589550fa608fc11d87df0bd60d6c1a78a65102642520cdc99b12d625543e9807500e201bc78d819b0bd6299452590950f2a167c4a3893b10aa23c40cc85c5026615fc227419b92d625543e9819b10aa251c2adc5eb212a2992227c07100de38b403a8f1b133625a44fa80e101a208e411f823b17a2156c1ad834f06ba3c4c78c8f151e3e113c3ae8a3d0419266e03a807100de266c3508f1a933727d44cd823f027e280403a8071004e06544d780410d423e648ac8fdc935f01f440f886f12d6280409f807500e2009c00d86c30d423e640ad83cb22b23f74138829e933725ac3c987bd128a214c03a8071032e066c01f86a11fa619747fe8fff01f615d4c6c8997904e23ac4bcc6c50b3125ae4bc895492d325542f5896b12d226224b5ca01132e18944b5499792aa037c0688a0104da17d44fa87d300ea01cc038823d0c4a292c52a8a3b132e3f343508fd2932f27d484a894510a61f4c525879312be2804013801b02ae037c068826d027e01d4039806f02d2058c4ef84291386500cad686531e063e7c7d2851322b525563e98a01027e27d4039806f12ce28544aa878d0852110c4ec8a190f42265c4c0823d26de460cad0847b06ee286c234951f2a1e29e417a4997827e255422187d3142a11dc4cb8a190ffa471c3618a12932f04fc3e98a1512aa110c50c86c5142d25563e9813f142a2554500844d00e228142fd861d0f6e283c31e93f492ab26ec5008967004e006ca4489d9140a056c1d796e10282227c454895502d2260e2f68a0c92ab1e8403a807128c60fea3e9c13f00ea01cc3e986b90e02260c50c94890f4e110c35d89bb0f0228144ec89f51402259c4aa8a1b0c4a18744c09715141d25561d7879d090256544a989552e322284456917b07f1260e3e989798bea40423e9c7d300ea01cc35c870112f251844c194c3295a18a47f585eb1435260e03980750d721c04535903d08f65d9c4fe497993ea260c3d6944f12f2284c2f58a60930701cc03a86b90e02038c07092310f6a1ecc4f197b314d525e64bc86c70bd6299a4bccd61141a286ca61864729591f4e3e98d61143651843d68a17289e25c63638a128fa71f4ca3089f90f5a513c4bc945d08f627d484a8947118201cc03789711306441c17a4983940204fc3dd844d13ea0aac4c18a7d2cc226ba4c1c13f0f76280422682ab13ea06d4363899713da08f49b74971940225c24bcc7ad289e5184500976712f225c64ba86c712e125e684a893b11e21e54a8486290c8225e452286c714a125e62cf861d0b8a05a44f247d380e601d435c870113ea425449d90970f2a25e423d97671306266cbd987d30c5218b44f289df25ea29ca4cdca59140204fc3dd844d08d2189451c899a92f301cc03a86b90e0227d484a8947118224ec47888a9127a23b43ca86991402038406f807100de40f44bc89d7095a27c40b490f51e320fd47fb876f0b8a15fca8a84b293af28044bc8075027e01bc21489d714b2050429e859f1f19362615995189ac301cc03a86b90e0227d4bd9903d2f122762485c3af1215260e3c0877d00ea01cc35d49698c46260a1aac7f32d8d04fe09f8355140225aa4b0c9690c4e2582541c97d0c4e276a53cc0e101a21fcc8fa909306621fac36e92d0940317dc5004a738c4a))) (q (q (ReplayFast.packedGroup 6 0x150e1dd854293930eec22093288b4725ac23695fb0c824b2c0ec97152a6e168ca9849c78c82269460a86169387111c2fd496b8c4a25aa459c78d08ee4c82370c7250c820d0c37088b30efa49cc22c89a4937b101c34249bb92c234d24dcc01b01ce4b924dad59b2e8d26b63d88980933f188c69349999a5e265e3118d1e931f1e341dc8f4e931318945ac49838d8e30124c0c01b093247aa4becce30d8e33924bdc2d5258525e62e786b884974964125927292ef1bcc39289758fe21d7a4b9c61f1a5925c631386211a3925b638e8d1d0c3a346238ec61f0e3925ae3118b4e8fb711ac3ed4969991256f45e7496781764f9402d853292cb11b4bc08a2492c7110485e4955803611a40ec895525ea054c7c049618c4634924afc01b1eda5e8401c495582ce0eec23481d918ba4bf48fc46e18c821e043bd86130dc20d0a479c6dd0fd521f6a9b8b790dbe54ca40bc4a32bed1a6e2ed87868bcf0f241dd81548bb7006c8f845a38b6246ac1a14427829209da1dbc7352f050d0e3209350858b0adc03a427780365aa2125c67d2f4d059605791b482c7595c3b9877d0fea124c72587eb08ce29a4a94415f8bf61ebc0af955b27e904fe39a93fa81bf111c26540d18dee1f3203ac01b2a664bd41838f6c80e708940fb826c80e317047dc406f8036054c88440658ffa1d7a015c11f0309009e2ed8184803701940158449004e006c4c1802a804f17d4015401b805617d450080650056009c00d806f12ce01c4a3a8157262a285467a9099142e1b045094071940a0194131834280df28042df80df12cd00ae015801b00e21434032801b058a009c03a815b087601cc03782b305ed01d6032807508e6109c1cb80d1003659b4032826300e901c60b182c512ce01d450c85a300ca098c1628071004e006ca3a813302b617ec12585bf28ae28144ec90910c3a24f44a28a0f11da214c31e8165027d01d603a85eb076d01d62138065072e0b140398071004e006c34d815510fa255403a94750982106c5e58277133e23cc4d6427790fa01c44aa807300ca109c00d8027058a1a6c0aa807528ea130420d806f0bce03441cb80b32806003413b80a50ad225ec4c78817131109de51189bd13b60da450e407592aa21f4162869b12be5db40328073084e0e9416280752da209da4afc96d0f2a257c4b24955858a25544b0495f92c60ebca01910c92ab21f4032842f17961a6c54188f3131e5dcc4e348f391e625ec1b4898891e75dcc31289c290fb006c01382c50d360554068842700ca0e5c0598977136a26644e9813910fa003234dc06508761a6c1dd92fe90fb029451a469b858a009c00d8156858b40442fb82c500ca10f4213807300de0bdc15989710d351f4e4008269099d1a6e03283a5142d0b1603285f70d3620041628269297e198c2ea86290fa611ec7fc47d38d36019413496628d37111c0324427884e0194039806f08760be2213d011084e019434d87d3085e26e43cb87bd127623c4223896300ca20043cb85eb1386271c2cf862502d225ecb8d85c48d371a6c03287d3088e10bc013801b02b6277c03286250c3a25f44f2881384c651a23e9c07300de0be234dd01100e601bc8ba424baeda092a213ca19084e168e0328a05088e10bc21d896713b226ec3cb83690c3a5dcc5068a0f2dba2602213c06504f20ede50283438c4a2602162c06500e201bc13481c484f32004239916684ef25dc4ba86c512e5092e032807300e2109c909926e848b064c0c78e2a8337092c05e824482cb05947f98217032d04fe032807100de009c00d813f1f8661ac7a0413f8afe168a071c0a5064d03860b483af11e5037e0c68a05141a01d403880270036056c4dd8f9d028219741a1406580ca2804a68406592d22554500813f01c2037c00d819b0bd6019411c818f032653040718a3b0c3a297c13b847708520eeca34970703b212b4bf282090c8247d4aa2861684ef2804013801b02b651a2071c19b00ca064c0c780e30fa6280409f807500de009c00d816904ee292c4ef842902b61a84785427792d6167c3e989550bd625e449e88ed033601940c785bd09ea058e03a806f0a79019609f87d312d625542f58979128a214c49e88a10336204c0b4827913be10a44e18065027a067402083d480cb038c4fa813f0fa625ac4aa85eb12f2251c46082790336204c0b489df0852270c25a893d114209dc19e913f103a21f447588750972257c52581630f2a24ec478807500de019495788070b4e144c2e18f450aea634213cc19b1026058c0b4896b0f2a04fc3e989f512aa17ac4bc894711822514429893d11da24ec071859f058a05044e4899713ae09e419e8875076e1a6c49849d78fa625542f589f512d623bc4bc49c993ea25ac3e989550bd625e44a388c1096a27d44b580e30fa625542f58979127624f4476894510a6251c4608813033605a4162814108f6275c30e89c893af280409f896b0f7611344b489af88da5282162c795058a0672409c7d312d627d44aa85eb12f224f445089691476204c4e381410c3a0f448128a5f075a11ecbbe42c5a5c2167c1ad82790b7a0b1425c8043133744fc40e92ae932f2994214945892f31ef484a879314c9204e071819b12d604fc4fa84291ff6278a2adc11b0ab5113e2b9851481c7066c4aa85eb12d61f4c03a807300de204c11c81931e5e) (ReplayFast.packedGroup 6 0x125424b8fff87463ffc0755009a01240363118ceea013063416a87b51ff6401e7f9847b1fc13fce1e08ff32ef54006adf96ce9ff7188c6cc4431804a3fec21785d504f20d9424b83a301d610c45678fff8a42449c4ed9592886310bc2ea849704f20d9401283a301d6077421893871ffb18fc8934ffb9ff633742fb8ac29ff70b543da8ffb16062bc43c887bd1fc224ec23d83c1135e0bfc57a4ffb8f7610d42fb8f591ff33f8423d908e9fef0f04236963b09463fce5ee842483af075c89e41dd8f6a4fdc23b83b9004a4cfc0ee84292fbe0b544f2841d08424a94a044fed88f626ba7eac7410e7e03aa39bc497030910c616a87b508e600944d6825b086202344c382f7072e1cdc3c087750cf64844aa1814d04191cde218808d130e0e4416a87371fa93f9e0b0980e9fc74e34259487f811621fa7f0d101128e230481e8fcd8ea612ca47ac48d085e423a419d0bd056220cc234878d078200943da82d5084223d413b8aa909da5b4205fc3b9017e3f347eec11f08413f563da86b71faa5b427ebd6d109da51da7eac5210e913f4e8d294789fa30b54b484737804a1ed416a89870d6e0e441d187371fa2125c0754fd1804a0be420d83a302ee03aa0a8c2b102a13f3650b979c9f9711acb0f48139f72204a7e3c43b2b660eec86882a305623e8c3c681251f622a0c53e867702923e027dcc6c71a4a188cc124fb1824a581a7d7c5ad15053e9613590ba9f030eec23390d108760ac486c95b3175704840ab4813975625b47c09101102624f27cfc6ff1ded204e4508c811a5e3e7c409961b18553e8e1dd843b2651204e30e88131a813e7e1dd8d2f0c4a18745aa8d412d7e5b742fd498388f625724b6c96d1756555c4bec625304925b64b689991f023df4161898312fa440449d9097127a246445081d9006211b4aa3862925ea54cca9b878505fa14fcb839323258e08a42a18cbf0266006c87b8c3e9f3b063c895496d93320b0c018846d077625b40ec8f9c9307260cc124f9d92ba3e64991823712aa06d27ccc1d908da0eec4ae82c5046e4c8a7c6c3bf1f193e46237980881bf09a406f4f8f8c4630927c6c25d041a52948eb91b12ad1206e40d889e9593188c5644f87847e1874b724f81858661c27bed87318f93dee4008263019134de40093d6933f267c69b4f6d8c4a555a4b9c96b12e52136380884c9eb30b0c6a890f11ac53d5628384f29e931cdc39c80ea969f1cdca1785852559214611e885092e325c45a7424b8fe2092a7a3c62718f53d16be487e696a71eb45e64b4f96a6187c5a74f41804e106a79ac0d506e2023c17a4f338c4e3492798cd270c4e2d6a797cff11fda3c5c7f78f2d81f64ada790c22703113c7e06b80e704d93c6678c8f1b9e3615842ae8f869e3741c42b48f889e333e2c83c856520e53c561a6903e9a571d1c3f5462b88e626b223ec37f212a251c46084b3127623c44548795230608fc11d85a5075e442c0b4847d0d8a0a442e283fb0c56448261cc4a9200103863d180e093870bdc4e182f2978b1ac417a49c38216023a4dcc0d901ca26e22a1c22f2cdd0b0e2a1849326260b0c2248c388b4704ecae342c38a865c442a18bc50b4634ac2d18acb1a6e1e542a181631a6e124c98984670586270c4d68c2716a25dcc63e4f139e9a0fa2788d31314c30e8c5304f0b84d603aa4e1d7110926270c2ea4bc584d247ba0b1c64102c50b0e249950f08760b0cb314a23a7fa19345114a09820e02e24cbc23d2299150e2a189971412346430f8bc513b234b200dc01b1f01184600d86109e0b006c7a446cf80361b3a781c01b1f953bfe00d8f6c979b006c5e645af803616ba77dc01b21fd0ab600d82ac9c13006c8194d618036497268fc01b2749347600d93a899cb006c9b44c3980365b5a60ac01b22e5301600d916c97a3006c7aa468980361a2225dc01b097524b600d892c9797006c7ac48b1803622c215cc01b0571180e00d8602824b006c0924b1580364b92554c01b29ed2a0e00d970c94fb006c7a34a7980363822539c01b16291ca600d87288027006c0094a6b80364d4a534c01b2f35073600d81cc94cf006c9764a65803655d2530c01b23a9297e00d97d094b3006cb3f438d80360e3252ac01b2e91294600d92e29497006cba548df8036237a522c01b2509093600d824c947b006c8874a3b8036555251cc01b27f128d600d9110891f006c2474a23803630e250ec01b21dd286e00d909a9433006c89c4a1780365bea50ac01b2cc9284e00d966a941f006ca7c4a0d80364fa2502c01b2389280600d939493fb006c9ad49f980364df24fac01b273127c600d92be93db006c96e49eb80364b9a4f2c01b2435276e00d92488753006c1d442a980360aa2075c01b01d500e600d803884971c94185824a932f265c4b5424b84961f924cbc9970a8611b49da89da93c711b4a528ba50369277e2519268932f25ac2a1899708da2fdc4edd5fb13b3006c32092cb2e1d265e2a1899712d61e343f894a513a722cc0da45438b46150c4b9cb510c4e34622a1c5a319ae276c23695991a6a34bc2a18c2712e643844ec8bc318fa0a5c1bf92270d8211ec8a38d3092e7346430f89d31a59150e68c846d2b32150c37f89d712e5276e2d18d351a5e1b1c69b413b828604ec55449d9894658e436e90f293af3cdc320895493a71904a9b96772411)) (q (ReplayFast.packedGroup 6 0xb543da937b0d6e1ae43ba8f4e83bb071c16a843502ee11ec0ee81af2bd505860b08833121e24deb01931a921f071c3da82d52f46380c41983b102c20094b9a8737090e243c49b4487988a314a0b0c161038e380c12983b10bee121c5488791151233dc5dd8ac1052e2d14ad64a898c4a2d245a38b8915112a4668086251699121e0b081c71c06094c16a87370bee5cd43fe8025162a18a42439777126d121e6808ac71a062e246894161838e380c1d882d50e6e17dcb9a87b52f4600940b0847b121e2a742439100921f11ec3fe8b150c52253c2e3c1b5079b3fec6e643b18736504a0b0caef0f22071c16a85f722022514429893702c20ec41d98c3116e10ec61d88b2918622e021d8caf11522050c57b4161838e17dc16a8aef126e44044a288530f220ec41d98c3116ea440449d88f10f2223dc49e88a10f6a0f045e4980f05fe2c5c0b08bdd16e60a5c30a83cf0c521dbc2e243b3b0862a3a1d8d101127623c449e88ed0f22071c3da82d52f461a643a7859f0c4a0f345c485a90282264c3648991075a0ecc1d895ad0b7a243cc07804f100e058426c85c6879b18942cf9101127a1e4454b8a930cd22bdc49883cd239924de16a87370bee5cd43fe8025162a27b43148feb0e024dec03296e7301e2f7449b4aef838e0b5439b8e030bee5cd4b7c87fd004a2a7458a8f59010a022c50d80eb046a603a54ec74f153a36dc3128b84953b42544a288530f2a4d7454e8aef16fe08f409c9183204a067462a95ac953b2a7457b4f59838e380c7ac8db70c46360a7acc1c71c060094b9a82d50e6e27b43da85f710661e5484a893b11e223dc7ac94132a96318c17a87cb2422016cb554f59804a0b5439b868912825c9239bc72d0a421ae2129c2d50f6a009421783a5073e5f1c4c380551eb2094c39b95c317d20afa129c42f074a261cbe3805505aa1ed4012838102ee094c0438aa9092a4b6c0754f5980aa10bc16a87b52df2023405f8737057d10563808414986304e4ba7823d032e0eb47f3473780660f0c20e8737084105de21a82d50f6a00948e4985b08364dec2c681770e5e03ac562c689010e261a47ac43505aa1ed41c080251589077616a898705ee0ddc1478fe2838f1eec47a8c390f7623d40e385ef0d8e17ac7ac8ad31a6a1e443dd8b29186207747b64f338c3a37fa47ac7bb11ea071c3638d3f8d863744685c62321992e0e3e5845e953310bc16a87b509324f044d691b7050619343e4802691eb23d454c81c70d8e20cc8034ac58f1a0ee40a88aa91fad23d647a8ac492b316943da8d0b0c5a1e0c4ac4ac5838e1b1c5628d3f0bee1b1c7dc8af2958b071c54c86c71706502c5628625212a2bac4a28947027208f442988c12b5a460c25a819d18ab0a6414b83512f7d2e0e2fb8f32953323d40e386c715322e0c69f85f70d8e2bcc0ee8c551f73502c6d98b2982822bde3de95ad221a24f4343876f29652a660e386c71f722bdc54c883316512a663638a9917122dea57bcaf7038e07743638d41989e31063118c4095ef071c0ee82d50d8e2bdc562cac519fa2e262cf81410f2a425449e88ed1a812bde3da9095128e230457b8b8909692bde36387b515ee425449d82391fee37741e0846d1fe60bfc23d8dbf129e076431490009fef1ed47fb4af7a12a251c460893d11da1e54363859f0c3a3504099814115ee3fcc807d2d928d135066a095ac9f7317dc7dc81c6a0134f042c79520a00f18946274f5f87821234ac495de92b31e443da96d10d6e144438085c312b252426a0c6870b792e2623d8ff292fb099c0e641c7971225f40e34c398bd600a20e3c1c717122d54c12861d2dba35025c4c5eb038d23be3168795212e23c4a48869d2695071e47781c7171a18946e448ef8d8a23bc0e38b890f76189c866497b84d610bc1d184ca91df3d7c477897b0f6a30e416a8fff8fe60f0425195b9084a19345ee818508ca00cca214ff98fe61904adc4f5f91de2b3e2fb82c28bcb12342f248ef91ea23bc5674bc987823fe42124acf838e2e043128dae91df1ed43dd879511de3d6416a8f5f19ba071c5aa87bb1eb22b3c11e83c11fc2460c23d837f084a2f247fccbdd28813d7e66e84351ff1342e31685a5083a108423d81610fad23de3da859d0f021e14b6884250a2205842e344318f6a10c2477c2d50f6a071c2fb88330c12312467b8ae7155e2dd46e6823d212a594c7f08945075a11ec429842502c2065a419c429106518ae3128b248c131894ab7443186ca0d9c7af4381878a5cda0e3c025038e18ac2188de9004a18ac68783812db110c621886c51bce071c3048df70f76187c86646098d8a342c1c0c7b10c82542423d9747212a08e447741c788621eec01490d518c200943628de71c1e071c239880104c610bc26784d5092a125c1d180eb1b8a449c31f861d1bed071e3628a311a163ffc6fb862d0bee2bec84a894f1fd624f449d894708f6120c24288f711e223041e0977b2696071c304838109ba458a7ffc6c51a163fb47f04431a1aa1ed416a8431058617dc7fb4d3b8c462b72218c7bb004a10c4239842f1002098c26784d508f6125424b83a301d63ffc7ac8d3b1ffa3504316894e9fff11cc131842f1002133c24b84951ffe1352218c43119ee10c480482d50f6a401c2188dcca01317dc69744318f760094218818d201210bc2ea82790bf6) (ReplayFast.packedGroup 6 0x344c5628c65120e34963118da8920f0504b299101075a24f449d86230c4a246484b8da3120e2daa690cd1315df06340c08ac5017e1e2c3da866f05aa5934a26858d15dd344e5628cb91a072bac2fb8d3499e31f2c46f4cb9958a32e4570c6230bee2b8265ccac512c131963118d9c98ab200484f4c3d9dfe184a577c3c115dd261e16a8435083606bc4c34c3188520ee4159928716c530a636280bf172a30b25f8c2b32fbd2f266278b9588520acc85e45c3872e09e20c0c5c30d8a02fc5628181172a17ac6984b95817e2b140c086230bd63482483c46d2679170e05f85c3158a06045ca87930f7a24f449d8919212e2fc46ee8dd7120e54fc29f860117912fc631185eb1a492f2e5758bbb8c462b825cacdd117761894b6e8b9497934a746df4bbb9e6637422e1c7b70f16009437a951924b6170cb0c8a79878229aa3a4c61d1a6106063db878b004a19bc16a964d1fa2513495285291c4629e45c18b850dea06043a44b85856a0a9401c418186ce5a540c08f3497070094a4b9619056a00e253cc7b705aa5134294964d004a10d46f98a792f8a0ad4a8c4b77aaee1a425a6c66f0f6a1e2ca2686b70a422bba206c7830ef62d34533417d881a05f40134b4d823e1092577c7b52e865f14013980e958b02fc37c8ac52a960e9c032802511be2f2c3fe918515de17ac2fb883306ee2d14a8c87270e520ba416e817d0836073411b8662968b318401a87fd231a039c2c78b450cc649e411c918319d92d16136866295df0e9c37c88df0f6a5a3c90382d505d22bbc0754b39a502198a594c6430cc52c1e3138b1e95df05f42104ac5817e28d6b65897290671ff41d2850e8b871e2c3388e2286c30c541b0955285535a8419041c7855219cc51a40bf804a071c3fe80bf0f6225dc93f88330b860ec42fb89650d120e743b287330f6258e48718ffe958336bc30e8de0952f36c430e8de28d031a046c749658f6212ac32687e890fb37dc30f8d909067277c05f45a996ae189c69040bf8b8620cc54b85eb079a071c2fb87fd017e00942d48dc51b5e35ac84a893d0c3e24646dc887d1b8e1bccb98954b00ca0e9c39387290c862c5243ec70f120e40f429f847b12c916a60e387fd017e16a41dc84771166440449e893b1232425c3118d91267a364a2d4cd3b0c46440449d9097127a24640e387fd017e36446bc8c3b11de16a46c283ad08da26bc99e847b1b26253c314887c952f20cc54ac60913a5297e30e8d0493a72ce45ba4979ac0a33da419c1c707621ff44bc89d3017e1b0c2e181c712f217dc2f5883318c20ec452f8dd5160e2ca46374a5f8d86120c3619101127a251c45088c114be2f9cb0b829707aa04cc47b4a5f8d862ca43118ade906702fc361883319f2188c67849798d8602fc48780bf0d862566312862316cd243e6b68b768ca7189454a45c3933202fc36185139a6212163118d20890730f43118c4a826f08f484a8947118212d42428483128a214c49d88f1127a22843c981392e9e04dc0ce86532b5a5fa43b7804126aa46bc28986310b8523de80789ae91eb4dfc62c48619dfe186a419c1c70c93119c2468bf08bbf32fc05b97b8897316ac8b544a1849e133a229c7ff0be21d8220ac7ff004a1d941d482570cc50b663da841d083e0b640be9400873b1f2cb9f41ad883a06b42124253895203aa126c49f094203aa0eecbdd2a1d05ee3c6962f197105de270964282c309340a681c4817f1ed40e3802505aa0584952817702f610bc1d280bf073e0bcc4c3805514360afc210867b03ba3f44ae19419242105ee0e3816105aa05ec395897927f905ee0e3816102f60b5495287b52f46094c1ce86b90a52155494e8414873b094c0e3816102f60b5495287b52f460e7420accdb0c3a335a1cec72d0aaa4a72129c39d04a6071c0b09101128e230420a847b0845105616a937b0d72175cc074253838e058416a86b90a524a943da97a30aaa094a1cec1c702c20b5495287010e5a1cbc1ce9101207a3fac4a3847b0c52230420a92a50f6a5e8c3fe8555253a00941e0980f0ece2c54ac38b82882b0ddc22984b8873b0e74129d29d2e4907763c085df2da10606031968882f7071c0b087b505aa148c63288610e6e5a5ca8d872f02f619240e3802501d61a2404582f50a7a4784535417b9fa21e0416a87370a460094ab6818114be1a2404282f500c614f20bbc2d502f610d4af54161838e094c0b081dd106630740e38e0303ba05840bb88331852425449d88f118662b143c887fd05aa10543b283770cc608e48c144158f2230a40e387b52f461c04397903d08f623dc1e08bc9301e2f7487584650f925ff20bbc1c702c205dc21a82d50f6a4dec35c890f0842162c0d5956882ef071c70181dd02c223d4619841502ed07760e3825302c207747018ce705aa25645628ac115de1c0454b890e95df440449d88f1212e33643c887b5207a591c23d8cdb11ee184c30a90b917ba5d92562c2d50c523fac38086b90b16243a560d101127633643da8ac126f61adc35c82ff0f0242e43098cda9583071c3fe80250e5a1cbc58a4959838e094c0b081dd19b2380c67383cb05aa10d44ac8cdb24ea2b0435c890f2172162c3094ac18e5a05dc21a87b505aa5e8c0129275153a190c56289da953b0c843094a979e3e55a20eec16103ba2a22548c6590cc52a263dd85fa921f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c05f828302ea10bc206817d2ab200943f989650952205a0bec2690e6602fc09b8181081a05d42178283095205f41c0853b05fd0e0623d837720065d1c207417d8e6602fc09b840d050609a40ba842f004a1fcc4b284a908f61ec4349898119da05f44a388c1096612d41bb823905fe198c045838093031e04320935f06851a5e311861f17c5103614180bf026e06043f987330f623d1416887e706ce0bd404280d52a121904012865d0a761a4c34b9559081a1f2c05b820d10872d8c17bd6170d8a4ae20bac283004a04dc3f989650e6602fc0c081750952126404182f72ab2205e29d82ff073203ac325866304da183623c919485ef09a439980bf026e06040ba8499050600943f98965095211ec3d88817011614ec07583ab0d26192c17987810fca18343318613047233b417b84b4902f1ccc05f8137030205d425482ff06ee400cba38733026e126423d8269081f33b425982f7917a24fc0bed09502fa1ef2141c08304d22a220bac7f30f6254243f38f450c9647040ba41d795a22b4a0d6c78b26ce10346c7417d8f262a5a0bac36705e5020e2fb80bf026e020c0c082b5051e1fcc4b284350e661ec43c5802503ae06b4941828308f612642548411081e05f404380eb0c9605d2141c733017e04dc0c087f3086a1ec47a282f705a25c720d6c0bf010604dc0c0873304d20ad425181ac82fb05740e2823904ba4e3c141817d1696050c67e440f82660a0ead6815c83af09a43ca87931a7906b63f984350f620094a848f4505ee19049a0855705a206b41418dc309e6286a0c0c7f312ca1ec4012927f03ad020e2fb808282eb46644b94083817e04dc3d8873302ea060404187f305a2128c7a243818c9603aa17bc7b11e8a1f9c168836705f1020e21a802507020bdc0418a66830310d43d8878b004a5fd434886930f861f2c4c0818105ee0bcc04383ab06ce12a43f341818f620b447a28413081e46e40c041758df225d439881750fe210d43d88025206e57cc3c180eb0956630a399c0bf0cde1ccc21482b310851cce09b80bf2c9a1cfc3d882d5289a09a495e802504d204dc3998a99017e09d4b26873f0fe61d044b288170cde1ec43c5802705aa5974c0787e3162a11ec7e980eb01165a5414782b5054a0ba405d8f03021e08e46768b63271e4c6a40bc26915121cce40b81368ca72e84919873b0aa50e361c6826b08e2134202dc05b00be0832202c66f289a1384b2242ff85f6101417a426993be04da0ebc6890a1d060621a85092eae015c0e282f705f60b44855417d8d8a337a0bac4a90e665da20aecc2f0d8a30b209bcac5017e060409b815d031a09a4a8c82b302fa313c62986c502ea312a0bec0bf04d25464159813703ae1b14afe815d017e09a4a8c82b3031a04dc0c08c4502eb02fca8c82b524b61bd4338878b004a1ed416a964d02ea513438084e1207a2e0c50d847b02fa603a134c13703022b1405f82690d8a194c5ca8c4b05fe309a329c269017e04dc012865308520ee4159930117e2210cbd787cb1852237c09097a91861194e09b82690d8a194c6378625164e261c6118fe10c3a11ec4d78c5a930f09a436281370ca618945938025085e175413c8495092e0e8c0758ffd1725194e09b80bf158a060417f8f8e84d304dc56280bf1792075e05f8b9503ad057609b80bf02ba54641598d130d8a09a46258aad086a05d2134c15d1ada344c36280bf02ba546415981372bf905d692d86f50ce21e2c3da82d5289a46942708b8282bb04dc56280bf02ea057413486c5189605445744269989e0544575415d82ea02fc09b8cb90d8a0574558842907720acc943865282bb02fc0a8813702ea32e436295fc82a3054421a8025056605720ebc137158a31020aec15d108605245334175826e060456280bf0f6a0b54b2682ff289a16344c78269184d04de0c080bf079604dc3628175031a075c33895192fea0a3c15a898718c21ef4aee893d11420f540998f2708da3d9cb0b4987817e34840ebc1370d8a06040eb8c610f7a24ec84b89871b9e37546d88705264a591c23d8dbb135e243a4c3cc610c3a1ef449d90970c4a188c6cd8da116ce361c7f6932483af2bbc0bac175026e1b140c080bf03ae261c37a8c6524b5075e0ba813703ae1b144c3cae90bee34c20ebc181158a02fc01287b505aa593417f944d2e8a5d0c565858d01d65f141b3898682eb04dc5708d6d017e1bd4b0c86c5004a075c46f8ce50c3a188c3128adf1b0e05d45b34ae1826e1b1413481d70c4617dc56f48ef8c4635ea0ebc6c5090905d60ba814703ad09a60c08ac5017e09a417fd64d0f6a0b54a26858d2f8a0094b2e91c9169909a605f964d0f6a0b54a26858d158a5d14012974301d60d9cbe28987159104de1e58181158a02fc3c58025176204dc33886f52a325fd4b0c828f056a09a4aee8ddd1b664404ad6893b0266195c1e082ff1ba223bc8ae8dbe85ff1ed416a8f0305fe36fa134cac51a0604dc0c08ac515c202fca8c828f158a2ec4569826919c618943de95ad16b2251c099861d118223dc6a24269886a200413485e49adb02fc690d25b0dea0604632c7b505aa2d3c95e944c826f31945628d210e86344c1e581811ba237745278a531bae55e46d99095127640f47f588ef08f618a46df8d6d19fa04dc4d78b7a9adb063421785d502b2195cab04c659a42) (q (ReplayFast.packedGroup 6 0x188c5b54181826e5a3c15981372d1e060411d97f3051e5b2c37c808308021ff43af8701207a3fac3148321260a572c3098481122d1006629910b195509a63fe850e847704dc4c687fd026e5fccb65968f051e1be4041875f0e0208ec3128b3f22162cb211dc6f91fd618a419093050c262d8a0c0c833026f0b0c04187bb026e204a0bac48112ad04de0ba81370df6020c1cf8181080232820c0c1751ff604dc0ba839f04d21bec1cd8623047633ba0bac1370df6020c0ba8f7d0302100669c840f19ad0606c378181026e05d4200878d294a25aa200c0831efa1bec200840faf661c043fe94308803336460e8ce10507167c2004175873e04de0c08a89050604dc0ba840f2d86107c9758d38883f06344e9960509025ecc848936f129e160c4a38217118212cc1a980fd0c4a264c4c89136881f020c650838104ef11043c696c108ee053c7c6413782ea04dc5f4843b17fa3e0209bc17508de10f41dd90bd026e43620bac1810f7617ec141817503021a640418cb3035a1ef449e88a104ee34e461997752c4a2e44099861d04ba51a46fe427784ee097425587bd1276425cb12813328d22b04ae68cd72dc636e213bc2770f7a251c460893b1152425c49e88a122165894207977519ae07c4ad0440f875e2e0458c899316920a44bd995a12a8e5c8c86e858301fa18cca23417583021eec0ba85fa835b099465041758506020c0c08cb302ea11ecbdd81ad04ef18ac61341ad8106103c1d7841f221a34e40a18b5c826f009421e83bb27ba56cc02f8149155211a47c88be904ee04dc5d685b10a4a152c7aa41818586108c0d6878d030211ac04187bb004a204c37d83bb05560e6cc2a816706920c1c02c94351f620bd43548764891300947e34423830227240d64415a122251c46097b30b065684b918217091106b620a81ad1a7230cc56b8083191205463cb8150835b10540c080830f7606b440986d70846440449e88a1127622a45738c49073e199466b44238dae0e6c37d874f073e108c11d8c20884744044a388c1127622a484b893d11420c5c2df900d2a8e5b8421146d781060e6c37d879108d61eec60b8abb19420504ad6828f069250d417d839f0899199687b9307031e568220ac4151a7230cc7fd80831abe3224334879715ee18062dc953a882b060404187bb047e25b40d68181055244044a388c1127622a484b893d1142063418b85bf0e9e1054aa38423af66160cad09723042e03f41a98385112a212421189cf139a446a211d0f72a6a4c1a20ac181035a08fc17bd00d19ed0aa60418ca104d3020c132c623192108fe2358447072e34da0d6c18101061eec40986fb07360e7c7be81ad04775ecc38087fd0ec106b63dd8083220224f445088130f22335c60e8ce12eea0ebc3348b41126216742d08cdb26fe28943148feb109a0aa20c0c1811a7206b431282f6835b06d4975418184d2099404187bb004a0a0c7e3823b08f625b404181810b7e06b45238a4315ce371c66b97b32b42253c38a8713042e08fcb0796e4835b06b4bd990910e02251c4608422835b06b4b02423b81060a0c0128fc7082a547c87192a505fa543c3d985bf0f8a1ccc5238a4315ce335c84884812f66568449e894f0e021c54389823b047e246435b96e50cca180436b47c5804a343457e97b32b4208f43808b8b0d6e075453e8a1702cd1cce04184152a3e438c17e87b30b7e1ccc24097b3212256844a787010e2a1c4c49e89470c46187410b86b71232230433284b30dae03f404c8a2d2dc91cce2348625169218744ae8d04882b11a465086250c3a2cdc4ae8cb4873b0354169832284d3099401284410f1a0eec85e95b305460ac40a48aa91f61099613282691a710bde30e8b912dba37f2134cc331ff6020c4b4426585ee1a6404187bb073a09944098c2b0e9e1052132c39d2202251c460847b207a253c2c185bf04ca09a46138c3f139e27346108715096a085c7c344ababfe309a20ac083073a440449d88a908f6253c314903d0e020604b4182c10d7214a4ada929d082a5b62134c47b010609a4613894f0c4a187431488f5164909a61348180883f111c04183a52f76103c8859101051e24ecb4282f2881f32841c0c625166d0bde04187bb10260bdc34c839d18560e04132439d8106440449e88a1036a0e74613840d8c4a2c7a1ced6592aca2f0cbba8b1284cb020c3c88181075e443413282692b4212040c793ba87030e941c08c271ef618aa1c0c08303020ebc1d28791221a3dec55742f7831a1a6404187bb102605d41418c2b04d23202141c1b512e509a6880893b1152425c49e88a10b7e0ebc88583d104ca5654aa3930721ba0884a9a884b28750996880893d114233dcbba8b49035b5b7452f41819942189459b96dd02fb187465a417593520e941ce4151875e4f4a09bc46f087a12442478265143102fe08f98e8810704dc3d880bf0f16009404186710dea546492d961902a20f143c3812b09465cea0a8c78b14f1020e05f8083056610a409b87b107720f9c0a8928717e21f2c850806102ae047c20f80250e6612a47a687c5095605f40ba8c3105ed05f601295f314a225d2041c1370946020a0bac64106863bfc9628612810704dc3d8826901061fcca848641017e06043998f4505a205f40128175056a06b406a82af0cba02dc102884282fb2f74a2d4175826e) (ReplayFast.packedGroup 6 0x1b240ae828d122a0bf441387bd127a251444488ed10a625a46538aeb1b662fac0b48199032e03dc953807d00820c924c6c93f004a04dc1df96b9056611dc1f4814b125a13d4099898d0bd604da4c6c08302f612ac3de893d127625144768919212e214c4b48ca71bae2bac6b88db31ba2187c0b48dbf032e4cf411c97471bb90efe3c183bd077e2834b5e498782f6020c4b58ca715d633f46ee8db3189e05a4983442b88e6098c13c8987292e10ac99b820d2f722626090815a930f5aac4c0c05b12eb0cd499a496b82f6020c620840f02f605445e549698b7a188c2cf8d7e92c306243428227099d25766f486c31bd9109e2208469084e56ca15ec2bd085521864308936860f0c1c146486190c224fc362842290c3218409b817b0106075c2fb83af0f2e527488587bd051e24ec454895d12c22a3c5af861f16e65a542f585350a762dc40b483fb0582513435c82f50efa1eb41b395852376184a4b0c1410c462a324aec7970c4a5dcc1d94959856a10aa49fc17b04751aa6ba38dbe8c431fd42498e4a89ff2d8c35486270c4235a200cc019119613fa487c08319861b0c66446a996c62dba11dc23b0d5122be5818abb09022b0a430c17b0f8b1f144e986c70d511f1611d86c70c111d160418ca70d8e3282395c78d2ccd171e0ef886082f70ec40bd4525ac7a4c8a154c9130d91076e226925282f70aa409b817b0df24984012954b0d12237c3f891852c320c541e484a703b611920bdc2a9004a05ec4ec81b5090b5734b08417d82fa32820bdca9502f6114e361842392b2243a206c7930a490aa6154840d0df205ec09b80250bee1ff4032954b231a43941bb858f0bd6449c5a288de85ef2834a4342a98552171c20642a9881a302c0da82a92ce206d417b440d826e05ec3fe840d0a1e1be403285f721ca0ddc01288df074a17ac5a2440d8f8a103404187332ce2075a206c40d026e17dc7c0440d82f6020c0eb8485121e1b0c4e94401879211a415996270242059a0f0c3c903c106b61d282fb05f21d141b8836f08a505ee206817b2fe61eb439588af08f6108cb8f83430eca33b41bb84b3117a06d449f9095158105ee2068083004a05ec3c586f92d1e0a3c3fe8065230a4c2423b896b0e6e10048858c4482f7103409b80832e6a06b423b938302f65c941dd896912ba590431f85dd13f11cde64d8623195505ee20681ad270604dcb9a87fd010600944b4964112d612b4b73817b0e6e03aa0d6c40d0b8e020c09b840d12c206d40d6967105ed25ae3fe87010e5a3fac3148b14909b190c344483b909a0ac4151883a897312e42d58c712c6125a63fe80250cc62c541288737095a05ea4b0c5f7224e0e942f586291ef611ec4a781b518d2331c6f58dcd06d22c0a47ac46d142a5c1a426c477250e0fac0a98a1c908701bc1f4483b88ee01bc50e83e4881b1034041802503ae288c39996710f8b2cac31293b28e67572c312862316851c4e2c1920e8e1f0eec23490bd0e1e447c86c470f877611a485e92d108b91ace1b296a6881b103409b846f17d210ec7c882291f020e943ff8025011a1acc17c82d30e2603aa37dc3bd1e25103637d968f051e103237dc08303ae121498d808303ae1bec5ba95bd162d1bee04181d70c4e10b4ade8d6a890b1e5c3128623085a2d945b4970b164111d65e2853c881b020c0eb840d08ea442c59144758c4e442c61a440d8c4a188c8858b2083af075c64586271669075e3128623166505763d9883a826f04dc0ae9381090a1b144b0415d82ba04dc23a89732d960b0c0eb840d27061bec3618d5119ba1c3cbd946fbad9606d46a44475810611d437d985505560e6c846834905ea0bcc22094348a4b1e543cb8cac881b020c64086c31905075e09b92051a95057609b80830f76057420688130e664e043c586fd055e1894421847903ae0ddc1cb85250d8a356c67191f51ac655f4b1f4525826e020c3dd88130dfa189442184790e661e5c3c58d551aa6337c29291f51ab1075e23c86fd03ad180637d96670736318a206c3b102b9075e1a480b12e5d057609b81d730a605746168c270d8630ac37c96670819075e09b884d0e664e043e281d70d8a18046ad41d78e661eeca4e861d026605046a1946904ba075a426c137010625cc23681b50ffa471c6978d4b19023524300c66b0c025272425cf8f184d210e5ab86c516b1205e3bd89808f8b04dcc1386c513111cce0418c830d8a321a38acca30c46324a389c72d0ec91b5eade8c24893b190424e4633a6e2198a255d4111751127622b9508884700943d6927f0e5622bc24e83a90ec906063cb87bd127622a47bd847b2d060b048859625051e04cc17a91d72dfd04de09b8275026e19bc3c587bb004a0604b5e82b30c6625ca0c0c4ab010631f461397b509562f0c613808318fa0ebc0c08d350f2e04dcb4a94970f861f2c68c842319ae25cc1bf83af0f2e44348c1861f026608e4a348d2c8847309c4b9842309c634643dd910d0c3e04cc69696ff253a4a5c35985fa8d534a445bd44ab826e12ac15989730f7612ac09b866f0f160094b4a8633ad16059c1dd8923029e18ae7d885fa8a4b1204b91946b264912ae7c7813712e6188c25587972216589414781332d2a525c3e596b303b257ea255c08318f5108e284975700ba5bfa20fc1590019103e3118c96864304cca34423b8c4a))) (q (ReplayFast.packedGroup 6 0x102e07e98f88183085c06043fb842e18e21f4c0fd3135030e10e80c287cf085c12343bf8b0e60d21d6d66914b10e563fe962e857b11ac15e4307847a4f9a163c4f30efa1aea146c2cf05190af67b495c085231e1424e89a484e346e4a0b419993da081a0c0c73f0d9d05fe33c96c482f7479c2d58a8282bb0ee43da842905aa10843c6817f2de6285a0a4c4a72c7a392a09ed8670a7904de1678306809704dc2fb813d0d8a012c0418715010604dc0a4815d027a012c430866f0bd605ec30e8623191e32546088ab9191a120c0a087950e6e594c5bb8705075a1f2cb84903c82f704f40258149026e020c0ae88610bd6256413a8c9d194a322c84a861f1276327c84b848307ce1cda0aec083009604f43628715004a020c09b813d0096052415e97f70cde0acc1df815d2d7a525c88a81d709ea140c3e583e9026601bc0a582cf09720a34659873705fa1ef449e894311da246440a817b0c4616f42cf8c8c82f732946458baf18f21c1436a837f2f490526041813d0d8e012c0bd82650e8904d6239844704b6102a025c1370bee06040a48797027a1b1436381370f7a24ec0cc8a4718922b9c5218dc7075e442ca4e804b026a09c42f58dae84e322a40b490f507f609c41ad82c710ea201c33685a7101d066609e86c70292188c56e8623027a05243638151187506060c081370bee04f40a486c7072a06646e386231b2506663cb86c7004a04dc0bd81990f7a24ec4788477081e33dc57382911b9a1fcc7ab87ad0bd636bc0b483bb2b8a2c541da86290d4a36e2207c6c702f606643118cef2b9a120c1488d98872b05ec0a487c485231c14bd94181829204f436286c71b8a0524148415d877e0acca4b87cb07d22564337878b02ba0b3c7d84149826e17dc09b813d029221841ca85c5081e020c4ac82752216527414781330096525c3e591f92ab610ac0c0915d19da1aa4b924181a93a04ccb7f9337030110aea4b87c3026e5a54281808310c217ac13a80250f763d5c21584830aaa113467687710c3e287c2168ad908fa359a3b8c6c515ca36b40b485350a763cba2e2c40f026e0524430839512b209d430e862302a22b6ca4e852382664572207c137029221841ca85eb12b209d43cb813d187e1ef449d909711e2103c61a861f188e120c62983e787ce5942241cf570c824822207c62317262aac61b81690b3e17141f3c62918e2056c8ae4395826e17dc0a4813d0d8a04dc24183951b9e17ac57483af14621e5c885949d0f7a012c49e893b11522a846d8813502d243d41fd827106b60b1c43a88070cda169c49843958c46054456f42b99eae271a0a4c149026e0acc01283bf08ee0fa40a596b9125a283427a8133057244543c58395059e057425c8797027a1ef449e893b128e23b484b88c1081e148c1f386a989023f821f3c4772e4a0f9c5f7452388ee33b467d8d0113064c9225cc025125a140c3c58a0f076a16d2207c4f50f2e04f401286230b7a10b42ce859f141e33ac6be87711b050e5609e81370bd61e5c3de8947118224f447684770d8a0e5467c8be72c2e0f9e1bf898309650e5631185bd0b3e35ea0a4c025026e0efc1598149027a1b14211827512b2525c3e583e90df610040ab42b9ad76152450682b8852b103c653413d826e17dc09e414985660efc22083e707c6052467842839c2a1b0c70e419783b24c8a09ec197127e05ec09b8083050637243618dd1027a1ecc29182952e5504f6141817b032e37243618dd70cd22bac3a28a4f14a6020c2558db302d20e5462783af212a5274a9d910b277624ec09e81350b4e0a4c454880707f621d41ad82c6872b05ec1418db3032e37243618dd115d61d14041893f004a425449d88f1097237741ca8dbf036a3e8c7cc44b988ee1fcc3d68f57077657146b889ed0c3e1aa2141c283032e05ec09b893f01061eec30e8623219a362c3d98523052b18f425c4283832e05ec04182950fc62afc5848aff15e60a0c55947e3852a05ec0cb87e3010630646618b89195d1f8e14a817b0fc50ed63208f570fe6563c3a08b14858b2a149678a7e852b05ec49f8197010612ac162829517750b160bd8083081d0a560bd9091127623c4012861d0c4636546c58d7f0b3e05a42e28629058a06d2148c17b0f76342a0ccc43b04f20e5c1da4197826e17ac34181990d321b244868275032e020c0bd84ab120e329c6eb8aeb14a6293c6d98c4f17d6442cb128291052a04d4401866d0b4e54ea483c19712d5066609b85eb032e020c0bd84ab03321ef449d88a9130e020c0bd84ab032e1ef449d893f12d6329c6eb8c4f1ba235c433595f50c3e1674b8a8dbe833305ec0cb893f010612ac09b880108e6098c0cc8907194e313c6b883af221a187c09994671b7d241e0bd8bbb02f6020c3f18cc91832241c66847e382a23102215c42b04c611cc337878b0f5a3d5c8fa91790cc6193407583a309a21f8c56a86b70a6a0b7cb4a419988e61e2c8fa898d03321dfc4b4498d88e61e2c8fa82b50a0a1a4c3bd8969a2f21f862498f44833311cc8ca878b23ea098c0cc87e102b600cc09093ef01aa0e8c0458a408fc3098cb7f80b7020e4e2a0ccc473232a1e2c8fa82630d1a5aacb3980b723ae035c331853d0fc25b4a0cbc08302f612ac341893f026e009423b82b3077e5ae41f48133029624b453384f5141a5fd44c68699059e) (q (ReplayFast.packedGroup 6 0x419c93d902c89e7177439180b70de10cde2f581b391e20eec85e82b3265206cc302802883670eecad98419265610ec1ed89051e6e20ec41b84f30c6625d43fc81b3141a1cbc19b8a9089e71064ad9814b217a0ac479b85db107620dc47883bb26560f6c159932908f61174188863312ea1fe4acc81b30dbe141c3df92530efa0eac47a84f292eb0eec20c932b0bf518ce85e88f1056617b401441b384d606cc31949178ff21efa478c41907b6245c4788f37077620ec994932b143a1c3c169888f12ea1ae2447c0e92f8a223a50ec8f108323cdc41d8a1d106e35ba506c1e508be07f45064a258bba5bdc05b9590943b3cdc20c83bb107620dcbd78a0e94331ae4ba284ea941f50343638484941b3ce48138fe929763e124bac51f0bf523c63fc88f0922f10643c68f37077642f4ad9883b0562052c7d7483783b216c42a886188de319f437886e90e971164bf1454d8a9a1642397c0e92b511c8e90f83732b511b8e0208f2c8db31d0c2ed86e30db2036c3a542c78cf20b1a275c367075510664ba85f70e460eec3c68f3712ea109c27684eb09d256cc41b89c907b617e40dc872f08320be448b929b07261c3a397c5ef0bf21ee2391c975106e272439787fd0bf21c8c54a84230d862db2391d0bd07b61c8c35c82dd05a61d84379870e8e5f25d441b83db0bf2245a391c7230e5e1c3a4f2c72300c9277ec0a8dda93b30ac49d049b980961c0c70f8d152b2a332a4bac3db077642f415889752c7a42f415895b302ae261eadf84fe85070a0c9d649818d822c324bac3bb2b662eac991493582d237c248bc96d1e610e7617c839d20d122060258b6c90fb039406983aa8877556c901845e87b70f6c2fb812487c7385c3828e1085070a0c36286c71c1d0f6e21d83db074a20041f1941319ea3e021edc43b07b656ca237c4cd05ba106a1edd5d705660aac151878d1e6e0f6c0378f9f087609e413185d51e6e0ac4237894310021e3462a8975091e5f8c2a684590cc61d6c37843dbabae3cdc1ed82b1055611bc21d89431002055c090887d05d6133426a8f8108c6123c09285390cba3d9436f86dd0b2121f621d95d705663cdc23783db024a0ac40ab812123c2250c22f848f0a7a148454a823b0d82108a3a5c67d12c60a043a546f18cfa1bc2349d6ef1bf5193e2a7864e89934e146ef44959b3e189c5cb448989ee376a210c6c70d8a21f21f5c4c92f710f96aa08dda85e34e246ed414f95c6188c5764125824a053c237843b128617bc135d377011e014c1f54125829e10ec13581250baa125424b93c508de250c0758645224d09ae092843b04d611bc400848d099909ae092843b029e17bc3db83b92f3a11bc48b82dd08410496237843b0d2634dc40084d504d6122479b814f05e20a8c158893507ca04944404935829e10ec34982f108de200426a826b091234dc3c28881926a0c8a349c3a50913575c159814f0bda122401442f19e6e4f743bf878508de0fac40084d505e244ccc4c878d05f6017c1ed82a3077a1aac17c42f188de0bc233acff120de0fc48254445807a353221fc7b30cee625435d43e38de61d9a1ded5731f5e00e20a7c46f029e10ec1de844507c506ceae181b2877b10ec0a7897304f20bac6f785fa866f08dc4dc414f92e6053c21f83bd21320cda1dec27904c611bc1f589812dfd0cde4b981530296053c283843f0baa09e41b293c504c61fec1de846f0f1a19d41ed8975041208bc3e683370dfe176c9ec93150efa11644c3894313ca27e42a684f28ceb10fc85e414f92e620040a785fa8ce71a4c44086750ce601ba1ded38312e5053e12d814f0779273632c9568935f577c24689a997ba106a4c3d0b9130d24d61d28f9105461e341dd912d126a1d924c9cd811b5618b46c6499195922b2a4c7c287235e03bc7c5498d931a1a7c3509076931b411c34e904e930f4e443784983801e1baa0eec9bd03b925ae4b190a5001e19f414049638dd61bb405085da836706cc1f5443d865e118a1dec43d08de258c26742f1a7ba0ef41784071863601c21f1d3d90efe250c9bb83e2888b10f423793d903721dfc2224969806a008c0ab49658f1a3cdc1dd8f0292c70f9425381c492b300fc01e800c92ab03dc12442f185e213324a1c8011f4924fe2fc8b6c925b24b43128b86925b37045be491787c60f9402f90ac920f0d9c3a348f581ae14c2478c7a708861efa476d5d3162d22164f68cbe90eb0a3c1924861944e245a32ac7f305221eb47ab95c50caa03aa41bc2b312c5204e3c586fd25d1201e07d807a88ff57fc624416b88fe05ac1fc47158c82563a1d9c715076517a692385e88fc71df4a84477189b23532200c2b3206e19cc37c961921421004bab81668caf4f2432b8aea8b471bf43c591f4827704ec2d18b1e8e8b3d2c4f8473f858634e2200cf370802237a38ac6230c4a2a32367c62315551aa615986f92d7228f22a4d3e10a9238220e7c187031204a40e746a583e2533a336c08315790ed69e383b4884f0eec2134431945623d213bd3f704ed0d8e1b184308c731eec40940759ee201d22e2cf7112a9097e238825e8b7b04048fe43fb8aea0fea1f3c0ff07cd169e07b8fe485231dfc14844bb86ca400a25cc7f312c9129e208934c893b01b441b448380ce4d5214dc03d053511f6072928a885b16ac602442b813e12ea207c34f1109) (ReplayFast.packedGroup 6 0x4b0a042c3bb1e6e02140ba86a9010a05d4087878d0366110c4f183dc825f589c0978bb882f7118c1178bb882eb043c02581b308862db2097c0e5062a08ba032c6f300c9043e04284690f1a2e92042c10f04ee04bc042410f821e0acc0b383bb08d206cc22183db02ea012c0bd8d171c4e333c2208b0d1c421d0c3818e1b2b2a19ac4a98919060e5a6c15e4307ab2a256c4608953123212047108c090da65c6417e84b3047a118c18c831b173607f47bb427787260e2a0bdc3db02ea012c0d98443021e0cdc18382770a9204bc38184c9077611a40258419072a1e643ea895312b624644609661180e2f7cb3a95b705fa150423181d917f504be08782b312463cdc0b3814b14ce5af42a483bb08d205d41ed812f02f509de0ba804b0366110c6b2817507b6012c0d98443060e3cdc13b83db0366110c08782b302ea3cdc19b8307072619cc3a1839d0566248c0b3814b077611a402584432d165d5c83491411476138482c8d5d1a4e15046a3439d8096332c4dc8c03090251b21cac481073a188c6544393821e0acc0b3814b12460eec79b81b30882110c3c696950a123ebc2fd4307860e05d402581b308862e72183c393010a043c19b82b302ce0eec23481750366110422186fb060e41a42828394810b043c1598167077611a40ba81b308820f6c13a812f01090e4e19b810f0566059c1dd846902ea06cc220844307160ef4030830780962eac22f846308f60bf41c9955f12a6256c48c88c12cea3334585830717310ef60d9838b077611a408782b308821bec834839583661104234810f05661bec0b383bb02ea0f6c3c696bd21421e043bd86fd275e2eac02983bc8727012c24a438b821e0acc0b381b30882436cb4a433787b606cc0ba804b08861a4a0bdc53b0a6a286417a41759b12043e08783db07be012c0d984430e0611041ca82bd05fa05ec7108e1b1c26345c6678e270f3205d20bdc1b30886043c14183db0366110c220810f07be0e5415e82fd1e6e012c38184210716147c13b817b09020e4a0bdc79912ae0cdc0bd91bc8a3f332c70c879d02e90e2e7088e0d198a19acb5691252fb10af61558167077611a41ed82bd08c603541c5833f087f07f48f64421809634543608d10872b0eec234804b0e060e542108e211c362c3468b8ccf1c4e1e64b8c8481047a255c5cd82fd2de2118a210c395077611a402584211ade07649b944218d82125220ccdd30c46367a1efc3db0b5a10641ef83db083206cc2218d6e88330eec23481d90a4a17121efc10f0366110c21089df0c3a37fc3618df887bb012c1ebcdcb0c46365a0bdc23d1731043e0bd83db021e012c0d984431e6e106413bcf991add04de33d813682f706cc1ef83d707ba0b7c1f0810f02f6110422183db1e6e4364aad843f111e1ae428f8a1703c2075413b443fa5a20f6220cc1b30886043c44043df87b606cc221810f072a06d41ef439580960e543198e131802331470b8d1128da56521efc3db02f6043c23483bb025e06cc2208167010b3d34b138bab010a0ef617a965f08321172097c2d321c60f62087c43f0366110c087812f02ce0ac48ae86d8825f0f6c23483bb077a1ce409783d988ba08bc256412f877a0f6c0d9810f02ce0bb43c683bb05623cdc151846902f61b7495083d9025e14f48f084ff0f9a196c4af412f8f1a147c923812f142d0f66991963d07b10ef60d98441021e059c3c6867707760ac479b82a3077a077416f817b0d72147c50b81e109fd08be22e822f08c50f662e384fe821f10fc0d985ad07be0f640bd83db021e022c17391d70a721ae479b89052b223d22087c17b0b5a1ba4167862b05a606cc171844302a60f7c1ec83e107b61e3479b84f3106e2414512845f03fa0744087853d1e9203ac8dc84e30b221e3c3148d6f0f7a24ec84b972510c2551c67646e98366110c2d683d907c20f6c17a84192efa1b665078d6e8d2733fc3118cf28ceb36043118db489e73cdc279806e8c57147c9b293b700dd13ce33b84f28b5b06cc22187c516d910662ee928e82f706cc221817b00510f8e98f920d0dd10e7664c8cf3090236aa0bdc17b0556059c0d9841902f60aac221815307b211043c68f3714fa04dc315417b88320e740bd804b0366110c1dd8167054645040da869282f70e7420c814b02a606cc1ec844108861e3402585fb036a05ec349439d873a06cc2218419088217ec0a9878d0cee0f643d987870b5a3cdc1f182cf14c918ce6888cc50902385a302cf5103223be2279c2cf229510fe1dd8f370cee0aaca7492d506160e647b48f48883306cc221841916d90e760d9844108861e341dd816705be0e7220cc1b307b6110c4b643e387b21104221878d073b10fc2fd439587c6384a1c9cb3d0c4e326219bcb0b066e255c580433796162c343828b1084d719fc13541b388d206ca13bc04b125909ae2ed86d9013e258a0d9c3db0f1a10640d98ba5077642f41ca90d90e1e2ff40e881d901d209ac2f589cc84d70eec85e839301aa0a8c13b826b07390a0627682812da506ce20c83bb265242f419b81b30bea012c151843ba28235ba19bc3bb0f1a106479b883b036617d447883370f7246e4a0e84ed07b642f415190692b66241415882b326564ca4279845d0622117c0fe81d1087614f404582eb01d615bc302906f1e364332302d0cd1ea601a478d90790cea)))) (q (q (ReplayFast.packedGroup 6 0x2d3c247462b8d8e1eec3418d3e852b012c2288683047618bc3638d410d8e18ac14a462f84c611ccb7a85f70c7118ae36395bd293a2fac0a08aa4828f07540a3820685e3180c17845ff872e0ef22f4c11f2d9d17961318473047e5aacab143bd88e6111c1de401b83b24bd465f801a8bbf556c0c183c92ef5068e0d194eb040d114e2498f7a87b30c2c1ec4423806a078a11dc6c70d8608ec02581750845114637984508567114c15942538fe6094a2e3c2c319cd094e25c87b102921f94a14864b04a516b61618d2888a7114c2d645c58c4a2612229c04b02ea114a19bc083066d0ace1ee8a9484b312643d893c104b25484217873d05a20acc7a04259885e0b548db825931d116d63d88bcc8b5b0f743e24591892611d22a6c8ed0c4658222a4c3a307224c4407542b190024c4c15884d08a83312487b8ca08a4b1fccbaa44c987e2132216cc3c505b1147e4008b388a3b12f478841818f5a06021c6c0cf0719058600e81608a0b01d4908450386be1c4a279c0ff222513b67b8895e89ab035c68f44c986b6488a24dc21112711226185930f2a5111d639a8354829700d40a588b088d31bdc18592d51ed23d244c1444397c2188c5f7444186a618ba21dccbf14290ea623383a9091e1332214c46d2c71109e51d8c3c884311b4069825103a24a5c104441d81ea45f21dec25b09a90e5621785d487171edc1ca437584c61792186c26308e6177a183cd251bb90bde1e08467091a4ccc8718394858f1e2c3e642b984b263a420d42b3885e1dec3c1849907163d12158c2571e150aae24c87b117a10a8e282850314890a3634b8bd484ef315423681d9106e47d47b9801b12823472138cf570e6a1eb49ba83432855092e3c58ef6845f1bf43c590c483c301d449b41dd8c9a03aa0bfc25d041905ee40087cc814b02945f641758de627920b3d8570291057e252831106e9057618584f30495054e62e91f882931cf439d80ea826f1fd424d975a825f299c17b410f83825d1a042d25b009501d603a8f3708d20eec04284290f6a0b54af491052fbe047c0ae8306810b0214b6a8085025e0eec79b80750f1a05240bf815302be043c155813700de059a087c78d00ea0eec042812f029205fc79b815302be043c0b38a7d00de0a3418686471eae1fcc58a410f9e6e20ec1dd846900ea285c087967882a7021409781490ca2021409781490f1a0eec2d580752ab61eb48d386470bd104be03a87ad077611a479b878d0882272421396c113b256cc01b867904ee2594097414980ea02141dd84691e6e1e340ee814914fa054c0bd81d902ea0ae20bdc78d00ea02143d683bb03ba3cdc0a48a7d0f0e052c1de85b509da05ec99487ad027a17ea0bdc78d077601d42348f37144647d40bd82b304ee1bfa0bdc46900ea1e348fa8f37144642f4b4a822f0dfd052604281dd029201d43d68f4d12d211a479b83430c8217ecadf86550072285c045974700c2043423a4149877611a40ee817b1e9a01d43c680850f5a25a485987870cee04bc18282ab0cde3cdc7ab87f3029209c407585fb10fe022c355853c83bb01d404287ad077611a479b878d2b66059c0ee82a30556043c16f90d903c2057c0ea8a1714d613b4a0e82c683c3059c15882a31e6e01d44b2867903c10c1e0d29478850316acad7415f82be24b20d9d28f0fd501d603a828103660a0403a90de8503057c03a83bb265242f4151828108760a0403a815f060e35ba206c0cf011d0a061408075083a06ce20681b2850301d4140440d8f56245a200c4891b4d0bc62c487e4857b194c27192328503437c20e4075877601d421484c9010a1e342d588172b5d01d6210828102a610a4042844302be0af46b7864100e90af621480850f1a108423b91f5057a132432089d72596482493f86fe857b108414083e108520214a8c84010992190496595332a6e542c1a142818fbe059c2108281085202143208c710f1a11dc8fa93cd05460acc15882e912be1bfc4f587648503108423b8429010a1fcc9e683bb02ce5c4c15182e9050222cc1b0876508ba27aca168a508503110c0b382b3084211dc9e682b123f2075450b82e905da0a8c22081dd077610a4042878d23ea1fcc0af86ff0bf60af4331840d0a7a0bc4140440d885202143f9842108ee4f340b382b123f2075450b878d23ea0acc37f815f088611042fd82bd0cc60ba417682a303ba0eec53582f18fba17fc178840d20461d5c7cd8f0c857b0eecb89847704c20af425289f90e761474325854c857b0eec3c6847723ea1fcc32e82bc89e71dec93941e182ce078450b44c98886057c6b744a98dd61bb433e8552892b3e4c3f44421888610760af8b6c881b3c1c7d08f2303223f3a1efcf851ef23daca658f0082bf057c15983ddaa32012a1edcfa91f4d0ef68dc907a82bf020c0af439d897229421cac9a908bd057e0af8085072725dc025438b8f6212a4168841c860f3cdc41b883a82bf020c042804b1e6e057c85e82a305620c1c507433799861b14660415f8852012c3dd878d08d22e94042815f13ae283a117cf3702a6052c2ed83e107761e343d68735045e13ca183c6412b7e257a0afc78d010a11a43f9844107760f6c27f86410f9a04fc0af85eb081a1ccc3de894711820af423d89b4857b23cc22e42778cfa1eb439a822f89da1ad20bad2cb03b2006c3c3410f85be) (q (ReplayFast.packedGroup 6 0x24e60338f2b011642e249bd04b01da035c47085930ad24af48224923a09a085c049904b0aea03b449b89032dca23842fe85930ac2248a49bc0671e56022c2eb8a0a925b3eb447990489247428c8244921835e3f7a48bc561120b4c5c82448f5a35640fa479c1e503d2402c09094d691e3063489881950ba602fc7d648ed81560c6c22c903e91ab00ac7d648b5a98e3eb2459d0171e5644c40ca92011f5910f60ec830b087922c635b86bb0b1a5532447c37f2c1504e609d8acb16a204e461341319e3e3d2c78291df026121fe2ce86191bc910f63ed953282970adc1dd846d03aa585421e814a90c31f0c23c80af3062625a2edc78b0bb52136217932c8fbf03dc89b47c5a4863d223dac74306e242344c146938f421e646694605981e30ca209c4db0aca353cb7580a887d706e4b4e43db80ea212a1c8c69318cd0ab63f9942884b7181415683da83371eec04185e50899058604b9254826b04d40cd87b504b6111c1d18391074a3c94816808d13761d441f59030826b066c223813508263cec9dc8160882704d412d8447074a02344dd84130baa132685a875a8827111c209858b0baa08dc9dc8a60882741d43a89076826b13240cd87b5088e06340f283a307220e9425783eb08265e2c09a88d311aa21a489487c52246085410987df1e71104e288841305ca2632209c69d1e8504d611b83a507220e8c22387b509920fac26e819b031a0794257978b11a62354434912908261f1489182130fbe04d478b47df811a26ec3a881af1fe91f1679f907f05ca0bac825943b2075104e0c683ed0826448c79f907f05ca453c825441387da031c10982cb0826023417289bb209e1d4482544139e2e104c79543eb84b60fac267c9db01361d6a1f5c7c50b1e096c23994e7099e46ec3e192431e92491411883eb197e4e723e2d32f245a539a0b0c25b088e11cc1cb83a30722162c0b08a60826b174c09a44c983361ed4223818d03ca0e8c1d284af0f8a3fbc79e90790426023417280ff048226ec8248867004a1d44264907d13b641b23e2c19b0f6a111c0d78f3c83370634223825b0f8a02044118869095e07940cd844704b61ed4815818d088e096c3ef87c50102207c41581e5109a4dac430887f0b1e298404d8f7490ff096c223903090c307940c6844704b61f7c3e28081103e20ac426936b10c240a47ba858b01362982430c18d0102207446684dd268d04d691e8134909b111c12d902c9077215c9b047118e221512402c7510b291f7e03b825b088e11cc1cb83a30722039c0b0c237046208d42678161016e0faa3e2c0f701f640b23dac25b088e11cc1cb83a30142161c53082370462133c93583ea852b333c14a8cc28ca3163c331448b8782119c246986900ea10bc24585d50fa602e43db929d1ebd13366cf8da72b0636aa1ccc399174d122e400933308ce0f04c3489ad0c924a8436f842f0622123436684cf099a0e8c301842f091a0fb49ff8ee71dca3b8c76d875106be160c24587d111690e2e246846707820e2c32847ab846e27f23c7c7f50eb3098cb39473b8dea4ffa39cc2af07b91cceb5a81bf0359157e3ac855f0da11ca614783dc881b007420643ff87fe1132391c2bb054e00e2389c95900f51c3eadf8b848df7061451c81828c8f028437c87fd0a1e1d7c8c28589281e521c348942b00c61bec30786472ad11bee4268615054a3bfa1cec34f29610d861ce969c841b0834104812117b5016e13e87fd08da471c378805b04c209441b087fd013e1bcc5d286fb0e524b5a37fcc5d0de11bee37986e50ebd1bc613e8075057d1bb614b92568dd325040cb46af8afe5c5ca7a45f18ad242a437340f381e638922bfc5710aba2532298c10123b2446a297c845119a17042bf987d29a5125e021807b305e03dc80e41538676054a237c2290456568a164c5310a5e035c164437580ce01b479d41558d5e055450d8fdc8557087c8d741a98d424efa05cc0b9035210bc400846f07b906a6219842f092d02e621789af100210bc05c837502b102e6246842f01720b9440081a88173123404180b88353119c26640b9900210bc96685d512f60b541558433156a3c242f883a505ba3eac14186e90172039c12b90a5035208d4ab040b9808229847e0856f01f66384a1b882711d602e42cc800d0ea215847e285891f7d17c62178e6d0be23bda374d81f154d1a5e3be86968dbb163c8ed46d980661b4e00f82be8d6b411c2bf904c8d57153c30946a988f2466a1e2c7b7078919f63fc84368ce721cc50495e505f511beaef848d08ce2f7423745db8dea315225cd5d512d512863da8672893f1bcc394875e87332fb40a18b1c855b00347d4831f1f6505961e092d309724bf424f82ad08d20e640b242ad8cfa07542ed82ad01620d1a17bc9210f6e0bda1e2c3c52e79125e4008b6d1ade09e424b8ffd14c1125e239849709411a5e3c087851fa51a4e63986c118d919ee5e78297186512e61e084a325a50e761dc928926010aae15587c904b3200440295210932402425c897b073a096407540df8932402425c8a6101bd19e602f82be8ce757a408f94788cab00f4bdf465381ca039c3a64651891a5492323c10d1e0918ce8d480808c5f0afc13e92188c57075423145e580ea0a52276cc7109d90a56025845104760a541cb8f7b00961bdc2f280af08e62004ab380250c56) (ReplayFast.packedGroup 6 0x1dc2008d04b002215cca9590468d1b2ffc81f42aba33a3caa008c5bf0006412c15585cf0ba6411c7ef85c900223caca2590bf246a115c80540118b92411c00180ed021604248209017042600441a685d188aa40fa2e4c0030ba204242e490168ba306340018f2b03223eb409185a780c20eec0ad450b9e5600f404980ed235d0aae82180cf01ae03542859017140241041a885a71ef20424795803d012603b42e982ab1fbd142e82185bf000603b410a850b1e56042c82083510b9e174c8238fdf002217260c78fad07d701d409183ea8a17142c82545a7a096040c0828f2b202e142e2e785a7208d072e2b5904a82df23cc7d640bf82063de40849017298e3eb407680d301521bec0f281e90bfa00165dc900a8007000c82580ed02de411c03685730d4e3de4388810b0212410480b8005208a15a402480bf20861d5c7b188e511c6458446d882b25e61b9c37d85bf131a17f440440bf8212405c08590410126412c0768351042a1d5c8d940058e221a9c7bc904b00ae14ec48b8711021641043538f79209605bc823857301da001481a94b9106223ac38f40058e2214ec08590410d4e3de40b790470006412c75c850b000a0b0c346875713761fc43b340058212405c825857301da034c9b885fd0b26238c42c88db10561bec98194c7000a41247d6860f11e606e405f900b1f92072a285c53b00ae17442e491b90a161e1a3eec5bf25e51c463538f2b1ef2256400186a7019e035c06a816f208e1ab480b8a0120822394825816f208e15ccc6846ad9ef23cac825857301da08e41b0857d10ce239435690450b2648dc2b0870da016526c82446fb81da034ca6380a9260624b2356c1f324cd1a9e0018103020a3cac80b857d233a412c0b790470ae603b441388eb0d4e16622d3c5bf0ba6169c7ef46a7820e4104305c7572095160623d84b10816132c4f9457da02e23c4795416f82de0c062be8f7882df3ae406b80032a5641142e7904b01da15a40b79041021a042c79583010be2413c2c08bd72da641243ee98890e9e42922f8c57710091606822904b0ad2000c0768eb9248e182c82485710b250c0680b88e511c6208441586a7116905be001904b01463ae406b85cf06ee1d5c0b78539321905be9a08f4f13761ab43b24003a09a000c823857d1ef217c480b810901e6107482440f382123cac01e816f209615d4a1b810d20820424795809300da412c2ba80ed01ae034c0678eb90ad21604a079045207e138ca15834d0aaa1b34079888322d2221c410883528424aac1c7821d1fbe0634031900b024e1bea079c31b069a01b4180934904de40d4534895901e60874110900b024e3f7a2f8c09300da412c2ba80ed042e17c4279916506c23cac0858757208117c60b7904b0aea0fec795810b20820d441a69043207e248c47188db105617c482484dd0ac2353c49c45f1a09603b406a86e50b0252e481a92d1062e116449b80ac8b0315a48d584e320890fee825857501da0d84472856b0b250d8603b82392096034c0678eb922c22084955818d226206544598fad023e00ac2df87b70b9a4bcc227904509ae018477d836082df01b4825857501da413c4769041021a042c80b8f2b07f6412426e85610b2605bc47288e30b02236c38843fba09e23b4820810b1e56043480b806d2096034c47a85f11296239447088210b0223e4955871907f6063489881950b7e23522f8c8ed2082043480b821702163cac825857501da035c385870d0be241142c088fb0c6e17f4a15458181a64584410858126864aac2df8fdf031a065446a48f5a02e413c049904b0ea213ca476c09300da412c2ba80ed01ae034c75c83530eaa16f427988e511c6238480b88211056240c0f590d302120e3c110904320163cac20e8fdf007a4aac824812711da06342b4818317ba411420b97eb04fe29a22bec10702060be21c7cf2b31c240d2001d04d000615f482484e9071e3de408388f4871f4134001857d209213a41c78f2b021623d68208353069a23d4827438f818e412c2ba80ed12be41040869017071e3eb40ca81ef22de4aaa4afc92311ca256641092a6871f15f482480c7209615d407680d70d4e207441388f911d6164c2b490a3071e411249bc1e920151a9e03b80d30d4e4aaa2bed04b0aea034c49b88e511c6208446d882b0afa4104083810d02163de480b8f2b0ac2531c9558fad0d4f063489885d7005515f68258eb906a20d4c1a69043209e40fc2be8f790ac252e481a827d12b2411403192a71e56042435388b5202d2566a7a86071273116480546a781ae033c2708537007214b486186a71b1d15f681f904b1d72040c0828f2b202e6314c709393031a44c481a8fad065e15f249bd04b01da164c2b08f79020e63448204003a09641342ba800b1ef2040c0838105208263447958067202e412c2ba80ed11c2000c869818d2262402c2eb8bdc8007019c47288e110420304001807a92476344825400ba09641342ba80ed01ae024c0058fdf00d20884481883d11c224042c985690ac2411482490a3071f17f431a85bf2579002e825904d0aea03b406b80d5019e002c80b810930c63cac820803d071e01f220ecf2b007a412c2ba982a8017024c825904d0aea035449185bf126e230c06080670002002c795810b208224e48248561083a151418b831f06361b3481a92d1207d))) (q (ReplayFast.packedGroup 6 0x6547d69131023e06344d1927d0b7e411c35a8046810f01d40ad40478022169c822401189b2473c28a4005904e4a9a001c077047215f48268217032a3eb4898811f01ee019c0c6800100b20014119822d2016000c4d1927d22861ad482385bf012a410c02c809b03ca002c144803909ae14548b0916506a24e7c820400ba08e40fc89d98f7002a458428a400380b2047c001400580b244c408f818d1166000e1dc815a8003033c06980030efe021c80b80011ef2040c795800503ca002c0c6819511663eb41dc805902a9002e0008f7902063cac0839041002241340439017209603b4023800b207d011e03382170aea3894013c8212339002e0008f7902063cac0338107208200448268087202e085c825857500061e0c3bf878501da3ae45ff84552016410c04a84b1226900160008f79020e4104008904d209615d4002830310d500160008f79004e041c8208103002241340439017042e412c00180ed01a60f9c12184b1031a410c20888b2800300448268087202e412c2ba80ed0126072c2c988e311c2239c4158869000a0f9c0548001008e00f406090351e560bac82083790159001605f8fad010e405c00580d303ca07a400240bfa09600448268087202e15d4076804503de062c82280bf2dda02a205fc00b2096035c2b0812c810f004482680d701a603544f8810d1ef241040438fad01e6216c0b980bf201608740f68115039105ce079882d01a6035406b89f11ef20424795800b20964a640b99045025b50ac82440f3810e3eb406980d501ae27c47bc81091e560044826800322c2208495581911fbe04a428d80890b7e411cbc780f2810f002c008904d175a402c10e800301a6035406b89f11ef2024c0848f2b007a0434820904b002241342ba898f06a20d342e890428017004400187850bfa18548258011209a15d400180d308ae410c22d83c1044640fc0058f790206041c0828f2b2082405c98584b110d225540c688b28017000c22b904308b60d5c81f8011209a088c825857501da021c820810d0216405c7958067001663dc1b09046810f000c04381e508b640fc04b845720860d5c008904d044603b41208f2b0212405c09684b103de09247d6818d00a6179a120d04b002241342ba803d050d05be0c88fac811304a42eb851a810f021c80b810901123de4008904d02de031c005841d208e03ce079904882df03b48258011209a15d40448f79010e405c0848f2b021a41040b7818b208a000c31a85bf04823f7c253904306a2142a0b7c95911f5021e0448f79209600448268575000603b40698239042e05bc82180871fbe062c82282410c6a23ec480884910d65d7c1218fad07d644c2120c011209a035c2df85c1257a411a0c5c5692dda48aa0b7c011209a085c825823901123de400180ed01a604b412183e7031a12c4820810b1e5644c409481850bae0fec823412d8022413410b904b012615d4076886310d623e447586371296164c3e787d10e9e1584827974520921b941ab800b120601b48234089a09600448268575000603b40698103020e04147959041202e019c10b8027010e410c258835107ce218c47c858121a618d480585bf0bee2f72043c129042e129c20885bf030618d40c6890110d6090a013c105202e040c0768fdf22623f6443388210555004600180ed0022197480b81a5010e41140138f2b0d1a125c411886904860c0404390450cba009c3468f2b092e2074461818b202e000c82580d303d205bc8059049025a078c2fe94f4804f062c32e90170006040c7bc802703de3eb402981b90bcd009e04390452096040c7bc85690216410400180110cba405c0d2922b105220c442b88eb23a2413c01384a708ae20247ef855b2015009e82581031ef2021c822922b105e21a408590410316000c008865d202e06943c1877f01da034c75c904309961a9c2588089168e090401382b91fbe05a459742478a72411a0c5c1e5010e4114825818b1e561a3493383008317079404390450006004432e9017034a412c076810b020641047bc8569245620bc418886911d6474482784c9208612c412340878006004432e9017034a412c076818b1e56042c081805720823de4049952b0a76411c03685730816021c1f58fad040a011405f80a710521604481904306a61d6c82740878cba405c0c58f2b00ae040c7bc840b0a76042c00880030d4e129c7ef85c9010e2a2a353d041202e410c26591c28817000c0f281e903de402c7d683bb2a9d069610a82132086129c7ef416f83de05ba0c5c65d202e062c7ef821300ee1a340338003209603b4a9590470ae61ab40839041233a2084712903f0512069404c80952092402c0968012834b000c03b865d202e54ac82386ad020e4104033818b1fbe084c825857301da1a348ce88211c4a40fc0d284552085069603b865d202e54ac82386ad020e410482585730d1a019c205881d0555062e03b868d00ce197480b80110006412c07680d3094e04a40c59043078606947d6803f2a5601ec823881d0ae61ab408380132082412404c840a834b000c0088129034a63a2346c65d0022000c3c1877f01a63ae40c68027226102fe00187830efe1e1475c831b0d19004635380110b9e411a008c011208a040c7bc8049209615a42df92f3119e236c41580be8d4f16fc008904520963cac2e790470086) (q (ReplayFast.packedGroup 6 0x9b403981e504021974805904d0236030c82484e3142502a675c8001031a000c80b8005208a007400580891fbe011c79581911f5a013c2ea8010809f0d9426084ad00ea09b4039846d2d3a47d4019812312a2013c23140899fbe06340008eb9275601d404487b1234a011cb4e816f1e55022620d8fdf031a00040019017098209b42368eb900ea0d9402386611e561f340c889511f5a01ccb4e924d0066013e196965e80170014822801d009e04b479580a90112000c80b8f79031a089c0c2802d019e0624000808300164124079904f131a1ae43a88d57264e3552096c003215e405a054c0890006405c0278f79031a00741138185005a033c0c480010106002c82480f3131a1ae42fa84188017158400540898006405c027819f1f5a3de40c68bdd201607b41138185022200148228535245e42e482680c32091013e2eb8f790006405c113818d009e48047d680452ab6402c0f6801d0b7e411c0449837209102260019017044e0634aad8183006a007c00080890bbe35841364089844e060c0168365098227d439787af0fe60bc2027c5bf003a00148228f790006405c3db83c5009e3eb402280a903ca0094041808913ea17b42eb9047025a5a5cc1b8419209216244c640899ef20014822801d009e02a40f28fad008a0f142df8003202e089c0c6915507860224096c0250002411cc1b90491476015c79583fd131a03ce1b3858923bd02a60019017044e0634000838b04d90156795803d00c216fc27284e709c613849379049208e613c867404f800a41140c68075023e5a7200ec005208a000c80b90af05f1005e07a98810151002e01e9436800b3de42b480490016005c002804f0142412426d84fb00ea00b400e818d1382056c0a08fac809f3cac2b480490006405c0679436800b002c7958f791196001200bc00b1e5641047bc89590ad220b446e88e5124a52e48e88317063640d4827903f04fa48541b6831520921b34ab5400b9ef215a4024800b003a007c02a8053206a3eb4343804f01e64104a5c94df105a005cbc240f3825a091a027c6870ad201240019017031a000419180cf01e621c446494ed009e1402096c5690092000c80b851109b205e427e898d118a292c466904d25e617042df81038a363f7a005c003202e00940c68001011e002c0678f7905d640d42b480f3119253b426c824681e715a407a80f2819f15dc2ba904f14964132027c01702820a7a005c0751ef215a402480f50006405c0c6800120820bcc3ab800b20160894027859511c620ac91580ab03ca0c5c18d826d207e2004378954f0a1e195c7d6404f8ae615c42ba90472092506c826400b8eae15a407a818d0b36238c415922b03ca07b40ac8fac8007063400080031e56002c7ef818f1f5a03140238053208e411482584d900ea03fc4c4900b0236013c7bc81e90ad2033c30e849a809f002c7ef818d031e3eb40018f2b00a6000402390452096031482384d900ea03fc4c4900b023602542b9821300d2006408180f1009e478a081c00b1fbe06340c78fad00063cac0008047208a412c062904709b203fc2b982eb206a53b446480f391ca164a00cc001016e0c5c02782eb273a006481a903f09ee13e4139886c809f410417987570a620cbc78a401985d64e7481a903f009e1a1c139801881e341043ab859511c621640e440cf8ad23d82005c18d0016000c795904b01fe2f742df822d000250fc0238a21208e411482686b525e6458447298d11296164c82087510aba413c42f90488017000c795818d001602b2060d04700da15cc00082351eb6020c05f89db0c22410c89d903e817f411c827898d268e1d4448d40ad800202b400f808f0a72411c825857301fe011c822900b1f5a079c11c818b1ef210e48f440ad8002011c822900b1f5a04540f38211012a08e48c580ad0a72412c82386b501fe0094036818b1ef2014403a8839030a061c05c82332086538c89d9041207e0cacab4887c815b462c8268fad0002011c822804d2016079c11c9377286a023c03a8f79040a008c0788413209240d48c590451d721a1c0568185030e039c34b94db0a662d52056c04d0b7e175c82386b509b2490409d93f2808f14ec02b89c305d60c8a005c0031e56063408f807517b5000e11c818d00ee06548988fad023e15f482680030016175c93e818517ba1284073900b242e2f5c82290490c0e4894825400b800601dc11c857d032a3eb4898818d008e02b4005801180ea0562005c0750466079407380e501b2402c8268217023e03dcb4e90450086002c0c38dc303a6567cb668f790826154c824400ba08a410c80586b5208e047c0338eb90b7e17342ec80111ef20164005869b27624d62056c077047215f435a9047032a3eb4898811f01ee06340c285bf00ea5a74822804325664902023c077047215f435a8003209a085c0ca8fad2262047c07b8067031a000404e822d2ab62f748aa85bf087e3de4049804703ca561c22c85fd049a40fcb72863506b223f482788e70b12412c82485610b25011e5ee85cd0b7e556c823811f007a011c82480ad2d3a4114bc78565290102b62df87b7013a411c75c90bd04fe017c0e38a6b0a0a411418b926d2481011e5ee85cd2ab61edc04e811f1d72507477d90bd17ba16fc08f969d208a4904467882b2456412a001c3c100063de403b82390afa) (ReplayFast.packedGroup 6 0x139c4dd87fd0a0e143c175903680bf015c284402f80be138401780570a6e1422017c05f09c2412c0138fad00063cac01f80fb0a6a14ac073856f310600ba077c5610a1201747bc402f804a00042cc98d10ea24104017904e8153009c7d68003046a08ac1188fdf202e402c0f38fd880bf412c0138fad0006411402f820f01523cacc1780fb104621a40778575209a197411890172016079c12140ef8006412c795982f104e23ac4a698d10ad2410494a8f788153083c07390452096009c7d68003000214e485c852b2092008c04c85710aba4d3c0479017035e03fc91c8fdf1ef201a48f481e51fb244dc292886510d6236c47592f90b2e1b34383874f2e86413a02fd045209602a432e8661209a15d402f8f2b0a7206fc2fd93db0591017e0018001305e03ec05a8827209223ac0508bd70b32017cada40a9a08a009c7d685bb015102fe1b182f88153412c80b80ff004e3eb4822804d000602a48268217017e3cac29c90b92092157491c8f79286a06bc7ef8f9d018b07948f440bf81fe009c7d68003000260bc05a8823209221a485c82430bea17dc0f281ef15da3de4ae882b28153411482580030b1602a47ef80bf1e5602d482498050bea17dc57680831eb502fe29c81af247502d6c1791a90afd02a62c5904b202e03fc0138fad208a0134000806904263e740f3900b277a03ac1a580b50152412205ac58b17ae62d430792c30cb102a604c85710aba429a02fc7511e92413a02ac15902ae017c85e4027817e02d401392292089009e82580b5017e009c02a8f2b015215d42b8904d300a412205fc02700aa3cac82380b5209615cc054904501f6009c001800125765d5c7bc84e3255641244138561070502d601385f7002102a60138003016a60bc8d4894c80ab06e40084027800600040f280551ef201640ff81fd202e402c04a8211004e411482580ff0486219c410982f1e56031402990471fbe01b426c8573023602fa013c001004e02a4795402780aa3de40ff901703fa402c108800303ca412c07f8243004e219a02ac1e502a641140b78f2b00aa405c825806181de000c955812d1046413443484b680ab05bc0a9904500c207940fb900b02e23f7c899819f2096015499c41719e56412c10c803d01de000c09d92ab0ac22074413904910ae23acbe085fd285629b42b784d3209d05be0a99045000202a20a9c15302ab03d4825415383ca00040a980c52096411c2b9818a82a707940018f2b24ce412a09dd2ab01de499203fcf2b000601fa096c0ff00064aac40f8823105621a49b592370e19021e07f80030c65014e08f80530342021a091c00102e20d4482789db20850366795800323ed031e9cb92f2817f03fc0018fd9031621ac7bc88eb0032164a05ac0010ad247b47bc40a98372011a044cae30d862b7a00ec4d9119e458446388e529da40d4175904102021d5c7b1400b80166084580400b8d862602002c07501720622001d04b0112001400190171e3a063400080890006405c00e826d001602f40638801095e3ae400291e9062e538419d8339208246841c7401d811200148f48003003a405a005c089000a000c80b8f1d1d7200040c68003202e0014044825723d23cac07d8801095e002c823857300da0ceca70903506660ce4054401d844e3f7c0028f2b03220072054d041223a40fa044c0050006405c0448f2b01f607e480582030016411c2b9806d00023ae432e8661209a1f3410e80a9208a01748d69337016e0e3c82083331042389481f40a9800a000c80b81f9201607fc7d680891e561974826821d03223f7c113803f0016045404a904709b203ec2b9807d235e50dc24188270696157495a88eb13e241242cc85890e16413a044c0050006405c101800b208e15cc0c680011d72014405480891fbe011c822865d0cc241343e685c125e6458447298d1266e4102054c00500a2000c80b800b1d7202a499b92808153405c823857300da41040fc900b012a080c0ff87570152130c821821b06a214c2054c2f31d72054a044c003202e089c002818d00a207fc7d681f92016045404a820303ca002c823857300da000475c8047107219743309045031241343e684d90106087405f80190112410408080f081130ce43ae84ea80e7411cbc78519209229b44c6400b800a063400585392869002e0028003202e002c00ec0b51f59002e795800b208a03ec0019017031a06447ef85d70a362f7401a900b003a49c45eb9903209a412482786070aba53d4b8b85f0803b063400190171e5606447ef82270bae062400590450a360074002809b0002148416c804f93ea0be200ecbdd201642e491d90490b16413430386ae801700140019017031a3ae427080b51f5a06447ef82270bae14d4a95818917ba1a5cb2190b92a024134805861b209e412430380830ea2351c88189ba800b063475c8005208a002c7ef804f01b2039c0448f2b03223eb4030801d09c214d495e961d218614b42e5866f14e6363cb4e401d9ef2000c80b804f044a402c115904d0112002c7ef8f2b03223eb408d82292086007406c80cf00d203d4049818d1d7201cc05481e50402093c89d875d10fa560481f40a9aa1e0562044c003202e0014857904480e7413c4c687510a05013e0029045003a002c0448fdf1ef2000c80b818d00023ae40238f2b03223eb4030804f0152))))) (q (q (q (ReplayFast.packedGroup 6 0x5482380132092009c7d685bf0ba65e3c04a8fde809b009c7d68061208a01340099049002a411c26e8579000617d42fb904b01fe15742c988e522c2232437384fd0d320222030c0132092005482384dd0af201b40138fad0006000429d904b1e5603fc01f807b004a036440e885b119a145c4c689db20860854c7b903f0c2200be118802e80bf14e405a8f2a805f462480540158b9e00ba009c0271f5a005480b80131ef201460f780448027005480b8013208a009c7d680030002412c07f805f01ce15bc2c285870b12411c8268051209e085c12181e503ce47a48a1900b1e56007cc1792a9010e078c40e894b0bfa23e4384863680bf412c00a9017002641140138fad00be01842df85cf0ba6411c7ef857324820256860975e80c3017c00a9017004e3eb40309047214642e4a0d85fd0a72402c7ae8f2a80c3017c00a80271d72018479591e923ae11e432d887901a2183c2ab40618006412c0099045305e208c434857300da017c00a901701fe02840138fad000202a4075834b00c2402c30787210cb2452401184f102924b5405b4061812a08440f387de80bf005480b904b01fe009c7d68003209a085ca6c805180264114001886710c6208402f982f1e5601448238539217101464318003002641144338821305e3cac8b0904d002a405c01392f302ae054c2978019815a3f7a00ac013208a028400180012096018400c8f2b00ce03ecc17881d10ae007400a90470b0a13a402880eb0c063c141078229209a402c821857521a60d7c1ab9157209d014600080030142412c0308019002a411c2c28bd700a23f7c00990451e5660bc410804f81ca412c79580fb00ce00040279043043e0be40678a0531ee40fa028c1ab044e062405f91de802b000c009904500323cacc17882101f6019c03080151ef201447ef851b00ae089c00f900b012a02f410e8072817b15cc050800122ca0d2c0758589209e05841a9903f273a4102028c061003a000c009904500323cacc17881d108a534c039401d804e3eb408881130205006600a8f7900264114050800100a206fc0478539208e13642b98019003a04ec28b898d0b12073405e9043108a030482081010eae0d44bcc8317283e21cc80581e5043603c2060c0a1000600040798a4b1fbe534c82640bd89b2009c7d6804d118a2384a7684fd206a1b041758f630202410200cc1bf000200547bc8051011e14e482385730026411426c806d0142009c7d69143247e07948058095022a006405e821d043241340608fde80ff000402880271f5a4114026800325e600748a1923f016e07948059559022a2bc427b814480c3004c822800300be2074c178f2b037e018202fc5bf00264114466884525e6411c2e7805f209901862df80151ef2004c82280271f5a000c02894350a72411c03684d925e615cc00e923f2016025408a80c700323f7c10e85d3209900560099045002a16fc0309047209603d42b492f30ae642a2030c155002a175c7ef85cf209a16142df8013208a009c7d6804503da402c82585690aea05ba00ac0271f5a005480581ed0089005602b8fdf0cba413411080271f5a044c03480930026411402680030002412c07a80150aea411c2c290b91e0a14e41a5911900fd00562b994d30b82213c46b92408027009c7d6800300263de400a8061208e412c02280f503de07b480b900b215e3cac389881d00ae3f7c29780738cba413202bc1270a35004e8258057002601848238f2b01f60364472857300ba00048a1929709c63ae4a52850d0b326344306875120821fcc8278ce90b12463a02bc05d09c614ec284404783ca4aea022c0471e56412c0138fad008a000c039404782e2412c0138fad0006000402b853b215e011c80b81af1fbe24141098561247105c682580271f5a0114001904524ce48ac795882d22c2210409d85bb028904ee0138fad022604547ef900b035e50fc5ee87dd208d01ce2b5813a80c314d485c405f804e3eb400185bf0bae61447ef40138142000494b92bb00ba004c29a931f300a428cada86f709da0c3c2164013a632411c02e800125764a5c27185bf004e3eb4001853b1e56412c286803f01f615ccb5d807b0026207408888cd02e601cc7ef85d318e1005627185bf0142000c000809300be14d429d90471e560dd482580fb255615cc40e88cd0a2a146400a898d02e616247ef85d3209a018480b818123bd017e27185bf004e3eb40018171300a175c8268fdf044254d485f88232556017c7954171a09605e40b88f2a82f303d48238573004e3eb402284e30b7e000ca25807b10ba20744668515002a05cc7ef85d3209a018480b8179201608740f681c880c3009c7d681ef00c105e62df84e3208e03d400180271f5a011403d8573103a233428a801502e63f7c11685d3209a01b404980a1000205e42c480eb030307341a581eb208505e682385730b7e000c0138fad008a03d403d881d119a263428c41738006512c85f923529a6402c390904c82e3138c02f416f8126009c7d680030002044c11088d12a6a0d2c4238f051056531c80b41578b7e17040a98bdd1fbd04b60008057011e00bc8238d1b025a054c826858f0c7e263435c986c82a71704490412da096017c2738025000204b43a787510eae413c820836705d603ac28397f50d22546427587cb2e860604483412d80be) (q (ReplayFast.packedGroup 6 0x25403f805b0df21ff4331863f231901fe3fe86f90ebe016c03f8589301501fe03f82b50df25864012865d187a0256b6584fe811f0b7c202407f80b61be43c587fd2d1e01fc2fc865d0ece147c08696cb1e3e09b4237918c80ff01fc12e83dd16d902263cc879f1be901fe3fe97f1106609a408686f90f1601fc114966704d901fe37c87fd04d20b1c419810d2d1e016c03f8653231a09b42c7858903f6185c043c3dd1add01fe37c86910736439c3c18367021a1cc4782846480b709a4323929b25f61c9c03f86f90ce21a3c90b951900c61bbc194805b30ae494416e828f05161c94380837700ea533404385f5025e17dc0ac800101122ad42b68feb0c52261a044c00d29ca3efc0d48fbc810f546402d897280ff19c437c878b0b7e01d4b33826906ee01fc94d82d712ce5464347828f00c653342f781590bd64ce41f184d702720034a728fc1088a3ef203fc26930ae01fcaf881df0c9e1a2203fc7fd0ab21c9cbf8407b89225012039c7cd0ef21172036c64d0a910186342849480bf268cb6481ce80bb3d24bc14057956a107a028c64b14a9013e11b90b6809b19c416b82a7057661642a88038808f1b3c5564045806e008c15f402f97460e42013c0f9269201048df401d8902592200cd55b1f265b2430a401593da004e320834306e65422002c7930d25000e06a83673095000600080191e5600140099049000614d482580b52089000682580132092000482280191e56000c05a4001800a138400085bf0a56162c8269643002a405c009904900063ae400e802703562f7479086972016186c3038acc804f00142c5904d209615bc7ef802f0442006479580fb209e019c0138fad000640fc0b0882123a500be002858b209a3f7c11080191e5603ec82780670026412404c802f103a208442b912f20861164a12900a805f006479580fb004e3eb401f800300f5000682580051a3600042eb8fde8003000c00c8f2b004e3eb401f80fb00f620744228821004a001400a9017000254d491a8221201641342c5804f1e0900660028015202e004c0138fad000614e40df90af286a3de478c8075008a2aac0a18ad8800b001482380132092009c7d6800320965e3c46b882700323cac01f8806803300640f280451ef2005480b825d03f2080c408801320920014823978f119e20fc8258001107242bc03f4019a09600148238013209200648f48f7901ea1584c1c4019a096004c82490470af23cac00a9017002641240138fad000600fc07d80b500f6411441388eb0b2615849258f78800b00bc2df8015202e006411380270002146c0d5802d025604a40028130805f16fc00a90170032004c82480271f5a000c0f2802f1e5600fc00e805720161974826904b043a181c07d9794805f16fc00a90170032089c00980011d72069c0c48bdd030a1a5c805801f011e17d430c8015202e004c82480030cba4134303808315f100668238015202e3f7c00c85c100e5006600c8fdf00264124823978f004e3eb40898013209213742bc80030002233c46988db217e1514a699235306641348059043013a276c22c93e280333f7c82580132092005480b85610aba3de4822805d249648fc0f2900b003203ec8578f2a8033009c7d68015202e000c8578f2b007e01ec41d881c802b000c0008015042e412c02880ff1ef2011c82292bb03ca090c43380192096011c822804d005e004c82484e101dd01360288f79005e013403480671fbe021c795404d802a412c07f8013209215ec10b8099004e3eb4001804d03e244da026c047208a00bc0268fdf00be0064036904f06a6018482040198032411a043c1af28690066009904909ba20848b0904b01fe009c7d68003089e00648e98f2a80db13842eb964280bf01447bc8047208a017404d8015209603fc10b8629002641240138fad0006000443388e50486092485881e503ce0dec059900b20820cac19a81272b0e109ca228612809b005482580ff042e009c7d6800300be4104030904f009a212443394d8809b009c7d68113008e4114017801500060132030c0511ef2011c822805d06b2025202fc0271f5a044c0239045005e005482580ff002641242bd82170132000c220904f0c16165c4728849009b5d7ca6985bf02ee411a023c0511ef200548258013209215ec10b80030aba02d479580ff0b26239c43480c5048500be82580132092000c0239047005e017c8224047808e00bc82240478026412426e8015209603fc2bd80030aba02d42c98f2b11ca00648b0844e805f01447bc8015209603fc10b8003000214ec06c8867008e090a00cc015004e055c2e081530031005600180271f5a41340448f2b007e03dc03d881d10ae20840438015208e01447bc805d009a3f7c109802f01510136826808700a23de402e809b009a018468d8015208e004c824857909ba000c0138fad01123cac01f80f700f6207446685170f3e2084036809900023ae411a80a90422069410a900b2086049c9a289db082e413c8dc86a3007209bc40181170232227481740a98136004c824857900da026400089030696048c07590410b1e413c0b08095a73a40fa044c08700c201340964051804e01447d64087a08a01340099049002a411c2bc80271f5a000c82580ff0aba02d42c98f2b11c6239c4158869298e3de48f4943503ca06bc7ec8fde80c3) (ReplayFast.packedGroup 6 0x54a089ca470c4628ba069c1470c92179406940ff828e29fc03f82c480e701d449e8919114201cc419814713a203fc4f74073891619244e88a8502e20a3c04c80970eda0f3a00ac93d02ce051c0b585e502e605e408980150fea0c5c4d9847114f6124c1858072822724f40b98179028e179449d9097030227a453d8a810f2e0c2c0c1847b0225060e3ea955f0e0260345184181828e1ce40b9417988e2051c2f289190132025c36a9675074228c43808181150220048ca4173828e179449e89190132025c0b986d52cea0e84518870102f206045404179828e0f74147891907421c0404b96751462026436a8179136e06063fa87ad2a4505e644481778126025c1924173828e17940b989b11366092a0b9c17700ea05ca0bbc1470bca24f44448093012e0c94147817702f2222404b8093064a0a3c0a385e511420acc1ee847313d243dc0ec813304c6081a0bcc14707ba29ba0bbc1470c3e0f745174173828e179449e88890126025c4e7887502e30f740a3416f938a18744e5416b8106051a0b3c9f70c4627ea0b1c04b028d058639784a882af01d44e2415588d656620a9c9950c4e28ca069ca6f0c3a291a01bc0af016210f40e881d5061653a402e803701a612e20a5c61f147d051e0a385f5140e188c50141498c4617120a3ca570c4628da089cc6b0ef24b4a06ece751cd61d5473c4021831a0374233894325e219241d29315220617d40d6877f06464d3c010906881bb0634324846708a2250c67a805b2bde124423d92f1074a42043ff839f0eca19cc0ac8057004a3f041d4804b0e5a16242c68419035a3efc7de90af000a4de43508c990226310a06dc15900ae04ea04fc09f0142036c06e8f28828b0eb42118460806f00dc37b867f061204fa0a1c039142a5fea09fc6eb26da1bba09dce6d0f9904e61a4874b067d04c609c86c70262243a09cc139066e05a46f341398d861b1419b813182d22572097c00b00ea00bc0a08128825b604c5c7412993be6064c0e400b80162c1457d81238d8e106202ac12103ee015208cc0750419045e2038e011379044e1d7919721ed043e23c80d0821301d42264103a1d203fe394953c81f31c1424096ad075e1e744a9895b1142246449888c121ee1b4426f8119096a16e40f8880a81eb4f4437640f38f2e5a4a016c02d029503c6366804a81df03d49b540ed89160bda06cc46d028d031e40080c681131e4c04440d584325f02069c67704d5033e3d1816a818f034c1c6404d878201345e940c5817e3df2060c04113360e7205fc67d017b020c4cf40b78c46335a05ac62318f902b618587792cf602b2059c66b278502b623583d880e311cc3fa930d09a208ac7ea401980320a5c1bf832700e207d41ea4071914222ec0f994ce80330a5c445888d21d222fc35283d4802b1e2c8634013875e3bf487b4011802a004432087f3002604fc4404015876a004a008d85f00263d5c9e385ed0f5a1e242fa9747002a0a447a787150e820064075810913e219043f98e4b047201c42fc813f002217cc86f8075102e271c35d845905be0cfc54f825b076501c6086974680331fcc2378b2880275d1c9e386410fe60064038826103ee269430b877d00260bc400a4071803201d40db8158802317e4008403581ea062a011c083005e008c20c81410015008e041981c80333fe400c8071004600d4056822900ea058c01193c70e620dcc528897d13ea04240ed403580ea1b843208035068502b603a80230dc21904a8480358efa2a72011c019006a008c32095a300521904a84877d02c6269411285f703b209b2011c03524d21904a84877d134a4d143f987eb0c26542c5eb95a300ea0064011816301da099c1308109020a113402b800d1f823ed47db8f091f2a3f0c7de80930aea0d3411085c10939015e55a823b155d00d600c8023006a0354133810900ae01c62fa82c280af058c03a81da806b08a400c8163278e190401a8071039900d61148019094a0d0c3be89a502c64f1c0758acf0069008e0b193c7021a008c11489f5015a0d0c9658056815b08a40b1864100e31624a9b8057959e09b2011c10d0c821fcca8487eb0efa0d9c3098589015900660b186410fe6016c00c810d102613ac0d9401980b6058c32087f30032185c309877d0fd2004c1a1845903b248cc0258747127e3c7a00cc6410fe600643f58023037e129408792528047058c32087f300321fac11483430efa269401a802303f21d1201ac1d91e3d008e0b1864100322c6c03a844d0fe61fac1a1877d134a11645d0804b234e4d145eb81d91e3e2ad402b92211f823ed47db8f951f863ef40388fba8033016c9e385892a16008c4f687470ce2154436d8035015a042408280190bea4faa00cc01907ba4f1c320870e80331e2c3388291050219049e795bf00ea058c00c93c7170a2a6c12d8bbf176a2e9c5f98997163902b69e386411e0a07343f189a4806b099c12a81668047016ca85801306e61dfca0a8589278e035460a80130efa26949a286412aa2058c39e804b06e20dcc072805b2a161fcc2aa8023016e0764a94826d006a063408781bf1f060f7cae48b5a806b00d467840a98d8a26ea04dc7f528bd0256236959880ff122c2f2405b812a01fc51a82692e8e016cb47866f296e14d404d877d05ba1aea04dc07f012a09a43fe86630c7e2ca4ba0868880b7))) (q (ReplayFast.packedGroup 6 0xf741478147055e2e7c5e788d90ea6582a0a3c99f07ba1f3c0088113055e445a0a2c99f00ea051449e88a11efa0f74147953d183a30942ed8b06828b267c8488f7c826f2664b33823a82530ad41ee410f98ba0afa038c3c71efd0186041813700e20e4c0a387f30096043c00f83b70c1a1eec0148c390bee0424005806102623a12093d3b517ed01c60388011024d01c6025813700e21874041804b0726007c03a8175029232845f28dc918920dfc3dd839302524b0c23a82c108f605120a4c39300225cb2038c78b0dea01c20a3c0110f9e044c30e87a501f2051c008877300961bd403884fe828f00443d28d6f00961eb43d2897702510036aa186790019007e09b801f028e0f7209bc01109fd007e008801f01cb179424240c784c61fd4064864b0cc5007e00f84990729007e00887f508ce124c06380e50f5a04dc31087e70e6a498c118801e81cb031c0af926309261fd40d280e501ce052411883a51a55069606380750022057c93181e30db20aca0afc0c7002201d40af8bcd2cc61dfcba693cb21ae0c4c0f186d30565057e063849308ce004403a82b30db20ba416f814902be078c158864b2b75031e06387f508ce124c244801105660e7c0d3877f034a4f2a0d3c7f508fa1f82063cf57026e124c3109313018e07720d2c3312acd04d609a83bc81933c440644167ab2a551c2c18481075e23044538819096612d4a9e90dd01fa085c0b34021889200820d0c8ef1b61061e0ba81870cfa33fa0c5ccff030f020c0bac17519ad06163c2932282eb05d42fa8cfe82eb05d463c83dd051e01d48858c1e82eb17d467f8cf72d46016c0ba818319fd05d667b81750d8633e20bac18319fe05d402541838bea335a0c0c3af21ee038444f8629115247fca84417b8dea562a07cc0111add007e0f186bd003d005600a80f882f300542984177802a10520b9c015226d05c600a880c82df00540f5416b802a13ca0b3c015291d058e00a942082c300549d1415d802a46ca0abc0151079054e00a911a829751c40e2814e824f1f3c089d7210226049c0a58e070bea26ea0a5d7210226049c02d82c30bea35ba0a4d74d0135051e23384930f1d049e093814700b650320a3c07501060e4c62f8bf91bf204aeade8cba824f012c0ae940c822701bc069873901a61b1c6c286231b71034e0698d6e80df034c0378d6e81bf151c845407188da47d2037d72100e2044c146806f024e037c363804b0e6a1b146fb40df87ba0a3c095804b24b61cd415e82fd01bd04ae3d883c109465cec09584292b0e1192095c78b21ce0db43c392d1025610aa093c12709460ab2093c6c70096049c6828cb506fe1b146fb92c30582051423d8354828b22e4b41412780960f7497d8ba1051e428c17e97f901bf037c3628cb681bf040c44586c52116341a037c1130e9e28441618cdb0f160dfc041804b01520f7463f86f50ce2350c14782a5056a489c3d6873526ea5fe423d87ed2b1601bc85c4071ae42044c06980710586034c6a387f50926119c1ee875912e101c6b9080711ade012c3c587f50e7501c6b9080711bf629c409389ad0f92096453880de824f049c2fb8af4824f32d40a88db880e3049c2f28cbd17f629dc3fa95650d82229420c891d0f5a1644702849308ce2d4cb2b92630fce163c11887010a3a5b6c03882fd003d049e21785b4822701d4ab840ffa59222f2069c5f50ed502ee05d85830aea421a05dd0850aee422204cc099063a0c7c76340999d520c6c75540978f821f24268920a81275b3c0ac4091a2b20f8490e407f824e08b40d8840317ba175c768407b926a0a52039c76f0fad01be2f08a64809b11cc24881d100f6081c104939f2395007e0f1801f028900560a38083002a277431189e0802b005449e9091028d005603a8147010600541478073009a051c03787bc802b0054450816b138a54f44f0406f828e1e5c4f0401580de058c00a84af00fe10f40a4407f8c3a22840a3816f2a7a020c4f340738c3a01bc0b18015095e051c1598623087a28a2037c88900ea01cc03a8163051e01bc4d589c5052e5464523406f851e051c1ee862300dd01ce0bb88a1028e2674a9e8083134101360268a1f009a01cc30e8163002a12bc5148625087a2612039c06f02e201cc30e828f00ea228415a89bf145218941ea8523130901ce0378889002a024c04b89ab149a016c529406f945e22240498097134e549c03a89be809b01bc31188a11112058c0a38091148e0f741478177135601d44e2953d009a2782037c93b212e222400a81470126025c311806f0476278403995950f9e1c0403f89ab2a4e055a03fc163002a12bc37b830b1f9610f40b0406f8c46251c4608163002a12bc0488093012e0f040a58627131610f441b846d03b223dc4d58463026655fc189806f138901ce52d80110295005600a81470f7a051c04181470f2e01cc4f3861f13b901ce0a3816b00fe01cc4f78797002a1ef2039c14701a6051c0b3816b0bca005404880ff0b561ecc039827507ba19bc15a85af254a0b7c0a380990126012c41b855101763e22039c073028d03fe0a3816702d6179400a80ff212a298a07fc16708ce051c3c5817b0dea012a069c6c5146101fe03f864902cd01fe00a8167028e17944198073a12227a200ac167127a246400a807301fe034c48c8113259e051c2f2984500fe) (q (ReplayFast.packedGroup 6 0x38ec74d87c90f821f1c3c6806f032a08b409d811f012501563c4878d00421e2c3ba877305ca0bac0008ead0a723b7c35086bb0832068402a866d008e2becbde8ae880ab1e2c3e487890832068404180b700be14ec7428edd02d21a1c66040038f1217dc00c802100060154015810b05ca000405c8419017e023a05cc0210bee0064001805500561e2c3ba87c10f8e020c02581892baa3a14c7d80bd026101562fb878b0f821e240a7800b00960e9c24f400380321e242fb8e9b0042000c71d802b01ee053c04080831046062405b88691d0a07947ec400380061dd43b982e5176e63ea015ce9b0f921f043e38e3b00de0654015813a803317dc3ba8773021a006405c808f00aa1a642908edf0d760f4c16e82e50b123ab471d8ee30dc63b8202ac10d003217dc3c480b900aa012c047856f083202fc00082dd05ca3ab471d8ee331c203ec8d480da817f1a8434f8edf0b1a3b9a047c08f01d502e612880b680ab1dd43e395d50f121e342fb8019021a00843c587730f921f0407580bd169e02fc05c812f00163b94771813b098a01540cf81592b3e39647498e8503ca046c09880c31dc20bc44c994170ad23b7200cc10d0bee1dd43bc87c10f121f1c17184c70212033c00c95d504a6031200cc5f705c6033c3ba877304a2006400186bb0a4227b200cc78901a603e43c480d3083217dc17180cf04a2131c08483ed05de0ba407480e101be38d4350869f0032392434490a481c33a9c350869f1d62038475a40df81f6638440e8827227e23ac06f40e99d821a8434f8eed1dea03861b3858d0e99037e06d856f019615dc34490a529623b1206dc5990b261d3c31192c081a717dc3c484c701060422067c789098e042408687730ef2497c9468424818b27b405e8469075502fe3ba87c7308d02f607380d7093d02e63bb86aa80df01bc74240b78f161f243e087890f8e1e3406d40038eea1dcc00140b58f161e243c680571cc1000e074800281531d0c04ac7031dcd023e3bc87c90d6501be71d81931d3500862f58014803339042c68e48802b01d403780150f12006462a80210b52051c00cc01500de006404780951681023e03780b51322034c00c808f109601bc3fc80b7028202f44bf80a9086e2cc205bc01500de02545a84019803218940c3401980de1fe421b808f00de212c7a388a3003102a624083af07a2228445d84b50c4a02a2047c84b017e01bc3fc8015016e1e9cb6f85ed0896346c4c8808f0586171c39f8c890282167c0b480e10c3a2144314811316f22d72047c06f0f4e1fe43df85ed002a525c04793ec816f00846ac801130d902b603a80b88153120445588bb12a6437487a80cf0966551caca835d01fa18c40b9402181520084c3840a992e601bc3c480150fde509a010c021228a00540aa806e8043031405680a9133204dc333807507da0c5c3cc806f0bf226440108c1d2aca0ebc452889f101e242437685b7016d02b6054899900ea005403787890d8226ec2fc899101be5654b8c8953047a2284ab280ac81bf01bc05489990d8226ec2fc89910fee120400a87010d3e1d841bb84b3117a22b41fa816901a502b6b338b1e81531e6402d89bb0e1202a41bf801c815302b405440d38bda346a05ec06f002a025205ac5f900dd02b603780150ff64fc4ab3847312e500561ed80ad002a02a60548cd4802b1f2c00a89990f86465405e8623178602f431180b50f9600544cc806f2c9626ec37a837f018a57b469940bd816a1f2c3e1801513324654037964b13761bd46918bc106fe57b406240b5b0e202d403787c30f760044069861f024902d6c38806f28a226443d287bb0bda004468d80d30b4a06040a0887a803317e44c840158796005434182c3016a19ec5e780ad0b8e1f2c05e8c89075e05144dd80192c6a037c5ae847b05fa11840ec85ad0c3e044a0a2c0150d060b0c05a8bcf017a3224ab288a512120f2c33d86f30b5a357ca838d38817b1f0c05e40b5815a02d466a806f028a26ec3c489e312e5051605a801517820a5c44780b50f8601bc092c43718f502f621b806e816b0054056806f016a26ec5b086230bf2264405bc06f1786060c63e82970bda464c0b48d1a816b02d43e1806f0c4610dc00a8bc306fe0a5cb058c7c816b02b405b401580de00543e18436802b1f2c037931d13761bdc34180ad016a31ec2d68d2313fe33541d787050cd25ab424088d902be254c4ad8299052622844609875002902d63e5806f263a26ec34182c3017a17b42fc8d1b13220514056806f016a05a4092815fad5a36f498341258c46060a05ec6f70c4634ca056c06f2dbe144c09289990f9602b405e81378d8226ea092c7cb015a02f44dd806f08925b7c09b86f527e232143d287a90e8653fc0924147adbe01ba09bc7cb015a02f44dd806f2dbe1b3422490df29fe1d0c9f887a91efa04962fc8d1b015a1f2c3e1899112c255ea05ec12500de5b7c22480210e662642056c43300df267c025806f015a267c0418638815b01bc4cc82c3133e1bcc05e85e5047604dc39587770ef202b40a3871d08da1ba20a3cc7b0dae2f020a2c6231a7102a6311818680df02fc02d80750dea267c4dd81451efa051c18b83dd051e0214054815f0f9e0044138874900dd057e3cb87bd095e24f44a388a1118254f43029660829352ac0b34147933e01d40a28f7d1376) (ReplayFast.packedGroup 6 0x20ac410881d00ce000c0c68ecb003239ac0ca81911d323a0c0118027020a045c766835b02de197476b4027800639ac3c587c90f121e3410580568047000c3ba94eb00fe2884766857302c23b5a00cc18d00061e2c3c6959f02b2079400c8e572456505c7674019831a1e340ac80032d9a07fc08f8e9903263a0a007c0030f161e3431d8ecf00fa020401f818d1cd6567ca0b400d8012000c7228ec11daa3accc268285307d002600480030f161e243c6800f1daa00bc05e8019018a003414b83191c263b241bf908d085e3442006c003001a6134004878b0f12003c00c80c52526209444c82df1daa1f243e3878d004e0d241a0908d05fe10d40118ee91cea454c0ac81ff1d450066771800f8006003400487790f92003c00c8041062e00cc846842f05fe10d4204845f00061e2c3c4878d017a008c00580551d0639ac0c9815903ee3a6202ac78b0f121e343ab8e131a2e5adc7578e65096205640fb8e9480670c5c3c58789011e00a401985f70f161e243c6800b025e3994495805902b63a5408f81931cfd00ce05e878d0f161e2401782971c261d5c01984350812008c04a800a8067000c05e87890f161e3401782971c261d5c3a88ed906e200a416d80330bee000c3c587890f1a04bcb668e6a80830064007800300121f243e38041085e423402a40418032003c001800d00121e2c3e487890f8e1e34049908d05fe10d420480bd004e008c0058349012a1d5c0208d171cca3abc258915103fe3a5204ac0031cd63a0c8a881ff03263a62020d8e1104e23ac02087572f7e032cc684093801e000c00487c90f8e01561a080278f161e2405e93a68033003c00182fa801f0034004800305be006476582df017a09ec3ab8055062e003c013832f1db639641a8865480ab1e243c58e130f1a5ec42008edc804f128c3c4878b25821e343e48459004e0c2c0878054804f1e24054400f85be1e2405e82d10eea1f1c0138983001e0252013c7c92c71006613d80090ef21f24834400d801a0b7c71d400d801202f43c4878b000638e472287571c262a1c3c6802f02021f243e382fb1c66024cb5b829706920d04c20908d1c860bfc20485711c7a38b41a8821f02a50026006800300120b7c765400d801a000c0048e391daa005434c8eab31c2209417d891301b5003600180091c723b5400a80fb0d321f243c487c70ea23b643588ed10a7a15cc00682df256a3aacc708041103e4adc415886f1da6610472b83490032023c14e80ab014e1b1c31280a480331b94871400d80063b2c004c699017e00243a987571dea1ac47718eed002a14f4001984d0f161f243e382df018a010494992b7103e3bcc415858909c6610472f834923ca0794a0b80272ca9002605f8699002a00341a9801905be036c001984d0d32243448a88cd104e01f49498009018a3ad449386b11d61006600683530d3202fc00a82d31dc60064773890d122a1ac446688271dbe63640048926801b1a6405f8015059e0b54169878d1a82000cc26878b0186031406782fb0032244448a8895104e0e14c6c92a7062e00fc0064019804a1a643b987c10f8e1b2436580610096008411d8b4f03ca27b42fb8b151d3600643148897129e2c3a067c003309a1e2406780db8d961b24069c78d0bee066a067c911122a22544138387318a12bc0c68108818b3acc16f8ee28187010495797bf104a0a5c15440bf802a0b543c68e450eae3504080869905821e2c05f80611752030c3648cc31c2a24443de88951276251c84b88a902ce5a0c1a88386818717942fb920b1c7502fe722875700061e2c3e487890f8e1e343658e13121a233471d82df1c66024cb5b853506923904c20978b1c8502f63ba87c700c2020c02587b523e502e63608122804f0acc366878b0ee61e243c68027063e0e649d394491cd102d63438e94812738cc3438e3e811f000c04c8e571ca20c6472a406f86de0bd202fc00305e90156312812c806b39cc3508e6680570d3cc7a92ae80070054c1480028033017c015400380421e2c3e087890f1a17dc00c800305c60ba41778055006a056402b8e651cce398c715804101ee064c03e80b5103a26f489f8e6f29f60fb47ad8662806b17dc00c800305de015401087c10f1a07940478e3100de2f747168245024207f4b4e8e291c7e14f47228663006a506c2b88e4280df000c17782e3011e38d400c82e91c6617dc02a80210f161dd43b987790f921f043c687772fb60824acf806f020e38b433180930d761adc36e853506ce276c71f80eb084a38f4343894107e205f2049c78b0f121e349388e410d4210640d08083033605a4660408f83ca17dc00c800300aa0ba4010808f1d2a024c0378e7d01723a3c05e80fb1d4502f608d82192526207442b81c881731e34acf87c1024207f4b4e8e4f1d3a1a1ca428ea10e42198a049c7c91cc6081c0c88bdd1cf9023e2fb80190006015401087c903260654047820717ba3982047c5f70032000c02a819301ee079417480210f1a01bc73f9293103a207c42b882b011e04840fe969d1c9a3a1c9158e8a811f07943e4878d2d9e39ec0888211039101be3e4878d17ba17a202ac789029e1e34171878b0eea1dcc3e087c70106012c0cd920b15ce0e941d1800b0c4a1adc549804d0f89000e00c85f71d36000c10780551c7603dc02f919d104602dc434919080bf)))) (q (q (ReplayFast.packedGroup 6 0x44030800700ee1e2c3c68083033637345818c69198e05040ce885522ed004600a8001220225144298009001f001c8578007037a08e403b80030f161dd43b987c10f121f1c29c8767027a04bc0ce800a801300540048001000e000c01280830116276c0468096801b000400380030ee61de42649363012d00263e08662800300540018ecb1dc6040400480070f161e243ab85390a763b7c76e8573059a166400088e505c2458475686e70d0e1a6405e8e12800f001c004c00318c5001e00a85f70066001c00b8015001e003400487570f161e243c68ea3032a1d4c02b814f03ca01840698079207a2c0a004c00d000e005c00780090f121e3400c87571d823a8c73a9367023e3a2c49483ef07e6064c0a7910d008d00360198017001e00243c4878d00463b040068e7502b2009c0f281ff1d660a6c72f400d801a1e2c3c4812e801b00240118ec10066005c0078699001a009c0088e74804f000cc26878b0f1a056404881e503fe0c5c01e8e5e8047001c3ab800e80231e2c3c4878d007e00ac1f6810904c6015a003c00300120be401187890f1a35040018017309a003c004878b0f921f0401d834f002212bc217844709a20e1c14a847b112a0ebc4108877252601f4003803f008660f4ace87a1113e22a41fc919f1d2a398c74e959f311500460078009002e008c01d834f0f12009c90583ed0182010402280110106345a022c78b0f1a3a5404198111cc6567c04883172562622c74e401187da0d3c033801502d624a425880830f12376c2f5861d1be2381c2cf80110fae389a020c3ed0f123a8c4948e8b080e020c77484b11a2d00ee001984d1d823a5c0208045007e00ec0dd8e66808b01f440e8825104e211444c88eb1292252c75d8ec3008a10d48fd85bd1d8901163c4878d1a82482c1f684071d02084c0c9892f2662053c0b68795023a4432020c4af088e00ec03e8825104e226447583870196166201dc78b0f1a00ec01f80431cce3af48f0815a8047000c00b984d001e00243c587890f1a00cc02084af085e111c25f829500920c5c0228ebb06a20e1c44a8821254e01f401f8022808b1e2c3c6834f070e2254410887725264a9c03e8007007e01147328e6f0db20fc48c08e608093000cc26806707122254448882110ee4a9c03e8007007e008c1a793d5008a39d473783f102de398473b80350bc63c82022c78d02b244cc0ff8e4d067a396a011c78d1ca6008c73340418006002417a803300121e2c0208045062e01249058091010660447334049838200ca022c033001201040018017309a07043c6920b01066044733815903ca07fc729803d807a45fc95340418066000c00b984d001e0d3c0208385112a208443b8081081e06340244041801e0d3c01982390f121e3400b80150f160c5c02286d900820154667843522b2604473a82cd1ce6016436598650595016600a86990d3e39e42f5990280ab1e2401983ed03820422020c34f0f16018404180cf01a61a7c6878e152e32330a019c00300120be200bce3b002e01540dd8e2a802f01547158041006638fc00780091c6a0d3c0358e4502021e34acf815903ca005c723805f1c9215dc02c855d0ad2390c71497a70e425b340ff85fd1c5e044408f8f0f17b1017e72280091c6a01ac007834f006638fc02080551c561e340ac80171c8e079471d80030f161f1c17a80910cba0c5c35480af1c620fa42678e3c80b338ec02a8e2b0082003c0048e35069e3914080878b2f32165418b88e511d2024443b88991c660e1c1ce84af00930fb4905401783ca15d40b58e3103fe38a42b48049002d01563c680411a8200cc71f800f001238d41a7806b1c8a0404013981100c2016402a857500be40f4111856702b9017e01380090f161dd43b987890e021adc09740558f12009c3c58055025d016658781411bb9015602080273022018400480030f161dd43b9878d0d6e0be43808feb03363852020c00f0eae3912019ce45001e1d5c00c80331c5239143c58055054201042b091e114d2390a020c7c900061f1c0198e45001e040400c8e2900c601040048e35069e0e14449882b113623ac02a83452f3202ac8e885712196392472186992a1501563c6878b23b901063c5831706361bc471b403380663914c208e430032003c0048e35069e04043c58757070a2254c45916109c23904350978a8067610400c80630f161f1c3c683170c5e1b640198019051e13d4722800f0012000c3c587890f1a0be43ab804b086a35047108e131216333a019ce45001e1e349b38e2b0eae012cc08402383fe056200cc00900bd003e0018ed51c7261340048eb7002a006400781331d9606ec17a8789029e01843c680470f161dd4147800b01065a3465995ac801f000c76a8e3900123adcc2680190f161e243c68e6b0046003c0138056801f000c72b800f103e20ac410878b0f92079410594ef24ce03bc7678ed309c60efcc458ed7013215d40b084591d99008e0018ed51c72002475b984d0046009e2fb80148047000c73580190f161e243c68057000639ac007882310d2207442b88451042008c74194cb1d9a009c91a975f1d2207e474c4027800607943c4814f00c23b2c3ca8fd91d32460c0fc84bf0cba2b1c7488ed70c5a0352011c0031d96008c0f280031d9639ac42b8e912fb604540828117249e3b3200cc00f103e) (q (ReplayFast.packedGroup 6 0x18a4b4f8c3f01060164c2b86f500aa496a032c07500ca019e0788c3e80cb04a427682a507b9016603a801b08fd006600d805b003100763c8801c8037016411d801b0096180403086f7013e017202cc0590476006c30086c71ae1016611d801b0096180403086f7013e018c02c405d80c6003a01dc6130005006e00d85e5005710bc24684670fa603b200dc23b08da06d4022803b010601d43638d4100c20c1c0158297281a2ef400d8bb2807708ec0da846d04ba03640308031008a00ecb964051801e00ee23681d9106e01c4032401180960184008801b87da11b401881d9106e006c31486432106065c11c843a80370764345846d2a66006c18889ec802301840258797087a20dc22180ff00b9001e3c88006800308bc00a80110096098c400847300ce01d41cb800100763dec09c80af224e08dc9e280510c7e01bc07540518b8611246b74001a24e022c2e182e7076211cc0338263072e3dec0d184491002213400893c5200a0144045940700ea17ac29c86b90f720004025814f07ae02e4097807b08023e5a000c00117b5019e40085fe80cb32fc01c406383b20c2c21e91cb04be1354247405f8e0a12ccb2488bb117e1da448c88150abd01761bf81d908da533c259823908f632fc21840598c3e000a01dc47900765aaa02bc29701e90006000868080ab000413b405380023152024c00113c5011e0008ef6808b00045d240438002457a020c00123e900fe0009666807b00049d7403b80020cea01ac0010f9900ce8858ca680573504255910b2b5a329c0a08abe805342441d78481127a24ec4a388a1212e22a446081672b2a551c0799723096a1c5c38c917b04420df40b94023a8d2003a00cc07508fd005e0308017127622a449e88a10052006418b802b0046328433281868057005c4a388c1127622a484b8abb12de22bc561954702925a0cb91834f02ed006603080290796005c49e88a1003207944a388c11276425c0158abb12de22bc5518ac32a8e12cc81e936f042e0df41bc858302e500ae0308017128e230449d88a9127a2284011818719424c1c9f3818f21ed008e0308022805301846638b0302a23732013cd3b15cd007e07285e5003e005c49e88a10032098c0128ca106425272012c01f0bca008e00b893d11425b841324019955e150487b8380802f44047ed4011800231aa007c61d0007000c004c5f50029000e00080031ade012c3799667001d000e6b7804b1ade01d400880031bf2317c0048bf9010604aa004c00314ea003c0b28d6f000600446fc86c30002003c0018d6f002e1bdc23c91f52e4232ec6848dff2f061c04bd940039ade004400b80830d8e341465a81130f2e12040018bf501fe5982001c0011ade020c00886c7196a01d462c80171a0a044c3cb8481000643dc09987cf0d8a37dc0128019001e11e4068886100ba150c0044019851e004403a8d6f00c25c8400c8d6f0f22020c3638cb518b2120400ec0032a7900666b78011002e1b1c68240119ade018404382a51ade1bd4c2b800f0e72005c041808508da005446f8011054610841e483110bba1cbc4fc4017802e122c6b785e5090a003c2ed8017809635ba008c6710dea48cc0bd813e801f2d8c6b4862716e5002e11d897900c2002a006c37f01c5002e005823b26b9002e87d800b0902012c36690912f66253cad0893b0ea60d4c10b858301fa22a438d88b711fe055c0b1806b07e9002e34c848100961e5c3dd807500160074b918701117a22b434f968300ca00ba005c01506ee01d4362823b00162e346a088a30bee2bfa005c6f32a950026025830b0dee11ac2308347006e0aca003c3d10007227c450909711763f343ea40018002000c3e087c70ec200240058007001e0bb4006400f8002001c29c83d3035e1e2c3e487c10f121f1c09780530275003600080070a720f4c29d81af00061e2c3c4812f05ce014c75f80dd1cca382c738400b80120004003878b0f1206bc2fd85d707a600a2004c0090002001c001878b0f821e243e3800d0ec20f4c007853b0bee17ac32e800b0032008c3a98011002e3a72011c0030f161e247418ed102621a7420c40118032001c0088e851d123a2c17382cd1d0100463c4878b001604bc098801108321a7477540198002001c0018ed91dea3a347738ea51de204042b9821305ce5f547624017800e3a8c74f8e9b0ae6136434e82ed016a631a008c0690ea60d4c00387c90f1a03f410981711dda39cc2bb817902320562007c00107a60042006c0070a720052004c00d0002001c3ba87730f82003c00494dd002e149c35b8529019a103433182d305ce27b405b40178002004600187c10f8e1d8c3c587890051003e0008003000e14ec29c8eeb1da23bc47448eef1dda02ec3a9835300d20884080815d0ad205e472e400d800e1444a6e80090a761f04331800d0a2200041e994dd0ee61f043f280070f120b9c75f841918c21ef44a28853001d003600080031dce3a147728ee31dba3b2c1a98221020205c2004c0070f821e242fd81bf0cc5000600a800700061f043e387670a7614e400081c300121e2c3ba87730f1204f40974009801200040088007002e1e343c4805317b60564006865d2fc235ba006c7c1001a198a00bc00700020b9c00a80090eea1dcc3c485390a7604f401a84188023070c00340098002001c0048239037a) (ReplayFast.packedGroup 6 0x2adc002806709ee012a002c0150012004c02d809f003a023c00d891f113e22a4228804d002e00141d790f508f6034200dc009002210bc009808f003a11440268017000a0054400801b075e43dc44f88a921ea11ec32e9404802f0074004801300b6027c008842f002a0084060806f00c2005c1d792ef09ee01e2010c009004200da012c09901010076004801300b6027c02481e08027002403a80510012020400e8011085e0014004808f04c6004c04d802500ce00cc0374025875e3dec2ed900508f618a400a90f7113e425c454802f004e0094019c61f018100be026879d0fb25a941fb807d00ee0b043378bc680273dec23d8015002600ea00ec009000a00742298080803b01d40048011085e18a4047802f08f600cc031801d00aa187c060807300d500ce0158011005e12fc23d8009085e18a400a803300ce009c3ce881b21ed00ce2338011085e18a4004808f002a187c06080bf040e082465f80a300ae00cc00d8073002d015e04f957f05fa5f92017c009000a0342008c005001209e40404005801200bc002808100ea018c03d83a3015608c4530861f018900160048011005e00141d1808f002a015c1d790f7113e425c4548629074602049e280ab0baa08c423d8a6121fa43d4322802480af020405582310122013c0334047804e188c00f402f805e200433140378c3e0182017c00901a5001600282e3098e12f4989802f074600244008663046202ac040402f9002298432886b90b16198a008c00510023d5c249806d1c950016002800901022004008402b80120202002c005008d006601b862300c900160048075005e014404683970056001400c803b8096008e31180668033023437a804d0cd60e9403e801521ee0ebc452889f101e247484b859d0da214fc00c803b0b4202cc03440198dea18a4046804d0cd60e9403e8397002a00ac002808b003243dc1d788a5113e203c48e86d1016614fc06080c50186021c04e8a6080330064ac18022809f187c05f402f80120e5c1d28075013e023400a8097005e02e40428056802b005403a804f0bea17dc03f407382d201cc876404f9002098c331813304c611cc10380012dfe200411881350122013c2ea84d10192112417781070b16191406a85fa8123200409a93c5085e09e453086450159013e0108133100204d4131800900025bfc04885fb0136475c0998473040e013c06b858b01ab4a5c29e409184c611cc1038009100204d4aad80012dfe12f48eb809081a7098c04040d19ef60202001c6170005033e30c8002819b153c00140cb8aa2000a063c54b0005031631f80028187190c00140c18c7a000a05fc1d9000502f62d88002817716cc00140b78b56000a05ac477108502ae000830c814b11b4052405180a2188c03140a980b2188c0c540a780120252052c3c90c55017630f861d00d10136026862300b9001e0039600813f001c1eb4099800e5c1204bc007274d025600380f88127001c1f24091800e052a047c007029d023600384188117001c2664087800e21fa042c0070801020e00386748103001c5b6407f800e2ad203ec0070e0501ee00389d480f3001c6da4077800e37c2037c007196101ae0038c5680d3001c6b94067800e3262032c00717bd018e0038c4280c3001c6c0405d800e369202cc00719e501560038c1a80a3001c628404d800e3762025c007195100de0038bec8067001c6064029800e389a013c0071b5500960038df48047001c669401f800e377a00ec00718ed006e0038bb48033001c6674017800e2fca008c26309260134063400faea603aa006c6150005002e6388002800f001c39c800c800f001c00d802700c2006c1e6800f0f22002caee828f0566002c30e8003001a01d423c812700c6012a005c00d07624404007801b1b92005c0c3893b128e425c0a480831941001e006873900ea00340058479024e012c02e80068017001c00d8608800f003411f80610036003439c8dcd1492003c67b83b11b92020c650804b00160ebc24086f708f2001c00e8133051e3dbc01b817e801b0044025800d0916176c0eb801107ba0a3c885800e801b004402598570dea003404180850032187402a800280330064006800f00220f74147808300b618948858b3a8033007c0088019001a003c2a683dd051e020c31286231666223c5a1401f8022012c0308068803300441ee828f00c2003c88580830e6d0036041801107ba0a3c03080191aea003c5f7805b1bba297465581030c3e222c025808500061bd402a804716fe00340c34019802200640c3804b0dea011a00cc04b0022016c0419101128e23040089857001e1e441ee828f054a56b48858033175e5984a67801503e211ec04282a3166900460078061003600445f28dcd1486005c67b80831942002c0f28028802f004400b801b13a5005e00d8011001e01d462680150bee007c5734011801e006c0088083002a005c13185eb0bee008c00c802515750066880893d1142006487b4023801e018400d8b03198e0da46f54017802211b40258075024e005c12e80d900a1005e007801b0106005a00cc1330045004600d8a94801f078403a8061090e01d403380750032350402c800f0bb6061c0418c13002255c2007c065001d01a62ed98570dea1ce40418085002a237c0ea83c908da1084991406580b201d400c8d4100ca))) (q (q (ReplayFast.packedGroup 4 0x4400080e7018a003400187810f0a02dc06685850b12117c231932321b2589c23d82fd00861a440054013817a032c067401188da0102000c0a70002017405f400f87fe158a005c04d013e023403e808912ae0a0a000c05d000200c4236801b001e0824105825d0022000c005800d2d3a4d9c5ed80b7068e56d429e85fa80230004018846d001e0824008825104c20314009824d030a033a008c46d08c2117c182878513da0314006400f800200c423680b1015e005c06280110186003a008c001006202c400b80c5015e11b411b8013049a004468e40178016003405e81428027000401880130c02027c23687db018a5a8480282372b6a09343d584f101d64c8c00b836f0efe00a435f80b8803711b41dd950f056e00b48648143060a02f4067800d018e08dc4f68c7513f1005e23d804d017e11b423187850efe1e0c1e080cf001a14fcada801523f656dc1b786bf0119004e02e8012802b11b42318461046e4cea009c015000200c423680bf0026465406180c50cbe32fc10480af01d60c14052846314ce1e141e380cf147649da00ac46d0b45004e05f846d0006002c00680a10f0213bc37e81430e463dcc34a4003817e000a008c0bd019d00160159127001200140008080800b00442178009002a004c02d809f003a1144026801b052e) (ReplayFast.packedGroup 3 0x33c05a80c5017606644f68039029a5b3a006c46d017e01c4009800b008a00043c283bb07920034067810f018a028436f803908c232fc408826304ba27b425d800e8033027c00081b4802f000400c401588da017c23d804f08bd004630e800a800f001c005c0bf0022002c0298030801711b401a8017001601c400980150f0a02ec22f846300720dac44240158cb60032005c00108da002c3c087830ef600f2005c46d0002005400180cf0f0a117c23190d90002438c17e847b0efa030401f80110d2222c4005401580a611b401a80110002006c006865f041232fca978d770029006e00b80bd0aa9005e029803f08da)) (q (ReplayFast.packedGroup 2 0x2fc97b40018002024a003c0010126029c001804d002e00340058003009a005c00396290045003600f81872c52012a000c08108da00fc00087c3238d002e3118026800f188c02c400380021bd400140018032017400040038022001a000c00108da02fc005801300e20034499845f08c60dac36f86ff0006) (ReplayFast.packedGroup 1 0x2404080011002001409a91988003020404a8047002e02a4000800706fe11b400183c1004a013400a80830e0a01a43cd861d2c92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42769 : (runProg 6 (evenMask 217) (s42769,get4 s42769 0) p42769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h52 h64 h84 h93 h102 h104 h106 h108 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s42769 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 (R u112 Z3306 112) 126),(R Z7278 u104 104),(R u1 Z3 1)⟩,⟨Z690,(R (R Z4470 u36 36) u102 102),Z690,Z690⟩,⟨Z1369,Z5301,Z1369,Z1369⟩,⟨(R u46 Z2297 46),Z5830,(R u46 Z2297 46),(R u46 Z2297 46)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3519,(R Z7767 u28 28),(R (R Z166 u20 20) u36 36)⟩,⟨(R u65 Z847 65),Z4691,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1560,(R Z5448 u36 36),Z1560,Z1560⟩,⟨Z2556,Z6182,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z344 7),Z3757,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1046,Z4892,Z1046,Z1046⟩,⟨(R Z1738 u36 36),(R Z5616 u106 106),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2825,(R Z6721 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z538,(R Z4074 u36 36),Z538,Z538⟩,⟨Z1202,Z5023,Z1202,Z1202⟩,⟨(R u7 Z1996 7),(R Z5723 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z6976,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3353,Z7422,(R u65 Z22 65)⟩,⟨(R u7 Z723 7),(R (R Z4516 u102 102) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1391,Z5346,Z1391,Z1391⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5869,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3564,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z891 84),(R Z4773 u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u93 Z1591 93),(R Z5467 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u52 Z2623 52),Z6326,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u65 Z418 65),Z3818,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4941 u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1797,(R (R Z5658 u36 36) u102 102),Z1797,Z1797⟩,⟨Z2851,Z6780,Z2851,Z2851⟩⟩,⟨⟨Z574,Z4195,Z574,Z574⟩,⟨Z1224,(R Z5197 u102 102),Z1224,Z1224⟩,⟨(R u57 Z2089 57),(R Z5746 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z7071,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3415,(R Z7578 u28 28),(R u1 Z38 1)⟩,⟨Z779,(R Z4560 u106 106),Z779,Z779⟩,⟨(R u84 Z1434 84),(R Z5370 u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u112 Z2430 112),Z6002,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u7 Z306 7),Z3619,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z917,(R Z4828 u106 106),Z917,Z917⟩,⟨Z1640,Z5494,Z1640,Z1640⟩,⟨(R u52 Z2667 52),(R Z6430 u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z456,Z3861,Z456,Z456⟩,⟨Z1124,(R Z4979 u36 36),Z1124,Z1124⟩,⟨Z1879,(R Z5681 u36 36),Z1879,Z1879⟩,⟨Z2869,(R Z6845 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u108 Z591 108),(R Z4272 u102 102),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5247 u36 36) u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2207,(R Z5766 u106 106),Z2207,Z2207⟩,⟨(R u126 Z3200 126),(R (R Z7132 u28 28) u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3449,(R Z7649 u28 28),(R u65 Z70 65)⟩,⟨(R u112 Z799 112),Z4598,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5396,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u112 (R u108 Z2499 108) 112),Z6102,(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩⟩,⟨⟨(R u71 Z328 71),Z3689,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z999 84),(R Z4856 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u65 Z1689 65),(R Z5594 u36 36),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2757,(R Z6546 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z493,Z3974,Z493,Z493⟩,⟨(R u71 Z1158 71),(R Z5003 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1928,(R Z5705 u36 36),Z1928,Z1928⟩,⟨(R Z2926 u116 116),Z6898,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4331 u106 106),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1328,(R Z5267 u102 102),Z1328,Z1328⟩,⟨Z2232,Z5790,Z2232,Z2232⟩,⟨Z3256,Z7220,Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3322,(R Z7310 u28 28),(R u1 Z7 1)⟩,⟨(R Z702 u110 110),(R (R Z4476 u36 36) u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1375,Z5310,Z1375,Z1375⟩,⟨(R Z2321 u61 61),Z5836,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨Z185,Z3528,Z7831,Z185⟩,⟨(R u65 Z854 65),Z4738,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1578,(R Z5453 u36 36),Z1578,Z1578⟩,⟨(R (R Z2585 u54 54) u58 58),Z6206,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z365 71),Z3780,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1056,Z4898,Z1056,Z1056⟩,⟨(R (R Z1760 u102 102) u106 106),Z5629,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2830,(R Z6738 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z544,(R Z4082 u106 106),Z544,Z544⟩,⟨(R Z1208 u20 20),Z5042,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2019 71),(R Z5728 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6995 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3372,(R Z7446 u28 28),(R u65 Z26 65)⟩,⟨(R u71 Z739 71),(R Z4523 u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u84 Z1422 84),(R Z5354 u36 36),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2401,Z5954,Z2401,Z2401⟩⟩,⟨⟨Z269,Z3572,Z269,Z269⟩,⟨Z899,(R Z4787 u36 36),Z899,Z899⟩,⟨Z1597,(R Z5471 u106 106),Z1597,Z1597⟩,⟨Z2652,Z6354,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z427 65),Z3825,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1103,Z4949,Z1103,Z1103⟩,⟨Z1808,(R (R Z5662 u36 36) u102 102),Z1808,Z1808⟩,⟨Z2855,Z6795,Z2855,Z2855⟩⟩,⟨⟨Z578,(R Z4212 u102 102),Z578,Z578⟩,⟨Z1228,Z5207,Z1228,Z1228⟩,⟨(R u57 Z2099 57),(R Z5751 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3047 121),Z7084,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3425,(R Z7591 u28 28),(R u1 Z42 1)⟩,⟨(R Z783 u48 48),(R Z4568 u106 106),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u84 Z1438 84),(R Z5376 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u112 Z2434 112),Z6026,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u7 Z315 7),Z3635,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z941 u20 20),(R (R Z4838 u36 36) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1652,Z5500,Z1652,Z1652⟩,⟨(R u52 (R (R Z2689 u20 20) u36 36) 52),(R Z6474 u104 104),(R u52 (R (R Z2689 u20 20) u36 36) 52),(R u52 (R (R Z2689 u20 20) u36 36) 52)⟩⟩,⟨⟨Z469,Z3866,Z469,Z469⟩,⟨Z1128,Z4985,Z1128,Z1128⟩,⟨Z1897,(R Z5693 u36 36),Z1897,Z1897⟩,⟨Z2875,Z6885,Z2875,Z2875⟩⟩,⟨⟨(R Z620 u29 29),Z4282,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5252 u36 36),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u108 Z2216 108),(R Z5776 u106 106),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u126 Z3206 126),Z7175,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3472,(R Z7696 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u112 Z803 112),Z4614,(R u112 Z803 112),(R u112 Z803 112)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5407,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u57 Z2512 57),Z6122,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z332 71),Z3694,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1007 84),(R Z4863 u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u65 Z1698 65),(R (R Z5598 u102 102) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2766 u125 125),(R Z6582 u104 104),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z503,(R Z4006 u102 102),Z503,Z503⟩,⟨(R u71 Z1167 71),(R Z5008 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1937,(R (R Z5709 u102 102) u106 106),Z1937,Z1937⟩,⟨(R u57 Z2939 57),Z6906,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z654,Z4347,Z654,Z654⟩,⟨Z1339,(R Z5273 u106 106),Z1339,Z1339⟩,⟨Z2241,Z5804,Z2241,Z2241⟩,⟨(R Z3260 u125 125),(R Z7248 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3328,(R Z7354 u28 28),(R u1 Z14 1)⟩,⟨(R u7 Z707 7),(R Z4484 u36 36),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1379,(R Z5316 u102 102),Z1379,Z1379⟩,⟨Z2339,Z5858,Z2339,Z2339⟩⟩,⟨⟨Z194,Z3545,Z194,Z194⟩,⟨Z869,Z4742,Z869,Z869⟩,⟨(R u93 Z1582 93),(R Z5458 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2608 u116 116),Z6250,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z387,Z3795,Z387,Z387⟩,⟨(R u93 Z1064 93),Z4903,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1765,Z5641,Z1765,Z1765⟩,⟨Z2838,Z6751,Z2838,Z2838⟩⟩,⟨⟨Z548,Z4097,Z548,Z548⟩,⟨(R u84 Z1213 84),Z5046,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2024 u104 104),(R Z5738 u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3019 57),Z7040,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3380,(R Z7452 u28 28),(R u65 Z30 65)⟩,⟨(R u71 Z746 71),(R Z4535 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1426,(R Z5361 u36 36),Z1426,Z1426⟩,⟨Z2418,Z5970,Z2418,Z2418⟩⟩,⟨⟨Z290,Z3610,Z290,Z290⟩,⟨(R u84 Z904 84),Z4794,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1614,Z5479,Z1614,Z1614⟩,⟨Z2658,Z6374,Z2658,Z2658⟩⟩,⟨⟨Z436,Z3835,Z436,Z436⟩,⟨Z1109,(R Z4954 u36 36),Z1109,Z1109⟩,⟨Z1816,(R (R Z5667 u36 36) u106 106),Z1816,Z1816⟩,⟨Z2859,Z6812,Z2859,Z2859⟩⟩,⟨⟨(R u108 Z582 108),Z4231,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u57 Z1244 57),Z5214,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),(R Z5756 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3057 121),Z7104,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3433,Z7612,(R u65 Z62 65)⟩,⟨(R u112 Z788 112),(R Z4578 u106 106),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u93 Z1479 93),(R Z5380 u106 106),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2439,Z6046,Z2439,Z2439⟩⟩,⟨⟨(R u71 Z319 71),Z3645,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z948 84),(R Z4844 u36 36),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1656,Z5507,Z1656,Z1656⟩,⟨(R (R Z2740 u54 54) u61 61),Z6506,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z480,Z3881,Z480,Z480⟩,⟨(R u7 Z1137 7),(R (R Z4992 u36 36) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1914,(R Z5697 u36 36),Z1914,Z1914⟩,⟨(R u52 Z2884 52),Z6889,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u93 Z628 93),Z4303,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5258 u102 102) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2221 108),(R Z5780 u106 106),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3231,(R Z7192 u28 28),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3491,(R Z7742 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z814 1),Z4628,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u126 Z1541 126),Z5412,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2538 121),Z6138,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3716,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1017 84),Z4870,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u65 Z1704 65),(R Z5603 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2771 u125 125),Z6650,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z518,Z4026,Z518,Z518⟩,⟨(R u71 Z1174 71),(R Z5012 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1981 7),(R (R Z5714 u102 102) u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6912 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u46 Z665 46),Z4366,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1358,Z5277,Z1358,Z1358⟩,⟨(R u108 Z2277 108),Z5814,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u126 Z3292 126),(R (R Z7252 u28 28) u104 104),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3339,Z7416,(R u1 Z18 1)⟩,⟨(R u7 Z716 7),(R Z4506 u36 36),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1387,Z5324,Z1387,Z1387⟩,⟨(R (R Z2346 u110 110) u125 125),Z5864,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3550,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z884,Z4748,Z884,Z884⟩,⟨Z1586,(R Z5462 u102 102),Z1586,Z1586⟩,⟨Z2613,Z6306,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z396 1),Z3803,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1077,Z4931,Z1077,Z1077⟩,⟨(R Z1790 u36 36),(R (R (R Z5653 u36 36) u102 102) u106 106),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2843,Z6755,Z2843,Z2843⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4114,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u84 Z1220 84),Z5052,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z5742 u102 102),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u57 Z3029 57),Z7046,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3386,(R Z7525 u28 28),(R u65 Z34 65)⟩,⟨Z758,(R Z4550 u102 102),Z758,Z758⟩,⟨Z1430,(R Z5365 u102 102),Z1430,Z1430⟩,⟨(R Z2426 u48 48),Z5986,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨(R Z297 u102 102),Z3614,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z908,(R Z4802 u102 102),Z908,Z908⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5484,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2662 u116 116),(R Z6410 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z452,Z3854,Z452,Z452⟩,⟨Z1118,Z4962,Z1118,Z1118⟩,⟨(R u108 Z1853 108),(R (R Z5671 u36 36) u106 106),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2864,(R Z6839 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u108 Z587 108),Z4254,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u121 Z1265 121),(R Z5236 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2143 46),(R Z5762 u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3069,(R Z7128 u28 28),Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3443,Z7622,(R u65 Z66 65)⟩,⟨Z795,(R Z4586 u106 106),Z795,Z795⟩,⟨(R u93 Z1487 93),Z5391,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2453,(R Z6062 u28 28),Z2453,Z2453⟩⟩,⟨⟨(R u71 Z324 71),Z3661,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z961,(R (R Z4849 u102 102) u106 106),Z961,Z961⟩,⟨(R u1 Z1663 1),(R Z5589 u36 36),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2746,Z6530,Z2746,Z2746⟩⟩,⟨⟨(R Z489 u106 106),Z3885,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u7 Z1145 7),(R Z4999 u36 36),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1922 u102 102),(R Z5701 u36 36),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6893,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4322 u36 36),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1317,(R Z5263 u102 102),Z1317,Z1317⟩,⟨(R u108 Z2225 108),(R Z5784 u106 106),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3237 u61 61),Z7203,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3503,(R (R Z7754 u28 28) u104 104),(R Z162 u20 20)⟩,⟨(R u1 Z827 1),Z4646,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u126 Z1546 126),(R Z5433 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2547 121),Z6166,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3750,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4881,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1730,(R Z5612 u106 106),Z1730,Z1730⟩,⟨(R u126 Z2809 126),Z6717,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z526,Z4046,Z526,Z526⟩,⟨Z1184,(R Z5017 u106 106),Z1184,Z1184⟩,⟨(R u7 Z1990 7),(R Z5719 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),(R Z6961 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z680,(R Z4430 u106 106),Z680,Z680⟩,⟨(R Z1364 u28 28),Z5289,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u112 (R u108 Z2287 108) 112),Z5825,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨(R u126 (R u112 Z3302 112) 126),Z7266,(R u126 (R u112 Z3302 112) 126),(R u126 (R u112 Z3302 112) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3317,Z7294,(R u1 Z4 1)⟩,⟨Z692,(R (R Z4471 u36 36) u102 102),Z692,Z692⟩,⟨Z1370,Z5305,Z1370,Z1370⟩,⟨(R u46 Z2304 46),Z5832,(R u46 Z2304 46),(R u46 Z2304 46)⟩⟩,⟨⟨(R u84 Z181 84),Z3521,Z7822,(R u84 Z181 84)⟩,⟨(R u65 Z849 65),Z4706,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1562,(R Z5449 u36 36),Z1562,Z1562⟩,⟨Z2560,Z6190,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z361 71),Z3763,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1049 u29 29),Z4893,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1741,Z5624,Z1741,Z1741⟩,⟨Z2826,Z6733,Z2826,Z2826⟩⟩,⟨⟨Z540,(R Z4078 u102 102),Z540,Z540⟩,⟨(R Z1203 u20 20),Z5026,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1997 7),(R Z5724 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R Z6982 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3355,(R Z7439 u104 104),(R u65 Z23 65)⟩,⟨(R u7 Z725 7),(R Z4518 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1392,Z5347,Z1392,Z1392⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5870,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩⟩,⟨⟨Z247,Z3566,Z247,Z247⟩,⟨(R u84 Z892 84),Z4778,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u93 Z1592 93),(R Z5468 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2625,(R Z6330 u104 104),Z2625,Z2625⟩⟩,⟨⟨(R u65 Z421 65),Z3821,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4942 u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1799,(R (R Z5659 u36 36) u102 102),Z1799,Z1799⟩,⟨Z2852,Z6782,Z2852,Z2852⟩⟩,⟨⟨Z575,(R Z4209 u102 102),Z575,Z575⟩,⟨(R u84 Z1225 84),(R Z5198 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2091 57),(R Z5747 u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3034 57),(R Z7072 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,(R Z7588 u28 28),(R u1 Z39 1)⟩,⟨(R Z780 u48 48),(R Z4565 u106 106),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u84 Z1435 84),(R Z5371 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u112 Z2431 112),Z6006,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u7 Z309 7),Z3620,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z935,Z4832,Z935,Z935⟩,⟨Z1642,Z5496,Z1642,Z1642⟩,⟨(R u52 Z2668 52),Z6438,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z459,Z3862,Z459,Z459⟩,⟨Z1125,(R Z4980 u102 102),Z1125,Z1125⟩,⟨Z1893,(R Z5682 u36 36),Z1893,Z1893⟩,⟨Z2872,(R Z6847 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u108 Z592 108),(R Z4274 u106 106),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u121 Z1276 121),(R (R Z5248 u36 36) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2210 u44 44),(R Z5767 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3201 126),(R Z7134 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3469,(R Z7651 u28 28),(R u65 Z71 65)⟩,⟨(R u112 Z800 112),Z4599,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5403,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u112 (R (R Z2504 u104 104) u110 110) 112),Z6110,(R u112 (R (R Z2504 u104 104) u110 110) 112),(R u112 (R (R Z2504 u104 104) u110 110) 112)⟩⟩,⟨⟨(R u71 Z329 71),Z3690,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1001 84),(R Z4857 u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1692 65),(R Z5595 u36 36),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2758,(R (R Z6550 u28 28) u104 104),Z2758,Z2758⟩⟩,⟨⟨Z497,Z3986,Z497,Z497⟩,⟨(R u71 Z1161 71),(R Z5004 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u46 Z1929 46),(R Z5706 u36 36),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R Z2928 u104 104),Z6900,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z647,Z4334,Z647,Z647⟩,⟨Z1336,(R Z5269 u106 106),Z1336,Z1336⟩,⟨Z2233,Z5791,Z2233,Z2233⟩,⟨Z3257,(R Z7222 u104 104),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3323,(R Z7322 u28 28),(R u1 Z11 1)⟩,⟨(R Z703 u110 110),(R Z4477 u36 36),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1376,Z5311,Z1376,Z1376⟩,⟨Z2332,Z5854,Z2332,Z2332⟩⟩,⟨⟨(R u84 Z186 84),Z3530,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u65 Z856 65),(R Z4739 u36 36),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1579 u29 29),(R (R Z5454 u102 102) u106 106),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2596,(R Z6214 u104 104),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z366 71),Z3783,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u93 Z1058 93),Z4899,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z1761 u102 102),Z5638,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2832,Z6741,Z2832,Z2832⟩⟩,⟨⟨Z545,(R Z4083 u106 106),Z545,Z545⟩,⟨(R u84 Z1209 84),Z5043,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2021 71),(R Z5729 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6996 u28 28) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3373,(R Z7447 u28 28),(R u65 Z27 65)⟩,⟨(R u71 Z740 71),(R Z4524 u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1423,(R Z5357 u36 36),Z1423,Z1423⟩,⟨Z2412,Z5958,Z2412,Z2412⟩⟩,⟨⟨Z270,Z3574,Z270,Z270⟩,⟨(R u84 Z901 84),(R Z4788 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1598,(R Z5472 u106 106),Z1598,Z1598⟩,⟨Z2655,Z6358,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z428 65),Z3829,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1105,Z4950,Z1105,Z1105⟩,⟨Z1813,(R (R Z5663 u36 36) u106 106),Z1813,Z1813⟩,⟨Z2856,(R Z6808 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u108 Z579 108),(R Z4215 u106 106),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1232,(R Z5210 u36 36),Z1232,Z1232⟩,⟨(R u121 Z2121 121),(R Z5752 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3048 121),(R Z7085 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3427,(R (R Z7592 u28 28) u104 104),(R u1 Z43 1)⟩,⟨(R Z784 u48 48),(R Z4570 u106 106),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨(R u84 Z1440 84),(R Z5377 u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u112 Z2435 112),Z6030,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u7 Z316 7),Z3641,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z942 u20 20),(R (R Z4839 u36 36) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1653,Z5501,Z1653,Z1653⟩,⟨(R u52 (R (R Z2691 u20 20) u36 36) 52),(R Z6494 u28 28),(R u52 (R (R Z2691 u20 20) u36 36) 52),(R u52 (R (R Z2691 u20 20) u36 36) 52)⟩⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,⟨Z1129,Z4988,Z1129,Z1129⟩,⟨Z1908,(R Z5694 u36 36),Z1908,Z1908⟩,⟨Z2876,Z6886,Z2876,Z2876⟩⟩,⟨⟨Z621,Z4283,Z621,Z621⟩,⟨Z1288,(R Z5255 u36 36),Z1288,Z1288⟩,⟨(R u108 Z2217 108),(R Z5777 u106 106),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u126 Z3208 126),(R Z7178 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3475,(R Z7734 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u112 Z804 112),Z4618,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5409,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u57 Z2518 57),Z6126,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z333 71),Z3696,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1008 84),(R Z4865 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u65 Z1700 65),(R Z5599 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2767 u125 125),Z6602,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z512,(R Z4010 u106 106),Z512,Z512⟩,⟨(R u71 Z1169 71),(R Z5009 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u46 Z1939 46),(R (R Z5711 u102 102) u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z2941 57),(R Z6907 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u46 Z656 46),Z4350,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1340,(R Z5274 u106 106),Z1340,Z1340⟩,⟨(R u112 (R u108 Z2273 108) 112),Z5806,(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨(R Z3261 u125 125),(R Z7249 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3333,Z7398,(R u1 Z15 1)⟩,⟨(R u7 Z710 7),(R Z4490 u36 36),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1384,(R Z5317 u106 106),Z1384,Z1384⟩,⟨(R (R Z2342 u110 110) u125 125),Z5860,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3546,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z873,Z4745,Z873,Z873⟩,⟨(R u93 Z1583 93),(R Z5459 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2610 u116 116),(R Z6254 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3799,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1067 93),(R Z4925 u36 36),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1779,Z5642,Z1779,Z1779⟩,⟨Z2839,Z6752,Z2839,Z2839⟩⟩,⟨⟨Z551,Z4099,Z551,Z551⟩,⟨(R u84 Z1215 84),Z5047,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z5739 u102 102),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u57 Z3020 57),Z7042,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3382,(R Z7482 u104 104),(R u65 Z31 65)⟩,⟨(R u71 Z748 71),(R Z4539 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1427,(R Z5362 u36 36),Z1427,Z1427⟩,⟨Z2420,Z5974,Z2420,Z2420⟩⟩,⟨⟨Z294,Z3611,Z294,Z294⟩,⟨(R u84 Z905 84),Z4796,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5480,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2659,(R Z6382 u104 104),Z2659,Z2659⟩⟩,⟨⟨Z440,Z3837,Z440,Z440⟩,⟨Z1112,(R Z4955 u102 102),Z1112,Z1112⟩,⟨Z1817,(R (R Z5668 u36 36) u106 106),Z1817,Z1817⟩,⟨Z2860,(R Z6813 u104 104),Z2860,Z2860⟩⟩,⟨⟨Z583,Z4239,Z583,Z583⟩,⟨(R u57 Z1245 57),Z5219,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2128 121),(R Z5758 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3058 121),Z7107,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3437,(R Z7613 u104 104),(R u65 Z63 65)⟩,⟨Z790,(R Z4579 u106 106),Z790,Z790⟩,⟨(R u93 Z1481 93),(R Z5381 u106 106),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2440,Z6050,Z2440,Z2440⟩⟩,⟨⟨(R u71 Z320 71),Z3647,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z950 84),(R Z4846 u36 36),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1657,Z5508,Z1657,Z1657⟩,⟨(R (R Z2741 u54 54) u61 61),Z6510,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z483,Z3882,Z483,Z483⟩,⟨(R u7 Z1139 7),(R Z4994 u36 36),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1919 u102 102),(R Z5698 u36 36),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u52 Z2885 52),Z6890,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z629,Z4306,Z629,Z629⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5259 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2222 108),(R Z5781 u106 106),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7195,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3498,(R (R Z7743 u28 28) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z817 1),Z4630,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u126 Z1542 126),Z5415,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2541 121),Z6142,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3718,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4873,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1706,(R Z5606 u102 102),Z1706,Z1706⟩,⟨(R u126 Z2800 126),(R Z6654 u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z519,Z4030,Z519,Z519⟩,⟨(R u71 Z1175 71),(R Z5013 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1984 7),(R (R Z5715 u102 102) u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),(R Z6922 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4423 u36 36),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1361,Z5283,Z1361,Z1361⟩,⟨(R u108 Z2278 108),Z5815,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u126 (R u112 Z3293 112) 126),(R Z7254 u28 28),(R u126 (R u112 Z3293 112) 126),(R u126 (R u112 Z3293 112) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3341,Z7417,(R u65 Z19 65)⟩,⟨(R u7 Z719 7),(R Z4510 u36 36),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1388,Z5325,Z1388,Z1388⟩,⟨(R Z2347 u125 125),Z5866,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3551,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z885 u20 20),Z4749,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1588,(R Z5463 u102 102),Z1588,Z1588⟩,⟨(R u52 Z2617 52),(R Z6310 u28 28),(R u52 Z2617 52),(R u52 Z2617 52)⟩⟩,⟨⟨(R u1 Z398 1),Z3805,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1079,Z4933,Z1079,Z1079⟩,⟨Z1791,(R (R Z5654 u36 36) u102 102),Z1791,Z1791⟩,⟨Z2848,Z6757,Z2848,Z2848⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4118,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u84 Z1221 84),Z5054,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2056 u36 36) u48 48),(R Z5743 u102 102),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u57 Z3030 57),(R Z7048 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨Z35,Z3388,(R (R Z7526 u28 28) u104 104),Z35⟩,⟨Z764,(R Z4554 u106 106),Z764,Z764⟩,⟨(R u84 Z1431 84),(R Z5367 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2427,(R Z5990 u28 28),Z2427,Z2427⟩⟩,⟨⟨(R Z298 u102 102),Z3615,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z909,Z4807,Z909,Z909⟩,⟨Z1633,Z5485,Z1633,Z1633⟩,⟨(R Z2663 u116 116),Z6414,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z453,Z3858,Z453,Z453⟩,⟨Z1119,Z4963,Z1119,Z1119⟩,⟨(R u108 Z1859 108),(R Z5674 u36 36),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2865,(R Z6841 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u108 Z588 108),(R Z4266 u36 36),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5237 u106 106),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u46 Z2154 46),(R Z5763 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3071,(R Z7129 u28 28),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3445,(R Z7624 u104 104),(R u65 Z67 65)⟩,⟨Z796,(R Z4587 u106 106),Z796,Z796⟩,⟨(R u93 Z1490 93),Z5392,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u112 (R u108 Z2486 108) 112),Z6066,(R u112 (R u108 Z2486 108) 112),(R u112 (R u108 Z2486 108) 112)⟩⟩,⟨⟨(R u71 Z325 71),Z3663,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z969,(R Z4851 u102 102),Z969,Z969⟩,⟨(R u1 Z1666 1),(R Z5590 u36 36),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2748,(R Z6534 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R Z490 u106 106),Z3886,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u7 Z1146 7),(R Z5000 u36 36),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1923,(R Z5702 u36 36),Z1923,Z1923⟩,⟨Z2908,Z6894,Z2908,Z2908⟩⟩,⟨⟨(R u93 Z637 93),(R Z4326 u102 102),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1322,(R Z5264 u102 102),Z1322,Z1322⟩,⟨Z2226,(R Z5786 u106 106),Z2226,Z2226⟩,⟨Z3246,Z7204,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3505,(R Z7756 u28 28),(R Z163 u36 36)⟩,⟨(R u65 Z840 65),Z4679,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1553,(R (R Z5443 u36 36) u102 102),Z1553,Z1553⟩,⟨(R u121 Z2548 121),Z6170,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3753,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4889,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1734 u36 36),(R Z5613 u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z2813 126),Z6718,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z529,Z4058,Z529,Z529⟩,⟨Z1191,(R Z5018 u106 106),Z1191,Z1191⟩,⟨(R u7 Z1992 7),(R Z5720 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),Z6964,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z681,(R Z4431 u106 106),Z681,Z681⟩,⟨(R Z1365 u28 28),Z5290,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R Z2292 u106 106) 108),Z5826,(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨(R u126 Z3303 126),(R Z7267 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3318,(R Z7297 u28 28),(R u1 Z5 1)⟩,⟨(R Z700 u110 110),(R (R Z4474 u36 36) u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1372,Z5307,Z1372,Z1372⟩,⟨Z2306,Z5833,Z2306,Z2306⟩⟩,⟨⟨(R u84 Z183 84),Z3522,(R Z7824 u104 104),(R u84 Z183 84)⟩,⟨(R u65 Z851 65),Z4711,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1563,(R Z5450 u36 36),Z1563,Z1563⟩,⟨(R u52 Z2564 52),(R Z6194 u28 28),(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨(R u71 Z362 71),Z3776,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u93 Z1051 93),Z4895,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1754,Z5626,Z1754,Z1754⟩,⟨Z2827,Z6735,Z2827,Z2827⟩⟩,⟨⟨Z541,(R Z4079 u102 102),Z541,Z541⟩,⟨(R Z1205 u20 20),Z5028,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2016 71),(R Z5726 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),(R Z6992 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3357,Z7443,(R u65 Z24 65)⟩,⟨(R u71 Z733 71),(R Z4521 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1393,(R (R Z5352 u36 36) u102 102),Z1393,Z1393⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5871,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩⟩,⟨⟨Z267,Z3568,Z267,Z267⟩,⟨(R u84 Z894 84),Z4781,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u93 Z1594 93),(R Z5469 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2632,Z6346,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z422 65),Z3823,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4946,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1803,(R (R Z5660 u36 36) u102 102),Z1803,Z1803⟩,⟨Z2853,(R Z6783 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u108 Z576 108),(R Z4210 u102 102),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u84 Z1226 84),Z5200,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2095 57),(R Z5748 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3045 121),Z7075,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3422,(R Z7589 u28 28),(R u1 Z40 1)⟩,⟨(R Z781 u48 48),(R Z4566 u106 106),(R Z781 u48 48),(R Z781 u48 48)⟩,⟨Z1436,(R Z5372 u102 102),Z1436,Z1436⟩,⟨(R u112 Z2432 112),(R Z6010 u104 104),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u7 Z310 7),Z3632,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z938 u20 20),Z4835,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1646,Z5497,Z1646,Z1646⟩,⟨(R u52 Z2671 52),Z6446,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z462,Z3863,Z462,Z462⟩,⟨Z1126,(R Z4981 u106 106),Z1126,Z1126⟩,⟨Z1894,(R Z5684 u36 36),Z1894,Z1894⟩,⟨Z2873,(R Z6864 u104 104),Z2873,Z2873⟩⟩,⟨⟨Z593,(R Z4275 u106 106),Z593,Z593⟩,⟨(R u121 Z1277 121),(R Z5249 u36 36),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2212 u44 44),(R Z5774 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3203 126),(R Z7136 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨Z88,Z3470,(R Z7691 u28 28),Z88⟩,⟨Z801,Z4602,Z801,Z801⟩,⟨(R (R u93 Z1499 93) u125 125),Z5405,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2507,Z6114,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z330 71),Z3691,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1002 84),(R Z4860 u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u65 Z1694 65),(R Z5596 u36 36),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2761,(R Z6558 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z499,Z3990,Z499,Z499⟩,⟨(R u71 Z1163 71),(R Z5006 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1931,(R Z5707 u36 36),Z1931,Z1931⟩,⟨(R (R Z2929 u104 104) u116 116),Z6903,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z652,Z4338,Z652,Z652⟩,⟨Z1337,(R Z5271 u106 106),Z1337,Z1337⟩,⟨Z2234,Z5794,Z2234,Z2234⟩,⟨(R Z3258 u125 125),Z7227,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3326,Z7325,(R u1 Z12 1)⟩,⟨(R Z704 u110 110),(R Z4478 u36 36),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1377,Z5312,Z1377,Z1377⟩,⟨Z2334,Z5855,Z2334,Z2334⟩⟩,⟨⟨(R u84 Z187 84),Z3531,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z859,(R Z4740 u102 102),Z859,Z859⟩,⟨(R u93 Z1580 93),(R Z5455 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2605,Z6230,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z368 71),Z3793,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u93 Z1060 93),Z4901,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5639,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2834,(R Z6743 u104 104),Z2834,Z2834⟩⟩,⟨⟨Z546,(R Z4084 u106 106),Z546,Z546⟩,⟨Z1210,Z5044,Z1210,Z1210⟩,⟨(R u71 Z2022 71),(R Z5730 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6998 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3375,(R (R Z7448 u28 28) u104 104),(R u65 Z28 65)⟩,⟨(R u71 Z742 71),(R Z4529 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1424,(R Z5358 u36 36),Z1424,Z1424⟩,⟨Z2413,Z5962,Z2413,Z2413⟩⟩,⟨⟨Z271,Z3575,Z271,Z271⟩,⟨(R u84 Z902 84),(R Z4789 u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1604,Z5476,Z1604,Z1604⟩,⟨Z2656,(R Z6362 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z430 65),Z3830,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1106,Z4951,Z1106,Z1106⟩,⟨Z1814,(R (R Z5664 u36 36) u106 106),Z1814,Z1814⟩,⟨Z2857,Z6810,Z2857,Z2857⟩⟩,⟨⟨Z580,Z4218,Z580,Z580⟩,⟨Z1235,(R Z5211 u102 102),Z1235,Z1235⟩,⟨(R u121 Z2123 121),(R Z5753 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3055 121),(R Z7097 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3428,(R Z7594 u28 28),(R u1 Z44 1)⟩,⟨Z785,(R Z4571 u106 106),Z785,Z785⟩,⟨Z1443,(R Z5378 u106 106),Z1443,Z1443⟩,⟨(R u112 Z2437 112),Z6034,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u7 Z317 7),Z3642,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z943,(R Z4841 u36 36),Z943,Z943⟩,⟨Z1654,Z5504,Z1654,Z1654⟩,⟨Z2719,Z6498,Z2719,Z2719⟩⟩,⟨⟨Z477,Z3875,Z477,Z477⟩,⟨(R u7 Z1132 7),Z4990,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1909,(R Z5695 u36 36),Z1909,Z1909⟩,⟨Z2877,Z6887,Z2877,Z2877⟩⟩,⟨⟨(R Z625 u29 29),Z4289,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1296,(R Z5256 u36 36),Z1296,Z1296⟩,⟨(R u108 Z2219 108),(R Z5778 u106 106),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7189,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3488,(R Z7735 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z805,Z4619,Z805,Z805⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5410,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u57 Z2524 57),(R Z6130 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z334,Z3708,Z334,Z334⟩,⟨(R u84 Z1010 84),(R Z4866 u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u65 Z1701 65),(R Z5600 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2769 u125 125),(R Z6634 u104 104),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z514,Z4014,Z514,Z514⟩,⟨(R u71 Z1171 71),(R Z5010 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u46 Z1942 46),(R (R Z5712 u102 102) u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z2946 57),Z6909,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z657,Z4358,Z657,Z657⟩,⟨Z1341,(R Z5275 u106 106),Z1341,Z1341⟩,⟨(R u112 (R u108 Z2274 108) 112),Z5808,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R Z3263 u125 125),(R Z7250 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3335,Z7412,(R u1 Z16 1)⟩,⟨(R u7 Z713 7),(R Z4494 u36 36),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1385,Z5319,Z1385,Z1385⟩,⟨(R (R Z2344 u110 110) u125 125),Z5861,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3547,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z881,Z4746,Z881,Z881⟩,⟨Z1584,(R Z5460 u102 102),Z1584,Z1584⟩,⟨Z2611,Z6294,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z392 1),Z3800,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1072,(R Z4926 u102 102),Z1072,Z1072⟩,⟨(R Z1787 u36 36),Z5645,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2840,Z6753,Z2840,Z2840⟩⟩,⟨⟨Z557,Z4107,Z557,Z557⟩,⟨Z1217,Z5048,Z1217,Z1217⟩,⟨(R Z2053 u36 36),(R Z5740 u102 102),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3021 57),(R Z7043 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3384,(R Z7491 u28 28),(R u65 Z32 65)⟩,⟨(R u71 Z749 71),(R Z4546 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u84 Z1428 84),(R (R Z5363 u102 102) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2423 u48 48),Z5978,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R Z295 u102 102),Z3612,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u84 Z906 84),Z4797,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5482,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2660 u116 116),Z6398,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z443,Z3840,Z443,Z443⟩,⟨Z1114,(R Z4956 u106 106),Z1114,Z1114⟩,⟨(R u108 Z1846 108),(R (R Z5669 u36 36) u106 106),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2862,Z6815,Z2862,Z2862⟩⟩,⟨⟨Z584,Z4246,Z584,Z584⟩,⟨(R u57 Z1250 57),Z5220,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2131 u106 106),(R Z5759 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3059 121),(R Z7108 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3439,Z7615,(R u65 Z64 65)⟩,⟨(R u112 Z791 112),(R Z4582 u106 106),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u93 Z1484 93),Z5387,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2443,Z6054,Z2443,Z2443⟩⟩,⟨⟨(R u71 Z321 71),Z3649,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z952 84),(R Z4847 u36 36),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1658,(R (R Z5587 u36 36) u102 102),Z1658,Z1658⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6514 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z487,Z3883,Z487,Z487⟩,⟨(R u7 Z1141 7),(R Z4996 u36 36),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1920 u102 102),(R Z5699 u36 36),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2888,(R Z6891 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u93 Z631 93),Z4308,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5260 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2223 108),(R Z5782 u106 106),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7199,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3500,(R (R Z7749 u28 28) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z823 1),Z4640,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u126 Z1544 126),Z5416,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2542 121),(R Z6150 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3722,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4877,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1712,(R Z5609 u106 106),Z1712,Z1712⟩,⟨(R u126 Z2803 126),(R Z6686 u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z522,Z4038,Z522,Z522⟩,⟨Z1177,(R Z5015 u106 106),Z1177,Z1177⟩,⟨(R u7 Z1986 7),(R (R Z5716 u102 102) u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),(R Z6936 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4426 u102 102),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1362 u28 28),Z5286,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u112 (R u108 Z2285 108) 112),Z5816,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨(R u126 Z3294 126),(R Z7256 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,(R Z7418 u104 104),(R u65 Z20 65)⟩,⟨(R u7 Z720 7),(R (R Z4514 u102 102) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1389,(R Z5340 u36 36),Z1389,Z1389⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5867,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3555,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z887 u20 20),Z4750,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1589,(R Z5464 u106 106),Z1589,Z1589⟩,⟨(R u52 Z2619 52),Z6318,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u1 Z401 1),Z3806,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1082,Z4935,Z1082,Z1082⟩,⟨Z1792,(R (R Z5655 u36 36) u102 102),Z1792,Z1792⟩,⟨Z2849,(R Z6759 u104 104),Z2849,Z2849⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4191,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1222,Z5056,Z1222,Z1222⟩,⟨Z2083,(R Z5744 u102 102),Z2083,Z2083⟩,⟨(R u57 Z3031 57),(R Z7058 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3390,(R Z7530 u28 28),(R u1 Z36 1)⟩,⟨Z770,(R Z4558 u106 106),Z770,Z770⟩,⟨Z1432,(R Z5368 u102 102),Z1432,Z1432⟩,⟨(R u112 Z2428 112),Z5994,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u7 Z304 7),Z3616,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z910,Z4808,Z910,Z910⟩,⟨Z1637,Z5486,Z1637,Z1637⟩,⟨(R Z2664 u116 116),Z6418,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z454,Z3859,Z454,Z454⟩,⟨Z1121,Z4964,Z1121,Z1121⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5675 u36 36),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2866,(R Z6842 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z589,(R Z4270 u102 102),Z589,Z589⟩,⟨(R u121 Z1270 121),Z5244,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5764 u106 106),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7130 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3446,(R Z7633 u28 28),(R u65 Z68 65)⟩,⟨(R u112 Z797 112),(R Z4588 u106 106),(R u112 Z797 112),(R u112 Z797 112)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5393,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u112 (R u108 Z2487 108) 112),Z6074,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩⟩,⟨⟨(R u71 Z326 71),Z3665,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z997 84),(R Z4853 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u1 Z1672 1),(R Z5592 u36 36),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2749,(R Z6538 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R Z491 u106 106),Z3915,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u7 Z1148 7),(R Z5001 u36 36),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1925,(R Z5703 u36 36),Z1925,Z1925⟩,⟨Z2913,Z6895,Z2913,Z2913⟩⟩,⟨⟨Z638,(R Z4327 u102 102),Z638,Z638⟩,⟨Z1325,(R Z5265 u102 102),Z1325,Z1325⟩,⟨Z2228,(R Z5787 u106 106),Z2228,Z2228⟩,⟨Z3254,Z7208,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3506,(R Z7758 u28 28),(R (R Z164 u20 20) u36 36)⟩,⟨(R u65 Z843 65),Z4682,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1558,(R (R Z5444 u36 36) u106 106),Z1558,Z1558⟩,⟨(R u121 Z2550 121),Z6174,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3754,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1023,Z4890,Z1023,Z1023⟩,⟨(R Z1735 u36 36),(R Z5614 u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u126 Z2816 126),Z6719,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z531,Z4062,Z531,Z531⟩,⟨Z1196,(R Z5019 u106 106),Z1196,Z1196⟩,⟨(R u7 Z1993 7),(R Z5721 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z6968,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z683,Z4434,Z683,Z683⟩,⟨(R Z1366 u28 28),Z5291,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2295,Z5827,Z2295,Z2295⟩,⟨(R u126 (R u112 Z3304 112) 126),(R Z7273 u104 104),(R u126 (R u112 Z3304 112) 126),(R u126 (R u112 Z3304 112) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3319,Z7304,(R u1 Z6 1)⟩,⟨(R Z701 u110 110),(R (R Z4475 u36 36) u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1373,Z5308,Z1373,Z1373⟩,⟨Z2310,Z5835,Z2310,Z2310⟩⟩,⟨⟨(R u84 Z184 84),Z3524,(R Z7826 u104 104),(R u84 Z184 84)⟩,⟨(R u65 Z853 65),Z4721,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1574 u29 29),(R Z5451 u36 36),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u52 Z2576 52),Z6202,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u71 Z363 71),Z3778,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1054 93),Z4897,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5627,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2829,Z6737,Z2829,Z2829⟩⟩,⟨⟨Z543,(R Z4080 u102 102),Z543,Z543⟩,⟨(R Z1207 u20 20),Z5034,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2018 71),(R Z5727 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6993 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3359,(R Z7444 u28 28),(R u65 Z25 65)⟩,⟨(R u71 Z736 71),(R Z4522 u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1421,(R (R Z5353 u36 36) u106 106),Z1421,Z1421⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5872,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩⟩,⟨⟨Z268,Z3570,Z268,Z268⟩,⟨Z897,Z4782,Z897,Z897⟩,⟨(R u93 Z1595 93),(R Z5470 u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2651,Z6350,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z424 65),Z3824,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4947,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1805,(R (R Z5661 u36 36) u102 102),Z1805,Z1805⟩,⟨Z2854,Z6794,Z2854,Z2854⟩⟩,⟨⟨Z577,(R Z4211 u102 102),Z577,Z577⟩,⟨(R u84 Z1227 84),Z5206,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2097 57),(R Z5750 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3046 121),Z7083,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3424,(R Z7590 u28 28),(R u1 Z41 1)⟩,⟨(R Z782 u48 48),(R Z4567 u106 106),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u84 Z1437 84),(R Z5374 u106 106),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u112 Z2433 112),Z6018,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u7 Z314 7),Z3633,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z940 u20 20),Z4837,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1649,Z5498,Z1649,Z1649⟩,⟨(R u52 Z2677 52),Z6450,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z467,Z3864,Z467,Z467⟩,⟨Z1127,Z4982,Z1127,Z1127⟩,⟨Z1895,(R Z5685 u36 36),Z1895,Z1895⟩,⟨Z2874,Z6884,Z2874,Z2874⟩⟩,⟨⟨Z599,Z4278,Z599,Z599⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5250 u36 36),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2213 u44 44),(R Z5775 u106 106),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3204 126),(R Z7158 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3471,(R (R Z7692 u28 28) u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u112 Z802 112),Z4610,(R u112 Z802 112),(R u112 Z802 112)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5406,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u57 Z2509 57),Z6118,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z331 71),Z3692,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1004 84),(R Z4862 u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u65 Z1695 65),(R Z5597 u36 36),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2764,(R Z6566 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z500,(R Z4002 u36 36),Z500,Z500⟩,⟨(R u71 Z1165 71),(R Z5007 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 Z1935 46),(R (R Z5708 u102 102) u106 106),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R Z2930 u104 104) u116 116),Z6905,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z653,Z4339,Z653,Z653⟩,⟨Z1338,(R Z5272 u106 106),Z1338,Z1338⟩,⟨Z2235,Z5802,Z2235,Z2235⟩,⟨(R Z3259 u125 125),(R Z7228 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3327,Z7329,(R u1 Z13 1)⟩,⟨Z705,(R Z4482 u36 36),Z705,Z705⟩,⟨Z1378,(R Z5315 u36 36),Z1378,Z1378⟩,⟨Z2336,Z5856,Z2336,Z2336⟩⟩,⟨⟨Z189,Z3534,Z189,Z189⟩,⟨Z864,(R Z4741 u106 106),Z864,Z864⟩,⟨(R u93 Z1581 93),(R Z5456 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2607 u116 116),Z6234,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R Z386 u104 104),Z3794,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1062,Z4902,Z1062,Z1062⟩,⟨(R (R Z1764 u102 102) u106 106),Z5640,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2836,Z6749,Z2836,Z2836⟩⟩,⟨⟨Z547,Z4086,Z547,Z547⟩,⟨Z1212,Z5045,Z1212,Z1212⟩,⟨(R u71 Z2023 71),(R Z5731 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,(R Z7000 u28 28),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3376,(R Z7450 u28 28),(R u65 Z29 65)⟩,⟨(R u71 Z745 71),(R Z4531 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u84 Z1425 84),(R Z5360 u36 36),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2415,Z5966,Z2415,Z2415⟩⟩,⟨⟨Z287,Z3579,Z287,Z287⟩,⟨(R u84 Z903 84),Z4793,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1606,Z5478,Z1606,Z1606⟩,⟨Z2657,Z6366,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z431 65),Z3833,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1108,Z4953,Z1108,Z1108⟩,⟨Z1815,(R (R Z5666 u36 36) u106 106),Z1815,Z1815⟩,⟨Z2858,Z6811,Z2858,Z2858⟩⟩,⟨⟨(R u108 Z581 108),Z4230,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u57 Z1239 57),(R Z5212 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),(R Z5755 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3056 121),Z7100,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3430,(R Z7596 u28 28),(R u1 Z45 1)⟩,⟨Z787,(R Z4577 u106 106),Z787,Z787⟩,⟨(R u93 Z1475 93),(R Z5379 u106 106),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2438,Z6042,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z318 71),Z3644,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z947 84),(R Z4843 u36 36),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1655,Z5506,Z1655,Z1655⟩,⟨Z2735,Z6502,Z2735,Z2735⟩⟩,⟨⟨Z478,Z3880,Z478,Z478⟩,⟨(R u7 Z1135 7),(R (R Z4991 u36 36) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1911,(R Z5696 u36 36),Z1911,Z1911⟩,⟨Z2878,Z6888,Z2878,Z2878⟩⟩,⟨⟨Z626,Z4291,Z626,Z626⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5257 u36 36),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2220 108),(R Z5779 u106 106),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3211,Z7191,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3489,(R (R Z7736 u28 28) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z811,Z4627,Z811,Z811⟩,⟨(R u126 Z1539 126),Z5411,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2535 121),Z6134,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3713,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1013 84),(R Z4867 u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u65 Z1703 65),(R Z5602 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2770 u125 125),Z6642,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z515,Z4025,Z515,Z515⟩,⟨(R u71 Z1172 71),(R Z5011 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,(R (R Z5713 u102 102) u106 106),Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z6911,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z663,Z4359,Z663,Z663⟩,⟨Z1355,(R Z5276 u106 106),Z1355,Z1355⟩,⟨(R u112 (R u108 Z2275 108) 112),Z5810,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R u126 Z3291 126),(R Z7251 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3337,(R Z7413 u28 28),(R u1 Z17 1)⟩,⟨(R u7 Z714 7),(R Z4502 u36 36),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1386,Z5321,Z1386,Z1386⟩,⟨(R (R Z2345 u110 110) u125 125),Z5862,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3548,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z882,Z4747,Z882,Z882⟩,⟨Z1585,(R Z5461 u102 102),Z1585,Z1585⟩,⟨(R Z2612 u116 116),Z6298,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u1 Z395 1),Z3801,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1076,(R Z4927 u106 106),Z1076,Z1076⟩,⟨(R Z1788 u36 36),Z5650,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2842,(R Z6754 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4110,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1219 84),Z5049,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2054 u48 48),(R Z5741 u102 102),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 Z3022 57),Z7045,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3385,(R Z7502 u28 28),(R u65 Z33 65)⟩,⟨(R u71 Z751 71),(R Z4547 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u84 Z1429 84),(R Z5364 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2425 u48 48),Z5982,(R Z2425 u48 48),(R Z2425 u48 48)⟩⟩,⟨⟨(R Z296 u102 102),Z3613,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z907,Z4798,Z907,Z907⟩,⟨(R (R Z1631 u28 28) u64 64),Z5483,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2661 u116 116),Z6406,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z446,Z3841,Z446,Z446⟩,⟨Z1115,Z4960,Z1115,Z1115⟩,⟨Z1848,(R (R Z5670 u36 36) u106 106),Z1848,Z1848⟩,⟨Z2863,Z6818,Z2863,Z2863⟩⟩,⟨⟨(R u108 Z585 108),Z4251,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1256 u29 29),Z5221,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R u46 Z2141 46),(R Z5760 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z3060 121),(R Z7118 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3441,Z7620,(R u65 Z65 65)⟩,⟨(R u112 Z794 112),(R Z4583 u106 106),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u93 Z1485 93),Z5388,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2446,Z6058,Z2446,Z2446⟩⟩,⟨⟨(R u71 Z322 71),Z3651,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z958,(R Z4848 u36 36),Z958,Z958⟩,⟨Z1659,(R (R Z5588 u36 36) u106 106),Z1659,Z1659⟩,⟨(R (R Z2744 u54 54) u61 61),Z6522,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z488 u106 106),Z3884,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u7 Z1143 7),(R Z4997 u36 36),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1921 u102 102),(R Z5700 u36 36),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u52 Z2897 52),Z6892,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z632,Z4310,Z632,Z632⟩,⟨Z1316,(R Z5262 u102 102),Z1316,Z1316⟩,⟨(R u108 Z2224 108),(R Z5783 u106 106),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7202,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3501,(R Z7753 u28 28),Z141⟩,⟨(R u1 Z825 1),Z4644,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u126 Z1545 126),Z5417,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2544 121),Z6158,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3735,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4880,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1729,(R Z5611 u106 106),Z1729,Z1729⟩,⟨(R u126 Z2807 126),Z6713,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z525,Z4042,Z525,Z525⟩,⟨Z1182,(R Z5016 u106 106),Z1182,Z1182⟩,⟨(R u7 Z1987 7),(R Z5717 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),Z6958,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z679,(R Z4427 u102 102),Z679,Z679⟩,⟨(R Z1363 u28 28),Z5288,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u112 (R u108 Z2286 108) 112),Z5823,(R u112 (R u108 Z2286 108) 112),(R u112 (R u108 Z2286 108) 112)⟩,⟨(R u126 Z3301 126),Z7258,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,Z7420,(R u65 Z21 65)⟩,⟨(R u7 Z722 7),(R (R Z4515 u102 102) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1390,(R Z5342 u106 106),Z1390,Z1390⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5868,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3563,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z888 u20 20),(R Z4772 u36 36),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u93 Z1590 93),(R Z5465 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u52 Z2620 52),Z6322,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u65 Z415 65),Z3809,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1088,(R Z4940 u36 36),Z1088,Z1088⟩,⟨Z1794,(R (R Z5657 u36 36) u102 102),Z1794,Z1794⟩,⟨Z2850,Z6763,Z2850,Z2850⟩⟩,⟨⟨Z573,Z4194,Z573,Z573⟩,⟨Z1223,(R Z5196 u36 36),Z1223,Z1223⟩,⟨(R u57 Z2086 57),(R Z5745 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z7069,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3413,(R Z7568 u28 28),(R u1 Z37 1)⟩,⟨Z775,(R Z4559 u106 106),Z775,Z775⟩,⟨Z1433,(R Z5369 u102 102),Z1433,Z1433⟩,⟨(R u112 Z2429 112),Z5998,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u7 Z305 7),Z3617,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z915,Z4810,Z915,Z915⟩,⟨Z1638,Z5487,Z1638,Z1638⟩,⟨Z2665,Z6422,Z2665,Z2665⟩⟩,⟨⟨Z455,Z3860,Z455,Z455⟩,⟨Z1123,Z4965,Z1123,Z1123⟩,⟨Z1871,(R Z5677 u36 36),Z1871,Z1871⟩,⟨Z2868,(R (R Z6843 u28 28) u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u108 Z590 108),(R Z4271 u102 102),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u121 Z1271 121),Z5245,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,(R Z5765 u106 106),Z2189,Z2189⟩,⟨(R Z3119 u116 116),(R Z7131 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3447,(R (R Z7647 u28 28) u104 104),(R u65 Z69 65)⟩,⟨Z798,Z4590,Z798,Z798⟩,⟨(R (R u93 Z1496 93) u125 125),Z5394,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u112 Z2490 112),(R Z6082 u104 104),(R u112 Z2490 112),(R u112 Z2490 112)⟩⟩,⟨⟨(R u71 Z327 71),Z3670,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z998 84),(R Z4854 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u1 Z1677 1),(R Z5593 u36 36),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2755,(R Z6542 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R Z492 u106 106),(R Z3935 u106 106),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u7 Z1149 7),(R (R Z5002 u102 102) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z1926 46),(R Z5704 u36 36),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z6896 u104 104),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4330 u106 106),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1326,(R Z5266 u102 102),Z1326,Z1326⟩,⟨Z2230,(R Z5788 u106 106),Z2230,Z2230⟩,⟨Z3255,(R Z7217 u28 28),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3517,(R (R Z7762 u28 28) u104 104),(R (R Z165 u20 20) u36 36)⟩,⟨(R u65 Z845 65),Z4683,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1559,(R Z5446 u36 36),Z1559,Z1559⟩,⟨(R u121 Z2551 121),Z6178,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3756,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1044 u29 29),Z4891,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1736 u36 36),(R Z5615 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2821 u102 102),Z6720,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z535,(R Z4073 u36 36),Z535,Z535⟩,⟨Z1197,(R Z5020 u106 106),Z1197,Z1197⟩,⟨(R u7 Z1995 7),(R Z5722 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),(R Z6972 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z689,(R (R Z4469 u36 36) u102 102),Z689,Z689⟩,⟨Z1368,Z5300,Z1368,Z1368⟩,⟨(R u46 Z2296 46),Z5829,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨(R u126 Z3305 126),Z7275,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42769 ok42769)
