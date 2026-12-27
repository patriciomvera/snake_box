import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s18568 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008900881242652716) (lf 90117) (lf 90117)) (node (lf 56628540203047) (lf 6272613637970259607564) (lf 56628540203047) (lf 56628540203047)) (lf 12618104419007622332438) (lf 3359063)) (node (node (lf 95118293049477) (lf 7516815418) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 720658408315027478) (lf 12819226791) (lf 12819226791)) (lf 195719848542244) (lf 85770967351324)) (node (node (lf 99516339626131) (lf 1053965465221333068) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526453) (lf 7010555471708161441828) (lf 12953526453) (lf 12953526453)) (lf 25233924214) (lf 5637767175)) (node (node (lf 103914654638221) (lf 720658405899026440) (lf 103914654638221) (lf 103914654638221)) (lf 56630687948871) (lf 3244321) (lf 83569729437720))) (node (node (node (lf 1204359) (lf 981883680853753908) (lf 1204359) (lf 1204359)) (node (lf 1515685) (lf 5682272796012252938260) (lf 1515685) (lf 1515685)) (lf 122610245001371) (lf 3309935)) (node (node (lf 1433739) (lf 105558754033728) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 8191120063133374562326) (lf 864788446912544912) (lf 864788446912544912)) (lf 1071986469458690250) (lf 94567060308012)) (node (node (lf 47832447049751) (lf 1053965465221333076) (lf 47832447049751) (lf 47832447049751)) (node (lf 864795044384964764) (lf 1071957877793341482) (lf 864795044384964764) (lf 864795044384964764)) (lf 140753462083774) (lf 117657073008724)) (node (node (lf 1318945) (lf 91264028819464) (lf 1318945) (lf 1318945)) (lf 1053962173196812426) (lf 3309867) (lf 810733699934355484))) (node (node (node (lf 2483200005) (lf 1008906378532192310) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 7010483405318030360596) (lf 26941055131661) (lf 26941055131661)) (lf 1826911) (lf 3383707)) (node (node (lf 11879456909) (lf 8043744292016778559552) (lf 11879456909) (lf 11879456909)) (node (lf 169328347856932) (lf 999881586957221910) (lf 169328347856932) (lf 169328347856932)) (lf 131407344681134) (lf 981883683873701940)) (node (node (lf 1261025489527685128) (lf 1103464382010146836) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 175926223028272) (lf 3178761) (lf 117656804704342)) (node (node (lf 123708011454609) (lf 111056043720712) (lf 123708011454609) (lf 123708011454609)) (lf 6375989323) (lf 3440955) (lf 85768752693276))) (node (node (node (lf 1188963496839159814) (lf 1008906379606097974) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 3288719403) (lf 101165002440724) (lf 3288719403) (lf 3288719403)) (lf 1843297) (lf 83571944095768)) (node (node (lf 14161207443) (lf 6711574604) (lf 14161207443) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 828752502127362080) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 2023603) (lf 981884783385329718)) (node (node (lf 85772310036618) (lf 76970377445384) (lf 85772310036618) (lf 85772310036618)) (lf 9445602264933595480224) (lf 3326223) (lf 810731501447970840)) (node (node (lf 15235113123) (lf 8781316788803793485836) (lf 15235113123) (lf 15235113123)) (lf 5839151171) (lf 3260743) (lf 1008892085149630492)))) (node (node (node (node (lf 155659) (lf 98961147248692) (lf 155659) (lf 155659)) (node (lf 10847144912193109417990) (lf 828753600296828940) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 16577650839) (lf 3318163)) (node (node (lf 774704907479523466) (lf 6711574586) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 35737416622125) (lf 6125057705276382412822) (lf 35737416622125) (lf 35737416622125)) (lf 13208400242012121219142) (lf 963856091493089308)) (node (node (lf 6641530511650192507012) (lf 8053899340) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 864792845495992472) (lf 855785095410728998) (lf 864792845495992472) (lf 864792845495992472)) (lf 2007277) (lf 117656804573260)) (node (node (lf 846763051944411276) (lf 101165136265224) (lf 846763051944411276) (lf 846763051944411276)) (lf 98531217821735768159698950) (lf 3227941) (lf 963853888913047576))) (node (node (node (lf 1335435) (lf 1053941275965423668) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 6493929535256949604372) (lf 58827831877675) (lf 58827831877675)) (lf 122060489179290) (lf 3391859)) (node (node (lf 927837190414745734) (lf 105559827775552) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3557187603) (lf 855785094336987158) (lf 3557187603) (lf 3557187603)) (lf 1071985919098699946) (lf 1053936877918584843)) (node (node (lf 100615582834835) (lf 7517012052) (lf 100615582834835) (lf 100615582834835)) (node (lf 35738356211743) (lf 104465953226814) (lf 35738356211743) (lf 35738356211743)) (lf 3162371) (lf 123154631229524)) (node (node (lf 53330676293657) (lf 999890383049900040) (lf 53330676293657) (lf 53330676293657)) (lf 44535388921869) (lf 3309873) (lf 810733702887145500))) (node (node (node (lf 11074183301) (lf 100063074943030) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 828752501322055700) (lf 97318390292621) (lf 97318390292621)) (lf 105784551419033653416149022) (lf 702645113813434392)) (node (node (lf 1543675923) (lf 981890278594658368) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 828750302701420570) (lf 99517816152213) (lf 99517816152213)) (lf 202317723467824) (lf 98965107032116)) (node (node (lf 10805780631) (lf 134700107071508) (lf 10805780631) (lf 10805780631)) (lf 106115691421857) (lf 3293449) (lf 119856096378970)) (node (node (lf 1008911880453062800) (lf 5903624713299868942348) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 14966972619) (lf 3350935) (lf 963856087936303132))) (node (node (node (lf 614411) (lf 100063075156022) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 1071957876316946452) (lf 3154468903) (lf 3154468903)) (lf 15101321377) (lf 83571944226840)) (node (node (lf 1220629) (lf 8053751884) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 747685503771656224) (lf 105015642841239) (lf 105015642841239)) (lf 1108019663920054450) (lf 100064618659894)) (node (node (lf 1286173) (lf 999876089398525960) (lf 1286173) (lf 1286173)) (lf 5033730115) (lf 3277079) (lf 819738700165857304)) (node (node (lf 55528894341157) (lf 6272568601973985820684) (lf 55528894341157) (lf 55528894341157)) (lf 14430134467) (lf 3195211) (lf 94563100737580)))) (node (node (node (node (lf 548883) (lf 98961684267060) (lf 548883) (lf 548883)) (node (lf 819750800901554310) (lf 828759097855049740) (lf 819750800901554310) (lf 819750800901554310)) (lf 1761433) (lf 3424613)) (node (node (lf 385055) (lf 119854821228602) (lf 385055) (lf 385055)) (node (lf 11215908654132681342992) (lf 6494001593950499291158) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1630363545429098570) (lf 85771235917852)) (node (node (lf 810733704834072708) (lf 117655261069396) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1414164371814629402) (lf 101166210482214) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 17248936127) (lf 9060515916)) (node (node (lf 4228128799) (lf 1071939182068416520) (lf 4228128799) (lf 4228128799)) (lf 99740291233317385788735498) (lf 3227943) (lf 83570400591896))) (node (node (node (lf 7158066364012550996100) (lf 100062269489206) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 6051225691885624573972) (lf 129204361732267) (lf 129204361732267)) (lf 745549) (lf 3424633)) (node (node (lf 5435957261) (lf 963875879145603136) (lf 5435957261) (lf 5435957261)) (node (lf 92484965266054652776169490) (lf 999900282413105174) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 62129856929895) (lf 819754097288069172)) (node (node (lf 963870385950048390) (lf 117655261200470) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11732417495893667069982) (lf 12348686406) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 3260675) (lf 128651921014868)) (node (node (lf 87046201075363972919787536) (lf 12348604424) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 44535388872717) (lf 3424565) (lf 85767544586268))) (node (node (node (lf 319495) (lf 100062269702198) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 8191102047635353419796) (lf 130303739076749) (lf 130303739076749)) (lf 123710025195735) (lf 810731504870522904)) (node (node (lf 1812127763) (lf 1053947873035321408) (lf 1812127763) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 6272640667264605274138) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 679987) (lf 100064886734902)) (node (node (lf 12416458905) (lf 134702523662358) (lf 12416458905) (lf 12416458905)) (lf 141300197744801) (lf 3244301) (lf 9060679780)) (node (node (lf 3422855203) (lf 6493920523659648335884) (lf 3422855203) (lf 3422855203)) (lf 12396644407632502292496) (lf 3522881) (lf 85768752758812))) (node (node (node (lf 1663115) (lf 105559827677242) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 693636810684973078) (lf 7449468967) (lf 7449468967)) (lf 7181475939) (lf 810733703893778460)) (node (node (lf 46731190542357) (lf 117655261069388) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076626847213796245654) (lf 8781397864592202580000) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8121147479) (lf 9328820282)) (node (node (lf 15944730714125) (lf 792714901499052040) (lf 15944730714125) (lf 15944730714125)) (lf 15235375299) (lf 3522841) (lf 83570400378904)) (node (node (lf 11611185315) (lf 7453160222693544607756) (lf 11611185315) (lf 11611185315)) (lf 5704933445) (lf 3211601) (lf 94566053527596)))) (node (node (node (node (lf 1138821) (lf 98962892226612) (lf 1138821) (lf 1138821)) (node (lf 1450151) (lf 1071957875780075532) (lf 1450151) (lf 1450151)) (lf 6107586635) (lf 3457383)) (node (node (lf 1187979) (lf 6845923386) (lf 1187979) (lf 1187979)) (node (lf 12953460909) (lf 8191102048734865047574) (lf 12953460909) (lf 12953460909)) (lf 130307900137643) (lf 85771236081692)) (node (node (lf 47830433718291) (lf 119854284357716) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953559197) (lf 91264834388006) (lf 12953559197) (lf 12953559197)) (lf 16040845503) (lf 9329115212)) (node (node (lf 6375596059) (lf 101166075904008) (lf 6375596059) (lf 6375596059)) (lf 129207314768067) (lf 3162411) (lf 83569729634328))) (node (node (node (lf 4630585349) (lf 864791190858891318) (lf 4630585349) (lf 4630585349)) (node (lf 1053937981860438154) (lf 6051252713483388846100) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 794653) (lf 3539321)) (node (node (lf 3288604689) (lf 105559962058816) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 82468741349398) (lf 12282388643) (lf 12282388643)) (lf 61030076833839) (lf 98965375254580)) (node (node (lf 18143619768329) (lf 1053965465624068192) (lf 18143619768329) (lf 18143619768329)) (lf 12819292335) (lf 3449251) (lf 9060679764)) (node (node (lf 123708011454621) (lf 104458302767112) (lf 123708011454621) (lf 123708011454621)) (lf 5436465223) (lf 3408183) (lf 85767544733724))) (node (node (node (lf 9739988966106397196292) (lf 963870382527004726) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707709976289488486540) (lf 828759098391920660) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14967070935) (lf 83571943882776)) (node (node (lf 10403094675) (lf 1053947873974894656) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 6494019610548032061466) (lf 30239992635415) (lf 30239992635415)) (lf 2007251) (lf 100064886882358)) (node (node (lf 85231410240267290920763402) (lf 134702523793446) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 141300197630113) (lf 3211535) (lf 774702702684110872)) (node (node (lf 3422904355) (lf 666609715362562060) (lf 3422904355) (lf 3422904355)) (lf 5839167571) (lf 3342661) (lf 963856089010061340))) (node (node (node (lf 81000833945388945089052676) (lf 119852807847994) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 6051252714582900473878) (lf 16040468655) (lf 16040468655)) (lf 15772442819) (lf 85771235573788)) (node (node (lf 46732801187861) (lf 119854284357708) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 1071957877122252832) (lf 12416639157) (lf 12416639157)) (lf 2023607) (lf 105562176585792)) (node (node (lf 88521223397517) (lf 81368558239752) (lf 88521223397517) (lf 88521223397517)) (lf 55531042086981) (lf 3277083) (lf 864774698855563288)) (node (node (lf 12148056197) (lf 6051225687487578062860) (lf 12148056197) (lf 12148056197)) (lf 52232641470535) (lf 3277139) (lf 94564711497772))))) (node (node (node (node (node (lf 155653) (lf 1008900882047959084) (lf 155653) (lf 155653)) (node (lf 10846928735012479320070) (lf 828750301761896460) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 12618104422856248573974) (lf 3162463)) (node (node (lf 6346382602072256233604) (lf 117653516222522) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 720658408449245206) (lf 16040452263) (lf 16040452263)) (lf 1603336999258325028) (lf 85767544340491)) (node (node (lf 99516339658901) (lf 123152819290188) (lf 99516339658901) (lf 99516339658901)) (node (lf 106115288703129) (lf 855785095276511268) (lf 106115288703129) (lf 106115288703129)) (lf 3080313) (lf 9060384844)) (node (node (lf 720662262378037388) (lf 747680004065902600) (lf 720662262378037388) (lf 720662262378037388)) (lf 12027664488512300269574) (lf 3277089) (lf 1053925882802569240))) (node (node (node (lf 1335431) (lf 1008905279020630068) (lf 1335431) (lf 1335431)) (node (lf 1515697) (lf 5903633724897170210836) (lf 1515697) (lf 1515697)) (lf 120410684874907) (lf 3457393)) (node (node (lf 1433735) (lf 963875879145537600) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 8781415873493153955862) (lf 1466419) (lf 1466419)) (lf 1071986469458690218) (lf 94567060373548)) (node (node (lf 84022336846697872777953286) (lf 123152819290196) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 101166881488944) (lf 1564735) (lf 1564735)) (lf 2105569) (lf 119855827861588)) (node (node (lf 35736342749209) (lf 91264163037192) (lf 35736342749209) (lf 35736342749209)) (lf 8634058124478159274122) (lf 3178801) (lf 810733700471226396))) (node (node (node (lf 4630683653) (lf 100062269636662) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 720657308937617428) (lf 24741897609229) (lf 24741897609229)) (lf 53332690034775) (lf 100064618266635)) (node (node (lf 11879587985) (lf 963875880219361344) (lf 11879587985) (lf 11879587985)) (node (lf 169328347856916) (lf 6051252716781923729434) (lf 169328347856916) (lf 169328347856916)) (lf 62129856716849) (lf 981883684142137396)) (node (node (lf 1261025489527668744) (lf 1103475377126588436) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 175926223028256) (lf 3211529) (lf 117656804786262)) (node (node (lf 864779649611399312) (lf 122052099571720) (lf 864779649611399312) (lf 864779649611399312)) (lf 6375989319) (lf 3244351) (lf 1053928081825824796))) (node (node (node (lf 106507) (lf 100062404050998) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 909828289731313684) (lf 3288719399) (lf 3288719399)) (lf 53332689952801) (lf 83572212531224)) (node (node (lf 12013756563) (lf 6845792332) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 6494001599448057430048) (lf 105015777091751) (lf 105015777091751)) (lf 1859795) (lf 981884783653765174)) (node (node (lf 119857237680266) (lf 76970511663112) (lf 119857237680266) (lf 119857237680266)) (lf 9445602264933327044768) (lf 3277077) (lf 810731502521712664)) (node (node (lf 8338730055520019054755) (lf 5682272791614206427148) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5839151123) (lf 3293511) (lf 810742498980167724)))) (node (node (node (node (lf 286731) (lf 864790090139303988) (lf 286731) (lf 286731)) (node (lf 88859811120685952352403462) (lf 747674508655378444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1108007568553951382) (lf 3342687)) (node (node (lf 253969) (lf 6845792314) (lf 253969) (lf 253969)) (node (lf 62126769446959) (lf 828752501456273430) (lf 62126769446959) (lf 62126769446959)) (lf 13208400242012121219110) (lf 981870489734168604)) (node (node (lf 702645114753925252) (lf 117654455763028) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 34638576115755) (lf 101166210383910) (lf 34638576115755) (lf 34638576115755)) (lf 2007229) (lf 119855827861580)) (node (node (lf 846764701413179532) (lf 855766396733407240) (lf 846764701413179532) (lf 846764701413179532)) (lf 1663051) (lf 3309861) (lf 83569595285528))) (node (node (node (lf 1335443) (lf 98964100251700) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 828744804740546580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 120410617757850) (lf 3252619)) (node (node (lf 1187857) (lf 105559961993280) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 101165136642070) (lf 3959873587) (lf 3959873587)) (lf 15906726061) (lf 94567060602924)) (node (node (lf 819738705199775878) (lf 8053899348) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638576148527) (lf 104465953243198) (lf 34638576148527) (lf 34638576148527)) (lf 3187075) (lf 9060515924)) (node (node (lf 87045020344130017658339344) (lf 93463186325512) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 5167996997) (lf 3195187) (lf 819740899189112860))) (node (node (node (lf 1105927) (lf 963870381587464246) (lf 1105927) (lf 1105927)) (node (lf 130303739125901) (lf 6272640663966070390804) (lf 130303739125901) (lf 130303739125901)) (lf 12913153249393756454942) (lf 702645114081869848)) (node (node (lf 1812111379) (lf 981890278728876096) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 6272631660065350516762) (lf 101716973625493) (lf 101716973625493)) (lf 974947) (lf 1053941278180196404)) (node (node (lf 12416393367) (lf 134700107087892) (lf 12416393367) (lf 12416393367)) (lf 106115691389105) (lf 3326217) (lf 119856096542810)) (node (node (lf 1008911880453030032) (lf 6051198665889813790732) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 16040714443) (lf 3375425) (lf 981870486714220572))) (node (node (node (lf 1155211) (lf 1053942376416755766) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 6125012669280108625942) (lf 4228243499) (lf 4228243499)) (lf 17248821409) (lf 83572212662296)) (node (node (lf 15944596496403) (lf 117654455763020) (lf 15944596496403) (lf 15944596496403)) (node (lf 7010591510958326464662) (lf 7453232291282698944544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 2007221) (lf 100064618807350)) (node (node (lf 18143888236565) (lf 675621309442588680) (lf 18143888236565) (lf 18143888236565)) (lf 5570601027) (lf 3293463) (lf 83567984459800)) (node (node (lf 55528894275589) (lf 828744804203675660) (lf 55528894275589) (lf 55528894275589)) (lf 14430134419) (lf 3244363) (lf 94563637608492)))) (node (node (node (node (lf 548899) (lf 963869282075770932) (lf 548899) (lf 548899)) (node (lf 11879637157) (lf 101164465569804) (lf 11879637157) (lf 11879637157)) (lf 1843353) (lf 3457381)) (node (node (lf 647199) (lf 123152013983802) (lf 647199) (lf 647199)) (node (lf 11216124826914795126800) (lf 828753600967917590) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1630363545429098538) (lf 85770967498780)) (node (node (lf 810733705035423876) (lf 1008926169741606996) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1414162721943142426) (lf 999900283486847014) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 16577847519) (lf 9060532300)) (node (node (lf 6375612447) (lf 747685501624123400) (lf 6375612447) (lf 6375612447)) (lf 120410416439491) (lf 3260711) (lf 83570937462808))) (node (node (node (lf 872488965) (lf 864791189114060854) (lf 872488965) (lf 872488965)) (node (lf 129204227498147) (lf 6272586620770541846548) (lf 129204227498147) (lf 129204227498147)) (lf 745501) (lf 3449251)) (node (node (lf 2214731785) (lf 981890277923520576) (lf 2214731785) (lf 2214731785)) (node (lf 12282405043) (lf 1071957876451164182) (lf 12282405043) (lf 12282405043)) (lf 62129856897103) (lf 819754097556504628)) (node (node (lf 1253401) (lf 1008926170010091610) (lf 1253401) (lf 1253401)) (node (lf 11732412989545260630046) (lf 122058139484230) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 3293443) (lf 128652189450324)) (node (node (lf 106113677893785) (lf 12348686344) (lf 106113677893785) (lf 106113677893785)) (lf 5436448781) (lf 3473717) (lf 864776895462899740))) (node (node (node (lf 581639) (lf 100062403919926) (lf 581639) (lf 581639)) (node (lf 6936768500368374268044) (lf 6494019607249497178132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 15101321435) (lf 810731505138958360)) (node (node (lf 5570224147) (lf 105560633278528) (lf 5570224147) (lf 5570224147)) (node (lf 9002857884217955877012) (lf 828753601236353050) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1666396739890462770) (lf 100060658843655)) (node (node (lf 828750302635278484) (lf 1103512760656707606) (lf 828750302635278484) (lf 828750302635278484)) (lf 106115557171361) (lf 3260685) (lf 128650377510923)) (node (node (lf 2886000675) (lf 828743704692031500) (lf 2886000675) (lf 2886000675)) (lf 12396716465226540220432) (lf 3547567) (lf 1053928081825890332))) (node (node (node (lf 1155085) (lf 1053947873035026490) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 7453178242589612261398) (lf 11879702699) (lf 11879702699)) (lf 7181492323) (lf 810733704162213916)) (node (node (lf 29138736029701) (lf 1008926169741606988) (lf 29138736029701) (lf 29138736029701)) (node (lf 9076653869361651826838) (lf 101165807730720) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8121147447) (lf 117656804573242)) (node (node (lf 18143888187405) (lf 101165002031112) (lf 18143888187405) (lf 18143888187405)) (lf 124258908455107) (lf 3162395) (lf 864774696976515096)) (node (node (lf 12148056227) (lf 675616915288408076) (lf 12148056227) (lf 12148056227)) (lf 5704818709) (lf 3244369) (lf 94563637755948)))) (node (node (node (node (lf 1204357) (lf 1053941275965358132) (lf 1204357) (lf 1204357)) (node (lf 1515687) (lf 999876089398984716) (lf 1515687) (lf 1515687)) (lf 6107586587) (lf 3391851)) (node (node (lf 1187975) (lf 128649974808634) (lf 1187975) (lf 1187975)) (node (lf 11879686289) (lf 828755799991205910) (lf 11879686289) (lf 11879686289)) (lf 131407411962059) (lf 810742500255236140)) (node (node (lf 30238650343447) (lf 119854821228628) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058221) (lf 999890383050162214) (lf 12685058221) (lf 12685058221)) (lf 140753999085790) (lf 117653516222471)) (node (node (lf 4228112407) (lf 855774093314916360) (lf 4228112407) (lf 4228112407)) (lf 981897982089117834) (lf 3195179) (lf 774704902915325980))) (node (node (node (lf 1409392645) (lf 100061195894838) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981793255562) (lf 6125039689778361270292) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 696397) (lf 3187075)) (node (node (lf 5436088337) (lf 1053947873035190336) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 82468741365782) (lf 12282388627) (lf 12282388627)) (lf 13503521126143666798638) (lf 98965106884660)) (node (node (lf 18143619751945) (lf 134700106678280) (lf 18143619751945) (lf 18143619751945)) (lf 105565935550638) (lf 3482023) (lf 9329115220)) (node (node (lf 106113677861009) (lf 111055641018376) (lf 106113677861009) (lf 106113677861009)) (lf 6376005711) (lf 3522871) (lf 981870486714155036))) (node (node (node (lf 9739988966106397196292) (lf 963870382661222454) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707709974640019669132) (lf 7010555462912068419604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14967070927) (lf 83572212318232)) (node (node (lf 14161191059) (lf 117653516222540) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 7010528444612839030810) (lf 34638307581975) (lf 34638307581975)) (lf 2007219) (lf 100064618512438)) (node (node (lf 85232590831888008332066826) (lf 16443179076) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 7121298999747529801888) (lf 3244303) (lf 774702703892070424)) (node (node (lf 11476967587) (lf 7453151215494289850380) (lf 11476967587) (lf 11476967587)) (lf 6107603027) (lf 3162439) (lf 8265123215508996046876))) (node (node (node (lf 81000834017446539126980612) (lf 123151745384506) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 6125039690877872898070) (lf 11745452199) (lf 11745452199)) (lf 15772442787) (lf 85770967285788)) (node (node (lf 83418980732527781374738436) (lf 119854821228620) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107974297) (lf 828753601907441700) (lf 101717107974297) (lf 101717107974297)) (lf 16577650871) (lf 105562176651328)) (node (node (lf 103914654638235) (lf 81369229328392) (lf 103914654638235) (lf 103914654638235)) (lf 55531042021381) (lf 3293467) (lf 83568521478168)) (node (node (lf 810742502000967812) (lf 6272586616372495335436) (lf 810742502000967812) (lf 810742502000967812)) (lf 47834326425623) (lf 3342675) (lf 981879282807242796))))) (node (node (node (node (node (lf 286725) (lf 1053936877919043628) (lf 286725) (lf 286725)) (node (lf 10847144907794593103878) (lf 7010483400919983849484) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14430134423) (lf 3244383)) (node (node (lf 702640716170477700) (lf 119852807913530) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040583343) (lf 7453205264187376533526) (lf 16040583343) (lf 16040583343)) (lf 56631493189671) (lf 85771235786780)) (node (node (lf 99516071190661) (lf 123153356161100) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622745) (lf 828755801064947750) (lf 12416622745) (lf 12416622745)) (lf 2105581) (lf 5637767179)) (node (node (lf 846764701413228692) (lf 765694402843820040) (lf 846764701413228692) (lf 846764701413228692)) (lf 12027736546106338197510) (lf 3326241) (lf 83570400526360))) (node (node (node (lf 1597575) (lf 98962758074420) (lf 1597575) (lf 1597575)) (node (lf 101166882275492) (lf 6124994653782087483412) (lf 101166882275492) (lf 101166882275492)) (lf 122060489244874) (lf 3482023)) (node (node (lf 1695879) (lf 981890277923455040) (lf 1695879) (lf 1695879)) (node (lf 3691421747) (lf 792716002487304214) (lf 3691421747) (lf 3691421747)) (lf 1071986469458493610) (lf 94567328809004)) (node (node (lf 84023517438318590189256710) (lf 123153356161108) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356244535) (lf 101166881570864) (lf 35738356244535) (lf 35738356244535)) (lf 2105537) (lf 119856096297044)) (node (node (lf 35736342732825) (lf 909818389160312840) (lf 35736342732825) (lf 35736342732825)) (lf 44535388921925) (lf 3211569) (lf 8264952078723155656732))) (node (node (node (lf 4630814725) (lf 100062403854390) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 6272631656766815633428) (lf 26941055082509) (lf 26941055082509)) (lf 53332690001951) (lf 9060384779)) (node (node (lf 96767761850508) (lf 8634040102376557953088) (lf 96767761850508) (lf 96767761850508)) (node (lf 169328347742228) (lf 6272613645666841002010) (lf 169328347742228) (lf 169328347742228)) (lf 202317723713616) (lf 98965107015732)) (node (node (lf 10268893333) (lf 1103478675661520916) (lf 10268893333) (lf 10268893333)) (lf 175926222913568) (lf 3227913) (lf 117656804851798)) (node (node (lf 1008894837687255184) (lf 5534689831825006821388) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 7449731143) (lf 3277119) (lf 85769423781916))) (node (node (node (lf 221195) (lf 100063075139638) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 101165002522644) (lf 4228259887) (lf 4228259887)) (lf 6510223393) (lf 963853892201398296)) (node (node (lf 14161240211) (lf 128649974677580) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091735) (lf 828753601639006240) (lf 105015777091735) (lf 105015777091735)) (lf 1859763) (lf 100064618643510)) (node (node (lf 981870491076804746) (lf 909804095508938760) (lf 981870491076804746) (lf 981870491076804746)) (lf 9445602263833815416992) (lf 3162391) (lf 810731502655930392)) (node (node (lf 1351717) (lf 6051207673089068548108) (lf 1351717) (lf 1351717)) (lf 102157552558725185994768402) (lf 3342663) (lf 819749695282135084)))) (node (node (node (node (lf 548875) (lf 864790091213045812) (lf 548875) (lf 548875)) (node (lf 12282290339) (lf 8191102043237306908684) (lf 12282290339) (lf 12282290339)) (lf 1843415) (lf 3514795)) (node (node (lf 385041) (lf 128649974677562) (lf 385041) (lf 385041)) (node (lf 62126769446957) (lf 738672806958759958) (lf 62126769446957) (lf 62126769446957)) (lf 1925227) (lf 981870490002604060)) (node (node (lf 810733705035423890) (lf 117654589980756) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 34638576050203) (lf 101166210400294) (lf 34638576050203) (lf 34638576050203)) (lf 1941693) (lf 123154362794060)) (node (node (lf 2214846491) (lf 82468069883912) (lf 2214846491) (lf 2214846491)) (lf 99739700883462732043010058) (lf 3162407) (lf 83569729503256))) (node (node (node (lf 1597587) (lf 100060658876470) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 7010438369321756573716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 794715) (lf 3375481)) (node (node (lf 1140957193) (lf 1053947873035124800) (lf 1140957193) (lf 1140957193)) (node (lf 3691405347) (lf 101165136658454) (lf 3691405347) (lf 3691405347)) (lf 15906717868) (lf 94567060668460)) (node (node (lf 963853893275631750) (lf 981902373356781654) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638576148511) (lf 104465953325118) (lf 34638576148511) (lf 34638576148511)) (lf 3195139) (lf 9060532308)) (node (node (lf 87046200935750735069642768) (lf 104465953177608) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 42336231399437) (lf 3375413) (lf 819740899725983772))) (node (node (node (lf 73735) (lf 981884780365381686) (lf 73735) (lf 73735)) (node (lf 130304007577741) (lf 828753600833699860) (lf 130304007577741) (lf 130304007577741)) (lf 12913153249393488019486) (lf 774702707851493400)) (node (node (lf 3422724115) (lf 1008911877164236864) (lf 3422724115) (lf 3422724115)) (node (lf 9002857885867424759972) (lf 6493992588950267789338) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 974899) (lf 98965107179572)) (node (node (lf 10805780629) (lf 134700107169812) (lf 10805780629) (lf 10805780629)) (lf 106115691389089) (lf 3178765) (lf 123154631426144)) (node (node (lf 2617548835) (lf 6124985642184786214924) (lf 2617548835) (lf 2617548835)) (lf 16040845519) (lf 3408193) (lf 1008892084881096732))) (node (node (node (lf 1269899) (lf 105558217064506) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 6272586621870053474326) (lf 7449468971) (lf 7449468971)) (lf 140752589668512) (lf 83571944243224)) (node (node (lf 29138736029715) (lf 117654589980748) (lf 29138736029715) (lf 29138736029715)) (node (lf 9076653869361651925158) (lf 747685504442744864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2023543) (lf 9060319290)) (node (node (lf 18143888236557) (lf 720657306387382280) (lf 18143888236557) (lf 18143888236557)) (lf 5033746499) (lf 3326231) (lf 83568521330712)) (node (node (lf 10773132750418740527108) (lf 675616914483101708) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 14698569923) (lf 3342667) (lf 1008900880973905964)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981883680853688372) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508069) (lf 101164465651724) (lf 12416508069) (lf 12416508069)) (lf 15034138776) (lf 3539301)) (node (node (lf 647215) (lf 123152148201530) (lf 647215) (lf 647215)) (node (lf 11879702701) (lf 747680006213517334) (lf 11879702701) (lf 11879702701)) (lf 1630361895557480490) (lf 85771236016156)) (node (node (lf 1237015) (lf 119853479051348) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 1071957877524906022) (lf 12953559221) (lf 12953559221)) (lf 16577847487) (lf 6845726731)) (node (node (lf 2080595991) (lf 101165807435784) (lf 2080595991) (lf 2080595991)) (lf 129206509461699) (lf 3309863) (lf 981868288362102808))) (node (node (node (lf 1409359877) (lf 864791189650931766) (lf 1409359877) (lf 1409359877)) (node (lf 783720904639398026) (lf 6493947549655459119124) (lf 783720904639398026) (lf 783720904639398026)) (lf 794709) (lf 3473785)) (node (node (lf 3288473609) (lf 1008911876090396736) (lf 3288473609) (lf 3288473609)) (node (lf 12148170915) (lf 8191210135125922136086) (lf 12148170915) (lf 12148170915)) (lf 62129856897071) (lf 98965375107124)) (node (node (lf 18143619768341) (lf 1008926170144309338) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575607) (lf 122058139484240) (lf 12953575607) (lf 12953575607)) (lf 3318163) (lf 9060614228)) (node (node (lf 123705863938201) (lf 122058139484168) (lf 123705863938201) (lf 123705863938201)) (lf 1695823) (lf 3522869) (lf 864776895999770652))) (node (node (node (lf 1237127) (lf 1053942375477051446) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486564) (lf 828755799856988180) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15101321431) (lf 819738704125280280)) (node (node (lf 5570256915) (lf 1053947873035337792) (lf 5570256915) (lf 5570256915)) (node (lf 9002857885867424645268) (lf 747682205236772890) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 2023669) (lf 100064618446902)) (node (node (lf 1269787) (lf 1103473178908606496) (lf 1269787) (lf 1269787)) (lf 106115288670369) (lf 3326221) (lf 702645111464624152)) (node (node (lf 3422871587) (lf 7010429357724455305228) (lf 3422871587) (lf 3422871587)) (lf 12396716473473078771728) (lf 3178821) (lf 85769423847452))) (node (node (node (lf 42334217805837) (lf 5637767226) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 693636811356061718) (lf 11879702695) (lf 11879702695)) (lf 6913024067) (lf 819740903148535836)) (node (node (lf 46730922074117) (lf 119853479051340) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653868811560468630) (lf 101165807747104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7986667575) (lf 123154631229498)) (node (node (lf 2214830101) (lf 855765297221763080) (lf 2214830101) (lf 2214830101)) (lf 55530505150531) (lf 3195163) (lf 864774698050256920)) (node (node (lf 12148121765) (lf 8781325796003048243212) (lf 12148121765) (lf 12148121765)) (lf 1531270608053633044) (lf 3293521) (lf 981879282807177260)))) (node (node (node (node (lf 1335429) (lf 98963563315252) (lf 1335429) (lf 1335429)) (node (lf 12416589989) (lf 8191264172823892541452) (lf 12416589989) (lf 12416589989)) (lf 6107521051) (lf 3441003)) (node (node (lf 1433745) (lf 128649974825018) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 765694404723032086) (lf 106114751766673) (lf 106114751766673)) (lf 131407411962027) (lf 819749699241558060)) (node (node (lf 47830836387863) (lf 123152013983828) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058205) (lf 8191264187117543702566) (lf 12685058205) (lf 12685058205)) (lf 140753999085758) (lf 117656804573268)) (node (node (lf 6375596055) (lf 90164651393032) (lf 6375596055) (lf 6375596055)) (lf 1053955576127045770) (lf 3244331) (lf 774704903452196892))) (node (node (node (lf 2483134469) (lf 963870381587398710) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 6272613642368306118676) (lf 1417261) (lf 1417261)) (lf 696349) (lf 3219847)) (node (node (lf 5436219409) (lf 105560633147456) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 999881586957139990) (lf 1482805) (lf 1482805)) (lf 16040943823) (lf 98965375320116)) (node (node (lf 1261025489527685140) (lf 16443179016) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1581121) (lf 3514795) (lf 981902375571374166)) (node (node (lf 123705863905425) (lf 5369266184) (lf 123705863905425) (lf 123705863905425)) (lf 7449747535) (lf 3359035) (lf 1008892084881031196))) (node (node (node (lf 1188959098322862084) (lf 981884781036519478) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8707709976289488437388) (lf 855785094202769428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14967038159) (lf 83567984181255)) (node (node (lf 10403111059) (lf 119852807913548) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 8191210137324945391642) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 2023651) (lf 100064886947894)) (node (node (lf 85232590957989897410068490) (lf 666609712007053320) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 9445602264933595545776) (lf 3260687) (lf 774702706844860440)) (node (node (lf 12013838499) (lf 666609716033650700) (lf 12013838499) (lf 12013838499)) (lf 5704933443) (lf 3211591) (lf 981870487385358364))) (node (node (node (lf 81000834017453136196747268) (lf 6711509050) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12819226795) (lf 6493974572352735019030) (lf 12819226795) (lf 12819226795)) (lf 128658095751330) (lf 85771235721244)) (node (node (lf 83418980840616371454885892) (lf 123152013983820) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953526455) (lf 828755800930730020) (lf 12953526455) (lf 12953526455)) (lf 25233924214) (lf 981890281211904064)) (node (node (lf 86322065875085) (lf 999880487445102600) (lf 86322065875085) (lf 86322065875085)) (lf 11953868503918561476612) (lf 3326235) (lf 963853888912982040)) (node (node (lf 1368103) (lf 6493947545257412608012) (lf 1368103) (lf 1368103)) (lf 52232641372183) (lf 3391829) (lf 1008900880974118956))))) (node (node (node (node (node (lf 548869) (lf 819754093328646196) (lf 548869) (lf 548869)) (node (lf 10847144912192639614982) (lf 7010501415318493364236) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 14967038103) (lf 3277151)) (node (node (lf 774698310208405636) (lf 123151745450042) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 720658409120333846) (lf 1450033) (lf 1450033)) (lf 61029808136231) (lf 963856091224653852)) (node (node (lf 99516339626117) (lf 6845923404) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526425) (lf 828759099599880230) (lf 12953526425) (lf 12953526425)) (lf 2105533) (lf 9328820300)) (node (node (lf 846764701413228684) (lf 792716001010696200) (lf 846764701413228684) (lf 846764701413228684)) (lf 12027736550504854511622) (lf 3195173) (lf 83570937397272))) (node (node (node (lf 1204363) (lf 98962892292148) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 6272568606372032331796) (lf 1400875) (lf 1400875)) (lf 122060489244826) (lf 3359091)) (node (node (lf 1695919) (lf 1008911876090331200) (lf 1695919) (lf 1695919)) (node (lf 3959857203) (lf 792716003158392854) (lf 3959857203) (lf 3959857203)) (lf 1062978719843958954) (lf 963864887317676076)) (node (node (lf 84023517546408279781031942) (lf 6845923412) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356211759) (lf 1071957878195994672) (lf 35738356211759) (lf 35738356211759)) (lf 17248821441) (lf 123154362794068)) (node (node (lf 35736342700049) (lf 91264834125832) (lf 35736342700049) (lf 35736342700049)) (lf 5436448843) (lf 3244337) (lf 810733701544968220))) (node (node (node (lf 10000375941) (lf 1053942375476985910) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 6493992585651732906004) (lf 97318390292645) (lf 97318390292645)) (lf 52232909938767) (lf 117656804573195)) (node (node (lf 1204243) (lf 963875880890449984) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 6493974574551758274586) (lf 101716973740181) (lf 101716973740181)) (lf 202317723713584) (lf 98965375451188)) (node (node (lf 101715631349911) (lf 134702523645972) (lf 101715631349911) (lf 101715631349911)) (lf 106115691421881) (lf 3260681) (lf 117655797940235)) (node (node (lf 1008911880453062808) (lf 5682263784414951669772) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 7449862223) (lf 3309887) (lf 85769960652828))) (node (node (node (lf 352267) (lf 100063612010550) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 999900282278887444) (lf 7449485359) (lf 7449485359)) (lf 17248821471) (lf 981868290979348504)) (node (node (lf 7748434236364146507923) (lf 7516880972) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 747685503637438496) (lf 101717107859607) (lf 101717107859607)) (lf 1728691) (lf 100064887078966)) (node (node (lf 119857170497674) (lf 76971182751752) (lf 119857170497674) (lf 119857170497674)) (lf 4765294659) (lf 3227927) (lf 810731503863889944)) (node (node (lf 55528894275619) (lf 6124994649384040972300) (lf 55528894275619) (lf 55528894275619)) (lf 14698602707) (lf 3162443) (lf 819749695819005996)))) (node (node (node (node (lf 286739) (lf 864790091347263540) (lf 286739) (lf 286739)) (node (lf 12282355879) (lf 6494019602851450667020) (lf 12282355879) (lf 12282355879)) (lf 15101255833) (lf 3391845)) (node (node (lf 647185) (lf 7516880954) (lf 647185) (lf 647185)) (node (lf 62126769446929) (lf 738672807629848598) (lf 62126769446929) (lf 62126769446929)) (lf 61030076604459) (lf 85770967482396)) (node (node (lf 810731505810817156) (lf 1053959967663112276) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1414164371814629418) (lf 909828290939273254) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 140753864851644) (lf 123154631229516)) (node (node (lf 2214846487) (lf 82468740972552) (lf 2214846487) (lf 2214846487)) (lf 99740291179273090748661770) (lf 3211559) (lf 1053925882802634776))) (node (node (node (lf 1597603) (lf 100061195747382) (lf 1597603) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 675621312663830548) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 745557) (lf 3408249)) (node (node (lf 3288473613) (lf 105560633081920) (lf 3288473613) (lf 3288473613)) (node (lf 3691405331) (lf 101165136740374) (lf 3691405331) (lf 3691405331)) (lf 1957999) (lf 94567329103916)) (node (node (lf 963870386017198214) (lf 117654590095446) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 96111964126363120197550110) (lf 999903583229689918) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 3227907) (lf 6845792267)) (node (node (lf 87046201075363972919820304) (lf 12348588040) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 5436448837) (lf 3391797) (lf 85767007715356))) (node (node (node (lf 188423) (lf 1008906378532257846) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 747678906701889556) (lf 103915460010125) (lf 103915460010125)) (lf 12913148743045081579550) (lf 774702708119928856)) (node (node (lf 5570207763) (lf 105559962189888) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424759956) (lf 828752501724708890) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 811059) (lf 100064618299446)) (node (node (lf 12416393365) (lf 1103475377260806166) (lf 12416393365) (lf 12416393365)) (lf 106115691323553) (lf 3195149) (lf 7517011979)) (node (node (lf 2885984291) (lf 6272559594774731063308) (lf 2885984291) (lf 2885984291)) (lf 62128917192781) (lf 3440961) (lf 85768618541084))) (node (node (node (lf 1400971) (lf 105558753935418) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 7010456384819777716246) (lf 4228243495) (lf 4228243495)) (lf 6913040483) (lf 83571944390680)) (node (node (lf 29139004497941) (lf 1053959967663112268) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 8191102054232423186464) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8121147495) (lf 9060384826)) (node (node (lf 2214830107) (lf 747678904554258440) (lf 2214830107) (lf 2214830107)) (lf 14161633475) (lf 3490073) (lf 83569595072536)) (node (node (lf 10773348927598900822020) (lf 675616914617319436) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 14698569875) (lf 3178833) (lf 1053936877918699564)))) (node (node (node (node (lf 1106053) (lf 1008905279020564532) (lf 1106053) (lf 1106053)) (node (lf 12416589991) (lf 999900281742016524) (lf 12416589991) (lf 12416589991)) (lf 1794139) (lf 3359079)) (node (node (lf 81605370723245044590002182) (lf 123152819290170) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460911) (lf 747680006884605974) (lf 12953460911) (lf 12953460911)) (lf 131407546245323) (lf 85770967646236)) (node (node (lf 30238247673875) (lf 119853613269076) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953559213) (lf 909818389160575014) (lf 12953559213) (lf 12953559213)) (lf 16577716415) (lf 9060679756)) (node (node (lf 4228112411) (lf 87965628104712) (lf 4228112411) (lf 4228112411)) (lf 129207314800843) (lf 3326247) (lf 1008889886126374936))) (node (node (node (lf 2483101701) (lf 7896071254737473241142) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 828747003763834900) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 794701) (lf 3506553)) (node (node (lf 5435957257) (lf 105559827841088) (lf 5435957257) (lf 5435957257)) (node (lf 12148170899) (lf 909809593067536406) (lf 12148170899) (lf 12148170899)) (lf 61030076833871) (lf 98965106819124)) (node (node (lf 13745439023113) (lf 119854821310554) (lf 13745439023113) (lf 13745439023113)) (lf 12953575599) (lf 3326211) (lf 7516880907)) (node (node (lf 123705863938193) (lf 130854232637448) (lf 123705863938193) (lf 123705863938193)) (lf 5436465227) (lf 3359031) (lf 8043645193033766928412))) (node (node (node (lf 1368199) (lf 100063075008566) (lf 1368199) (lf 1368199)) (node (lf 8707655931444491223180) (lf 7010528441314304147476) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 15101321423) (lf 819738704393715736)) (node (node (lf 10134659219) (lf 105560633294912) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 8191102050933888303130) (lf 1499191) (lf 1499191)) (lf 2007267) (lf 100060658843659)) (node (node (lf 50031738724379) (lf 134702523744288) (lf 50031738724379) (lf 50031738724379)) (lf 141300197695649) (lf 3162383) (lf 702645112806801432)) (node (node (lf 6644097059) (lf 666609715228344332) (lf 6644097059) (lf 6644097059)) (lf 1728595) (lf 3227973) (lf 85769960718364))) (node (node (node (lf 80999653353768227677749252) (lf 117653516156986) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 8191048005539336503318) (lf 12819243183) (lf 12819243183)) (lf 7181459523) (lf 819740903416971292)) (node (node (lf 46732801155093) (lf 119853613269068) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288719541) (lf 999900283084193824) (lf 106115288719541) (lf 106115288719541)) (lf 2023639) (lf 9060532282)) (node (node (lf 88521223397525) (lf 81368424022024) (lf 88521223397525) (lf 88521223397525)) (lf 55531042021443) (lf 3244315) (lf 864774698184474648)) (node (node (lf 11611185285) (lf 5903651734897633214476) (lf 11611185285) (lf 11611185285)) (lf 1761367) (lf 3342673) (lf 1008900880974053420)))) (node (node (node (node (lf 1597573) (lf 963869282075836468) (lf 1597573) (lf 1597573)) (node (lf 1450149) (lf 999876089399083020) (lf 1450149) (lf 1450149)) (lf 52232909840411) (lf 3285391)) (node (node (lf 1695889) (lf 128650914381882) (lf 1695889) (lf 1695889)) (node (lf 12953460881) (lf 7453250300183650320406) (lf 12953460881) (lf 12953460881)) (lf 131407411765419) (lf 819749699509993516)) (node (node (lf 47832447000599) (lf 123152148201556) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992669) (lf 999890383050244134) (lf 12684992669) (lf 12684992669)) (lf 140753998954686) (lf 117653516222475)) (node (node (lf 6375858207) (lf 101166210138120) (lf 6375858207) (lf 6375858207)) (lf 1053962173398212746) (lf 3260715) (lf 8043555121041219354652))) (node (node (node (lf 4630618117) (lf 981884780365316150) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 828750302298767380) (lf 26941055131685) (lf 26941055131685)) (lf 630813) (lf 3416479)) (node (node (lf 10805715085) (lf 105561170018368) (lf 10805715085) (lf 10805715085)) (node (lf 29140480991253) (lf 909809593470238742) (lf 29140480991253) (lf 29140480991253)) (lf 16040943791) (lf 963869285364187188)) (node (node (lf 1261021641035644936) (lf 1103463281961631756) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738356162593) (lf 3547567) (lf 117656804687958)) (node (node (lf 123708011454617) (lf 5369282568) (lf 123708011454617) (lf 123708011454617)) (lf 5302214727) (lf 3391803) (lf 85768618475548))) (node (node (node (lf 1188963496369373188) (lf 981884781170737206) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1433647) (lf 101165002424340) (lf 1433647) (lf 1433647)) (lf 1008928926708973774) (lf 83571944030232)) (node (node (lf 12013723795) (lf 123151745450060) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 6125057710773940551712) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 2023635) (lf 963870384875814966)) (node (node (lf 120407060603027) (lf 675616911396012040) (lf 120407060603027) (lf 120407060603027)) (lf 9445602264933595545760) (lf 3293455) (lf 810731500911099928)) (node (node (lf 12013887651) (lf 8191020978444014092300) (lf 12013887651) (lf 12013887651)) (lf 6107619411) (lf 3227975) (lf 981870488190664732))) (node (node (node (lf 95118293082253) (lf 128649974612026) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 828750302432985110) (lf 16040452267) (lf 16040452267)) (lf 195719848542276) (lf 85767544340487)) (node (node (lf 99516071190675) (lf 123152148201548) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639129) (lf 7010528450110397169700) (lf 12416639129) (lf 12416639129)) (lf 25233924214) (lf 1008911876090232843)) (node (node (lf 88521223348365) (lf 1071938082556772360) (lf 88521223348365) (lf 88521223348365)) (lf 56630687883331) (lf 3178785) (lf 83569595219992)) (node (node (lf 56628540137507) (lf 828747003226963980) (lf 56628540137507) (lf 56628540137507)) (lf 12618104422856248672278) (lf 3490133) (lf 981879284820557868))))))
set_option maxRecDepth 524288 in
private def p18568 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bc01e82450c750216023808485970b2c08742eb85d61384179463d97260e1231dc063171914d603185348c67014431f462b80a22e12313c0bd17a914ae029852a8c4b063c5c04621816e0f422b5c3bb0ad5187e0348bbc8c3309bc5e34617831e2efa2cac18f0b29184e1dc8bc28c23018c5e2460d84d22e4202ec04d00b9017e026805e80b7013402d415980ca0562101c051040501ee031807a80fb018c03e422d80ce08b20adc06502b50576032815c870b014c1c2407780c601da1c7c069071d0e0e02983828713014c1c4438780a60e1a103c051040d082e028820a841301441044127809e049a092c04f0249048e0278122871b01a41c6407980c601e2117c067045d0e4603483908c1718cc308452f8c5614ba2c4c62b0b11179e31d8b688a5318ec29445d38c76179a2e8c5d30ba116d62e985b48ae3174c2b845ff8c1a17fa304c6250c31181e312861289a7190426945c98c82185a1f2c5c907c917ee2e4860a8bef17242fb45d98b9217622fcc6090c41162e304858a8a6f187c29b45ab8c3e181a2c1c61f0b050ac631e82b08a5b18f429645878c7a161a269c62709a50f962fd83e48a6f17e41f242b18b560ac200ac537002914ce29980148a6314c400a452f8a5e0052296c52d002914a6294801480b302cc0268058975b0c340cb826b065d2d4e0288bce8c4701bc5a9439b80e20e6a168c4eb05a10b4e27582d2873b01c41ce43a180e20e82108c057042108ee037823a846b01bc11a423780de08da11cc06f047104be02a812e82630154098408380d6020a044c06b011104b602a812c859f13ac16742d589d60b52166c4eb05990586036816082cb01b40b2408582fe02120d5c5230a1d04ae02a8147025501660d580588b8f11e401845c381ae169602a812a8b3716942cd408580d602fc042408780d6021a2cfc4690389071e23481c68af3167c2bc45918c12171a1b1c26f00a2065c5dc86230b2218ac2e1435b86c6141c1ad45ed8b9217b22b9c63b0ae504a609480e697472e8c117420580a2081204bc44b012e2eb4303455d8aba025a29ac53500f52f5e14b80a88ac7187c2b14bd589860f4a5e9c06717352f462ed8540977b0db45de4b85970a025a5e7c2690c452f362ee85e98c7a17a25c5c0c30151155e02680970aae18ec2a0805d000a18fa2efc097171604922adc0970aae156c31d862b0a82177c02d800707052f2e04b85570ab618ec31585410bbe2f2c1c143a380e20e8a5e3c19700ca2f1a5e5c00700b90e7e03883c9073d2f2616d8548978f034416d8b9a978b00cc03d4bc3809a0e122b0c561012d2f0604b85570c76150402e4bbf809a04e40924bbd891e0e425ddc5450be52da62ab80968c7f2da410246298c7e18a42694b71809a2dc25dcc30d065d169e2a285a6971f02cc030c04d00c12dc601b80588b2b04e405982630a9115ae23183d48a9301342a486090b2a080c007800516e1152602685490ad62e3a5c2cb850411171630f85c496eb005404b8b750a59168630485a0976f0154203812c8baf18ac2eb45e58b92179229ac535012d15662ac809696ef0c3404b8b7702b12ed62e7834483572e7c0d54bb38a8a1542115c067045516fe31f85be8b3f187c2cf4bb18bee17242aa45cf8c62173a5d7c5a1002a18242994bad8c3e157229ec53d0bfd18c631986308abf157c04b45fd8c7e17f25d5c2a70585084e10982ec96c32d841604ba9854e0b025d3c5b50ba618e459c4ba580aa0b9409545ad854e16b25d1c09716ea166a2ccc63b0b312e863158590973f16042a2c62b0a892e7609c81aa9737013c04b8b8b024d16b616085ad06212e665b084fe8a9f18f42a74b9180ce01440e98b91045a163c5c4c63d0b352e165c485908b1b06e41b245358aae18ec2a6452b8b1a165429585350a82178c5c24b978ab6025a5c2cb8500b92e5631585de9727165430485e29723074c1024087847a021a5c7c0590006048a5c6c0770522153c2d2c63d0b492e1e5c380968acf18ac2b34b8b8ace2e26315855a970f15745a281228b5314d42d44b85800e0e125c1c06b010d159631d85649703013c01b80b3027216f602c80970b7a15025bfc61f0af12d365a6829096fb01ac0424b6f96de16325bdc63b0b1915d631e85748bb718ec2ed4b7982b6025c5bbc57516eb18f42ac4b738afe06b20b1c06d02c515a62b4861f0b252dc609180590aca2dbe31d8540968701c45a14b6d8a6a16525b5c1b908d9186e31f861a96d3165404b85350abd059e03681668c47074c101416781ba059a2d1c291012e168c2dec63b0aad14ee29d86228b7701b40b3453f8a7e16ea2d6c5ad0b7914f629e863696cf13bc27e4b5996b216f25b2c2a716c714041618b618c5e16be31f85ae96bf13ac5af45398c6214e42e7834096bf0acc16745cb86860b7c2e585b78c8216da2d6c6410b592d7615282c296b7047c16f47f9900210dc3fc456f8a7a15ba5acc6410c59180632086008b6318cc2d84b57805600b423e4b5589ea047c1ff4b5384fa08d25a8c28f034e0d122eac37d002a175431d8528969f13ac180831505992d362c6863b0b452d2e2928b49862e143a5a3c5e1168b187c2b44b4387920e8a5a0c3cd0151180e31d8602967f13fc2408b3d8c5e183e31f860e967713c42804b3989e6140259bc28d09910c3e1558325061d) (ReplayFast.packedGroup 6 0x10ac316872108820f5c3008b548c9f10d434245b380d601b462e4355947e28dc0b689d284b318bc2d78baa80532b34014835504b21a7c180869b060e193c15584f30d4a132e07b8b6284b30a6418b806b00de096412984ab03ca0c0426585010c5e183c2d78ba90d9616e436344cb899613cc35986e71752120430385b286ab0d54566464b854a03bc16145c180d601b40c44029959a00a41aac3550da116c618c806b00da28b21aac3070602196c35a82a506aa19e40778ba705850d5635a82a500d601b418c8b390c5e16bc51382c280532b140144115886a1b72014c301060e08f408a80190052194c1aa834d0b621704333802700320424035830d0d7a27541208a5a8b830d341aa802700320424035806f0b821acc32b80ef139e01d436c45c1804e0064084806b00de01b42e08a0f0d7a273c1228a2114ae291416d8215149517064fd8a6d15b22b6c16d824515a2085456545b180d601bc03686770ce60aac325866b062627ec56c85c1048a16c45d4466b847a0064014866793fa07ec520464b8c9602640e28bdd0d12047c335830d0ccd19ae04c807100de01b454f859f08522a8420f868c8ccf19cc11e806b003201bc01481fb0d2207a45038afe8ca70c1c1808acd0ca619dc33986bd174e2eaa329c027060e00641808109047a0454035802900da28043338a31146a278c4fb81350ca607ec33581e913f1199e1838301004e00640848a01045201ac18681570dfa0d2c1a387330cce1b0a399ca3d087a1cca333c157004e0064084823d00d600a433380ef03f61d240f48a3902da272a51ac241048605cc563821d158528c6035806d138e09041218a35043a28c2507c06b00de283c0b88a52947b01c4037806d085610a427184a90a4a14641b049fd80d601b4121823f13f9281e5038241160128ce038806d08a610a2500c06f146628040b6817114792806519806b00de273c0b58a00945b06e40c3470f8e1e10d43834a2781d20622510ca2714420d3451646bd96b61af432980f90cc51af607880ef0d792d6e325867301ee1a12510ca21138a05b45114a27944e0c3451044f589ea2d6a566cac50d3210f439d4ac5863201ac013801900da0c1c180810f03112906035806f00da27e456582411599060e292851e828b0c6c0a24115822a29043a5818308661a62371c31700d601bc3714a41804e317c0984a3380d601bc03689fb158a05cc51946e3853209622dcc471090105160fa825a822b314c01385a5022a052c0a481450306318c6304115804e16940988409028a101c62f8c53022a1b8c2dc852505562814191851e940b13cc29f46fd98aa29040b88a048b73314c0c1868d0dc613cc1558115014201ac19d86fd064a316416f8c55062216fc2dc4c6382ae01ac0368ac913fe05cc51b453f85be140429f8638983313ac60c4c61885e1a1262fc07100da0f9c2154183804e060c2d24c5d863206cc0c34c5b80d601b40da818698b313cc15583250b95315e035806d030d314e01385a518a619e40c1c06b00da05140a4818298a7009c2d28131081e314a62ac16b02da2752629c4390de9314603382610abd313e02881cd0a510e1e2438386989b03442ef4c4b8c3a0e8a624c0690782179a623c26f033e2e5a622c1cd03d9310e0608249170531061398247187f076c11a4c3d84ee30ee1a7833a987311c459f4b3d967a13fa31fc63f039523ee21d88fa986f131c61ac53b0c6930ce2e78b38980330041c14c31817e2772617cbb300ed30b6037827d015130ae07185ba985314b42a145df809e177a613c5230a35166e13082910b3608aa612c0dd0261308e159831d059d308613e833a983f11bc2404c1d82060b3a60dc1f5059918761f38426822703640b0410d8226006c086460b88fe182c30e45b58b6a0b02181c30305a9306618a850e982f06e41af4c1589e2304e28085cf8b9e0d0a608c1b701511cbe0d0846c8e2b1c5421d872e981f0a9c1894c0d83b608da605c06900ce1252318c6310c39302614c835c892b11c424a4add8796130255ac0510bc62e545b68b970016081253bc06b017e02a2537ca6f032a2ad2537ca7714de067456e4a778336065c0cf8a76956b06640cb8ab4980f153c2ee4c05870a2f465e8805c865f099419f855f0b220cba601c039070a30065e8805a97ff0f9c2124bfd81ba05825fdc0e302c11016202842497f30cfc0c8805897ef101c0984bf581b205dc0b04bf3816200fc1d8807a81cb05840b180e508492fc62a0805c97df0d3c0e545c788f6171a5f6c4f90a352fae2f2838296ef019c1358b7697d30c741664ba380ce09ac1868ba297cf162c2994b6f96de08125f2c15103952e4e0e68b7116de080a103cb93040d2f8e15982cc97c30eec2f34bdf808e2e0a5eec4f70a46115428f4bdb80660ec402d8bb300f12f660a381c297ab01540544bcf84da2e5a5e3c5250a390566186819702b12e7e1b3838296830a145a04b9397260e1a5b9cb9f035909461d88078849f0944127850e8bf3179c5b944bb8bf212ea5decbbd06752f16203812e81f703ec2b185309787151402e4bbf867613dc5dec2850a35095e27b851a84a7095c2868252977317bc1e84b91817e2e0a5c6c28501512e16142833a97030cf419d4b6989560962320c1990bcd18fe19d82850c77148c27b84550a350b2e02482ca85e7)) (q (ReplayFast.packedGroup 6 0x10ec4814823886a10dc4084817904610ec40b48e9920a10d421b88e8920b249421d890498eb10dc4724b9183520d12479c1851722062246fc8f311bd31ce146853898e313cc27788528d97121c365442d885a1c8a637c12d05d5124e23984b10925315e04c81cb18ad31b604f845e98d7140441bc4f309e220da634c185031202fc0e547e18b4a102a3d2c7a5086e10e43df47a591fa10fc3f047a18f42205c21f87a48f4310dc21c87a0922710c43dc484d907610c442647cd922610b421987cc9227244c21c87ca8a7314e427f4c678862228248bc9170862238a632c9150862238259ecb3d0ccd318621888e891bf3184218842d11bd318e4718437123d318646e84371225317e410843110211f6e21e87da98bb10bc21d88f498ab10ec62a47db885e10d43ed4c55885e1fd240ac42f102922061528880902b10ec40a48f3885e10ec21a88f298a710fc3f94c51902210fc3d147c788761f1a3e1c43b0f85313621e879a988f10ec21e87a0983b10ec40c45c98b9218b259fc46f09de2cfa5b0cb611671301621f88e0980710ec3df4bef83d22fb615282c097cb0f2c0544bdf89be109a3dec7bd17b61ee421b87cc97b710e421f88de8f7b10ec21a843d0f792f263eb843f11d111f6450843f0f690dc61b8847c96c30a945b04bc789ee13a23d3c7a70a012f0e1928c32974f05546074ba3976a14025ccc5250a352e0e23984ef11012b1e2778ac70b692dde5b085028f4f1e9c3174b7389aa143a5b7c29d04b92d6e5328a3f08c6299a35ec0b70d792d560cb8b769693065c5d14a5b8796296a368c0b70da1175e1b485d6960301446234aff877a189a54fc4f1153d01ee0618bee807b00f403d46af83321aba57bc03718890e1e1e2838684a302c41284af584ee2e2a56dc0b117b515ae05d856a8c3f0efc30f4a6d876e29b2568c31d18390d5e23583568c2302b430846638a4a2b4224cc1030cc5007624c824b15b62e0c00e801f046e029c1ce452b890e14aa579c06500ce303a56dc09d013e08dc017839c95b30f3413f80a895a30cd435a455b8ab600040068c00959b13dc5e34acb8bce00341c14ac78c621402562c0b50a5518fe1a6863e95870f2c555c27f093e1302295c7330a55187622c861c9543148c28f47bb885e1eea54fc3d908011eee21e843b0f7529fe0e6826f040529b61b483a50719296e24f8c4a94af2fb419d4a4b81ba2e92520c52506bd07be0e6820303de161c2c7453586ce0ee41d8803f17e614d42a8811d172a0e0a335c1c50cd6070a33cc4ef08de19e427f46c3890e1b0a3b1c42707450d5e1ab8762947b05d40d64a398842059251ac22b0b423142518c2d7184116260ce83fd02490bce12281cd04c60bcc518833d0aa216245d08c4504060af416b83089463091403b4a2d833a048a513c34d06752886330843b0cbd283e1468344830306042874a01831e02cc500493b8042005c275893b029e043a503cc350989280609c8b7300b501ee122807a93fb18d428149fb85ae18aa4fcc1cd040527de0bc8b7c93db139c270840a93c7074c319499d844226724b3c4f312632e645ae43ad93820eb44b349198d7e241e5d586f291af127c11d4869867e21a20ebc1d703aa134a440c4fd09a618b2434c51912e920961378bc88f4f16bc162476381362f923aacaab02722bca3a8c2db06851d361b6838c8e97065462647498d5a1b340f4875088ff11bc23f425984b2140a39dc09b0266072c38c473380260014602471980aa1c62394c5410bb60e0a392c367180516c62d88c1e8e331c1c38c897300aa1c8609a89888e33015438389948e1f008400b810b063a043a383c707027204ec5154707947e04dc53f4569841615a409346fd82722bda344c5af058519f633e86888deb047c37446f180aa2ab44d8813915e91b9e02b805505660bc236ec4350db51b6602b8055066a0baa368c5470bc20e0c003805a8d97098c319452b8a5608122e5c195032e172a363c4e309ce078a361c27104091af61e88bc30be5175e1db83a5071a0df42eb85ea8d6b13e428e46b38a5e167411646af883e057234fc1a90d37173c28144cd899a1a46447843b1101173618f8187031603642dd44cd8d362f7419184550a4613bc27884f3099a1a7c30e8155062216fc2e686910e5e0d0a352c3cb09360dc41ce469f8d3e10c421788e68d3f246421d88f88d3713c4488843b11e11a660aa83108d2324c45ee8869066a235a346c68d0d221d5407b87ce8d2303bc07c878a8d1b1d8c3d380f110491a26324866101f2194233ec67d0ce203dc340467d81e203bc35d46798c5e183c23f467788e211cc483467389f613a2335c5271691199e238847e8cc70bec611418389f20cd40c146158a1a061c5ef81848c1711c430584908b6b12c423984908b6316d430a4029805201ac037829903ea094a0abc1f505a900a601481570dea16c433c843d0de1196e5b7805c82af10d437841158c020ffa014c65b0b62045401486af0d3201ac036871900ea28cc3a5815713fd196e08a874d086a1cea32bc3230a39194e18a82cc8c9f193c4f983a513d9193e1d483ad157116ce1b68b74885706fc1b24115822a10ac2d9864f087e1c1a327c115085610f42d9c685087619f2215c5b10e5210ec387411588720454038806d0c9e16cc21a842d0cc61c9459c8c5f0852) (ReplayFast.packedGroup 6 0x234108808d1a4e274413282e2824f049c5a38238811b273413189d1004e097c525895d04de27540108af5139202a44ee8269139e09c44f08095011a00ac49f823b0c460a7419d82bb0a3210244ef80e1138a1c9c4ec4a4b939a09c44f08269139e097c01584bd0475102628a849d09d10fae1dd8441127e292c1728ba5138e04bc06f83eb07ee10244ec84e914b6276c20f82390bc216ac2274a5b974a00b4172812f1496296c4e88c4b13c209c410b89cc98970f2c24d8c4a94b7099c13089e114b6273a697c487070934b62fb83d09a5702dc4ae4d29816a2572171c2e313a9349e10b89d282a302dc5e041238266048c0c781511391349617f89d29a47030c5ea4d21876e0da41c7456984322742105c9d10446274a007c30d02b900260cd804f05b600245cb8b9b1742003c10540098012002c2b44d1f850234244e64ca381be328a68ec9dd077227625c0c133027227fe2d289c4847f098411f8b8113fd34461fb83fd1a2108564e982151395346e246823a9a3305a40b04d17832209942f3426b80ce09ac5cb4bb782922eda173c9d305ce271268acc3112ba344e01b8d0e9a2304c44e24d0f816e0172149c23f0525343617389d285c70b8c4e949e380ce278a685cc21139d3426682895c9a0f004c3614d05817a09c4295465b8002002c32d4ca9828e274a313c9d104ce02f429589cd0c4e08544e9462793a2130c1dc80bd139600dc02e854b0bee189c21b83d48437086c4e94bc5978a18fe0a589d2828f32a44e4812b028e037409789c7032e27541a6863f1a07027419d4ca9831a271c0a58ca89a031b0c4ec4cff863e188a5cec31f00fe062a024c2cd16be0124085479f886623d21aac79f06a926be0598b9c8eab1d544d74ce7874a339a471c43d087e238a5accb3916b20c3a0a2c06b00de0512523c2430482291a2d9c3bf0b65302618b8c0899fb07d45ed4cfb863607d412a425788b2095a3ebc42108bd07560e681d50581133e26782c0802302dc00847a98fae03dc3d44cf98056084267bc43711c533d62928317066a302232bc341095e195a65cc3cd197106be23181ae986b013405a82610ab927fe1488b708f3f30d43cf89fe99e7036406d842697c70be45f14c3582e627fa295c3c50a552b26056805c940713041e6851e93ff280c0b589fe8c7b0f1431e479f82e22b22264cc350991169e218879e8523169c1484cdd86da0efc1c2475d80ea1d72657c2ab062125c666e8caf12e1166e0e7823f0b35168e0338261047e168a595cb0d05b62caa678c0dd025933be55a838519db0034319c0130c6533ae027805105c114be2b3852f07c20492674c453084d1a2607b86888a7b0f6407b83f50a7a2cea673c3b707a533963fb8ce3886a1fca07fcc9f006203fc1674cdf862a337a670c3990849337e17b8be297ff11645ff4ac584c62b125e0c04d1781319e0ad8c6700b508e61df836d0705078611c823503c212821a8c3510692143a66ec13b027228a266dc0b500b933662788b64936b080424546fd95621bf44da4cd7878a073431e4cd5886e19ea669c43508721a02668c0f916b932ee1528cba999f0a9c1884ccd8c6e2d9a665c0a50146125c2604cc98e1a10d421b8702998f10d435d4cc5886a1c32660c4f700aa0f9c66144fb89f63302661c459081530d661a84fe99830be43734c4f854e134a4d8c99f090e26c25f8c037189e2fc265ac3c30895326e1fb8414985330a402e4c0187fa04e44bc472787fa000a16ec2ab064a0b72386c70d08761c9a368c1350da12f6e18e8c9a96d7149c5b547db887a2f6a3e6c7db0f9900f6057803c85e702b41794535809e14d25c3c04f170d172e0c685ca865f0644197463d890e18f436146d1831e0492008c03900b5000e09c86d1168a185c00880031801306e2918cb4940f281c5b348558636306a423c8550876211a65fc4af098932f60e08cb6997703bc5b14cb984f22e2a65bc337015132d6229846c96df01fc5b74cb385de085417a4cb18782107c3a647218e42229421d88b2995f04ec09a8986841b139426e82ee83c708340f14c678aea150a4cac2bb0b751c862178c668e0f1c1c4ca872112e532b611f8340995710d421b88a0992b057c64a467387ce19ca128c03f04a132a606e85a4824b0324092436f86de0e6a653c12d05e11d2e1fe874a994b0bc4651c0e109d132860808030993f0ad415b8030993b0ae415d80309937040c16a455b80a6156a64cc09f0395325e15d82ec9693074c5a445cd982202a403f85cc992b0fbc2134c9387da0e722e0c0270b8132466128184991f0e9435e4c8d88e21242645c527095a306262ac1e918a920fe217843b107d2dde0f4860796ee133c3034c898ff6318621887f298bf13c429c48c1990a0b32414c3db07b2230240dc81b087620a248dc81518bd170600c810f0b812086218882091f711045b5484f909e10bc630484f91f6246a420c84f087621021cfc39f0fc1321e21a84371075181e3038480990b07cc0fc80309763321448e48e1886a23824fecbb107a1181e30389fc946b098451a488189e62202642c43b11f9320e2ae85ab0891320615282c381ee0b0a63fc15503092e461468b9091c310dc4704c7d97de1fca63dc8510f16047c4854c79895a143a0c3c185030e011c0874c77879a117a492c3e9178d241614684c69207))) (q (q (ReplayFast.packedGroup 6 0x63c0cd89c913aa146414e809f02b2277c234802b0422198c69281ca853b276428c89e10042009c14e43a387921f5a1c8c15913be052c4e3802d00d2276c1c4c3c9070b10841cd432f970e0b5c108415982b2071e10d89cc82b3296c4ec81c713c2121c00789c5033a0ff40468158838f071c4e8800f138a06744ec83fd011a031c13c8a5b068e2e6c19782d705b6272461d89d4868f00ac0338069139e235c4ed432f94b6003c4e2819d13b20ff404680c70bbe04e44ae41c792ba34a400789c5033a27641fe808d0056056424389e1038e019c03489cf13b60c3613f88d6838f003c4e2808d033a274c4ec83fd018e177c5cd813905ae0b6c1c289c882b32ad467683888297052c0e389e10436273400789c5032a01944ec808d018e0084013827914b6056405480c312ba27244ee813907721d2c5c389df05b60b8e28c89d482b3071c4f0800f138a065403289d9009e02341da83cb079a15844ed89df0bca05620a5c1c713c2003c4e2819500ca2764027808d13a234a417185610bca052c1e583cd13b6277c0acc36d07fa0e0a0a5c9d11a52003c4e28195011a019402782e30ac217ec10d89cd02b2274c16d89d505ae052c0e389e10a32277c4ec800f138a0ff40e389e1032a00b449f8511089e105c20f89db0746125c19d83470a1d0b8e00789c5043627340ac82db13aa071c4f089d9078605720acc9d10296086c4e689d9001e2714010802702b20ed41dc80a9186225742ca89c882b327440ac89d51a52071c4f0800f138a065403289d9011a031c5cd83fd02bb14644ef4159829634a40e389e10436273400789c5032a01944ec804f011a00ac68e85590abe18640ac85e90b220fdc1fe89cf13be0b8c11d848d093e276c1b68391082e117c2348331067e27220a5cd29038e278410d89cd001e27140ca89d9011a031c01680a7050a09fc4ea89cf05b60c340a5815902ba0efc20b89db097e0e8a0e3ca5b13b20f1410d89cd090e003c4e2819500ca013c046855f0ac22db42f281c70d86257400980050712047c2de41c793b20f1400789c5032a0234032821b139a121c315415993b2003c4e28065032a031c0468b9b07fa277c5c38133009e157c2c885590aea05641868bad02d20cbc19e81c713910f1e32d8556870b27541428a26845f08bc02e427399b608be0028202842b349c4e6414b8aee2e840e9814785b6080a007c9d913a6052c007821513c20a0c4e6814704fe273c04e827913a20a144ea8b5313a60b5c06e89c7061a34a409782211396166c19e833f17ba072c4e44147801e08544f08283139a014406e89c7050a275413f89cf061a074c13c89d11a52051c0538065011a031c016858f17422e242ba8b97045e05741df848d070908561e3858f001e08544e88275139a09cc4e781d31a010f1e06e89c7001e08544e8827713aa09cc4e7830d04ea27340e98147014e0234063802d171215d4117815d091a123c1c2c4170746276a10ac9d9070a27344ae804d01ba271c007828113aa09ec4e7830d1a52027406383c516aa05a410a833d067e27245ec89d2842b34a42cd8214870b34a41c289df078e25740a3805101ba271c032808d172e2e542af8b6d13b2121c361862b0026001416b83890b7a0fdc099812e870b292c694814701ba271c032808d13b2121c1c24147801e027406e89c7011a0084013808b0332065c4ef89d516820a044f0895d139a14ac4ec400f801e27840138021028e02a439389cd011a276405583c18a5625721c2c62b05ae2f12007c0270042051c05480ab001e275439389cd00a203744e3806501c2037c046802d127e145428c84e913be06641c289db0782107c2b085ed1a6213021c2c49b0ec5051e4ec8727139a296c0a389cf076a014406e89c700ca0234063838513c20f341e589df13b6066420f836d0aba15845bf85ed02b610fc1c6438583a60ed406e89c7011a1b0c243859713c617940cc838513be0db41e489da828f003c4ea841d13a60b940a3441d876a1c9c4e6805101ba271c032808d0abe2e5c2b08b6d172a17b417189e113b2121c6838385876a0e12171c3b500560f341e589d913be276c20f836d05c5003e39389cd00a203744e38065011a031c01581970c66296c67c8b7f001e0ed41e683cb0ac227644ef89db0bda107c357836d061a27ec1c8400f99f22dfc3198a5b01ba271c0cb8727139a038406f80c7005a00ac5d28d1b083a276c625823b1686273c20b800e883b18cc68d8a5b01ba271c0cb8727139a037c0708ba519f22dfc063802b093a08ec4e7830d083a057224ec051127e123428984e9093a2d2268dc63314b603744e38065011a065c39389cd00a200b406f80e1174a15842f68cf916fe031c01589df1a36276c20f86af061a273c11d8d31891a0e441b689d89a37271c3b18c4b80a2123424f8b499692273a5d2cc4b174a277a625c93f13b2312c1df89da99f3296c06e89c7032e1c9c4e6805100ca023468e855c9897130424d851309d12e961e189d88c6718cc52dcd2b13b927ee246823b139d18ce4f080dd138e065c39389cd00a201940468a4b172e2e544fd83f713b2121c319838893f7292c4ec89d313f6052c09749fb8e4e273424380dd138e0194046819713f5292e1e289d88e4f343467c462792ba102610c862685c7346c1c8429d9716189a046c25f0056) (ReplayFast.packedGroup 6 0x66c2a08b7b0406274c0048005015625740268139023627242f3834d0189066e09189cb12ba00dc00280ab00b9048e11089d2818b019c00589cf1462080a030c0090026271400280ab12ba030c4e4818f0a92274c16b834b00c2019c68540618026271400280c31392063c055895d009a179c2a080608013004c4e28005015625744ea819b018a274406189c9027200242b480c5800a02ac4ae804d002627144ea819b018a179c2a0812313ae257401c800501562574001815d00b630c411740c5802627144ea819b000a02ac4ae81c9139230c410d89cd05b603120e4c95d00ca271c0008013138a000c09c8d1917f1048e09181c6825711a41d14123802627144ea819b000a02ac4ae882505ae004c4e289d503360014055895d0272272461880c593ae00e40ae8bc10a82002c5bd820280270014055895d009a000c09183f70026030c4e480c50bb634740958b8104ea274c4e682e513aa27640c8826f159504ae0e489cd018a2dec09582d716a6273c30180050026030c4e489dd02460fdc055895d1882272c5c98a7f1a3a024413889d513c214644ef846308990726686812b802608544ec80c50bb6001400980c31392277409183f70156257400183b9070e08e44f089db1586273c134855b03260722062c013042a15040028013018627244ee812307ee02ac4ae840713b2277c1dc819300c2082c099826f13a60fac4ea401393b2048c1fb82730a82176c4e8827b139a098c0028b7b0006277406283b90706004c10182d70256274a139c00304e618fc2d2427393a209ec4e6812307ee0b5c139840713bd09ce131895d000a0f0c1058193139230c46878273000e2fac2cb420b800a02ac4ae804d0416277213dc0030c7e34342d2420b9796000468741238006048a002c00513b1057601c8d0e824718fc096411b85ae000c099811b13fd00164ee820b04362734131895d1a52341409183b913c209ec4e7806f04fe02a402a89c502ba00140348ac313b5001602685e7172e2f045e5854117420014030811f040505760cd815d13a909ee10d89cd12ba082c68289e10246000c13d89d5050a09f40ae89c517aa01b44e38199031a277c5db89c882bb06740ae427d843627340e980670772257410582631a52013400185e7172e2f2c2a08ba107ee01841018133023e09f213dc21b139a074c03383b912ba082c1318d29009a000c13d85e7172e2f2c2a08ba107ee0184101813305b609f609689c484f70ee44ae820b043627341318d290006066c4e2827b0406165c5bd854119b601840038133025a0fdc5f5427b8336271416b8ca8845f2e044e4415984ce2e5a091c9d9139a098c0298d2b076a000c68489e107960f344ed89df00d20db4091855f0bce2e5c5b68541172a0e0c68882d705dd048e0018193033a27244e2812312ba08e42f185e516da152c030822f0266056213bc2ff06b509d609c82e683932fdc4ef415985ae16920a5c161138d048e00183f7011b0524096400f83263122004c8251399000e01689d90296271c00183b507860efc13b89de8007277452d812313b2003c4e280091392000c4ae4009801207244f0834702b2277c52d812304ea27344ec800f138a013c0468021004e32e44ae89d1179609ec2f185e516da152c139811b00c109ee4ec81c913c205644ef8123079a052c4e3802d047209de1c289da8393276413a89cd14b602341e04009824609d44e689d9001e27140468a5b03922784243800913aa09dc4e88d1f13b907260918275139a003c4e2808d018e0a1413f89d5139e066c16d8bd28247296c4ec800f138a0fdc13a89cd02b2277c0a589c7018e0084013827b031e066c09089c913aa11a428c895d074627844ed848706da07244ee8d050c2627442f08b8b069e2d1464c812313a50726234809d014e117c19b815f039109ee13a89cd13b209ec4ea829d04ee09f414289d1139e278403381d30d950a761718347053a2782171c00f138a0b8c08f804f011a2e5c2a2806112b90b8e13d89d502b2277c171851913c109ee00789c504ea2734027808d05b609ec17189e1068e2e5c2a28ba105df08bc4ae42e384ea27344ec808d090e18ac14ec9d904ea0a744e6427b84ea27344ec827b00ce273c13f89e1053b121c38a427b84ea273400789c5009e02345cb8ba104f6278413f8b53139d09ee4ec808d090e082213ac15913be0a7413d89cf05062784033808d04ea2744694800f138a013c14089d5033615842f682ef0bce15fc2af8591172e159c05380c705c6272419f832f0c2e2572197c19b07ee117c23081b1023e0cc2177c14b138e276420b84210c3e276a171c29d04f6273c033808d04ea2744694800f138a013c14089d5033615842f6828313c2029c0ac89df0296271c4ec82e307ee11a41d1845f13b6105c30f42e3853a09d44e88d29001e271414089d5033609ec4e780670506029c04e815913be052c4e3808d018e177c099859f08d2057c0e58acd08bd0a760ac89df001e271404680c70056296c14e82ef13c20d1c10882d71736066c17142ef93ba257420489d8853b27744ec829d0c4e278214ec00f138a0a7408e815913be296c0a589c701c6013c0468021004e00ac1a383cd0422179c05485410a3213e465982ef1396085c68a80c4853b257400789c513ba05644ef8a5b011a031c0158391065e)) (q (ReplayFast.packedGroup 6 0x15400b81330042043c38381a100ae0f7a216c055002e04cc010810f0392103423084f3167218bc31685af0c02320435f83d9023e0ffc556898914560f0c07a87a88607045409986f900ae015401080170e721aec08786450e0e1cec0d0840d03921c7459d862f0c7216bc2e8834306460bac36d8b5d023e0ca40798aad13122a4c1dc830287bf1ac435f82eb16760c8c2e7411588d61edc08a83df0df61b6a1efc3df085a110409987d708290f7e02a8b390c5a180427981330dfa10b420a871d08a6047c39183df07fd10b62068cc1085a1c3208ac7b708d6015402b88250dfa145c17587c70229145e2358055104a1bf405185170dce0cea08ac133082a1d9c2298501085e1cf431686e107b2047c08a4825826611ac3e3841508821f5e291846c8f8f1034662446b88d61ede39c843b0e2d1ea621d86bc88d711ac07481a10df21ea43db84f30a0218dc2b7813d023e2f0c37947b7813604cc20681ca8f53068437c805700aa1ea43dac6db08761b52235c09b0266070c18e81cb18460b3c234846b09c20cba3d4c2eb0dce0c8c2768c128f270b6c619475580aa1d5237dc4f90dcd1be637d843b0df11d9e27884f30dbd1d8e65b838483770c1c0dd474d834e2e8c05a8142892312c424884c48e970ea4308406d80da02a2057c0af142a02f450840af815e02c4592472997320cea093c3fd024d19061ef88b288bf190422f472789d2193e1f7864e853b06d414e464f87da00c21a5c64f069627c41d88abe8c83148c28e4631887e239a2f3c3bd09860f522cdc4ef09622d9c2498b3f0ab618d42cd853b017a13121d5c60f0c36199c1d585b48bbb295c29041d383a609a4116444580ba165401a800282af0c6c0ab43598b66301c5f9407b80de2b62007c00f00f6299a123c0650c8101ee53283bb00a229844b980b700f629641318d0514d2297c1b3803902ba0bfc35e85410a8a1114624863f0c62298a03dc0b70776014406185e707a2118439487270bba2e542f285e90a9601ec515819d06b21584580825f04d209c452e8a5514d20d3c12381cb149204cc5b843598002017203dc0c300a2251c0a4807b038a072c52e8359033e2c04135806300d229540018a63003b00740c0472988c2030c02883f707fa11142218a2b011a052403d80c701ba071452e8a3702d209bc0328b788bcf01442f985f10bde2e542f4872707ee0ff4515808d004e037451b80650332179c12f82711a4629a41e58cb114c51c9e5cf8a5e801f299c53283bb147e2d6c05d83d10be217a4007825f04d2098c1388a5514b229a4530824714921c9c4b9424783b6091c11b8575091a298c1b6838e8e4f00dc35e400f94ca2d6c53383bb147e02ec1e885ef0be62e540c98051001e179c531800d0e4e29a46978a608e4f019c318cac314a9003e1db80bb001e2ee2295c0ad0a5512461d2849089272d9c31884928d971e7421d879a8d5f1abc5e446c388f20e6425446af887a1f1a344ca470005196e28e8cb90a3d18fe0338261172d18ce2ef8bcd047118ae17c8c228c4f08cc23d81e28c4b13e42298aa082530aec094461f86ce0bfa30ec3cb073503e607c8433087e229222ac455177d07de0f881f70061186648987ca81f31edc21787b481e303e43d480f101de20aa07cc7930eae03e43b34617864a32ba12bc3e70a16141c22c82570c2e1a94212461787ce18745fd8bc68c27037c098414784de051a2ffc067186917b618c8b6e8bbf0efc3a645bd874a34822d9c3b9173d09ce23082728b3f0c1467e459785fa33d22cac0331591164615d8ca48afb02fc4fb457584fe127c6064569851612d42634567864a15722afc11f04f90e1629283848abb0aac27a455b986e13fa2acc0e918fd155e08e811916e9154e2ff8ccc8a930c8c34d451386721ad2288c3f30cf114165908a1904822c9a267caf9156604e44db445b8152116c25e8b98893b13e4653448f8a4e3062240cae5152604e44cf444f844a1136140821084270cd41094385870a147a0ddc1bb07211076155862888130ee41e943eb83d2183c2d784cf09010f1657d8b0305b62a2a1e0c40719e10e4614f8364870f063c0d643858a4a0d7c1ae8cb90a390d864de83a913750d2e3278ab6868f02740e14331817e0222197cbbd0a3d0c0e137815085ff343c1dc872885f701a42d942f789560a82177c30517b50b9e18d8c9f05a50b9618a830285a30acc17d810505a10b8e0d2869a853b0c7c0c2427d8a0604f42b7863684f70c6c0fa8be284270c541598cdf05ee084c1ae4275866a2f72139c4f109de13cc42f8935125a148c22a8bdd03060c8c465846d03421a6a11fc43b11ed08be016801f0211086e038805705062f9210ac071079202a2105c5050a1a0d720e4caaf14ca04dc4d941c78a4e0c6460b419b84d2278a0acc4b10989054e25584a0829732440a9412388e2220208dc2a50d1218bc59d40c589ca137417640618776067c2f3401381720562004c31906c1001e1dd80b10752107c0ad857d16fe17b42a9838d000e01e2002c0bb17c1000e0e389d30006098c11189d0800734740e38009002627144ae80030246272c0cd85470b06274c002833d069a27240c789af0c4a05a4032814a800b257409189cb039a0014055809d0012066c2a08b7b04060b5c062806113a208fc68540c58026271409189cb039a) (q (ReplayFast.packedGroup 6 0x18b42fe85b7011e03dc35f82f90dbe0b74379408f885e11243028b95173e0e0c1ee83f4800f05a40528057004a2c644d18ae9026e11a45278b1b02ee05fc0ce8ad5141603442ca80070a822c5c2b980878736105c0ad401d80ae00741dc83bb13462c6c09c846915d1007602b89a7163204e41e18aed08d22c7a005c05700aa007454a800b07722a5a005c05700aa00744c1800f0df2023c0d383df004206a409d8a2505962a2401b805d0a9617dc2a18587002e043c15e81a30f6e021c27785010c6a14ec54b83d50ad2088c5e08a9100160a340f6408f8f6e1be404384ef0a0218e42e886370ade18d429d805700aa00744c18a9501d605a41ef809b0096005c53d813d039611a401a8461152e2a6468780b7077215042a1854b0a9e17dc1ea8a0f00ee15a44f382470afa29aa043c05700aa00744c18a9507be026c04380cd14f618dc0e5856f08c22a5c09e872d077200d43d4408780ae015400e8983152a1be43db83df001e00840d481a7034604ec3868a25081a0b2c3a0872d15122cec27883d9006e18b4217805d0c0215041ff86031969007637c87b7003a02d404381a90e1a10343a0872d167613c41ec862d0c022a7c1e183fe810f02d40478095010e007437c87b7019a18dc2b7813d006a01742a08b7b0412316437b40cd8f6e0f7c04d80550042005c59d8b390e821ba420684fb0e5a072c08786c901ee288a05ac087003a1edc1ef800f0136015405a80cd03962a0c5628a7d043a29e40e6815116762ce41034151976a1be2066c01d010e02d437c87b7081a1d043968b3b09e218b43008a9f158a2e8a05ac6f90f6e06a40d381a30e1a0f1c206826f04c6317c3a04087803a1be43db8055131a02d40d4870d081a1d043968b3b09e20f6431c862d0ae2180409f83ff01d20f0c04340b58f6e0f7c04d8055028226042b881cb0c72103459d8740810f01544c6801d01d61be4051809b004606840d381a319de066c1378263130a262c4c38cff0492062a00ec6f90f6e003c02a84ef0a0218dc2b7801d034206a43868087131a04fc24380e91322088c4b8833f0a46262c28c846c810f1be400e81a90e1a10340d181a70342003c3db84ef0a0218bc30783df00aa008409d80b50302021c01b8039019a28bc1658a8c819b1034242838109061cfa043c70d081a1edc37c84ef0a0218d429d80eb02d201742a1854f0b0e0544066808704d20e0460d873c84d30f7c00780550042005c51782cb021e2a3415e8c44810f026c00b8086830313bc280862d0c0210bc38e8381088e100a0a8c07700f2103402a815107662aea0a8c487070224143a140cd80aa27bc1dc89f2816b003c3db86f909de140431c85d10c6a14ec075816907be01540108017016a033402e85430a96153c2c385f702a20604134800313de043c24382bd15ee24141ea89f284d3018c1798bc104de0d020c0c7b70df213bc28086350a7603ac0b48055151a27942438077151e24141ea4151801e033402e85430a9e03ac0b483df0df2015401082cb00060874031807714520a245e040cd87be003c02a8021006e00cc00182cb13c902d63db86f909de140431c85d10c5e17f430780b5090a054400080370072120c066804b17961cac1ec83f482a31c3420687b709de1404316860100ba1504301815117821914323842f07b2112c1ff41518f6e1be427785010c721744066c26f04c60d0205ac0eb07be003c051809b00aa008451782cb02fa2a34538803700ca2f041318269154a092454e401d8f6e1be427785010c72174431b856f0c6a14ec075816907be026c02a804b002e04f40a08035003a2a0c0e5846908c22aec55e80b70776343c2a085430a96153c2fb83d5141e01dc2b489ef048e15f4538401d87be026c00787b709de140431b856f028204f401a84850cf6072c234862d0c5e03ac02a804b003a2b0455c83c306ce088c553826319b602d42a085db048e2e7c53a83f902f2075c31489f3019a018c294401d87be026c00787b70df213bc28086370ade050409e8035090e19ec0e5846108d20d5c31c85d10c6a14ec075816900aa005c05b83b91a1e1af42a085430a9616642a785f707aa283c03b8569003a0d2c2be8549030205422a4c06900ca29ca0c0c7b70df201542a48a6e803b0294012839d003a12340e9401d80aa06044a989f5003a2a8a0c0c05519962b0c4f4894f030119ee1ef80a500aa00945438a8107720d9c17f83f7082a118435e83a5150a306c1cd467590d225c2075c0eb081a1c3421c80eb081a335438640eb81d61106220868081d70f7c075843d0cc103ae04d83df0386008400b810b0df2003c02b8055034a10f439686450e721c74277867514f626045418a2306060dfc0758bf1044229e233ac6f9167618dc2b7872d09de19141ef8021002e042c04d81c3001e015c08f81190db60be435d867d0f4e1d344b68a3b14860dfc5f84649864a32b4187451789de12c42ad446b887e10c43454441887619ea08ac08b00b5003e007811507be1982216c65f087e19221efc41319910a8633a843f0da9092612482a0860702cc05a8ba2822b003c21a843b0e1a104c32f400f8df20154010801702660454181810f0e0e1cec234840d001e1b343a280f7145629841fe8a66801f015400b81330042043c206870708d2015c21683df01ee293421d800e87bf) (ReplayFast.packedGroup 6 0x19a432881e90105005e007821f002e0f7c010810f00ea001c14c805700aa1c640e4834f03720bac38680950e9202d427e862f0b5e03ac663800f000e0a641ef82a5014a07a435583cf0d4103ae35886e503d21a7204ac05500ae001c007801707be00840878719069e0bac1e281110dd5020e00383df0cde19445b086d90ca901d603a8cd3081a1c3203ac00f000e0a641ef805700aa008400b8095021203ac08e81350e320d3c175876700ea1a7407786a680eb03ac02a811d00ae001c007801700420f7c04a8109026a1c641a782eb0392026c14c80830cfa000c09e8075076219c4343853d0d0104f638486b70daa046c3814135823a03ac1ef8095000e1b6433284f1026a195208ec3df023a10b209ac651054a19f45b1411d81d6001c17e8767012a0a84077868719761afa077c0ef0ce2046c34040ef997610f435d40eb802e00841ef80950212026c00780070532020c33786ad0d2e1b3407780eb000502560078007062a0c0404a821f05a9045e138852a81d701d438b409587be008400b810a811f0d9c66b40698a4e06fc1af400f81d602543db8007062a015c180822500d204640f2808f059e139c5fd8ce909fa18bc307800f022d046627686e70169045e3478c1f0d2503ae04a87b7000e015c6628301044a1cac39681e5167d02d627984ef0dd102563db8007012a02d417e86b109e614043168601060e194435d8cc5000e149c279840d0d761afc1ec843d023e19c447d83fe816b015c11281e50d8a2cfc36440958f6e025405a80070b2e015c36d80eb044a0794088c6e5167e1ba2075c007060e195407b82590d9d02d600380b505fa1ed2066c1b9183502d602b8017004607ec11240a5816a1caa04ac7b709e614043178095000e0c6431a853b0c3616fc2d7860f014a1cac39a872d17de307c23786a30cf2079438184910e6212ac12a86ef044e1074607843107ae055421b872319d21c32052c4f30a0218bc307843b014902d61618668814b13cc00380570e261c4460f81e5044a0c1c32f80f716ca1bb204ac4f30a0218bc2d78441054a0b043258cd103ca001c02b8661060e0892047c0070042005c29380690222042c18a842a80d3149c18c858c809703dc5b2402580aa27b200ec4ab0945003e23584330e15002e2588904800f001c1ef8a20800f3324206804b0e82001c00780eb0f6e1be4034862f0b5e009400581350e3a10bc48c82f90dbe080416c82db022e13bc09c81a3034e18e42e885bf02d20f7c05180210de60cec187831112ea26e41a0815b0596121c24285770af6266c3148b950b520a4c1ee801d140d012e0058025026a1edc007811f011e012c66c86ee811f003c005811f012a10ec04740958f6e13c41ec800f0df2332420680690c5a001c31785fd0016009409a81d707ea04e41ef80550042005c087897918020d9c31e897d12fe088c33a408f85f21b52025c6db05f21aea012c00f0f6e332420680690c6e15bc31785af0016009408f808f0db60be435d804b01e6050c01b82c48097001c37c800f0f6e332420680690c721744047800b004a047c36d82f90d760d0c31785af03aa051c2c985c50b1e0d1413186450e5a046408e84f1009614b41f084750c520a9c199408f8016009408c811f0f6e13c404a800f0df2332420680690c72174431b856f0c5e17f431680eb000e012c1ec80a5026e03dc07a80b509d60c74047813d03ae051c2c78151030214b41bf899706ae143c06680a300460a8c18582d3135608ec2558c3e83030be43214151828e163c158826f0c5211bc24281ef133904f6664840d0df21edc2e78068816b1be43db8cc9081a01a431c85d1016a0d0a066c4750c5102d637c87b7000e332420680690c5a18bc2fe86370ade18e42e880250016047c05280f7064602d421786c0816b0f7c00786250611029627880a5028500963db8cc9081a01a431785af0e3a009435f80f7120d025600787b70df2332420680690c721744003800b07be008400b810f012a0be43a886de812b1edc007800b1992103400b83df0042043c04784ef01d21be403486370ade050c31c85d10c5e17f43168007023e0254052cc1507b209bc0eb83f504060d1401c8b7b0a82336a047c74105f21bd2034c501167613bc3a04025800e002c3db800f0df20be43c986de803b0ee41c1400787be1be404d8057000e1c340e581a915d2264c5768ae700720d9c64d82fe800f002c00e840d08c21edc37c8057000e04d40d18139134600941fe87410e3a154c047402580ae002c003813907be003c010813512de005c087870f134e24ec37c81a7034200740758461014a026c01289a908ce143c03489a5073a0e6c25584210c2901a602b89a300d20f442f985f1172a17a411c85df023e10bc04ac2f90db5021e145851680d3015c1d289a0800f002c00e80eb08c21edc1ef800f0df2015c0108007012a02d409b808715da28ec5778955016e1c3c16584670a1e2b7c01b8d0f0a82152c2ed85f707aa03345758239023a01a2066c0a50146026c02b802519960e7457882f709862b8a034c06919ba2f04277828b096a156a043c46102d2029402b802508d22c7c528817702fe2b5c506819501a200cc2ca86bd0a820ea42b98087163902d602b899308d226a204ac00b003a103423086f90f6e003c0ce83fd0e821c7427785010c5e))))) (q (q (q (ReplayFast.packedGroup 6 0xf6419982fb0eca048c3cc42fb88e60bea199c1cd065a2ce431785af19020ccc2b88c1c85f7220421d875e839b0cb459c86350c1218bc30d85af09e60eb43c687910ec211cc25c84b10b6a145c1528bed16ba22042458489051e073402083e307f60bec1948a04875b2ce431685b709e60eb42b8871508ee209a2b8c11f167218b42db85670c6e15bc31a853b0c1213cc23984b90702002c24984b10a2e0564245828f00a207fc51a822b034616742af81410a8a00d468743ad8ace223a196c47f106e13f431a853b0c1218bc30d841508c20cb445888c3118e11cc25885b50a2e056424483b7047202f45ca85f308760f42196c837075a13f431784730ae215ec19688b707b21074438432d89fa18d430484730962122c028853b02b2145c05e8493070218b42db8c390b36168c196855c8af722f421d88ae8ae311cc3b987790eea0f642b84577916210ec45143a789fa18d429d862f0c36218c4218865096216d41d384c48a9315244024571883a166a25bc11f0abe04fc0d181a717810e0623984b70702122225cc473097226d22b4c4fd0c6e15bc3168601023e157c200813f034e0d9c2a944778c5e16bc3168bed08ee2d72171c799125e159c44c41a5834a0b8c16d81408ab702f42f341af817606ba2abc2e90c25013e02785568a5f014c5e540d381a614ba2a9c04d18510bee02982fa80930acc0244535816214d205cc0b91a2d00160c98004835f064c0d745498c92226a23bc0410b6e0a9467584768a7b139c5fd8ce88a5b31ec21d884311d6047c3bf445d88ba0a22295c471167a0fc42694205808a0812088c11105dd0a3631c85d10c6a14ec1468657120914a6291811889f71904458442d8a4610b2041c30503aa020a23bc0ed040909be18c83070366052a102c5b7023e13d417081cd04de08142c7852d08ee0f8426944e3887610d447e40ff98ea2482041c0ff0056020a144c52509ee0a22267c75318161d3a172c02d073904160fc810505c90bc6178843f0f3d111e3dd8447087e10cc46e44cb89961f0c3e944cb887a10fc47244478f7618621fcc3f9088d0a5618b82990529126e5d48bed1061123e62e8c648723222421d887c870b0e441c2445b89de116a242c823102d120e416843b105d11fe41a843b106511f6643884088eb0b540fc81f308e90f9e1f38c950fc10b5618e8be905aa041c0ea4475863a00940ea82ce88d711f421e843b0f65119e233883b087e1eb2233c43d08761eaa22dc4f109e6216a22ac4550f8a10c43ef4455887e10cc47c435986b2224a223c6310fa911062dd842d88a60cba215c939119a21844018229112d100e086800287f310f421d87c4845308a45ac43f587ea21421afc4f306bd0b6616c88b687eb10ec421435f854a132a0a7c14d029e0d7a1efc453010a08ec56e842487bb33c417ac99505e90f3e21d84310ff50f1e27c82f5041e0a4a1b1c36306ad0cee19d83c5886a240a173c2e7180a1f3a1d9c43b0f010eb645c843b11550e4621e843b0f810e1647187d086c710d467b4361921a10f43ec4359886a22221abc8ff0876247a0f0c1e109490d1619c80a88683311c628433b924610dc473433388762072188c183079a198a185c1bd040d0bde0e082f385fa0a7c1ad42f18fba10c43df42e7887a300a16cc43b11510b464708bb08597035c17842c58b22329a161c1f905a10b060e08390852b0c1c14a42b196ba206a150c3990941002629381b900110a56293842a8527280c28e42898376092213ec01705d505d612c81750d3509c614a829b015109a604f81c2843f14941a7821e801f003c1d683a507622592093c19d0192049a101c29f040501ee0f28c1e800f001c03d406d800e01b2124c0070ec5090e00387268477001c327421f800e196a0fbc00703ed0876003845a842b001c1c24213800e0b9a104c0070429081e0038b8c8407001c5eb4201800e32da0f7c007197903fe00380fe83af001c65c41d5800e327a0e4c0071939066e00385cc8303001c6424151800e2e2a0a3c0071859050e0038af4827b001c53b4139800e3042054c007015100c60038030826b11e4492411d88a633a46498428823311545ee411183ca16e2072c0e5085103be1eb84d10d3233a2075c72f141d02d622b8b6a814b13e410940a3800e193c67080308137114c27184dd084a126c0424095800e171a042c453184d020e00388c080eb001c0f98c8508f21c9a02bc4ab0a1d01561fe8358804b001c0838ca08047035c0964017994604b2007c36112c1001e0078223001e005c0128083043e001c03a8319001e0a6419e80a300ae015401182d515162bec4cc823502722bf4570834f02ee2c0c1e28363159d020e00b800f043e020a012c017000e01d418c81e505aa008c051800f053208d41ef8025010a0d3c0d08095082a0fdc3868057010603a466f86dd014a2cac04d82db133e2c440478b0a814b003c003829900aa2a6c13e89eb04861ab204dc9ad16522cb4047c0390c3d0096003801703ca2d3c1ef8095082a009402b808300aa1d5404d8481011e1bc204dc09b00aa133a04dc00700ea0c6428c8a40812b079400b8007001e0a645a78075013606e42478b6b08a630ac30a4083800e337c1ef866f0cc219a433686590caa04642378b670c5e183c010c41d07e211fa00bc00f000e0a641ef80170c9a) (ReplayFast.packedGroup 6 0x7662dd88f283a311e425441cd8602194c2708cdf00520ad418a81cd044a113410a41cd882a0c0466f82970ca600a43de82d5053e138427284e706e607440548393039907461ca80a8839b0e7c01683a08353128c25280710129069e5978ab105b62c4a0d2c0350066000a0d1c44f06b9056629382c0827f09e4260411f8b9213fa08ecc530f3903fe40a882081e703cc21f85a681e71e6c21987f481db13e4229808501ca0f2c1ce811d005a0582069c4f90109021e41f884c80f70a0c28e400b81e6002a027c1e50c0d002e23e8087099603b406984f3009e13fc31785bf010e002c0da8103063a06140aa86171136013c27984ff0c5e16fc069800b020603b40da831d030a055430b860f010e0bbc03d889c81a7002c099808701fe013c40d8b6109e613fc31c85d10c5e16fc2a484f309fe18bc2df862d0b6e0a945b18b61008233ac5bb81e70d521fbc1928617061e0b7429c82df0b960984116860d0b3a11bc0698c4e81ff03fc04384ca81ff021c08f800b01da013c27984ff0c5e16bc07f829d0b7e055430b887e823f013c27984ff0c5e002c07680870b5e03fc14e84f309fe18bc2df81550c2e021c21d888c81ff03a408182b081db03fc04380ed087603fe04380fe809f021c02740fd80de01ac12d408781e6021c08f800b02b21ef407e813e82b31ef4005859f010d050621d87f681f710dc43a4087810e03ce209800a810f03cc3d080f3023e002c09987a50fb6021a079c2d102d2047c0058133090a021e2798c39167a011427f862f0c36302c238862d0b6e16fc2d782a516ba079c44080f319d6021c1f083e301f50486194812105bd04fe1ac82290ff1048e41484fa823f002c2098111995622d421d88a681fb13cc27e862f0c1e044200ac4df1541002e00a852908fa0054005852901eb03fc21d80ed886a2402027c8ad087622ea005c0fd009e005400580f5086a14a43cb80ed112503d646988cf158e0e2c2178bff1191002e07e804f002a03d459c86350a7618bc2798b3d08e2103421a842b07e2107444a800b0fd903f600a840d01fa138c02740fd802a013c27980f3167a30e4238823d01fa10341b140fd967218d429d860909e60fdc07e840d078903f602284b10926056424481cf01fa16ca079cb390c5a13cc07940f5802a013c1fb847109e613f421d862f0c6a182445788ab0b3612c45638489083a0f6c31940f3854a14aa027c0f3002a03d43c5804f0d3e0c9444440f5967218d429d84f3002a30e459e8045081a237c631833b082e2b1c2eb815881e713cc45b88b908e213f431786350c1e186c29d86671142124445e40ed84520c9434f8800810f2fbc0228c0b08e213cc1528b5d03ce2204675836b019e14cc29885a10a6e106420d8c8d092a185c136822a809f103448e4015809e0054423404f802a116c27e80ed009e021c21d88ee810f005422d84fd01da013c043801508b613f4076804f0c5a16dc2b3843b10fd013e22d84fd0c5a16dc02740ed8c5e116c45d88d5118a234423783d9083a21ca043c43b0f05013e3c7890f0ace223201bc3470279005600a80f3065a00dc22d84fd0c6a14ec304862f057a03b41ec843508761b5c424867710862114043849302b218a459e837706f60e040ec86bd07e61da431c85d10c6e15bc5a8804f027d03b622d84fd0c6a14ec304862f023e216200ac037002a212c21d883c802b03cc01b80ed01e60cb401b83d909e2140c31b856f0c6a14ec304862f0c360e9c61c8471167a302c21d837706f618a440388490da6211415f81d1055210d41c081590e9a34b400a40f3806e215c42885030c5e20ec1d5885281db10ec3b44037806e03b43c4843b0ef903b61968b390c5e183c30d86350a7600dc07680f5057a2ce431a853b0c1218bc27980f3023f186c61c8471167a10ec1bd88f111da002c24984b10b6a073c244823901fb07b42c585e281eb2444486847311b61244333890a81e710ec47540ed806e2ce431785af01ea00dc59c862f0b5e207c5f68b5d01e603b4485871f0e3613cc2388b3d03ce22041b5801511b610c41f240f5990210ec4094037865a2ce431a853b0c5e186c3078123006e03d41ec83b3057a2ce431784f308e62e0c20e82af055a1dbc59c86350a7618bc30d84f318722cf4605843b06ee0dec07e877100161d6207ec23d03da19745f340f58f1a1e44239877b0922199c3c54037806e0cb459c862d0b6e03d438a82e307b22ce431784f308e22cf41bd862907e60abc156856881eb13cc08f832d167218b430083d907fe2a7c1e180530c6a1824317861b097215c45c1837f099e0abc15680f50346069c0d485610bf610bc22540f5823e2ce431b856f09e6157c0a080f5039900de1968123167218d429d862d0b6e159c0d2803701f9069618d87eb111e002c44540fd967218b42db8567111613cc08f8b390c5a18041ff8401078618dc2b786350c1212e42b88b830e6e24a41518c39167a079402282d301d212da01bc2bd167218b42db84f309a20f8c67580370e2a249c61c8205167900de279811f167218b42db84d105c20f841f186370ade15c40ff80fd0e6e24a40d28c39006e0736181855281fb15c449484f3023e2ce431685b709a20b840ff86350c120e0427a832719d60f841f186370ade18bc30d8c39167a302c02284b70a62158c07e4123839a)) (q (ReplayFast.packedGroup 6 0xdd41d7862f0c6a18b426486290a7616dc145828f07c6131409084b316e902263de82e701de022414a8cdf0239012619a84f90cc60bf425f820f009209f2044c0ef05fa337c08683350306165c22981630cc60c4425785030c6a14ec23482f306b60224143829706aa131c34a80a8823b0d045bb811d08763132077c2e7003e0514281862f0c5a16dc30d85bf047a0fe41a0838508ce181c0f381eb09de11bc33c8967054a33ac44083d706d6033c223845319d210940ac8155071603bc1958af3062616d43594145829605140a78447038228cc072815300ea0f2c10d813f0449054e51985271732148426a81ef06a20e5c256414f9836111a0a2c145088e114c519852718360d4c0e0834d00ea2a842568b72828b05140a5c453088d05162938521069a11b209ac4ab0bda2d2c37184d5043904665ef8b98821706cc1b2410782ce0bd2062c2190189040e64b8c6e80930bf426e84e5066a01241494101837e09da079c33509f2085205ac3cf0fe90256118825480eb12fc25e80a8808b10dc671402989ee11641f3402589e60aac29f401f80ea007c42a82b704f6009401488e909c2139c05a401f81e613ac022831d035612b4079804500ea007c04a40f98796146a079c02511d101ee108844d00f503ae172816080eb009447480750052009417c884f18362fd421684df19d102d605a884e81b7141c2364075812a01d411082f9060a00a416984e709c20adc2d280b51986105205ac523088233a204ac025109d01d618e80458d5e0096022827b09d600a400584ab063602d40d581f5004a0b34272814505aa055c08382b500e9009605a8045005209ec00584ab028a07d427580eb01b60b1c0838101026a02540128bc704661b1c10b810281b702d4111804503ea0c6c16984e504f600a400584ab028a0974081807f010208c410980db015103ae022827b09d600a400584ab063606ac182841481b70e5425e84a0816b1ef4022802904f6002c255831b09d606aa051c6891489020e1e580e480eb237c11d8082806306a40378095054200c2024c4f90672083c176404580ea028c159804500922fa40f280b5167e123a05ac917085e08fa03ac0a309f20acc022804917d207cc3158107020212642758075016a19cc1b88bfe816b13e424e820f082a28cc1ef407597d20c7401484eb003e315c03a4049814600a402484f901e61f32024c0b50146011406d825708b22d7c679804881b7036c27884ef06c1036e05a80a3008a13f431a860901b60b9c27c82b309d61ef4069809b095e0b141c281fd08de122a05ac0a3005213e405a80eb01e7148c28180f901e60a3422a40eb8f9a02d605180b501b703b43de40b581460b0c3de84f9056613ac22980d31466026c0728243158607cc0f140a3821600a40228119016a03aa00fc4531466325423a802f003e028a05ac31d15a22f6c05a831d01b504660148152821700a402287bd02d2002c24688df067611f41688363082e140c59f862f0c5a18e408881e50b7e16dc2e8818117b6042a022c2f900520c1402280eb81d60e4429181190a5a0fd416c82ab064a2812075c1530296120c27986910a0218e42e880eb10da10ec43740eb8a4603ac43a87eb0862283c0a7888481d7148c217843b0fd203ac43c414f88a61cba0a5c52302961c8423f8453023231ac31786350c5a14ec2db857b09e615dc0a788a10ee622e42ae867906460ebc65f8520829f10ec1ec814f1155052e291800b091a052c2668501023218b42db81bb0876215c48885670f2106ee42487850ace23c20a5c1690a0618bc31a862d0c7216fc29d85b70ba206ec0e687e710762cdc0a58852839b13cc192818118e631820ddc5bf02d2148c217843b030220fc3f280eb88a603aa0c0c4f317860aac5ac83250c2e0b745028c7302df0634068815b0af2074a0a9c46b07f2119c281862f0b7e054c0acc1590f6210fc43a4159887a10ec3d7415389e62f0c192861718e605bc365414f88de1072022c33b05a20be423e84f30a0218e42e8862d0b6e00a4005848d060a0444022810b16b20c9416e8c730c19042e0a7843701ab10ec443404589e6140431c85d10c5a16dc31785bf00520be4005848d08de19e459f8045021619245ac86170556107416e81d300ce073c06a8ceb06d62eba085c305029e10dc085414f8fd221ec5c8876a82970ebc33c410b86f2221a082c92b08762422081c4ab19f502d60fc81f509c20adc16480b503b1036e08181b5029502d6228840f07cd02961fb82fe81070e641b940298a4a029418a83010052020c0ac80b50826036a05ac1c7016a080206dc301062a00a4041810b03f204140c081d5059e036c06c8ce9088d042e18083150052020c0ac8525169e138415a82490346115c10f846c820b0c0418a802901060564016801f0216055c16784e102a6322a041c1ff062a07340fa808309d6149463c40838052149418a830103da04140dd808302a6138442a82cf029e00bc0e8414f8a4a053a0a9c479005e092410284bd072a054a102c2150492188c10241ed83da10520e8c5150c4607441004205897a07461ca81d083db00a418a830103da13dc10a833708ba0a2425e872883db07343de81f5060213dc18a8029042a07cc31181f909d611d4016813507d21694164840b0a3207b20ffc7bd0206104413741ed8d86) (ReplayFast.packedGroup 6 0x150c2a385730a9e160c0098ad3001a094402c81ad141211840608c6d160e105c19f815b1612034406c400d801a02e45044013961600a400b899f029615042e9801300022c4407181651472023a006cb0b0052005c4cf814b0a82174c0098ae500022c440b6800d15a62c3c0718165082e29b2009c16916162c444cf801715b6004c50440e98322063c58480d98aae2a4a006c1730019005e01480790002139427089590266005c24040299616027404f813d1412267c04c8151160e0004014823d048a090457d8b0503ba08d2014cb11076200a2047c41714da2c3a03cc3f7008b2c2c588899f011e2c32019cb8f133d00360228a4c800300045048b0d133e003458883b90156165401985430a96153c2fb807908720f42006c001001a2822000c001017302fc0118b0b002702fc57280c1160e267c5888b0d0772014c055809f013a00e402d85410a9615142e985f70026130c58a851909822c24246819104d616f4582849f161d004e58885db0b660fdc05f8ae501822c1c1dc80530156339c1ea8b0f08c20e8c5698065031a02e40098b090a322c52011cae50046267a000c00101ab2c34067c09d013e2c44589846315ca04f4504800d019e2c3c04e809f1622118c572813d1412030c58383bb01aa08f4122824115f62c142ba8c0d162a123413384c315fe12ec2fa40d5813a027c588846315ca04f4504899f005300a430840cf9622118c57280c3160e027404f813d1412267c1dd836d0752033c3a585510a9a2e542e9823908860e32067cb110752027411e824504822bec5828c0d091a0e3c02585ea80032c4c0008a090103267c0198b1107761af4006cb1107622c2a000cb0d16260004587899f16222c4c58583bb0072323a002c99f1a262bea000c0bf15ca064c0608b0700a62c441dd80ab0002156c58a8ac3160a18fc0068b95000900361b38b0a800b2c440608b070ab62c541dd86a5017e2b940c9899f013e25641c183f707fa2a4c5618b050bfe16ac225841706de0e6c274802d09f204c2000c0bf15ca267c0298b11077602ac2f985ef172a02040028001048e0034099848115a60e0c1fb8cf081030304583809f04ce098458a8aab1609012e2a28594800301342f985ef0a8a0014000805a808b05a40b68ad301b228e2011c133090204ec2038023149901062038a9280632b944cf84810276170c5264025804a23a400f848516ee0b42012c025008a23a42cb800905a1009606a8045004a012c31780310b5e007c2428ba9175603d447482d103ce16fc1538af306c6183c168866707e601045c180cf06d6020438085d481030eac19d404b8a0623a2018c4ab11be1ef418f85af0b7e00c400f848517522eac0f280e901fa012c040825b0312089c5d3408189560c7c040807f02f208ec6348075024100c62d784ab11be1ef418f801f090a2ea45d581e501d203f40c2818b173a057c040804b00ea00c2012c8df082e044447487bd02d2002c23e848d09e613fc317862d0b7e16dc06a8325004a0c3c30b82dd02de30ca06ac0fb01aa21ea073c269068e01b45ea80e6800f051c003845e818b002c46c886b064a227a051c0b30bf1025607c80a280cf019c5e7406f8a4e0d242364069866a149c17e8c0904ea025403481bf0202143414b806f0406031408581e0818b0f34236406f80de01c406284a6812b0bf4024806f004e01c4096809482b303245164157834a016a0a9c26313f103ee21a80fa829f0edc1d28620829700e402d801101662bb20a2c2610a6905062348161084d04d6117810903920b2a081c4f9066a040a024c41505fa0122094cb0d07862c4a090c129006104760fb825282170f2423640ff82ce008c0c240f980061a241228a52812b08341758095094d03ce00b8b570259025610c820a80970ae40f88626809303cc285852704ea0cd418882f7009202a2014cbb30b29002600f80088043082407c400981de1494025829901fe140c31785af0b7e18b42db8021012a002407788df0052105207fc319060e042a004c299063206e414a8009064603fc3b5882d054a13d42068876812b008402585030c5e16bc2df862d0b6e10ec08e829901de0cec0908ba903ca237c21b809512420eac1ab4095863212ac04a8134824310dc443411d853203bc18c81b9052a002419180ff105e1db415284f5081a220a07fcbab0ab2333a025c5030c5e00841f580ef01fe012c1f58ce48097140c31785af0fe61fa43f284f31756012c074875b081e09ba07fc0210a0618bc21d83eb01de03fc21b87fc81ff0fac0dc8c1b079d0086242850301fe204440384f3101218bc307881908de008207fc0ef0372306c07f4045808a05043fe40ef803e03ba027c04f011103be04481e50c0e0d02044c08905cd036e29184f900ea146c35a84570689022600f87bd01b603bc044834108d60474219843d11ba21d4312832302e904763d787b90f82144412c40db803e036c077843f086210ec3de80ed0f95036e090811d087610c421f84ab01de1ef434287cb01a6189422980750646039414d869b093e068406d82548243022423540ef8f7a03bc00f846706820e1427982a5126219e45b08b6703ce07ac23783f30c5e18a4382870106d6033c2ea40ef803e022421d843f07f2119c3d1846b070a19fc3418c71081a0a9430381e703d619e45b3846f0f92))) (q (q (ReplayFast.packedGroup 6 0x1b4103801519d100b651984530a4600b460d81b903de070407280a91542148425f84df01d633a2018c7e30b5a1fc2016cc1b0a46027c053802d08a6060c0dc80e507960084290801f09be0504037834d069e00ac0d1801b005607ea016c4530306148c01680cd0062109401983cb02c2044c60d8521003e00ac00d81bf069a15f4226803d00121a3401a8002807b03c40118035808225cc534811714c100ce2298523019a28cc18b803300ae135428f81ef183500ce229802d006203ac212403187de0582016c4530a4633a4214811909b20fb41e5839d062e015a014c7870eba1d5a013ccf107821012011c0f108050066277811f0915004e4d889b68023001409c400d865e0ce428f400588a602141428aa08003011400283f700222b9400c800d000202340a4802701c2037c01880e6800b0fdc0088ae50032004c587800d149a00140b4899f006a0524014803f025e2b4c011846916262c440cc841f016e319a011c01115ca000408181ca80332a4c5868013161e00345268005133e00d400c802d047100664cf802315262c341fb83fd162600445728469001a293401a8013161e2c341b683bf000a2c4405b805b0a82152c2ed85d30bee33742ef838f00320f4a011c023162100b62f085e5168a152c08a81248047004c58783a5161500465858013161e00445888463000a008a008cb13161a004c587800d149a00b400883f7080e08e40238a92805b2c2c0098b0f000a118458880238046267a008cb0b00262c3c586836d077e001458880bb074a267c00887250a82152c2e985f714da0e3c2048019882e12c463b8b1480270034526801315ca00645048173007900660098ae516160034526800500022c4405d802d076a0f2458980190326118c0d6816902d62df4569899f003600440b28541082e00ca023cb470da100b6586899f1622004c5728465000a2c441dc8053008e004c5728071001a293400080a904be012c5698421071200b42dd404b80ca06340b580a2808f004c5728b110176003452680051626064c2318a3d00332c2c002801880272c4458680051616267c0088545016e01340098041141200040238a93011a052401f812f00362b4c032804b0332065c5898b0906720822025c3b900e200045cb825f01520f2c58a806704ce2c146218b06808f0ee40098029000a2c2c4cf80110a8215942a280b7009a00042c48b1308d20e8c1048ad304be01940ca8b968053003452680c7019200a2009cb0b000a011c2a08012808f0fdc58585db0b662c32020c04700e6267c056899f07ee2c2c0068a4d000a2c340ab85410bb615945cf8093025204940204047801a29340238ad302e200f2023c03f152604ac589800d149a0324585800516222c341dc858907fa15b42f28b9e807f0374046403d962200145858adb133d008e0088bbb029d005e05883d0801b00940068413002d00360128461000a05a40068a0902fe05f45728ad3031a2c2c58880bb035a00662c08545002700444cf400d961605a4002899f15b62c42002cb11003200340098ae5066204cc000801900262b9401e81c30046022c0488527067a2564006823d0cd6093c1268b0705220012011c019001a004c572833112b20004099801315ca003400c803d133e02dc293833d161a0ee4029824f0cd62bec125824d004500f600c801315ca04cc00081c480332c34006801315ca04cc000817f149a267c09b8a930032072c5858367006a02940358133006301240974023960e168c5824019961600340098ae502f22b4c0bf8a4d133e11a4589819908c200d40658065161a0d9c05b83b900ba2f0435e85530a96097c1d287330bee04f458783d5079612d458a400d961628241d8803f006200340118071161e0da41be801f004e006409986b9021e03dc5264023933e0ec401f801315ca008c0ae86bd0a86153c21c8250801b267c50485d9001900c64cf8b071412012c1d885510bd617cc308803d15fe08f41208afb162a2c140ed857504fe08dc587848d1a4100a60468a9280470ef41dd8b1503ae2c4a009c013133d005e00f810c802706840118129161a04ec526848101ae02cc099812d07ee2c2c01c8bd1173d00362a585948003026400084e100522b940308a09133e004c0b4800d026604ec0188a4d0566011c09a400d80c228244cf804d01822c1c0068b1300522b940c98b1108c6005c1dd800101562e3c2a085470a96160c2fb8c2b036215ac569828b048d004e4cf802900f216042a2801302962c2a009c00100c228244cf80c1160e2c440068b13077600a4572819300f2160c2ff8b0503be004c06f809d026604ec0188a4d0566011c11a807f021101e60308a0900260304583800d162600a457281931622118c00080ab035e06b419f813316120ba40184061801a2c4c58680cf0101005e006800109ce105c213801702d22fec0004017801a03540558b11001a2c4c1dd801714122c2c02cc3b113fa0942019c6030895005e588800d16260eec00080ab018202fc4cf8b0715ca013423181930026005c584835b067e09940d7857f0c06018412384490dfe2b4c1fb841319e1005e06f81930aae0ba41fb85a5089204cc2fd85850359004e588800d162602fc572846301562a4c24083870b021514019400d80022c44055807900522b940748b0b133e005c0a580390a82) (ReplayFast.packedGroup 5 0x13c18f85c10046036c27c85230152003419c8513000e04fc141825507ba14240798003004f0aec23481868047027404f819a80230c7c291800b000a12ac0088b7300f60cbc112845704e1008647a843b1229005601080230029008600b8597052a002442e80210f29008e2cb80088037005c01187ff003624da011c017016a2ddc247402186be245200dc89103d20a9c2d88104802f007c48d4015926610dc47a401380020092008c02f095611ec11984a30c3a129a007c31f00ad001600f83088007027419c80db078d000660d8a3308a6148c0008003036e05dc674842909be001401080108007000400f814d021900062298001146613e4001801101ca14f431280d3000a04f40a18015003e003c5fe842302c200ac00d830d01da026c274850b16d207ec044802301e200a44a2894d129225044a1894b012a0512007c01f19d20fb41f784d908a6148c07280d3005a28cc0768ac3092e143c08e83208007000400a80d308a6148c16b802d08c20ed41e584bd04d210a4212802702d205ec0bc84d90a1e000c11e84ac800700c4001800f002600cc09b805f0a8e2d140ac8017143900ce1a586bd13e5005e50f8c8f1435004e4b2896312be049c4b4400f800600c4009800f00fa15542fb80171382263c4df81271385000e0188003002600ca018c1a50062000c019c97712fa25ac4bd805512f100c601d804312c1005631280d308a628cc0da80830615004e0568c2f088900060098031006e148c22985211542137c21283cb002a097c0168ce9146601d4005821b17ba30941c584af003e118420b8413038600d41848169015e000450b8b3516662cbc0d383b9018a219c02c860a8003000402880af08c200cc55789eb15520eec031819f012d00ce0008051015e2f74230803316622cac50983bb00b2211c3058866806706741e183fd0e8e320a018c01317ba114c55084df19d230942918521084a2b0c00f8037005a02ac0de81b7017e0c24018800314ca295452c89731456299c5308063077609840ce83fd0a5d00c607880ef0d19004e0168d03005a2e141918037034200b4042801f09be13746748c210066029c14084130612070c01a800102d202bc018823d003a002c0828013034a11142a1854f00ee284c2438a18806300b400f8309015e021400084df19d2055431d84ed08c208940f2803d002611142a585f7007e00c428284871662156c591403f982613f4317860f0b5e307c24d880c807b041460988c311721ddc41c811b101d00ce229802d1466148c01980a8806f30f406184530a462a8429084df04f210941e58014806b05e401b4033814e177200aca3308a6)) (q (ReplayFast.packedGroup 4 0x40028023003a148c0048017001a02a428983390506000c0838026800b007c00d8019063e0084291800b001e00240b48461081a104c002812f12a2001c4ab895b127a00e450040078a4606dc03a800680230004008402198b6170200ec0010046036a00cc5030c5e007c000801d1236317400c8606803b007c48d848f07d63222006c51b001a130200dc001088d006662a848e802f00940008017085e0042005c0090015005e0128001109e00940008c65004a148c27c8009001603bc26a800f003e0004276801109fe18bc2d78431123631f404340138a3e0f3428e40098026005c004848e802f005c19a82fd038e009200bc0170032004c03487cc80330094292801709f20c4419a866304ea0a4c09f80a10202012200bc01300120bc200ac8b9116e005416b88bd08de007c40588bf0a062cfc5bb86350a76005c00c84c7098a02f40a982631699005e00f880b117e140c31684ef08de12bc4378c4f004a000431d8122802b22fc45b883509e613fc3168025003e0004206880b02460a94269846f1171001e18f84ab000206ac5b9802309ae146c00e8457000d004600d884f002a005c01280210c0e079400f82730042013c209831f09fe18e42e885230b82103400884f90046036c01480a708ae0a4c236832303420d0c3904029803e) (q (ReplayFast.packedGroup 2 0x94004801f0002006c00c831f00420044002800309b6104c011800b06460ce40548457000d002e00f831f0042103400e85230002005c28f83c708d203fa001c4130032006c291801f063e0084002840d003a0044004801701e6000c00984570646001e3eb81a1085e1a6c00a40038032007c00d831f0042) (ReplayFast.packedGroup 0 0x128001109e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18568 : (runProg 6 (evenMask 217) (s18568,get4 s18568 0) p18568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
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
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h79 h84 h93 h100 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s18568 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5292 u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z935,Z6934,Z935,Z935⟩,(R Z2213 u44 44),Z3716⟩,⟨⟨Z290,(R (R (R Z5539 u93 93) u102 102) u120 120),Z290,Z290⟩,⟨(R u71 Z1172 71),(R Z7194 u98 98),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4082 u106 106)⟩,⟨⟨Z472,(R Z5734 u102 102),Z472,Z472⟩,⟨(R u84 Z1431 84),Z7513,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4513 u102 102) u106 106)⟩,⟨⟨Z692,(R Z6749 u68 68),Z692,Z692⟩,Z1782,Z3471,(R (R Z4854 u102 102) u115 115)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5374 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z7037,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,Z2336,Z3824⟩,⟨⟨(R u71 Z325 71),(R (R Z5598 u102 102) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1232 u120 120),Z7235,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R Z2766 u125 125),(R Z4210 u102 102)⟩,⟨⟨Z512,(R Z5770 u106 106),Z512,Z512⟩,⟨(R Z1547 u93 93),(R Z7651 u28 28),(R Z1547 u93 93),(R Z1547 u93 93)⟩,(R u127 (R Z3261 u125 125) 127),(R Z4556 u106 106)⟩,⟨⟨Z758,(R (R Z6810 u68 68) u98 98),Z758,Z758⟩,(R Z1922 u102 102),Z3524,(R Z4941 u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5457 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1079,Z7073,Z1079,Z1079⟩,Z2401,Z3881⟩,⟨⟨(R u71 Z363 71),Z5617,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z7284 u104 104),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R (R Z2874 u115 115) u120 120),Z4282⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z6102,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3351,(R Z4602 u115 115)⟩,⟨⟨Z804,(R (R Z6869 u68 68) u104 104),Z804,Z804⟩,(R u7 Z1992 7),Z3593,(R (R Z5007 u102 102) u115 115)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z5491 u120 120),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u7 Z1132 7),(R (R Z7130 u28 28) u99 99),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2454,(R Z4010 u106 106)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5711 u102 102) u106 106) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),(R Z7401 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u121 Z2957 121),Z4338⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z6723 u68 68) u98 98),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,Z1656,Z3390,(R Z4789 u106 106)⟩,⟨⟨(R u65 Z856 65),Z6900,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u57 Z2097 57),Z3647,(R Z5036 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5329 u93 93) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z942 u20 20),(R Z6961 u28 28),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u108 Z2225 108),Z3756⟩,⟨⟨(R Z297 u102 102),(R (R (R Z5545 u93 93) u106 106) u114 114),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1184,Z7202,Z1184,Z1184⟩,(R Z2634 u52 52),Z4088⟩,⟨⟨Z487,(R (R (R Z5745 u102 102) u115 115) u124 124),Z487,Z487⟩,⟨(R Z1443 u124 124),(R Z7588 u28 28),(R Z1443 u124 124),(R Z1443 u124 124)⟩,(R u126 Z3204 126),(R Z4518 u102 102)⟩,⟨⟨(R Z703 u110 110),(R (R Z6754 u28 28) u68 68),(R Z703 u110 110),(R Z703 u110 110)⟩,Z1791,Z3491,(R Z4859 u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5378 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,Z7042,Z1032,Z1032⟩,(R (R Z2345 u110 110) u125 125),Z3835⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z5602 u102 102) u114 114),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1245 57),(R Z7248 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2771 u125 125),Z4239⟩,⟨⟨Z522,(R (R (R Z5776 u106 106) u114 114) u120 120),Z522,Z522⟩,⟨Z1559,(R (R Z7733 u28 28) u98 98),Z1559,Z1559⟩,Z3317,(R Z4564 u106 106)⟩,⟨⟨Z777,(R Z6815 u68 68),Z777,Z777⟩,Z1928,Z3550,(R Z4950 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5461 u102 102) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,(R Z7085 u28 28),Z1105,Z1105⟩,Z2423,Z3974⟩,⟨⟨(R u1 Z389 1),(R Z5626 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1322,(R Z7297 u28 28),Z1322,Z1322⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4294 u115 115)⟩,⟨⟨(R u108 Z579 108),(R Z6138 u98 98),(R u108 Z579 108),(R u108 Z579 108)⟩,Z1635,Z3357,(R Z4628 u114 114)⟩,⟨⟨(R Z808 u79 79),Z6886,(R Z808 u79 79),(R Z808 u79 79)⟩,(R u71 Z2018 71),Z3613,(R Z5012 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5500 u115 115) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z7136 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u108 Z2487 108),(R Z4026 u114 114)⟩,⟨⟨Z440,(R (R (R Z5715 u102 102) u106 106) u124 124),Z440,Z440⟩,⟨Z1379,(R Z7416 u99 99),Z1379,Z1379⟩,(R (R u121 Z2964 121) u125 125),(R Z4350 u115 115)⟩,⟨⟨Z652,(R Z6728 u68 68),Z652,Z652⟩,(R u1 Z1666 1),Z3427,(R Z4802 u102 102)⟩,⟨⟨Z882,Z6905,Z882,Z882⟩,(R u121 Z2123 121),Z3663,(R (R Z5224 u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5363 u102 102) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z969 u115 115),(R Z6982 u28 28),(R Z969 u115 115),(R Z969 u115 115)⟩,(R u108 (R u100 Z2277 100) 108),Z3778⟩,⟨⟨(R u7 Z314 7),(R (R Z5564 u93 93) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1203 u20 20),Z7216,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2740 u54 54) u61 61),(R Z4100 u114 114)⟩,⟨⟨(R Z491 u106 106),(R (R Z5758 u106 106) u120 120),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z7592 u28 28) u104 104),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u127 Z3246 127),(R (R Z4530 u102 102) u114 114)⟩,⟨⟨(R u7 Z713 7),(R Z6763 u68 68),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1897,Z3501,(R (R Z4865 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5425 u93 93) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1053,Z7054,Z1053,Z1053⟩,(R u62 (R u46 Z2356 46) 62),Z3860⟩,⟨⟨(R u7 Z338 7),(R Z5608 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1256,(R Z7254 u28 28),Z1256,Z1256⟩,Z2826,Z4254⟩,⟨⟨(R Z545 u79 79),(R (R Z5808 u115 115) u120 120),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1578 u63 63),(R (R (R Z7749 u28 28) u99 99) u104 104),(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z3323,(R Z4574 u106 106)⟩,⟨⟨Z783,(R (R (R Z6841 u28 28) u68 68) u99 99),Z783,Z783⟩,Z1937,Z3566,(R (R Z4969 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5467 u106 106) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,Z7104,Z1121,Z1121⟩,Z2428,Z3986⟩,⟨⟨(R u1 Z398 1),(R Z5639 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1338,Z7320,Z1338,Z1338⟩,(R u57 Z2947 57),(R Z4316 u93 93)⟩,⟨⟨(R u108 Z591 108),(R Z6194 u28 28),(R u108 Z591 108),(R u108 Z591 108)⟩,Z1642,Z3375,(R (R Z4686 u114 114) u124 124)⟩,⟨⟨(R u1 Z819 1),Z6890,(R u1 Z819 1),(R u1 Z819 1)⟩,(R Z2052 u36 36),Z3619,(R (R Z5016 u106 106) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5515 u93 93) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R Z7181 u99 99),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u57 Z2512 57),Z4058⟩,⟨⟨Z453,(R (R Z5722 u102 102) u120 120),Z453,Z453⟩,⟨Z1391,Z7422,Z1391,Z1391⟩,(R u57 Z3021 57),(R (R Z4384 u93 93) u106 106)⟩,⟨⟨Z657,(R Z6737 u68 68),Z657,Z657⟩,(R u65 Z1704 65),Z3439,(R (R Z4823 u93 93) u120 120)⟩,⟨⟨(R u84 Z891 84),Z6911,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u46 Z2141 46),Z3690,(R (R Z5233 u93 93) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5368 u102 102) u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z7000 u28 28),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R u46 Z2300 46),Z3789⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5572 u93 93) u114 114) u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1219 84),Z7224,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2755,(R Z4116 u124 124)⟩,⟨⟨Z497,(R (R Z5765 u106 106) u120 120),Z497,Z497⟩,⟨(R u126 Z1542 126),(R (R Z7613 u99 99) u104 104),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u127 Z3257 127),(R (R Z4548 u102 102) u124 124)⟩,⟨⟨(R u7 Z720 7),(R (R Z6796 u28 28) u68 68),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1914,Z3517,(R (R Z4889 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5438 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1073 u93 93),Z7068,(R Z1073 u93 93),(R Z1073 u93 93)⟩,(R u62 (R u46 Z2364 46) 62),Z3864⟩,⟨⟨(R u7 Z342 7),(R (R Z5612 u106 106) u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R (R Z7267 u98 98) u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2838,(R Z4272 u102 102)⟩,⟨⟨Z551,(R Z5847 u120 120),Z551,Z551⟩,(R u127 Z1597 127),Z3333,(R (R Z4582 u106 106) u124 124)⟩,⟨⟨Z800,(R (R Z6849 u68 68) u99 99),Z800,Z800⟩,(R u7 Z1984 7),Z3574,(R (R Z5002 u102 102) u106 106)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5475 u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1126,(R Z7118 u28 28),Z1126,Z1126⟩,(R u127 Z2439 127),(R Z3994 u93 93)⟩,⟨⟨(R u65 Z418 65),(R Z5648 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,Z7332,Z1355,Z1355⟩,(R u121 Z2952 121),(R Z4328 u102 102)⟩,⟨⟨Z620,(R Z6410 u28 28),Z620,Z620⟩,Z1652,Z3384,(R Z4770 u93 93)⟩,⟨⟨(R u1 Z828 1),(R Z6894 u99 99),(R u1 Z828 1),(R u1 Z828 1)⟩,(R u57 Z2086 57),Z3641,(R Z5024 u115 115)⟩⟩,⟨⟨⟨Z269,(R (R Z5534 u93 93) u102 102),Z269,Z269⟩,⟨(R u71 Z1165 71),Z7188,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2550 121),(R Z4068 u93 93)⟩,⟨⟨Z459,(R (R Z5729 u102 102) u120 120),Z459,Z459⟩,⟨(R u84 Z1422 84),(R Z7452 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u127 (R u121 Z3057 121) 127),(R Z4426 u102 102)⟩,⟨⟨Z680,(R (R Z6741 u68 68) u99 99),Z680,Z680⟩,Z1729,Z3446,(R Z4835 u120 120)⟩,⟨⟨(R u84 Z904 84),Z6918,(R u84 Z904 84),(R u84 Z904 84)⟩,Z2200,Z3703,(R (R Z5262 u102 102) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5295 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z938 u20 20),(R Z6936 u28 28),(R Z938 u20 20),(R Z938 u20 20)⟩,(R Z2214 u44 44),Z3750⟩,⟨⟨Z294,(R (R Z5542 u93 93) u106 106),Z294,Z294⟩,⟨(R u71 Z1174 71),(R Z7195 u99 99),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2584 u52 52) u58 58),(R Z4083 u106 106)⟩,⟨⟨Z478,(R (R Z5735 u102 102) u120 120),Z478,Z478⟩,⟨Z1432,(R Z7522 u28 28),Z1432,Z1432⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z4514 u102 102) u106 106)⟩,⟨⟨(R Z700 u110 110),(R Z6751 u68 68),(R Z700 u110 110),(R Z700 u110 110)⟩,(R Z1787 u36 36),Z3472,(R Z4855 u102 102)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5375 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z7038,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,Z2339,Z3829⟩,⟨⟨(R u71 Z328 71),(R Z5599 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,Z7237,Z1235,Z1235⟩,(R Z2767 u125 125),(R Z4214 u106 106)⟩,⟨⟨Z514,(R (R Z5771 u106 106) u120 120),Z514,Z514⟩,⟨Z1553,(R (R Z7690 u28 28) u99 99),Z1553,Z1553⟩,(R u127 (R u126 Z3293 126) 127),(R Z4558 u106 106)⟩,⟨⟨Z764,(R (R Z6811 u68 68) u99 99),Z764,Z764⟩,Z1923,Z3545,(R Z4942 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5458 u102 102) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,(R Z7075 u99 99),Z1082,Z1082⟩,Z2402,Z3915⟩,⟨⟨(R u71 Z368 71),(R Z5620 u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z7293,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2888,Z4284⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z6122,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3352,(R Z4610 u120 120)⟩,⟨⟨(R Z805 u79 79),(R (R Z6875 u68 68) u104 104),(R Z805 u79 79),(R Z805 u79 79)⟩,(R u7 Z1995 7),Z3609,(R Z5008 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5494 u114 114) u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z7131 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2463,(R Z4012 u106 106)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5712 u102 102) u106 106) u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1372,Z7412,Z1372,Z1372⟩,(R u121 Z2961 121),Z4340⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z6724 u68 68) u99 99),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,Z1657,Z3417,(R Z4793 u114 114)⟩,⟨⟨Z859,Z6901,Z859,Z859⟩,(R u57 Z2099 57),Z3649,(R Z5206 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5342 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z943,(R Z6964 u99 99),Z943,Z943⟩,(R Z2241 u99 99),Z3757⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5546 u93 93) u106 106) u115 115),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1191,(R Z7205 u28 28),Z1191,Z1191⟩,(R Z2635 u52 52),Z4090⟩,⟨⟨(R Z488 u106 106),(R (R Z5755 u106 106) u114 114),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1458,(R (R Z7589 u28 28) u98 98),Z1458,Z1458⟩,(R u126 Z3206 126),(R Z4522 u102 102)⟩,⟨⟨(R Z704 u110 110),(R Z6755 u68 68),(R Z704 u110 110),(R Z704 u110 110)⟩,Z1871,Z3495,(R (R Z4862 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5380 u106 106) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,(R Z7043 u28 28),Z1044,Z1044⟩,(R (R Z2346 u110 110) u125 125),Z3854⟩,⟨⟨Z334,(R (R Z5603 u102 102) u115 115),Z334,Z334⟩,⟨(R u57 Z1248 57),(R (R Z7249 u28 28) u98 98),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 Z2807 126),(R Z4242 u120 120)⟩,⟨⟨(R Z540 u79 79),(R (R (R Z5781 u106 106) u115 115) u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1564,(R (R Z7734 u28 28) u99 99),Z1564,Z1564⟩,Z3318,(R (R Z4566 u106 106) u114 114)⟩,⟨⟨Z779,(R (R Z6822 u68 68) u99 99),Z779,Z779⟩,(R u46 Z1929 46),Z3555,(R Z4955 u102 102)⟩⟩,⟨⟨⟨Z88,(R Z5464 u106 106),Z88,Z88⟩,⟨Z1112,Z7095,Z1112,Z1112⟩,(R Z2425 u63 63),Z3976⟩,⟨⟨(R u1 Z392 1),(R Z5627 u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1328,Z7308,Z1328,Z1328⟩,(R u57 Z2939 57),Z4300⟩,⟨⟨(R u108 Z582 108),(R Z6142 u99 99),(R u108 Z582 108),(R u108 Z582 108)⟩,Z1637,Z3359,(R Z4644 u124 124)⟩,⟨⟨(R Z809 u79 79),Z6887,(R Z809 u79 79),(R Z809 u79 79)⟩,(R u71 Z2019 71),Z3614,(R Z5013 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5504 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),Z7175,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u108 Z2499 108),(R Z4028 u114 114)⟩,⟨⟨Z441,(R (R Z5719 u102 102) u114 114),Z441,Z441⟩,⟨Z1388,Z7417,Z1388,Z1388⟩,(R u126 (R u121 Z2998 121) 126),(R Z4362 u124 124)⟩,⟨⟨Z653,(R Z6731 u68 68),Z653,Z653⟩,(R u1 Z1668 1),Z3428,(R (R Z4815 u93 93) u102 102)⟩,⟨⟨Z884,(R Z6907 u28 28),Z884,Z884⟩,(R u121 Z2125 121),Z3665,(R (R Z5225 u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5364 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z997 84),(R (R Z6994 u28 28) u99 99),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u108 (R u100 Z2286 100) 108),Z3780⟩,⟨⟨(R u7 Z315 7),(R (R Z5566 u93 93) u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1205 u20 20),(R Z7217 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R Z2741 u54 54) u61 61),(R Z4102 u115 115)⟩,⟨⟨(R Z492 u106 106),(R Z5761 u106 106),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7594 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u127 Z3254 127),(R (R Z4534 u102 102) u115 115)⟩,⟨⟨(R u7 Z714 7),(R Z6780 u68 68),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1908,Z3503,(R (R Z4866 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5432 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1056,Z7056,Z1056,Z1056⟩,(R u62 (R u46 Z2358 46) 62),Z3861⟩,⟨⟨(R u7 Z339 7),(R Z5609 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1265 121),(R Z7256 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2831,Z4256⟩,⟨⟨Z546,(R Z5817 u114 114),Z546,Z546⟩,⟨(R Z1579 u63 63),(R (R Z7751 u28 28) u99 99),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z3325,(R Z4576 u106 106)⟩,⟨⟨Z796,(R (R (R Z6843 u28 28) u68 68) u104 104),Z796,Z796⟩,(R u46 Z1939 46),Z3568,(R Z4980 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5468 u106 106) u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1123,Z7107,Z1123,Z1123⟩,(R u127 Z2430 127),Z3988⟩,⟨⟨(R u1 Z402 1),(R (R Z5640 u114 114) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1339,(R Z7322 u28 28),Z1339,Z1339⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4325 u102 102)⟩,⟨⟨(R Z593 u68 68),Z6230,(R Z593 u68 68),(R Z593 u68 68)⟩,Z1644,Z3376,(R Z4711 u120 120)⟩,⟨⟨(R u1 Z823 1),(R Z6891 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2053 u36 36),Z3620,(R Z5017 u106 106)⟩⟩,⟨⟨⟨Z247,(R Z5517 u93 93),Z247,Z247⟩,⟨(R u71 Z1158 71),Z7182,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u57 Z2518 57),Z4060⟩,⟨⟨Z454,(R Z5725 u102 102),Z454,Z454⟩,⟨Z1392,(R (R Z7445 u28 28) u98 98),Z1392,Z1392⟩,(R u57 Z3022 57),(R Z4386 u93 93)⟩,⟨⟨Z663,(R (R Z6738 u28 28) u68 68),Z663,Z663⟩,(R (R Z1706 u98 98) u99 99),Z3441,(R Z4828 u106 106)⟩,⟨⟨(R u84 Z892 84),(R Z6912 u104 104),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u46 Z2154 46),Z3691,(R (R Z5258 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5369 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z7013 u98 98),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R u46 Z2302 46),Z3803⟩,⟨⟨(R u71 Z319 71),(R (R Z5573 u93 93) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1220 84),(R Z7228 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2757,Z4192⟩,⟨⟨Z499,(R (R Z5766 u106 106) u124 124),Z499,Z499⟩,⟨(R u126 Z1544 126),(R Z7615 u99 99),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u127 (R Z3258 u125 125) 127),(R Z4553 u106 106)⟩,⟨⟨(R u7 Z722 7),(R Z6797 u68 68),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1919 u102 102),Z3519,(R Z4926 u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5454 u102 102) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1075 u93 93),Z7069,(R Z1075 u93 93),(R Z1075 u93 93)⟩,(R u62 (R u46 Z2365 46) 62),Z3866⟩,⟨⟨(R u7 Z343 7),(R Z5613 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),(R (R Z7273 u99 99) u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2849 u63 63),(R Z4274 u106 106)⟩,⟨⟨Z557,(R Z5958 u68 68),Z557,Z557⟩,(R (R Z1600 u79 79) u93 93),Z3335,(R (R Z4584 u106 106) u124 124)⟩,⟨⟨Z801,(R (R Z6857 u68 68) u98 98),Z801,Z801⟩,(R u7 Z1986 7),Z3579,(R Z5004 u102 102)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5476 u115 115),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1127,Z7119,Z1127,Z1127⟩,(R u127 Z2441 127),(R Z3996 u93 93)⟩,⟨⟨(R u65 Z422 65),(R (R Z5708 u102 102) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z7334,Z1358,Z1358⟩,(R u121 Z2953 121),(R Z4330 u106 106)⟩,⟨⟨Z621,(R (R Z6538 u28 28) u98 98),Z621,Z621⟩,Z1653,Z3385,(R Z4773 u102 102)⟩,⟨⟨(R u65 Z843 65),Z6895,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u57 Z2089 57),Z3642,Z5029⟩⟩,⟨⟨⟨Z270,(R (R Z5535 u93 93) u102 102),Z270,Z270⟩,⟨(R u71 Z1167 71),Z7189,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2551 121),(R Z4078 u102 102)⟩,⟨⟨Z462,(R (R Z5730 u102 102) u124 124),Z462,Z462⟩,⟨Z1423,(R Z7491 u28 28),Z1423,Z1423⟩,(R u121 Z3060 121),(R Z4430 u106 106)⟩,⟨⟨Z681,(R (R Z6743 u68 68) u104 104),Z681,Z681⟩,Z1732,Z3447,(R (R Z4849 u102 102) u106 106)⟩,⟨⟨(R Z915 u114 114),Z6920,(R Z915 u114 114),(R Z915 u114 114)⟩,Z2204,Z3706,(R Z5269 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5299 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z940 u20 20),Z6937,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u108 Z2219 108),Z3753⟩,⟨⟨(R Z295 u102 102),(R (R Z5543 u93 93) u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1175 71),Z7196,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2629,(R Z4084 u106 106)⟩,⟨⟨Z480,(R (R Z5736 u102 102) u124 124),Z480,Z480⟩,⟨(R u84 Z1434 84),(R Z7568 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u126 Z3201 126),(R (R Z4515 u102 102) u106 106)⟩,⟨⟨(R Z701 u110 110),(R Z6752 u68 68),(R Z701 u110 110),(R Z701 u110 110)⟩,(R Z1788 u36 36),Z3475,(R (R Z4856 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5376 u106 106) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z7040,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,(R (R Z2342 u110 110) u125 125),Z3830⟩,⟨⟨(R u71 Z329 71),(R Z5600 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),(R Z7241 u99 99),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2769 u125 125),(R Z4216 u106 106)⟩,⟨⟨Z515,(R (R Z5772 u106 106) u124 124),Z515,Z515⟩,⟨Z1554,(R (R Z7692 u28 28) u104 104),Z1554,Z1554⟩,(R u127 (R u126 Z3294 126) 127),(R Z4560 u106 106)⟩,⟨⟨Z770,(R Z6812 u68 68),Z770,Z770⟩,Z1925,Z3546,Z4945⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5459 u102 102) u115 115),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1088,Z7083,Z1088,Z1088⟩,Z2408,(R Z3935 u106 106)⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z5621,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z7295,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4290 u114 114)⟩,⟨⟨(R u108 Z576 108),Z6126,(R u108 Z576 108),(R u108 Z576 108)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3353,(R Z4614 u124 124)⟩,⟨⟨(R Z806 u79 79),Z6884,(R Z806 u79 79),(R Z806 u79 79)⟩,(R u7 Z1996 7),Z3610,(R (R Z5009 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5496 u114 114) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z7132 u28 28) u104 104),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u46 Z2469 46),Z4014⟩,⟨⟨(R u65 Z431 65),(R (R Z5713 u102 102) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1373,(R Z7413 u28 28),Z1373,Z1373⟩,(R u121 Z2962 121),(R Z4346 u114 114)⟩,⟨⟨(R Z650 u93 93),(R Z6725 u68 68),(R Z650 u93 93),(R Z650 u93 93)⟩,Z1658,Z3422,(R Z4794 u115 115)⟩,⟨⟨Z864,Z6903,Z864,Z864⟩,Z2105,Z3651,(R Z5211 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5346 u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z945 84),Z6968,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u108 (R u100 Z2273 100) 108),Z3763⟩,⟨⟨(R u7 Z305 7),(R (R Z5547 u93 93) u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1197,(R Z7208 u99 99),Z1197,Z1197⟩,Z2719,Z4092⟩,⟨⟨(R Z489 u106 106),(R (R Z5756 u106 106) u115 115),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1461,(R (R Z7590 u28 28) u99 99),Z1461,Z1461⟩,(R u126 Z3208 126),(R Z4526 u102 102)⟩,⟨⟨(R u7 Z707 7),(R (R Z6757 u68 68) u99 99),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1893,Z3498,(R (R Z4863 u106 106) u115 115)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5420 u93 93) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,Z7044,Z1046,Z1046⟩,(R u62 (R u46 Z2351 46) 62),Z3858⟩,⟨⟨(R u7 Z335 7),(R Z5604 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1250 57),(R (R Z7250 u28 28) u99 99),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R (R (R Z2821 u102 102) u114 114) u120 120),(R Z4246 u124 124)⟩,⟨⟨(R Z541 u79 79),(R Z5791 u115 115),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1565,(R (R Z7736 u28 28) u104 104),Z1565,Z1565⟩,Z3319,(R (R Z4570 u106 106) u115 115)⟩,⟨⟨Z780,(R (R Z6839 u28 28) u68 68),Z780,Z780⟩,Z1931,Z3563,(R Z4956 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5465 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R Z7097 u28 28),Z1118,Z1118⟩,(R Z2426 u63 63),Z3982⟩,⟨⟨(R u1 Z395 1),(R Z5635 u120 120),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1336,Z7309,Z1336,Z1336⟩,(R u57 Z2941 57),(R Z4306 u124 124)⟩,⟨⟨(R u108 Z585 108),(R Z6150 u104 104),(R u108 Z585 108),(R u108 Z585 108)⟩,Z1638,Z3372,(R Z4668 u124 124)⟩,⟨⟨(R u1 Z814 1),Z6888,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2023 71),Z3615,(R Z5014 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5510 u93 93) u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),Z7176,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2504 u104 104) u110 110),(R Z4030 u115 115)⟩,⟨⟨Z443,(R (R Z5720 u102 102) u115 115),Z443,Z443⟩,⟨Z1389,(R Z7418 u104 104),Z1389,Z1389⟩,Z3018,(R (R Z4378 u93 93) u102 102)⟩,⟨⟨Z654,(R Z6733 u68 68),Z654,Z654⟩,(R u1 Z1672 1),Z3430,(R (R Z4816 u93 93) u106 106)⟩,⟨⟨(R Z885 u20 20),(R Z6909 u98 98),(R Z885 u20 20),(R Z885 u20 20)⟩,(R u121 Z2126 121),Z3670,(R Z5228 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5365 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z998 84),(R (R Z6996 u28 28) u104 104),(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R u108 (R Z2291 u106 106) 108) u124 124),Z3783⟩,⟨⟨(R u7 Z316 7),(R (R Z5567 u93 93) u115 115),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1209 84),(R Z7220 u99 99),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R Z2744 u54 54) u61 61),(R Z4112 u120 120)⟩,⟨⟨Z493,(R (R Z5762 u106 106) u114 114),Z493,Z493⟩,⟨(R u126 Z1539 126),(R Z7596 u28 28),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u127 Z3255 127),(R (R Z4535 u102 102) u115 115)⟩,⟨⟨(R u7 Z716 7),(R (R Z6783 u28 28) u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1909,Z3505,(R Z4877 u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5433 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1070 u93 93),Z7057,(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R u62 (R u46 Z2360 46) 62),Z3862⟩,⟨⟨(R u7 Z340 7),(R Z5610 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1270 121),Z7262,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2832,(R Z4260 u93 93)⟩,⟨⟨Z547,(R Z5818 u115 115),Z547,Z547⟩,⟨(R u127 Z1586 127),(R (R Z7760 u28 28) u104 104),(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z3326,(R (R Z4578 u106 106) u120 120)⟩,⟨⟨Z797,(R (R Z6845 u28 28) u68 68),Z797,Z797⟩,Z1977,Z3570,(R Z4981 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5469 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1124,(R Z7108 u28 28),Z1124,Z1124⟩,(R u127 Z2433 127),Z3990⟩,⟨⟨(R u1 Z405 1),(R Z5643 u115 115),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1340,(R Z7325 u99 99),Z1340,Z1340⟩,(R u121 Z2949 121),(R Z4326 u102 102)⟩,⟨⟨Z599,Z6298,Z599,Z599⟩,Z1649,Z3380,(R Z4745 u114 114)⟩,⟨⟨(R u1 Z825 1),Z6892,(R u1 Z825 1),(R u1 Z825 1)⟩,(R Z2055 u36 36),Z3632,(R (R Z5018 u106 106) u120 120)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5532 u93 93) u102 102) u106 106),Z267,Z267⟩,⟨(R u71 Z1161 71),(R Z7183 u104 104),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u57 Z2521 57),Z4062⟩,⟨⟨Z455,(R (R Z5726 u102 102) u114 114),Z455,Z455⟩,⟨Z1393,(R (R Z7446 u28 28) u99 99),Z1393,Z1393⟩,(R u57 Z3034 57),(R Z4396 u93 93)⟩,⟨⟨(R u46 Z665 46),(R Z6739 u68 68),(R u46 Z665 46),(R u46 Z665 46)⟩,Z1718,Z3443,(R Z4832 u114 114)⟩,⟨⟨(R u84 Z901 84),Z6916,(R u84 Z901 84),(R u84 Z901 84)⟩,(R (R Z2160 u44 44) u58 58),Z3694,(R Z5260 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5370 u102 102) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1007 84),Z7024,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u46 Z2304 46),Z3805⟩,⟨⟨(R u71 Z321 71),(R (R Z5577 u93 93) u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,(R Z7231 u99 99),Z1222,Z1222⟩,Z2758,Z4194⟩,⟨⟨Z500,(R (R Z5768 u106 106) u114 114),Z500,Z500⟩,⟨(R u126 Z1545 126),Z7620,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u127 (R Z3259 u125 125) 127),(R Z4554 u106 106)⟩,⟨⟨(R u7 Z723 7),(R (R Z6799 u68 68) u99 99),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1920 u102 102),Z3521,(R Z4927 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5455 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,Z7070,Z1076,Z1076⟩,(R u62 (R u46 Z2367 46) 62),Z3868⟩,⟨⟨(R u7 Z344 7),(R (R Z5614 u106 106) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1288,(R Z7275 u99 99),Z1288,Z1288⟩,(R u127 Z2865 127),(R Z4276 u106 106)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5990 u28 28) u68 68),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1606,Z3337,Z4590⟩,⟨⟨Z802,(R (R (R Z6858 u68 68) u98 98) u104 104),Z802,Z802⟩,(R u7 Z1987 7),Z3589,(R Z5005 u102 102)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5482 u114 114),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1128,(R Z7128 u28 28),Z1128,Z1128⟩,(R u127 Z2444 127),(R Z4005 u102 102)⟩,⟨⟨(R u65 Z424 65),(R (R Z5709 u102 102) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),Z7367,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2955 121),(R Z4332 u106 106)⟩,⟨⟨Z625,(R Z6713 u68 68),Z625,Z625⟩,Z1654,Z3386,(R Z4782 u124 124)⟩,⟨⟨(R u65 Z845 65),(R Z6896 u104 104),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u57 Z2091 57),Z3644,(R Z5030 u114 114)⟩⟩,⟨⟨⟨Z272,(R (R (R Z5536 u93 93) u102 102) u114 114),Z272,Z272⟩,⟨(R u71 Z1169 71),Z7191,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2556 u114 114) u115 115),(R Z4080 u102 102)⟩,⟨⟨Z465,(R (R Z5732 u102 102) u114 114),Z465,Z465⟩,⟨(R u84 Z1425 84),(R Z7502 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z4440⟩,⟨⟨Z683,(R Z6745 u68 68),Z683,Z683⟩,(R Z1734 u36 36),Z3449,(R Z4850 u102 102)⟩,⟨⟨Z917,Z6921,Z917,Z917⟩,Z2207,Z3708,(R Z5270 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5316 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z941 u20 20),Z6950,(R Z941 u20 20),(R Z941 u20 20)⟩,(R u108 Z2222 108),Z3754⟩,⟨⟨(R Z296 u102 102),(R (R Z5544 u93 93) u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1182,(R Z7197 u104 104),Z1182,Z1182⟩,Z2632,Z4086⟩,⟨⟨Z483,(R (R (R Z5738 u102 102) u114 114) u115 115),Z483,Z483⟩,⟨(R u84 Z1437 84),(R Z7578 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u126 Z3203 126),(R (R Z4516 u102 102) u106 106)⟩,⟨⟨(R Z702 u110 110),(R Z6753 u68 68),(R Z702 u110 110),(R Z702 u110 110)⟩,(R Z1790 u36 36),Z3489,(R (R Z4857 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5377 u106 106) u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z7041,Z1023,Z1023⟩,(R (R Z2344 u110 110) u125 125),Z3833⟩,⟨⟨(R u71 Z332 71),(R Z5601 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),(R Z7243 u104 104),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2770 u125 125),Z4218⟩,⟨⟨Z519,(R (R (R Z5774 u106 106) u114 114) u115 115),Z519,Z519⟩,⟨Z1558,(R Z7696 u28 28),Z1558,Z1558⟩,(R u126 Z3306 126),(R Z4562 u106 106)⟩,⟨⟨Z775,(R (R Z6813 u68 68) u104 104),Z775,Z775⟩,(R u46 Z1926 46),Z3547,(R Z4946 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5460 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1103,Z7084,Z1103,Z1103⟩,Z2412,Z3939⟩,⟨⟨Z387,(R Z5622 u120 120),Z387,Z387⟩,⟨Z1317,Z7296,Z1317,Z1317⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4292 u114 114)⟩,⟨⟨Z578,(R Z6130 u28 28),Z578,Z578⟩,Z1633,Z3355,(R Z4615 u124 124)⟩,⟨⟨(R Z807 u79 79),Z6885,(R Z807 u79 79),(R Z807 u79 79)⟩,(R u7 Z1997 7),Z3611,(R (R Z5010 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5497 u114 114) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z7134 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u108 Z2486 108),Z4020⟩,⟨⟨Z436,(R (R (R Z5714 u102 102) u106 106) u120 120),Z436,Z436⟩,⟨Z1375,(R Z7415 u98 98),Z1375,Z1375⟩,(R u121 Z2963 121),(R Z4348 u114 114)⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z6726 u68 68) u104 104),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,(R u1 Z1663 1),Z3425,(R Z4797 u124 124)⟩,⟨⟨Z873,Z6904,Z873,Z873⟩,(R u121 Z2121 121),Z3661,(R Z5212 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5347 u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z948 84),Z6971,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u108 Z2275 108),Z3776⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5548 u93 93) u106 106) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1202,(R Z7210 u104 104),Z1202,Z1202⟩,Z2735,(R Z4098 u114 114)⟩,⟨⟨(R Z490 u106 106),(R Z5757 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7591 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z4528 u102 102)⟩,⟨⟨(R u7 Z710 7),(R (R Z6759 u68 68) u104 104),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1894,Z3500,(R Z4864 u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5421 u93 93) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1049,(R Z7046 u99 99),Z1049,Z1049⟩,(R u62 (R u46 Z2354 46) 62),Z3859⟩,⟨⟨(R u7 Z337 7),(R (R Z5605 u102 102) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1251 57),(R (R Z7252 u28 28) u104 104),(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2825,(R Z4248 u124 124)⟩,⟨⟨(R Z544 u79 79),(R (R Z5802 u114 114) u115 115),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1574,(R Z7738 u28 28),Z1574,Z1574⟩,Z3321,(R (R Z4571 u106 106) u115 115)⟩,⟨⟨Z782,(R (R (R Z6840 u28 28) u68 68) u98 98),Z782,Z782⟩,(R u46 Z1935 46),Z3564,(R (R Z4968 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5466 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1119,(R Z7100 u99 99),Z1119,Z1119⟩,(R Z2427 u63 63),Z3984⟩,⟨⟨(R u1 Z396 1),(R (R Z5638 u114 114) u115 115),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1337,(R Z7310 u28 28),Z1337,Z1337⟩,(R u57 Z2946 57),(R Z4314 u93 93)⟩,⟨⟨(R u108 Z588 108),Z6186,(R u108 Z588 108),(R u108 Z588 108)⟩,Z1640,Z3373,(R (R Z4683 u114 114) u120 120)⟩,⟨⟨(R u1 Z817 1),Z6889,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2044,Z3616,(R (R Z5015 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5511 u93 93) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),Z7179,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u57 Z2509 57),(R Z4042 u124 124)⟩,⟨⟨Z452,(R Z5721 u102 102),Z452,Z452⟩,⟨Z1390,Z7420,Z1390,Z1390⟩,(R u57 Z3020 57),(R (R Z4382 u93 93) u106 106)⟩,⟨⟨(R u46 Z656 46),(R Z6735 u68 68),(R u46 Z656 46),(R u46 Z656 46)⟩,(R u65 Z1703 65),Z3437,(R (R Z4820 u93 93) u114 114)⟩,⟨⟨(R Z888 u20 20),(R Z6910 u99 99),(R Z888 u20 20),(R Z888 u20 20)⟩,(R u121 Z2128 121),Z3689,(R Z5231 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5366 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1001 84),(R Z6998 u28 28),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2295,Z3784⟩,⟨⟨(R u7 Z317 7),(R (R Z5569 u93 93) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1213 84),(R Z7222 u104 104),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2748,(R Z4114 u124 124)⟩,⟨⟨Z496,(R (R Z5763 u106 106) u115 115),Z496,Z496⟩,⟨(R u126 Z1541 126),(R Z7612 u99 99),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u127 Z3256 127),(R (R Z4546 u102 102) u124 124)⟩,⟨⟨(R u7 Z719 7),(R (R Z6786 u68 68) u99 99),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1911,Z3506,(R Z4883 u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5434,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1072,(R Z7058 u28 28),Z1072,Z1072⟩,(R u62 (R u46 Z2362 46) 62),Z3863⟩,⟨⟨(R u7 Z341 7),(R (R Z5611 u106 106) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1271 121),(R Z7266 u98 98),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2837,(R Z4270 u102 102)⟩,⟨⟨Z548,(R (R Z5826 u114 114) u124 124),Z548,Z548⟩,(R u127 Z1588 127),Z3327,(R (R Z4579 u106 106) u120 120)⟩,⟨⟨Z799,(R (R Z6847 u28 28) u68 68),Z799,Z799⟩,(R u7 Z1981 7),Z3572,Z4983⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5470 u106 106) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1125,Z7109,Z1125,Z1125⟩,(R u127 Z2435 127),Z3992⟩,⟨⟨(R u65 Z415 65),(R (R Z5644 u115 115) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,Z7329,Z1341,Z1341⟩,(R u121 Z2951 121),(R Z4327 u102 102)⟩,⟨⟨Z609,(R Z6310 u28 28),Z609,Z609⟩,Z1651,Z3382,(R Z4749 u124 124)⟩,⟨⟨(R u1 Z827 1),(R Z6893 u98 98),(R u1 Z827 1),(R u1 Z827 1)⟩,Z2083,Z3635,(R (R Z5019 u106 106) u124 124)⟩⟩,⟨⟨⟨Z268,(R (R Z5533 u93 93) u102 102),Z268,Z268⟩,⟨(R u71 Z1163 71),Z7185,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u57 Z2524 57),Z4064⟩,⟨⟨Z456,(R (R Z5727 u102 102) u115 115),Z456,Z456⟩,⟨Z1421,(R Z7450 u28 28),Z1421,Z1421⟩,(R u127 (R u121 Z3056 121) 127),(R (R Z4402 u93 93) u115 115)⟩,⟨⟨Z679,(R (R Z6740 u68 68) u98 98),Z679,Z679⟩,Z1720,Z3445,(R Z4833 u115 115)⟩,⟨⟨(R u84 Z902 84),Z6917,(R u84 Z902 84),(R u84 Z902 84)⟩,Z2189,Z3696,(R Z5261 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5373 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z7028 u104 104),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,Z2310,Z3823⟩,⟨⟨(R u71 Z322 71),(R (R Z5582 u93 93) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1225 84),Z7232,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2761,Z4196⟩,⟨⟨Z503,(R (R Z5769 u106 106) u115 115),Z503,Z503⟩,⟨(R u126 Z1546 126),(R Z7624 u104 104),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u127 (R Z3260 u125 125) 127),(R Z4555 u106 106)⟩,⟨⟨(R u7 Z725 7),(R (R Z6808 u28 28) u68 68),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1921 u102 102),Z3522,Z4929⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5456 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,(R Z7072 u28 28),Z1077,Z1077⟩,(R u62 (R u46 Z2368 46) 62),Z3875⟩,⟨⟨(R u71 Z362 71),(R (R Z5615 u106 106) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1296,(R Z7278 u104 104),Z1296,Z1296⟩,(R u127 Z2866 127),Z4278⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z6030,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1614,Z3339,(R Z4598 u114 114)⟩,⟨⟨Z803,(R (R (R Z6864 u68 68) u99 99) u104 104),Z803,Z803⟩,(R u7 Z1990 7),Z3591,(R (R Z5006 u102 102) u114 114)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z5483 u115 115),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1129,(R (R Z7129 u28 28) u98 98),Z1129,Z1129⟩,(R Z2449 u79 79),(R Z4006 u102 102)⟩,⟨⟨(R u65 Z427 65),(R (R Z5710 u102 102) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),Z7398,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2956 121),Z4334⟩,⟨⟨Z632,(R Z6714 u68 68),Z632,Z632⟩,Z1655,Z3388,(R Z4788 u102 102)⟩,⟨⟨(R u65 Z854 65),Z6898,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u57 Z2095 57),Z3645,(R Z5033 u120 120)⟩⟩,⟨⟨⟨Z287,(R (R Z5538 u93 93) u102 102),Z287,Z287⟩,⟨(R u71 Z1171 71),(R Z7192 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4081 u106 106)⟩,⟨⟨Z469,(R (R Z5733 u102 102) u115 115),Z469,Z469⟩,⟨(R u84 Z1428 84),Z7503,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4443⟩,⟨⟨Z689,(R Z6747 u68 68),Z689,Z689⟩,Z1779,Z3469,(R (R Z4853 u102 102) u114 114)⟩,⟨⟨Z932,(R Z6922 u28 28),Z932,Z932⟩,(R Z2212 u44 44),Z3713,(R Z5290 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18568 ok18568)
