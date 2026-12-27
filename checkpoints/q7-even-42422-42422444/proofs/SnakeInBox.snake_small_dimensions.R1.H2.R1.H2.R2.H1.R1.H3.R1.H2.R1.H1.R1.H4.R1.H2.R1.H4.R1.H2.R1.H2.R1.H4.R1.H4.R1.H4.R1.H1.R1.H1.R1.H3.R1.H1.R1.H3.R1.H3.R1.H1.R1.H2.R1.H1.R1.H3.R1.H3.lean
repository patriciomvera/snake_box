import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s38681 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819740903416971292) (lf 738675007189975066) (lf 90117)) (node (lf 12819095703) (lf 8855337969871575646252) (lf 12819095703) (lf 12819095703)) (node (lf 860289795624386718) (lf 8412724213885960978504) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789637) (lf 134702926594110) (lf 15369789637) (lf 15369789637))) (node (node (lf 614411) (lf 1008922871206674439) (lf 7231979452087373643814) (lf 614411)) (node (lf 12282290339) (lf 8855337974269622157364) (lf 12282290339) (lf 12282290339)) (node (lf 1646665) (lf 1117018059967332442) (lf 1646665) (lf 1646665)) (node (lf 131957436235982) (lf 7231799291609604079624) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14027202705) (lf 9150395792063801491480) (lf 8781587032269226901566) (lf 14027202705)) (node (lf 3288719399) (lf 8265060179407863906358) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 1103478675124649996) (lf 16040730831) (lf 16040730831)) (node (lf 8121139288) (lf 7674512144379207122956) (lf 8121139288) (lf 8121139288))) (node (node (lf 10671562903) (lf 9150620972045170425880) (lf 10671562903) (lf 10671562903)) (node (lf 99517816152213) (lf 9150593969139103825978) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826967) (lf 134700509888538) (lf 1826967) (lf 1826967)) (node (lf 3326231) (lf 7453223277486374420500) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204363) (lf 1116987274916986924) (lf 8781415875692177211418) (lf 1204363)) (node (lf 2617548835) (lf 1008900880974168108) (lf 2617548835) (lf 2617548835)) (node (lf 1614019) (lf 8265096220299510841420) (lf 1614019) (lf 1614019)) (node (lf 16040911075) (lf 134702925807678) (lf 16040911075) (lf 16040911075))) (node (node (lf 112711552868493) (lf 136347495645195) (lf 101166478983210) (lf 112711552868493)) (node (lf 1368201) (lf 1035926877187555380) (lf 1368201) (lf 1368201)) (node (lf 50033081294923) (lf 1035953265735155812) (lf 50033081294923) (lf 50033081294923)) (node (lf 141303419363537) (lf 7674584199774221926408) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14161240211) (lf 8412553050711841521688) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 1116992771199811638) (lf 12819226791) (lf 12819226791)) (node (lf 101553901283135817486237712) (lf 1130488178797658132) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7449862207) (lf 7453223273088327909388) (lf 7449862207) (lf 7449862207))) (node (node (lf 10268876937) (lf 1116978477548437532) (lf 10268876937) (lf 10268876937)) (node (lf 135802102669463) (lf 112156226453568) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909905947) (lf 134701180977188) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326247) (lf 7231979442191768993812) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 1080963973643681803) (lf 1071941381092212762) (lf 4630683653)) (node (lf 15235113123) (lf 1116987273641803820) (lf 15235113123) (lf 15235113123)) (node (lf 55530505183301) (lf 9150621000632472748108) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876169) (lf 134704133767248) (lf 1876169) (lf 1876169))) (node (node (lf 253959) (lf 126450951569419) (lf 7453367408067613327408) (lf 253959)) (node (lf 90068884478223274941366282) (lf 1116991671688314932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 1103472077786349576) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023669) (lf 7674638242969750470664) (lf 2023669) (lf 2023669))) (node (node (lf 86321931657363) (lf 900803494398197784) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702701) (lf 954865381221597242) (lf 11879702701) (lf 11879702701)) (node (lf 132506252353681) (lf 134700107235348) (lf 132506252353681) (lf 132506252353681)) (node (lf 3285391) (lf 909828289194442764) (lf 3285391) (lf 3285391))) (node (node (lf 102814874558611) (lf 7822230229749414133804) (lf 102814874558611) (lf 102814874558611)) (node (lf 136901614280857) (lf 131948912263232) (lf 136901614280857) (lf 136901614280857)) (node (lf 123160269275294) (lf 1130517866820010022) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227973) (lf 738672808166719510) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 123151745286155) (lf 882795692824231972) (lf 1122313)) (node (lf 15369347237) (lf 837768493851426868) (lf 15369347237) (lf 15369347237)) (node (lf 117111747289221) (lf 8855464092651374805076) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177901) (lf 8781280757807751200776) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187857) (lf 7379472332187444281368) (lf 999906881764573252) (lf 1187857)) (node (lf 26391299309580) (lf 1008906378532094006) (lf 26391299309580) (lf 26391299309580)) (node (lf 130305886822541) (lf 1130517864806744072) (lf 130305886822541) (lf 130305886822541)) (node (lf 2040053) (lf 7674755336560062316552) (lf 2040053) (lf 2040053))) (node (node (lf 6641530511650192507012) (lf 954846691000483864) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282405043) (lf 8265060181606887161914) (lf 12282405043) (lf 12282405043)) (node (lf 1728659) (lf 1130517865746268182) (lf 1728659) (lf 1728659)) (node (lf 3162383) (lf 6124994653782087483412) (lf 3162383) (lf 3162383))) (node (node (lf 10537312397) (lf 837764095804915756) (lf 10537312397) (lf 10537312397)) (node (lf 1126004372998078634) (lf 8412634141893413404744) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6778806307) (lf 1130534359763107882) (lf 6778806307) (lf 6778806307)) (node (lf 3211615) (lf 855785094336987158) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 548871) (lf 954848888546885643) (lf 828753601236353050) (lf 548871)) (node (lf 15100797081) (lf 8265060173910305767468) (lf 15100797081) (lf 15100797081)) (node (lf 105015575691422) (lf 9150593976835685220424) (lf 105015575691422) (lf 105015575691422)) (node (lf 9003074083391570215076) (lf 138002266783818) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1663115) (lf 1080980466318344199) (lf 7453367402570055188518) (lf 1663115)) (node (lf 15503646887) (lf 918833287144243252) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852041) (lf 131948912394330) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080995317645164718) (lf 8781325793804024987656) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5570207763) (lf 7822239225953552613400) (lf 1071964470836396100) (lf 5570207763)) (node (lf 4228243499) (lf 954863182601158710) (lf 4228243499) (lf 4228243499)) (node (lf 1827023) (lf 1130507969470382092) (lf 1827023) (lf 1827023)) (node (lf 17249018041) (lf 6124994649384040972300) (lf 17249018041) (lf 17249018041))) (node (node (lf 819742003801809042) (lf 9150359765465805717532) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1098977826827436180) (lf 1080966172667363386) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526963769429) (lf 1103473179177041956) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 7453232284685629177876) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 1008905281906409524) (lf 792718202718519322) (lf 1597587)) (node (lf 3422871587) (lf 1080958476085837868) (lf 3422871587) (lf 3422871587)) (node (lf 1663171) (lf 1026932871938129996) (lf 1663171) (lf 1663171)) (node (lf 16711999717) (lf 1130514570298343492) (lf 16711999717) (lf 16711999717))) (node (node (lf 112711552966797) (lf 123152416636939) (lf 855777393594843178) (lf 112711552966797)) (node (lf 12416491657) (lf 8412724202890844700724) (lf 12416491657) (lf 12416491657)) (node (lf 58829979607107) (lf 1117018059967381604) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507057660081) (lf 828753600028393480) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 29139004465171) (lf 9150422813661565763608) (lf 29139004465171) (lf 29139004465171)) (node (lf 1450033) (lf 9150593966940080570422) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 1130496974890811412) (lf 123709085573325) (lf 123709085573325)) (node (lf 7382745150) (lf 7674593209172499939340) (lf 7382745150) (lf 7382745150))) (node (node (lf 828746454143238280) (lf 954848888949997596) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651925142) (lf 1117004865827602496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51683154083866) (lf 1130534359360454692) (lf 51683154083866) (lf 51683154083866)) (node (lf 3260715) (lf 909808494495481876) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074084997) (lf 102263910252602) (lf 765702102512386084) (lf 11074084997)) (node (lf 55528894275619) (lf 7379517383576880857140) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926090784102505085681668) (lf 1008922871206723668) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2040009) (lf 134705073340504) (lf 2040009) (lf 2040009))) (node (node (lf 81605370723245044590002182) (lf 131948912394251) (lf 909823887658270768) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 7822257256844736544822) (lf 102815948431523) (lf 102815948431523)) (node (lf 43985633099844) (lf 1103475376321282056) (lf 43985633099844) (lf 43985633099844)) (node (lf 2007219) (lf 882806691161735176) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670547) (lf 900803495471939608) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174686381) (lf 1035930175722225722) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609906966672) (lf 1130488178931875862) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3178761) (lf 7453340366678639755276) (lf 3178761) (lf 3178761))) (node (node (lf 837755303000948874) (lf 9150395803058917769260) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 34638576115755) (lf 1080987063388209216) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510329944) (lf 1103512761730449446) (lf 6510329944) (lf 6510329944)) (node (lf 3162443) (lf 7674593214670058078230) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205143286557491204) (lf 131948912050187) (lf 7453250308979743342630) (lf 9740205143286557491204)) (node (lf 99517413499013) (lf 98962086821940) (lf 99517413499013) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 9150621005030519259220) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1080994217999302828) (lf 6493920521460625080328) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3288473609) (lf 8486276976612030644248) (lf 114361558040656) (lf 3288473609)) (node (lf 97318390292621) (lf 1080963973643763766) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 1130525561388253192) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 991351) (lf 8781587002582412951560) (lf 991351) (lf 991351))) (node (node (lf 7822230220957683957892) (lf 1035911484024766488) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550856883) (lf 8265096210403906191418) (lf 12550856883) (lf 12550856883)) (node (lf 48384216547396) (lf 1130534358420930582) (lf 48384216547396) (lf 48384216547396)) (node (lf 3293455) (lf 7231799298206673846292) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 94564040310828) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 954873078205808712) (lf 1564735) (lf 1564735)) (node (lf 7181459491) (lf 1103489672657010736) (lf 7181459491) (lf 7181459491)) (node (lf 3342687) (lf 101165136805910) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286739) (lf 1116978478823964700) (lf 747682206444732442) (lf 286739)) (node (lf 15100747921) (lf 9150503889449974857772) (lf 15100747921) (lf 15100747921)) (node (lf 4362584112) (lf 9150611991234194735176) (lf 4362584112) (lf 4362584112)) (node (lf 64878568857698) (lf 134705074077790) (lf 64878568857698) (lf 64878568857698))) (node (node (lf 42334217674757) (lf 123154631229530) (lf 909818390100131878) (lf 42334217674757)) (node (lf 12416508069) (lf 8265096207105371308084) (lf 12416508069) (lf 12416508069)) (node (lf 1712329) (lf 1026943867457142880) (lf 1712329) (lf 1712329)) (node (lf 7584202832) (lf 6493947543058389352456) (lf 7584202832) (lf 7584202832))) (node (node (lf 10134659219) (lf 8486322012608304431128) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 954863183674900534) (lf 7449600047) (lf 7449600047)) (node (lf 44535523156041) (lf 1130517865075179532) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056429) (lf 8781325796003048243212) (lf 2056429) (lf 2056429))) (node (node (lf 48929945346057) (lf 6863008536317934354460) (lf 48929945346057) (lf 48929945346057)) (node (lf 30239992635415) (lf 954873077803057216) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865689) (lf 1130500274499485732) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195173) (lf 8781415872393642328084) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 1116991672963498036) (lf 101165405241370) (lf 872488965)) (node (lf 11208532131) (lf 9150593961442522431532) (lf 11208532131) (lf 11208532131)) (node (lf 15235375299) (lf 8412724216084984234060) (lf 15235375299) (lf 15235375299)) (node (lf 16175128777) (lf 1130525565414785092) (lf 16175128777) (lf 16175128777))) (node (node (lf 7527046286980976582794) (lf 1035953265466703883) (lf 8191264189316566958122) (lf 7527046286980976582794)) (node (lf 1515697) (lf 9150593965840568942644) (lf 1515697) (lf 1515697)) (node (lf 99740291233317385788735498) (lf 1117024657037197418) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9445818464107209818288) (lf 747672310840082440) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 29138736029701) (lf 1008889885857677336) (lf 29138736029701) (lf 29138736029701)) (node (lf 62126769446957) (lf 9150611981338590085174) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085556937) (lf 138001058529300) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303889133792) (lf 7453250294686092181516) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 50031738724379) (lf 1080949679992815644) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639157) (lf 1035944469373550656) (lf 12416639157) (lf 12416639157)) (node (lf 6510338139) (lf 134702523793446) (lf 6510338139) (lf 6510338139)) (node (lf 3244337) (lf 6125012669280108625942) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221601413) (lf 102261695397899) (lf 909828290805055524) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 8264961099116549947444) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289283) (lf 1117009263874228308) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076604459) (lf 1130534363252768862) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695889) (lf 136348770959466) (lf 1071953475720118320) (lf 1695889)) (node (lf 837764100167843978) (lf 8486340043499488362550) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082885) (lf 134702523547656) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 999900281473581064) (lf 2023603) (lf 2023603))) (node (node (lf 117108525703317) (lf 8265060162915189489688) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466419) (lf 7527172404258653405242) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 1130496975025029142) (lf 6107603027) (lf 6107603027)) (node (lf 3293449) (lf 7453367388276404027404) (lf 3293449) (lf 3293449))) (node (node (lf 15944663597068) (lf 8412535047308448284716) (lf 15944663597068) (lf 15944663597068)) (node (lf 34088820293674) (lf 1080989262411497536) (lf 34088820293674) (lf 34088820293674)) (node (lf 15101321425) (lf 1130507971483648042) (lf 15101321425) (lf 15101321425)) (node (lf 3342667) (lf 7231889371298733047830) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13490004101) (lf 1008918473160097803) (lf 8781442903887011250214) (lf 13490004101)) (node (lf 8412526040113556504708) (lf 98963160563764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167501956) (lf 1026943867054456922) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7584211047) (lf 7674512142180183867400) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187981) (lf 6715425574329711493144) (lf 130854232637528) (lf 1187981)) (node (lf 130303739076749) (lf 900819987072614454) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 1130484879725854732) (lf 6376005711) (lf 6376005711)) (node (lf 974903) (lf 6051198665889813790732) (lf 974903) (lf 974903))) (node (node (lf 30238650327059) (lf 8486511163792654336024) (lf 30238650327059) (lf 30238650327059)) (node (lf 12550824083) (lf 1026922976333479994) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 1130500273828397082) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227925) (lf 8781325800401094754324) (lf 3227925) (lf 3227925))) (node (node (lf 6375858207) (lf 1116987273641459756) (lf 6375858207) (lf 6375858207)) (node (lf 4362592311) (lf 954873079279550536) (lf 4362592311) (lf 4362592311)) (node (lf 15504007363) (lf 1103496269726875696) (lf 15504007363) (lf 15504007363)) (node (lf 3342703) (lf 7674755344256643710998) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1138821) (lf 1008900883859898412) (lf 7453250302382673575962) (lf 1138821)) (node (lf 123155906789520) (lf 8486457131592242069548) (lf 123155906789520) (lf 123155906789520)) (node (lf 5570601027) (lf 1080973869248757832) (lf 5570601027) (lf 5570601027)) (node (lf 1958119) (lf 1103489673596534846) (lf 1958119) (lf 1958119))) (node (node (lf 81000834017446539126980612) (lf 9329000538) (lf 7453277332776530870314) (lf 81000834017446539126980612)) (node (lf 11879637129) (lf 8855392017465150701620) (lf 11879637129) (lf 11879637129)) (node (lf 114912455598217) (lf 9150621011627589025888) (lf 114912455598217) (lf 114912455598217)) (node (lf 7583957040) (lf 7674539163777948139528) (lf 7583957040) (lf 7583957040))) (node (node (lf 10403111059) (lf 7379535382582227583000) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 1026920777310224438) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192781) (lf 1103512759985618956) (lf 62128917192781) (lf 62128917192781)) (node (lf 140754267570412) (lf 7010456379322219577356) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 84122774184073) (lf 9150404801462079504412) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957911) (lf 109958276907072) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426767385) (lf 1103489671851704356) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211559) (lf 855785094202769428) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 100059853537291) (lf 909811793030365210) (lf 1409392645)) (node (lf 11476983971) (lf 1035922479409578028) (lf 11476983971) (lf 11476983971)) (node (lf 46734412128323) (lf 8486529206778466173004) (lf 46734412128323) (lf 46734412128323)) (node (lf 16712081637) (lf 134703731114058) (lf 16712081637) (lf 16712081637))) (node (node (lf 385041) (lf 1117018059967332359) (lf 7231979457584931782704) (lf 385041)) (node (lf 1400875) (lf 1035926877456089140) (lf 1400875) (lf 1400875)) (node (lf 113263389532298) (lf 1130484879457419272) (lf 113263389532298) (lf 113263389532298)) (node (lf 811091) (lf 765686709349597192) (lf 811091) (lf 811091))) (node (node (lf 46732801122309) (lf 1080947480969347096) (lf 46732801122309) (lf 46732801122309)) (node (lf 11216124826914795126800) (lf 1116992771199942710) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085556881) (lf 1103492969312894996) (lf 123709085556881) (lf 123709085556881)) (node (lf 3219847) (lf 7453277316283856453644) (lf 3219847) (lf 3219847))) (node (node (lf 85232590831888008332066826) (lf 1116978477548781596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 123151745499200) (lf 16711622839) (lf 16711622839)) (node (lf 6376087583) (lf 1130511269750145062) (lf 6376087583) (lf 6376087583)) (node (lf 3211583) (lf 693636811892932630) (lf 3211583) (lf 3211583)))) (node (node (node (lf 7231862348606289805445) (lf 1116994970222804999) (lf 7674701308757696561188) (lf 7231862348606289805445)) (node (lf 125905692565667) (lf 9150404814656219037748) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840344261) (lf 8855446078252865290324) (lf 125907840344261) (lf 125907840344261)) (node (lf 60480320782378) (lf 6272523563778688778248) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1433759) (lf 7822122132363240767512) (lf 104465953390654) (lf 1433759)) (node (lf 26941055131661) (lf 900819985864589366) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871693) (lf 1103489669972656136) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859795) (lf 855758701897170952) (lf 1859795) (lf 1859795))) (node (node (lf 99516339626117) (lf 954846689926742040) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557187603) (lf 8855337977568157040698) (lf 3557187603) (lf 3557187603)) (node (lf 1745107) (lf 1130507970141470742) (lf 1745107) (lf 1745107)) (node (lf 3244301) (lf 8191264172823892541452) (lf 3244301) (lf 3244301))) (node (node (lf 1946320908) (lf 7379535393577343860780) (lf 1946320908) (lf 1946320908)) (node (lf 105015911276715) (lf 136347495776320) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859683) (lf 1130517867088445482) (lf 1859683) (lf 1859683)) (node (lf 3178841) (lf 8781415873493153955862) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1138699) (lf 112157300195339) (lf 936849888703545382) (lf 1138699)) (node (lf 10847144907794593103878) (lf 7822320306140008218676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695939) (lf 1117015860944044122) (lf 1695939) (lf 1695939)) (node (lf 7449960527) (lf 6124994647185017716744) (lf 7449960527) (lf 7449960527))) (node (node (lf 11879456905) (lf 810731501850624024) (lf 8781532989073698357310) (lf 11879456905)) (node (lf 1062944631225090188) (lf 8855337975369133785142) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449862223) (lf 1130493675819008012) (lf 7449862223) (lf 7449862223)) (node (lf 2023655) (lf 828743704692031500) (lf 2023655) (lf 2023655))) (node (node (lf 10256632915856673923078) (lf 1026904285038542872) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3557179412) (lf 1116994970223067194) (lf 3557179412) (lf 3557179412)) (node (lf 134154714382484) (lf 1103489671180615706) (lf 134154714382484) (lf 134154714382484)) (node (lf 3211543) (lf 7231817312605183361044) (lf 3211543) (lf 3211543))) (node (node (lf 1826975) (lf 8265042159511796252716) (lf 1826975) (lf 1826975)) (node (lf 4228341791) (lf 1026930672914874440) (lf 4228341791) (lf 4228341791)) (node (lf 6778798148) (lf 1103503966308384816) (lf 6778798148) (lf 6778798148)) (node (lf 837753102903230488) (lf 1071939182068957206) (lf 837753102903230488) (lf 837753102903230488)))))) (node (node (node (node (node (lf 155653) (lf 837755301926486044) (lf 8781388854094412939290) (lf 155653)) (node (lf 14966841503) (lf 9150485875051465343020) (lf 14966841503) (lf 14966841503)) (node (lf 105015844192430) (lf 8486511190180933402696) (lf 105015844192430) (lf 105015844192430)) (node (lf 125909316706469) (lf 138001461477438) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155211) (lf 1008922871206674443) (lf 7453340380972290916390) (lf 1155211)) (node (lf 15503515811) (lf 9150485879449511854132) (lf 15503515811) (lf 15503515811)) (node (lf 48933703852101) (lf 126450951569498) (lf 48933703852101) (lf 48933703852101)) (node (lf 131957436235950) (lf 7453160220494521352200) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1204243) (lf 6863008534118911098904) (lf 1071961172301512766) (lf 1204243)) (node (lf 4228259887) (lf 8412634131997808754742) (lf 4228259887) (lf 4228259887)) (node (lf 1695947) (lf 1130500272888872972) (lf 1695947) (lf 1695947)) (node (lf 991350) (lf 666609716570521612) (lf 991350) (lf 991350))) (node (node (lf 12282175639) (lf 1080947480969691160) (lf 12282175639) (lf 12282175639)) (node (lf 101716973625493) (lf 8855464078357723643962) (lf 101716973625493) (lf 101716973625493)) (node (lf 2023575) (lf 137999044771866) (lf 2023575) (lf 2023575)) (node (lf 3162395) (lf 738671708655091732) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335435) (lf 837768496066019380) (lf 7231916395095520575514) (lf 1335435)) (node (lf 2885984291) (lf 1026915279752085548) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 954875278302806092) (lf 13624713411) (lf 13624713411)) (node (lf 16577847527) (lf 138001460691006) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049477) (lf 136348770959450) (lf 7231979454286396899370) (lf 95118293049477)) (node (lf 12416589989) (lf 98963160776756) (lf 12416589989) (lf 12416589989)) (node (lf 50032947060803) (lf 8855473108646722584676) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507191877809) (lf 738665111585325064) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7748434236364146507923) (lf 8486340027006813945880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 8412724203990356328502) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298487312) (lf 1103472078591655956) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7919747166) (lf 738667310608580620) (lf 7919747166) (lf 7919747166))) (node (node (lf 12416393365) (lf 8265042150715703230492) (lf 12416393365) (lf 12416393365)) (node (lf 105015642742935) (lf 1026932871938015296) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 1103503965503078436) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162411) (lf 7453340371076686266388) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 1116992772475125814) (lf 828753601907441700) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 9150666019036560490540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 1080976068272013388) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712081609) (lf 1130525566220091472) (lf 16712081609) (lf 16712081609))) (node (node (lf 385055) (lf 126453166194790) (lf 7674728336952530599984) (lf 385055)) (node (lf 90068884532267570048622602) (lf 9150666023434607001652) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921869) (lf 1130493675550572552) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056437) (lf 792708307113869320) (lf 2056437) (lf 2056437))) (node (node (lf 99516071190675) (lf 8265042148516679974936) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030849709) (lf 102260621705274) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609906966728) (lf 1130525562193559572) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3293443) (lf 101164465717260) (lf 3293443) (lf 3293443))) (node (node (lf 6862900449933387776138) (lf 8264952087519248678956) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622809) (lf 136347495645248) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 134701315194918) (lf 1843297) (lf 1843297)) (node (lf 3260741) (lf 6494001593950499291158) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9739988966106397196292) (lf 125353654517824) (lf 7674755351953225105444) (lf 9739988966106397196292)) (node (lf 12148056197) (lf 9150422829054728552500) (lf 12148056197) (lf 12148056197)) (node (lf 125907840311429) (lf 9150611997831264501844) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676941) (lf 5534689829625983565832) (lf 15906676941) (lf 15906676941))) (node (node (lf 1140957193) (lf 7822194189957278826520) (lf 1071964475802632260) (lf 1140957193)) (node (lf 24741830492172) (lf 1026920777310011446) (lf 24741830492172) (lf 24741830492172)) (node (lf 1062963875027697860) (lf 134699301928968) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007269) (lf 909801897425715208) (lf 2007269) (lf 2007269))) (node (node (lf 7822122132367603810436) (lf 8855392002071987912728) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550840499) (lf 918836585679126586) (lf 12550840499) (lf 12550840499)) (node (lf 1744981) (lf 134700241453078) (lf 1744981) (lf 1744981)) (node (lf 3211535) (lf 6272568606372032331796) (lf 3211535) (lf 3211535))) (node (node (lf 86321998758028) (lf 9150422824656682041388) (lf 86321998758028) (lf 86321998758028)) (node (lf 1126004372998078618) (lf 8486421118188385828936) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181492323) (lf 134702523875376) (lf 7181492323) (lf 7181492323)) (node (lf 3277151) (lf 882806692101259286) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 155659) (lf 85767946993675) (lf 7231871359099246788634) (lf 155659)) (node (lf 10537345169) (lf 8486421102795223040044) (lf 10537345169) (lf 10537345169)) (node (lf 860289795624386718) (lf 8486529204579442917448) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1892455) (lf 134704134553680) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 1117009263874179079) (lf 7674728331454972461094) (lf 1155085)) (node (lf 127005875298467) (lf 8855355988668131672116) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399365) (lf 136347495776346) (lf 14027399365) (lf 14027399365)) (node (lf 131407076245678) (lf 6051225685288554807304) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812127763) (lf 819738701105381400) (lf 8781587038866296668234) (lf 1812127763)) (node (lf 7449468971) (lf 8265096208204882935862) (lf 7449468971) (lf 7449468971)) (node (lf 1958095) (lf 1103489670241091596) (lf 1958095) (lf 1958095)) (node (lf 1153058410315284664) (lf 6272568601973985820684) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1253401) (lf 7822230220953321111580) (lf 1253401) (lf 1253401)) (node (lf 1098979476296204436) (lf 1116994970223198266) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287332377) (lf 1130494776941264932) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293467) (lf 747678907909849108) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597603) (lf 1026919677798285323) (lf 855785094605422618) (lf 1597603)) (node (lf 6644097059) (lf 1116987273641672748) (lf 6644097059) (lf 6644097059)) (node (lf 1728707) (lf 112157300310092) (lf 1728707) (lf 1728707)) (node (lf 15504023753) (lf 1103496271069052996) (lf 15504023753) (lf 15504023753))) (node (node (lf 6346382602072256233604) (lf 1080987063388209163) (lf 8781505956480817807402) (lf 6346382602072256233604)) (node (lf 1515685) (lf 8486511179185817124916) (lf 1515685) (lf 1515685)) (node (lf 99739700883462732043010058) (lf 9150666049822886068324) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17248952529) (lf 7231871349203642138632) (lf 17248952529) (lf 17248952529))) (node (node (lf 46732801122323) (lf 900803493190172696) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416622125) (lf 8486529194683838267446) (lf 35737416622125) (lf 35737416622125)) (node (lf 132505178595533) (lf 1103478675661520916) (lf 132505178595533) (lf 132505178595533)) (node (lf 17249018097) (lf 747674509863337996) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269787) (lf 9150539909450900865052) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 116554273030208) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51683154018330) (lf 1130496976098770982) (lf 51683154018330) (lf 51683154018330)) (node (lf 3309867) (lf 8191264177221939052564) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 1008908580441292858) (lf 7453277329477995986980) (lf 13221568645)) (node (lf 55528894341157) (lf 7527091336166825705524) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 1035944469373599828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117024664420122824) (lf 138003608223832) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1187979) (lf 131950724382826) (lf 8191264192615101841456) (lf 1187979)) (node (lf 102816082649251) (lf 837769592289312822) (lf 102816082649251) (lf 102816082649251)) (node (lf 43985633099788) (lf 1130496974085505032) (lf 43985633099788) (lf 43985633099788)) (node (lf 2056439) (lf 909828288926007304) (lf 2056439) (lf 2056439))) (node (node (lf 117110136283283) (lf 8855337958876459368472) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030833297) (lf 102261695447098) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609906933904) (lf 1103472078725873686) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3211529) (lf 7674701295563557027852) (lf 3211529) (lf 3211529))) (node (node (lf 837756402512576650) (lf 7379517379178834346028) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576115739) (lf 1117015860944044096) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510329936) (lf 1130534359494672422) (lf 6510329936) (lf 6510329936)) (node (lf 3195211) (lf 747680007421476886) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740205143287027277830) (lf 109960491647048) (lf 828759099599880230) (lf 9740205143287027277830)) (node (lf 125906229502117) (lf 1008905279020466228) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 1080980466318524500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1957999) (lf 828743704423596040) (lf 1957999) (lf 1957999))) (node (node (lf 5435957257) (lf 774702705905336344) (lf 999913478834339920) (lf 5435957257)) (node (lf 95119232770189) (lf 1116992771199598646) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027648652) (lf 1103512759717183496) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8121147495) (lf 1071931485487562760) (lf 8121147495) (lf 8121147495))) (node (node (lf 7822230220957885309060) (lf 83569997987864) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282388643) (lf 8412670162993851039802) (lf 12282388643) (lf 12282388643)) (node (lf 48384216547348) (lf 1130493676758532122) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326223) (lf 7453160227091591118868) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 1026915279751872556) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244535) (lf 8265096218100487585864) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 1130511270421233712) (lf 15504023779) (lf 15504023779)) (node (lf 3244399) (lf 7453340372176197894166) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 548883) (lf 810742494416699403) (lf 8781397861293667696666) (lf 548883)) (node (lf 86871888822416) (lf 954857685043019820) (lf 86871888822416) (lf 86871888822416)) (node (lf 532528) (lf 1035937872572366920) (lf 532528) (lf 532528)) (node (lf 531485236082262054) (lf 138003608961118) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 42334217805837) (lf 126450683035659) (lf 8191264187117543702566) (lf 42334217805837)) (node (lf 11208532105) (lf 8412670159695316156468) (lf 11208532105) (lf 11208532105)) (node (lf 14027399305) (lf 8855464099248444571744) (lf 14027399305) (lf 14027399305)) (node (lf 7584202800) (lf 828747002958528520) (lf 7584202800) (lf 7584202800))) (node (node (lf 10403094675) (lf 8855256894083166552088) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 8855392018564662329398) (lf 11879702699) (lf 11879702699)) (node (lf 62127843434569) (lf 134699570364428) (lf 62127843434569) (lf 62127843434569)) (node (lf 2105589) (lf 6125012663782550487052) (lf 2105589) (lf 2105589))) (node (node (lf 48929945329673) (lf 819740898383806492) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638307581975) (lf 109957203165248) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 134702523777060) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227941) (lf 7453277320681902964756) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 837769590141796359) (lf 7453340374375221149722) (lf 1409359877)) (node (lf 11476967587) (lf 1026915280154820652) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 1008918473831350348) (lf 1613893) (lf 1613893)) (node (lf 1974503) (lf 1103512763743715396) (lf 1974503) (lf 1974503))) (node (node (lf 7527046286980775231620) (lf 125351439925259) (lf 8781559999676346351658) (lf 7527046286980775231620)) (node (lf 1450121) (lf 8486529193584326639668) (lf 1450121) (lf 1450121)) (node (lf 113813212455107) (lf 1103458883646619656) (lf 113813212455107) (lf 113813212455107)) (node (lf 974947) (lf 6494019600652427411464) (lf 974947) (lf 974947))) (node (node (lf 46732801155093) (lf 1026904284635594776) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695672337) (lf 1035927976967716918) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178579145) (lf 1103486372243030036) (lf 132505178579145) (lf 132505178579145)) (node (lf 3162371) (lf 765688908372852748) (lf 3162371) (lf 3162371))) (node (node (lf 32437673615379) (lf 1116978477548650524) (lf 32437673615379) (lf 32437673615379)) (node (lf 101717107974297) (lf 116555346772032) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338127) (lf 138001058676774) (lf 6510338127) (lf 6510338127)) (node (lf 3260721) (lf 6272586621870053474326) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074183301) (lf 102263910383674) (lf 101166076330020) (lf 11074183301)) (node (lf 11611185315) (lf 8412535051706494795828) (lf 11611185315) (lf 11611185315)) (node (lf 125907840311491) (lf 8412724220483030745172) (lf 125907840311491) (lf 125907840311491)) (node (lf 58830516477995) (lf 5460866824533992112136) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1302667) (lf 1117024657037197323) (lf 882809992917844030) (lf 1302667)) (node (lf 837765199679471754) (lf 837769593363054646) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130306155323595) (lf 138001058430984) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056419) (lf 1071957875511640072) (lf 2056419) (lf 2056419))) (node (node (lf 99516071190661) (lf 8412634115505134338072) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691421747) (lf 900822186095870010) (lf 3691421747) (lf 3691421747)) (node (lf 5704933443) (lf 1130500273559961622) (lf 5704933443) (lf 5704933443)) (node (lf 3326217) (lf 882782498684698636) (lf 3326217) (lf 3326217))) (node (node (lf 1946370068) (lf 819749697295401004) (lf 1946370068) (lf 1946370068)) (node (lf 34088820293658) (lf 1117018059967332416) (lf 34088820293658) (lf 34088820293658)) (node (lf 17248821471) (lf 1103489672254357546) (lf 17248821471) (lf 17248821471)) (node (lf 3178833) (lf 7453250300183650320406) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10268844169) (lf 1008918476045942860) (lf 855785095410728998) (lf 10268844169)) (node (lf 1368103) (lf 1080962874132135988) (lf 1368103) (lf 1368103)) (node (lf 1646787) (lf 1035951066443415642) (lf 1646787) (lf 1646787)) (node (lf 62129856897071) (lf 8781316786604770230280) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879456909) (lf 810731500105793560) (lf 7453367415764194721854) (lf 11879456909)) (node (lf 792728653582860428) (lf 8265042165009354391606) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449747535) (lf 1130485979237498892) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 6124985642184786214924) (lf 7986798647) (lf 7986798647))) (node (node (lf 84022336846697872777953286) (lf 8855446045267516456984) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6863008549520194945170) (lf 1035930175722438714) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 134154714497220) (lf 134702523695130) (lf 134154714497220) (lf 134154714497220)) (node (lf 3277077) (lf 6125012668180596998164) (lf 3277077) (lf 3277077))) (node (node (lf 1302683) (lf 7527172396562072010796) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 8855392028460266979400) (lf 4362592303) (lf 4362592303)) (node (lf 15504007331) (lf 1130517867491098672) (lf 15504007331) (lf 15504007331)) (node (lf 3252619) (lf 909809594007109654) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 94565113888779) (lf 7674611231267590848538) (lf 1204357)) (node (lf 123155906756752) (lf 954857686116761644) (lf 123155906756752) (lf 123155906756752)) (node (lf 5570650179) (lf 1117002666804592712) (lf 5570650179) (lf 5570650179)) (node (lf 16040911015) (lf 1130511271360757822) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017453136398098442) (lf 131948912263179) (lf 7674638261661448142890) (lf 81000834017453136398098442)) (node (lf 1450151) (lf 9150539922645040398388) (lf 1450151) (lf 1450151)) (node (lf 13490495625) (lf 1080987063388291168) (lf 13490495625) (lf 13490495625)) (node (lf 16175194349) (lf 693629115311538184) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013723795) (lf 7527109335172172431384) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 1035927976699183158) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 1130534357749841932) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986864223) (lf 7453178237092054122508) (lf 7986864223) (lf 7986864223))) (node (node (lf 101715094462613) (lf 837755296893321244) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091751) (lf 1080973869248479296) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691792317210304249880) (lf 1130514568150859812) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227943) (lf 882806691967041556) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 100064886784054) (lf 8191264180520473935898) (lf 2483134469)) (node (lf 12013854883) (lf 8855473077860397006892) (lf 12013854883) (lf 12013854883)) (node (lf 55530505150531) (lf 1026932872340865100) (lf 55530505150531) (lf 55530505150531)) (node (lf 1974501) (lf 138002265997386) (lf 1974501) (lf 1974501))) (node (node (lf 647185) (lf 1117018059967332363) (lf 7453340386469849055280) (lf 647185)) (node (lf 32438747504683) (lf 8855473082258443518004) (lf 32438747504683) (lf 32438747504683)) (node (lf 112163810721930) (lf 1103464381204840456) (lf 112163810721930) (lf 112163810721930)) (node (lf 811059) (lf 8781415865796572561416) (lf 811059) (lf 811059))) (node (node (lf 83417800140907063963435012) (lf 1116976278525181976) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91882494649641645491191824) (lf 9150666024534118629430) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132505178579089) (lf 1130514567077117972) (lf 132505178579089) (lf 132505178579089)) (node (lf 3227907) (lf 7674638245168773726220) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897477251082) (lf 9150666010240467468316) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 136901614297241) (lf 125351037190208) (lf 136901614297241) (lf 136901614297241)) (node (lf 12913153249393756454942) (lf 1103492970520854566) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3350935) (lf 8781343815899115896854) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 1116994971498381370) (lf 855774095059959844) (lf 73735)) (node (lf 125906229436579) (lf 837768491032854580) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377215173) (lf 9150593983432754987092) (lf 125908377215173) (lf 125908377215173)) (node (lf 58830449360938) (lf 6493884492663606050824) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1695903) (lf 8486204919017992585240) (lf 1071961177267748926) (lf 1695903)) (node (lf 24741897609229) (lf 918834384642506806) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 1103492968507588616) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859763) (lf 8781505937789120135176) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670533) (lf 8265096191712208519192) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959873587) (lf 9150485882748046737466) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 1103489670912180246) (lf 14295916739) (lf 14295916739)) (node (lf 3260685) (lf 8781559983183671934988) (lf 3260685) (lf 3260685))) (node (node (lf 10537361557) (lf 7527109346167288709164) (lf 10537361557) (lf 10537361557)) (node (lf 105015911276699) (lf 1117024657037197376) (lf 105015911276699) (lf 105015911276699)) (node (lf 6913040483) (lf 134701583630378) (lf 6913040483) (lf 6913040483)) (node (lf 3227993) (lf 7453277321781414592534) (lf 3227993) (lf 3227993)))) (node (node (node (lf 106507) (lf 112159515033676) (lf 101166210547750) (lf 106507)) (node (lf 10847144912193109417990) (lf 8265042163909842763828) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1892547) (lf 1035953265466703962) (lf 1892547) (lf 1892547)) (node (lf 7449960495) (lf 6272568599774962565128) (lf 7449960495) (lf 7449960495))) (node (node (lf 14026940553) (lf 8264952076524132401176) (lf 7674755366246876266558) (lf 14026940553)) (node (lf 1062946280693858444) (lf 9150485880549023481910) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448523) (lf 1103473177566429196) (lf 14027448523) (lf 14027448523)) (node (lf 16577781943) (lf 7010429357724455305228) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632915856606773254) (lf 8855464059666025971736) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 29140413874196) (lf 8412724206189379584058) (lf 29140413874196) (lf 29140413874196)) (node (lf 1827027) (lf 1130511268944838682) (lf 1827027) (lf 1827027)) (node (lf 3227927) (lf 7453178241490100633620) (lf 3227927) (lf 3227927))) (node (node (lf 10671579287) (lf 8412616112101741101100) (lf 10671579287) (lf 10671579287)) (node (lf 96111964126363120197550110) (lf 109958277054536) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6778798116) (lf 1130525564072607792) (lf 6778798116) (lf 6778798116)) (node (lf 83572212580376) (lf 6125057707475405668378) (lf 83572212580376) (lf 83572212580376)))))) (node (node (node (node (node (lf 286725) (lf 85766202163211) (lf 6272640667264605274138) (lf 286725)) (node (lf 10671595673) (lf 7822338316140471222316) (lf 10671595673) (lf 10671595673)) (node (lf 105015844192414) (lf 1008916274808094792) (lf 105015844192414) (lf 105015844192414)) (node (lf 15906676933) (lf 134703329247300) (lf 15906676933) (lf 15906676933))) (node (node (lf 1269899) (lf 1035944469373550603) (lf 855775194571587622) (lf 1269899)) (node (lf 12282355879) (lf 7822338320538517733428) (lf 12282355879) (lf 12282355879)) (node (lf 44535120437257) (lf 1080990361923141722) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080995317645164718) (lf 7674521149379438624776) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1543675923) (lf 819738699360550936) (lf 909834882774548548) (lf 1543675923)) (node (lf 7449485359) (lf 8855355989767643299894) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 134702523580428) (lf 14966972619) (lf 14966972619)) (node (lf 8121139288) (lf 8191020978444014092300) (lf 8121139288) (lf 8121139288))) (node (node (lf 12282159251) (lf 1116976278525526040) (lf 12282159251) (lf 12282159251)) (node (lf 1098979476296319140) (lf 9150611983537613340730) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135254830104726) (lf 1130525562596212762) (lf 135254830104726) (lf 135254830104726)) (node (lf 3195163) (lf 8781388850795878055956) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597579) (lf 98960341893131) (lf 7453277323980437848090) (lf 1597579)) (node (lf 6644080675) (lf 1035922479141044268) (lf 6644080675) (lf 6644080675)) (node (lf 14161584323) (lf 9150539935839179931724) (lf 14161584323) (lf 14161584323)) (node (lf 16040911015) (lf 1130525565012131902) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093893) (lf 1026943867054456839) (lf 7453340383171314171946) (lf 112710479093893)) (node (lf 11879620745) (lf 1080962874132348980) (lf 11879620745) (lf 11879620745)) (node (lf 58829979623499) (lf 9150621013826612281444) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177937) (lf 8781388844198808289288) (lf 16175177937) (lf 16175177937))) (node (node (lf 1220629) (lf 837753100688637976) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 1008906379203444790) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461298454544) (lf 1103473178103300116) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7919747134) (lf 828753600296828940) (lf 7919747134) (lf 7919747134))) (node (node (lf 101715094446217) (lf 9150485866255372320796) (lf 101715094446217) (lf 101715094446217)) (node (lf 7010591510958326464662) (lf 112157300195392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033349713947) (lf 1130525563267301412) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195179) (lf 7453367392674450538516) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 102258876825611) (lf 7453232293481722200100) (lf 9463472261)) (node (lf 1351717) (lf 6863008549512073887796) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 1117004865827848268) (lf 55531042086981) (lf 55531042086981)) (node (lf 2040049) (lf 1103512764549021776) (lf 2040049) (lf 2040049))) (node (node (lf 647199) (lf 1080990363735162982) (lf 882802289893998640) (lf 647199)) (node (lf 90068884532267569981440010) (lf 7379535399074901999670) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 1103473177297993736) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 8781442887394336833544) (lf 2007267) (lf 2007267))) (node (node (lf 117108257235091) (lf 8412616101106624823320) (lf 117108257235091) (lf 117108257235091)) (node (lf 16174686383) (lf 1008908577555349562) (lf 16174686383) (lf 16174686383)) (node (lf 8265082710607389065360) (lf 1103512760522489876) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3318163) (lf 1071957875780075532) (lf 3318163) (lf 3318163))) (node (node (lf 711654513434574986) (lf 8486313016404165951532) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1116994424628740248) (lf 1026943867054456896) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 53332690018385) (lf 137999850078246) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293509) (lf 828753600967917590) (lf 3293509) (lf 3293509)))) (node (node (node (lf 79791760533807327459983364) (lf 7114063883) (lf 909817290588504100) (lf 79791760533807327459983364)) (node (lf 15369412773) (lf 900818886352961588) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182341) (lf 1035944469642133588) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676909) (lf 5682263782215928414216) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 8264916047727113371672) (lf 936859785516154954) (lf 3288473613)) (node (lf 26391299260428) (lf 1035927976698970166) (lf 26391299260428) (lf 26391299260428)) (node (lf 936861435992506508) (lf 137997836812296) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007253) (lf 8191264170624869285896) (lf 2007253) (lf 2007253))) (node (node (lf 7822230220957885309074) (lf 9150539907251877609496) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148170915) (lf 9150503897146556252218) (lf 12148170915) (lf 12148170915)) (node (lf 48933972369429) (lf 137998776336406) (lf 48933972369429) (lf 48933972369429)) (node (lf 3244303) (lf 6493929535256949604372) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 900814488306450476) (lf 1302559) (lf 1302559)) (node (lf 1126004372998013082) (lf 918844282260521032) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6913024067) (lf 138001058758704) (lf 6913024067) (lf 6913024067)) (node (lf 3293535) (lf 909828289865531414) (lf 3293535) (lf 3293535))))) (node (node (node (node (lf 286731) (lf 1008892084880637963) (lf 7453232287984164061210) (lf 286731)) (node (lf 15100780697) (lf 918828889097732140) (lf 15100780697) (lf 15100780697)) (node (lf 4362584112) (lf 1026930673317609544) (lf 4362584112) (lf 4362584112)) (node (lf 61029808365607) (lf 138002669437008) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 24740152582149) (lf 1117009265149542484) (lf 882796792335859750) (lf 24740152582149)) (node (lf 1035927981531652258) (lf 9150503893848021368884) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1646789) (lf 1117024657037197402) (lf 1646789) (lf 1646789)) (node (lf 1974385) (lf 6125012661583527231496) (lf 1974385) (lf 1974385))) (node (node (lf 3422773267) (lf 8264961083723387158552) (lf 3422773267) (lf 3422773267)) (node (lf 4228243495) (lf 8412670160794827784246) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 1130514566540247052) (lf 16040845519) (lf 16040845519)) (node (lf 2056379) (lf 6493929530858903093260) (lf 2056379) (lf 2056379))) (node (node (lf 13745439023113) (lf 810733700873879580) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 9150666026733141884986) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 1130496975964553252) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326235) (lf 7453250299084138692628) (lf 3326235) (lf 3326235)))) (node (node (node (lf 873787397950750852) (lf 98963160465419) (lf 909828290133966874) (lf 873787397950750852)) (node (lf 3422904355) (lf 8412724198492798189612) (lf 3422904355) (lf 3422904355)) (node (lf 1859779) (lf 1080976068271882316) (lf 1859779) (lf 1859779)) (node (lf 1892581) (lf 134703328460868) (lf 1892581) (lf 1892581))) (node (node (lf 7526974222789667537028) (lf 1117015860944044039) (lf 7674755355251759988778) (lf 7526974222789667537028)) (node (lf 1351817) (lf 1008905279691817012) (lf 1351817) (lf 1351817)) (node (lf 99740291179273090748661770) (lf 1117019159479009382) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16174948529) (lf 7453232278088559411208) (lf 16174948529) (lf 16174948529))) (node (node (lf 29139004497941) (lf 954846689523925016) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446959) (lf 1026920777712959542) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085573321) (lf 1130500273425743892) (lf 123709085573321) (lf 123709085573321)) (node (lf 17249018081) (lf 828755799320117260) (lf 17249018081) (lf 17249018081))) (node (node (lf 32437673631771) (lf 1035913683048022044) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361651826838) (lf 1008922871206674496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033282596890) (lf 1103478676869480486) (lf 50033282596890) (lf 50033282596890)) (node (lf 3178801) (lf 8781559987581718446100) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 1026922976333217803) (lf 792723700276658212) (lf 10000375941)) (node (lf 55528894275589) (lf 7822239241346715402292) (lf 55528894275589) (lf 55528894275589)) (node (lf 97926681115943859833552900) (lf 116555346821204) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 61030076801099) (lf 134706147213400) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1302673) (lf 136347495776263) (lf 8781560002974881234992) (lf 1302673)) (node (lf 783720904639398026) (lf 8264979114614571089974) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 42336164282380) (lf 1103478674856214536) (lf 42336164282380) (lf 42336164282380)) (node (lf 2023651) (lf 936849886690279432) (lf 2023651) (lf 2023651))) (node (node (lf 86321931657349) (lf 9150485864056349065240) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174686353) (lf 1080966172667019322) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609772716176) (lf 1130493676490096662) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3227913) (lf 855760900920426508) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 7822239236948668891180) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 1035953265466703936) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510280784) (lf 1130500274902138922) (lf 6510280784) (lf 6510280784)) (node (lf 3244363) (lf 8781397859094644441110) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9731907717) (lf 1117002666804314119) (lf 7453277330577507614758) (lf 9731907717)) (node (lf 125905692565637) (lf 1026919677798383668) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 1117009263874359380) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129856929895) (lf 7231790284410349322248) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5436219409) (lf 8855211858086892765208) (lf 1071971072872398928) (lf 5436219409)) (node (lf 97318390243469) (lf 7527172402059630149686) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1130534357481406472) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 5534689831825006821388) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 1116976278525394968) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 8855392020763685584954) (lf 12282388627) (lf 12282388627)) (node (lf 46734747664404) (lf 1130494776270176282) (lf 46734747664404) (lf 46734747664404)) (node (lf 3178773) (lf 7674521155976508391444) (lf 3178773) (lf 3178773))) (node (node (lf 4228112407) (lf 94565114052652) (lf 4228112407) (lf 4228112407)) (node (lf 4362592315) (lf 8412670170690432434248) (lf 4362592315) (lf 4362592315)) (node (lf 15369789635) (lf 1103492971191943216) (lf 15369789635) (lf 15369789635)) (node (lf 3285391) (lf 7453367393773962166294) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548899) (lf 837764092583575559) (lf 6494019610548032061466) (lf 548899)) (node (lf 1008893188419813520) (lf 8265096202707324796972) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 1597507) (lf 8855473093253559795784) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 134706147819630) (lf 1892579) (lf 1892579))) (node (node (lf 80999653353768227677749252) (lf 7114276871) (lf 8781559997477323096102) (lf 80999653353768227677749252)) (node (lf 1368229) (lf 8486457135990288580660) (lf 1368229) (lf 1368229)) (node (lf 1646729) (lf 9150612004428334268512) (lf 1646729) (lf 1646729)) (node (lf 62129789599792) (lf 7231817306008113594376) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 12013707411) (lf 9150404799263056248856) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 9150539923744552026166) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 1103503963892465676) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105581) (lf 6272586616372495335436) (lf 2105581) (lf 2105581))) (node (node (lf 48380189523988) (lf 7822239228152575868956) (lf 48380189523988) (lf 48380189523988)) (node (lf 65425170161703) (lf 1008916274136809536) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287234073) (lf 138001058660388) (lf 53332287234073) (lf 53332287234073)) (node (lf 3309861) (lf 7674638249566820237332) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 837769590141796363) (lf 8781532969282489057306) (lf 2483101701)) (node (lf 12013838499) (lf 8855464070661142249516) (lf 12013838499) (lf 12013838499)) (node (lf 42336097181763) (lf 8855446073854818779212) (lf 42336097181763) (lf 42336097181763)) (node (lf 2040039) (lf 1130534361507938372) (lf 2040039) (lf 2040039))) (node (node (lf 139275) (lf 1080989262411497479) (lf 909828291610361904) (lf 139275)) (node (lf 1515657) (lf 8855464075059188760628) (lf 1515657) (lf 1515657)) (node (lf 927853687049044106) (lf 1130480481410842632) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974931) (lf 7453250292487068925960) (lf 974931) (lf 974931))) (node (node (lf 29139004465157) (lf 1035911484024553496) (lf 29139004465157) (lf 29139004465157)) (node (lf 62126769446929) (lf 9150620988537844842550) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912724066449) (lf 1130507970007253012) (lf 114912724066449) (lf 114912724066449)) (node (lf 3187075) (lf 8191120057635816423436) (lf 3187075) (lf 3187075))) (node (node (lf 50031738740763) (lf 9150611967044938924060) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614297269) (lf 1080980466318344256) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510338079) (lf 1130507971215212582) (lf 6510338079) (lf 6510338079)) (node (lf 3309873) (lf 6493947550754970746902) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 1080966172666970119) (lf 7231979450987862016036) (lf 13221666949)) (node (lf 12148056227) (lf 819754095341912116) (lf 12148056227) (lf 12148056227)) (node (lf 125908377182403) (lf 8486511196778003169364) (lf 125908377182403) (lf 125908377182403)) (node (lf 60480320979018) (lf 5534653800828964536328) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1433739) (lf 1117024658312331376) (lf 909831590682116158) (lf 1433739)) (node (lf 1417261) (lf 8855274924974350483510) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1103486371437723656) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056403) (lf 7231979435594699227144) (lf 2056403) (lf 2056403))) (node (node (lf 117108257235077) (lf 8855355973274968883224) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959857203) (lf 8265042167208377647162) (lf 3959857203) (lf 3959857203)) (node (lf 5704933395) (lf 134702523662358) (lf 5704933395) (lf 5704933395)) (node (lf 3178765) (lf 7674755338759085572108) (lf 3178765) (lf 3178765))) (node (node (lf 1946370060) (lf 8855256905078282829868) (lf 1946370060) (lf 1946370060)) (node (lf 34088820228122) (lf 1117019159478976576) (lf 34088820228122) (lf 34088820228122)) (node (lf 17248821457) (lf 1130511270018580522) (lf 17248821457) (lf 17248821457)) (node (lf 3244369) (lf 7674611229068567592982) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13490135177) (lf 1026932871938015243) (lf 882806693175001126) (lf 13490135177)) (node (lf 56628540203047) (lf 1116991671687970868) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695945) (lf 123152416637018) (lf 1695945) (lf 1695945)) (node (lf 7584211023) (lf 5682272789415183171592) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940557) (lf 7379508360984463310872) (lf 7674728344649111994430) (lf 14026940557)) (node (lf 1062946280693907620) (lf 8412616117599299239990) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989323) (lf 1130488178260787212) (lf 6375989323) (lf 6375989323)) (node (lf 2040055) (lf 6272559594774731063308) (lf 2040055) (lf 2040055))) (node (node (lf 10256524826167014998022) (lf 9150593950447406153752) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1482805) (lf 102261695660090) (lf 1482805) (lf 1482805)) (node (lf 134154714497172) (lf 138001058578458) (lf 134154714497172) (lf 134154714497172)) (node (lf 3293461) (lf 6272586620770541846548) (lf 3293461) (lf 3293461))) (node (node (lf 1302679) (lf 7822320301741961707564) (lf 1302679) (lf 1302679)) (node (lf 4362592287) (lf 9150539933640156676168) (lf 4362592287) (lf 4362592287)) (node (lf 1035953273856082082) (lf 134701986283568) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3187075) (lf 8191264178321450680342) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 94567328989228) (lf 765696604954247194) (lf 1335429)) (node (lf 123155772539024) (lf 8855392013067104190508) (lf 123155772539024) (lf 123155772539024)) (node (lf 6644392003) (lf 9150666034429723279432) (lf 6644392003) (lf 6644392003)) (node (lf 2023655) (lf 1130514569895690302) (lf 2023655) (lf 2023655))) (node (node (lf 81000834017453136196747268) (lf 131950724382810) (lf 792726998811541546) (lf 81000834017453136196747268)) (node (lf 12416508041) (lf 1008905279020679220) (lf 12416508041) (lf 12416508041)) (node (lf 14027399305) (lf 1117015860944126048) (lf 14027399305) (lf 14027399305)) (node (lf 16175194321) (lf 8781343808202534502408) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161207443) (lf 7822257240352062128152) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 100062672404534) (lf 12819226795) (lf 12819226795)) (node (lf 53331750363153) (lf 1103464382010146836) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986864191) (lf 8191048000041778364428) (lf 7986864191) (lf 7986864191))) (node (node (lf 10268893321) (lf 9150422815860589019164) (lf 10268893321) (lf 10268893321)) (node (lf 105015777091735) (lf 1117002666804314176) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900403601361141784) (lf 1103496268921569316) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3260711) (lf 909828289731313684) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 100064886997046) (lf 8781559990880253329434) (lf 4630618117)) (node (lf 15235080355) (lf 9150620983040286703660) (lf 15235080355) (lf 15235080355)) (node (lf 55531042021443) (lf 8855464088253328293964) (lf 55531042021443) (lf 55531042021443)) (node (lf 16711983305) (lf 1130525565817438282) (lf 16711983305) (lf 16711983305))) (node (node (lf 253963) (lf 1117018061242564708) (lf 855780692129726512) (lf 253963)) (node (lf 58827831877675) (lf 9150620987438333214772) (lf 58827831877675) (lf 58827831877675)) (node (lf 113263322349706) (lf 1130485978969063432) (lf 113263322349706) (lf 113263322349706)) (node (lf 679987) (lf 7231916385199915925512) (lf 679987) (lf 679987))) (node (node (lf 83418980732527781374738436) (lf 7527172385566955733016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124835161333678096) (lf 900822184887844922) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132506252353737) (lf 1103496267847827476) (lf 132506252353737) (lf 132506252353737)) (node (lf 3252619) (lf 792710506137124876) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897410068490) (lf 810742495222071340) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416622745) (lf 126450683035712) (lf 12416622745) (lf 12416622745)) (node (lf 15101321423) (lf 1130514568285077542) (lf 15101321423) (lf 15101321423)) (node (lf 3178821) (lf 6125057705276382412822) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 6040322055) (lf 8781505953182282924068) (lf 188423)) (node (lf 12148121765) (lf 837768492777685044) (lf 12148121765) (lf 12148121765)) (node (lf 117111478853765) (lf 8486529211176512684116) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175177957) (lf 7453115184498247565320) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695919) (lf 9150287705672744402968) (lf 936856486981271620) (lf 1695919)) (node (lf 26941055082509) (lf 954863182198341686) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 1130514566271811592) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 7453367386077380771848) (lf 1728691) (lf 1728691))) (node (node (lf 117110136348821) (lf 8412670144302153367576) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959840803) (lf 7822338323837052616762) (lf 3959840803) (lf 3959840803)) (node (lf 14295916691) (lf 1130514567211335702) (lf 14295916691) (lf 14295916691)) (node (lf 3293453) (lf 5682272796012252938260) (lf 3293453) (lf 3293453))) (node (node (lf 10537361549) (lf 837764094731173932) (lf 10537361549) (lf 10537361549)) (node (lf 105015911211163) (lf 7822338331533634011208) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181475939) (lf 138000118513706) (lf 7181475939) (lf 7181475939)) (node (lf 3277145) (lf 7674638250666331865110) (lf 3277145) (lf 3277145)))) (node (node (node (lf 221195) (lf 1080976068271767563) (lf 999900283486847014) (lf 221195)) (node (lf 88859811120685952352403462) (lf 8486403092794760036404) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1892559) (lf 125351439925338) (lf 1892559) (lf 1892559)) (node (lf 110620845065368920025317422) (lf 6493929528659879837704) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1450129) (lf 8486313005409049673752) (lf 909831584239665214) (lf 1450129)) (node (lf 1433647) (lf 7822338321638029361206) (lf 1433647) (lf 1433647)) (node (lf 1712335) (lf 1130494775330652172) (lf 1712335) (lf 1712335)) (node (lf 2023607) (lf 7231790286609372577804) (lf 2023607) (lf 2023607))) (node (node (lf 10268893331) (lf 9150611964845915668504) (lf 10268893331) (lf 10268893331)) (node (lf 3557064724) (lf 8486511182484352008250) (lf 3557064724) (lf 3557064724)) (node (lf 1728663) (lf 1130514567479771162) (lf 1728663) (lf 1728663)) (node (lf 3277079) (lf 693635712381304852) (lf 3277079) (lf 3277079))) (node (node (lf 12819095707) (lf 8486403088396713525292) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309487) (lf 1080973869248626760) (lf 105015911309487) (lf 105015911309487)) (node (lf 55531914428452) (lf 1103512762401538096) (lf 55531914428452) (lf 55531914428452)) (node (lf 83572212711448) (lf 7453223280784909303834) (lf 83572212711448) (lf 83572212711448)))))) (node (node (node (node (node (lf 548869) (lf 85771235622940) (lf 6494001596149522546714) (lf 548869)) (node (lf 15100797085) (lf 918828888023990316) (lf 15100797085) (lf 15100797085)) (node (lf 105015844126878) (lf 8855446071655795523656) (lf 105015844126878) (lf 105015844126878)) (node (lf 15369543845) (lf 134703731900490) (lf 15369543845) (lf 15369543845))) (node (node (lf 1400971) (lf 116555346771979) (lf 8781505954281794551846) (lf 1400971)) (node (lf 15503581351) (lf 8265060178308352278580) (lf 15503581351) (lf 15503581351)) (node (lf 48933166948361) (lf 1117019159478976602) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957436039342) (lf 675614716802023432) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1812111379) (lf 7379517368183718068248) (lf 936856480538820676) (lf 1812111379)) (node (lf 3154468903) (lf 9150503894947532996662) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 138001058463756) (lf 16040714443) (lf 16040714443)) (node (lf 991320) (lf 8781316788803793485836) (lf 991320) (lf 991320))) (node (node (lf 12282224791) (lf 9150666008041444212760) (lf 12282224791) (lf 12282224791)) (node (lf 1098979476296319124) (lf 9150620990736868098106) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287332425) (lf 1130534358689366042) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244315) (lf 828753600833699860) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 918833289358835764) (lf 7674638252865355120666) (lf 1335443)) (node (lf 2886000675) (lf 94565114265644) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 1008918473160212556) (lf 15235326147) (lf 15235326147)) (node (lf 16175128805) (lf 1130534361105285182) (lf 16175128805) (lf 16175128805))) (node (node (lf 112711552835717) (lf 1026943867054456843) (lf 7674701312056231444522) (lf 112711552835717)) (node (lf 1450149) (lf 1116991671688183860) (lf 1450149) (lf 1450149)) (node (lf 58829979639883) (lf 1080989262411546724) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177905) (lf 6494001586253917896712) (lf 16175177905) (lf 16175177905))) (node (node (lf 29138736029715) (lf 8855274908481676066840) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 8855446061760190873654) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858317001) (lf 1130494775867523092) (lf 114912858317001) (lf 114912858317001)) (node (lf 7919616062) (lf 7453232280287582666764) (lf 7919616062) (lf 7919616062))) (node (node (lf 12416393353) (lf 9150503880653881835548) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361651925158) (lf 1080976068271767616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51683154083914) (lf 1103512761596231716) (lf 51683154083914) (lf 51683154083914)) (node (lf 3244331) (lf 7674755343157132083220) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 102263910039610) (lf 7453250307880231714852) (lf 10000343173)) (node (lf 29140078338083) (lf 819754092523339828) (lf 29140078338083) (lf 29140078338083)) (node (lf 55531042021381) (lf 9150666036628746534988) (lf 55531042021381) (lf 55531042021381)) (node (lf 1974473) (lf 1130534362313244752) (lf 1974473) (lf 1974473))) (node (node (lf 647215) (lf 131948912394247) (lf 7674755358550294872112) (lf 647215)) (node (lf 102816082665643) (lf 7527109351664846848054) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388872717) (lf 1130494775062216712) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007251) (lf 855785093397463048) (lf 2007251) (lf 2007251))) (node (node (lf 99516339626131) (lf 8486403077401597247512) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686289) (lf 1026922976333267002) (lf 11879686289) (lf 11879686289)) (node (lf 8855378520966094717072) (lf 1130534358286712852) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3350935) (lf 7231979437793722482700) (lf 3350935) (lf 3350935))) (node (node (lf 837756402579759242) (lf 810742498040643628) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1531963) (lf 123152416636992) (lf 1531963) (lf 1531963)) (node (lf 53332622901328) (lf 1130525563401519142) (lf 53332622901328) (lf 53332622901328)) (node (lf 3342661) (lf 7453232285785140805654) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205138888510980100) (lf 9329000512) (lf 828755801064947750) (lf 9740205138888510980100)) (node (lf 15369281669) (lf 954862082686713908) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172896167502018) (lf 8855473099850629562452) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906480301) (lf 6272559592575707807752) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 8412490000317058220056) (lf 111063023157322) (lf 5435957261)) (node (lf 97318390292645) (lf 100062672191542) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697804) (lf 1103503963624030216) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007221) (lf 8781559980984648679432) (lf 2007221) (lf 2007221))) (node (node (lf 7822230218758660702340) (lf 1026904284635807768) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170899) (lf 954865381624414266) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 1130525562327777302) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260687) (lf 828744804740546580) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 954857684640202796) (lf 2080595991) (lf 2080595991)) (node (lf 1126002723126591642) (lf 9150503904843137646664) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7181459523) (lf 1130507971886301232) (lf 7181459523) (lf 7181459523)) (node (lf 3318163) (lf 936849887629803542) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 1080949679992307723) (lf 7674593216869081333786) (lf 548875)) (node (lf 15100780689) (lf 8855355984270085161004) (lf 15100780689) (lf 15100780689)) (node (lf 532542) (lf 8855464086054305038408) (lf 532542) (lf 532542)) (node (lf 65428391780391) (lf 16443179096) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 42334217707533) (lf 123151745499147) (lf 7674755353052736733222) (lf 42334217707533)) (node (lf 11879637157) (lf 954862083089530932) (lf 11879637157) (lf 11879637157)) (node (lf 13490495625) (lf 8486529217773582450784) (lf 13490495625) (lf 13490495625)) (node (lf 62129856716849) (lf 6272586614173472079880) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5570256915) (lf 8412535036313332006936) (lf 5570256915) (lf 5570256915)) (node (lf 7449468967) (lf 8486457137089800208438) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 1103496267310956556) (lf 1712209) (lf 1712209)) (node (lf 2105595) (lf 7453160222693544607756) (lf 2105595) (lf 2105595))) (node (node (lf 48929945346069) (lf 9150395794262824747036) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638307680295) (lf 918844280247222336) (lf 34638307680295) (lf 34638307680295)) (node (lf 48933972287513) (lf 1103478676735262756) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178789) (lf 765693306419363860) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 1080962874132037643) (lf 936849887898239002) (lf 1089541)) (node (lf 6644129827) (lf 1008900881645305900) (lf 6644129827) (lf 6644129827)) (node (lf 14161633475) (lf 1117004865827717196) (lf 14161633475) (lf 14161633475)) (node (lf 16712081639) (lf 1103503967650562116) (lf 16712081639) (lf 16712081639))) (node (node (lf 7527046280383705464964) (lf 1117015860944044043) (lf 909820589123387434) (lf 7527046280383705464964)) (node (lf 12416589961) (lf 8855446060660679245876) (lf 12416589961) (lf 12416589961)) (node (lf 99740291233317385855918090) (lf 9150666050922397696102) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 141303419117745) (lf 7674593206973476683784) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 46731190542357) (lf 83568924033048) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416605713) (lf 8855464076158700388406) (lf 35737416605713) (lf 35737416605713)) (node (lf 132506252353743) (lf 134702523645972) (lf 132506252353743) (lf 132506252353743)) (node (lf 17248952545) (lf 7010528436916257636364) (lf 17248952545) (lf 17248952545))) (node (node (lf 50029725442067) (lf 85769021243420) (lf 50029725442067) (lf 50029725442067)) (node (lf 9076653868811560468630) (lf 1026937269984591936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1130500274633703462) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 1071938082557329428) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 102261695397895) (lf 882806693040783396) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 819754094268170292) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111478853827) (lf 1080980466318393428) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076801067) (lf 138004682096728) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1433745) (lf 136347495776267) (lf 936845485422542896) (lf 1433745)) (node (lf 837765199746654346) (lf 8412553067204515938358) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 43985633050636) (lf 1130500272620437512) (lf 43985633050636) (lf 43985633050636)) (node (lf 2023635) (lf 101164197281800) (lf 2023635) (lf 2023635))) (node (node (lf 99516339658901) (lf 7822338305145354944536) (lf 99516339658901) (lf 99516339658901)) (node (lf 1080961229026328720) (lf 1116994970222854202) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1728595) (lf 1130494776001740822) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 8781505939988143390732) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 819749696221659180) (lf 15944730714125) (lf 15944730714125)) (node (lf 32439015923739) (lf 125351439925312) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345490641) (lf 138001058709546) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293515) (lf 6494019608349008805910) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10268778629) (lf 112159514902604) (lf 7674638259462424887334) (lf 10268778629)) (node (lf 125906229436549) (lf 1035926877187342388) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172895966150788) (lf 9150666041026793046100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584211051) (lf 7453151213295266594824) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731940489) (lf 9150359763266782461976) (lf 122058139484248) (lf 9731940489)) (node (lf 130304007577741) (lf 7822320307239519846454) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 1103463281961631756) (lf 5436465227) (lf 5436465227)) (node (lf 974951) (lf 5682263784414951669772) (lf 974951) (lf 974951))) (node (node (lf 30238650343447) (lf 8412724187497681911832) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550824099) (lf 9150539925943575281722) (lf 12550824099) (lf 12550824099)) (node (lf 48384216432660) (lf 1130496975293464602) (lf 48384216432660) (lf 48384216432660)) (node (lf 3195157) (lf 675621313871790100) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 1080958476085624876) (lf 6375596055) (lf 6375596055)) (node (lf 35738356211743) (lf 8486457146985404858440) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789603) (lf 1130514568956166192) (lf 15369789603) (lf 15369789603)) (node (lf 3309935) (lf 8781532967083465801750) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837764092583575563) (lf 7231889373497756303386) (lf 77978150488493595035746308)) (node (lf 123155906789528) (lf 8412670155297269645356) (lf 123155906789528) (lf 123155906789528)) (node (lf 5033730115) (lf 9150620998433449492552) (lf 5033730115) (lf 5033730115)) (node (lf 15504007335) (lf 138004682702958) (lf 15504007335) (lf 15504007335))) (node (node (lf 81000833945388945089052676) (lf 7114276875) (lf 936839987864404006) (lf 81000833945388945089052676)) (node (lf 12416589991) (lf 954862084163272756) (lf 12416589991) (lf 12416589991)) (node (lf 14027399365) (lf 8855473106447699329120) (lf 14027399365) (lf 14027399365)) (node (lf 62129789599792) (lf 7453178234893030866952) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 14161191059) (lf 837753097870065688) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 1008906378532306998) (lf 12819243183) (lf 12819243183)) (node (lf 62127843418185) (lf 1130525561656688652) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007277) (lf 6493947545257412608012) (lf 2007277) (lf 2007277))) (node (node (lf 10268893333) (lf 819740900128636956) (lf 10268893333) (lf 10268893333)) (node (lf 531458844581576726) (lf 1026930672914726976) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 66526963769369) (lf 1130507971080994852) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162407) (lf 792714904183635988) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 837769595577647158) (lf 7674755346455666966554) (lf 4630585349)) (node (lf 15235063971) (lf 9150611975841031946284) (lf 15235063971) (lf 15235063971)) (node (lf 55530236715075) (lf 9150593979034708475980) (lf 55530236715075) (lf 55530236715075)) (node (lf 1892553) (lf 1130517869235929162) (lf 1892553) (lf 1892553))) (node (node (lf 253969) (lf 1080989262411497483) (lf 101166881636400) (lf 253969)) (node (lf 828759099600830600) (lf 9150611980239078457396) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 927853687049044106) (lf 1103463281693196296) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974899) (lf 7674611221371986198536) (lf 974899) (lf 974899))) (node (node (lf 46732801187861) (lf 83569997774872) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215908654132681342992) (lf 1080963973644107830) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132506252353741) (lf 1103489670777962516) (lf 132506252353741) (lf 132506252353741)) (node (lf 3195139) (lf 8781415867995595816972) (lf 3195139) (lf 3195139))) (node (node (lf 85231410240267290920763402) (lf 9150620974244193681436) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416639129) (lf 1117009263874179136) (lf 12416639129) (lf 12416639129)) (node (lf 6376087631) (lf 1103489671985922086) (lf 6376087631) (lf 6376087631)) (node (lf 3326257) (lf 7453178242589612261398) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221798021) (lf 1080966172666970123) (lf 7453340379872779288612) (lf 13221798021)) (node (lf 15369281699) (lf 8855256909476329340980) (lf 15369281699) (lf 15369281699)) (node (lf 117111747322053) (lf 1008922871877861460) (lf 117111747322053) (lf 117111747322053)) (node (lf 60480320978986) (lf 5682227753418909384712) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1695883) (lf 7379400274593406222360) (lf 936853188446388286) (lf 1695883)) (node (lf 26941055131685) (lf 9150422830154240180278) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 1130507969201946632) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056371) (lf 7453340364479616499720) (lf 2056371) (lf 2056371))) (node (node (lf 117110136316053) (lf 9150503878454858579992) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557187619) (lf 8412616119798322495546) (lf 3557187619) (lf 3557187619)) (node (lf 6107586627) (lf 138001058545686) (lf 6107586627) (lf 6107586627)) (node (lf 3195149) (lf 909804096448970764) (lf 3195149) (lf 3195149))) (node (node (lf 15944663597068) (lf 9150404810258172526636) (lf 15944663597068) (lf 15944663597068)) (node (lf 32438948806682) (lf 131948912394304) (lf 32438948806682) (lf 32438948806682)) (node (lf 140752589668560) (lf 1130514568553513002) (lf 140752589668560) (lf 140752589668560)) (node (lf 3342673) (lf 765694405930991638) (lf 3342673) (lf 3342673)))) (node (node (node (lf 900803498022609028) (lf 1035940071326973963) (lf 909828290939273254) (lf 900803498022609028)) (node (lf 10846928735012479320070) (lf 7527172400960118521908) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1892553) (lf 1080987063388209242) (lf 1892553) (lf 1892553)) (node (lf 7449960551) (lf 6051207670890045292552) (lf 7449960551) (lf 7449960551))) (node (node (lf 1187977) (lf 7822230218754297856024) (lf 882809986475393086) (lf 1187977)) (node (lf 1062946280693907596) (lf 900819988146356278) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731147) (lf 1103472078054785036) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 6493920523659648335884) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256632912558071889926) (lf 8486529178191163850776) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3557179428) (lf 1080966172667232314) (lf 3557179428) (lf 3557179428)) (node (lf 1098995421161226388) (lf 1130507970409906202) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162391) (lf 6493947549655459119124) (lf 3162391) (lf 3162391))) (node (node (lf 1564831) (lf 900814489514475564) (lf 1564831) (lf 1564831)) (node (lf 4228341815) (lf 1008916274136957000) (lf 4228341815) (lf 4228341815)) (node (lf 1876069) (lf 138000521166896) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 8781559988681230073878) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 1116987273641295879) (lf 8191120065332397817882) (lf 1597573)) (node (lf 1335331) (lf 9150539918246993887276) (lf 1335331) (lf 1335331)) (node (lf 441397848425660483) (lf 954875277229064268) (lf 441397848425660483) (lf 441397848425660483)) (node (lf 1892519) (lf 1130517868430622782) (lf 1892519) (lf 1892519))) (node (node (lf 112710479126669) (lf 136347495645191) (lf 909828291207708714) (lf 112710479126669)) (node (lf 1515687) (lf 1026919677798596660) (lf 1515687) (lf 1515687)) (node (lf 1663051) (lf 9150666047623862812768) (lf 1663051) (lf 1663051)) (node (lf 16175194289) (lf 7453223270889304653832) (lf 16175194289) (lf 16175194289))) (node (node (lf 12013756563) (lf 837753099614896152) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 1080963973643976758) (lf 16040452267) (lf 16040452267)) (node (lf 101553310987325458780586000) (lf 1130485979774369812) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986733119) (lf 8781343810401557757964) (lf 7986733119) (lf 7986733119))) (node (node (lf 12416393367) (lf 85767947288604) (lf 12416393367) (lf 12416393367)) (node (lf 101717107859607) (lf 954875276826345536) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987383320) (lf 1130517866685792292) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3309863) (lf 101165002588180) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 1080963973643681799) (lf 8781587012478017601562) (lf 2483200005)) (node (lf 12013887651) (lf 1080958476085968940) (lf 12013887651) (lf 12013887651)) (node (lf 46734412161093) (lf 9150611993433217990732) (lf 46734412161093) (lf 46734412161093)) (node (lf 2040037) (lf 1130534361910591562) (lf 2040037) (lf 2040037))) (node (node (lf 647179) (lf 126450951569415) (lf 8781505959779352690736) (lf 647179)) (node (lf 90067113590792198824411146) (lf 1080962874132480052) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 1130488177992351752) (lf 1679437) (lf 1679437)) (node (lf 64877763379250) (lf 7453277314084833198088) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 83418980840614172431630340) (lf 7822320290746845429784) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11216124835161333661712) (lf 918836583665762362) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 123709085524113) (lf 1130517865612050452) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260675) (lf 855785093665898508) (lf 3260675) (lf 3260675))) (node (node (lf 102815008792731) (lf 7379508371979579588652) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 7114276928) (lf 16711622837) (lf 16711622837)) (node (lf 15101321375) (lf 1103496269055787046) (lf 15101321375) (lf 15101321375)) (node (lf 3195205) (lf 7453223278585886048278) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 9328869440) (lf 7453367401470543560740) (lf 319495)) (node (lf 11611185285) (lf 8264979113515059462196) (lf 11611185285) (lf 11611185285)) (node (lf 125908377247941) (lf 1026937270387376212) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177933) (lf 7674476113383164837896) (lf 16175177933) (lf 16175177933))) (node (node (lf 927837191354318986) (lf 774702703086764056) (lf 107764488273988) (lf 927837191354318986)) (node (lf 26391299309604) (lf 100061598449718) (lf 26391299309604) (lf 26391299309604)) (node (lf 130306155323533) (lf 1103496267042521096) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224480056518695862450) (lf 882780299661443080) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117110136283269) (lf 8486457120597125791768) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959840787) (lf 918836584605384762) (lf 3959840787) (lf 3959840787)) (node (lf 1728707) (lf 1103496267982045206) (lf 1728707) (lf 1728707)) (node (lf 3326221) (lf 6051207677487115059220) (lf 3326221) (lf 3326221))) (node (node (lf 86322065875085) (lf 8264979109117012951084) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816351084699) (lf 8265060189303468556360) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778806339) (lf 1130525563669954602) (lf 6778806339) (lf 6778806339)) (node (lf 3342681) (lf 792716003695263766) (lf 3342681) (lf 3342681)))) (node (node (node (lf 352267) (lf 1080976070084001868) (lf 1071957877524906022) (lf 352267)) (node (lf 11745419427) (lf 900818888634728500) (lf 11745419427) (lf 11745419427)) (node (lf 126457663258818) (lf 1080989262411497562) (lf 126457663258818) (lf 126457663258818)) (node (lf 132507192058031) (lf 828744803935240200) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1712273) (lf 8855247886883911794712) (lf 936853182003937342) (lf 1712273)) (node (lf 3288719403) (lf 918834385582129206) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 1130496974353940492) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 7453151215494289850380) (lf 2039929) (lf 2039929))) (node (node (lf 100615985504407) (lf 1035911484293300248) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973740181) (lf 8855446063959214129210) (lf 101716973740181) (lf 101716973740181)) (node (lf 2023647) (lf 1130517866014703642) (lf 2023647) (lf 2023647)) (node (lf 3293463) (lf 8781343814799604269076) (lf 3293463) (lf 3293463))) (node (node (lf 14966579355) (lf 900814490588217388) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309471) (lf 1117002666804461640) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778552356) (lf 1130534360165761072) (lf 6778552356) (lf 6778552356)) (node (lf 774704900767711243) (lf 7674584209669826576410) (lf 774704900767711243) (lf 774704900767711243)))))))
set_option maxRecDepth 524288 in
private def p38681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x168c16084af05aa12fc05751c9810647223a0d21901c202dc90180c1243636bc187805f1aa607dc9238dcd044e48cc6679205246235c413b810b0f3a1d043be817303160634696923583c2084a919c2b51bc948660fb92030106486c6d780c1247e491c6e6924901ba48cc90c9236a467089c91d830f00be46cc6b8923304f2182c8b592351bde032432887630e721f2c2c08dfb0b4612c433884151912492e323847ea46746cc6b8923b061e017c3cd873d0eca48cc06452498e1a101a923c70d248b0c742035243833a490624a8076a47f1c3403e807f1ae237348ce831d247b009c1695237a4760c3c02f80c90eca1cf43cd923100be1c3413b80c3043e373418e82d2a4631c348e25219a40a4862901d203243636bc8f891bb1b9a089c681807b018248ec187805f071a09dc3cc879b0f3a1ce439e87410f4a1d943be92371be607dc91880c901c645ac6678def055a19446c882db058148ee27b9239a2d637ba918d231236635c40f5912f1bf548de6d791f123763734113830f00be0e3413b879d0e821df43cd873d0eca340c03d80e709e603240f29231246b46cc6b8923383d616046fd51b3810a46ca918c1e5071a36bc02f8d532432467408181131a5a05dc0c78df6947728ec33b8a3ea45f040c08591d71add48b68b58d7ca457018c0018172867703b4279833aa4531d5c913c7f70f5d489604484fb01bd488e3f9877aa4431dec3dac7f30ec90cee064868f0ed20cec3a2c7450f69487e03e807f1add487607680e919c1486e19091dea43335c40f38d52a42f35bc0f38d50a42b020c0f091a8a4271f2c25652118fea1dda907c063235703248d58748a41b0a7c6e7520b8fda1e22900c70d04720b4a1d1c48b08d5030606091e91bfd03061d180c10e220ca417a91ff863a477a8fdc30100be1c3406487650e7a100c3cd838d04ed0e8e0fb83a2a3eb030c8e2c38d080546868e28796874747d40c591fb240a361c901838d23fe33b402d80c105da37fc1758de105fe480439a87770f2e030c6e583a31ad24684904c1e702e548068fa818b240647ec06082ed1bfe47fc67680e900b61c3436b86cb0e92018c90080331a8e101c0d1920786420eaa8fad203071a47ec06082ed1bfe47fc67680e900b60bac6f082ff23ea1c342038213064207846e58d47018600cc3cb87350e92018c70b818d073a35a2902c1dd23c9480e3868402a403016c0c5819700c600cc6a351ff8552385a8fec7f50f2d47ee06091f9a3d247c28fbc7f70f0947c6388870d05ee0bec043831d23e147d638691f3819a033c20351f184660b4a8f7c0c923db1e148f5c7f70ec547a60fb870d23cf0c5c20351e58e1a478e04281c6a3c31cd43a48062a3bf1c348eec1f7080d476e064876523b31cf43bd8174a3af07f48ce51d5822206228e9c77d0fda1e728e8c17300c6473e3bb91c58fea1d22202c7f70edd03063868403080a07dc06091bb238a37828e6c49300ed472e25f84aaa38b47146b451bb8e1a021c8dd51c989aa12e28e2d1c52343040c08591a0a38f44bc7235151811245428e2c05d0e1a100c203838d05fa0c840bd8dcb23871dfc113827723831d143cf51bf8bba19528dec79f01921d143b451b38e1a46ca8ddc31d059d46e68978e50a36f1c341ce84028183079438680c1080d46d604291b28187089c13b40c183ca030c060870d01aa0c8418e8dcb1bc2089c201838d04ee1e743a0877d236a361c0e581030232044c6b48d4702ee063c72751b583ce10146b451b38232072a8d8c337235f03248d6c7ad23571fd43b051a9809a02aa8d3c4f5234b45ac71f51a38e1a0334067840aa34346746c3519f8dde1c928cec70d233702140e551998daa1b2c8cbc47f0a121612202c39d1c2d100e20280d90805465638683250d16036c20351938b261c028c8c6e508ae15ca8c7c6e50e15463611d823d0dbd462e35e85a8a313060c1d55187813e13aa8c2c1b103a5460e3738361070d46063778726a2ff455401651798dc215648bc517d8aa216a28bdc6f10e4d0f060a783c0a2f305742ba43c18dc20d8c1e08386a2ef1b942ac81510ae945d60928378a2e7009c01485f4a2e30c6c166454d8cc6117c27145438a8603442a6516f87c60f9c0438233063a0b32091c5810af6048a8b6c429096945ae0448503085212f28b4c197022205828b3c7f50f590f9e38683e6a2cb1be423f516381ee068403b51618fda1df28afc47f22bb18548adc61d0dbd45661b18384a2af035c0165155846a08dc36f5153811233a48a8c5050979453e07b81f5033a084a8a6c50d01bd452e36686d90b0945262778522a28f16c42e5514581ee07d40ce8214843b04440b14217843a033410b51438ba2450627f854aa27f036410c513d81fa0d3a25ac0890a0612d289dc5d50e31173e2e78718a27313fc2a580cd0b8144de66e85a319d144d62c286f9226544b60448423225944ce27e848b2263108423f512b89fa44aa897c1f90ba213fc2e0449981f6126403b512d89a213ec25a512b8926152a894c4a50b4d449e2528658a24b1b5436391238cce1c62890c6dd0d9e0edc14483aaa23f12942d6453f8a5a14fc06f511d8dd21c0a88dc12103891c163768704a233156c2ae802ca22f1adc1bb511586621a62889c35b07d60f42888c23906360a32887c33105bd443628b851b186d) (ReplayFast.packedGroup 6 0x4a260789214a50f0c94942c5010d3a1a1a941c76f0fee1d2a940c35507a549fe6b786511af944de89b8cbea4fb0ca4199927b864a49e6285926ea4ef140406f52758a161a2a641c4f5190549ce077923ea353033406991a8a4e3036c937c68b0c661a1a934c20124d149ae1948332a4d30e740c45265834e03dc109526386aa0dda930c0c923d61e9292ac7f50f4547fe8ff925519fd495e8b58dd6a4a71fcc3cd52519aa234a4665922f831a05ca90bc0e901ca32d28ffc2dd05b236328fac7f30e9946ee02f92508e8319446de473d89ee320a39cc05d24dd0cce90d873d190645ac199473581da0322199c3330e7a3822199c2ab00be1ce439e833301821d0418282b522d635746cd8cdd044203a401a91bb23ea0ce433682790f2e1cd43a4806323f7064471d51f580be1c343d687350f2e494a8ddc2d505ae46ec6eb51af884613aa39cc73d06661ce48b58d5c8e73486c3a083330e7a46bc36586d70e1a100c1d5838d018201748b5807f060a36f411380c30f321ce43d282c105ae0aac6cd51afa2d647fc6eb473d8e7a46bc8fd822701821944930805f01021d04182870d08060e341dc80c30f321ce43d282c1065e33e688e8bd88e7b03048fd865124c649848d784f701021d04182873d03ca079c8fa82d705b20aac6b5920519f147d6113805f24ad1cf602f83050e1a03243b2873d0f3647d28fdc0c10e820ccc04084f7235e4984931926524d647ec8dd922f00be0c1438681f708060e3490b920519fe0b7493452178102485c937c0c90eca49b639e877b02f549ae8dd80e101da03a40728dd9199633fc0fb81a7008a01dc04180af24cf14c410d51fba37647ec9339216a3f747ec110926985563632933d1bb03fa46740898d2923ca073402f83050e1a48142018cff071a00e404a87550eae1cd439c87970f5e09ec3388338a4cb498438891ff05560bd2931d261235e0304199874124c647fc6a8526381020c143288227056a0aac65e8d4d01d20b5c92782c10ce2489e3d292270671498690d83330e1a1b2c36b83ab080549668978584a4ab0b5c67c5163808e458a8d7d21b235e36ca928c03300c546be060921b0e8247fc6d586510e221c3420183b905560bd46c582d7112b44745204333a43622541994c83a2d636f25fdc7f70ead22fe8d783388667030490d8333117e320c3a04747871a030a199c8bf040246cc90f83330c161d0490d80c10e221c3c27b865117f635b402f85811b0a494416a82d705b235ac67a82ad009e32fc07486710e8e1ac464485b10bae326a3a3c083092203d427e913308fe02bc6bd8415097e00dc6c184ad090e1f4403387470ea54946113805f24b12fee06088bf0666486c92a8bfa9b7303b48978dc097f719445fd85811b8d2fee30587110e1e1b5436185a30ce23224358863b0c8e31f45fd91331b72110c928525581820ccc1f4860f24aa1c9a92fc7610f4603240da82c4a4bb1604721525b8b02345a92cc30524af1c3416087a50e721e648fa52558666030430788bf0ca2168c3388c890c8a1c0c64552518ae6313245fc2012366487c19980c10e820c1490d870d1b5635bc02f916b0b0222fc6eb8ddf09ee07ac2d180c90ec61d9439c873d0f961e6c9289253a38a09da928d16b1bae13dc00a8677096148de07a9219809e02aa199c201236603043a08305243645ac2c08333112a36ac6ef8d6f1bae13e404088bf00be16046ef870d03d603243b2873d08061e6c1c6827a917f038407680e901ca376466588bf19fd22563868087063a0b3c90c849523e2011491b4333840216048d980c10e820c1490d8333190619449278d6d112a371a927c07f00be089c8db921385821e64718c7f70f492256060921b0e8208041998c830ca213dc15c807f060a1c440f585a3112a289c17a82ab055a38c406487650e7a36cc3cd91b69c6303a46694c8380fe08042c0916b236635f46de8e3d03d6089c27c91fb01c203b407480e51c6e337468688bf833a1fae02291cc866701fc2c0916b23660c1416a82d705b21fac3478331066622fc6be8dbd1c7a07ac02f91b709f246f23dac7b50f3522fe27b8651117e320c02f92511129320e27b8651117e01fc641873d0f3646dc6b685a3177d320e3b280c90b722efa45fc07f1a2e36946e38e430106013c02f80f5015e46dc25f84dd0f3238c439c841724251fae2c091b3060a493c27b86510cfa1fac39e879b117e371c463c05f236d22fe4638633117e494c64148c7918e3224929d1b724a3168c6b6524f85b20b5c16a807f0b0245ac8d983051a1a35f46de8d9b1c7a017c8db804f09f207ac3cc879b0e721cf43c287650fd6032433e80ed057a38dc041916b236635f407a80ab0b02073471e81eb036e041c90a8d3a947719bc51d524d8192025c923c7610fea1d5290cc70d010e0c74167921923e148de0779236a487039416e8338a47f020c02280aaa47748cc91bc19d00ed48ce022804703c5472627d91c8a4631d94064521981060804386831d059e102c175839d056d480e10f82d2a36f089c13c4741a4360304901921901c21d048db8045248546de6d78201248e373411391b31ae2038405a830f00be333c0758df3236e44bc15b8dfb009e48c439c879904f2182c8b58491226637bc6f586510b462fec2438df6a463020c91d87a50f9613f48e48def0ca2)) (q (ReplayFast.packedGroup 6 0x4b3e03f808124ad4b3602d920ea5970c2417f8de6a3c3016c8f052c98ca238f2949c031006633f49498d26a58f0c446f052c58c361a2a8e8c05b24561f9c3cf8277002200148e8522b80b61d443bf922aa34f13e48d347b58f6a09ea961c70d07da2b2a960c3f7108947868f08760a57f379c1c98d52a57b042c0f3807f079a0e4c0db92992577488c3c351eb802e03248f58736a5731da415f92b78fce1eaa95ad2b51b0d4a8e11992a2a56b0f346f052b384660bda958c11124d14abe041870d05d20b3a956c3190d3f1a7c34352aba48e0322954c763019147b61e680c923da06da953cdcd079a379a952c087109d4a8e386808705ce0b4294ec05b01c60254032929ba3ea1d6294cc10b02e5479e0fe91e6a52331ec2528c38a49301fc15f523b8326064468f521387da1032901c31305a5213e386884ea4031fb43d451938fae1eec3af51678582348604a8a618f561f9c3ae48658dd2464a429c08301e60bb490c484f84720c6c16947cf8f56005c3d1c7e70e850fe6351868686771da406442bb9aee46cc6ac428f86aa0de20e3c28f057649240e3833a864f0ad466b41c790a60c9c8d98d5900ba379c38681f30396071c90280270052044c0e68d091a6a01ec0728039012a1d5c3aa87f70fea1d8c3d787a307f20b4c06e82fd063e12f419c8e271c3a1a3c27b8e1f019244bc0f78e2487f3342403d8de71ba20bfc1608227044636d46cb82911c050c9e8d9832707f2214c36b86cb0e220ebc1d4828524020a4417a884e864f214c36b86cb0e22213c19583af07520a14900832686571c34195433ba4921c346bb833b10ca0cae3e7832a90cb49246bb833b07f112ee3d19167066d0fe63868a60867712ec15d8d71249235dc181828f071a0a146b6805f1a420c7c6c38d710606480c1f683f90e4236148978d7f10ca0cea901cd871ae21c3c388870d0e4236148978d7f0d622e263478b88909f1c344274d2180be35bc90f8b63844e484c06144bba4920aec14784bb1aee214c386920116c6213e42789e096c71c4417a82911ae929863e78b4a90a71c44043808305ee207229fc7211b0912ee6b6805f057635c49248d7706060a3c388870d253214fc5ba89e110a621445a583f115a6480c6ba879f0f360ec41db87e70fe6298449287430f4e0b0c6b782d30056087c11982fb01e2084c0f080a91a4212ec5b18131024e35f425180168a7f4a6492492911ada0aec6b88d77051e1b5c36587cf074e0edc94d80e101d203b40728213043632fc6bf8cf52476020c29f529b8f9e0e3418183ed2535480e02f870d24054a6e02f870d10ce0cdc3d887f30f36480e0618277240635ba94cd24903ea4a466b68d770dae1b2c3868d49075e0e4c3e78ad2a4930aec924927d1ae10c9e14882f4857747a415d86d70d960c9c6bb87cf05624a6a573c2b1074d213e1f689ec8f9f0fdc1f68ae6864f0ac48d986d70d960ea415d832715ce0fdc701432785760fb470142bb8dae1b2c3868b4b23d20f248d982b107521f3a147c28f23d20aea147c2bb051e0c9c1e4432b87e22b4a193c6d70d961c348d982b125390aee14786d70d961c34948832723664a8c1958de705762d2a195c70d16964a8c8d986d70d961c3419582bb87e20aec569432b865e0cac16a835f23661c34428884f1ab2374494c82d705b236d46cb8d09044e0aa494982c519ae34d43d39295031a1fcc3a68062a54746cc36b86cb0e1a4a761d48b4b0f9f2b4c1f88e02864f35d46b8828f252235dc386885305aa4a7406780d901ba0c9c6b582d705ba35bc67a82d1063e00746c380af0e4236142e087cf17120cc45a547cf8e1e1c4429b86b0864f0a3c9488d71253a1c3442982d505220aa465f80e90f9e35b406e8d771ae20c0c3868851109e35bc193822725430b143d387a50fe61fdc3cd87af018646dc1f8860b253f0cf43468680a53b1c34147885305aa0b3c6b782d7055635aa94cc291052e365c16b8de69af7387427b8e2686bf0214386835e8f9f08cc168435f85a20b3c01380d923390d7610f82d0851f1b5c365828f07d20d7c1eb835d06b60d543e791b307da35ec94c91b3010a1b0c36b86cb0e1a0ea452a838703e6044c0e54d7b8d861b5c5388ae707620e123e7c2d50e1a35bc04382d1059e007401582330472033c06e82fd06260c7c25e8d6b1ada35c46c38d7d05ba017c13b808109ee33d43cf80af0fce12fc3b487cf095a105c6bd84dd1afe03b41fc80c8a5370a6c1d3435f86be4a6c1558d74a53735ac16b8d7107930ac46ba435f87ee0f241f483ed06bd4a6614883af15cd0d7e8d986d70d960d7c1d48ae686bf0d7c1d88ae686bf46cc1af8a5506ee0b5c16d82b11a064a5e0f9920486bf1b5c36582bb853e0eba147c3d307aa0d7c1ad835505760a3c94b9249197e35d415782a91ae20b5c6b5529785aa35dc66b92971a1203bc0ee923ea52f0b6c16c8d97054a379a147c70d252235dc04291b31ab207cc0e592050226342469a80e3031a0a3a8d9c1fb23650a3e94a805b05aa018c3a4874b0fea1fdc3cb876f018636d494b8d0905b60b646cb828f1bcd4a5e042870d252634d409d81cd038e0724066801b01554a4e042870d25254a56042870d006200cc6848d352527044c0ef81c8a5231c3494791dca4934a3c0fe9248a51f0c9418b8332a51b0d6c945c3f707a5) (q (ReplayFast.packedGroup 6 0x8a699c831100fa07a402d80c90eca1fcc3bd81af255e4cfc11582290b0216846ae4229835e07a4188807d00b603243b287f30ef608ac2d282288457016c2c08d4f021605d40c88dc48453021c188805b01921d943f9877b0ec21fd43d683e90dae1b2c3868581075e4afc98782d105aa0cdc19c832b0cda46f4114822aa61f1d943f9879b0ec21fd43a4805b0056087c119827904ee182c1c991991a9a120498752bf80b64afc6fb8d53032205e299fc087035e4bac189933d8a124cee07e80dea55f0c4403e81e91b5616049575339835e4cd471f933909de471a99ccde1010e213c6e583e925f207a403e85810b4235a2968c7650fe61e6c3b087f50e923784043884f1b960fa497c92eb00b61c3496883130442476416982770316009c1c68393031235a299ac50d266a4cde19192c4a66b14340f4860d263616046d28dab1bba3544998c191265b0e4c8e8531b86060c346d752dd8a1a07a403e85811b4a36ac957c5a11aa1369618f926e8c1b143495645a182160e4c39c41afa2d636940d780e925ba37ea251c313255d06be6d28e3d035e38942d0838fa3d20cca0d7c5a11b4a394427b807d00b607a418880c90ec61fdc3d281af254a4c6c6ef41af8b42369472884f700fa07a402d831101921d8c3fb87a51b8e06bc6ef8651079a089c16241af9b4a371c2d08e5109ee01f40f4805b062203242d281af1bf60e3c346868f1c86128c06780dd0922151c25f860c8c1f193435f460d89ee03243b187f70f9619bc33884ad002a46f2251d2eb09fa4c321c7c087062203243b287f30f361c3445f82d505a2087c8de82770c1e18341c741af810e1d8c3fb87370ec21fd43aa8da500fa016c3868313255e0b3c1698d1705aa087c0189279012a128c0d78016a61f00d40334e278112389a97ac423254303cc2754e2789f6040406f40c18182389a6d2d16b1b4949e601880989b4b168c6d2930f0b46168493c422b81921d943f9879b237a09ec1158395872a1afa6d2c5a10b4638fc8d381eb00fa016c6d28dd706161c8470e92f501921d943f9879b24364a8297ac0e9265936962d085a31c7e469c0f5807d2662369497a533181d2038c6f792af1a194c3e9478e1ca5430c2c975870d1b7a1c8470e840b071a4a8297ac05b0e1a021c42782d31b7a00ac10f8233061e366c06480350ec246f43fa860b25e94a8602d80c2a4f31c8471f4da581ae16842d18e3f234e07ac03e92eb00b61c3442782d31b7a009c10f8233061e366c06480350ec21d943fa87f30e921e6c031827703160e340c4840b26320e4c70e45a1a2d61682351d1f50f4d16862d086a300fa016c71e8da50a0249e417e831906460c9418f8dfb1b8e38946ef80e9044e07a498784a725414c3e28092ef80b64c3c8de5279a50a36962d08e3d0b4a1a8c03e805b1c8603ac277927905fa0c8c192831f1b8e38946ef822703d203243b187650fee1fcc3d2879b058a030c32992ee8e3b016c386884f05a6371c119830d0e3a3692987c60b0d3a1a022d0c5a124f2168c0f5807d22d64c3a997c0e901c6340a987c31f06460c6417e80dd00b6375c6f78dbd01d21a7411386810c1616dc8de45a1a4f20c94987927906460bf42d085a303d61a8c03e932f22d64cc2999c7d30a414cc602d8e371b7a03ac2788227019246f43b187650fee1fcc3d2879b058a09dc2f192eea65f49e418f85a324ad4cb68f48deea61b1c443868087059e0b4c06f823326591a8e0da930d265e0c943518e24a65f1a8c8ef8e24a6571a3419e530da61a4cac192930ea6574cac283926ea6574c342d18e1d24eb0c948ef46a380fa4bac388870d079a377c043884f063e0b3c99582d31b8e38f410f8233061a49d43518e42a4eb016c07584ef237a182c93a532781e2037a986c5a3036a01f497587110e1a0f349868087109e0c7c16782d3043e08cc99593270d4713f434380df0d464cb607a82faa6571c34994c087063e0b4c015850709794c9e02d8e371b7a142c07584f1061a1a2c992c60b23791c7606480350e391f3e02d803504461f3c16253239ad2389c08583cd03794c866ac8d5d263f08bc25852c98e424b2298ec76b01914c6e1e6822d8ca2169411682c4a633359c2d18d5ca62f35a427b8d5ca6234a949629310a62b4c54184830b258a389a98ad2a51ba24b1496353138fe61cea988d25709ee3782985d2c726154c3e712916b0b463872986d2570b46377a985cdd10616389a984c0c90e3b1d843fa874900cd08b638e822ca60f071c93f8d868963194425852c786124b1a982d1f50fa908be18483cd002600540de84a9058908b6117822d0d7d1c6e38d83cf0d7d4c0e3b080c8a6034b2c1818dd0a5d707d497552ff89ea48b28d6d1ad06794bf627a92fba2d6387297cd2f9061e0c446da52f99b960c3471352f7a2d638f297ac74925c14bce3908dd0a5e319445ba84b125d30f3c38d92e8a5df0e541c7c38f0d7d4bb63288b74a5d707e496d51bda37a09e2974c41b083a1afa973c0db01b21a7a972c6511ba14b8e3358332a5c311fc2408066a5bf1e7c3f3877f02f54b761588e12a5b71b2c36a8584a5870fc496152d38e1a2b7c1fb8b42a3b3016c96943fb879a0fea8d5d1d90f4d1ec68fa87b080d746ac03552d98e921fd43bb8174a5af121c71152d580b601aa969c03500c54b466f092a31b51) (ReplayFast.packedGroup 6 0x3243b287f30ef61a7c99b92e9018238948b5933d25db388c70e52e9862a4a9403592eb0e1a4b8c6e292e5879a212499e4dc580b63712971c70d1bbe39448b583cd25da38f234fc07d00b6486c0878315262a03243b187f70f964a94035870d0d3e4b946e880c122d64b8c70e52e5a436043c18a92a500d606ac975870d01fa037c424872125691a7e08783150d3e486e8f4921b0a124b2290dc10f254a142c985806b00fa016c38680c90ec61fdc3e5921b1ba203048b585091c3a3894971c65126c64ba45ba521b821e4a94285930b00fa016c064806b0e1a486c39092e3079a2dd433b861f16e54b8e2848ddea5a306f40018066a59307a40f58e24821f47a408747b5800a018a39ec7b5019108a618380c2821f08a40878e1f0e7a13b41fc8d7a8e7b08a4087873d238f4d7c712473d8452043c70f810100d601f4975805b0e1a07ac39e83f925f2030406487630fee1f2c8b58e1d1c46037c18992f11ba1388e04392e511310fe618c83f88e7b08a4087841b89fa387a087c22900d61b5c365810f09da106c956916b0b020ebc98b91c70e7a0e4c33c8b1c8837106c8d38e5109ee4bda20dc4ed2559043e0f4807d00b6043c28492ad25f203243b287f30ef608ac08782290a124ab497c85af0b424d22087c10f255a4b8c114810f255a4be4035870d22d6106c71183cd25922dd2711d2eb0e3f1c847218ddf02024cfa20dc1e900fa016c06487630fee1f2c3d2878500d61c3472392d1234a04041e68227045e12ac42481bb057e12fc04981cd05aa02c468d410f8452142c27e8e430e42391a086c1bd0ca61c7c087810d0d7d08a69aa841b045201f402d8509255a4be471153698fee1f2a20dc41b26ab13b427984ef255a469220dc1e9045201ac03e92eb00b6106c95692f901921d8c3b287f70fe61e143d287cb0ef64d04115916b0b02168499092af01fa4cfe043831301bd4c9604484b888371424114c06b00fa016c20d8e4b045238946da81eb22d6387495692f9018203243b087630fea1fdc3a487cb26c6105400a933f09024c92725c4f109de4bda114c41b255a4be4971916b00fa07a402d80c90ec61fdc3e5806b045212249b48e4b26aa393a9b4c48100fa07a402d8415002a4c96992847e84531d8c3fb87850ec21fd43a481e900d601f402d822926d60f340dd81bd039a000c032818b26d14d562589354a6d34bac9b4536ba2d6392e3b187f70f9601ac03e8e4b25a14da607e8212a6cf016c06487610fea1d24033800523794d963868087059e1c761a580de8e3703f410a441b80d601f402d80d701ba13b438e8e2503d645ac2858e1d25f2030406487610ec61fd43fb87550f0a1f2c9b180070026106c20e81bd26ca1c6c6e853658e1a128c1678d0905aa130c04c5363896212ac6e884c3094634229aac7211c79392e3908e3d1bbe12ac25184c31a2d1c7602d850b09da01f40f492f90192486c38e84890e42392a90dc7630fee1e943c281e900fa4694968822f24354b8e6e387211b951c768b587630fee1f2c114921b0e4207a427680dd01ae01ac03e871ca4371d8c3fb87cb0f0a07a427680d101ae01ac03e91a525a212ac1e684bf0982130c0dd8e351a36073402880ac8e3b1c7471e84b11bbd08a63b087f50e924cfa0d7cd0909463742035c1af045201ac07480eb26be47a49a9406b80d6486c9b1406ba6aa4d94971806b035e08a49ae5365a6aa19ac11493651af745ac6bd5355a6aa08a4060936126c706bc114935f00d74d54114806b266e030427993672436379c1829362a6cf01ac18a91e904524d540359337018213cc98a936280d708a403580c109e60e3c9b2d2f926c706bc114807d00b6388e2c08d591c46042c0f3819123b501ae9aa806b05fa49ba035c22926aa4d84035916b09de38729b0c32524dd01ae0d7822900fa016c2c08d591c46079c0c8848900d54d7e8978e1ea6bb44bc8f48e1ea6b3022425e53558a1206ba114c1af25d608a407080e901c603ac9a99351079a4d54041850926ae45ac8979358a6b70e4c3288ad2a6b314241f485af0dae1b2c3868e3724ba4d146e083af07264ab456986511c8d4d5e18a80dea6ab44bc6885353a25e37ca9a8d12f269f34442518dd8a69b37842518d1a845345ac114534b89e64a8699b91a49bbb121428f422d811212f421184b90e220c5471392a101bd08a611481e9035e08b4276934b0b02357471d8191269a4cdc71f84f31bb94d366ae8309265a36f29a5c1af045208b427683cd09ee13bc253934b266e471a9a5c3e90dae1b2c3868581075e47ee1958b4a845b08a418481e9035e01f402d80c90ec61d943fb87f30f4a1dec9a5822d0b02357408591fb02e94d2e114830900fa07a402d80c90eca1fcc3bd81af0a124d0499b822b269616842c08d5ca683016c9a0810b02ea0644727534b835e4bac28485c10b8608a4184807d03d2016c06487650fe61dec3b187f70f4a1d843fa87d3079a16bc1158227058a12942d0934126861a043469149269344bc9a2534787e2030a9a2d25d1ac14d0e02d9324a68316046b445a183d201f42d0533f80b6001c033422d879a0c2403e822ca673143499b530f89fe14347234229a2d606bc99c822909e613dc6eed12f1c6d08a699c831103d206bc03e805b01921d943f9877b04524a946e2c5811aa2042c0ba81911bb9)))) (q (q (ReplayFast.packedGroup 6 0x21240de81bb0ca60044083810b039a0afc16a82d905ae45ac34f93210e421604971469f9a8e346c6d480531ba9194e3868b750e1e1c44358869f1c8d106e116822f16e601f402d835d021e08ac952930101921d943f9877b1ba237840358dc5262d08b61178b7300fa016c1ae810f04564a9498080c90ec61fdc3d287850646106c329822d1c3d194e191822f00d601f438683cd109206f40dd8011020e073415f82d505b20b5c9428d3f1a22367c99b805301a202aa20dc323254a3764116c501258908ae1178b7306ba01ac03e805b0ca64be406487610ec61d943fa87f70fe61d243d687850f961e6c115822d1c3e36d4060916b1c3a46dc258860b082e44cc70d422d80d64be438683cd16ea45ac11687411b9508b61178b7300fa01ac1e681bd0006040c975805b018646dc031838d1c9e062c0c49322845708bc5b9807d00b6194c97c80c90ec21fd43a4835d021e01ac975822b1c3e106c6da8dd122d64c3470e80cf045a44cc70d803725ae019a116c08701921d8c3fb87cb0e1a182c8de8491043e005416884ab05aa12fc45f868d0a8d08ae1178b7300fa016c32992f901921d943f9877b045a372c115884e845b08bc5b9807d00b6194c97c80c90ec21fd43d6835d021e01ac1168e4b010e37fc3058e351c9f1c3433b8671254e2dd271ac35d00fa016c06487610fea1d248d292a12266019c71a84871c9d392e329806b1bc24abc98b422d8e1e1c446ec86b11c8e37fc3058671045937fe04380c90ec21fd43d6870d0e7a46f41c6821f25860b4416a83369bab03d40554d8b85a20b5445f484f8e42371a329c22f16e6043c03e850b0ca64b2c6c5884f1b6a089c977484f80fa016c06487630fee1e943c2850b06ba01ac38683cd109206f40dd8011039a0afc16a82d905ae213c6cbc05b01921d943f9879b0ec21fd43d680c326860fc494f4d8b845e2dcc03e805b021e194c96580c90eca1fcc3cd87610fea1eb4285835d00d6370470f822701864d0c1c6868125864caa329c50b0ca636946e846538ca608bc5b9850b06ba0c0c6d292571b564b94240869d00fa016c06487630fee1f2c285806b0d0e1a0406793430a8e00548e54b7383d24d7c964484f99fa48dc6c5465386ba08bc3868dc11bb2387c1868087063e0b4c16781e9043e0b5490d435d821e0d74199835d045e043c9438df286bb043c035807d00b6379c0f486531bfe0c4406487630eca1fdc3f987850f4a1f2c3bd923906ba4a9498f8dcc86bb379c6ff81e91b2e36ba117c06b0dae1b2c386822f09da13cc2778e4b234a4d2c9b0916b0b0238746de9335075e35741e68393159508be0878b730666143c087870f0e222dcc358806b00fa016c386884f06ba4a94985927b03d203243b287f30ef608bc347872116ee4b8c1e68dc4845f2dcc1ae92a5261601f402d806b0a1e043c38787110d62213c93d81e901921d8c3fb87cb0f4a1e143b087f50e9206ac386822e86bb35645b992f9109e143c087870f0e221ac4035807d00b61c346ea80c11b6a49ec34792f1010e182c45f91bd05aa0d726eacb7325f201f402d80c90ec21fd43d6884f0a1e043c38787110d6201ac3868dd50d1e2ddc953c3ed067937566ea808716e64be403e805b01921d843fa8749109e46946e592a100ce122472752a180fa016c06487630fee1f2c3c2806b005e001c0018005006212ac0dc921b1a3612fc0e682d5016537565b992f900fa016c06487650fe61dec3b187f70f961e943c2806b22d637541159341255e16042d09320a4f703046e8868f22d64b4290dc07d00b603243b287f30f3601ac8d88277071a4b0a6eac07d00b603243b187f70f961e943c287610fea1d24287810f0e1e1c445b986b100d606ac38692e30e4208be8d28de1256a08bc9508b770a2e12aa427c50f021e1c3c3888b730d6201ac03e805b1bce37fc90d81e90622021c42780c91b5e1d943f9877b1b2f4ba42c092be96e749ec5b9850b266d2dce5b98d5983d2079c6ac4b738ca6142c035807d00b62dcc6da916b1b4a0c0470e8dd10192089c3b193430fee1a2c34087850f960354067868d117e0b5416c82d71a12365c02780af015612fc0e684af057a06ea5b9c66b00d61c346ea83cd16ea18645b985e325e5375632983030a16369497286190902121423f84211ba9194e335810f00d601f43868de703d245ac2858da51bde4cdc6e692a71b5e4c6c1138b752686194c5b992f38dde1842978c68f04594bb66f38dff25d31c846fd52e580fa016c06487650fe61e6c3b187f70f0a1d843fa87ad0e9201ac6d58dd126ce019c3058003000a1a040de82770d1a0fac19e52d19c3a194464452a180d601f402d92d0a4371c349538dff16ea1a7e3378b76845b322433b8c84821f01ac975810f254a0c5434f84ed24364c4496292a1018213dc116810101be19e444c52a1a34e01ac975870d25ca4b8a116c22d1c6d486e27684f309de4a8234fc69f243607a48f4935d2591486e8f4869f021e0c54952806b00fa4bac02d92f1258a4c5406487650fe61dec97692e924364bca976ce1f0182040471392ed01bd486e386921aa5e74bcc6f052f18a12142c978841b262f1c8497152f18a1613f4723521b879a212439080df0202391a34fc69f03d2079c8f48d59a59216046ac469fa3d2486c087831500d601f4975805b262a) (ReplayFast.packedGroup 6 0x2040dd8653019106ee03581c7254a12e402d87610fea1d240dd865107f234a20ddc7610fea1d2402d83f91a8d05ce087806100d64bac38787110e1a4be429f8085236647940e5811302e607b40638d531ad2357428485c1225e481410686b11ac2139c6798d650d1e130c91d895482e7018408792f90a7e1c3404292eb0396044c20891b3097a043c97c80610a7e46cc36b86cb075e05cc0dd865389ea13dc27791b91c8d06ee1af80810e1a021497581cb0226040c20891b300b603243b087650fea1fcc3a4877b0376194c38f92931a9e08bc693471f8102016c06487650fe61e6c3b087f50f5a1d5416a806b038e0ce48d8866d258646f413d84a5000a08841c980991a9a0bac679465380b6354c69686531b5d05ce386808525d6072c0898103236605cc6b5453f80d6361c5b98d711afa35b404084f70a7e07b406385811a9114fe074808700d6071c02d870d01921d943f9879b0a7e35241c9873d04ee19b410f8d8a8a7f01ac2c0853e89731c7c6b4410f8a164cdc285806100d64bac386884f010a46cc8f281cb039a044c937831f021e02f40f681f1018e354c68f8d51006648148978d6519e64d1491d82d909124a72087c0610a16213c04291b325d6104438681cb022649bc18f81032636016c69f84b91b56353c6938dbd00fe06340ba87770efa1fd43f687490ece043c06444b98a164bac030884f010a1c340e580290972492c34044b98a164bac69f8061109e02148d984110e1a072c089926f063e040c98d805b0c1612e48db807f044e1e7c9a187e70ea21dfc0878d5d072605ea087c4ef225e043a69fc0610a16213c8d992da897334a425c8d50909f4c6c0358d711afa35b4074884f0b0235246c181ed2661213e0358da51ade089c0408d7101d2031c6c292ff1b2d12f66de8d5d1a7612e61c9818d23a110469759205265d08ae96593011b99043e0878dc11ac234fc0c691ba80c301ac0e384b100c20304115865125f508ae030822b06263742030c4b125d61c440308d67254a0c54208884f16e6143c04484b9097a4bd49ab4d67a2d612c497c806100d6071c975805b0e1a359c04291b323ca072c20881cd0052040c08983131ad635ec3288dbd1aba34ec11383930066063471d81770eee1df43fa87ed0eda1e7409e827d0ace182c7148d7f891a11fa6bdd1b31bae35440f681729ad7016c6b48de11b9607b41c991c3037505ce386808525d6072c0898103236601ac0e3805b010213dc3288dab1a5235440c6839302e61df43f687670192038c9028cfe9acf4bac3868b73010e0c4c1678cf5868e037a5b9c06b260d018614d8060909f01ac0e392eb1afe361c713927e80c301ac4278b73018e037406b84b125d61c3497c8cf52366072c013810302260b4c8b5806109fa043a67ac4fd1afd2dce06e80d700d6071c975870d09fe4c3c2828d7f1c6e072c328802705a63762427c29b00d6142406384b125f203ac06e80d725d61c3442791b30396009c081811305a645ac030c4ed00d6071c02d806100fe03243b287f30ef606ec3288dbd1aba194c69d41bb80b635a46a386531b95018627680dd01ae016c03081bb1b563544040839301924884928484f81d613b406e80d700d6071c02d870d1b0e45ac93f8d7d2546128c16780811ad633d416a80c9006a130c92380988e8307b46b48d5d0e3f19446a84653872648ba258c50b2559106e1868daa8823021499d43f9806608be0c68062845b14041fc422b80d64bac3868d771ba206be04281ae837701ac975870d1afa375c0d7d23d0395031e0f681f11ace46cc6c2406ba5d6031c07080e901d601ac0d7932f1be6020c199832524ed06be8f4806b818e03ac07481bb045a0a6c0d7806b018e03a407180eb037608ac1178d090182472470e865108222efa117c06b0dae1b2c11741af818e03a407581bb035e08b69a992ec835f031c07181af018e038c075935103764d34975822d0e3d08be573869e845b01ac06380e901c603ac0dd84fd04571c346f98e1f1c8e4d3c1e68b750ca212c20ddc0c701d201ac0dd850107f2379c34f92eb037614041fc80c701d603a41168de7079a01ac070932f0106037c1918daf016e02e403e884e8377031c087c0eb01d237cc1588e0c818f043c06383330456031c2769360818f08ac035870d0836031c8d3865303760f345ba8679237106ee1158d7b018f1d0406383232509031e115822f018e4bf48e340c78e8244bc5b9806b08361d04115869f079a01ac6e380c5018e01f4975805b0dae1b2c1c683a701860edc3cf87e70f1606ec07f8c83839a084a5b9c74108360f34035822b190603fc34f806b018a031c03e92eb109f016c36b86cb071a0ebc06181830f3e1f9c109878b039a06ea3e5c2d913b91d0620d822b09da08bc03586d70d961c3470f9337079a37048b58e3709ea4d1492e8393075e2b2a34fd2c325a5106e115841b234e194c8dc84f7225e4bda329c22b045e391c27b84b1a2d638da20dc22b0836374492b84f5266a377a20dc4ed1b4908b66f98dcd063e4c32115c10f045608b4199435d864a101a116d27504570d74117810f00d601f402d8b7304564a9498080c90ec61fdc3c287a50f9608b420d86531c3e03048b58e1d1c46194425884af0026005425f81b90582073416a82d91a1203d40584653a6022dcc03e870d079a)) (q (ReplayFast.packedGroup 6 0x16ea20dc06108351d9603082b519d91d1e03082b5199d1c7e16b89dc821f017c13c410d821a043a15fccdd056a3822086c10d063e49c2087c711011a0434043831f0e1a0b3c169823305f603c428580de821b043406d80d924dd0436046931b03d201f40308711021a33746de8dd700be089c1e682bf021e14342e0912f13220bd41548e08821f018466e8045079a36f402f8def263607a403e8e3d021e1fdc3b183fb1c6e12e433cc1a71c1112e607b91cc87f703b427880c8821f018466e80f700fa1e143d2810f05aa48fc94481cd0ee634ea15fcdd71bde018466e87110e1a0bdc68682d901ca277415f87a50fee1d8c06485b71c7a44bc71b84e713b6144426389d9091e38a21fcc6ef0e45043604683f9225e03fc33c871f0eca043402283fb0ece1d021fdc045079a03fc897931b03d2168c6e3805f0e8e1fdc3cc87b9268e0f3407f912f03d21c345a583fb094a12e459f819d24ce01da3b3c1a723991d1e03e87850f4a1df4087410da25e023498d81e900fa0184663913719d2017c08687f70f321d1c34f4765879a023498d81e900fa1c4438682f70ece1d9416c80e513ba20544f085a3094e371c064822725711d9e030870d226e1f2c65a471f879a03fc89780610e221c3436a8ccf1bf6168c3a08849034e0aa417a8d9113ba0b6c6818045015e4a2403b8499232234b46f58df70ace2d9a33cc0ff225e4c6c0f48061199637346d58ddf00be13d42d18741034e1fac0308ccb034e44bc6ef80ff00fa33fc07280c90ec21d8c3b387f50fee1fb43aa87850fc619e410a85c30b7519e6072807d039a06e4154800323fe0252258c76701910fe6046871107f219e46d583cd096214342e0871f13220bd41548db28e3f36bc6d58dc10e221c3417b84e719fa130c16c89da896312c46e34679811a0fe498d81e900fa1c4402f86790a1a1704419871f079a089c4c882d505ea213c15f82a90f561f9c3b48e0d0e6b13bc39a4991808a020c07b8711247e02bc10684e30937126c03b484f8e220bd41548de48e3f4c6c6e68dd901da1c7a419c50d0b82170c2d7931b0e221c3417b84e710660f344278df31a220b644f089dd094a276a427c4ef109e340c07685a124b633ca427c4ef079a03dc02f81e900fa1c3407384c3019216844ed876105b20b6c3fa8d531b221f4c0ce80490a3e120403b4833a636373467f8dd901ca1c7e27792dc8cf3017c98d81e90cf21c7c1e682270962390c2778832896319e4022808301ee1c442d18741034e0aa403b82f5096202ba419c0f700fa37ec07680c90ec61fdc3c287a5057e1df616a923f251207346a18773820e06da38fcddf0b460ad43a046798e221c3417b84e70cf20f343b2871f1be6390c16c85a313b91d9638882f70e1a340c68b85a313ba47fc15487418dae1b2c1d3869e8e3f1c3426189db16be0b642d18dfa8cf31c4417b86d70d961c346e68cff1bbe37642d184c3140e2d7c8ff83f705520e9c57f44b1891e138a1fcd31b03d201f40308cc719c2332c667805f01da13bc1e6822701921d8c3fb87850f4a0afc16a82d905ae32d46618083009e4a240788cb90156041c0e681b6854b07d42c2408d854a02340fc83f88947017c95e43f987f20acc25843f9a5ce02321e4c70d15a62b2c2528ac6854b01840dd408d879201840dd807d07f21c34046808706260b3c16a84a3254607a432982b300c20a9466e46538202183627e80de854b018467684f7198e017c152453f833a0622258c06119da106e3908ce887f30234285831326ca1a1a15dc01726261d62152c061198e33846618cb5061a00ec26180e7018f4aac04c408d811a031c6ac9306818f0a946bb860d018d0a9630692c8811b487c03083f909624c1c15281bb0dae1b2c1d782bb0e1a0f340468dbd1aba38fc02f822702160e4c569867725be09f2046c6d70d960ebc15d83cd083603e4046870d0a7e372c32891fa8a7f0e4c1578d568973168c98c83931b8d02361e6870d106620dc5658ad3094e12e432884a90216372c11385a102f61df43bd87ed0fe61cfc3d48787002e0afc0db802f011a0b540e680ab1a3512f64c883f11335106e030870d198e32f49ad8cec854b12c498383f9057601846658dd11b56354402f810b072605ec3be87ed0f3a0a946c68411844209da1fcc3f909624c1c15980610e1a335c66e8ced079a19445ba8581226d04363d287850b4601846638cd7044e0f3408682c487f3018466582af1b9d0aee15d8309060e36d215dc41b1ba106ee1598cd6821f0afc0088227037a36f42d18dc680d71fb43b9406180c24a3c8ef8061821e4bec035810f057635dc386808525d6072c0898d35031a01842089295038e02040dd8db5254a3744115865101820fe496681ef267238921fcc4ed266d06ee040806b021e0aec6bb870d010a4bac0e581131a6a06348f281cd00c2104494a91bb0e961fdc3ab81bb03de38949af92051a12130c04b41bb80c2043c03582bb1aee1c3404292eb0396044c69a818d082246ec3a487f50eee040c02d8174821f45ac08741738d1e1482087c06b038e043c0b992a516e646cc3a0810f02e64a945b9870d010a4bac0e5811300c210448d9806b038e4b1c02d81bb234a357469d8dd70066063403f91e10cf203220ddc10f02e64a945b9870d010a4bac0e5811300c210448d992c700b6) (q (ReplayFast.packedGroup 6 0x43523bec2b521a91046208902520da42647ed807d03d20f34085805f061a089c1c9877c8ef7411c154909e87f70c0c834900d1f8e3c9c03f81e9079a017408582d905861e943d587f70fce1d8c3c581b7039a073c7c480f70342458c10981f921260fec249908e88230c0c20d877b20323f4c0f483930822427a3d1c66709c51046085805f25be017c1548411208d1dee181877b1f6e0e4c113807f00be030c3cd87f30f4e0b0416b879f9ffa0aa4816477b844e01fc18183cd058a1e9c3f9879b00be0c0c06182b5045910d60f4805f07264a6220dc2b520ed08be20d822f210642ec81990a51dae3fac21a819121f910d608581e7044e01f4180805f0eee3e8c078921505aa10d23bbc10b03ce1d86074805f25b246ea21ad1ab058108be20d843520da41a4756900d1f8e01fc1e681e9021608bc3b081b68ee70aac8224761839a016c18180f10ec21e9c3f9877b0f3d1d8603f8083058a0b0c11182d524324112117c0e9079a01fc18187870f121fcc3f6874d0f520b14161800505aa016c944822f1f11144e3b981e901d2016c1e6830325321ddc3fa874900b601fc91587e70f561ed416244358836017c1868435045a0e4c7db8fdb1d063f4c03e81e9079a089c16287a70f4a1eac3f987f70fce1d343cd87630f1609e430585131fea03a40f480f103f21d84109818b034646ec7b5476180fa07340f081b7020e3daa289c0e907f63fc48998fed006e019c2438ff2886b0c3402f85131d2e409480c8fb701d201fc11381ed018647443cd818d0fe63dec3d3928905aa0b0220dc4350ec2106c83690691d5a40347e38f27060601fc1e681e902160b6416187a70fe61dec02d879f82ea1dce0c8909088370e4c20d8fb68ec310d43b9843500fa07a4289906d20d23ab47e38f2706060f3402d810b05b21d84161451383d201f402f830d0a2642647ed83cd044e042c3bec2c50ec349b43d34513861a017c03e8513079a089c16287a70fe61e6c0614513861a07a43b08fd2886b420c85d9033214a3b5c7f58f4900be0c0403e822701d2079c085803105b20b0492787a70f4a1eac30587f30fee1f9c39d874d0ec61ebc3ae801700ce032419c8099086a144c879913321f51dce80690251e36406402f830d00f60b645b1476589320b123b0ceb501d247443abc191215d12669008788883707a403e805f061a0e4c7ed8e831fa63c3c07483cd044e00c416c82c50f4e1e943d587f30fee1f9c3a687630f5e1d7403380c90672026424084ed0d1a144c25f8ff1053b03fc2a3422da0ee0e4c7f2422b8f761f420e5c53309c5071e8f4808c83771fd43c1408d845a3824046822d1c05023604681f323ca076c902808103561b5c36591b3045a0ea40e381bb03961a7c25384a5053a4a941158d5700ba07b420d829323fe36546988d07007e0394063441b837608b46f2429d811a06ac36b86cb236608b41d481c703e6481438886d50836126492c84e6845b06ec04691b300c208b466e8e1d1bde357414e82a9263601746de8d9b0726088413b879f0fce1d740f9920523ca34340e6873580f6039416e803b012908b615a822c8e3f005c3d1879e845b018466b81cb810207cc8f281db039a48148d98061199e32f490b8cb519720c0c02e81ed0072072c04a87570fee1d8c39a80c919c213d48978ce88397018416a82d906be332a0ddc06103760a5c14c8cd2837702348d980610dae1b2c1d781bb236606ac0e381f3240a021438681cb004e19e411682b3079108b6157822c8cf31c34901449989321a7a20dc41b1aad0f260308cd2845b1a7c0308711198e337465e8ccb0726129432883c919da08b42734499894a0f2220dc3931b650f261e48ada811b0184046841b197e0a746ba441b811a018424c808d05421d841e68679011a4a94030841b0eca1c7c1488cd28e3f018466787110e1a330c17a871e8ed707d43b3c39f03111d960309339226d106e0308ccf19ba1c3c3888ced083644bc35887668ec30234952920c8cf3023414c86788e8f07d406f4741805611ba33cc061052e334a24cccd7053a380a195d261058902360468d7500c20ad465f432780961262046c08d02190afe37886be821b380c0308326811b01f4046806103d24c6c08682bf03f244bc1958cdd1b7a37bc71f8e3700be13cc076868f01921d843fa87d30cf203dc109821b2466170c3be432b821a02343878711057e44bc35881f9263607a403e86d70d961d943a3876b074e1d043b9832b1b663834252805f01da1a3c39a87610fea1f4c8a485c30f0b14242e047738ee61c345a683f715d11dce3478e0c8ed7023408682bf03f244bc3b2874709ee1c3c38886b1263607a403e80610e1a1dcc3c28cc71b72370407b81a70d1e084c10d92330b8601dc24085250fae1eec3b5873507da21523c2c07d03d2023498d810d057e44bc38787110d621d9427b87470ee60ad489780610dae1b2c3868ce10d1e16041d78cbd07260fb456a47478e8e37921e4c3ed07911d963b28e168efb01dc24085248ee70ad40308cc7243a338402f876981921a3c8d645a58b4a1afa3b3c0610e1a332c67083cd0ca22e2215fc061057e043404680610ece1c8467482b51c251d9e98d81e900c21b5c3658ced1b96394407b805f234e168c3a0869f034e0aa41c683af1b5207d4110821b04ee170c3cf87e70fca) (ReplayFast.packedGroup 6 0x40e23e8c1070895144e1fd80c3071a144c3cfd0bb204a426418483cd044e1df616283ad8f4e494c13b43a5874a1b441d645138fa20fec18080c3071a089c11487991c620b1416082d70efa0f343cf43fb81860e34806908320d241b41e6830903d2144c793884905b2039416187a71c624adc8fa92230f5e1d7483b81a307f63ab401887ef012a07343e58fc703ea084c07f908f0672145c03347cb821605ea1fdcf2701ca41a416c900d07f60aa48a79045039a088c3e54513a10641a483680c3071a106c756900d0a263f1c419900d0a263f1c0fa87650fd607847c447eba01a041c07885131f8e07a41e687ea89770bfc25d47cb86121f2a063c07b018d1fde02f91bc8e7b017c39e47cf80fe1f3a225c30908951fd60758ddc8b430c342d047f380f64a723f8c70d22dd1fbe03d92788fdb0c1c927406780b6019a031c05b00c501a602d806880cb016c03241b780fa06da13bc05f04ed026603d8098813b01ec04e42c180fe0b020dcc07d037106f603e81bc812b01ec04a44ad810212b213ec05f04f909ee02f827a82f701740bd417580ba05d20bbc05d02ed05e602e81788957020425544af810212ba04bc07b012d026e03d809a858b01fc16242c380fe0b0a3b5c19f0ed51cee3f9873a8fb71fcc3ed47938fe61e4a3b8c7f30ee11fa63fa93028e671fd439947c98fea1f223ddc7bb0fe11f9e3dd87e88fbf1eec3ef47d78f761f5a3e3c7bb0f8d1f763f387ee8f2b1f9c3ca47bf8fda1f7239bc7f70e6d1e463fb87be8e871fdc3c840178e86005a39fc73f002d1cee39d80168e6f1cdc00b47338e66005a114c05f04512ba6085805d24112b6e1c18053034605824edc1f724c9213e37a918e8fcb021c8b847ab81f644aa3d2c0ff228502ce04180b2815f020c05743898dce0e2225bc089096d0b4e04382d2859b021c16642cf810e0b3a168c08705a10f8e38683e28aeb1b942ba40ad810602b2055c083015502c604180b08c131b8c30445798dca15e22b9c6e50ae515de3728576870f1b9c1c3438b8dce0e2a1c2c6e707091c2e370870a87cb1c341f243e18e1a0f823cdc0852235071604281c4838702140e141c9810a072233cc0870cf11e5e0cd92b08f071b9c8ac476380c233923a6c06119b908be0308cce8193018466b40c3845e03240619082897712ec16040c3a14a089c819807d21760c0440a8fa301863d2407282d90072073c8b340c38186067c86a40c3902a3e8c819877d1dae42ec07481f5214a089c03e830100be1d940e680c3018a43f40c991bb0e921fd492f896a8187030c208c19321f9030e01980e9020e089c03e830100be46ec3a487f50e661e0c3cb8017036e06e48db80c30bca155c1e786f30d7d0e563318718819308bc20883950192409483690991e7201f40f4830d079a089c16287ab0fce1e2c3f290b504f307d40cf81888193032480c8f3120d23ad440a8f8d04f20f2e11090470556427a13cc76f039e03a402f81e900fa00cc083830323761d243fa87330f061e5c00b81b70372155c1e58278819320540fa830300fe03247bd900d1d2e3c6c019805f044e03a416c82c10f4e1e943f987f70e9a1e6c3d7899b01860cdc0c583ef031200a442740c980fe20540fa830303d20f344248227058a1e9c3f980c90312062c0cf89da81930c0c03f83cd044e0b143d287f70ec61e9c3f9879b0e9a017c0f480290206112c56a80e9019246dc276860b15b600cc9704adb8c1613b477f803125c12b5673781cf1cb9212603f8f271f120b6408381cf058612640db481583ea065c8ea4395845e0e54812906d21320c3411390b503ea067c0c4810310910e56208822f102a406475a8395158f067c84f439583ea41a41ca87648edf064c857439583ea06240888f8d039a040c8578193006603a40f4807d060646ec3a4874b0fea1fdc39987830f2e1dbc0db81b9027a04ec1e5855104f20884931427980be005c13b82790bca0e524f0c5b30e452646066804d010605848d480ad07061f8a40ac07f060610441178815044e26440c5819f032e276c3f987a7058a0f3481649db8e9a3b2c7ce899b81d246ea4c8c22703ea0c0c0c48029020604444248f7b13362644816499b83e2160481d49919d2e00cc074822700fe0c0c42782c105ae0aac7fe485589be44ea427c05f00fe1e9c3d287f30fee1d343cd876300ce46dc06484810c1613b423f484981e2320c2254815882208bc756900d102a20ce0cf9076902b07d40c48111102a3e223f5c03301d2016c0fa807f0fd6084a40ac03302060f340f480e900b601fc3b287eb839a06dc3c387f30e9a018c0c990908ecb03c4109441188221d9229fc1f50a7d1f9603e8103022206dc0e78f928ecb0ad485a4411845e10443b287d08fc7199c17a47d1856a427a3e5c07f079a0b143d587e70eba112c00180948f830b043d587e70eba320c04a47b9839a453a3c4c2d905ae3c823b2c19d03ea062408182270606453c0e6844b056a40b2225c07f03d20f343b281b688230c0c834900d03d20f3403f81f5033a062401380210036040c08d81111f12104479380e505b200e40e78d21058510460ce80f700ee453c24080f700fe36ec0e681b70f0e1e243f987ed0f821ea416282c3002a001411182d5208a02bc15484bf070e09c42fb845908964222117c22f08221df23dad0570552))))) (q (q (q (ReplayFast.packedGroup 6 0x339402780f101d2089c17f81a3033e33b43cc91c11c621d44160899b25aa333c16a8fa9091202bc26e8fa699db12ec078822705fe231c3058ce90e921d2c92a840505820b1416a80ab039a33b408380330ec933b69088cdd1ed533a6074899b25aa333c7d4848922663e9a672c4bb20a212ec0d1819f1f021ddc7df4ccf81d2266c03180371f4912ee07482ff05ae2d9a178c0f103ee089c17f8213039a078425d82f10e9247f492a8277199e0b1266bc3c7080532fe37386e107890bc6078821303c203a4030899b25aa34e41788fa709123ea225dc22705fe12ec16b8f81020e266c01987a98e921d2c92a84050f130b143b2d263027512ee074822705fe2d9c1608f810f4e47d44cd443d8822030c21e84bb01ca397415a8f408977089c03f83e909761eb472e443d887a062c06181f70f121ea43b28e6f1d96062c771818f0a223a0a3d4c0f10316011403b80ed19ad1e26061843d07d21e243b987a91d3d14461ce85108f530aac7654773881e1dca3c4c0f103160114920443d818610f407287a91cba1e241548f408f1303940768f5505e61e247a081f701c2276c0d3821b11be078c19a91630a7a23b23d4c43d01da038420880c3197e3b843d4804f19d20b541979289015e137476e8e6f19ca3b8a674c0c3082232fc3d480ed1dc202dc070822705fe0b043d3922319d23b2a42ac0ad10aa0862674ccdb0e9a07dc3bd8e6f020e33b4178c2f12276086a3d4c1f7044e0bfc74f82d705821e9c9298277071a1ea4737877b1d951ea617f8e9f05ae0b043d4920b0f4e1e4c91180ed1dc2336c3a680b7020e00fc765824f06ea33a4676c19f02ea3a0a674c1f7016e0384109821b078a07343228649036e21542a38ce1878e03742004cbf818607dc07680e1008a32fc0f09163034202b44ed82150a62439265fc04501da038467082d505ae0cbc0578ce9055232fa674cf8120c61374832905f19cb15e42b38bb299c3104411382ff05821e9c91180b719c206740d38f9d1fca041c0ba4ce1808a03b4070807719af0ad424e90e4887b1044061843d19ad1eb616c87ac840308048ea4cd7844e0bfc25d8e5d05b20b043d392b72446494c3ae8277071a335c40a8e8319bb079c085817499af397456a8cd71cdd12ee1f484bb05523d0416c822700fe1eb225dc3e9044e103c03f877309760b647904cd78072025221ec0c3087a07dc07881e1042606840d18eca997b0bfc91382c0887b10440618cbd087a3b2a669c421091a11b221ece6f020e03c40fb805f05fe01fc1f4843d05aa0b5c74f804f015602bc0e68cd3033e08347418ee303ce335c77084dd1dba15e42b3840f1765335e8ed84ed09e217047724cd399b61d3407881f7044e017c17f807f04360bc442a87191dc2174c77281eb09e212c4918920b24a606dc13b8ccf878e471221ec107044e0bfc16087a7244610f40cf8e831997079c0ba443d844e0bfc16087a724a609dc1c68e310f5e0ce43f68cdb0e9a03c40fb82130436073421e8e9f05e244ec20d8ee10d1e3b9a21ec2270f4e1e4c3b892b700be01fc21e4cbd999632f265fc2d7197d332e16b82b5197d331e11491d315d1330e19280de997b030c65e8410997f0ab4828443d807e005c128813d0bca10f42fc4cbd844e01fc25d8cb987d2103a65ac3c708012e268fa806296eb10842354b73884211b25b3c223006a2d8e16086a300c52d7e01d8223012a2d3653082c0958f488c0ba477380fe0b5c11184ba8823030c208907707d23c9c3b980e505b201fc11187ad881e12ea208c41101861eb483b4425884e109436f42f185e22b1c4758331126d2b1e02782f1015e197c4c147ad871a07dc1ce877b1f8e3e2415a8ead01d206340198063239e2ba2208c41120ed1e7e84484dd211d1df634784f30a41106e19284088823106c75680e9018607dc2088f890ef7068c3b244118ef6067c2088fc68ef710447e38511a4d2046c1f38402882300cc08381e7031a0fee03183ad8e9248440ba40c381860fec1d69025213242ec1138309079a0e343be43cb839e1f421d6c0c307f60eb480c83cb1e621e7c852838d0ef63ad484f803101ca07a403e830100be2b1c3cc91c117f61d4419d806709da12043d690470822025c25f8511215a03fc2a285470ba242c427c869d21651eb601880e523821d4403391fd0f5a1e643a18bfb0602088416e82510fde0ce42208b4b8a2e1322563c301071a2b1a4c8c551087e15a2208c1cd039e10447c6477b8ef61ee607283010076088416e82770f322fec3dc80948f3f42941d28fd3071a0c040f4810b13221e7a56dd22302f51e7e13b85138f3a45840bd441182222b6a1d6c3fb044e0c041e580c3071a0eb478d82d905821e9c9298228875b089c18083ad058a0b041e682d91e910f2e1fd80c3071a1e7c28983fb0186104480c83cb1d692b1e13b8991844221261559046879703a41808849158e0c040748849071a0f2c4c84b3f8a9621542a3499183ea1d947c6830104ee47043a8876f13363e343b2c1e10ec9212685281e9071a0e947e991d1031606347c681e10eca26441b688338dfa0eba208c3fb0a26104406147eb8dfa0e9a208c22706020e343f58ed704521e648e08e310ea20b0416a92891f4610444cd47eb871a089c18082290f3247047188751058a0b041e682d51d2e4a247bd899b0326) (ReplayFast.packedGroup 6 0x43540858d2d087b0a8c82b43cb90a63c3a195c2d505da2d9c82b42af9a72030c19582af01fa0acc1e58e831a4e3b2a1e5cecb0a7e07dc1e581cd087a2b5229fc1e7062e07dc25181f701060c5c27680de89470c1c113807f00be48c419d9253256e340a1e5c1f7062e0c1c11381e7021612641e38401071a331a195c0c301fa030c19582af9d2e0abc816432b9a72030c1958307044e353429f8ed7079a0f2c25182c51cde3a0c3d387f9102914fe183876f0f6a0c1c11383cd08960b1408187a724a616843cb853e9a9b022c1838227039a353476b8ad5079a0b143d39223086a3a0c0fa8197042535366a68307044e0f3416287a724a6453c2d0c2af045a08a2195c5a11a72089c1958ed71cba112c25181071d0639bc0fa8d4f832e48d2195c5a11a720c1c113832b1e920f3422584a3058a040c78787a70a7e1fe692987968657168469c80c3055e0cac6a787f88657030c15785a11a720cac6a7c1e121aa089c22581071f39353615790d48b4316840e68d39060e089c03f805f0ff23b5c72e83cd03d2020c16287a71c62488c954843509da1d1c74147f99a720c1c113807f00be030c6a68f49079a07a416287a71c62488c954843509da3c3c0fa819d01be0f943fc4d4d860e089c93982d505821e9c911914f055e435421a8fe495a707a40f38fea8b43073469c832b81860c6406c8307044e01fc02f821915a617442d08ed71dce3b941e681e909f20caa2d0c0c30632036410c85d1229e35447a48f5b1eb23c3c27c85a095a7036410980c3063201fc5698d4f1aa23b5c6a68ee69aa30d049394ad3a1f63b841e6914f034e0e9411683e515a5353e03f8f491eb635361e681e909e60caa6a4c4bf012d1aa635786a90e31351e2ed85fc9a87038c01880629a77174410c40039a761d240318003000a112a69dc3cd061206ec92a8d3b00220b1269fc1f7062e338269dc3cd03d206da69cd0771a6b0ac40614ce1880e2d7e20489db86d20f9a1fdc20307f521260b1816b022a0e12178c5592321030e06182f121691f06305847e8f2f0e3411442f181860bc484f477b884a11b2208c50d1a0d0fee192914c85e3030c178902c875b4b54982851e8187030c1d6841107f641b23b7c2db16bd0fee84c90251e720ad475f80e300621dbc7c987971fb6079c1fd819121911dbe3b7819321911dbe0e781070062038c113830700c61d243a59255080a0b04162876585b61d923abc4c7012d10462088301075a030c3ab90191e36089c16c80e503ee0b043d392b723ea1d743b78e970062018c03387ef197a062c28b87c101fe40da3b7c2a913b63ff40e68b5e8eaf0eb406182f11e620ad475a877b0eae3f4c3cb876f1f191e26234846d0cc6139a3bdc2b51d6a00c407280630e962fec3bd8fd30f2e3e340e7809505ba21223bdc0310ec3018c3a6c74924223372208d00d082241a21d6c0c3056a1d343b0906d075a3afa1fdc10b07f50eb681290991a4e1dec7ed8f93031a00cc03e81e70f12042c1838227198e0e3467083ad00d133860fb8ded090234d40e6849919c22cfa69acd3900a234d259fc6ab167d34e607880ad09ba34d686484872181348627e8544967f03c459f46ab8d561a9438c478981e2020c86380eb060e017c03187491a421fa23b0c2b501861e248348eb50ec21dec7c64d2d875a47623bdc1f70ef534a61aa83d08ec340640838d271fa6079c0c687609a4f067c288478981e21e223d4c02b08d51e263c487a899d3122496a47898316349c11382ff056a0bc474b84bb0346067c7fe8f7b1f6e33a402780331336041416a87490e9602ac92a8405039a1e223d4cd27044e0bfc15a80c305e23a5c0fb82130ef607347bd851100663edc0c6810509761ea44cd4d2788224032690c4f11a42080c8654d2189da13cc06f83252199347e3f493329a37009c1384d17828e09540164d118ace04f2683c3250d11330e2768fa709e213cc7d58fad0406330a3d6c13d00d61cfa3bbc1e1087b068c10942f185e210f420880c30eee033c07f80e9044e0bfc68887ad21ca3d0416c8031058232f43d392b723ea1d7403385170fdd1eb668b80e9044e01fc1f487970f5a341a68bc1f7044e0bfc6848d171dfe064c7ab4d178e921d5407482d900621fbc04a8cbd00ce073c28b8fa69a2307dc07482ff1a121d2403192d500623d542448f569a13089c8fe92551a0709dc162838d19691dde178843d01d2104411382ff01861ddc681818b03463d045b1c2d900622d8a681c1f7044e1f046818f410f2e341e78781911ead340e11381f70f8212ec79082ab1e811dde178843d0822341c0c58d030316067c67482d91dfe1ddc7874ce9844e0bfc3f682c10c161e9c8fa8ce89a0f030c1788d068f8303a417f807f05b200c43e04d0783ee078c1094d03844e0bfc7a08f9d05b2266c35182c099db0eb496a4499836e126416242f1887a104406181f701e20bc40c58ced246a3e740c990e699fb45541384ced831603c40fb821303c21444667cccf031a064c7f94ce5a3ea019a667cf6b03223ea2178c1f701d2089c17f82f119ca013c6678ced2512078416a82c10f4e47d496a8cf381e2018470390e710aa12248724ced85e2333c672804f097603c4676477d81d212243be4ced844e0bfc7ce8107133600cc3a4874b24aa101416082c505aa02ac0e68764999f)) (q (ReplayFast.packedGroup 6 0xc7419082fd03ee106c0d3818b078e0f6c3b98def016e03b40748e851cf639d473c87f90d46041c113849890cf07dc20d840107b2219a3b9c3db07b20f1c36886dd033e161428481a3034e062c0fb83e910ce0bf41908def1be600bc3b98fd91cf617040d9cfd70b8617447ea84890d1e13cc0d98dfa8ee71b7436885851be6062c35187729be7142436486d70b8208342e980ab224602b23b9c6d10dba1614284802f009e37cc3d391f50b8217446fd87731ced37ee4cd80651f9212247e54df3858a371c1138fbc8d471b4436e85850a12062c36486d722d6170410685d30ba21c642ba8df3015a02c40178051009e0b546fd8e831f7e3f1c11186a29bf701fc6fd4df380fe1384333865f015600bc0278df31bf719447448fcd1f763fbc02d899b044e041c20b8df78e6e1d2a6f9cff71fe63efc7f88fed05ae1a3c2b38a1c9bdf39547888f0b1e12266c113874924aa0b14328916b1e1d219e0fb83e916ce037c7888f0b01123c3c328840f10cd37b60fb838d1bd7033c2044de780720bfc16c8de705861e9c95b91f50eba018c04a81cf1ce9379e16c916b1bce3a243288e829bcf00e4031874b17f61fbc04a84c3039e3eda6f2cf6f1ec63db4731848905fe0b6401880650e9249546e692491ebe089c1488f609bc33bd47838eef1e0201fc17f81e70216377e2798dd69bbb19448b58f1a9bb337349248e8b044e0a447464dd780ba476a351c99b0d4649226eac68f0efa0ce425f84c305b245b480c4dd1a082407434782d906712b1e08281cf0f0f079c5638787036d373e02b802c9b9b088c16d92489b9717c437d86de9b8f0bfc11182d70581371626182dd013248a419c433d8d1e0cf2442c503110937060fe83dd063a10026dec6f7076a1c2a6ddc6571b730fa46dac2b907c136be35987229b570af433790aa9b530da41f04da58bb617ea6cfc3bf070d366e0a783869b0f09741c2416b8226070a0b2c16b00360592458c66f0e49224e18e84088a9303d42a44885885211fa238cd870aae11c4449888508be22c26cbc72b0e31365637a870a9b2301ec03f887784960b8a238c8770866020403d84cc88cf119c00f84709b1b03d40574d8b86a60dda6c3c8851127020403e8cc71125361636d86089b0716c42e44d7d86c60f9a1eac3ed07a934ee03d807f1a7535ee1b183889aef1bf41d44d758b121c026b8c72f0e3135be1a983f1072d35b62ac85749ad7117c3044d698dfa060c1d446598cde19626b3c4330ae5359637e81830b0935862d885aa9abb01f40408cc6872b1b8c1ca4d598d6617e26abc15b0aed354e2f785ed00591c761a1871c9aa3083c10380de9a9b05741c44d3f82a215d269dc33105c134e609b81d69a6b1b9438c43d786aa0f5a460c233059922c64608d2d1161349e040807b1a4d34b6040807f1a05349e28c84ca9a1301f403d81d49a07177432d4cf382ba15d2663c5510b5932f604084f70fd12d9e04193268c4312242438621211e422407a8b6380a202b2569d325235e4d62429c18b00ca12247dc47f981fe34ea3dac0eb01c603a479d479f81ca131401e80c68f2f011405647778cce13a23b7c0d1019e1a1a1c8c307044e266c3a491fd24aa08a4162839107260f4a311c0e9060e089c5b146218912121c3cf45a1822607cc0ed81c2887b0b5c1118cbc886b07d410d43cb806a019a177c6210c461b7a176c5f50dbd0a8e1518fbe845b0c5c1a741ad885a030e21586de817301fc18491ec8007030c00182b1213d000e06183cb000610f407180c301720ac47a040b9800610f405c80e11a72030c0d6822d062e01340fb928903c214fc68482ed20a21d2401a8cf300d108b60d68003087a03ac0308d390172030c113928903c20b5417782c10f4e488c9298229071a205421a85a1045a43522d0c1a3042e32fc89d4435a1f610d47f841ad800610f406181ad01d60ac4872831703ee020c3294499839a12620d6c003087a03ac05a80b901c234e406181ad05623e74083803321aa089c02f83cd058a1e9c8fa92530e7601a446384150902182c225c4fd08fd06b611390fb1f4e0f3408382c508961e9c0e69223086a3fc40d690e48aaf15642b9453f83ee1dda21ec0c305660ac47654003800634d484f43cf86c20e12001c0c31a7e000c06183cb856240b2195c031090a131c157c06503774a6c04b41b38ea61f5c29241ad83ea067c1094003855e34e4183822700fe017c06183cb02da000c0f481bb1e9200c403187490e9647f492a8bfb080a08a416282c1071a06b40d982db102a025c39990571f4612fc20a813d0ac610e487980570c0e11ba0ddc1e9060e089c19592891f4600cc1e780628007030c69c82af07960c1c113807f00be000c21e82c5079a3d2401880630e921d2c8fe8bfb080a08a4463838d037620547d141bb837614fa21ec30700fe017c3d38e3123ea494c954806325aa231c27680370062120430591311ea1000e0618d39055e0f2c00190d5000605b421e8307044e47641e7c74923fa495411488c7058a1bcc1e7839680070c1c113807f00be0f3400182c5039a1e9c718885323ea494c95491d900c64b5446384ed006e1204305913120bd14fe08381cf0e6606e404b813d0bca155c21c841e87970c1c113853f1fd60f3400182c5039a1e9c8fa91d900c63efc01883ca8a7f0c1c56991d10726) (q (ReplayFast.packedGroup 6 0x68c058916b034e062c01880e30932188421b862310a60a8c261899b00c50a8e0188fdb1ed63fcc0e784890fe60b6c151499b8ea61f5c3a58bfb01c600c404b81cd039e08647b78f710b861224279851e90a7038c0188fd71ec63f4c24481cf09860aba311c0e300620e3420d916b0c463f5c7ec8fd3091213cc34784c300ca4c1429046238a1e038c1c6835107d2214c190862290a70b6417f80e30062214c3518f6090a7038c01881cf0ec237ea311c50f1c46106c20083c71bce379221bc38d1bda02c424c81f70dba1b440cf85850812038c01881f70a121ed48b5819f0346062c1a883e905fa0c8418b84371f861a8c7e744378316188c3fc84371ed63f4c3b98fc68f833f647b887731f99188e7b68fd50ee63f2221bc0e30062062c0e6843717121d6221bc0e30062142404b8095098a0b647e88fd5091610da310c6d10dba067c0fb85850a121ed4711916b031618840cf81f71c463ee420d8fbb22d63edc071803110a6130c3a98e030fae0c5c3be8fb4893302c4071803103ee1b4436e819f0b0a14246f687b5071a388c20d818b0932188c3e084c309de380c17e831700c61d2c3a8875317f61d143eb8097039a08642e1851f0912374481447c18932038c01881f7083614243da8e2322d640f481c848900ca1d443a987450fae102480c830b01c60c5c6ea90248c470e340c586dd0da2067c2c28ded016212640fb85090f6a388c8b586218c42188a3b0d29b0129188e0fb841b0ff240dc80d903f081219441908317201e188c81346218116068c0f144998062038c3b0443781c600c43fc85d10a8a07346a440b183ee1b4436e819f0b0a14246f687b5071a388c20d81a3034e062c24c80b100fa079c08581750ef238c48fb843716ce0bf466b8d110c42377c3e0899b01d2375c27b84a71f22371c7048f84933707dc2848b67062e44bc7ca47c1831607dc2848b6705fa377c18b817522c21d3c3c087df0efe47043bc8405006637744cd912f0f82433c66190c29bbf03ac2778dd68f83062c21081f70a122d9c18b82fd0f6a384c84d8069118e12043e04ddd806607dc2848b67062e0c8417e818b02ea488c02e841b1bba41c427b923101d6384c8374ddd82ea45843a784ba998700cc2b38487027a166c0e685c30431188668886d10dba067c1c681f70b0a14246f687b5016212640d181a71c4610dc20181f70a1245ac5b3831706420bf4041818b0216079c0ba91610e9e01f41e387871c1237cc89781cd005e37740748dd71986266c31090909bbb412c86380eb23b11886074899b0c420192688c38d03ee1b74368819f0b0a14246f687b5016212640f3810b031605d43bc91f719ae45ac0d181a71c4610dc5b3831706420bf471892231a223afc75a8ead044e100c1e392491c120b5c74f4cd799ae06f2688c1f70a122d9c18b832105fa079c03e805d0f6a0e3420d81a71a223a9c7598ec5044e194466b82c49a2307dc2848b6705fa1ed420d81a71a2248c4076912f1d6e3ba43288dc705563a82688c1f70a121ed420d84f7094e3aec6e38e091d491f6e0208d108f6b021c18e80de886f062c08581e700fa10dc0e68cd70f0d12ee0748062886f05d48b0874f03ee106c3fc840905fa0c8418b84371dee3cf479d8e5b006603ac2448064886f05d48b0874f086e398472f80ed1bbd10de3da8de10066266c0328f2b09123ca2058c4990dba1b440cf85851bda068c0d3829f238a0f641c681f71c46106c0c580b11bba0c5c70f40b187b20f1c0fb8e23083614240c58b6705fa0c5c7048df3005e01443d680b100ba39947478e9b1d1a3a54745810500fe089c2b382d724921e9c3b887930fb61cec09e8251039a10dc10c85c30b3502c62848b6705fa062c074916b0b82170c10685d10976018c3a4874f0ea649543df87d71c2e089c92482d505ae02c47ff9003200212fc3be4e179eea407480b84870ace166a25dd005202640347fd865109751eb602e90151d22401c7bb9029204601fc1138105090e01a43a48733082e45ac812464f80ba399474b8e8f1d363a3474a81050102089c0208567082e1eb21c8c0e900ba0e447bc8f7d1efe3dd47bd8f73006e121c20b807f044e01943a48cbd02e21cca1c8c0e9020a00cc70b899b0e9610141c89017027a159c80e439181d2041470b899b0e9200cc02e807f044e0e443278733207a105c81a4e178066404480584870ace385c032464f80fe00cc082805d0c9e194480690391336089c3a4874b0e66101409e85670aca107a6eecf151e2e3bbc72b8f1f1e2637741c84e2387b6100a70fc38d1c0707dc2044499871a07dc36e86d1033e161428481a30932219c7018f0d1c3b0c5c2044e038da21b740cf85850a12069c0fb8b67062e39f470180eb1c263f7270bd2830279384e0fb85d10b81382602781f71be5380e0cf81a70da21b740fb85850a122d9c18b8e7d00660c747e783211f860bf40c5835107d21a8a433c1f71eca3bb418b8b6689330e3436e86d1033e16146f685090346069c0c5886701aa0bf4190831d09323d847b18e6301d20e3436886c906a21b5c36e83e90d4600bc01a80371ebe3da48aa8421005a0dc420146a38d46018a24cc38d1bda12642014dff823e466a6f7c42100a21384057866508dd1dce4cd86a38e9247f446386f3072d12660d1819f0dba1b442c2850910ce) (ReplayFast.packedGroup 6 0x201c400883b03620fb413c902a900f0fdc0b68b890dda0d6c4034cbd86b606c49454b8986b606c41e94b4d8a96139a403c807072f0fac1cb4b338b6216a256ac03100ca4a6c3f74ac78dce1c62411c083010a20540f14803902a208c4018847810602140f148378a1e1a62411cac710462b5442d48239666208c41b835302da1bb442383969667008406983bd0311211e42383f1106d2b5601080d307860622563c847106e034c06a84010106021440a83f120563cfc0e78f9894c30144057499b830615642b985850a121e2a433c677233d214e15e83d08f9f1c4c38787c1847e090436f47ad8dbe09041f3478d80fe0bfc19d478b884235fa3c3c30d03e248c23b9c221049d1d960a9838a8e6706440bc46a381fa07dc06f469581fa07e406f464f809201da311c4430bfd14fe2ac8cf28a2317742fe44378f6a037c04283e68137130c2608efc8007000c1e2809b03ee084c20182ab0712076c44983e685870cc420641a786621a5204dc3630805000e0fb821304360fa437a872d08061c2c161809b0dba000c1b183db06e2144415886490c6a161444285af0a12106c23f801f084215cc0b381e3011614fc0d384370e4e1bbc59941a787b60ad40d38e9b1cea063c732453fa302244204dc2c308061c340fb821307ce070420480dd013510de6678437031a064c7fc86511fad10de21b81911ec619447b844379f1e19447d7430b9e060644776409b8dea086c396870b04f20c2c2eb857b01350c2e10d86f50ba212442c2855f0c6a11fa161c1f7112506ce07f80f11e01026e37a86e10dbe10b4324915e800707dc1c683e90dba0d44368800308060f1c1ec836307b60dc41e282790586026c18584ab0426086c0e685850a12106c2e8916b05560a7c3248635081211fc17e801f082a10842b9816703c6022c29f81b3021602743c384370f1606447c78f8b1f064adc113862185ae49220d9c0e90ba206cc7b68f631ee23d7c7b5868f087b194421e41b380fa041c0d98ccf03263f5c7fc8fc10ca21f3a0d9c03301d2174402d8dfb0f8206cc3a487730e66088c7de453f87d214fc07586211f9e219c7e18fdf0066064c351462182161e1c21b81911f2d14fe7ee84371f2912ae0fb8dea894300c426180968933168c2554437820e06343c3439180a6059a185c09b071a1b74368800308060d8c1e2837104f20b0c1ed83d9056a0d440fb83e90b0a142420d829f0c9218d48b5840908fe033c17e801f0842084c2b981cd02ce0c2c7dc8f5d1f663ed47d881930ee50c2e1858f7d1eee06441c8430b831a00cc1c887ac81370e3436e800308060d8c1e2837104f20b0c1ed83d9056a1b2436b81f70136069c72b8e7501e214fc109821b1cca073439687190aea3a6c6f7818f053e45ac32742c383ee3872151c0cf0435069e03e82b50da21b740fb83c707b20d8c1b881a70436085c07080ff01e2073472a8e5b1cb2397c02e81e7013a0bfc90584b109e6106c73041a7878a06ac0fb85850a12106c2e882ab0c9218d48b5840908fe033c17e801f082a10841098573039a059c0f181a7086e042c3c3809d06161e2c25f92b7015e0a8c16a818f1cce39cc7378651058510de73d8e851d023a1c7448e831cc6159c241865117e10c2e0858787013a1e2c3c692b704560a8c0c78e671ce639bc73884f30583194425642a39dd63a8c75c8ee30ca2371a0d3ce7d1d8639a4085818f0f0d026e00186d10d921b5c36e838d0116026c0d581a708060f641b18511078a1cb42c285090ba20ac415586490c7e191431a916b0e320bcc23f8669084213920d3c38d000602c60fb8deb043502760f3810b036d026e15a81f70136027410d82170196033c07080ff01fa073420083c707b20f6c1b8836f1d1e3a6474884c3098e0b6417f8e971d2a376421192b7005a1d740178094813b0ad404e409b813a07dc10d8217019e038407e81cd08020f1c1ec83db1d1e3a4416c82ff013629846ec409d8da21b740fb840307b20f6c74785110b0a106c2e882b105563a748b58e991d223a2c1858e9701ce1a3c048c03b1b89000e36886dd03ee0e340d381a3033e16142848ded0836388c3da80b122d60a8c0018e971cca3a3c74e8039061619440488e0306420c5c7468e91044e039416c8b4d0131024628484bf0986131474c84a11d29000e0c581a70346067c36e86d10b0a37b41c681f70836388c05885090f6a45ac151843703ce042c0ba87791c6247dc66b8003000a00e47338e731cde0c2c328862101220b02001c1e7021605d43bc8bfb011607dc28487b5071a106c24c86231cde3ad456a8ac7013a0f1c15e84010642000a311c1e7021605d43bc840517f60e343108ac7039e0f1c04b809d0802039418b87651d6518860f3810b02ea1de49b48e3100f6399c739830b0ca213dc2568dd7002a03941628e69078e0c5c200449983ee14243da84bf093239bc26184c51ce239b4250c5d10916151224cc10b03ce01ec56381cf078e100417e8321062e12647598eb501ca12846eb449982ea1de45fd8e3100f6126404a8dd705b2128475f4499811e039475f8ea7094a089c160443783ee14243da8e831cc63a2473d8e750072073c004912f1d09002627b86510616039c26180970eaa49543e484ad095e002400a8cbd036a0b12151c6d10dba067c1c681f70b0a106c2848ded0f6a)))) (q (q (ReplayFast.packedGroup 6 0xb4c7ffc02b26b13ff62c4858d18093fee0fd811903893fe61f88a549fef03fc2a54ff58a0e1a1a7f9c3e90e493fc673193589fdf15442b64feb9fd631aa7f6c3ff07513fae3388c64982b19bc33b8c149fcb19bc33b8c669fbf00b41b88fdd8ac21b7a7edd11d18d93f6664e85b119153f5e2d88e849fab16c48bd4fd381da347a6cbc6e11b2d2cce2a88b329fa307cc0e24fcf80a60bea7e6c0d904353f2e1f68b849f9308cc3044fc79ed630627e1c4631f8309b43044fbf8d760de27dec9bb026e31ba7ddc5370bad3ee6338919e9f6f118c2754fb5848a0df27d9d11d19393ec609b83789f5f04dc1be4fad8b0e16246084fab8b0e162460d4fa9a23a2b027d2c4430a213e8e11c831b05a50d1e1a382fa9f3b15ac7ccc6bd06f13e5e18f86869f2b07cc06f4f938b0e16245414e7781d639da68bc2631a2d02e60f480b88c231bbc3084f91888238f219ec0ed06791e1e02f87869f1703f421a40998076026275dc05f1d7538fe3378e3e9ccf07ac7334e5b8dca396a3b9c0350ee51d5e07387568d470c5c351432b81ce0caa3f9c0310fe507fe0ff81c48837080c20d47f983f21fe23f7c0e30fdd018603091529f0b01f4040922c83931c340e4802923c6036c9ac81fd01193e061b183e09b8b1cb46ca48b3829e392a43ac70d1b8920ae0278270903718cc92544cb9056132c40d8875097e22cc7c2882b09963e2c40d45ad8d7216b2459cf81103701ec03f88c91036197443b88b29f1f01f403f83d69f1b1c542eb4f8b810201fc31984711f13178c32d4f858cd2020403f865b0bc618b42384f818cca19846c8cd2d116d206e46486611035132e265882d0b5e01f404085ab112d132e415882d1b2222a443a8715010201ec2658f7f8a1e175a6c8cd2710e921f603e80810a9e16b44474875810201fc43a865d0cc621e643c865910f921d66c888750cbe22dc41688b29b2336447c086671efd3e0e1b483a69f0334b440d482f8e2a20ba7bfcd2d10f120be2b986cf0e1520b6040807f0cb120ae7bf882f0cba20b4696882a9eff20b47bf84711a5a18b44154f7f905a02047144f7d8222006c0148d6d08d93dee0d6844a9ef346840314f778dba0eaa7bac36307c53dce18f86849ee3080c2e04e61844e39827b7c4450a213db609b88f50b1a240246bc8d911ae163446e4f6b8ce219bc6094f6998d21114620476180621d827b2d1d302f11e5e110830d04ed03be07787969ec7011c088819902c53d865168445142905ae0ff816a9ebf039c27980c69ebb1b7c2128f578be600b27a8c6e90e013cfe30c8e6e9e7716f46a847e584721f923b0c0e30ec2018a79cc12123353cae3e082d29a9f07d40788d4e9e5304649344e9d8e5e3a7225dc03309751a0e00f84231cc60d8473c423184620a32340c68101ba1a0a790c7430f313c5e02880aa9e2701f408581e723d53c46025849a9e1b1bac3814f0b86a61afa3c9c7590f260942784c6f90c953bae0928d6c9dd3492495b878c9dcf0e346e04ee58aa215a2771cd710a8d3b8608281749dbb0b7411083011dba1d643c992530ee609dc1ba838d07893b7616e80949daf0aac1c44ec58662104a75fc1ed1d293aee03f82270e6d3ae60ee81c49d6f1b642bb409985ba02623f3d31d0fce16ea75ac22104ed3ace15e91128c2319c43084ead8ce23a9e1f8919e9d4b49ac1174ea3844e1fda750c24b06f9231e18388c693371bf44cd4e9f871a10223d7c7430f5d3a7633087189d3716343834e998d6e0de274bc62d08d93a56186932c9d2318cc2a54e8f8062483a746c6e90e453a2e33380a909d53a061108e809d13199438c4275a3b21d2413a87e88f631ec419c47918f221122743c6ef0ce21c8a289c51304f93a161f8917a9d0719941358d859b0a0e12740c3010fed39f61b483e29cf70884187810e9cf315cc0b34e778a3e339667287d49ceb011407780769ce744642bb4e71a2ae11fa737c50b08fd39b606880cf0d1539a621184b69ccf168c0de47cb83ce1f2a732c0f103ba02aa731c55f08621b7a730c30704f905ee0f6817a9cbf02a433384e69cbb1c3438c4e5b8ab21bf436f4e598dee395e1dc870a9cab110c728c5dd0bf1393e37e85849c970ecc8c14e47888217e2721c1f70f6938fe71a86b90ca938f62ed85f89c7719bc8df4e3786ce052c1c44e358b62169a714c66d0bc61952712c66701520bda711c3f1081d387e83390770ca241fa70bc083010e199413582f89c2709741c54e0984960b7a701c6f30bc61afa6fdc35b07ee214a6f9c4450bfd37be28b86909bdb146c3484deb87ee36aa6f3c4450bf1379632e87189bc316243834ddf82660de26e8c65f1ba137661a98dd89bbb0d4c1bc4dd9825a0de26eac24b24c5374604480830a6e139a6e2c0d501a60224205808c9aff129432a4d498b1634462a8856a908704940f1483b894a196a411c5510b1604cc2b54803848a498a1cbc83b072e208c401802101a60624421819f1a2220441ad83d30362228a688c0d301963442421c02101a606240658843033e34466ca872d043120ee41d880299e70f0c6ca4cd78cc20bda41dc3f707da20ea667c5eb0dbd330e376870290bf0af432b483d86b6214a403c5dd0bf5200612e82f8880315442d89128872f1004401883d0dda0d6c0b6839710bd100606980211046200c06a80850802) (q (ReplayFast.packedGroup 6 0x2f9c8938c1ca547078c07880ae90670da40d583dd166630bc5ff8515128225b40c18832a4eb0da438683e707c206ac1f48b33185e2ffc93a843f0b0e333c2a7856890d730dc6048c79193a129421f91490c4e21aa950cc5118b64a7e636887b18494a762a8911ea5333f24166801d005611a294ac4a50b59333e3718ccea5271c1c2c98bdd17d221ec5f8528b88a6182293dd27b12e94a1e2c4858d0b22250a942c6ed0dd62c3a7dbc663014a3eda941c663003e02942318898a4ff322c5ff8c8d0cde37b293dc58b0b1e302293ccb290b0e2bea93acc8b10ce321a915c5ef0bda48aa938c8152269499e9338baca4df059c91c526d98f2154462d526b8ada316a7c9cf9315062ac42c38a9a9f2749ac7c9859314f149ae53d858d1521499e2c98b90a4cb2c2c2c68af2a4c3463c92fc63b0e6125d64ba894d0b0e25925a6c0830112032c06b8b4ca4bb021491b525ba07a0f8292cc2430596037a92bc08501a603542049236a4a3021401191aea30f03fc8c3524fa2d6072a925c54b09c520a6414922aa48f1c145274a4b8e0a292a91fc5e30cda195a91ec66f0de21c8a91dc1ab0fe148e68068f50a46f0f8c1f28087207948ce06580d3043548ae81e9223805a485e0e091ae90d721ac63c503d86de0dc40164f5183c603c410d4b4b99620cc45204899a07a13a2448ca2f05862f1a43dc4a5179121be2cc8f5090d7327c61b8c09094a2d2a380c4a51c7d15362ab845b08be1534380887b11222264437845b242e2ffc4359222a42f165490b91770ff6488a437c86f08b6173428c851517f921be22f8c2f10de488a44cc5b117921294915845f10fe488c62348918e1a224444c8c2f17fe14544a09217a2ee25b24a0c5950b9922662d88bc907f212946208ba9242e3a14583487b8e02155c22d845f0a9a250443d8c8b1132488a43dc45b0b6221ec91985caa46b3e642d452338a32145460c487b88be21ec9118c4492831c344488c451916306c2d885150b951c062ab845b08be153438092330e0e165c2c99177128136ee2f186771b76467a919cbc9094a1c1c2cb859322ee24f2380c6e90e0248be2cb859322ee2522916c63f191948ae33787230e521acc913c6b507d2195c2d490b1857242c290ec4a520d12c9e1a88376912319746cb454d8a9a22442ab911d244631e2439c68121d915362ab845f243a44742a68b27224e30dc439922388ca116c22a86e30e1a15646b6814924461bd4016836f0dbd488e2f785eb1ce12c9e22f8b26a24f19bc25291272412195415c83e90d720f94910c1ab223d487e3378690986b129432c82b907c20fa49044b27986a1294593521d8a9a326c517855708be116c6198c050a2e44545e352198ce21a422a6c54d243136d61b48db4a4331c3432e8d97242b447463c454da2d6153490a870d0cba365c90c84a52437447461b52198e1a19746cb911d0c4e452290bc5eb23014856386865d1b2e3eca2a6c6e30e1a1aac2a6518f8dc6198c72e4e35a23a316a64bc2d70d252f262d88d611c6a06ac35c86b50cb61c9c15c918e964f2f248348c970bd646047118b26a41b1aec1bb52098cde19543598724a40b0dec17188438116210a901c3e91cf948061f4840ca3ff146434c51fb8ce247b619886929ebb1c34016836f1eb947a616e837ca3cb108c25a51e3944e31f48388b1ca3c3013405551df8496362c59251db8b621c9a8e7c24b1dd60df28e6c6611cb9472e52091c9a0e22ce28e3c6f91eb946063869180a2a7092c8a951c5849614428e1cb2107e22f0a8dec9f11fae275a8ddcb2120e228aa8dcc6fb0be61b7a8dbc7e507c146ce052846109d546be1f383e3235b0c7416651ab8d7a38d28d4d1a507c9469e22f8556a34b0ae432d518f87d20f928acc5dd0ab245628c0c3691cb5454e1bd91530bf9359e2ee824b1ace17f28b8c4411ca145be02a846aa2cf04946ee51599ace17e28a9c433024a15da8a7c36907fa0f828a6c245100d45268348c98a287015c0298576a26f0fc42064fc99f920b32897c40907c144ae3198c68a23711142218be49f9317bc7e450fb8b0e110c2b450d580ae11b21fcc67707f1432e21f90c98b0e3b92832c28920c9431e1a883e0a18314cc74550b5888a15a2858c1ab07c92d7e0e28b5f07c942be09b90ad888a411284fd11d1355426e84189e6a1331bec1d54ccf8dfa333a849c0d90425402e04f900b03c542461258faea11f0c7c1f050898cee2af2841c24b100d0afe1a982bea0e3092c6c5506f888a340c26682db1edd282e3178a0aa0db1be466750698bc619dc32a4df3849637ca832c6fb1f05418e1258f6ea0bf024c0ec50578bba379a218c4310be941463978e5ca09713ec25b5047826e41167cc856c9e3f1c341b48dca9e3b098417a4b5f838a2d7a78ccf191e3e1c8478e504189f6152a81fc089223215cc2ba8423029200b281ed35909f613aa81dc0db081140e612285fe9aaf11846ab5037a23a325281ac45f0ae540ce013802905a603749ac500181b2036c800502b863a07f420343d783560f5a814c029003e059a813c6b30cb5409633b8c7aa047116474545358a6a037a80cc6e10e5a1c6280bc55f005940561948412a0271bc41f88724a023081406f500f88663942806c1f707c5402e1058166a00f1cbc7dd5005a23a2e2a801c137051d16b62d6865aa003) (ReplayFast.packedGroup 6 0x420c4f745358e1a4ac40db881d0b6214d44c185c90b16165463582f1183114d638692b1036e20744bf89bd246616c444485350c9a23b229ac5630bba16c45e490b10ca22ccc74281ab0a6a0d441b4920514ad22262d8870d256222244768a1d05e217242ca8a00911316c437a870d256212fc3708bc90102129c1fc88890ab2155c6b6814902b610cc22885111eba092c55d488992c6222420783f307ea17242e584130b2a0cbc68f49bd927229cc5eb89ef04961444219855710462ed24bfc70d256245e41e081b7103a16c44bf89830c9a31aa4bfc70d256245e41e08363036e20742d8897f1d0a0fe44de8b3303561fc491c8783024a0ed46a48912937b18d4633497f8e1a4ac48bc81b7103a16c45da8363077e45f491d8384903b28a464485e121062a922f0c89d0dea1b843868363077e0e141c381ad1a2d06de0db89bd0bc216c495192ab103a3a1474389d306d225fc50d8b330356489c29a497fa2ee25fa955cb930bc14a8e76281b6a44f1bd41b483bb23121f941f3497f8dea1b8417885590aae35b40a4815b08a23d744bf92a318252e4e2d885dd0cde1ca491387228bc32e4c2f0509b8b162fa60998f9c972726f40db88a11546092c6c5910f163a27b615c836907c227ae1f482c2937b06dc1e091790fa216c476289bd13d6193447549eb836e45e43e88ec5255626f650d866f1bda19244fa48df848a0e123e8cec50bc3289c3378ded0c9227da1bdcc4d0cde37b43248be8836f023c0db83c122ee237c1bd864913d50dee2d883c1039a426c9558a7104962ccc0d585fb0d661aec2f0872706f61f4490248df93d22efc8418a68836f06dc5c988df13d227b44de92c31046279a961c66f05e237b44f24b93836e023c5c9909b258629c44118936a587023c0db8b9321364aae2ee866f216316c43948b330cae0fa4858509ba13629c48e78bb2a13719bc84d82f11bda420c5324b93977e24bc534866f04962e4c5d5813306f92e4e1788ded172506de8bc92a70b624afc0db89370b164aac3248b98836f45e495385b1257e19bc0db8728a57f2ecc3378ded257b19245c852a7977e19bc6f6864917250b9624f833105ca022c88785110ca210cc95381a69daf091476b52b9886617f295ac66f254148161259204a563197c6cb47ad8e1a1eb48d749fb87761c2a0a6c14d014a078a473c9fb2546239a4a0c94112cd27ae4f689eb13cd4abe12592ad86ee1aec2fd4d9f86c605746cf52ab8a36171a953c50f09c94a962c3858b125527ae4f28e5513d54a8e28d8940a543177432b4b0193d2420c5dd4535960246ba293c5270a694a7e1258376a29319143344a7f95ee27fc8388a7ea193452488d90c9173145268a48b8f2533161c930c4431dc948ae0998ddca293432c252906f13c9426e5d7909b14cd3ff62228ee49f570d8c3f88ed7877e1e0a74dc7850b09366e026816698932f5c28c8ba497ef16545fa49919dae0e1a432c3bd1b35023e320808e8c9b162c2e4454d8a0a4c92200c1ab166506de0db8b32811f18fc930808e836f06ac1f48f7482572f24772849f0866138a047c63f011e0d8c2a68401036e315c6248c21186a31646dd812a836f100431f864d036e32746198c051ffa2642326cbf71d3631e20dbc4010a9a18fc04783630c9a06dc74d8c36836f3a6c2528c35036e4522326cbdf2532197432681ab253910062a6863f011e10049518fab17e221946364faba5423eac252886518493eae71f906910ca31a43138c6e880318fc2008fab24561c1c645522b9f561c1c60d90cb1889100631f808f08020d8c93a929f0b0e48ac3838c2ea457161c21f870724a21b8c386922b0ad2153c6dd86df0df2321a200c63f0b6210042c385c8880310046f08be6a54731445f48c1f0b261c1493588b316114a8643d8bdca53f37845ff5299980a2f7c61a8c06a52719bc0d3527f86c64944016527582b209bc1c4526f82ce4a8a936c05103c549ae5f48959248f14544a051278cde404a449c3e711260f8a601c66d23d92c0600e802724dd292e16d84cc915f308462c9127189122b618983e091430cc4337869290d714642e546978662146433786969067141425b464d87ce0f8c18e92988b4b146488a455590f62a122a9c519243d13261b486fd07ce1f94123c3b7231106de3138c9e811f190404741399b1600fc1a98f0b0bd244a435f911f03d6179c08381b68257189c62a408fa4c2023c2a68f9302562a345418a9b13222a9a095c08f24c215344198f930256491c52589910e0a2922095c08f0a9a20cc7c987051499023e41992610a9a49d40958de10b4a2ffc5908c8b113e22845158c2f0b0e10fc28a83530ad215bc26785c709921ae42a985550272023c27a85b506ee091c16d873b0cae19ec91845a5966616948658401183516966228b0717921bc42d883530b4a1934391412b8a9a49d40e683c716022ca461b8c09115e22b49368c79193a21ac1a9843f0de244a435f84a5099a49ac0f585e90bce00e409581b7836e482c39f4b01960216347fe8bdf17ee12948939069180e189c6014b018e0a2c045798991162d49d671a927517d221946285275a5264a7a419d261223a20ca7e4c133129921ae61b926d18f2447c64e48338a9a4a841b4886b24ea1f9441991af003a00ac16584691f92197493f8551254604942b58fab0b0e))) (q (ReplayFast.packedGroup 6 0xb942d887270d6e481423e908885cb11f464342e387c607dc44942478dfa091a0e5d083151904ae09c812b193a28c41b188b7179631e41e08e2316520b8c12287f10a2206ac2198443198e302424f82e5193e197c0e548898cbe13aa2d9c66f112114d62af85f122b504ae45b812b116604e42d98c8b0a6a26122d9c36324a204e43868dbb11122ccc0d585b291131b9c64383b1070a0e1c68b85b58abe372a2d9c7f105c70ec43c1412b827204ac8de8a2a825704e445b83630dce1c341718b39164217742f090b117262c1c33b8b3b1666197c59a81ab0fe20e243558631029e49ec09542e385c62f641f8888885c707344768f751f0206ac15c86f112820fc4681872711ce2ccc04085b50b66091444f901305c60b7c2888f6f0cf624da4a0cb33178524de072803d249923b61f4914d11cf0d8c1c48125029e103c49d8d491785237e37e881c916f04e462d88b71536287c8418c6c916f31b41b18c51172631bc6dd912a916b472456048afa3762a9a3aac7c90ea912a622284a8914f0d8c1f388a585724a82448c8070d260b5c9504889881e2f62435c22705fe3ba2432c865121120fe432892c8d2f2c24382859710ca2562321c3b1103916963828a508aab1444253c56706f90f0664e8c791462178461b41b78cbe397209cc3c1036e023c09c8369178a32442538dbb0c5e323a09cc3c1036e023c591813918a6367c55483531dd60de209cc3c1036e023c2aa8c31145a2f1464888a7114a07341e38c71094a44dc2a8929d03563eac55483531b160de416b9027027115560db808f07822f146488a2d0e1a4ac44508c92894f06dc04783c1192628b44f586f7077220721e0c1b7078228bc2538aad049615546198d8b164a37cc62b8557230210cc2ec85fc8aab06dc1e08bc7145e129c556870d2562326c1258d8b164a27b488744a7878206dc1b18bc7094e30cc63a855522f2315a2aac551088a15b409283871c460ed459244a7878206dc38692b119361bd42538b25076a20741f48890894f2f1c1f8889087830f0425381b7011e45642aa85a50c8617848418a868c872a748318c268b4b308454888af0496190c288844117d515565048f611ca10f0625381b7078245e42d28a211412239450a8ffd0b1e15522d2c3630b4a0ed48a683848b4b169434b86490bc225445ef84430b1e3b9234bc5a5175a308458588af094a0fc43218d03081a2fac16b883e8b4b2ee47118b16894f06dc25385a522b22852253c4a7036e1c349588697094e06dc450908314d5218e31a8c72903b0da48db8f828d2f420c55745a59caa155632489f8894f3b5c40343f9804e485a197c1db070d0aee0298d1a836f023c0db82bb065e129c1fc887b146616943228ca687f316c461d8e8507f22c0c61c83690fa20ae42aa866f0c5e30f22aacdaf0cad129e37a8a2318fa30a434b8c7f0e56190c5fc8515128218bc3858c7b0776219c1f88b18865f2f3c5d1887b17750aee0db82bb065e129c40e855510f619142d88e850dea2cdc1b487d10fca0ee465c8f828aab15543228c428aab16c41fc85551416283a2aac8630c8645648418555253229da431d083151520fe2208510903b06dc15d84a70b62207443d8bd70c862e6486485151766171c8bb8595126d20765d28ba70c8645648648b9e894f0aec41f81b70576129c40e872b0c864564679905724d50cbe15d81b707820cbc8bc85b110c621ac43d898312c2190c865894890d716c443d92470b92162c3248bf090c7218c4aa894f0c86154487d893c90c717242c585950c922f722f0c4a520dd0cbe1978e230576178441fc645191117860db82bb078245e425383630bc2190c41f926b12160ed446f8f6e907f49ac222858b095315bc7b78125048a0e22253c64518590cbe1e082bb036e0cbc8bc84a7174a2f5c5d9864321962e62253c4a7094a41a42548ffd0b164a94321893889532ed43178bb0894f19145d3432f836e2e845df91791756111476b85108577023c0db82bb065e129c2d88b93095221ac50644a98952092c88782b9164e1f462d883e107ce0fa40d587270d6b1ad42d444a9866247fc54444a7811e06dc15d832f094e281c2a98a26894f0cc445091ff18550cbe19785b10d1a2e4c62485ca865f2efc5808a68857706dc15d87d11d8a0cbc5068519228d0cbe3378e3f1bda129432489f285770f048bc92a7257e0aec5d28937088a162c77242bb8cde38fc6f684a50c922e3a0dbc08f0e1a12fc95881b705762f4463f88b7116a329c2d88bc9094e3a14597832f12f645dc913840118c10cbe20785c90b96104c1f983f50b2a3f4a15dc1b7011e22248bb883f05760cbc51984a9142d0cbe2d888a118be3a14599832f165920fe431883e911306dc0479233107e22247628a329113023c0db9233107e0aec3378ec5088e239c1788a16907f1bd43708bcf177616c43378447175e48f474385590aae35b40a4815b15c62f3478f8f5c8a6b16c432644a98cde111e2d88daf21610aee7628a22836f1c3495884bf036e20744bf853522ee222415d8abf147e31ac1258d8b166e0cbc59942bba2ee16c447682bb1d0a2ccc4ea832f8356489a15dc5dd0b6207345e490b1010212a43288b331d0a06ac9138a57107e092c902851105be0b8c1ac8357088e0cbc15d809691db2a648418a1c91131c349588a7317ae) (q (ReplayFast.packedGroup 6 0x4cc106893b1c46245249bcac111db2b0c2d989c8916f287c54d907116291a5e047870d20321a5c8a447058032059c4234697811e1cb41b483630d9206dc34b88b70c921c1447348b78e5a20a64e38abf14aa208c5384697811e0da439686c9036e0d8c2ee872d0c921f4441486970aa222dc43dce5108860afc4e546978d2e21de72a89f6905312a42e4ce51088617223e8c72d0fa2201c1258a1d13ce449c4e647d19532299c526882313811c168f1855110ed1a5e1258fa50496362c57845c9950229244118a64895339544df41cb83961a5c38284a9191615442e444a983961a5c38287d109523ff49308be68fa312a47fe8dbb0c6e3102254ca2b185e3dbc12584a9154d1c160e58697143e30946368c51094a17743828bf50882196c52585108e0b31442528c35237e31bc33b863118d11a5e047870d229240620e5c7d103950906521824b1585072e04787050d2e2f646458ee50866110c60d853110f609040e58b4a8d2f1c14047870d10521cbc32f81b7158e1a5c47689371dca10cc22181cb140524de3828829011e197c39781b70e1a2b1c34b88ed1dca420c219844303962a0a476ca2b154e092c6d081dd0fe120a63828829114f39545018dbb0c6e28f2414c705105222462d99083158520a61fc9251011e1c34373882913e228ac521866f1caa229c50181ab0a62331c24f88df0dfa0ec41c3838503be224419748dfa026275a414c08f1052143c29888df11da15442b4844325263072476ce5517fd237e72a8b9c905320a437e86e707f2494438683b1070e0e143f8832f03be398c448c42509c920a641485510ad210cc2b5812507121fc443dc1ab198e127c0ee84e49053470c5908c8d0de222c2382ca1f011e1c344148c6f0e5e197c5638a9b0d2e022c0ee87049053287c2d98c6c8fa3023c6e283b9011e1c3441485310fa121de2b4844314fd1f462e886350fa120a6386808f0e5a1bd437085d7040e16f44498ff10c6a07743c584e490473a1488a88198b5e3dfa3fec3b91b891f4637a872d0dc23dec2eb470587ce0ae443b46978cbe14dc8b584e68cdb0fc4161460f88862f9a2e4cc6d216a31122d2c1dd09cd090690083e2827319b4448412b8a7214a406f408f8482023c0958139206d04ae1208139011e04ac65485a50b12165c62f917712f116960478241025604e43838ca88783178c32b412ba23a090409c808f17a604ac1b48b310de20fc48ed8c808257090409c808f17a604ac37288bd0e1a0fe464085b110f630fc6dd8e850ab2329434b8b30854715d48b38b3084830a8c120836307822ab4517836923bd0f06151824106e20dbc36e8823078216942ba857302a2056c21985c9238a2064472802d0b32113c4fc45c99046090436e85a50aea056c0a8857307820a8c1b1836f11f620a42cc844f14f516962d2882311be09022d2c24106c60a8c1e083690b490f0609c82a304820d8c55886dd104628c41a8860e854709041b8836f0dba04e42e487d1054615d42b9815102b60f049178597089e1ff481e43c191a226140168595089e306a151c2410b921c14151836906a20ddc12583c085471c142e4813914821f4412086dd05451c162e4824106c604e43828ac08fa31724120836906c604ac3e8858911cf2a5c588907114351c161b4870514a9172688e85c891bf0d4436e91750ae922de1a8929e8c1f17748a945c9825609041a886dd0b920de4092900f0aed1726120812b22ee0d8c09c85c9154d090688e860f048204e451891cf1045219637c86df107f17c47ab455584961552411d11d02551f46383812a8d2f355c78f91b90059183e88e860e8c8711442bb460f848204e45588241027204ac64e815d071209142ee84478ab2111a264c1ab23150f0638289d28483447412042a384961322120c12b0ab245dc1e086e50e1a090437e87ad037e1f443e082a3059917262d88ac1120221ec2e48a8d0b2a0bc45414241825615641e08139048216c430784c9049627c474289d68c1f29d47428a5889930df41bb81250d76111e95c8576878304ac09c82410ab22a9c5158d67191509061e0812b1bc209021e0c15d07120fe412a826324fe156c2ba432f84aa098c01642e5865e1fc2120c12b0dd209046268bb30b621c9c1f483f116220ec446f42418256090445987070b2e25645c989631b7618cc4af42418e0e165c41f886507e21ba48ed86968397197c927414d87d2190a095c139011e04ac64a8c63195205341a8836916621bc464085511792183c223414d811e04e40958c9517a6318c65488bd1b76329464085b110f6111c3e88b331d0a30fc33787e503562cc465583e30fe246bc1ff865f003a00ac120847d19a6496404f8898825704e40a68a3102562ac412588071939053645b812b0272072c4e48a41104227c451585b110f6111c50886771d0a2ccc4118a3d13ae06ac477836907c60f9c3f891af029a0fe41ff87e50482402c23e9258839704e445b812b03960d441b488b5115e2ccc0d585510bba1afc5e484470de219449028a58839704e445b812b03962b04645882320e22ccc4c28b39035613220e5c139116e04ac1e081cb027222dc09582e503562ccc8418aa685cb04e409583f924a20f9c3f891af0fca0b921e0c87b1ede092c55342e58bba0f9c15c865707c60fa4120801d1b76402c17183ff24b2) (ReplayFast.packedGroup 6 0x34a61f48fb89a3f44642b94d1b857234a268bc0ed09e246c2620c5dd188217ea64ec057145d152626a8548993713d427884f9221505ce07681728e7f105c021873e9933016c9844c938c3e1e2a3dbc0ed067214843eb87b698eb07bc77042af890e131415744b7803e12da639d07b07264362638c0e900cd319e16a809498b71d3c0324c4d81da104a624c6db0d9a0eaa621cdf700cd3106950824505720bd238fc2210e3e1e5a19ec305067930ee05487769873199c7e14c378cc635aa04cc0e5013128863868a2093f71bdc39689fa8d0710bc3414c3581c63b7213ac05f04e9215607a8854986704bc7b64c31890a00dc0324c2b8f3a1d3c0318005021d3086828808e97ef47a42094beb808e01da5ebc367070d2f3607f927697930c6434a4bc780ea2eae0c181a8974b3e7c767818d1fd12e5606c80db0d0d2e4e041808909d12d2e0c29196964f06141d549c792fe271a592c1831aca1b746bb4b01810a021c06980d519c24972481c3ed120524de1018406905324dc41448e788ca239a579c84702a248ca578d1f901192b5e0678fcc958b07cc8cd4a9d80aa059a54bc36d23352a2e1b4889081871bf40614a8985f20bec1a182d2845f49f41174a8185ae10321e9c6b707a529fe37c8fdc94f707dc8f9821a94d7021404383e694b7434c870872121c528be0448a2e94a307040a381e29497292c84e8f3d05b64132525ca4b05ae0b747994a4b9e460b648244a4987da0f4a523c22f24fa02323abc03d0ead28fe11982d094770d8c1c34a3383f604640c44a2f884600b2513c31d05a5288601580272336475c06d8a1ba6b2023249bd2650b2624da507c3e91aed2836192868a9417142423f4a0987da103a49bcaef15e6162457d46fb8df625fc36f47ad8f5a24da4fbc3ed158927b6210899093d72edc1f68b6e93a742dc82982d72141271e37e8fdc9383051c01649bd93f216244fa499186ca0d9c01648e788aa239a4bfc36b12fd260e5018a310b0e287a4bfc36d0059151627f854492eb25d449f859717d525d62c885891285250639187290dde2e1c1f68bd491cf05744734937969e0fdc57548eda4f625d45fb8c5a91d70fb439348e79c6e0e241b2802c91bf05741c548b58dfa15841b686de915f446401681490ae9229e394919f190e16c464c48918dfa462243dc183074921de0a7838a905349e458a482390462e745db85871795208e933858d0b122e523e8cb4107ee2b723d6c3f107da2b5a382c3ed07a11a6608a81170dbd1a5e06880db043516ce10590108b4b0fb47dc44a98a2e1a62172c51505c9129e52383f714b50b9621f8587220d06de1728384829b023c0db836924a20534397865f0a6e175c2f081dd07ce46bc1658f3a829b06dc0a686e5115d05360db86fd0b4a053488e808f095229020a6d11d036e169437e808f029a12a4658414d839606dc37e85a5029a16cc253836906621a5c560824b221e0ae490083e08d2f12a404744a794e2092c25385fe8b671bf404784a918d9169688e81b70dfa0da404785a50b661ff445345b38952287a2d2c1cb036e053437e808f112212a63968e56829b023c45984a9029a287c477858f1406023c2548a2b06d2083c10385a50b5e16ca2d2c08f0a621bf437383690bae1c5423a808f040e083c3868ff10b49053604784a9029a32c47628bd88b6716f48be81ab1045053604784a90dfa16cc5ed814d081d12a63968dbc836f023c254872f0cbe14dc0db85d70d92081c44981dd0bc3139c56984b322a116962d288228953447425445c98b9216342c888e08b9327d42cc88e28aab008438244a98bc212a445a8697116a23b483885b31675134e26987188953023c38690190b92155404785e1039612a450d864913fe163c10688ea8953023c32487d110ee154425485dd10f51556047870d203215542e4c72d0aae136c31a85d70b7a1e2a2aac08f0e5a17840e5864911be155441487ad0496188a2aac08f0e5a19242aa85c891bf023c3e888e690470f8c3da83e68f5b2e6460c882315ed1a5e4f88a430cde237a2f0c08f06c625ec4c841cb8e0e072a1fcc2b91281072e2f081cb0dca023c1fc872f036e1eb436e836f06d215d42b9815102b610cc3228271078a414c34b903f21ce24dc520824b158124de2528aa7238a28aa3d6c1cb0dca35b42ac87ad126d258616e876087f3072c37283f9115f0da46b685590f5b1bf40ed87ac87f317844b081cb0dca22d41fc8d6d0ab245dc0ad81490ae60f144bf836f22d609c487390530d2e1294457497f886622d4386925112fe46ec28886970496471c2528a3b237d25fe5618aa7186a2a324bdc20703b6224a1fcc8b50dca1c344bd925107f235b42ac917702b615cc1e288ed0866471c2888681049628ec878497b8dba15cc6ab845124ae40f24b0c1cb011e1c3480c866912c21b741b783710ae6355c22891570c6a1e2a4b0c08f0e5a396449bc1cb126e257e0ed8d6c9283127c32d48b5916a290249bc08f040e224a45bc28107551a5e508824b1519178629f81cb8e0e072a2b5c32f0709072e0e586970bc215aa307c4450c1d178604786c90e5e06dc1b48363116e17848e585dd126e15444a082bf13ad2506772844520e22c1a49bca2b20c630ba2b5c1cb0d2e15aa2f0ca8d158227242f08aa68ad7023c1b48363116e24dc8dd85510ad6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1644099812f131d0a9625d841f00de402c25d82b50dc2107c15284bb00e601bc2f286e30c960ab415082b31b2600fc30586c50d921c5c70284831c1636c46f1847d08f61eac2a3805f04420c0410484bf1726043c3cc91c117f6026468284d51c0e020420b801702060414083802d1aaa35cc92c91b48bcb12ec2f282b51c09179625d841f0d921b84372856717ea0ad415088911a3112ee0c5867f054a107c2f28823128212ec3ce80690e9247f41db86e30dc21b94325829f05560ac4665856717ea34666618aee9997182c6db8d990c32332c6f0479d890e122471544bb883e19fc4118941054a062c37186e10f3a121c325861f0c320aac158860b1b6e38cc6cc8de91cf6468425d479d831619fc152841f0bca01a43a787bf0e9247f427e882312821b8c37086e50e2e192c30f861905560ac43058d191b6e36b42b38bf31722166c19885c30f39346637086e51996043c13d82211b32159c6618bf499970c3c1808dfc988708845e3c301021d250615286c10d8e25040cf87a50b09250637286e308ce12fc2f287172016014402b84e7110a062c0cf8941091201a43a4874b0ea648448fe8bfb0fae2f1c6a58ee10c320ac40628da702e6363a5e3c61f0c1618641588bc71b5a39ec6fe4bc781321df468c49418c16016c6af8d9d1a1e187c30c82b1020a01ec0718dbf1c8a37c403182211cf600546fb48238cfe0a9420f85e50316208c37186e11c0a192c305900b0c32187c02880571c2a36c46828d931cf6038c7bc48238cfe107c37086e50ace121c3d9467f883e19ac33f8cd119b2159c66082a50dc61b84325860b0bca1b9438b829f05623314666805f06020884087879917f6208c2418cdf128232cc17d82dd0132110450b494189fa03d42a384d519b6020420b8737020a067c65d48238dc21b943d9d11d17e91e764fa854b0a86028417d467f8cd63304152841f0dc61b84325860b0dca119c25f8cd1053e0ac46628ccd06020884087879917f60264659805119a519ae1558cd08bcb1b8c372802f006601046698cd88b3b13745b14565851a0ada20fc66b024a2f1c03a818b0b0206a42ce85670aca19fc240803300d21d248fe921124aa016c2468491053e0aac1588d5b1c5636dc6cc8de9020a3b84665879d01d6088418080bd1af23864621810f1b82106c2f28dd31c66371c328841e8cff123466c459d8cfe00cc09286e508ee2f1c240818b0cfe01a43a787bf0b3a4a14381479d83da3b8233fc075024a19ac2c081a9178e0a94240818b1976124414f82ab0562041466f8cc51982333433f91610f7e05dc661859c8cff03b411083010dc61b94373879d0f6609dc1c98cd5083633ac3478c611532092c19c466b80ea12040c586c10d8e16140cf866b19a23844248803300d2382c3a785c51dc919ae2b3848d1c0914be0758c30886f44742cf4345898639da152c647054a40440c586e30d821c4c37286c7086e40dc297820901be0d1433585851f7605f40cf819d041a119c0e1881b22da007c0568d051ae6381c7028cd11bc600e40e780e9055d14be38985bd0a5e175a335c5af086e208c335867f1d1a1b844a048238e260d1438b86b10ba20a9221bc437054a404436487130e2e29ac1f183e1104616fc2de80df267e0c7c2e886b090471b043638585030205f410681c4886f0a948088823076e082436086c90d8e35948c485bd064210dc2034d6f8d821b1c2c24823854a083410486c10d921c4c38b86c7080610244498345064a1ac42e88ffb0b090a9636086c70c8e208c2c282a50f09208e37286e1030620a40b686e71f261bc46b78822a06f009406b881a8c1b0a9430650118422191c1a68073024a1c4c37086e50e2e2eac41480ff0d6219ac80850278dce1b843728f930dc6260c1258fad98c63eb464a50118dc21b948098822a01f16348074bab876e2eaa5f6cc011f5a2fb2807c59318a5402e37186e516e53ff637086e71202163c54142a58d821b1c0fc82a49fbb2404125897c93571b8437286e71536259409689aa9f8726ac099898e978f0edc5e34fab8266261a7d2c98102662af23b4c0ed0ed13e062ee8f0a98830ca46204f7b85920f9a3d4c01d0f513dbe07491d89edb121486249c7938e00b25e4c50d17913d861ab83788f5f03a417f8223006a0b5c19b87af049d177e0158023003a496a21dca1b084602321f7c5591ac90f466b680550ae509461fb835b07a1003e3378656800f001c07580670ea21d1400784f3067a32641f7840e802b0b7400a80070f322fec3a1809904a2177c21d85f89eaf0ec41e74f518a6e138a5e6c087063e2f325a9c30d04f52d265a483f715c92d4615e8b51094a2d4a79ec0e300cd3cee18f82d28d6b16c435a87229e6703fc2eb479380760b743c980989e4700d40324f1f864a1a1a78ac02508d5025601880949dd3109c2354ee58f7e166a76ec03100c93b5e06680db0a8d395e03f807d1e291da618287689be700ac014837308493786110810e9b7b1f1c3af4daf81ee10d26cfc1f51ea135ae07b821a9067108c41949e19cea0ada33ac67513c1359e0ab838a8f6303a43d880668e83015c3a082709aaf13bc2904d4980ae09c2472c991005a050c1c347e18dba1b442c245978b2e23942c488e28b77287c518858b11dd165e2cb8591142906e62dd81b923ee1f82334c63f0cd1) (ReplayFast.packedGroup 6 0xb1432891bc8173046c7798fcb1ca6016c08c8eef02460c8477d831b1dea45d406781030f2e1dbc05c817d1905046e8ba82ef0246037408c8eef00fa00a42c08f0509f2046c729811d0c160aa624a847e823b45d474082a882370bbc08c8eef00fa0c1c09180dd023a046c0148cf119de12c4286c48122bd12c69b38c990c1600dc57442ef82320bbc777412382323bbc09182ef83d64132091c0210f2e12c406f81b305de3c1c89b8ef70d1e13cc070850d1df61a1477981191dde01f483484b102323bbc03e811b060e00a4305847f024612043c58491092a3c0c7828efd1e021f4c72942ef8962143477d811d023633c467782ef141912c63428ef30e3a12c477a84ed0a1a3bec08c8eef0f2e1424281850b1e0a3bfc78381eb0ca2128a38ecfcb1ca603a487144b18a1a3bec2588ef9073a4042258c50302323bbc03e830709da1a14779805f0962482c08180271dfe0b4c1e38e670a123c12286c1191dde046c081802707d24224885920b23761434283871d1e0946ee844811d023633c467782ef237546f69ac8efea3771a2c844471d9dfe399c1e6871ca217422488581191dde07a43428ef300be01f418380210f2e12c427680df209a13c40d9510b80421e5c070914901be1404780471d8e3a3bd2844c9751e0d1dbe08d811909f2048c782471d87c60b4a342c39f023a046c013828d19de33c41a6c6f90c2e1b7a183c2fd069a3c1c01383070d0a186c1464685860e0a5c77b830321110d36183830522150c3e1a68684860f0bf401080270f2e3bcc1878301060e3c1c77b8ef52376037c166871d0edd46ee779830f0a163c1a8dbc50726b112ae0c5830b1df20e7425551b183e240441ce8efaa35b12042e284f122921f5c8d0851ea327221472985c509e245242468efd18621d4c3eb91a10fe91f4e02d85c509e245243f487d30fea464c8d0c4bf22d9389e27984f71e02389c77f431189e60c449185193a292143c77f8d5709de147a8c5c31924ed2d4e1c98f6516a54526075915295d31e2c77e4797a2a61e5c0fb8efa8f2f1e5c0fa8eec8f2f452481b8ef307262ba43bf91c1206e3bcc1c981e51d2a1e5c0748ef1054e3bda8bac0e922a52ba60fa81f31dda2ba47775089a1123bea8a9cfcb1ca545260fa830a852f0a5c77c513781fa1d1a895c4ef082e12b2885c29b1ded438e77b87dd85623be2289cf070d1e13cc076860b05fa25d4776805d03da002c779831b1dea1e343ee867d0ca2438a005c1ed00ba0e4c00592310e72494c008827c8017002c00685129fa71a3c7e950e79e0e13dc871d16b1dfd43866788cef09e2402c7824cb583123bb216bc2ff05ae32d492450cb8d1e0ce2864cef905223bc2154c2a91de142c68d0827aa14309dc8d092d49b9f10946e7509d81d6019a1cfc39f1df142261cd8ef89d4701fc751506f85ae1fb2834c30100be1fdc45f821f044e0b548d68ef485530aa477c50639dda41362c08f04a0933bb4185932ca07f3bcc81bc29f1df1404613c819f02323bbc0f48efb095712ac0014fcb856a3be24bac5810e423c1204ec7cb257602724adc48d1e7d23b64768975250e16642c9895a914f1c9437488a693d719841a489ea96933f2c5e94b4796922b8c1fb8b4696930fc41f68ace95a32d241f883ed15a1402e2bd857f23192b8657083f7168916ee5db89a1026e29d22cbc5970b753ff64bf8d76830306040d44fa7830e393a6abcd571f4e13147804d57898e130477f4ce581d633946ab4fc19b423eee1528d229ed33da46524ad581c62b527d5c04d02d13de602a81689aaf13046ab4dd39ba60be2772c0eb0912149498280649dc30a9465b4eb7a3261482722c051201538ae211846c920b0f9c0fe83e09207240c4824e1987da0fc456640fb81f62faa4fbc3f113ed384600e802b08d935fe2f18d7e9c0f15648ad4df782ba211a0a7c14f108d335e00c802304e2374c66b4de18cc63782400c083010e20026f0c45f1725374e00c8023069209c26e3c083010e1c5417c4d97848a0bca66bc083010e335a6bec663169a11645c949db810e02144ed4d79810e02146be4d73910a112c2734d6584ba21da6afc6611b2d356e22f8eb7186d355617c933f05f5352e33284651f81346617c8ccb81e602b2619c5ef04b230da4f5c25d05e926ae1ac812906f1250694d87ee91b71b8437286e715863eac63745e581d603a46f8441f9b3a1ab46c742a5883e0a942b385e50266447437086e312fa39444c248d789aa03d427d85468bcb1b8c37086e70bca3ff455b86371c7a2af22f2c6e70b1a16442f288f4883f1b8437286e7083e1ee688e8a9a8d8b172c3908690883f0a94362841f0dc21b94411441f883e0a9409286c90dc21b940c78193024e04c488e87b91cea334465d88d703ba0e741f189eb19a91ee637086e703c61ee41c688da8f73078c3dc82b5197632cc14f82ab05623ca403d8cc51982333466a805f0e3e00543cb47b99aaa334468282b3055a0a846f18d930f7236c246dc3c51466355246bc6e10dce0f146684823a23a2592362c6e50c8e1b8431b86e3223a318c6378c690cff176c308441f854a19fc20f88228cff0a9437286e70dc21b1446b867f11ed235e15286c5026e208e88e89aa8d8b1b9437088dd11ae18dc78688da8cff30cc2f2c6e70dc2240431b84bb9e1a23f220fc6e10dce)) (q (ReplayFast.packedGroup 6 0x182c95b91f5005e3bf421080b7110a39bc23f8eff1e0e03743288769058a0fb42518efa816f3f2c72990e3206e3bcc240827c805f00dc242909c800b00bc27e8fcb1ca6438c81b8ef322ea1e5c00283070f6a3bd405b860b22663bf401b81210f9a47d4929806302de08a2090c49109fa02dc305847f082a0aa477f8f070f2e001418387b51dea194405c8cf119de12b425f85471a421a9489d40b785523bfc78384fd0f2e124400283070f6a3bd432890371de6089c05c90e30602000446387990f4238c49b487bb058a19f41e3868d0a8e12fc25781b5024100161548eff010213f405c90e3206e3bcc18091750f2e02dc751800502ed02de87190371de60c048ba82a91dfe02047e58e53017213f4258860b016e3c0a002c0b921c640dc77983011f96394c8ba805b00021e5c3fb873d000a0e341c9920f02463bb2183cefb05df07b40f8906285530bbc3058f0705523bec05c90e322ea40dc7798301001625d477642a989fa3f2c72990e3206e3bcc3cb87b51dea1244442860b225a231c77e91fd006e1d2463884871e0502e615480b91e010bbe248888485530bbc78290e3206e3bcc18091751f96394c15482311df613cc2778f071dfe02241fd40b9a1ce0bbc78290e3206e3bcc18091751f96394c15482311df602e41fd42efa1c640dc779830122ea3f2c72982a904623bec3cb84f109f213d47808f071dfe0c9491242a98b023c1427884f905523c020b7c38d00021e5c0c5816f19690aa60178f06852f3be48d881ef1dd90a46268854682f31e543a841238316062208dc2971e061224284805b0f2e33c46778ef70b02402c776830b0d0a1d248fa921102f2046c77780850246037a0bcd14906420c6c1918efb1dea3c1c0f6807f0621048e15480010f2e3bdc77c812303161d9c18541238002048c3b58eec82471d2492a82911df648440f68123071a05e2091c0e1019e048c14690e103650a4606782911de21e5c1cd828d2222087c16b8ef48553432401a80e100cd09f6180917500021e5c8fa925325aa0f340c5830b071a062213cc42122ea1494347895b1e0d05c677e803709121c746728eff000f1d4c3eb87492422122418091750f2e140c442878b1dfa46b478285811dda08c477d871d000e05c474f873282e303141874007806e1d248fe874b09120c048ba805b063a0c9477a8f0700fe08a427987e9000e05c475d42319dda07b482440b7890e44cc77e402f8fba3bdc77c8f0322ea1a742808231005e3bd43a4827d1de60c8c05b402f9f96394c280800119e233bc15492d500ce0c2c0178037006a09e477e8ef107420e6424b86071ada1dea154c4871dfa18643c5427d800247f446382290c160e3413c8eed0726341c77d42318f2e2f320bdc42112b5048e02d911104623bd4778807f061200d49074121a3363bba05dc101231502e600080230032009430c84911ce102de30d8688800300040bd8fcb1ca600043058123071a02e4776802919e233bc1c980bb1df602dc0f781e702de3c147778509023e04846e08ef5118e47f43a4850d25a902ee18380bb0002182c05c8eed02460e4c77d827d0002187430a8123071a00a400d8021004e1e5c6788cef1fbe102a13ec317063a3bdc77a91751d4502ee8a980b9061602ec06280010c1602e47768307020609f40ba41779df61ed477a400180520bbc23f800109223c02000c02905de11fc24080b91dda0084287914900023c140bb8e5306160aa406281ed1df61a8c77b848d1dfa30c43a987d70e3a148425f916d1aad1c76346868f08223c1a187c0372292339429091a11dfd0aa601482ef017205dc729830b229211fc2408eed020633b20bbc02905de0aa2000d14900520bbc23f80b91dda07bc2788001092a394a000c02905de11fc24080b91dda0c1c081817702ea375c8b0800118b505de05c817685df02e47768307020613b4284850309fa3c1477f8f0103de02048a48dd702ef3f2c1858e52824702e477683070206048c27685090a0613f47828eff1e0207bc04091490e71048e8a981231dee45d401482ef08fe182c05c8307061605dc13ed161185605ee30f8ef28247048c78080210f2e05ec080918b21cd048e01482ef08fe182c05c830722923c0c7e58e53061e05dc18584891dee1dfc8b0812323821d3c7798065000a09f2187cf03017205dc8b0830b09121d3c34242ef8172120417791610e9e3f2c729830f1de6048c77b830b0d0b45d496a412380421e5c0bd831526ae389c091430f9f96394c17791610e9e1dfc8e08481060e0f341878ef7017605ea187c481060e0c3c03343cd98e20c3e002827685df3f2c729817781723bb4081830b02ed05ee05c8eed00ba0c1c081802905de0c5418b83131de63bec77a81ed00fe2b6c91891491e02124423f860b02f6474c73042ef80421e5c99d41239e0e1894187411d8a12140c78285a31dfd046e146838d0f9504661c9827681730c1c081802902323bbc03e812305de02e47838319064a0c7c1918ef71df63bd47799175079a017c2c08f05236e3bfc73384f523dd02e609180b91dee0c4c18a8ef51de6046c3cc811d0c16231a08ec12301723bdc18a8ef300be0bbc08c8eef00fa0c1c08d876f2552452478080dd0052124423f411b82323bbc09180b91dee0c5c77d83131dea0f3418a8ef3044e037418380291c62) (q (ReplayFast.packedGroup 6 0x15260ce8dae89f713ec2a4499b831e31d2481c02512050c6e0f0831a8647076c191498d80f6395a4bac55907a1256e0fd91b48b3b03d42ce46838dfa1a0a48bc6611511039602e8f128123039404841b786c606da481c019160123861b591b8906f03c45b147f7a2ee07123f4c05322fd1f761e18dc4867701740f6833a852313ec14847d383fa1ed218fc31f11811b3e3678f768f9b056c0a4883e874710841d147358e6a3ea2339c32d0ce61a4a3e5c329106d1eee31f84668ad315a435c85f88edf1dac04747358c8a2afc39a8aad154616c4743876e8f431b8c6f2479784663cea3cac16d0b091e3622e857685170a2c1214735a23a2b043c68a710772295439a85af1ff245ea3c6d11d1b8a2b023bfc3a91ff60f8a3bdc6671a691cd639a872d1f511dbe31a8ab88e6b3ea431a8f7f15721cd490c8abe8ed7199c72e47698dc63a223b3cd6d0ab20ed42b9473d8dca35c239ac6451f511cce79985470bad1c7638e8caf0cee32c238ec66f0ce232b22ecc07b00b6038c74740158442017c16e803b00f61e6400a8bfb0e861cdc39a89ab049d14363f58188876b49c42eb40b7816e272c1da9167137d02de4f283b50a1a02dc4fa89bf11c2426c3fe89f8816f02dc504918113b114361da89bf024a143431a899a8a1b0eec37b870b0e5628044fd89f913ea14347ce40b78c8a28041dc863513fa34a431a89fd0bb202dc13986ef0ce2184a1dac9e5076a1c744e5471f83fa102238ec3bf0f0627641e7c3eb081d0ed61da83ce8d9b0e14368870a8d0b176c6f3461b8ab215f66b685730a2701545ba450d8a1a144c30d85c30b12260c31b857d147919f675689d68c3718d42be864913f915f633886910b8a3a1a289c50d13ea192450f8637143219c490c85c51d1914362e184810b0e164c28d89830c6a486450c4505807a11246de809689f3110c2b744d587763652114c5050451001627b800489630154814846c895f007401381628957033c84944a394ee111453c449982b2051c41f440b87060e421e6c4911a410ece27a8498809f014c02781e28743032c0698218873f0a04448439b857a48fa1ccc4450ad90cf608b9016864b044c0e2432382263f4218dc0f1061f0134056430b876a460a183c6e71322286c36f42778df20a248c4887b03062a2c36e86d70d921b6c2c291f30a12080c23d80df0df60c5c0378277056d0bbe01582d085af0ef443b42c58a321a42160c65f1ae10aa68128c7c844f0564113417f82fe0da47f6429793220e2213ec4610aed09e61b083b31ad109de0298049035109d61b083b3112109a612e8f568463199c17d422988464d62113c2691af506f6014801f02c106d60da89a9025a2a3a0dac12f026626320d9c369152d05de5d281771ece064c73f41778322063c73541718cc2199c2a3416f894a16aa091c70d251e101a090c4570af10476332860882371dc409e40e18866127c61d40c5a30e03fc64e84e6817b199c04740b98e2a138c27480f5015502de36d86cd074d026e26b91e48023240c1f883f7122d003608283930e3d001e26a8d8d003e412a002c4170581000681f8ef900020c041588ef68003000400280e11f96394c0038011036613c4279800d1e0a3c1c779823108363bea008c007071a004477980c500023bb400280e11f96394c18591d0802300140d9800d9f96394c27884f31e0a3c1c312811a800f40fc7e58e530f2e026c7788221000a03840678007016e1d248fe8277071a003492a87dd1dee0b5c77a810f00023bb40088dc104ea079c777400d81363bc411080b70e9247f413b8007000a03847e58e5300b605bc00687e8816f026c7788fcb1ca600d4000800501c20c2c031409b85563be2006c07f00fa003477a8eef1dce09da008c0011dda00140708fcb1ca601fc03e80bd1dea3bbc77391d0800f40fc0008eed1df607b400280e11f96394c74a8fcb1ca60c2c000c00501fa3c0c7e58e53000a000424481b2800316047828f031f96394c77b80011de60014070827d0faa004478084f10b8a147c292827901361a3c77e8eff1e0e00bc30c8006802303fc002400180021e5c008839f0311004600280cf19e233bc0c1857d0b06463430f828c800b00440028509052e3c12002c0051e023f2c72990e3206e3bcc8ba8797016e3bec3da8ef50172182c46391fd0e923c0c2558ce8817302dc77d8011000a3c047e58e5321c640dc779917501723bb40f78f051e060c2c24492d50f1605c205cc0b71df6001478080b9206e3bcc87191751f96394c2c08f031e0a12ac24485c5232609f477f87d50a3e09e404d40b785de00460028f010172438c81b8ef306023f2c72991750f2e048477a808700223bf401b8485005e32643a48751010200348fe87451dfe09dc28187b501be3bec18f8f0707e20cf2008c1211dea021c0028f010172438c81b8ef306023f2c729917500b61e5c21080112462020477f85030f6a037c77d831f0a26020477f85030f1500460908ef5010e001478090e30f2e02dc008847f0f6a037c77d831f0a2500469298fcb1ca6016c8719175017240dc77983010a063bfc04092a923ee03740908ef50f2e048c77d8409248a0e341e383dd04ee3bbc008811d0379048e2848f050a161c847834121800a3c0405c90e3206e3bcc1808fcb1ca645d402d879700fe089c751878d2462) (ReplayFast.packedGroup 6 0x5246a94a2f9d1628bc72f434b8cc2033c1a58a7905e91f2e3e58e5698572c2c5878c2b161137de6538ead194131ae6358ead18c92fc66328c231f222fc26b2c473132132d61a4866113c130d63738d70865f0cbc744425b84ca096a4f0c2f505f644444f048e788060322157c0e3055d09f636e827c82870d8c0a1453b8bd614ea1c9c72f07251496076852484b7239c6fb825a942b15c480848898a6e222233cc3172279190e03e8d64818b156c321405f8e220bec33c82f8801b017c006409f813e0312341c0290d0526f60188c3493070c1465a42af807a0aba0dcc1eb0371002e186800a8c1b03fc306473f81021cfa2c4c58913050fe677783f9187524b639791cc8b1326f42c485931429164649685910b1a24aa496c92d0b322e42473cdf711cd4426330873c850f0a1c1a082b6868f199c0508346a1cf241489750499af635e40af870d06c64122871c47b1321438617d90b705f143267778e57216f0d041694d4d8dba0dfc6a65093a20e4314347910888df01542374f219e42043a4a7c4430882253a844ccc31051117622e857296bb110c2208b5ca0d31b9c2ac8d6d12ea052c4325063814a0162137c26f16253f862c6859912c5355e06a8d569b232fac15b4d4d8c8609f61b28fa904fa264250ec3bd13222872499c55b0ad5117622e844f1f5244642ba4283850624ca50ec8e5004e15aa137cc6b143a37ec5b6425b82ba35342bb826f04b523266c888c882870ef40a18a3a92670b24121490f921e0fc44994bb39fc2064476345018a021a1a376c3010f611bae37686eb16552d065b58b0d18be285c7598bae93832d04131825513812d061c2838b02b226424e0c9c113220e1a3f8cb4113cd1c7e1b1878320c61c7c3f84b41968237ec5d9506386c61e0c46083e09e0b0d94782504da4420f9a824ce371e35096e12d911885af099416b503f88aa0d947d44f1b8dca3c6a81bc1551ad9409623d8fca970737ec5c150178d32058a80ac56113f1099e1328f5684af0da46dd422f84ce095c01641c7811a071c1175011822e2a72735c6651cd52d2e4e0855c93f31bf45a5435d83fa0d7229dc5ed13f114ae29d852b01bd402e06880db04313bd63868ef49ffb4a4465048b5a2e622d27fcc44f115d25e63e082f492cf25e44b3921d12a53fb689985569fbf0f4401643ff808e15da1fec3fd07fe037a7d4c15f1f513f4e7e985750ae611440aa4fd38ab644640aa84610af117c62f986d90be205542ba4fcb92ea11ac2ab4277876e09da7e1c12314353ea60a5802c9c5714dc72b8e5f1d16015c7154fa7867a456a2afc55f10c93e5608981629a5334a487448039006395a7bfc3f71fa93dde60d8dfb14053d9e88e8b9d16b60f3c57d432f9bee0cba7b2d1db18113d46051802c967b19bc60d4ad98cde31024fbc9f715b227dc1fb8b3c9e7b1f041684f33a4c62d6a78dc55910c93c5e1a08cf49e2b033c89f4f1381a2036c1094ac5958a078a3e5c7cb1d15367e5198d9e9e0f05742ae4f05895e0e22781c2a70d61251e31a89469e03111449e4eff86c60ef46c34efd894a46fa77dcd8b048a3be680a8e5698eb30745f38eed18ea302277bc76b02993bce60e8b9d0586280a63ac519220d02ae63a8ef301553bd637382c09de7007c8a84a0d893e2832778c6e722453bbe33380a905f13106620869281e703cc1a74eed97ea183c6084143828615aa773c44517213b760f981db04253aee22885729d470c6c0f0816102ca045c8c849c182b2270274fc0a91cae0d0c1a581e31b7a14ac74ad16b1cbd3a3e01382c9158939ae13582fa9a6b197c69a4d4d82ba39ac6a64e8982ba15da740c72f0f4139fe8fe874918e139be1558d7a9cd71b742bb4e618cca34d272ec6e30cca44ea540c3eb1502444a72bc0a90461394e3a68a0098e731cc7f44e3182ba15dc36e83869c4f01549364e078dba15d26f2cce90d21377e07787a38f4649ca6dec0851f2936be076843c9b2f32042d88c949acb01ec0408f1a836706cc1f0919a9aaf034c6bc8406899f111426749c78186271a694d0f10d1e42da678c1f704311496279868f0a4933be0fc85d687271504358411983da0e4c7b2811899db033406d854a99d3130432a49f99416452a2c4c58d0b1227e2672cfb9147932d62798fd2993b100c81e8892993304042a5455d8762460a197c6dd0ab615741978d4c98eb139c78b84e298b702a43338898823b098408e4c378aba0582618d0350db230da615c6ef23b52f362218e3c964b15642b98b2507dd2e960458d9696c7060c1db8d7696a702649149242964b10845054b018ab235b40aa8ae9884215ca56dc48d0aad2b0600c8f14818f039c0634abf8b7e3e9a4c9c407164923e606a818312ea35b42ab81a3084225fc4c947e780ae181c66944bd91f212f227ac07d0b4613d43f34ab984a6097c01648f987da23e24c9c6fd240e3ff24acc0d5080d23e61fb8992836b06d44ac813711f1031e26184ef018d2ab62ac91350ae52a6e5568fc3025e04b454d4aad92ca237409b8900948b0fc41f68a44954707b45a94a9786aa377a547c30d0612419a544c3ed250129e636886c90dae1b747954155828a05540164119861a0462538c6e51c0d05ce2798172829b17dc0a641cb8bee072a52ac4c1225528661de8d64941b197c7a84a0181c63b724d4c0311e79)))) (q (q (ReplayFast.packedGroup 6 0x2b2205bc1530c8a054c324863f0c6a02dc5a3826f019a054c31f80b7146a2d1c31a86810806030451f8a2d0a362d042c391030b8e16c415440c188061b9c1c58385024a1b7436b86d11e7a28b428d869116820aa42c38d10816f054c32486350d02100c13589f7182a02dc1228b74816f0304373838b070a02dc82e86dd0da23cf470b8c97215509ae06681530c6a09ac1228da515a2188c615426b87160e14092835104d61fc62218d5a8ecb098c3b2426f9816219c606426b84de09ac3f8912718d52dd64038c18942f1a0460a80b720ba42ac16d8f4e87d727dc5a383eb15a1117688e871d17aa404c59a435b970a2cc4654835b08b9260687b8981215114466d285111959054e0a98265048a44743d691751711260681182bd11ca285a424c54305ca43fc87a82bd1f59054e0a986470716054c9448403223a1eb48b9838506ca0b4431b871d0d0241748558f4f05b633920a9c38506a20e2c09280cd02a618ec7b388490f5a0e045c4845d09f2162441485871bf62e02472c43f088630fa15ec441088630920a9c38506ca0d44036838b02a60334201911d0f5a2dd48b982d117ae26043168d8517121c7434088e52156208415e885a97af2bec7bb8b5a96eb1eb47b38a7f87022e2472a912a9303150c059910d20b243fc7a590a705b61622424d0890e0d15966fd8ca888bb2e144298a3687032f5c50f427da21a433a066c06d00e3055c1c0406d819a01b41b187831476098c7ca900d14fd01b6036864900e24474494891511ba32f44b6407180da0334324827d04ba21240388403223a1eb45ba8bb284fb01b4323806d04fa004423b911d130e3ee44c0427d819a1174131840300da09f423b8565055a2ece5d990d88acb1eb47868ad088bb01b4066884900e23c1423b84ab227a159213ec21d072e3592066c06d04fa09542ac80cc84fb0e141b286dd00da033613e845c80db03346f5806d19ea03346f5806d01960ab41c286dd13da15ca67ac2ad10912c8e60a90da94ff0d8c51d8f951125033606683631b0e12ac38f4387a23a2e741f88afa819b033413ec0d30196084a066c21704fa03346c3825d1c26058c5ba87e10b7e1424505828719ea3ac2066c217019a0e1c3688a7f0e171cb43854a7f819a0e1c1a88b7502ee46c2066c27d02c629fc13283850c7618b4066915a94ff085c6e2827d02c6100c5918f1316ea1fe450d86e714fd356687e90a90ca2440a53fc7e1229615ac53f844a97af31b44298b6e964709f40b18f1310363c4c2019289202212ac373864b227a185430e8b2304c6405a5bac1f517ad0fae2ed85f91f22110c5ae8afd07d62e7a499c7ad0e3a436a257c72d0d9909f613e83819c0e0e1a13ec14b02be0e042b9827d1ab22dd21c0c6dd126509f6228827c819b12bc10e91d50702033406c91931d6246228d8d11d002223bc4948853130945268a48ed8a35b1b9c6f58e7501f2033c6484c75a23a31d28c9c0d9019a0d3a8c5c1c5112546261a78564a30f201c6d28caca2ff19bc65443338d020a9c199517b852a0e9a7eac44518dd30ae6158c551faa312a8bac807225545ce5218cb1171a37ec59d4f2ba23a1c726f5c64f00ee011c1c54c919e560bca60ccc131f7230625c1c47b0d012c8e15b861f0c9528d65c18a34945b2c8c5bd8c911bd628b25c1cb83165d2816220844314092e0e5c18ca6a2b7282c3f050118e22023421d9010a25726d46408b85197a2cc25c4cb891671430e8b584e49f8f201c7b6cfc716713b0e505847f1d8344ac2c24eb18c3e0ada755ceab1d612f5e40a8bd703113af67618ebd090e12248614ebd9d82120c75e4ec39eda3b0a8a9c53f11da1d8a8a8cc1b243e30728a4d0ff090a43da89fc6f90c2a405a89bc42122c944d653f855f005917262e4912f943e163c477512b81b64752868c02908d93dfe7bf8a4098eb150c63a50cf983a2f9c28c8c08a11739ec087830121a125ce4a5893d0a32250a4aac0151cf525464aa89730a2e25427e3c9b9171632f46454c15982a3f1a4aac5150a362552757d07b03223f124a6d11d12993aae7558eaf090e422a755c48909063aaa172d10d188e31bc1728c9e82f305e43b9509780aa11b27b6cf6d219d0bae17583e69d633ac48468485212d40fe8218f2505b6419a811cc6d087e3112735c6651cd52e264dc8b8b1712322a808c4eb2649058e014801f02c52126424838a9b0b198c2298d84993313f464c4f7f943e395451b4e6b8716054c3c186e7042239ac17a80ad019e3caa70bce17180d09f613e856a96d7088400a8bc6942f2dac15e8a169d070af450f4e738a2a311a70bcb5915f23dfc5fe421d870a0e1c029821c9ab3181c81f83849493110c2b4483f9aa625fc72d46fb9b9620fc37d49959ab21c0a48bc53120450d2e1a580ad122d09ae56e899515922c240d88a488423084470b826b1d060e140a990109ab717e435c856c9867356c22f8c3304da39ca2f0c08701060be2055c65f0155084613586670712084436d928a842309ac70b8389052e1b6c61c40ab8a6e401c10880ab0bc1374e33080870106374c17b4f1d86523c72773c4411dcd444e1de91130dae361a885c15114d6442c0aa51138dce19847098eff04ba0d246c382c102a60bec1a580aca2170dbc16483e7120a0c92808c4531321094615c82509d1317ac5384a7982b6) (q (ReplayFast.packedGroup 6 0x44743d682c11ae23a741a8840322d6188c1c08647070a1b7437386d70da23cf432288df223a1a342338f670c1e415485190f30d561a6c35390f504d636bc85c42bd857a00ec12d836312f628ea15ec25b1b8a0af4340911d080624ca1b2c0dd1e3e423a1adc3871de509be343826e857b00ec37382bd0e1a35e41b187831476270413181470abd0bbe88e87ad01910af612d8dc50c5a18dc7b3803b0a7e11ec4e0911d11a2223472a88bc84b7096c1b1803b1b0e023a14cc0dd2075096e01d825b09f109be043840311a2208442d88d50f5a36aa12dc42104b60af432f803b00560a64257864705a24474137863b0c8a3d9c31984030dce38c41ad826b05de110c70d86ab0852138a177cc6d0cee31a2135d0f92156110c13542bd8076096c14c86470c7619147b3863308424474718835b057a0aa671e8e5119590a66319847884df19141a5425b884209bc23d911d04b6192438e88a684d731b47418b6e84b700ec135802b095e0aa4177847b0806096c31f8365146a28b414c851b0d2219bc5e78df716590d96137840321a609bc257826b007600ac154847b04b638c41778365071609142fd438b880600ec154838b03c2285a1b2ce310806110c86d82d79fca3faa137c47b223a1eb431f82d7086609ba16bc03b223a1eb432489f70c7e2d1c23d8e310182110c13742a984ba4322137cb471c7a2b42135c473007612bc2108e3108f6100c215825b0c7e09ac1f5826f06ca023450c825d1b0e1b448d6863f0a8638c42e380b722920aa416b85650b1e259a2e3cc01181a2f84607870117f115967fe8ca1194638fc64742d798ba19c4630426f807610ac2108e31095e0d9423d825b0c7e09ac50c83eb0806023412e8d870da246b416a802b0d9a1c544f090e105360ba459185430842100c05b8eab04de110c72a90a31c7a1fb2137cbf10cee30aa135c03b06ca108423d802b05a2100c01d84af04b618fc71883eb0a8609ac12282ad04de0a6451a8a2d1682161c8a4426b880638c42a1838510ee0d4413582d7146a28b428d90ff0b0e2d0216bc2d721f243d487b90f3214625442ca86510b1e315a16bc44316ba11045028853184509ae2018543182a159488090f9215609ac14c911b09822d444f9425ba23a100c3d6864b0e3a096c16b88ed220515964fb8403182a09ac14c91bf21f211145f244af880600ec1b2808d095e053c4e084211706197c56386a109c512be01d84af09f327040a7c14f246512be01d8365084238c45c1864500563cec4f58473223a1eb40158f3b0842007c28584030c763d9c05990f3214611ec736868b1a4202bc18c90f51e8e42e426182d9142111e612e8a190c8e32d21b2c089085227021adcb851662159451b4347819e0344344428797da403c7d6406d81b2462a01dc28700760d8c6bc806d028600a4104918a8533302c6078af51d5a2e5a143c03b00da3bfc78a871e84d72fbc5f98b911d5a2bba108c3f117a501c62338c74807701b4038803b0eca0974108866506b6361c1b286d10dae1b7485b8e6a807701b4038825d0eca00ec3228649095e09ac1a38667100228741438d870cce20044f6888508f2492a143c635007509ae036807104ba00ec6c383651c261d94366871506b60b4c06780d901ba0c3c6aa40b79db643e42429100807701c46c386d704ba01b43b286e7016e00ec77882c11b8e287413584730c9509ae036807104ba361c36b803b1de21d946e390e2849f19bc637403b816e01c4036911300e2097416a840300da062c1ba803b090201d488e87ad0c6e09aa01dc0711c260494036825d1ace100c2338f67019a4474059864b1b0e0d9436886d70dba384c12e876503161b9c1ba860b049e00ec82a424f849e13e4648424f83420a1a01dc2d50682332c1698f47214600ec111824f0f1e1d0c8fe874b118e350c84082991da913e60778eb086b7346417a40b780e2384c036825d1b0e0d9436886dd016e0d244f58fa305a60adc06c81991d350d2e88e87ac816f01c405b8d870dae1cc477840cd968e03040a984f8816f01b4038825d1ace361c1b282d508061d940c58375223a0d2c3d680b7090201d4066826b8e3a1a0482e8edb006a01a43a58743049e1dcc1119087222242aa066c06d080601c412e8d67223a361c1b2876506961eb431b80b788ce21247b340b3857a23946314071819a191431d80cd016e100c03687650dce01c46e882c10a6e197c50e808d223a12cc56987ad24e60322038c06d0eca01c4066826b0c8e3d9c23380b30806447431187ad057a3d1c2e382bd1c361b9c1c290550dba0d443688f3d0702428c16d8e55148109ae31980cd80da1d94066911d04d618fc1328d850f5a0e1450e835111a2216c429882084d702dc1ad8dc504d517ee40385ff0bf6306422185db18c90d6e31a806d223a1eb431b835b00e244743d68f670fe209147e347f187160e1409283510fe20e02066c06d08061d9405980cd0c7e09941c28365223a0b443d6862d0d021c747a790ab20ba0b6c8cf8a3c819b02dc6e280cc8fa32e146558bd30b4a3292066c0cd0c472d1c88e835a819b01b405b8071019a09ac25786490b8f0914137c8070bfe446c5f8426ba23a1c743d6919f08b9054e3d6858d0181033603680710c6a18dc88e87ad1ece0af481c838b070a04941a88d5b070103063e883ed07e2) (ReplayFast.packedGroup 6 0x9d4142c28523b90b9614a82cd9eae0052139c4270be909ae178864a84bb09cc12dc5db0c250946375870281230ec400ac01500760efc048911d0f5a103a00ac03b077e024488e801517b22bac5a7825b13e209444f5425b8f5a2bac41e8b4e81b3386457040c98c8e23b2048c0d90122097400a83490cc20bec0f08d7a815b32a461f8ca5243a3202048c0d904ba35ec00a866106920bec026809101923bd40568e6d0725036601d8e6f01b2023c1b1897a83ff156475d8fa91ad9036601d83bd06c61c3400a86470c760aac064872f1dea036439e86a519de12ac449879b21ce15cc3d482cc81b335ec1b18f05014d032601d83bd042d029e8d7832501b20b3448240918c66005600a803b077e44740488bdb16761c748094091812200ec1df8015223a1eb40534091a23a00ec1df80150e3a02441b180c907d2096c1f883e1166a05e615c83c0819300ec1df8015014f3ee422e4091a23a00ec1df8bd9002a2f542f18aeb0de219bc1b1872507d20f8415c800e802b18b401d83bf0192447438e80910f5a00548cf8cae802b032488e803b077e1c7404884030f5a1a0400a80a704ba417416a848106ea07fc158829f056a42fc8438edb066a00d40bc806683ff0efc1ba8bd917a64a8415882b5217e1ebc76d40918192447401d83bf0e3a024413582b903fe32c49508caa83ff00ec1df80c9012209ac15c8363223a1c740ff826f05ca447475692a116710b969508cac84df32a48938b3084d709746bd836321ce0f9c06783410fc60bcc0ef830e83ff44745ec8dbb17a9024688e871d012232bc5ed8ea716750246048911d0e3a44740ff826b23da19f2135cbd9027227c2053d11d0f5a029c0ff8fb914862f6c59d8b8d150236920ffcbd5195e2cd43368a3c82a72cc47118bd2812344740488b3120262f4a066c44f1f51032631b801580760efc00a864a80db35b4233401580760ad400a40598cde311200ac01500da00ec15882ab00b235ec1c48367108e27b40288ac480b31b9c1bf815d02b2051c84b80250846291c2af401580760efc00a825d00b235ec7b3840300da0b54197860b06ea0ac414f8e57223a032202cc06d0076005488e825d05aa0cbc30583bf06ea0ac414f8e5700b2100c7b380c98f5a02cc76a9055210242e43b9822106023c8202cc03b00da005412e815906fe1b9c3868d7909320a0c7d3401580da0054423911d065e00ec1de83bf0dce0ac4155829f1af60e242018f670f5a1b7436b86d11e7a016428781ff019a03244c8860b20b642f484290a90c3210a46ac906e8193418c4c040599af60e244238058816f040411688ad069d0056036803b06fe44741df832f002a0ef4158829f016e143c8a881ff12f6100c3d680cd0706073482d90bd210a3b644de81e11e9902de1bf911d0dce25ec2018f670f5a032430c861d035a11f40f0935909ca02da053ca3704d6029a02cc26f0c32438c02c80a5016f100c05b87ad0166452487a84891da902de75e8403016e054c38340b7a29202dc7f085910b921a3c88a426fa23a0d6a135cbd307e22cc212dcbd907e22ce2066d12f0b1e31bc88a8bb6814f32ac1618bd2812345fc655406d80760aac15883bf077a01b46b68d7b1ece100c066809108ce186488e80b31f4243dc76a90f90326057a048cd7b07120d4412d80910cce0bec05390e281233d9c066911d14fd01b601d829f05560ac400a83bd077e0dfc0368091204a100c88e87ad019241a412dc0870fc6096a048c03b077e0ef400a82b105560a7c1bf809100d9057e4c2866f130d02460af8e371af20e2a036c37f0c161b9c782826f00da100c7b380cd0192185430c861d202e013488e80910166415487c9081217225547a3409188063d9c06680c904de185430e9017009a186404885291fe244ac3bb82d11eda3954127826a812309bc861406d9e0a0dfc373870d1af24474038806d01223b5c1928892812302cc13781251d563af418086150c3218748b690170dbe01342a7809105ca25f44b2839912ad024688390611ea6424c048910480db1c34137806d0a720bbc33382fb009a44fa177cedd235d07fe4c2897d03fe3942172c58f162a388c5db41ff92fa110c4b24071870e103c5ce406d8e1a185430e806d0d321c5433385d703fe46ba036c4eb009a44d200ac03b077e192c01d82b500760efc39883bd0dce0ac4155829f00e20b94177876b0e621b9c30582e505de1dbc6bd8f0506c61cc43b788ed223a46bc7ca8113009a01b400a8dc114963dfc501401587c23d3484290bd20b60b3400a822106ca422a036c7310ede0fa41f0806d05990bbe47687630e62100c7b38217039a2b1c88e87ad210a42f482d8ed9137a3d3426f84e122910b96824873108060b941778ef085cb096c6a683890ab2100c373837f0296057c88e825b0f5a0324432407180760efc1de85430c3623b423380710e0e0b94059910687171c3478d4385927e3c044a2426f82c6425a12dd11d01aa035c13740cd897a030412d80cc8703402c7fb42bda08213a212dc12f002100ee01d825b057a0e04373892d036d0e0615e86470076096c37382bd223a37143d68403041a0e0432f82c11ba214dc04680c9138212cc73a8ad28703096c6e2838104ca3d9c01d911d0f5a14fc20184670166434a1c0c03b04b60af439783850dae1e8446f86450dce))) (q (ReplayFast.packedGroup 6 0x28bc61d913b085e1c343c142e3802a10ec05486650dc60b8c294913b23f2286a171c26105de009c054866508763edc309891721c218b481e81c105260b8a177c0a90cca139c7db861308b23a2c22f826d22ae0bbc7778e8f03c511663328ad2887718ec34b845901521b8c31f80150e621dbc891912514f64d64941843b00521e0e73c8ac488b3397c07f84588ecb1c34800919c88b3397c61d84590a951d5665c8e7c86df0a2c1f1836f246d1cf6092844687f32fdc0ec42eb8bba0fe20a3c22706c6070452882eb028d16a639e8765170e1e0c1f48bd507e22cd41b483e105720f8c0d58c8706ea1e6c2d4872104c61d543a18cac8eab04943aa479b8d7a15441bc8eeb18d11e3625292088f07103c5ea4777a4260ca4401476594122f5217bc2c705ed149e2938e5e8eab3e946b68c688e873efc32b473d802a2af238fc6e30c121c4436f4703933204dc58a46eb802a1cd2366c417098a0ecc3aa809684ff486447f423b84fe08ec87346a7a23a2cea352c02d12fe22da0dcc1070b4606e2350d11d15351a6e88b870284e709cc88e8c1c84e72e6c139840e8d1718d4505427384e62be41f88b9a84e70fa43458b5907721bdc1b483a91f061a6c4a5863f09f2301c1f083e3047207ec1398bf30b161a5c2e08bfd0b6243ba139d1810aae185c139469b86d20eec6b4468b87da2e6a343c5590dea155c2ba84551d8519f61dc90648cdb36e416f426d84da09640164651982e19dc60d462386023ad230ac71509d50b3e04782ce8c27020c04484e684e33b2c76885a31d2508ce119801504e10fe67288807086609141fc460f8cde482439485a3151117ee201808c8be7092c6a345df85724ad22bfc57f0af645522e3c4ef09821fd22dac1931a8516463168a0a8adb0f6c6ff456b96060fc45d143478d2e0d1c7e686888acb24341f889308abf006c868455d83c607cc6b5455b9fba23ba2a7c027003609c21ffc0771e220ffa0ffc2c903fd14fe36c8d4b2231055623981548a232ae4179445d8dfa117227cc6f70e1513d629584e6897b1b94255c4ab164908be210822e8967287c09b898881af27ec06b80d501a617044ed8992895f19bc6f740e19ca2038432a44ab8ab2238458042bd857a150a24cc1b1154d11e67e48a8288bb0db459344319d0e248a062c1bd018910b673184b486c310b41b0415b82b6389c2bb442d82b61e32215c443150910a615083aa87d70a2c457846102b615e21dfc51b243109f613e8c9f1ce630721dece510bfe38f439a824b14710ec61449098873f0dac1cf43898d52139a1c2c08701060bda1bfc2c90bbd09de144818310f62a2c8908abf12b209da1b7c6dd07a10d9e00c802508da2e4a1b2c6dd138d0d867fc8d1e8243464461b8120865f4c1496a430b83820f9a177d029153a226205dcb9501763fd472f42ed893a39d2172c3e923b50b364a9895d087e251214bc94f07090a0e2f98282852700a480a41ff8be607fa145c55b1d750a168b5808d0e1a0c5c49b41eb802a33f201fc1eb09e9003601f800c85070dbc141427588ee3fb2135c04d1d4506d60e681b4828f00a40a3829684d319bc6f242678ce237ba132c2d70b1a3052131c36916c5095636c8a790aed08762ac845513f2119422a883e83ff0dac14541b79ada25d42ac81bd13f205820b1c1830a7503e607c82fa829f25046a1414b884a02b20a1c023004a17d2091cb6702b103364b684a512ad02e661f8c81094a32a2056d15505d900ee298904a802b00541d8836100760a2437c83a71aae00ec1b086e70df20ec414483a72132061c09185b5030a15aa01dc0ad077e00ec6e2814f13821bd4373801506c2396438781ac807702b437a86e703fe1c346bc8363007606b40a1403b859a00541b080b9007602b437a83bf019900ee05683bf0c8a371401d884f05e215640a587151d762d342b540b9802a0c2c056c0ad002a09a41d881b7015a35e400a8f5704c6095437383630e1a271c1d891830dfa099c134803b116a17d42188dcf01721c6432f8163052a2a2a0b1c26b02c5056609584e6815b1b9c0ff801507620d84459855d1eae1bf40ac8255015a08740a78b4b0c8e09e48a981ac843b00ec32f8f5706c20ec461a85370e5e0bba0ffc01503fe0b3413a801507621bf406641ff802a3d5c14a80151eae095437e803b06c20ec41d38d5703fd02b688e82cd048a09948c387d08123398c274403b815a024401d83631b0e06da01dc0ad01221b9c01d8361116615747ab815904aa08746e28e590e1e48cc4e3842d138109e6149832f00ed0876048803b015a3d5c122855d024a099c783911d043a191c1b3421d87160dfa056c091015a28ec1b18d870f06095405340cd852a0332056c091015a00ec1b08891050a09e2056c09100761bf405682e5019b00ec1b0821d075502b6048803b223a02b43249183024a0d942ab803b2306033412a8f56815b1564048803b06c202b431f884f0e1e0f4472d8ee90aad02b6048803b223a460c0928267015a0ef42ed838907250ef65c389b7230a321a1c9cc1b17ce48745ff438b81663bb21bfc51101590d9e3e8836706fd0e2672389a716ca461461743879faa311a1bfc5fd0d72176c2b68c6886cf36947b443659022216c8c288a2867b00b419e81110b090d6e4a88972865f47cc1d342ef9e0646548bd427584f2) (q (ReplayFast.packedGroup 6 0x33e0a880ce82d7387c4a44151810a01545b9860100aa2dcc6d88db30d3218740bd907f0dea41ec31d82650e39033e042805516e61084234802d22c608bc0bd907f208641ec10f8421097e17dc7548035019e18ec31685911932221483e90791936171410240cf9d52410c25f800920d63dbc3c987531e4a1f5c26e877d20f1021609280090ac6033c83c907b15b60bb47e28327068a3aa4042894302a2268c2cd87d90f7e48443a78cdd14020742042c3d7084215c40679079068a3aa4075907b15b60bb47e283270012032c6d88db30b8a41f428481f914164594042900919ba45843a78a011e463c94821808303c215fc81b8214810b015404281db02263d740b543d7868a3aa4067907905da3f1400490750a5e1d240e1d21103850d1656d9162864f122414e42ed95b641ec067907901960bb4241848920ea3aa42b8819907fd0bb683d80cf20f22b6c004858120fa17140cb8942853b458c75441c399ba063e1919008824312d483b40fb8f461392077c52f0982105c3c8874a819f155c24b80cf1b6236cc07740cf819613f42ab84571d2244ca022d04300123aa4356906b00770b740a740098196062c07d8ea91d5e07d410d80151b66002483c80fb1d523abc83d81931f0e00ec065818b03ea04441098db12276033c0e68edd0ba241f42ea9009008a3c9401880e320522a7483a86cd20ee134c82540cf8baa17442ab855909b613f43998e810af900ee07d8ea91d5e41ec0c98f87102a04440fa800920f2032c0c7852d019e00ec04281db07fa070a01dc12120d603ec7548eaf03ea002483c818f0a5a032c06787b520ce0bfc2e8907d0b8641ec0c98f87102a011479280e300b6062c6d88db3201200fc83b86830075033e0049079031e174483e85310b86048483580fb1d523abc83d81931f0e04440fa80451e4a038c02d818b20e6143418180ce831f032c0c580fb1d5210d4757412181f63aa475781f5001241e40c580cb024214c42968275267e063c3518213002a15520c7c00920f2174483e85c301f63aa4757907b03263e1c08881f5008a3c94071805b031641cc2868a8f019f033c8b69009007e41da090c0fb1d523abc0c58f8a81f7002483c818b064e41d409080fb1f0e15e40c780cb0c9e410c83d80771b8a13f400f85670baa01147928db11b66206c159829d20d6448c16e85c913e9063e004849d20f103ee0049079031603ea090c00920f2062c0908f8701f7127407d4121a0f6063c2a48fc481df1aac2a14045808a07847c3800920f2062c83d819305da3aa2022c345001241e40c58e75008a03bc00a853120f604840b291451f0e063c7e240098012062c1eb84951ce90f5e0048345868a3e1c6a78eaf1d5100660658f108013002400c90750316032c7578f111d5100260fa801920ea062c06580090312475400d8f8720f6064c24d8ea88013006483a80091f0e062c0658f11068b0f5c754400983ea10bc00c90751e4a062c0658db11b663c44210860f010a021c044900920ce41dc6418ea9006200241a2460f80aa117437e81f5005a050418b80151dba28543e08ce0885f006483a818b01963c44217443b81ce3adc04b442f803241d421780151e4a039c0c58db11b663aa415b8031213a015c303874b17f641ec75781931f0e20548b48a150dfa073463381ea885f062c0658f11063f3aa4188c48920f5006679280e70316032c26380190902121475482ad00ee0acc821801f20d60b7404c8f3f0eba41fc3a283052195006679284c7007a10cc287860f063e10bc188808920ee139420b8449002a158c01080190316209c0b381331f0d0c461948ea900b6131c01e80e700f6062c2d0802f1cee1d2c3a991f50b862fec3eb87570fde14840e682d50d1a1c6c33c81e520e60c44349442f8c1e3aa479287c7085d0c7e3078ea920d63c9421d84c70eb21f543f7809902e60b5416c9043063e41fa307cf250c1e007c0249043098e1254159906b01321d7c3eb81731e7e41fa307c18b019649022d0c4f309e241fc5e4907c8a0b131c2824459802a0592229c01502cd10be3a989a887af064c83d40cfa0f6033c757434582f641fa0b4c01502d1033e0c5819314663e1c1b485a0819710bc07b8ea9068a116422980cb01a20d14067869520d603dc75483d715aa0b5416e82d920862304833446389de41da22cc5811d5d114e1a280ff20f212fc26184c720ee20cc83a434581fe41e483e83450b8a41ea1a2d07d01e23c9407b8453068a41da229c0f71d5200c407f907909e20f5c73b80ff20f2034425f84c71cd241d221dd1f5135110be0788f24868b3aa401880ff20f213c41a283d781fe41e483d848901ee3aa2119c23320cd0e3e56a809905aa0b64821831f863e419a070c5dd01c10c6631a8c5485df078c15c83d681770bbc18c80ba85df395c3cb8e2485c7029423184e884db0fb4307418d831a053a105cfbd158508162448e76828325fc3f5409b8cca1b5436586d30dae18b431d82610d021c7c1c7808d01360bec15982b107910476332811d1f6e050413080a903c63bbc74790e1038228ba0a0c2e3041602a4332811d09ce3a2c2298613028209b477782051cae140c99f411d85c6083431d8d7d023a08141778eef1cae0c4c32942ef8c0e316a08ec4530bda0472171c0a90cca1b8c21d801505c600ac014801f08a6) (ReplayFast.packedGroup 6 0x125401f8f8720ea01048b59077082e017483c84c120f6159c24184490f8601ac00480cf127e2f740ce84e51f8a041404287da819f00fc2bc405d892600fc02e91330096040a02ed07b092600fc7c3800920ea159c083805d1f8a067473a85791e4a23647fd81cf2011017683d9075092613f46d88db3055a410c02e8b3f1e49017601f8f87020a01748b59077082e01040408117002e1cdc3a28779019d045e8b59077082e131401f8f870ace010408d844d020a0024124813f0eda045c3ba411b807e3e1c3e287bd022f1d1490880cf933641f406787a4820f45ac24984fd019636c46d98107041a34843d5865f167e13a2083c03f0af23e1c83d90750ace124c00480cb00ee007c22586351045011e8b59077007e3e1c004803301d6011c03290750ea61f5c28f84bf098620dc79240fb87ba289a044c5d10a8902160e68dde80eb13f403a8ee31a4101d626f81711b1901b689d854a80c73aa403190430012032c34686ad0a6e1a74835907f01d20c147b787510e8a490c19c8f2505aa2982031c607007e125c0368db11b66136c89d401983e21762009c07520d60064754801300c6015c0048607040a1fcc16a82d9046501d6153806380c6006601f8f8700ea04147e280190025018e0318ea900121d82031c0851d5200fc7c38075020a3f14083900903f641e4073803901160024065903f267e018c3a58bfb0942140c83b40758026022401f8f870072022c00480cb01f601d408b8ea9037628043f984bf0e960b54202813d0276158c1ba811b010a40fc189834e8237181c3a04117802603ec01f804b091e2214081cd6d033103ee83c80e7007e3e1c01c800920ee130c04b87590ee204f40098009007e3e1c01c907920f641dc26180fb1d52012c2b1808b0842123c3c440fb891206ea009d07920ea004c241907a802741e483a8009007e3e1c83d87570eb21dc407385670fb6004c2824089a0f2039c01f8f870072002483d808920ea120c2b387570a0a1d64009811a811341ec346907901ce00fc7c380390842022483b84c309de025c21d875f09021f5c29186330b8a282c83e408980ea0224754848f01c718cc4424089807e3e1c01c8009234206ea00cc19d0031021675490430012258483540758902108c442803f019601d404290790522189c03640858a1e120401f82051ada012c234407589022214211803f09a208146b6804b1d2d01a625f84c308d2014479240478a5e4c142e3403f811201a42ab80471f8a0444044907520f600fc7b18ea9090e040a034c0471f8a022483a907b007e02142e180090e9e1efc2ab8f631d52121c21b4047811241d400480470226402407180751d5200dc3a6806880eb011c04481170ae600fc22c812100ea032c044803f00520854792830f22d603ea090c047022e04540148db11b6613f4249915e81c7045c08a8029011241d483d8db11b66120424181d0808f022483a907b007e038c24380471d51038e191900920f600fc04285c3001233743c091610fbe1d3c2cd856301c6040e0449075007e021400480cb1b6614bc50090791e4a17548f0830f1de23eaa023c0470aae05a2071cea903421162044c08902ea3aa2044c1211e4a040c2108055007e00246d88db3011241e489986f902a215c407184bf206a053c16a81eb207e4574043823f0059038e245913309fa015406583a30c4e151a044c1211e4a022425f84c303e90226004907b091228043a987d70e962fec07180850b86147c27984ef20fe41dc044838f0b4241aa090d07b007e00242ce907902ea3aa40758489065e04820bac48f22c5040e01f80850b86002406581030222044c7e2900903ce08bc792830f0b3a41e40c781750f021f5c14e8121807e167483c80cb061e41ec04285c301d61224090418f801212042478ea901d6063a117c1111f8a044c804842100120854240848f1ca63aa210ac1111f8a044c80481e7022e0454081907b001236c46d9817522c21d3c8b18ea9140212240e8d07909fa457a0e1c48720f500fe01f81c2833318b45b94121897e135c231851e807f07447548031033241d40e680850012076c804803f20f2108410281bb097e130c0904205863e41e201fc20d01c6016c2e180090ba244b483e9077007e168c17e87fb09fa35420e8c19920ea0214065820d1e210666042819901ce038c83c8ea9008e083425c4199a0f610cc0e681d11f8a08140cc8ea8840b00f4004848703760abc25f81f48333155c0cc41d1807a07340e8875b012e12fc26281f5a2da41da0e8c00922c233740e841bb9402038c0dd40cf8d1a1ab434e906b20fe0c149214085810a124406740699d52002403441c383c23c92042c08520ea1234067418f897e135c83b84ef075902160c79079010a3f14067800919ba45843a7852f092a3aa2042c0850196065c0fa8199042a070c75441998222011c0cc8452838700240e681e106563c92067c125010a033c83d80151f2623b41bc8ddd06a2224441440cf8386033c83a800901963654395914120f2458c754852f0e9248442c08fc503f2337410c81d183b640220e1c6ff1b2a1c54395829d20fa41ec06780cb1b6236cc0e185c520f20af4676804d03c221520e1c00920f6033c83a84871286167c0cb87d903863f120a8c0151ef1033e0428055084211a45b980cf004600846be86271ce1))))) (q (q (q (ReplayFast.packedGroup 6 0x9242d786490c6e08fc11981fa849309d47c6423f919621fc44e921d118908ce7468e870cde230a118c36b06d2156438a82311ada155c2e98e4f0842353c4bf90e1054e0e12118c22f01f225fa117c55915d103e657983a080ef39d407c8076836f48cc01640218ab205242b9801b891a08bc2b0818506da00a400d8021004e1bf400a81650dca0cf40db850905120ebc1018fc322b908be1db845d0052006c01380210dfa0cf42848c9284470dfc047421d9a5e34c438c405188ce11b40288230837b06f40b2847f141615647604115802a0662053c02702920454053421582664112102c015152907ee2d48e3d187e320490e8ca883df0bfc111862080070e740014011802204140f785b1123d07be0fd892703de18d4218401183de192400889210c7e07ba008c205002a01040e8801104963a842ff81250866110c2bc891c802300440f7420583a2246c4929171124218ec257892683f719140f741f5802a0f120f7d11d125100460f786e10e5a1dac3338dc52032396415a801111cd07be0e8863511d238f40f784330aae238a0f7c4431c7a18d447441e7881a498c19482451a360bd20e8c949129a18fc4a681d10dde251a0e8c11b125607441399127120e19bc39292a107d20fb415c8da91231077e322827283a319144a641cf8b2a163c00941c38c7a155c0c08686828f00840a340d78776035a044c0ff011106ee6f08c3283730edc1cf41a984a60a0a0ccd11d1585063e0fe856c8093012413c418188b608720bac221211505ce08e8e2a82e312042e440ab841a02aa0b5c1332159054616e81d8827b1c3c25541218242046c09e863f02a105a6535922282a30da4316911d183636ec2d4413f806a39fc311413d8c7e44745ad911d027328245ce4121823618fc88e8afa8237046c3228b9702722bd413981211d5a302a09cc13f04e604f41b483e10572303488e923f0272304209fca0916ad04f61f482731f72302c090d11d024104e633e8c0a824318d4608411ba23a304208bc11702721cd408d8121155217743378c411ca2199c1348a86827722c439a41398c8a2aba08dc11b02762abc39a8aab02422aa409c89c28277447431a8ab08243447431f8ab0823744743228ab0822f44745584113a37e1a4426085f8821315641b0410786860bda082d11d1702192488e8b810c7e041488e8b80820b18d45be8b5516f6041c0828015168a04243228b7f16fa19c48f689df0cce0ee437b86e1109615644278d6d164a06dc14582930e1e0fac05487e90f9e0be2084c6350211041e5e68012820b041c5c08b5516c219145bf851724320412083cb5516c2041c5bd41098c7e2dec3248b5516fa005452f8acd1c7a10cc221801322ce15e2083c4411329041631a8b7c820723bc4e48133143d01166f9916e8083041447a810311fe041c47d851b00820112083c04502061cb431a8e5911e223f447f8ead11e5041632480448207040c322890080831a3413f8040820718cc25d40ef974a0752075c8f71b162422066c0cd130903864b68c510b1e2ffa067c0151505032e3818a58818b17b430440859c462cc203ac2cb229d01b6371906c80d71c6436483e080d30a2c7ef40659fa60312031c66f01c1017600a8a5680b331342e6404b8356480a023c04d0226077c0b04045a23a2402020c63511f900fe05482ef1ddd004e71a83191c6a0054548804118b2004c01f40418c8a38d201fc63f18a5004e5d6803f161616945b48369002500fe956824d0492092c71e85db1102220c3798f0b1bba1064084873b0f4e00fc1e78b68807f19cc1e39249247e315a009cdbb18ad00260098009091a41d2004c03f1f0e41ec2b3800900823aa48b59077002600cc24080ef092241e2009c0411d52004c83a81c3002641d4020916b20ee00fc7c38009019641ec2bc8567127e06a42c18045097e011c2608d2120f1011e38587b2808b002401f80130af23e1c83a907b0ace24fc02081a902fa06048b59077008a41f420b8ea9006611243de87c70f921d4c1d98a0120123ae47924045802641d40208ea9007e3e1c00485810af606a483d85770ace121c49f40138096004c022907922d641dc0bd907f09ee10840208ea9001241ec244805920fa17145ef8943008e45dc0344059808a41e40208ea920f61224025842122d641dc01f80090b0215ec0d4893d0aea01a2025c0411d52011483c80eb22d641dc0bd907f09ee00fc7c380330012032c25f907b091201943a987d702e6147c83585c520fa07e42c0850903524cfc0b54013809601148b5803f1f0e35b402c8f2509ce004c30281cd039e157c7e8900880b300fc02585c3008a41e48b5907702f641fc27b8f871b6236cc2708059039a1c640ee85d3201206e483e40598b8601047548311008d012e2e180411d52011483c916b20ee05ec83f84f7007e3e1c019800900961a34772907a8097012c0bd907f1b8a11f4795404b808a41e40bd907f084245ac83b803f0f1635b46e2806908ce44743138059188d011602080cb09fa011469080630a8d01166d98db10196012c79284fd007e12fc26d8d6d0fce01b402080448097137402880748083010424780cb009601dc0ce8fc5007e3e1c082916b20ee017483c84ef010200240bd82ad056641fc821906b060a03b43478dd7087a07bc0f6906720fa41cc2848e428083) (ReplayFast.packedGroup 6 0x3cc4686800b1abe3dca005c0b5017e020403d860b0c4a002c79340bb81f602b403c8643010201ec03f8f3101ba036c0d7407981f602b40c0818f00f601fc67f807922da4ac405d418f815a263403d807f19fe03ec37081c923ce100c0c78e250dee10b20e4c0ad028208a20c0c0fb2652060492281a5028202b403e807b1e31060607d9000828307e43c240fb815a050438692b122d602f403c808100f601fc2738f310c860b2416381bf01f614042938f491eb644e40e14141815a020403d820122da05041dd8f40828302b403d808122da01fc79882c90c8603ec7a481bf039216bc32285c1028213fc0c08f550a3221a41f88840839345b4040807b015a3d6403f8f310592190c07d8f49037e1c346af81c90e42142c7ad422f80f601fc1dd8f2c840345b4100422980f601fc79b8f350e423cba100c697015a01ec040864300fe3cc41ee8f49037e1c346af81c980f6020403f8f311f2e17047ad81c38e423d620dbc86100fa01fc1ea8104830b01f403f83d4828301f443888a902de223a056c0ad0e56020403f8185015206040a08d2711350616454865911550606040807f10f102b63708181015a1c620aac185030205520d2d0012066466a0c0c08100f601fc3868f85034a33fc0c08d0c834b3e14510870d01524b3c07d82d3011a0374992418580f601fc0aa8f8506be4a5c67f4155802a05520c0d0330ec9056e0e48f8482ab132c80c414b919e050e69688bb0c7620b4469414180fa02046b040f98c5211c206ac62f08e102b600a84ca814334f4695868f1a89021e37288ed1c1d020e020828f00210126041863b0aae11548d38d6d008a012400d8559223a021c0509163102a161403887e10df23c4c14c850b22161c742d487ad07263b6c88084892205028600d8083234e155c8f280d31cb9021e041801b234e155c8f280d30ba61da2041c5570246020c80382290159020e8b5801b009201140918d6d010e03542df832512ea0a2c0418c9d06de3d9c2de80a10aae13740698667223a1eb432580f90be207d45f590d91d8e122486b40f98df225d46b685590dca1a641838f1701f103566b680490ab2353c7848584810f006c06981230cce1b9427385cf010d034e38685fa810f048c33384e7008a35b42ab80490036156455683b51efa1c3c0a0808701a603545af83968283048c33380490ab21b94034864b0df245540a041239ada0124084c5130aad02b600d86e5221224b42fd4071a26e1612022c5590aea02b4038804922ee458c022801b03ea447420187ad1d8e436408481d1130a261c244921e8213100c3d68815176502b62ac85730292257c0ad8903024501c62ac8573009245dc4af815b22c602b40ae8149008a006c372863b1ba607d488e80710212048e21080468213100c3d690d91d8e122435590d681f3006c2ac86e50df229c41b9823512f102b68bb80490036156443a86cb22d602348d1820117d6161414283fb1d49011600d80450e1a100c8b5808c808b155c8bb8d6d0036156437a8421029245e44af815b00921b94036872d246606dc02387e90f823bbc0228629038501de92f8e6080db1dec02487690c35018624c8a62809318dc024405fa5660bea024d11d009219242ab843305510126324855708b6005400d855904a20a8c55b4047805a40f47bd401b8ab201b400d8023008e0bc42ab8057089e01242ba84b5011a18dc00a825303f6042466b83328093006c37280f900da011c2ab86fd0ab218dc0a5404780360aac37285590dfa03e4036801b008e008c024814b1cb645540a191431a3d012638680490791011e00d825f0036011c144805e808f011c030877b0cce03e43728f1b0c260e1435485d516990186036855901f21b94023807680bf0aac22e404780360ab415583c8804701b407c83ef0a12008c592847b008e1c441428a1b1ee24d641c282031f9623e409140478ab21b941a6824680470fbc284801b00da03e437e85590dca0bc423b8473015a0a1450d8575063647c200dc06d01f21bf42ac86e5008e155c00d84771ada008c0dc81548037006c023806d0f522b04580401b808e060c07c86fd0ab20bc433385570aea118400d81a50851008e01180830286017c36f404795b635b4023806d00c2199c2ac80f90e221b9403bcdcb1f95011e0368061008e1984325406180c2007400f806d009a43848c085f505f6060430b82b1189101860c080770aae006e2f0806d01f2156472784210b5e1424505846b00360a1450d806105ea0c747b882030245006e2ac86e51cb61bec3e6801a8303178403680f90dfa156437281850aae015403b8181084a11ac01687c11dde00540fd4181a2d60f24934808c82831f0417c406d8c8225d407c8559013601b472d85ed0cca09842f08293107d011e2ab804708be115422d81410e1e213c31491e5011a0e748cc4141808e19942ab80f90ab2396c03686030bc20602023c0f90dfa156437280470306135406b83bb07561c3c8c68b00808f35b42ac83d10aae00540fd8047028202a48b58af08283123430d4047877203e437e86e50aae109472d8d6d0ab20f4400a81fb0292371442781b724661c5411b87c1047a050417a82f918920c5c023818719c107ee00d816081f325d41b6836b01f208bc01640f981f2009436b82310ef61b946b6855708661c643b4866122de)) (q (ReplayFast.packedGroup 6 0x27f456c8c128387033c00a81850c6a29f20c2c1210236033c322867f04e5056e33886ef0e4a1a4439181f104b61a4c186815a82e71c3480c416b819e077c00a817302d629943338ec5137d05ce0b58a7702e6199439a8113023505ce3468669019d05ae0b9816b030a033c0ef816b1d8a27fc0e191271395070e0b58ec513fe19bc06786f7077218d44fe86ef0b4a075c4ec4185a55e27920b5c711019e357c333827302d606145f28c050c6a3dac16241858bba033c3888d5f04e6199c0c286350c222f8a0c2c0cf0e22357c13981138cde1774089416b819e1ff406787111abe09cc333816b15da2f948938b8e82d7061406787111abe05ac2ee80cf0bf2070c21983c3105d070e13985dd0bf23b9c222912715dd05ae0e8820102d6070c7118ee68387033c7118215038505ae0b58aee840317dc333861a830b2bdc7118b9882e7048408d41398c6a033a090c63f019f447409c80cf04e62cf460d8b9d16b6048408d817315f60da495082b919720f82090c1730bee04820b9cb9d019e09cc8938c1a819f0054541863b023605cc501824b019e2694848837d17ea04941bb86bb088d033e0c2863b0236033c00a8a8302e6280c125820106d21c34114821917e908a631d872f1a6a396c2ab84271f9508661be820d08f105ce0c2863b0236005454182010e1a2ffc8848bf50aa2086474e834902e62f9c1c590b5054a411210cc18504021c348848bf50c76005454189a5043216bc8239007071508660c282010e1a44245fa8c1b17fe15440c28015150644a482385a717ce10cc5064185819e2e741008bff10da30242d88c1b0eaa103c2e581ab07ea1ad46b08413094a0612067c0cf15f62e741f886f117fe3d9410c863b04022bec378811b0e1a2ffc8848bf50aa23e0460d421995f618ec08d8a03002a41c454142018432280c00a82011505086600a8a830c76046c1258f328403306c5ad866124c609141a4863305ea16a43288178835f16340d74051a1aa0142048c425012105460a8837c83ff1a5c3a341fd9e2a402c6de900d043107e60fc81c3838618d45d841d79fe620720e1d11d176e4af40e18bb50ce207f40eb81f883fb070c0c78bb483af1ff40e4c1c3176a2b740eb8b9103fa2ec40e48bb70dc207fc5d782010e5a08a43388def173e1dac4f3801520e2299a114c1fd1762070c5da80c11f7108060eb8b9103862ed400981fd077e2ec20ffc1c90c7e2eda0fec63503f344745db41d78c922edc0e4ccc315b9070e3198bb10c8a3c345db40c588aa03120ddc53f036f09640ff41af8b26004a0d2c3b704ed029e1b4870d0dca15646b689750036029c432418f9bda004a003c00706750036003800c830b001c4c14181800e47aa0adc0071a2d055600387868297001c98e4143800e48c200bc007002d0506003873a8247001c39c40fb800e22fa041c0831c1d03e62a1846704fa0e2c86e40f38946110421540f18b0e292206ac635189502fe31a8aa08177104c5e140b580621bb2041c2a51a5d01fe2058383057501f62198fee80db01b449d4079a41a17f2036c01500822614041897d00fe01b417580150082020c46e807d00da01e425f8413060602d477580af815e0df205ac0150082020c46e807908260c0c03684bf00fa259454d8faf015f2d4c0ec408380fa02ba03fc07d130e261431d88ef002a0104841897c80fb01f40418ec511dd01f603f807c81072614333807f15b225f203fc015017602d405f807f010503360078db9116102fe08e812503762a6a05ac985019a02d205dc8ef130a18b460185a8816b38a403d40af8c76261a01fc125007d02b63338ad881030ae432b407f930a449c48a83691b7601ea03ec01500da010203dc62d0b5101e6207893a80db255c4be898500da415c4b2406d92fa26141ba85dd0246156c39e837c80172a344c780931391001e88e8d09000e201400587ff029634ec322880e8017002c03c806d00fe004c03e807b03ae049443e857480ff3574447407982961cb4040807f015a3e2407c8078815b01f40408897198e16ac44385af00361d9a03cc08100fe19647c480d5119101b60058007101a052c39680071016056c03e8081198e01b4404400b800e01f40408d091ac2202a003c007119e050c003c1550016023c03c8007010201ec05683b903ba3d02056c07d01020ee48164079800e002c040807b00fe034c2018079015a205c41a83f1214a3d240578857066242ec18980f2815f020403f872b0f4221346818850815b061403cc07d108a4a3441c40078016005403c8007102e3e3c4094079908a3e3c4124007800e16bc32280791d8a215a03cc8eb0dde02ba003c00703ba001c05686f500f601fc03c8f2f080607f41178f391e5a3ca42c24079817601e405a40bb87e24b0205ac83907da20d203cc07b00fe01e2056c1a5000f002c00382cf05a203747ff400780fa01fc80f80ad00fe01f48108007115219dc057c63508e1001e03e807f131a002c00380af203502b603e807f203e2634056872b09f6406c03e807f036e02be2e2901c815b002c3708507131a3e14078871909b212dc057407987723cb2005c0bb015a01e4321807b010201fc79880fb00163d248f987d28017020403c807b015a002c7ad81410385002e05d80fb015a01e4321808100f60d747a4808100f6190c4ad8f0f00fe) (q (ReplayFast.packedGroup 6 0x2f4a04cc6e100b744742d440538e9247f412286e1065a002402985a9198609ea029cf0d0dc61b0436486e10dce103c6d283e9156e0e9c6c58b30806b44745ed403180a601ac002803d0bca025c067802f000e026431b805b0062019c3d8875106061d14207833e80631b9c0198031006a348c0af8cf680b71b8c37086e705aa02d488e8cab0482016a05ac6e10dce06643718d89049632ac7868ca281330aac029405b8dc21b9c0cc86e31956016c04c9071027102660198ea080b71b8c3708da51955014e37086e7033201ac002803d0bca025c01780070dc60adc004830100a6062c96a87510e8a0ce416a911d1956016c10f90712141014e389871700a6087488e88da80a71b8c37286e700a6059c0b2854f03c20b5405a8d04807b077c65b803d0346334203fd11d193d00f60ef8cb7013233640028cdf0dca1b9c0b2803d19d613cc03f84c701d900f604b800519be001c04c8cd901be077c65b86e50dce059401e8ce719a2033c36086c90c6e160420883af197d03b60f08cb280ff33440ef8cb701be00bc0038cc50602001466f80ed012e1b8c37287b70a420b543ea807f24a63304311838d197d00f60e684f103c232cc263803d0875037e04b80cf005e001466f86370d1e1a046754099812e12340674097805e001c37186e10902025c662809919b2037c660864b0c162dac7228cb281bf025c3354099800a025c66f848319c5025e002809701321e747204099812e120437186e508ce00140038dbf005e1c5c2108e4521aa35cc6878d9d0c162daa04bc481005e001c37186e5090a025c6db84671c8a1f9c0bd84bf19f636246e483050d1e2d4a04bc485012e0aac0b54097805e122424086e30dc2192c6d0860b091212142408c430f322fec71686e30dca119c25f80991c8a344a017c00500d637c466685e50dc200bc04b8de3034603e204bc06b1a560a946fa402f805e1d2c5fd806b012e34ac0c98df4812f062c03586e30dca1b9c8148165039a037c68080310eae025c6f484bf08dd037e0c586e50dce07840b2402f80d61b8c37286e7005e37a406f83cb1352019c96a8d8f1a0200cc0c58d2b1bc601fc8148165015211ba06fc06b091237d2003c005000e0a7c7054007853e0a5403581f10c3e1b8c370864b0902378c6c980070d02385202dc6e10dc632ac37287170dce35244158e0509d60e1a003c0350dc21b9c3478199060a1b8c37287b118e2092c3a98cab18c21f5c3748d750a4900162488007024201ac37186e10c96182c02d8ccd1982037c66c84fd0c32187c6758cc518862dac3cc8cb326d203d446b854719b612fc0028e431991037e6608ce300d6333406786e30dc21b9438b846709ba12fc1b382fb196606bc16e80990a5214e40b887590412494c06f8c430642331202dc121019e016c6d084871b32075c02a8fba80b71b8c370806b0c96182c30f8619000e016c0a181d71c8a015415280011a55050e06780070dc61b84325860b0c32187c02d8487040236dc62191fd0e92055202dc4fd00b601ac6fa8e4d1b8603a4182817516d61e649298d1326d203d446b8e450a8e38e471684bf000a13dc6ed814303ca1ed20f8c29f19a1057e0d1826a800f048437186e50922033c0038cc11b42121c6cc8421212e3eea003c1f10dc61244067861f0c3213f430586e5000e057c2a3846701ea07dc100c06b199a121c6f4415f819e07c4305806b0dc61b940af8ccd1bfa36b42438e7b1bd247f426e8421212e1d2468085b51a55057e25f81f1019e182c37186e502be11ec1528001212e07de0fb8487198a2dac65940019a4a2dac00041f79b6e2dac685415f80d6048475880cf11ae39140af8db7090e33120afc60b04422f1c3cc91fd26d21d240aa8cd919aa33ac66d841709ee12b488e86e10dca093c2b3858f196e057c551819b1975055637086e5090e3dbc71985990b1e093c636400780d607c424886190c3e182c6718df51c4239346e180e9060639ec5b592532382344c46b8e3909ee05540038e490b02358a0d7c0cf0dca06bc81341f18dc21b8c248864a83bf0a946714121855604820ebc6e30dca122c5b94121824205ae70286e50fcd04e618090b118e104866688491019e121c707411b971a19bc5c541019d7e34ca07cd11d00d902de38986e10dca1c5c373816502d501ae09c863303ae1b24370806b056203e408080b7045a046a07cc1390c6e033c15982b11c160484668406b80d6075c0fb8341081101ae158813903ae077c70082d50d921b0c38986e10e2e44743d683e300d60b9c1748d05042608440f882b3053633446c9860b0dc61b843728009061a088408786370f3203e45fd84bf0fdd07c610081f084231b8c370821084271b8437283f1176d080631b813883e31b8c37286e7019e110c70284670abe07c47bc808283e31b2453583410e2e06fc8b5815883bf44743708e010dc61b0c389871716761eb4598806b0bbe2ce20ebc1df030e04e436481d683bf1b0436481df062e0c5457341df82721b2437286e701fa0a2412382130aaa11f406f41d785620ec209cd11d0dc204e415886810e3a38520e8c1250105061633b8184838732843378ca2830b19c46534139856604e20b5c6a1043904e61588cd10d5a191c70580cf02431224707411b86963802067c1210236033c3228273038606140b58139255e) (ReplayFast.packedGroup 6 0x19c019899f0c6a26b46e28645077226c47568996806700cc6b680670e5a120400a818b0c6a1bd472c81bc80e72ef442e80670e5a191431f8e5917822eec56f907102b500ce039812d002a062c0b280890b1e3e7c1dc863f06f20d4c019408980e6019c3968e591bb22c22039c015011201cc52740898ffa019a039c0150129019e039864500cd01ce039911d178501ce90a80670c76447400a8aa71366019c3468c810176103c181807318a204dc85780ae80e7005488e89b31902322c20780bb06060ca42ee8a0916f22a9c0398a2b04961cf40a84073802a26cc20783e9154e177444f82d501060ae432b8d0323860fd439087550b9606ac0e981d5026a031a033c06700e62ddc5048bc080e7019c00a80731686267c5348355051e3ec40928d6d03f101ce03980670112025e207807b0a361b12044ca09223a2de2039c067020a28245dc406b954a18d47568aa080cf01ac0398067002a022404ace2314d102261a98e231bba3ec40928d6d039101ce039806b00ce00545278adf163e2c74762840f0826273c1f4832901060ae491f80878c6a2c6a041c3e107ca0d440d580ef06ed01ce033911d1642388c5e1406b80ce265c711899e80cf4474033807313661bdc03583690efd01ce033911d136601cc1f489af0cde1c9437786351359019e039911d00ce02240438bc313d2020c1f48bbf0cde1c9435b8fb1003607e2043d11d06d2025463c86f7010d0256044911d00e60da420783e907ea0fcc1f183e103560ae4041889f191619bc32b81d301761acc2f385e9026a04a419a86750301020e1b483e31ff61bdc0414089802a29a488e8aa70dee0da4043c40f07d20f8c7fd808387720ea2033c01500ce3b14534406781064abc762806681073b145e14073802a2a940398a2901064abc63f4083a23a48b2039d11d191a01cc03dc649019d01ce5e0911d191a0ee40398cb920c901ce88e8c8d0772120416a8c770dee0da46428c890d0219dc10b8f1520160e040fe818b02fe2d9c87680731e8a14540a78ed280d70ee44d940678c7e2eea029c0010ed5014631d8c80809b00546ea8aa6807b005455392af145500ee32080cf04ce01ea01bc641019d00ce5248b18806330b46428685189d00be56c8c8a800b09542f685ef08ca05a2000c001092a001400091630105001615a80008007120c06740018002191c0024001805e033c0198001000a00c42e88002806301ac38987170061000601780cf0066001403587130e2e0004018c0310d6100060018089005e033c01986e5000613fc152848700d600dc69b8d2b09ba44c43f38c930c1600047e04037805e033c01984870dca1b8415286e3050e1b9c7c988ed1d42162401b81d703463812019c0330006174401782a5196e334437086e5034623b201bc06b0e2e01347e74033805e033c002806b0e261c5c3588cdf090605ec66c402f99c6000c03586e30dca00bc6fa8e2d08ce39142108581097e344c84b90d51ac635040298da0805f01ac6fa800501c6000c06784851c820014017869d1c9a38e427b841708661c5c27480e90b02358c18280371c1e0aac14f8da11b86088407287f903ba3602017c0cf0dc61b8437287070165000e01d8067019e00f4019802f000a1b8c37284fd00a214dc2a084670006121c36086e50dce1b1c2c282a5033e34dc814881a80071a7436086c71c9a16140cf8003012d0146002802f0066019c028869d007a021c726803b09fa025401486c10d8e16140cf9269012f1c847104087819e1b0437086e50d8e121c47682a5010e161204ac63308fd021e0cd8d3680a3021c033802f000a1a3403586e30dca1c5c23384dd084212fc1b3909721aa01447e081af1a262d4c17e860c810f019c067802f0a1e001403586e30dca37d4100846708421f9c20f853700a206ba01dce4900d637e403380cf006600bc00286e30dca121c717846709ba1f9c25f85371a2a00ec6d14067892200ba01ec005005e00cc01e8d6e8077073c01d403d807a14cc29e80ff079900f637186e10dca033c03380870a6e119c01e8e0e80cf1c4c38b819703a20872029c2dd031900f62438e0480671b043638585005e00cc671806b199a001437086e50e2e1b9c1528cb70222366c1c88cb305f6330416e859702e214f4067403399a2066c7708ce2805f00cc0178ce2806700bc7208005000e01ac00287130e2e1ac4017848502f638b2017c6c10d8e1e54017800519be1c4c03587170d62191c067803182f61e72017c7130bae00bc65d8cd1033e001437086e5019100be0028489000f191c06740058d821b1c0198053033e16140198053033e068c1db818b006201ac002803d0bca00bc0038067054a39046e18d630d1e393475f841b1c41019e03585e51a4a028468e841b0201014e0178005000e019c6df8033007a025c37082ab00a63672033c097019e18dc01780310d1e00cc01e8097000e1b8415586811b92369c029c13f071a07d2019c03100d6001401e85e5012e033c01780070dc61b9437382b70c6e014c019874b17f602dc0e68083072207842a78d0505aa0252019c005000e00bc04b803d006201ac15b80cf0c6e014c2f287130e2e1b9c4d480671a0a00cc135821c80a701ac2f2818b25aa1d443a2824500d6179402986e10dce00241808337013202d47868a74816b1b8c370869b255e)))) (q (q (ReplayFast.packedGroup 6 0x4445c83e907ea0fcc40e83e307c20edc0d582b900da0cc40d387430b5a0b8416f865701ce13bc0988127083a08940c040c3a08e191c1c540bf94122e1205dc40f169202ec022808e81770fa45a483f116620da41f181ab0022325405d917d18c502e60638011008a318c33380a917a606fc0e081ab117a005455b8efb081e2cc41f48cc70366127c1638158804f004438688bd00e61cbc61f8ca9017200740d5921d223e16a42a885ab18c616bc0538766803b054c61f80c3017e32ac6548011117a198490e85a906d2029c1f391af002a1f9400e8027048e49ba05fcbd304de00441b483e307d202fa061c01117a6031c06183e907e20f8c1b48b30818f30fc65480c718c60c8c6b640c783564a7400840c380ae32ac61f80bf8f1a32a205dc5c31b2d02d60e680b5170a388c5988049016f318c09b804a816b00444da8bd307da06c494080b3802a2ada057c9db06d21c340dd8cce81232ccc0fc403fa4c60a3c122803e8003000404840a5800204f2050c00103590266000915c812b000429a408980023bda043c0011d3901ee000876e80e70004160406b8002448a033c0011841015e000905080a30004061404d800235c201ec001227500ee00086de805f000436c8364804700048a181ea803f01140094011803e18fc00f80110076000402680cf00222eec00f802f007a2b7c37880230a2e146c5d08bb90e5a3bdc5a183f711622efa017c01100a200bc5e040518022007c90c8635177900f6008801f077219145e08051177a01340678dc5077e2ee201dc6451781004600a8011007600f454f403b802a004400f8645154a00ec33880be8077004400f80bf0dde0974008803b149e007c3228aa507723ee400f86f700220fa41f68f8314b900ee00a8011005e2a941f886f1027500c633787348023388c00f8645003e192400f8011007627ec02b8c770062008c067917701e2313a02bc011007600c402b841306624ab4122801f13f61924067806700d617e435c807321f6218a039c0d5003d01ae01184330882110c60f87cb1425019e3388e3d0886063a02bd177004500ee008801f0076191458f403b803e021c01d8b17003e19c43248ded019d00ee10680228063388c01e806a802300449578e2300ae004400f806b0c52007c04491fb1635004600880310076008c022803d1c4601ac0338013026608541be8445048a3be4613406b80ae2c62033c03b0046011400f802f00ce0dec6274067a136004202fc595019d00ee01880231412023c4ee4031807a00c4511801f0e5a0144512802f145201ec000867100463ee46f783ed140e3bdc4ee4031807a00ec00f86490002007c3968023019e017c01891231dee1a7c201810c8063033c02f801f0c8a033c01883f1163e2bfc2578b1c8063007c30d863500623ee47118b1a80bf017c63e8c2900ce19842578c7e80cf2c641f8801f02e6079c5b8401192d6007c2078a0907d20fc4008890b04ae19f44b4405f8046007c396877700a62dc202bc03d00ae28245b8405786d231f40288dbb18f5014631a801e809b192400f403d8c7e007a01dc7fd003d00be322801e80530294273401fa23a00bc00f8c2f00523204011803d088a00ea01ec02919023944645403b808a3142017c015154e007c6178029190228ac125837706fa1aec09285fd086611142bc8c50805318ec646801f007630ba00fc03d191a014400f8b7900462f0c0148a2b0eee01aa014c01f009a2de200fc023007a323431d8c81005e228c6458067029a18ec00f8c5b0052015c02a8e9e80530004054865f0e1a01cc8b5838900bd007e0a6802b0052007c51786af229a395a039cc5b115e11b2033c14d0a663a5201ec03d1902322c3378023023a28ac8f68bc2807b008c033803c80d70054553406780c6322a017c00100463bdc8c78c8080474474033802301322c82011c095223a019c646889f136601ac039802f185e28244d5802318a204dc8238fb11f5e42bc7b0843f008610e435d86b71902033c00b862b256e322c38e800f19d222c418481a7249100ce28b80ce8047019c88e8073012a32340198ec5004628aa017d11d00ce228c019802f03723f4a017c095223a019c6468073014232047628a2b0cce00ba050d11d00ce26cc0358c511f5e091482384330066198c32081630c11019e05780730066019c4fd809501322c7c39686490c6a3b140678b1b095202844e740af80e600cc03389fb012a026458f872d0662273c31f8b190c9218d40678b1b1f2202862d28aff00a62b2a04cce2300e501ae00a803300ce447455389fb149e02540358072812b447400a8645154e18ec88e80330c8a320445189b3012a06e45808c51026e4114003c443000d02563228073223a388c5904073802a29a488e8bc30c6a01ca019c033125e0254711890a812b00cc88e80670ffa01b2049c443019d00ce88e803281132c6431c8b1e80670224019807a811300545538bc3136604b45048b791bb22c84025c40f0096074a019c033012a019c0248033223a024c6408089013204b47508a2a8127022404c812d1f6a00cc88e863b191a022404c812d012a30c461781d90116024c515866519160be41bc82b90d76003a04cc0150066026204ac033002a025404cc86f154d02560c58089002a06d40198481223a03847ce8c50811300cc43789b28067) (q (ReplayFast.packedGroup 6 0x74008802707ca3dd41f182b905920dc401b85dd00fe199c054803d03c608342758a2f23662a72013c01f004e011c2e98052808f007c013804f00ee007401b85dd0e1a021c008804703360ae403f404f8406240c051804f00f6083c449850907f9011e386801f010e0fa4481804708f6031e02d8f2b233d009e00f8049004d01ee1b483d91c3a0bca013c01f0e1a01dc00e80270cce02a400a803d03c6083427584e7153a127c0cd82b91a0600da013c01f00ee00443868087003a031c00f820d00f6009c44986d106e206242c240c786d20f9c01b82b90bba01fe32b883b03d501ee103801e804f1b7400f870d00ee0f9c043820f1c8611d423e864a803f004403d801f00ee007401b8027035a39f403f84a5018e056a03fc5dd2351009e03b801d006e177403d8027003e01fc0aa84a5020e1a9c1b491a507cd041e0aa84a500ee00742ee86f12356084203dc07b020e1cc2013c68d0416007c03b801d006e19bc0138efd2435009e01b866f00ee007445285b10d1a0f941f383e906d21c9c3788026803f07fc100873100a6007c90d42118d7e154402280d483ff07fc00fc1ab003d07fe0228201035607fc105c73100f507fe2d881fe840306ac083801f243616c402281ffa2fa059a00fc037094a358494e801e8103005401740778e1a047431d8011040201dc01b862d00b63cac2f1921d010207fa100c62d002218ec01b811d00b63cac6bf820083ff1bbc0ff42018bc61bbc32b82b9009207fe0b3919f0aa20fa486386be83cb18b4795414783ca4392083c05301521cac0d681071206088c0ff8147044e3dd451781bf0a5507fe0ff916b120602a4083811d0cce13d461d84e701b606fc29981e30b6612c2082c1691c4604120ffc0530e5604ea0fec6a70d760d4435b80cd006d02ee05d8e990e4507ee14780ff0202417c07241f781260072077c28f01dd013602682cc83e30664019815e83d719bc0aa41e5a1d6168c81740d3a2da034a042c6fd010906ee01781e5001603840ea840f03560fa41f683f1037604fa0f2c1e503d606620f2d00703c907ae0178ec501c50796008802f01c6045c0f281e79d8a06620f2cd83228e18ec3238633003a000c71e805a819f147406741e1890a033a0efc487019d075e2c780ce83a3146c06741cf8912033a0e4c587019d06de56b81fe80cb01540fd406184720182012c02500c9041e3308106815b198c1714061850208ea026c5f7052d00be0178199009a04fc5048142805f00dc0178011003a19bc8df84a5015a057a017c62d005e00dc02d815f243a0042017c11d01c218ec0188143005e04fc03083ed07a61c92017c143005e404c09e402f806e0da4017809b9b76016a017c369013605cc2f581b7199e30e401741c38c5a00720dec62b00b506ee73e813c809b00440a1870d0cc2013408b81bb1fae04f20ddc1ad00221c34330804d02761ee408b84011cf904be092812f1c9603e20dcc01502bd06d67c880ce8367110406741b1827a04fc0718eb3028506be28a80ce835b0fa431981a780b6219c01b419f881a056a0cdc3710615064e31d801c831f103c0fc417588ce437a09dc63b027300dc8ac801c80cb00ac03240c79c46059201bc13b006e0124063801b027104ee0ba813b112a3b1467c4175912a00540a58734818f33e40ba8e84806f00447ed8037018e05d467c917d0356063c1f483ed1cfa40120c7c40f19f1031e7d98cf91fae04e201bc6eb19f200dc0c783ed200a031c0c9801c818f2254125920d018d064e67c8037112a18ec762813a818f22547ed824b1d42031c2fe85670395063e67c8895058604ec0a5c63b255e007201bccf9006e388c09c41358c5a016a01bcfdb19f200540c790050e1a021c09d840f19f21cd41b482d5026a0fa41fa83f307c606ac8be8cc70b6e104c19a814b0456064c20b8a550f3e12b4267843f006e00720c9c21504c603e20c7ca0919f1009e88e8026803b447400e40c3a23a030a08dd11d0235002e88e800a819744740654061a23a0182081d11d0205063688e820a830b44742594181a23a3ef20bfd11d04f905ee88e85ba82eb44747ec4173a23a20c20b8d11d103d05ae88e8b4e82d344745e54167a23a30920b2d11d160d058e88e8a1082bf4474546415ba23a2ea20aad11d188d054e88e89a682a344744dd414fa23a26220a1d11d14e904fe88e8a62827b447452c413ba23a32c209cd11d167104d688e88cc82634474575412da23a2c52094d11d143d049e88e8a42824344745184111a23a27c2086d11d1041041688e8b28820344745b240ffa23a278a07ad11d171903c688e8b6e81df447442d40eda23a2162074d11d13ad039e88e89a081cb44744ce40e3a23a2722070d11d131d037e88e899881ab447463740c9a23a222a063d11d18da3ebc4dc40bfa23a05348c7801c8177447459c866f167502e688e8a430cde2902018c031033102de1ee902a816706140e140858e1a0da401d406d887e033a013cb3b16721c04583401d97a602cc0428027017e00744da8a3700da25f41b480b599722d8a036c12d07f1009e05f801d136a009c6cb8e851662006c05b4027803a02d44da401d817e02ec01380450172318c00e80a900a61754106861500da10cc10a4027817e02ec0138cab146e0b0c05f80bb004e32ac51b8ca9224e2cc41b486fd0cde) (ReplayFast.packedGroup 6 0x8400d80cb01be04c41fc80e88037006c005800506a600b40c2929f032500b66ee800a8037006c01086a7000a002c0c08ddc8043006c0058375000a00840c2814b031900861b4801b001600140108111008a00ec0168cb91ad100ee002800b0036008402281110252053c093863b007602ac061403b86d203e420783e91aee05b401d8194808b04a409383b701f23e7401dc64703ad00b607c812902e204842cb819500b2103c20985cd0c9a07b41f984f101f5008600d800b005a18ec010402d82a20fe401a401b803600b41b4868d00160dd401b803b1d4200740f2837d192e1d0a01dc0050d4205ec0c183b7141e0b0a016c02d010e03a2016c00b004a00ec0168005025a424400e402d805a04c201dc375000a388c0bd8ddc804b037c71180e680371a3405c801a8047059c09b8152803700dc00580050252061400d805b029e05c41e38fb1208a0df41e0835706b2010c7148417022205043d3924903de0c24206401b800a002c0c28129003603a41b48289048e028c07c401b800a002c0c28ddc801700540a181bb0b5e038c742813d06d2079c05a8005037616bc3dc80e101f21a8432681d9022e022c005888900fa0042002c557003610cc0338d6d0c76469c01283510036008c09280050fc216bc1bc8015027a3a140a1402580462b6c01287a51559009600d8065004a049456d803b008a055c0a281f10412006c02480050fee224c0fd4045804a006c2ab8023024a2b6c00285591e26005403881f10b5e377405d403b80462b6c00d8005008a03e40fa803a808b006c02240658036009456d854302fe085c022c04503460192022c00501a63a22012c01b008a001401b80250c760574092807503610196795887280773f9c874819122c63b32012c01b004e18142ab4023800a2052010cea10039006e6b6863f0c92155c28985590ae6001437a801b0c9200842c291d501b618d4898402185161924345401b8c6a156469f8649002a1bd400d8025032e465a00dc6490c7e0422002c0230c7e25d46b680210046469c01d8023002a058400d855900ca0214481800480cb008c0328015024a155c22a807700d220fa03bd163096a071a03ac28f01fe05ac76280f480d303bc0b9403b9ada156401183ef0a12469c01d854d0ae6023421082031f8500ee0328023030614ec2ac86fd00760d440928015097a0de40b940658c82008e00a81390aae01dc01187fd2465008e09c80230e1e3962011cd6d0272155c03b80650ab2006c02a814900ea023c37e80230c920ee4289845100d225fc3528281030e14348f98407062e364203bc0d709aa123405240758ffa04e2033c0371ca20072030cdd50039014601b84a50f72154488f81ab1c52016c31680b7003900b631680a6804f01e40088061004e00b401b855100a204c409a8dbb06a2380a028c047005a00dc04a88a100ed011e31d8078805b0da401683e307d201e431681a6805b011c1b4870d00a200b2023c1c103560da403080271206004403c8d5324ea011c663849f015900b60e081bf0356018401380110002240c03c870d00ce0e5431d8731198e127c056802d00ea39940ac406783560054023c00100ce00dc0088061004e154404a911f02b6057c023815480c300044818079000a460403c80bf048a03140008903000a1824232903d00c20f8c0478207193901860008079017e09140628903000a182423281c1006e00b481e863b0c5a016c795806102f2090a002c6db000902fe00a80790c7602546b6812506fa050c0cc82c3221e0fa46da813d07e2050a03cc079003a00040a640b7888a0e6442184cc814f47ec02d40798022029c0dc8095000200740e580a704960df403c81250ace35b40b340a7803a00dc04a84a5014e092c681837705721af41a8904c814f00dc252801d012a029c71d8114815300540a140a7894a4874681805b100e0b6c266863103650256000801f012a03a41b48037002a038c0868dbb00b6069405380f9020604a4051cf9d0c6e075a04ac001010f388c088407f803a18b4320805b0066486202bc715000202fa027c40d07d20f8c1f081ab00220ae494a404786d20cc416183e907c20ae4704801d0c5a016c91f8036804f000409480150f72009c06a81f90662011c00e824b1b1604b41b4866d00020b0c0944047826a0004094802701aa19c48f681f8804f000409480150f72004402b863b002600742d8802709924a7a013c001002204a494f83510d6e0b941f1401f811e000601b8027003e011c05b8011037e06ac386808700020a642048e1d1e3e0c84712932500fe012416a83c7009e19bc252816f198e433485990950b7216dc0fc80c9066a21aa03fc01f00021c34043807b806a01de71186a68003009c02383db003e02dc0e0801103561c34043890300921bf4000807702aa4a7406a40018cce02a47778001157101de02383e900221e3400f8027008e0f6c05b83e903821c340438903033e031c194809503523d442884047803e012402383e105720b1c03b801d0e1a007c0438027002201ec01b81bf0356240c88f85dd0cb64a8424f81eb0256397a03dc0370aa24ad406a404780220da4023855103f2388c096404f83d6056c8098164808f01dc1b1802f004e0f7c1b48351002206ac00e80370bba0ddc88f82451dde00f615f8164804f007c386808700ee))) (q (ReplayFast.packedGroup 6 0x1c54022400d802e000c00580370542002415682b3004a06840ce806f01ee00ac00d803b000a334c23f8f9b21a63f8c8278415001900ee2018e4319e20bd4047402b804a005c00d800b000e005402380490e2a3fdc007803701ee15240d082b3055a0a841d286cf07d2390c683857505ea103c0fc802b000607241de8bc4805734a44e989ee804b005c0058007000a00ec01780451fee1c54919800f00560a4c01282a1006f00dc76781e12262437a01bc003039e44c4764402595ae005c02c81b700a2152401b82b7036e085c00b800700ae009404f835a80b30eac1d2836923b9015e10b8017003600dc2a481b7056e3b3c04f81e102e900ae00b8007005e3fdc0078ad7042e002c1a3800500360164015828d00ae20546cf402b805611fa02cc003004a01644b88e3d12dd01660e881c912c5015e0588c73042e073402c90d900ae15940e8891280b3002486c903121e23fa4639830d03d2042c279809d02460f1c06780d880af07cc0ed8d6b02ed0146068802b001611fa027c0c101262d1a000c4f900010136679800080971f74000404993f60002023ce59000101166ca800080871c24000403f8e5a000201ec6f7000100ee37a800080730f0c000403781fa06da019ca45094d007e00f898a805b024c71e400f800219240008635000243a40168e0d000a22140198ecd03be437489880db0a121bd40088147006a15840be811f001d00d60008d950e2a07140ee84e70f7500ce0008005005a1914037863f006a334c01b803321b900de2858688806b000406e91310c7e43743408033a1da00c6059809305ad00b6000802d00623b3473a8dc522c61572018c001001643a40ef90dd2262034406d8dc5043500be6e28000805b00046e28216804f01ac026402583ae017c009401f8002009400f801b161a0ee43228dc50c92318400981d1243e317a012c01f004a006c00081f907e218d47dc8c5c804b000432280010c7e318200fc001003e004c6e283b9000207e431a86451c462c3c33f8b12804707e47118b0f036a2bf2010c3b90001007e00a800703f20084711801e8043170c010800103f228242078b6d07d20da41dc8d69042d0086000809703f1007e0fc8b13149a3b14504840f139a104c56483e90652020c15c92b51621007600b8092803718fc00040178c920002007c0a10132465a005c6350001001e3228001800a000400381150016006c000800703020a3c00780f48017000400d8007022a0604147800b01e9001e00d8007002a050c0bd801f051e05aa003c0010036007400f8017000e00540184007800e006c1f687290b5e00540dd4017806e0084337813706fa008c1f683f301da3ec482389ab1ec21d0c35d80430caa105c39f801724164adc6e686b71a72399c39140238e4a1adc7d84021806e008c072401d800200740788a0903f1007e000801d801e002a00dc015006e009c01280950042006c50481008037006c00e8113003d006e00f866f004e009404a80210036057c080816306aa199438282b91e3a1a4a00dc66f00361a42013c025012a008400f81f902b605ac00a8143152e03e401b8553041a05a2012c2d500160094010815b003e02a40b59263049601fa012c0371142007a010c0150042009401f802e804b00dc010801f004a009c01685dd038500b6010801f0cde217a013c0370736016a012c037003e0084088801501c6008e136801080430084000801f004603fc010811b23da05aa011c11d003a007c03180368043015c013401f80020454000803501aa007c50480f4803f008400f4007802a04fa000c0010c76019a000c015000e050c0198111000205ac0118007006604440fc8025005a056a019c007002a050c01c8047006605aa01cc015000e050c16a81f901ce400c005816a806718ec030402d888a064a012c433023a43040fb4007800e0094504800b01e100960008007141203c2003c63b000e0072011c17b051d006e320803280030044000813b001d0006011800f035a006c1b483e105720004012801d006e00b40d5870d00e64a8433d84bf05aa00f4022909f0192004c01d818f03aa0fd401c8f5f228d011600781ad00360da41f082b9004a007401b802d03564a848be8721081d00f604881688047003c0d6801b06d20f8415c802d035600dc0009295002a00bc09d81530046074a00dc015003500ee0e9909e803700b40d58025003a00dc00780010e1a00bc002801b007601cc08285b1246900ee2ee8f99223e00f2016c005001e00040d68f751cfa00bc1f1835106f2006e0658e2302f5003e002800f006e005400d400f805a00dc012801d00020da42ee800f019a0ae435b83e707c206ac1f4818f081e039c7d8802f025e074a016c00102a200d403d8015005e00140c0804a804b02040168025006e095c09a4025806e0dd431d801b80360092016c63b06ea00dc0168369015e026a016c01b006e0014012c0d503f2449c096401b800200bc01281371bba07f41bc400b8016009c00880790cba198c002801b002a057c02881988037002c03c80270cba198c01b8095000a006c01680d503f204b40b3833106d2013a016c00b011e00860108133006e01e41bc8f9d06a2075c6dd81bc8037002c03c80270cba023c002801b03f248ac010c20d01f1006e01b8005041a03e4893922b01a9002e002800b06ea) (q (ReplayFast.packedGroup 5 0x5c00e4011800a002400080130ec6005c010801b001a003c00180eb12ba092c71e802711c50026004801f000a07e400b801b001a182c0118010803f004c5f48002801319fc00180250036008400f91ed001a16948098009159d007e002801b001a07e49158ae28027001c00b801303ae006400b801303ae007600d800d001e00b44878fb880330034007802f1225004e0028007001a182c0fc801316260b5c8094013800a07e400d800d0cfe00467568b0c8007002c00980050022005c007801b000e01040eb8a93153238f40019218802700140088017040a003c0eb80408023007400f800d000e002c00c8033080642f40088013138a0cc455d4013803e003401980348023007c00680330022100c842801320b6088400c90bd0602000476c800b000e0b543b9878f23fa043c01286812205007e003800b0036003400e801f14a600a47568ab2803f002c006801f00622aec0158035804a467a00fc0050042005c04980f30112007a018c0050026004400c80010036007401080170062119c0448569003d00c68628edf211a4184198830104421dcc3c791fd1c7a043a00ec01d022e00fc0038a73001629bc90c88191d0d0076002801b14da07e400e800503f2003c020858b003615a4536402f9c4624e2015c05d07e229ca012c00d004a19dc3388007166d009601286770dd500a600d8007156900967118029004a19c400b8093005e075c015402f8ade04cc015c00f000e24e2014c00503f1009600d8e230ce2001c5e84001856a0002010c04300010066158800080270aac0004011853e0002007c0390001003601080008013014c4e840018036005c00680dd000a00240008697001e00445b980551755004600c80110006073c7644011a1be0784767400f807a0a842a480588013002c0038681001a13f4004800d005e402c14c8005002e006c0058007001e000c00988850021004e00b8005005e00240098003001a0a6400d800b004a15ac86c401380da06bc00940258126008a008c43309c602f402780312205002600682990012142c2848a5a8013003401780090022006627e800e8023003400d8017000a157c34b850f039e00440378cd28023036c2818509002200d41384009801a00bc34b818b20160a6400280dd002e006c00590df21b23844233828d00120c340268715004a067476780190a0600a45b94019802e001400d8467001a13b400387a509ba43bc00c8f42804b00147f4811904421f9c829400d802e001c006802f1fed003601580250316005c005800f006e03dc0ce82b3055a0a84004800d20a63fa4110804b009a046438a803b21b10036007802f001a) (ReplayFast.packedGroup 3 0x5c00a801b0016000c0008007001a388c0024003801a003c0018001001225dc9158b2a8013003c00180010126002410a89108013388c0034005800a2c3a003c00b000a00840fc80010006011c0078ae5245624d2000c005003600340018021002e001c00080130ec600240088b2f1626176c0498de70be62c1403589d48023002400080130ec6001c010801b0006004400c8bd120e201ac4f74011800a000c00880090026001c00b801b003a318461e813300da15ba00ec0050012001c2ed801903f2379c5d34019804a404a008c009000e0062004c0110012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38681 : (runProg 6 (evenMask 217) (s38681,get4 s38681 0) p38681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h80 h84 h94 h96 h99 h107 h108 h109 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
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
  have good : Claims4 f s38681 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4064,(R Z7316 u108 108),(R u1 Z4 1)⟩,⟨(R u71 Z748 71),Z5255,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1600 u96 96),Z5687,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u116 Z2589 116),(R Z6534 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4561,Z7597,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z945 84),Z5360,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1818,(R Z5826 u109 109),Z1818,Z1818⟩,⟨(R (R Z2872 u117 117) u127 127),Z6756,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4797,Z7790,(R u71 Z370 71)⟩,⟨(R u7 Z1135 7),Z5457,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),Z6058,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z6896,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u107 Z526 107),Z4896,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1322,Z5570,Z1322,Z1322⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z6278 u108 108),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3430,Z7089,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4248,Z7342,(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R Z5285 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5710,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u99 Z2651 99),(R Z6586 u108 108),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨Z289,(R Z4643 u109 109),(R (R Z7648 u28 28) u108 108),Z289⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5392 u109 109),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1873,(R Z5853 u117 117),Z1873,Z1873⟩,⟨Z2912,Z6801,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z431 65),Z4820,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),(R Z5486 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2053,Z6108,Z2053,Z2053⟩,⟨(R u63 Z3231 63),Z6953,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u80 Z583 80),(R Z4989 u96 96),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1377,(R (R Z5600 u96 96) u109 109),Z1377,Z1377⟩,⟨Z2308,(R Z6386 u108 108),Z2308,Z2308⟩,⟨Z3506,Z7137,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4359,(R Z7394 u108 108),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),(R Z5308 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1724,Z5745,Z1724,Z1724⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6674 u108 108),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4695 u117 117),Z7706,(R u7 Z311 7)⟩,⟨Z1046,(R Z5413 u117 117),Z1046,Z1046⟩,⟨Z1925,Z5974,Z1925,Z1925⟩,⟨(R u121 Z2949 121),Z6834,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z467,(R Z4841 u109 109),Z467,Z467⟩,⟨(R u84 Z1209 84),(R Z5511 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2076,(R Z6154 u108 108),Z2076,Z2076⟩,⟨Z3324,(R Z6995 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z631,Z5198,Z631,Z631⟩,⟨Z1436,(R (R Z5629 u96 96) u109 109),Z1436,Z1436⟩,⟨(R (R Z2451 u109 109) u127 127),Z6432,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3635,(R Z7211 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,(R Z4443 u96 96),(R Z7542 u108 108),Z141⟩,⟨(R u84 Z903 84),(R Z5336 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1756,Z5776,Z1756,Z1756⟩,⟨(R u126 Z2813 126),Z6730,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z334,Z4772,(R Z7745 u28 28),Z334⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5436 u96 96),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1969,Z6012,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6869,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z487,(R Z4864 u117 117),Z487,Z487⟩,⟨(R u121 Z1265 121),Z5535,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6216,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3382,Z7040,Z3382,Z3382⟩⟩,⟨⟨(R u80 Z689 80),(R Z5231 u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1495 u94 94),Z5657,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 Z2516 57),Z6492,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3752,(R Z7248 u28 28),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4083,(R Z7322 u28 28),(R u1 Z11 1)⟩,⟨(R u80 Z791 80),Z5261,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5691,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2611,(R Z6548 u28 28),Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4577,Z7606,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z952 84),(R Z5369 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1836,(R (R Z5832 u109 109) u117 117),Z1836,Z1836⟩,⟨(R Z2876 u127 127),Z6763,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u1 Z396 1),Z4803,(R Z7814 u108 108),(R u1 Z396 1)⟩,⟨(R u7 Z1143 7),(R Z5465 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6068,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u116 Z3115 116),Z6904,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R Z540 u67 67),Z4935,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R Z1339 u94 94),(R Z5581 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2254,Z6350,Z2254,Z2254⟩,⟨Z3446,Z7101,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4288,(R Z7349 u108 108),(R u65 Z32 65)⟩,⟨(R u1 Z825 1),(R Z5289 u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5726 u109 109),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u116 Z2694 116),Z6608,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z293,(R Z4659 u117 117),(R Z7656 u108 108),Z293⟩,⟨(R u84 Z1010 84),Z5397,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1888,(R Z5858 u117 117),Z1888,Z1888⟩,⟨Z2920,(R Z6808 u28 28),Z2920,Z2920⟩⟩,⟨⟨Z446,Z4824,Z446,Z446⟩,⟨Z1182,Z5492,Z1182,Z1182⟩,⟨Z2058,Z6124,Z2058,Z2058⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z6966,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z596 u108 108),(R Z5013 u109 109),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1390,(R Z5606 u96 96),Z1390,Z1390⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6400,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3522,(R Z7159 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4392 u109 109),(R Z7508 u108 108),(R u65 Z64 65)⟩,⟨Z873,Z5315,Z873,Z873⟩,⟨Z1734,(R Z5761 u109 109),Z1734,Z1734⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6690 u108 108),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4711 u117 117),(R Z7719 u108 108),(R u7 Z317 7)⟩,⟨Z1054,Z5421,Z1054,Z1054⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5982,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2953 121),(R Z6840 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z473,(R Z4845 u117 117),Z473,Z473⟩,⟨(R u84 Z1221 84),(R Z5516 u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2080,Z6172,Z2080,Z2080⟩,⟨Z3351,Z7003,Z3351,Z3351⟩⟩,⟨⟨(R Z650 u109 109),Z5206,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1458,(R Z5635 u96 96),Z1458,Z1458⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z6446,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3661,Z7222,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4459 u96 96),Z7572,(R Z165 u20 20)⟩,⟨Z907,(R (R Z5344 u96 96) u109 109),Z907,Z907⟩,⟨Z1760,Z5781,Z1760,Z1760⟩,⟨(R Z2821 u117 117),Z6737,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4779,(R (R Z7759 u28 28) u108 108),(R u7 Z340 7)⟩,⟨Z1105,(R Z5440 u96 96),Z1105,Z1105⟩,⟨(R Z1975 u110 110),Z6020,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6877,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z491,(R Z4878 u109 109),Z491,Z491⟩,⟨(R u121 Z1274 121),Z5544,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6232,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3388,Z7045,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5239 u96 96) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,(R Z5664 u109 109),Z1553,Z1553⟩,⟨(R u57 Z2525 57),Z6502,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3757,(R (R Z7253 u28 28) u108 108),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4116,(R Z7328 u108 108),(R u1 Z15 1)⟩,⟨(R u80 Z802 80),Z5266,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),Z5696,(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2634 u35 35) u52 52) u179 179),(R Z6558 u28 28),(R (R (R Z2634 u35 35) u52 52) u179 179),(R (R (R Z2634 u35 35) u52 52) u179 179)⟩⟩,⟨⟨Z266,(R Z4624 u109 109),(R Z7619 u108 108),Z266⟩,⟨(R u84 Z998 84),Z5375,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u116 (R u99 Z1850 99) 116),(R Z5839 u117 117),(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z6768,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z415 65),Z4808,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1149 7),(R Z5469 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2031,Z6084,Z2031,Z2031⟩,⟨(R u126 Z3197 126),Z6916,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z555,Z4952,Z555,Z555⟩,⟨Z1355,(R Z5588 u96 96),Z1355,Z1355⟩,⟨Z2258,Z6360,Z2258,Z2258⟩,⟨Z3489,Z7117,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4308,(R (R Z7358 u28 28) u108 108),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),Z5296,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),Z5732,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2698 116),Z6620,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z297,Z4675,Z7675,Z297⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5401,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1897,(R Z5869 u117 117),Z1897,Z1897⟩,⟨Z2928,(R Z6814 u108 108),Z2928,Z2928⟩⟩,⟨⟨Z454,(R Z4831 u96 96),Z454,Z454⟩,⟨Z1197,Z5497,Z1197,Z1197⟩,⟨Z2067,(R Z6132 u28 28),Z2067,Z2067⟩,⟨(R (R Z3315 u96 96) u127 127),Z6976,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z609,(R Z5033 u109 109),Z609,Z609⟩,⟨(R u84 Z1422 84),(R Z5612 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u63 Z2404 63),(R Z6410 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3547,Z7175,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4407 u117 117),(R Z7525 u28 28),(R u65 Z68 65)⟩,⟨(R Z887 u20 20),Z5320,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1743,(R Z5766 u109 109),Z1743,Z1743⟩,⟨Z2735,Z6708,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z322 71),(R Z4716 u117 117),(R Z7729 u108 108),(R u71 Z322 71)⟩,⟨(R Z1074 u117 117),Z5426,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1951,(R Z5990 u28 28),Z1951,Z1951⟩,⟨(R u121 Z2957 121),(R Z6845 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z479,Z4852,Z479,Z479⟩,⟨Z1235,Z5521,Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z6188,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3357,Z7010,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z673 u16 16) u30 30) u142 142),Z5216,(R (R (R Z673 u16 16) u30 30) u142 142),(R (R (R Z673 u16 16) u30 30) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5640 u96 96),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u80 Z2489 80),Z6460,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3670,Z7230,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4527,Z7587,(R u84 Z183 84)⟩,⟨Z915,(R (R Z5348 u96 96) u117 117),Z915,Z915⟩,⟨Z1764,(R Z5817 u109 109),Z1764,Z1764⟩,⟨(R u63 Z2830 63),Z6743,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4784,(R (R Z7765 u28 28) u108 108),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1121,(R Z5446 u109 109),Z1121,Z1121⟩,⟨(R u7 Z1986 7),Z6032,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6887,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z505,Z4884,Z505,Z505⟩,⟨(R u121 Z1280 121),(R Z5560 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,Z6252,Z2171,Z2171⟩,⟨Z3415,Z7052,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z725 7),(R Z5245 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 Z1560 63),(R Z5668 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2547 121),Z6514,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3825,Z7278,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4228,Z7337,(R u65 Z20 65)⟩,⟨(R (R u80 Z808 80) u96 96),Z5272,(R (R u80 Z808 80) u96 96),(R (R u80 Z808 80) u96 96)⟩,⟨(R u1 Z1668 1),(R Z5702 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u99 Z2645 99) 116),Z6570,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩⟩,⟨⟨Z270,(R (R Z4636 u109 109) u117 117),Z7637,Z270⟩,⟨(R u84 Z1002 84),Z5379,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1857,Z5845,Z1857,Z1857⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z6774,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z424 65),Z4814,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),(R Z5482 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2044,Z6098,Z2044,Z2044⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z6923,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z574,Z4964,Z574,Z574⟩,⟨Z1370,(R (R Z5594 u96 96) u117 117),Z1370,Z1370⟩,⟨Z2262,Z6370,Z2262,Z2262⟩,⟨Z3500,(R Z7128 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4319 u96 96),(R Z7384 u108 108),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R Z5303 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1717,Z5738,Z1717,Z1717⟩,⟨(R u116 Z2703 116),(R Z6658 u108 108),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4685,Z7697,(R u7 Z305 7)⟩,⟨Z1023,(R Z5408 u117 117),Z1023,Z1023⟩,⟨(R (R Z1921 u109 109) u117 117),Z5960,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2945 57),(R Z6825 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z460,(R Z4835 u96 96),Z460,Z460⟩,⟨(R Z1205 u20 20),(R Z5504 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2071,Z6146,Z2071,Z2071⟩,⟨Z3320,Z6986,Z3320,Z3320⟩⟩,⟨⟨Z621,(R Z5052 u117 117),Z621,Z621⟩,⟨(R u84 Z1429 84),(R (R Z5625 u96 96) u109 109),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 Z2417 63),Z6420,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3608,(R Z7184 u108 108),Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z87,Z4413,Z7534,Z87⟩,⟨Z897,Z5325,Z897,Z897⟩,⟨Z1750,Z5771,Z1750,Z1750⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6719,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z330 71),Z4741,(R (R Z7737 u28 28) u108 108),(R u71 Z330 71)⟩,⟨Z1079,(R Z5431 u96 96),Z1079,Z1079⟩,⟨Z1960,Z5998,Z1960,Z1960⟩,⟨(R u121 Z2961 121),(R Z6852 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z483,(R Z4860 u109 109),Z483,Z483⟩,⟨(R u57 Z1245 57),Z5529,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6200,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3375,Z7024,Z3375,Z3375⟩⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),Z5223,(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1484,(R (R Z5648 u96 96) u117 117),Z1484,Z1484⟩,⟨Z2507,Z6476,Z2507,Z2507⟩,⟨Z3725,Z7237,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z194,(R Z4539 u117 117),(R Z7592 u28 28),Z194⟩,⟨(R Z940 u20 20),Z5353,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u107 (R u99 Z1802 99) 107),(R Z5821 u109 109),(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨(R u63 Z2839 63),Z6751,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4791 u109 109),Z7775,(R u71 Z366 71)⟩,⟨(R Z1127 u94 94),Z5451,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1997 7),Z6048,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6891 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4890 u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5564 u109 109),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6262,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3424,Z7060,Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5251,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u63 Z1569 63),(R Z5681 u109 109),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6522,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z3996,(R Z7289 u108 108),Z3996,Z3996⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4068,Z7319,(R u1 Z5 1)⟩,⟨(R u71 Z751 71),Z5256,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5688,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2596,(R Z6536 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4563,Z7599,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z947 84),Z5361,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1829,(R (R Z5828 u109 109) u117 117),Z1829,Z1829⟩,⟨(R (R Z2873 u117 117) u127 127),Z6758,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z387,Z4799,(R Z7793 u108 108),Z387⟩,⟨(R u7 Z1137 7),Z5458,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6060,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z6897 u108 108),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4898 u117 117),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1328,Z5574,Z1328,Z1328⟩,⟨(R u107 (R u99 Z2235 99) 107),(R Z6280 u108 108),(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3441,(R Z7091 u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4260,Z7345,(R u65 Z29 65)⟩,⟨(R u1 Z817 1),(R Z5286 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),(R Z5713 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u99 Z2656 99),(R Z6588 u108 108),(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z290,(R Z4644 u109 109),Z7652,Z290⟩,⟨(R u84 Z1007 84),(R (R Z5393 u109 109) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1876,Z5854,Z1876,Z1876⟩,⟨Z2914,(R Z6802 u108 108),Z2914,Z2914⟩⟩,⟨⟨Z436,Z4821,Z436,Z436⟩,⟨(R u71 Z1174 71),Z5488,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2054,Z6114,Z2054,Z2054⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z6955 u108 108),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u80 Z584 80),Z4995,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1384,(R Z5602 u96 96),Z1384,Z1384⟩,⟨Z2310,Z6390,Z2310,Z2310⟩,⟨Z3517,Z7139,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4364,(R Z7491 u28 28),(R u1 Z45 1)⟩,⟨Z859,Z5310,Z859,Z859⟩,⟨Z1726,(R Z5747 u117 117),Z1726,Z1726⟩,⟨(R u116 Z2709 116),Z6680,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4696 u117 117),Z7707,(R u7 Z314 7)⟩,⟨Z1047,Z5415,Z1047,Z1047⟩,⟨Z1928,Z5976,Z1928,Z1928⟩,⟨(R u121 Z2950 121),(R Z6835 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z469,Z4842,Z469,Z469⟩,⟨Z1212,(R (R Z5513 u96 96) u109 109),Z1212,Z1212⟩,⟨Z2077,Z6160,Z2077,Z2077⟩,⟨Z3325,(R (R Z6997 u28 28) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z646,Z5201,Z646,Z646⟩,⟨(R u84 Z1440 84),(R (R Z5630 u96 96) u109 109),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2454,(R Z6434 u108 108),Z2454,Z2454⟩,⟨Z3637,Z7216,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4448 u96 96),Z7552,(R Z162 u20 20)⟩,⟨(R u84 Z904 84),Z5338,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1757,Z5777,Z1757,Z1757⟩,⟨(R u126 Z2815 126),Z6731,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4774,(R Z7747 u28 28),(R u7 Z335 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5437 u96 96),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z1971 u110 110),(R Z6014 u108 108),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6870 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z488,Z4865,Z488,Z488⟩,⟨(R u121 Z1268 121),(R Z5538 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2136,(R Z6218 u108 108),Z2136,Z2136⟩,⟨Z3384,Z7041,Z3384,Z3384⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5233,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1496 u94 94),Z5658,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2518 57),(R Z6494 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3754,(R Z7249 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4091 u109 109),Z7324,(R u1 Z12 1)⟩,⟨(R u80 Z795 80),Z5263,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R Z1605 u127 127),Z5693,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2613,(R Z6550 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z247,Z4581,Z7607,Z247⟩,⟨Z958,Z5370,Z958,Z958⟩,⟨(R u99 Z1845 99),(R (R Z5833 u109 109) u117 117),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6765,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4805 u109 109),Z7836,(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),Z5466,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6070,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R Z3120 u108 108),Z6905,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z546,Z4942,Z546,Z546⟩,⟨(R Z1340 u94 94),(R Z5582 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2255,Z6352,Z2255,Z2255⟩,⟨Z3447,(R Z7103 u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4291,(R Z7353 u28 28),(R u65 Z33 65)⟩,⟨(R u1 Z827 1),(R Z5290 u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5728 u109 109) u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u116 Z2695 116),Z6610,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z294,Z4663,Z7659,Z294⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5398,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1893,Z5860,Z1893,Z1893⟩,⟨(R u116 Z2921 116),Z6810,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z450,(R Z4826 u96 96),Z450,Z450⟩,⟨Z1184,Z5494,Z1184,Z1184⟩,⟨Z2059,Z6126,Z2059,Z2059⟩,⟨(R u126 Z3301 126),(R Z6967 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z599,Z5019,Z599,Z599⟩,⟨Z1391,(R (R Z5609 u96 96) u109 109),Z1391,Z1391⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6404,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3524,Z7160,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4396,Z7516,(R u65 Z65 65)⟩,⟨Z882,Z5316,Z882,Z882⟩,⟨Z1735,(R Z5763 u109 109),Z1735,Z1735⟩,⟨(R u116 Z2713 116),(R Z6692 u108 108),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4712 u117 117),Z7720,(R u71 Z318 71)⟩,⟨Z1060,(R Z5423 u109 109),Z1060,Z1060⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5984,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2954 121),(R Z6842 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z476,Z4846,Z476,Z476⟩,⟨Z1224,(R (R Z5517 u96 96) u117 117),Z1224,Z1224⟩,⟨Z2081,Z6178,Z2081,Z2081⟩,⟨Z3352,Z7004,Z3352,Z3352⟩⟩,⟨⟨(R Z651 u109 109),Z5210,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1459,(R Z5636 u96 96),Z1459,Z1459⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z6448,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3663,(R Z7223 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4484 u109 109),(R Z7578 u28 28),(R Z166 u20 20)⟩,⟨Z908,(R Z5345 u96 96),Z908,Z908⟩,⟨Z1761,(R Z5783 u117 117),Z1761,Z1761⟩,⟨Z2825,(R Z6738 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z341 7),(R Z4780 u117 117),(R Z7760 u28 28),(R u7 Z341 7)⟩,⟨Z1108,(R Z5441 u96 96),Z1108,Z1108⟩,⟨(R Z1976 u110 110),Z6026,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3020 57),(R Z6880 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z492,(R (R Z4879 u109 109) u117 117),Z492,Z492⟩,⟨(R u121 Z1276 121),Z5545,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6240,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3390,Z7047,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R Z5241 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1554,Z5665,Z1554,Z1554⟩,⟨(R u121 Z2535 121),Z6504,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3821,Z7259,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4191,Z7331,(R u1 Z16 1)⟩,⟨(R (R u80 Z805 80) u96 96),(R Z5269 u109 109),(R (R u80 Z805 80) u96 96),(R (R u80 Z805 80) u96 96)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5698 u117 117),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z6560 u28 28),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨Z267,(R Z4631 u109 109),Z7620,Z267⟩,⟨(R u84 Z999 84),Z5376,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u99 Z1851 99),Z5840,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z6769 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z418 65),Z4810,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),Z5470,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2036,(R Z6086 u108 108),Z2036,Z2036⟩,⟨(R u126 Z3200 126),Z6919,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z561,(R Z4953 u96 96),Z561,Z561⟩,⟨Z1358,(R (R Z5590 u96 96) u109 109),Z1358,Z1358⟩,⟨Z2259,(R Z6362 u28 28),Z2259,Z2259⟩,⟨Z3491,Z7122,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4313,Z7364,(R u1 Z37 1)⟩,⟨(R u65 Z843 65),(R Z5299 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R Z5734 u117 117),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6626,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z298,(R Z4679 u117 117),Z7677,Z298⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5403,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1898,Z5954,Z1898,Z1898⟩,⟨(R u57 Z2939 57),Z6818,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z456,(R Z4832 u96 96),Z456,Z456⟩,⟨Z1198,(R Z5499 u117 117),Z1198,Z1198⟩,⟨Z2068,Z6134,Z2068,Z2068⟩,⟨Z3317,(R Z6978 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z611,(R Z5034 u109 109),Z611,Z611⟩,⟨Z1423,(R (R Z5613 u96 96) u117 117),Z1423,Z1423⟩,⟨(R u63 Z2409 63),(R Z6412 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3548,Z7176,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4408 u117 117),(R (R Z7527 u28 28) u108 108),(R u65 Z69 65)⟩,⟨(R u84 Z891 84),Z5321,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1744,Z5768,Z1744,Z1744⟩,⟨Z2738,Z6713,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z324 71),Z4723,(R Z7733 u28 28),(R u71 Z324 71)⟩,⟨(R Z1075 u117 117),(R Z5427 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1953,(R Z5992 u28 28),Z1953,Z1953⟩,⟨(R u121 Z2958 121),(R Z6847 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z480,Z4853,Z480,Z480⟩,⟨(R u57 Z1239 57),(R Z5524 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2091 57),Z6192,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3359,(R Z7012 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R Z5218 u117 117),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5641 u96 96),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u80 Z2490 80),Z6462,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3689,Z7232,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4528,(R Z7588 u28 28),(R u84 Z184 84)⟩,⟨Z917,(R Z5349 u96 96),Z917,Z917⟩,⟨(R u107 (R u99 Z1793 99) 107),(R Z5818 u109 109),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨Z2832,Z6747,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z363 71),(R Z4786 u96 96),Z7770,(R u71 Z363 71)⟩,⟨(R Z1123 u94 94),Z5447,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1987 7),Z6036,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),Z6888,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z514,Z4886,Z514,Z514⟩,⟨Z1282,(R Z5561 u109 109),Z1282,Z1282⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6254 u28 28),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3417,Z7055,Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5247,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u63 Z1562 63),Z5669,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 Z2548 121),Z6516,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3854,(R Z7279 u108 108),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4239 u117 117),Z7338,(R u65 Z21 65)⟩,⟨(R (R u80 Z809 80) u96 96),(R Z5273 u117 117),(R (R u80 Z809 80) u96 96),(R (R u80 Z809 80) u96 96)⟩,⟨(R u1 Z1677 1),(R Z5703 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 Z2646 116),Z6572,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z271,(R Z4639 u109 109),Z7638,Z271⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5380,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 Z1860 116),(R Z5847 u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2905 116),(R Z6775 u108 108),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4815,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),(R Z5483 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2047,Z6100,Z2047,Z2047⟩,⟨(R u63 Z3228 63),Z6926,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z575,(R Z4966 u96 96),Z575,Z575⟩,⟨Z1372,(R Z5595 u96 96),Z1372,Z1372⟩,⟨(R Z2264 u43 43),Z6380,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3501,(R Z7129 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4320 u96 96),Z7385,(R u1 Z41 1)⟩,⟨(R u65 Z851 65),Z5304,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1718,(R Z5739 u117 117),Z1718,Z1718⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6660 u108 108),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4687,Z7699,(R u7 Z306 7)⟩,⟨Z1025,Z5409,Z1025,Z1025⟩,⟨(R (R Z1922 u109 109) u117 117),Z5962,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2946 57),Z6828,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z461,(R Z4836 u96 96),Z461,Z461⟩,⟨Z1206,Z5506,Z1206,Z1206⟩,⟨Z2072,Z6148,Z2072,Z2072⟩,⟨Z3321,Z6987,Z3321,Z3321⟩⟩,⟨⟨Z623,Z5054,Z623,Z623⟩,⟨Z1430,(R (R Z5626 u96 96) u109 109),Z1430,Z1430⟩,⟨(R Z2423 u43 43),Z6426,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3613,Z7187,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4416,(R Z7535 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z899,(R Z5327 u96 96),Z899,Z899⟩,⟨Z1752,Z5772,Z1752,Z1752⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6720,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z331 71),Z4746,(R Z7740 u28 28),(R u71 Z331 71)⟩,⟨Z1082,(R Z5432 u96 96),Z1082,Z1082⟩,⟨Z1962,Z6006,Z1962,Z1962⟩,⟨(R u121 Z2962 121),Z6855,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z484,Z4861,Z484,Z484⟩,⟨(R u57 Z1248 57),Z5530,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),Z6202,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3376,Z7026,Z3376,Z3376⟩⟩,⟨⟨(R u80 Z679 80),Z5224,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1485,(R Z5650 u96 96),Z1485,Z1485⟩,⟨(R u57 Z2509 57),(R Z6478 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3727,Z7242,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4540 u117 117),(R (R Z7593 u28 28) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z942 u20 20),Z5356,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5823 u109 109),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u63 Z2840 63),Z6752,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z367 71),Z4792,Z7782,(R u71 Z367 71)⟩,⟨(R Z1128 u94 94),Z5452,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2007 71),Z6050,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3059 121),Z6892,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4891,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5566,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6264,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3425,Z7062,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z742 71),Z5252,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1574,(R (R Z5683 u109 109) u117 117),Z1574,Z1574⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6524,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨(R Z4020 u109 109),Z7307,(R Z4020 u109 109),(R Z4020 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4071 u96 96),Z7320,(R u1 Z6 1)⟩,⟨(R u80 Z785 80),Z5258,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5689 u117 117),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u116 Z2598 116),(R Z6538 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4571,(R Z7601 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z948 84),Z5363,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1831,(R Z5829 u109 109),Z1831,Z1831⟩,⟨(R Z2874 u117 117),Z6759,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4800 u96 96),(R Z7804 u108 108),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),Z5461,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R Z6062 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6898,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4899 u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1336 u94 94),Z5575,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6284,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3443,Z7094,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4263 u96 96),Z7347,(R u65 Z30 65)⟩,⟨(R u1 Z821 1),(R Z5287 u109 109),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1694 65),Z5715,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u99 Z2658 99),Z6592,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z291,Z4649,Z7654,Z291⟩,⟨(R u84 Z1008 84),(R Z5394 u109 109),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1879,Z5855,Z1879,Z1879⟩,⟨(R u116 Z2916 116),Z6805,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z440,(R Z4822 u117 117),Z440,Z440⟩,⟨(R u71 Z1175 71),(R Z5490 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2055,Z6118,Z2055,Z2055⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z6961 u28 28),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z586,Z5000,Z586,Z586⟩,⟨Z1388,(R (R Z5604 u96 96) u117 117),Z1388,Z1388⟩,⟨Z2313,Z6392,Z2313,Z2313⟩,⟨Z3519,Z7146,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4371 u96 96),Z7495,(R u65 Z62 65)⟩,⟨Z864,Z5313,Z864,Z864⟩,⟨Z1729,(R Z5748 u117 117),Z1729,Z1729⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6686,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4700,(R Z7708 u108 108),(R u7 Z315 7)⟩,⟨Z1049,Z5419,Z1049,Z1049⟩,⟨Z1931,Z5978,Z1931,Z1931⟩,⟨(R u121 Z2951 121),Z6838,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z470,Z4843,Z470,Z470⟩,⟨(R u84 Z1215 84),(R Z5514 u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2078,Z6166,Z2078,Z2078⟩,⟨Z3326,(R Z7000 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z647 u109 109),Z5203,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1443 u96 96),(R Z5632 u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2459,(R Z6436 u108 108),Z2459,Z2459⟩,⟨Z3639,(R Z7217 u28 28),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4455 u96 96) u117 117),(R Z7553 u108 108),Z163⟩,⟨(R u84 Z905 84),(R Z5340 u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1758,(R Z5779 u117 117),Z1758,Z1758⟩,⟨(R u126 Z2816 126),Z6732,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4777,(R Z7754 u28 28),(R u7 Z337 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5438 u96 96),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R Z1972 u110 110),(R Z6016 u108 108),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6871,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z489,Z4866,Z489,Z489⟩,⟨(R u121 Z1270 121),Z5540,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2140,(R Z6220 u108 108),Z2140,Z2140⟩,⟨Z3385,Z7042,Z3385,Z3385⟩⟩,⟨⟨Z705,(R Z5235 u96 96),Z705,Z705⟩,⟨(R Z1497 u94 94),(R Z5659 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 Z2521 57),(R Z6496 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3755,(R Z7251 u28 28),Z3755,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4095,Z7326,(R u1 Z13 1)⟩,⟨(R u80 Z797 80),(R Z5264 u117 117),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5694 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2626,(R Z6552 u28 28),Z2626,Z2626⟩⟩,⟨⟨Z259,Z4584,(R Z7608 u108 108),Z259⟩,⟨(R Z969 u67 67),Z5371,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z5835 u109 109),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨Z2878,Z6766,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z404 1),Z4806,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u7 Z1146 7),Z5467,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),Z6080,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6906,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z548,(R Z4944 u109 109),Z548,Z548⟩,⟨Z1341,Z5584,Z1341,Z1341⟩,⟨Z2256,Z6356,Z2256,Z2256⟩,⟨Z3449,Z7112,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4299 u117 117),(R Z7356 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨(R u1 Z828 1),Z5292,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5729 u109 109),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6614 u108 108),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z295,Z4665,Z7673,Z295⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5399 u117 117),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1894,(R Z5864 u117 117),Z1894,Z1894⟩,⟨(R u116 Z2923 116),Z6812,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z452,(R Z4828 u96 96),Z452,Z452⟩,⟨Z1191,(R Z5495 u117 117),Z1191,Z1191⟩,⟨Z2061,Z6128,Z2061,Z2061⟩,⟨(R u126 Z3302 126),(R Z6972 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z602,(R Z5031 u109 109),Z602,Z602⟩,⟨Z1392,(R Z5610 u96 96),Z1392,Z1392⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6406,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3545,Z7162,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4399,(R Z7518 u108 108),(R u65 Z66 65)⟩,⟨Z884,Z5317,Z884,Z884⟩,⟨Z1737,(R (R Z5764 u109 109) u117 117),Z1737,Z1737⟩,⟨Z2731,(R Z6698 u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z320 71),(R Z4713 u117 117),Z7722,(R u71 Z320 71)⟩,⟨(R Z1072 u117 117),Z5424,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5986,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2955 121),(R Z6843 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z477,Z4847,Z477,Z477⟩,⟨(R u84 Z1227 84),(R Z5518 u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2082,Z6180,Z2082,Z2082⟩,⟨Z3353,(R Z7005 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z652,Z5212,Z652,Z652⟩,⟨Z1461,(R Z5638 u96 96),Z1461,Z1461⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z6452,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3665,Z7226,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4505,Z7582,(R u84 Z179 84)⟩,⟨Z909,(R Z5346 u96 96),Z909,Z909⟩,⟨Z1762,(R Z5784 u117 117),Z1762,Z1762⟩,⟨Z2826,Z6740,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z344 7),Z4781,(R Z7762 u28 28),(R u7 Z344 7)⟩,⟨Z1114,Z5443,Z1114,Z1114⟩,⟨Z1977,Z6028,Z1977,Z1977⟩,⟨(R u57 Z3022 57),Z6884,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,(R Z4881 u109 109),Z493,Z493⟩,⟨(R u121 Z1277 121),Z5548,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6244,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3412,Z7048,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5243 u96 96) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1557 63),Z5666,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2541 121),Z6510,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3823,Z7266,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4197,Z7332,(R u1 Z17 1)⟩,⟨(R u80 Z806 80),Z5270,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1659,Z5699,Z1659,Z1659⟩,⟨(R u116 (R u99 Z2642 99) 116),(R Z6566 u28 28),(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩⟩,⟨⟨Z268,(R (R Z4633 u109 109) u117 117),Z7622,Z268⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5377,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z5841,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R (R (R Z2901 u52 52) u54 54) u184 184),Z6771,(R (R (R Z2901 u52 52) u54 54) u184 184),(R (R (R Z2901 u52 52) u54 54) u184 184)⟩⟩,⟨⟨(R u65 Z421 65),Z4811,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),Z5471,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,Z6090,Z2041,Z2041⟩,⟨(R u126 Z3201 126),Z6920,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u140 140),Z4956,(R (R (R Z569 u16 16) u28 28) u140 140),(R (R (R Z569 u16 16) u28 28) u140 140)⟩,⟨Z1359,(R Z5591 u96 96),Z1359,Z1359⟩,⟨Z2260,(R Z6364 u28 28),Z2260,Z2260⟩,⟨Z3495,Z7123,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4315,Z7376,(R u1 Z38 1)⟩,⟨(R u65 Z845 65),Z5300,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1713,Z5735,Z1713,Z1713⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6628,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z302 7),Z4681,(R Z7691 u28 28),(R u7 Z302 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5405,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1919 u109 109),Z5956,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2940 57),Z6823,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z457,(R Z4833 u96 96),Z457,Z457⟩,⟨Z1202,Z5501,Z1202,Z1202⟩,⟨Z2069,Z6136,Z2069,Z2069⟩,⟨Z3318,Z6979,Z3318,Z3318⟩⟩,⟨⟨Z615,Z5045,Z615,Z615⟩,⟨Z1424,(R Z5614 u96 96),Z1424,Z1424⟩,⟨(R u63 Z2411 63),Z6416,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3550,Z7177,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4409,Z7531,(R u65 Z70 65)⟩,⟨(R u84 Z892 84),(R Z5323 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1746,Z5769,Z1746,Z1746⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6714,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z325 71),Z4724,(R Z7735 u28 28),(R u71 Z325 71)⟩,⟨Z1076,Z5428,Z1076,Z1076⟩,⟨Z1954,Z5994,Z1954,Z1954⟩,⟨(R u121 Z2959 121),Z6848,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z481,Z4856,Z481,Z481⟩,⟨(R u57 Z1242 57),Z5525,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2093 57),(R Z6194 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3372,Z7022,Z3372,Z3372⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z5219,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5645 u96 96),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u80 Z2500 80),Z6464,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3691,Z7233,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4531,(R Z7589 u28 28),(R u84 Z187 84)⟩,⟨Z935,(R Z5350 u96 96),Z935,Z935⟩,⟨(R u107 (R u99 Z1796 99) 107),(R (R Z5819 u109 109) u117 117),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u63 Z2833 63),Z6748,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z364 71),Z4787,Z7771,(R u71 Z364 71)⟩,⟨(R Z1124 u94 94),Z5448,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1992 7),Z6040,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6889,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4887,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1288,(R (R Z5562 u109 109) u117 117),Z1288,Z1288⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6256 u28 28),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3418,Z7056,Z3418,Z3418⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5248,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u63 Z1563 63),Z5670,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2556 u117 117),(R Z6518 u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3866,Z7280,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4240 u117 117),(R Z7339 u108 108),(R u65 Z22 65)⟩,⟨(R (R u80 Z810 80) u96 96),Z5274,(R (R u80 Z810 80) u96 96),(R (R u80 Z810 80) u96 96)⟩,⟨(R u1 Z1678 1),Z5705,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6580,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩⟩,⟨⟨Z272,(R Z4640 u109 109),(R Z7639 u108 108),Z272⟩,⟨(R u84 Z1004 84),(R Z5390 u109 109),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u116 Z1863 116),(R Z5848 u117 117),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2910 116),Z6778,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4816,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),(R (R Z5484 u109 109) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2048,Z6102,Z2048,Z2048⟩,⟨(R u63 Z3229 63),Z6929,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u80 Z577 80),Z4977,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1373,(R Z5596 u96 96),Z1373,Z1373⟩,⟨(R Z2266 u43 43),Z6382,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3503,(R Z7131 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4340 u109 109),Z7387,(R u1 Z42 1)⟩,⟨(R u65 Z853 65),Z5305,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1720,Z5740,Z1720,Z1720⟩,⟨(R u116 Z2706 116),Z6664,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4688,(R Z7701 u108 108),(R u7 Z308 7)⟩,⟨Z1032,Z5410,Z1032,Z1032⟩,⟨(R (R Z1923 u109 109) u117 117),Z5964,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2947 57),Z6831,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z462,Z4838,Z462,Z462⟩,⟨(R Z1207 u20 20),(R Z5509 u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2073,Z6150,Z2073,Z2073⟩,⟨Z3322,(R Z6988 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z625,(R Z5195 u96 96),Z625,Z625⟩,⟨(R u84 Z1434 84),(R (R Z5627 u96 96) u109 109),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u107 Z2432 107),Z6428,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3632,Z7202,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4437 u96 96) u109 109),Z7538,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z901 84),(R Z5332 u109 109),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1753,Z5774,Z1753,Z1753⟩,⟨(R u126 Z2809 126),Z6725,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4749,(R Z7743 u28 28),(R u71 Z332 71)⟩,⟨Z1088,(R Z5433 u96 96),Z1088,Z1088⟩,⟨Z1963,Z6008,Z1963,Z1963⟩,⟨(R u121 Z2963 121),Z6857,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z485,Z4862,Z485,Z485⟩,⟨(R u57 Z1253 57),Z5532,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2119 121),Z6212,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3378,Z7037,Z3378,Z3378⟩⟩,⟨⟨(R u80 Z680 80),(R Z5227 u109 109),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1487,Z5653,Z1487,Z1487⟩,⟨(R u57 Z2512 57),(R Z6480 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3729,Z7243,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4543,(R Z7594 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,Z5358,Z943,Z943⟩,⟨(R u107 (R u99 Z1808 99) 107),(R (R Z5824 u109 109) u117 117),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2848,Z6753,Z2848,Z2848⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4794,(R Z7783 u108 108),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1129,Z5454,Z1129,Z1129⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6052,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6893,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u107 Z523 107),Z4892,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5567,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6272,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3427,(R Z7064 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z745 71),Z5253,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1590,(R Z5684 u109 109),Z1590,Z1590⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6530,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z4036 u117 117),Z7314,(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4072 u96 96),Z7321,(R u1 Z7 1)⟩,⟨(R u80 Z788 80),(R Z5260 u109 109),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5690,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u116 Z2602 116),(R Z6546 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4575 u117 117),Z7604,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z950 84),Z5366,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1833,(R Z5830 u109 109),Z1833,Z1833⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6760 u108 108),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4801,(R Z7808 u108 108),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),Z5462,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R Z6064 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z6900,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u107 Z538 107),Z4901,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1337 u94 94),Z5579,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2253,Z6292,Z2253,Z2253⟩,⟨Z3445,(R Z7097 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4272,Z7348,(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R (R Z5288 u109 109) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z5725 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2693 116),Z6600,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z292,Z4651,Z7655,Z292⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5395 u109 109),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1885,(R Z5857 u117 117),Z1885,Z1885⟩,⟨(R u116 Z2917 116),Z6807,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z443,Z4823,Z443,Z443⟩,⟨Z1177,Z5491,Z1177,Z1177⟩,⟨Z2057,Z6120,Z2057,Z2057⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z6965,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u80 Z589 80),Z5010,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1389,(R Z5605 u96 96),Z1389,Z1389⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6398,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3521,Z7158,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4372 u96 96),Z7506,(R u65 Z63 65)⟩,⟨Z869,(R Z5314 u96 96),Z869,Z869⟩,⟨Z1732,Z5750,Z1732,Z1732⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6688,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4709 u117 117),Z7718,(R u7 Z316 7)⟩,⟨Z1051,Z5420,Z1051,Z1051⟩,⟨Z1937,Z5980,Z1937,Z1937⟩,⟨(R u121 Z2952 121),(R Z6839 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z472,Z4844,Z472,Z472⟩,⟨(R u84 Z1220 84),(R Z5515 u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2079,Z6168,Z2079,Z2079⟩,⟨Z3328,Z7001,Z3328,Z3328⟩⟩,⟨⟨(R Z649 u109 109),(R Z5204 u117 117),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1447,(R (R Z5634 u96 96) u117 117),Z1447,Z1447⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6440,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3641,Z7221,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4456 u96 96) u117 117),(R Z7568 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z906 84),(R Z5342 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1759,Z5780,Z1759,Z1759⟩,⟨(R u126 Z2818 126),Z6736,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4778,(R (R Z7755 u28 28) u108 108),(R u7 Z338 7)⟩,⟨Z1103,(R (R Z5439 u96 96) u117 117),Z1103,Z1103⟩,⟨(R Z1974 u110 110),Z6018,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6873,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z490,(R Z4877 u109 109),Z490,Z490⟩,⟨(R u121 Z1271 121),(R Z5543 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,Z6224,Z2151,Z2151⟩,⟨Z3386,(R Z7043 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R Z5237 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1498 u94 94),Z5661,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 Z2524 57),Z6500,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3756,(R Z7252 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4111,Z7327,(R u1 Z14 1)⟩,⟨(R u80 Z799 80),Z5265,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z5695,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2631,(R (R Z6554 u28 28) u108 108),Z2631,Z2631⟩⟩,⟨⟨Z263,(R Z4623 u109 109),Z7618,Z263⟩,⟨(R u84 Z997 84),(R Z5374 u109 109),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u99 Z1848 99),Z5838,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2888,Z6767,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z405 1),Z4807,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1148 7),Z5468,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,Z6082,Z2030,Z2030⟩,⟨(R u126 Z3195 126),Z6911,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z550,Z4950,Z550,Z550⟩,⟨Z1352,(R Z5587 u96 96),Z1352,Z1352⟩,⟨Z2257,Z6358,Z2257,Z2257⟩,⟨Z3488,(R Z7114 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z4303,(R Z7357 u28 28),Z35⟩,⟨(R u1 Z830 1),(R Z5294 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1703 65),(R Z5730 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2697 116),Z6618,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z296,Z4667,(R Z7674 u108 108),Z296⟩,⟨(R u84 Z1013 84),Z5400,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1895,Z5866,Z1895,Z1895⟩,⟨Z2924,Z6813,Z2924,Z2924⟩⟩,⟨⟨Z453,(R (R Z4830 u96 96) u109 109),Z453,Z453⟩,⟨Z1196,Z5496,Z1196,Z1196⟩,⟨Z2064,(R Z6130 u28 28),Z2064,Z2064⟩,⟨(R u126 Z3304 126),Z6973,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z606,(R (R Z5032 u109 109) u117 117),Z606,Z606⟩,⟨Z1393,(R Z5611 u96 96),Z1393,Z1393⟩,⟨Z2401,Z6408,Z2401,Z2401⟩,⟨Z3546,(R Z7169 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4405 u117 117),(R Z7523 u28 28),(R u65 Z67 65)⟩,⟨(R Z885 u20 20),(R Z5319 u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1740,(R Z5765 u109 109),Z1740,Z1740⟩,⟨Z2732,(R Z6700 u108 108),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z321 71),(R Z4715 u117 117),(R Z7723 u108 108),(R u71 Z321 71)⟩,⟨(R Z1073 u117 117),Z5425,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z5988,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2956 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z478,Z4849,Z478,Z478⟩,⟨(R Z1232 u96 96),(R Z5519 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2083,Z6184,Z2083,Z2083⟩,⟨Z3355,Z7008,Z3355,Z3355⟩⟩,⟨⟨Z657,(R Z5214 u109 109),Z657,Z657⟩,⟨Z1464,(R (R Z5639 u96 96) u117 117),Z1464,Z1464⟩,⟨Z2488,(R Z6456 u28 28),Z2488,Z2488⟩,⟨Z3668,Z7227,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4524 u109 109),Z7583,(R u84 Z181 84)⟩,⟨Z910,(R Z5347 u96 96),Z910,Z910⟩,⟨Z1763,Z5786,Z1763,Z1763⟩,⟨(R u63 Z2827 63),Z6742,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4782,(R (R Z7763 u28 28) u108 108),(R u71 Z361 71)⟩,⟨Z1118,Z5444,Z1118,Z1118⟩,⟨(R u7 Z1981 7),Z6030,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6885,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z499,Z4883,Z499,Z499⟩,⟨(R u121 Z1279 121),Z5549,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6248,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3413,(R Z7049 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),(R Z5244 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1559,Z5667,Z1559,Z1559⟩,⟨(R u121 Z2542 121),Z6512,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3824,Z7271,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4199,Z7335,(R u1 Z18 1)⟩,⟨(R (R u80 Z807 80) u96 96),Z5271,(R (R u80 Z807 80) u96 96),(R (R u80 Z807 80) u96 96)⟩,⟨(R u1 Z1666 1),Z5700,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2643 116),(R Z6568 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z269,(R (R Z4635 u109 109) u117 117),(R Z7623 u108 108),Z269⟩,⟨(R u84 Z1001 84),(R Z5378 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u116 Z1856 116),Z5844,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z6773,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4813 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),(R Z5481 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2042,Z6092,Z2042,Z2042⟩,⟨(R u126 Z3204 126),Z6921,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 Z573 80),(R Z4958 u109 109),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5592 u96 96),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2261,Z6368,Z2261,Z2261⟩,⟨Z3498,(R Z7124 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4316,Z7383,(R u1 Z39 1)⟩,⟨(R u65 Z847 65),Z5301,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1715,Z5736,Z1715,Z1715⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6656,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4683,(R (R Z7693 u28 28) u108 108),(R u7 Z304 7)⟩,⟨(R u84 Z1017 84),Z5406,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1920 u117 117),Z5958,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2941 57),Z6824,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z459,(R (R Z4834 u96 96) u117 117),Z459,Z459⟩,⟨(R Z1203 u20 20),(R Z5503 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2070,Z6138,Z2070,Z2070⟩,⟨Z3319,Z6981,Z3319,Z3319⟩⟩,⟨⟨Z620,Z5049,Z620,Z620⟩,⟨(R u84 Z1428 84),(R Z5615 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u63 Z2415 63),Z6418,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3551,Z7182,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4411,Z7533,(R u65 Z71 65)⟩,⟨(R u84 Z894 84),Z5324,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1749,(R Z5770 u117 117),Z1749,Z1749⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6715,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z326 71),Z4739,(R Z7736 u28 28),(R u71 Z326 71)⟩,⟨Z1077,Z5429,Z1077,Z1077⟩,⟨Z1957,Z5996,Z1957,Z1957⟩,⟨(R u121 Z2960 121),Z6850,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z482,Z4857,Z482,Z482⟩,⟨(R u57 Z1244 57),Z5526,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2100 57),(R Z6196 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3373,(R Z7023 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5220,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5647 u96 96) u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6472,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3696,(R Z7234 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4535,(R Z7591 u28 28),(R Z189 u67 67)⟩,⟨(R Z938 u20 20),Z5352,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z5820 u109 109),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R u63 Z2836 63),Z6750,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4789,(R Z7772 u108 108),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1126 u94 94),(R Z5450 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1993 7),Z6046,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),Z6890,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4889,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5563 u109 109),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2187 u110 110),Z6260,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3422,Z7057,Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5250 u109 109),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u63 Z1566 63),(R Z5680 u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2560,(R Z6520 u108 108),Z2560,Z2560⟩,⟨Z3868,Z7282,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4245,Z7340,(R u65 Z23 65)⟩,⟨Z811,Z5275,Z811,Z811⟩,⟨(R (R Z1680 u35 35) u161 161),(R Z5709 u109 109),(R (R Z1680 u35 35) u161 161),(R (R Z1680 u35 35) u161 161)⟩,⟨(R u116 (R u99 Z2649 99) 116),Z6584,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩⟩,⟨⟨Z288,(R Z4641 u109 109),(R Z7646 u28 28),Z288⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5391 u109 109),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1871,Z5850,Z1871,Z1871⟩,⟨(R u116 Z2911 116),Z6800,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4818 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),(R Z5485 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2052,Z6104,Z2052,Z2052⟩,⟨(R u63 Z3230 63),Z6931,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z4983 u96 96) u109 109),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1375,(R Z5598 u96 96),Z1375,Z1375⟩,⟨(R Z2267 u43 43),Z6384,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3505,(R (R Z7133 u28 28) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4357,Z7391,(R u1 Z43 1)⟩,⟨(R u65 Z854 65),(R Z5307 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1723,Z5741,Z1723,Z1723⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6672,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4693 u117 117),Z7704,(R u7 Z310 7)⟩,⟨Z1044,(R Z5412 u117 117),Z1044,Z1044⟩,⟨Z1924,Z5968,Z1924,Z1924⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6833,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z464,Z4839,Z464,Z464⟩,⟨(R Z1208 u20 20),(R Z5510 u96 96),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2074,Z6152,Z2074,Z2074⟩,⟨Z3323,(R Z6992 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z628,Z5196,Z628,Z628⟩,⟨(R u84 Z1435 84),(R (R (R Z5628 u96 96) u109 109) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2434 107),Z6430,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3633,Z7209,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4440 u96 96) u109 109),Z7540,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z902 84),Z5333,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1755,(R Z5775 u117 117),Z1755,Z1755⟩,⟨(R u126 Z2812 126),Z6726,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4771 u96 96),(R (R Z7744 u28 28) u108 108),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5435 u96 96) u109 109),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1966,Z6010,Z1966,Z1966⟩,⟨(R u121 Z2964 121),(R Z6859 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z486,Z4863,Z486,Z486⟩,⟨(R u57 Z1254 57),(R Z5534 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6214,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3380,Z7039,Z3380,Z3380⟩⟩,⟨⟨Z683,Z5228,Z683,Z683⟩,⟨Z1490,Z5656,Z1490,Z1490⟩,⟨(R u57 Z2515 57),Z6484,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3732,(R Z7244 u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4544,(R Z7596 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z944 84),(R Z5359 u117 117),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5825 u109 109),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2858,(R Z6754 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4796,(R Z7787 u108 108),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u7 Z1132 7),(R Z5456 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),Z6056,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,Z6895,Z3071,Z3071⟩⟩,⟨⟨Z525,(R Z4894 u117 117),Z525,Z525⟩,⟨Z1317,Z5569,Z1317,Z1317⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6276,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3428,Z7067,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z746 71),(R Z5254 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1591,(R Z5685 u109 109),Z1591,Z1591⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6532,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4055,Z7315,Z4055,Z4055⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38681 ok38681)
