import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s28399 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026937269984591883) (lf 90117) (lf 90117)) (node (lf 4362346525) (lf 9150539922645040398388) (lf 4362346525) (lf 4362346525)) (node (lf 119311039013063) (lf 666609715228344332) (lf 119311039013063) (lf 119311039013063)) (lf 8121024600)) (node (node (lf 900799099506311300) (lf 100059853537304) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879637129) (lf 1080966172667019322) (lf 11879637129) (lf 11879637129)) (node (lf 7583965261) (lf 7969714097152671875092) (lf 7583965261) (lf 7583965261)) (lf 3309873)) (node (node (lf 10805715081) (lf 8633886960198017777692) (lf 10805715081) (lf 10805715081)) (node (lf 16174686381) (lf 9150503904843137646664) (lf 16174686381) (lf 16174686381)) (node (lf 136903762026697) (lf 7674755346455666966554) (lf 136903762026697) (lf 136903762026697)) (lf 810733704162213916)) (node (node (lf 48930482233353) (lf 918828887084367916) (lf 48930482233353) (lf 48930482233353)) (node (lf 532535) (lf 6272523563778688778248) (lf 532535) (lf 532535)) (node (lf 135805189808295) (lf 7305703380186586021930) (lf 135805189808295) (lf 135805189808295)) (lf 1080963973643681803))) (node (node (node (lf 1335429) (lf 1117012563684425818) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 7527109351664846848054) (lf 11476967587) (lf 11476967587)) (node (lf 113813212455107) (lf 7453178237092054122508) (lf 113813212455107) (lf 113813212455107)) (lf 3211529)) (node (node (lf 95118293082253) (lf 116553870213144) (lf 95118293082253) (lf 95118293082253)) (node (lf 10994736881380184383498) (lf 8412697184591615311930) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1728595) (lf 999913476418306068) (lf 1728595) (lf 1728595)) (lf 3293515)) (node (node (lf 14161191059) (lf 9150422815860589019164) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 9150620998433449492552) (lf 12550856883) (lf 12550856883)) (node (lf 122060489244874) (lf 972878685319921696) (lf 122060489244874) (lf 122060489244874)) (lf 1053928081825431563)) (node (node (lf 120407194820755) (lf 8634031084182186917932) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235375299) (lf 7305631303900850290696) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642313) (lf 999913478297354288) (lf 66528037642313) (lf 66528037642313)) (lf 1053944574500093963))) (node (node (node (lf 2483101701) (lf 1117021359509012586) (lf 2483101701) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 8412616117599299239990) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535388921925) (lf 7453250294686092181516) (lf 44535388921925) (lf 44535388921925)) (lf 3178773)) (node (node (lf 647199) (lf 1053954470104891416) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 1035937872303685696) (lf 1417261) (lf 1417261)) (node (lf 46734747664404) (lf 999890386807996438) (lf 46734747664404) (lf 46734747664404)) (lf 3252619)) (node (node (lf 83418980840614172431630340) (lf 8412670146501176623132) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101167217803412) (lf 9150566961834990714964) (lf 101167217803412) (lf 101167217803412)) (node (lf 5906235424) (lf 828753601907441700) (lf 5906235424) (lf 5906235424)) (lf 1080958476085461003)) (node (node (lf 17594132365324) (lf 8633895980591412068404) (lf 17594132365324) (lf 17594132365324)) (node (lf 6912794691) (lf 7305676339897124077576) (lf 6912794691) (lf 6912794691)) (node (lf 925803) (lf 972891881070067792) (lf 925803) (lf 925803)) (lf 125353386082368))) (node (node (node (lf 188423) (lf 918828887084204056) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 9150566945342316298294) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465223) (lf 6272568606372032331796) (lf 5436465223) (lf 5436465223)) (lf 3277089)) (node (node (lf 7600842271574581133446) (lf 1117018059967332376) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 95119165653132) (lf 1053962166686400576) (lf 95119165653132) (lf 95119165653132)) (node (lf 5973385289) (lf 972859989864153110) (lf 5973385289) (lf 5973385289)) (lf 109960491499544)) (node (node (lf 3691192343) (lf 9150666010240467468316) (lf 3691192343) (lf 3691192343)) (node (lf 16711622839) (lf 9150621008329054142554) (lf 16711622839) (lf 16711622839)) (node (lf 1876069) (lf 7305703377987562766374) (lf 1876069) (lf 1876069)) (lf 1035926879402246196)) (node (node (lf 253975) (lf 1116991671687970868) (lf 253975) (lf 253975)) (node (lf 48933703852103) (lf 999907978054778888) (lf 48933703852103) (lf 48933703852103)) (node (lf 6577340466) (lf 7969930297422576746566) (lf 6577340466) (lf 6577340466)) (lf 954873077803057159)))) (node (node (node (node (lf 155655) (lf 1117009263874179079) (lf 155655) (lf 155655)) (node (lf 88521290514576) (lf 8855419039062914973748) (lf 88521290514576) (lf 88521290514576)) (node (lf 118761216090310) (lf 7969660049559096819724) (lf 118761216090310) (lf 118761216090310)) (lf 136905708208312)) (node (node (lf 352267) (lf 981884780365135896) (lf 352267) (lf 352267)) (node (lf 12416491657) (lf 8486403096093294919738) (lf 12416491657) (lf 12416491657)) (node (lf 114912858317001) (lf 828753600833699860) (lf 114912858317001) (lf 114912858317001)) (lf 3178821)) (node (node (lf 14027071633) (lf 819740898383806492) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 8634031099575349706824) (lf 1466419) (lf 1466419)) (node (lf 136354006204616) (lf 828752502127362080) (lf 136354006204616) (lf 136354006204616)) (lf 85766202163211)) (node (node (lf 1269787) (lf 1080958476085624876) (lf 1269787) (lf 1269787)) (node (lf 1432179869768663070) (lf 5682263782215928414216) (lf 1432179869768663070) (lf 1432179869768663070)) (node (lf 1108012517094375590) (lf 122058140106794) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 102258876825611))) (node (node (node (lf 1335431) (lf 1117018059967332363) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 8486340043499488362550) (lf 12013854883) (lf 12013854883)) (node (lf 129206375243971) (lf 6272613637970259607564) (lf 129206375243971) (lf 129206375243971)) (lf 3326217)) (node (node (lf 112710479093893) (lf 128649974513688) (lf 112710479093893) (lf 112710479093893)) (node (lf 129204361732267) (lf 9150566947541339553850) (lf 129204361732267) (lf 129204361732267)) (node (lf 680003) (lf 6125039690877872898070) (lf 680003) (lf 680003)) (lf 3244369)) (node (node (lf 12013756563) (lf 1026906483658850332) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 8412670172889455689804) (lf 12550824083) (lf 12550824083)) (node (lf 999919527894007962) (lf 909815090625675296) (lf 999919527894007962) (lf 999919527894007962)) (lf 1116978477548142603)) (node (node (lf 8043492070650799079562) (lf 9150566939844758159404) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55530505183301) (lf 6272631650169745866760) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282196226605860044872) (lf 108863999754308) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 1116994971229945914))) (node (node (node (lf 4630618117) (lf 819740897712504856) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499043) (lf 8486421108292781178934) (lf 99517413499043) (lf 99517413499043)) (node (lf 43985633099844) (lf 101164465553420) (lf 43985633099844) (lf 43985633099844)) (lf 3326229)) (node (node (lf 1302673) (lf 1026937269984591896) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 954875276826345536) (lf 26941055082509) (lf 26941055082509)) (node (lf 118761551708308) (lf 891813891356016662) (lf 118761551708308) (lf 118761551708308)) (lf 85771235328024)) (node (node (lf 99516339626117) (lf 9150539909450900865052) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 9150611997831264501844) (lf 101717107859607) (lf 101717107859607)) (node (lf 6778806307) (lf 828759099465662500) (lf 6778806307) (lf 6778806307)) (lf 819754097556504628)) (node (node (lf 88521223348365) (lf 8043618184630142189620) (lf 88521223348365) (lf 88521223348365)) (node (lf 127007486189767) (lf 891813890416492552) (lf 127007486189767) (lf 127007486189767)) (node (lf 876623) (lf 118759604682840) (lf 876623) (lf 876623)) (lf 126450682822667))) (node (node (node (lf 1237127) (lf 1053936877918584856) (lf 1237127) (lf 1237127)) (node (lf 10847144912192639614982) (lf 8855473083357955145782) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 647239) (lf 999881590580625428) (lf 647239) (lf 647239)) (lf 3211559)) (node (node (lf 3288473613) (lf 1080992560946429976) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 1053967664244621376) (lf 11745452199) (lf 11745452199)) (node (lf 991321) (lf 7453205266386399789082) (lf 991321) (lf 991321)) (lf 119856096296984)) (node (node (lf 100065692762246) (lf 9150395803058917769260) (lf 100065692762246) (lf 100065692762246)) (node (lf 3959840795) (lf 8634112179761805312100) (lf 3959840795) (lf 3959840795)) (node (lf 55531914428452) (lf 936849888703545382) (lf 55531914428452) (lf 55531914428452)) (lf 1080962874132037643)) (node (node (lf 10671579287) (lf 8633977045384704884788) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964745) (lf 999913475612999688) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859795) (lf 122059079090246) (lf 1859795) (lf 1859795)) (lf 1117002668079775816)))) (node (node (node (node (lf 548875) (lf 1026940571136852058) (lf 548875) (lf 548875)) (node (lf 10805821584) (lf 8855464075059188760628) (lf 10805821584) (lf 10805821584)) (node (lf 118761216090248) (lf 6272568601973985820684) (lf 118761216090248) (lf 118761216090248)) (lf 3187075)) (node (node (lf 1400971) (lf 1116992771199516696) (lf 1400971) (lf 1400971)) (node (lf 96768164659336) (lf 7822338323837052616762) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912724066449) (lf 891813891221798932) (lf 114912724066449) (lf 114912724066449)) (lf 3342661)) (node (node (lf 1543675923) (lf 8412535038512355262492) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 8634058121173113978952) (lf 3557187603) (lf 3557187603)) (node (lf 50033349713947) (lf 7969741125347505913888) (lf 50033349713947) (lf 50033349713947)) (lf 954848891969896476)) (node (node (lf 85232590831888008332066826) (lf 8412616112101741101100) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 6493929528659879837704) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 972870984980430890) (lf 66527500755045) (lf 66527500755045)) (lf 918836587893719098))) (node (node (node (lf 1597579) (lf 1080990363735162982) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 918834384642506806) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314800843) (lf 7969714092754625363980) (lf 129207314800843) (lf 129207314800843)) (lf 3260685)) (node (node (lf 7526974222789667537028) (lf 954873077803057176) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 102816082649251) (lf 9150611983537613340730) (lf 102816082649251) (lf 102816082649251)) (node (lf 14295916691) (lf 999887088273063958) (lf 14295916691) (lf 14295916691)) (lf 3211625)) (node (node (lf 29139004465171) (lf 1116978477548437532) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557179412) (lf 9150566957436944203852) (lf 3557179412) (lf 3557179412)) (node (lf 122610177917086) (lf 7969885240535582031904) (lf 122610177917086) (lf 122610177917086)) (lf 94562295316491)) (node (node (lf 1286173) (lf 9150666019036560490540) (lf 1286173) (lf 1286173)) (node (lf 55530505150469) (lf 999889286356828168) (lf 55530505150469) (lf 55530505150469)) (node (lf 7181262891) (lf 14899675204) (lf 7181262891) (lf 7181262891)) (lf 109960491499584))) (node (node (node (lf 9463472261) (lf 1026906483658555416) (lf 9463472261) (lf 9463472261)) (node (lf 15369347237) (lf 8043735279319965663286) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082829) (lf 122058139861004) (lf 114912724082829) (lf 114912724082829)) (lf 3293463)) (node (node (lf 1433739) (lf 1117009263874179096) (lf 1433739) (lf 1433739)) (node (lf 26391299260428) (lf 1117004865827602496) (lf 26391299260428) (lf 26391299260428)) (node (lf 5973368903) (lf 101165136936982) (lf 5973368903) (lf 5973368903)) (lf 100064618266648)) (node (node (lf 810733704834072708) (lf 9150566931048665137180) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 828762948696850582) (lf 8855491114249139077204) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15369789635) (lf 122058140057636) (lf 15369789635) (lf 15369789635)) (lf 98965375156276)) (node (node (lf 86321998758028) (lf 900818886352961588) (lf 86321998758028) (lf 86321998758028)) (node (lf 1035937878814244998) (lf 101164197412872) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584161841) (lf 108858631045188) (lf 7584161841) (lf 7584161841)) (lf 128652189450304))) (node (node (node (lf 9739988966106397196292) (lf 98960341893144) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 9150666024534118629430) (lf 15503581351) (lf 15503581351)) (node (lf 13893198023) (lf 7305604288900155785236) (lf 13893198023) (lf 13893198023)) (lf 3162411)) (node (node (lf 5435957257) (lf 9150359765465805717532) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446929) (lf 1080990361923141696) (lf 62126769446929) (lf 62126769446929)) (node (lf 5973385289) (lf 7305658335394219212826) (lf 5973385289) (lf 5973385289)) (lf 128652189450264)) (node (node (lf 13745439023113) (lf 7527091331768779194412) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816351084699) (lf 9150639028225121796196) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369781412) (lf 7453376409769309945894) (lf 15369781412) (lf 15369781412)) (lf 837769595577647158)) (node (node (lf 1318945) (lf 8633995059783214399540) (lf 1318945) (lf 1318945)) (node (lf 44535120437257) (lf 5534689831825006821388) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712130791) (lf 122059750178896) (lf 16712130791) (lf 16712130791)) (lf 1053954470104891403)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080983764853276683) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3422855203) (lf 8855491096656953032756) (lf 3422855203) (lf 3422855203)) (node (lf 99739700883462732043010058) (lf 5903651734897633214476) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3318163)) (node (node (lf 42334217805837) (lf 1080966172666970136) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400875) (lf 8412670162993851039802) (lf 1400875) (lf 1400875)) (node (lf 941365585509941392) (lf 101165002719252) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293511)) (node (node (lf 3025491222364862709779) (lf 7527109337371195686940) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 12282405043) (lf 8855464086054305038408) (lf 12282405043) (lf 12282405043)) (node (lf 50033282596890) (lf 7969786161343779700768) (lf 50033282596890) (lf 50033282596890)) (lf 1026906486007955484)) (node (node (lf 102814874558611) (lf 8486421102795223040044) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 675614717875765256) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755017) (lf 122058140155952) (lf 66527500755017) (lf 66527500755017)) (lf 1026922976333217803))) (node (node (node (lf 7158066364012550996100) (lf 1117019160754192486) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 1035927976698970166) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634058124478226456714) (lf 828753600296828940) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3244303)) (node (node (lf 139275) (lf 1080973869248479256) (lf 139275) (lf 139275)) (node (lf 8633859947400709554314) (lf 9150639005135377612858) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 46734814781461) (lf 828752501456273430) (lf 46734814781461) (lf 46734814781461)) (lf 3162479)) (node (node (lf 29139004465157) (lf 9150485866255372320796) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973625493) (lf 9150639015030982262860) (lf 101716973625493) (lf 101716973625493)) (node (lf 720976) (lf 999913477223612448) (lf 720976) (lf 720976)) (lf 918828891312324652)) (node (node (lf 18143888187405) (lf 7822239241346715402292) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681115941660810297348) (lf 999890385868472328) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772434602) (lf 122059079745606) (lf 15772434602) (lf 15772434602)) (lf 116557561364544))) (node (node (node (lf 11074117765) (lf 1116978477548142616) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 8855392018564662329398) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758972044) (lf 999910177346502668) (lf 13758972044) (lf 13758972044)) (lf 3277083)) (node (node (lf 1695879) (lf 1080983764853276696) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 1053958868151468096) (lf 97318390243469) (lf 97318390243469)) (node (lf 5906251798) (lf 891795196571336726) (lf 5906251798) (lf 5906251798)) (lf 9060220952)) (node (node (lf 7822230220957683957892) (lf 8634112140179386712092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107986675685179542) (lf 8855464095949909688410) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15504007331) (lf 999917875538624548) (lf 15504007331) (lf 15504007331)) (lf 954862086377865268)) (node (node (lf 2214846487) (lf 1026919677798383668) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453701) (lf 122054918045704) (lf 44535120453701) (lf 44535120453701)) (node (lf 16174940336) (lf 122060286918724) (lf 16174940336) (lf 16174940336)) (lf 136348502523968))) (node (node (node (lf 9740205143287027277830) (lf 1053941275965161496) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879637157) (lf 981886979388473402) (lf 11879637157) (lf 11879637157)) (node (lf 1712209) (lf 6272613642368306118676) (lf 1712209) (lf 1712209)) (lf 3309867)) (node (node (lf 9731940489) (lf 7527082315773431414812) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 1117024657037197376) (lf 11879702701) (lf 11879702701)) (node (lf 66526426865689) (lf 972878684917268506) (lf 66526426865689) (lf 66526426865689)) (lf 136348770959384)) (node (node (lf 48929945346057) (lf 9150404810258172526636) (lf 48929945346057) (lf 48929945346057)) (node (lf 102816283967642) (lf 9150666053121420951658) (lf 102816283967642) (lf 102816283967642)) (node (lf 7047274535) (lf 999917875672842278) (lf 7047274535) (lf 7047274535)) (lf 954863185889493046)) (node (node (lf 35736342732825) (lf 8412670159695316156468) (lf 35736342732825) (lf 35736342732825)) (node (lf 57730333810761) (lf 6124985642184786214924) (lf 57730333810761) (lf 57730333810761)) (lf 2039929) (lf 1117004865827602439))))) (node (node (node (node (node (lf 155653) (lf 1035944471588290644) (lf 155653) (lf 155653)) (node (lf 2214797329) (lf 8412697181293080428596) (lf 2214797329) (lf 2214797329)) (node (lf 114912455614601) (lf 7305577262904345001996) (lf 114912455614601) (lf 114912455614601)) (lf 16712130777)) (node (node (lf 1138699) (lf 900819985864507416) (lf 1138699) (lf 1138699)) (node (lf 12416508041) (lf 1116994970222854202) (lf 12416508041) (lf 12416508041)) (node (lf 5436448785) (lf 999887088138846228) (lf 5436448785) (lf 5436448785)) (lf 3326257)) (node (node (lf 11879456905) (lf 8855247889082935050268) (lf 11879456905) (lf 11879456905)) (node (lf 132503030833297) (lf 8043735289215570313288) (lf 132503030833297) (lf 132503030833297)) (node (lf 136354006204616) (lf 999913476820959258) (lf 136354006204616) (lf 136354006204616)) (lf 819740903416971292)) (node (node (lf 396330512580509704) (lf 954857684640202796) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 532511) (lf 6493884492663606050824) (lf 532511) (lf 532511)) (node (lf 135255434215622) (lf 7969786166841337839658) (lf 135255434215622) (lf 135255434215622)) (lf 1116992772206690358))) (node (node (node (lf 1597573) (lf 1035953267949748324) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 7822257256844736544822) (lf 12013838499) (lf 12013838499)) (node (lf 120410416455883) (lf 7969687071156861091852) (lf 120410416455883) (lf 120410416455883)) (lf 3227913)) (node (node (lf 112710479126669) (lf 119852807749656) (lf 112710479126669) (lf 112710479126669)) (node (lf 10994736881380117200906) (lf 8486484160886587736122) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 696403) (lf 999917874464882708) (lf 696403) (lf 696403)) (lf 3342667)) (node (node (lf 10403111059) (lf 900805692213428252) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 8855491107652069310536) (lf 12282388643) (lf 12282388643)) (node (lf 122060489244826) (lf 122058140024864) (lf 122060489244826) (lf 122060489244826)) (lf 1053928084040663068)) (node (node (lf 120409073901723) (lf 9150539918246993887276) (lf 120409073901723) (lf 120409073901723)) (node (lf 1017928978064261315) (lf 7969714090555602108424) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 13282196226605860044900) (lf 999917876343930928) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 1053944576715079738))) (node (node (node (lf 4630585349) (lf 1117021358502264843) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 8855337975369133785142) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921869) (lf 7969759128750899150860) (lf 44535388921869) (lf 44535388921869)) (lf 3195157)) (node (node (lf 9961593097067841011718) (lf 1080976068271767576) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 26941055131685) (lf 1053952271081603136) (lf 26941055131685) (lf 26941055131685)) (node (lf 48384216432660) (lf 6494019608349008805910) (lf 48384216432660) (lf 48384216432660)) (lf 3187075)) (node (node (lf 99516339626131) (lf 8486457122796149047324) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 8486529211176512684116) (lf 1499191) (lf 1499191)) (node (lf 1859683) (lf 828755800930730020) (lf 1859683) (lf 1859683)) (lf 1080958477897957420)) (node (node (lf 88521223397525) (lf 8855256909476329340980) (lf 88521223397525) (lf 88521223397525)) (node (lf 6912860231) (lf 999892584891760648) (lf 6912860231) (lf 6912860231)) (node (lf 925799) (lf 122059750834256) (lf 925799) (lf 925799)) (lf 125351036977163))) (node (node (node (lf 319495) (lf 954857684640038936) (lf 319495) (lf 319495)) (node (lf 1324087979878400006) (lf 8855464076158700388406) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 663631) (lf 828744804740546580) (lf 663631) (lf 663631)) (lf 3178789)) (node (node (lf 1187857) (lf 1053968763756265496) (lf 1187857) (lf 1187857)) (node (lf 96768634421388) (lf 1080983764853276736) (lf 96768634421388) (lf 96768634421388)) (node (lf 8120901717) (lf 6272613645666841002010) (lf 8120901717) (lf 8120901717)) (lf 112159514787864)) (node (node (lf 84022336846697872777953286) (lf 810742495222071340) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16711622837) (lf 8855491117547673960538) (lf 16711622837) (lf 16711622837)) (node (lf 57731139018789) (lf 101166210383910) (lf 57731139018789) (lf 57731139018789)) (lf 1035926879670681652)) (node (node (lf 10805829787) (lf 7822320306140008218676) (lf 10805829787) (lf 10805829787)) (node (lf 57729796874311) (lf 891787499989942280) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023651) (lf 936857581124190278) (lf 2023651) (lf 2023651)) (lf 954873081225707592)))) (node (node (node (node (lf 548871) (lf 1117009264881107028) (lf 548871) (lf 548871)) (node (lf 88521290514576) (lf 9150566944242804670516) (lf 88521290514576) (lf 88521290514576)) (node (lf 972891882211819656) (lf 999880490532110348) (lf 972891882211819656) (lf 972891882211819656)) (lf 2040049)) (node (node (lf 614411) (lf 1026920777309929496) (lf 614411) (lf 614411)) (node (lf 12416589961) (lf 8633977048683239768122) (lf 12416589961) (lf 12416589961)) (node (lf 132505178595533) (lf 828755799856988180) (lf 132505178595533) (lf 132505178595533)) (lf 3195205)) (node (node (lf 14027202705) (lf 7379517370382741323804) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 8855392028460266979400) (lf 3691421747) (lf 3691421747)) (node (lf 16644776136) (lf 7969732118148251156512) (lf 16644776136) (lf 16644776136)) (lf 85771235622940)) (node (node (lf 50031738724379) (lf 1116987273641459756) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362477601) (lf 828743704423596040) (lf 4362477601) (lf 4362477601)) (node (lf 135255433986214) (lf 7453376411968333201450) (lf 135255433986214) (lf 135255433986214)) (lf 102263910039610))) (node (node (node (lf 1597575) (lf 1053968763756265483) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 8855274924974350483510) (lf 15235080355) (lf 15235080355)) (node (lf 129207314784459) (lf 828750301761896460) (lf 129207314784459) (lf 129207314784459)) (lf 3178765)) (node (node (lf 112711552835717) (lf 131948912050200) (lf 112711552835717) (lf 112711552835717)) (node (lf 102815948431523) (lf 8486529196882861523002) (lf 102815948431523) (lf 102815948431523)) (node (lf 679955) (lf 828750302432985110) (lf 679955) (lf 679955)) (lf 3342673)) (node (node (lf 14161240211) (lf 1035913683047809052) (lf 14161240211) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 8486457149184428113996) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14967062734) (lf 972865486348386336) (lf 14967062734) (lf 14967062734)) (lf 1116978478823964700)) (node (node (lf 8043618172539944263818) (lf 9150611975841031946284) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 55531042054213) (lf 6493992579054663139336) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282196226605860028488) (lf 111063023042628) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 1116994970222805003))) (node (node (node (lf 2483200005) (lf 85766202163224) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565667) (lf 8633995060882726027318) (lf 125905692565667) (lf 125905692565667)) (node (lf 43985633099788) (lf 909828289194442764) (lf 43985633099788) (lf 43985633099788)) (lf 3162391)) (node (node (lf 1433745) (lf 1035944469373550616) (lf 1433745) (lf 1433745)) (node (lf 26391299309604) (lf 1035940071326974016) (lf 26391299309604) (lf 26391299309604)) (node (lf 118761551708308) (lf 936849887629803542) (lf 118761551708308) (lf 118761551708308)) (lf 94567328481304)) (node (node (lf 117108525670533) (lf 8412697168098940895260) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 8634112170965712289876) (lf 135802102669479) (lf 135802102669479)) (node (lf 7181492323) (lf 7969786163542802956324) (lf 7181492323) (lf 7181492323)) (lf 837768496066019380)) (node (node (lf 720662262378037388) (lf 8412553066105004310580) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127007486173379) (lf 936849886690279432) (lf 127007486173379) (lf 127007486173379)) (node (lf 1648379043383132238) (lf 14899675240) (lf 1648379043383132238) (lf 1648379043383132238)) (lf 126453166161984))) (node (node (node (lf 1368199) (lf 1116987273641295896) (lf 1368199) (lf 1368199)) (node (lf 12282290339) (lf 9150620988537844842550) (lf 12282290339) (lf 12282290339)) (node (lf 14027448523) (lf 5903651739295679725588) (lf 14027448523) (lf 14027448523)) (lf 3227943)) (node (node (lf 5435957261) (lf 1117021358502264856) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 1080989262411497536) (lf 1450033) (lf 1450033)) (node (lf 729113) (lf 7969714100451206758426) (lf 729113) (lf 729113)) (lf 125353654517784)) (node (node (lf 100066162565254) (lf 6863008545114027376684) (lf 100066162565254) (lf 100066162565254)) (node (lf 3959775259) (lf 8855473108646722584676) (lf 3959775259) (lf 3959775259)) (node (lf 1876194) (lf 972878685722574886) (lf 1876194) (lf 1876194)) (lf 1116991672695062580)) (node (node (lf 14966579355) (lf 9150485879449511854132) (lf 14966579355) (lf 14966579355)) (node (lf 57729259986953) (lf 936823496263729160) (lf 57729259986953) (lf 57729259986953)) (node (lf 1859763) (lf 999917878088761418) (lf 1859763) (lf 1859763)) (lf 981896878281670732)))) (node (node (node (node (lf 286739) (lf 1035947767908483083) (lf 286739) (lf 286739)) (node (lf 10805805200) (lf 9150611980239078457396) (lf 10805805200) (lf 10805805200)) (node (lf 1663051) (lf 6493929530858903093260) (lf 1663051) (lf 1663051)) (lf 3195139)) (node (node (lf 1663115) (lf 102258876825624) (lf 1663115) (lf 1663115)) (node (lf 101166211170440) (lf 8855355991966666555450) (lf 101166211170440) (lf 101166211170440)) (node (lf 132505178579089) (lf 936849887495585812) (lf 132505178579089) (lf 132505178579089)) (lf 3162439)) (node (node (lf 1812111379) (lf 8633895967397272535068) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 9150566955237920948296) (lf 3959873587) (lf 3959873587)) (node (lf 6107578442) (lf 999890387479085088) (lf 6107578442) (lf 6107578442)) (lf 954848892238331932)) (node (node (lf 85232590957989897410068490) (lf 9150485875051465343020) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 828744803935240200) (lf 5033730115) (lf 5033730115)) (node (lf 57731273498697) (lf 101166881472560) (lf 57731273498697) (lf 57731273498697)) (lf 954865384912748602))) (node (node (node (lf 1335443) (lf 1117019159478976519) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 954863182198341686) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 999887087601975308) (lf 129207314768067) (lf 129207314768067)) (lf 3326221)) (node (node (lf 7527046280383705464964) (lf 981894675969933336) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129205167055019) (lf 8634112156672061128762) (lf 129205167055019) (lf 129205167055019)) (node (lf 14698569923) (lf 720658410730946582) (lf 14698569923) (lf 14698569923)) (lf 3228009)) (node (node (lf 29139004497941) (lf 7822320292945868685340) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140413874196) (lf 9150611993433217990732) (lf 29140413874196) (lf 29140413874196)) (node (lf 14966964382) (lf 999907979665391648) (lf 14966964382) (lf 14966964382)) (lf 94567328645164)) (node (node (lf 18143888236565) (lf 6863008549512073887796) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042021381) (lf 6272640657369000624136) (lf 55531042021381) (lf 55531042021381)) (node (lf 58830449360938) (lf 12348883012) (lf 58830449360938) (lf 58830449360938)) (lf 112155286831115))) (node (node (node (lf 10000343173) (lf 1035913683047514136) (lf 10000343173) (lf 10000343173)) (node (lf 12148056197) (lf 8412670160794827784246) (lf 12148056197) (lf 12148056197)) (node (lf 13960323274) (lf 101164465848332) (lf 13960323274) (lf 13960323274)) (lf 3162395)) (node (node (lf 1695883) (lf 1026940568519524376) (lf 1695883) (lf 1695883)) (node (lf 97318390292645) (lf 981901273039798336) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973270551) (lf 82470351962134) (lf 5973270551) (lf 5973270551)) (lf 100064886702104)) (node (node (lf 954848892909928580) (lf 8634103132980131954716) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1107986675685277862) (lf 9150639019429028773972) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15369789603) (lf 101166076461092) (lf 15369789603) (lf 15369789603)) (lf 900818890580885556)) (node (node (lf 87971467526284) (lf 918833285130879028) (lf 87971467526284) (lf 87971467526284)) (node (lf 1035941177416278150) (lf 891787497708224520) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7583965233) (lf 972891874627551300) (lf 7583965233) (lf 7583965233)) (lf 131948912050187))) (node (node (node (lf 79791760533807327459983364) (lf 900818886352863256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503646887) (lf 900822184887844922) (lf 15503646887) (lf 15503646887)) (node (lf 14966972619) (lf 7453178241490100633620) (lf 14966972619) (lf 14966972619)) (lf 3195179)) (node (node (lf 3288604689) (lf 6715425576528734748700) (lf 3288604689) (lf 3288604689)) (node (lf 1369129474381414416) (lf 1117019159478976576) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8120901717) (lf 7674611231267590848538) (lf 8120901717) (lf 8120901717)) (lf 131948911722507)) (node (node (lf 48929945346069) (lf 7822239236948668891180) (lf 48929945346069) (lf 48929945346069)) (node (lf 12550815914) (lf 9150666049822886068324) (lf 12550815914) (lf 12550815914)) (node (lf 1876132) (lf 7674737338654227218470) (lf 1876132) (lf 1876132)) (lf 100064886784054)) (node (node (lf 35736342749213) (lf 8855355988668131672116) (lf 35736342749213) (lf 35736342749213)) (node (lf 57730333745221) (lf 5682263784414951669772) (lf 57730333745221) (lf 57730333745221)) (node (lf 16712130743) (lf 122060287049816) (lf 16712130743) (lf 16712130743)) (lf 1053954472319729740)))) (node (node (node (node (lf 1106053) (lf 1117012562409111559) (lf 1106053) (lf 1106053)) (node (lf 6644080675) (lf 9150639001836842729524) (lf 6644080675) (lf 6644080675)) (node (lf 99740291179273090748661770) (lf 6272586616372495335436) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3326211)) (node (node (lf 80999653353768227677749252) (lf 1116994970222805016) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 8634031091878768312378) (lf 58827831877675) (lf 58827831877675)) (node (lf 1080978823360118928) (lf 936830091722784788) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3342663)) (node (node (lf 10134659219) (lf 8043618171436002656284) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 9150611991234194735176) (lf 12550840499) (lf 12550840499)) (node (lf 122610245066907) (lf 101165807730720) (lf 122610245066907) (lf 122610245066907)) (lf 1026906486276390940)) (node (node (lf 120407060603027) (lf 8855355984270085161004) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 999883788798607368) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642341) (lf 101166881767472) (lf 66528037642341) (lf 66528037642341)) (lf 1026922978950807610))) (node (node (node (lf 1089541) (lf 1080992560946429963) (lf 1089541) (lf 1089541)) (node (lf 55528357404677) (lf 1080963973643763766) (lf 55528357404677) (lf 55528357404677)) (node (lf 8634058123378647646346) (lf 7305658327697637818380) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3260687)) (node (node (lf 253969) (lf 1117002666804314136) (lf 253969) (lf 253969)) (node (lf 8633913991695816810634) (lf 9150666026733141884986) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933972254741) (lf 7969732112650693017622) (lf 48933972254741) (lf 48933972254741)) (lf 3285391)) (node (node (lf 46732801187861) (lf 7822338307344378200092) (lf 46732801187861) (lf 46732801187861)) (node (lf 101167217918116) (lf 9150666036628746534988) (lf 101167217918116) (lf 101167217918116)) (node (lf 720928) (lf 999917875270189088) (lf 720928) (lf 720928)) (lf 981879286095626284)) (node (node (lf 17594132414484) (lf 8043600170231632674868) (lf 17594132414484) (lf 17594132414484)) (node (lf 97926681115943860034904068) (lf 747672311913824264) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15772237994) (lf 108864000032838) (lf 15772237994) (lf 15772237994)) (lf 119852807749639))) (node (node (node (lf 11074183301) (lf 819749693805658136) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 9150539923744552026166) (lf 125906229502117) (lf 125906229502117)) (node (lf 13960323212) (lf 999913475881435148) (lf 13960323212) (lf 13960323212)) (lf 3178785)) (node (node (lf 1433759) (lf 1117012562409111576) (lf 1433759) (lf 1433759)) (node (lf 96768634470564) (lf 1080980466318344256) (lf 96768634470564) (lf 96768634470564)) (node (lf 5503500310) (lf 7674755344256643710998) (lf 5503500310) (lf 5503500310)) (lf 4295163915)) (node (node (lf 954862087519248516) (lf 9150620974244193681436) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1107986125593821334) (lf 9150612001129799385178) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15772442819) (lf 828755801064947750) (lf 15772442819) (lf 15772442819)) (lf 981883684142137396)) (node (node (lf 270367) (lf 1035926877187342388) (lf 270367) (lf 270367)) (node (lf 48933166964805) (lf 74773770567688) (lf 48933166964805) (lf 48933166964805)) (node (lf 811091) (lf 118754235842628) (lf 811091) (lf 811091)) (lf 136347495432203))) (node (node (node (lf 9731907717) (lf 1080962874132037656) (lf 9731907717) (lf 9731907717)) (node (lf 12416508069) (lf 1026922976333267002) (lf 12416508069) (lf 12416508069)) (node (lf 5436465229) (lf 828750302298767380) (lf 5436465229) (lf 5436465229)) (lf 3178801)) (node (node (lf 10805715085) (lf 8043591149838238384156) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849709) (lf 7822338331533634011208) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120901705) (lf 122058139975706) (lf 8120901705) (lf 8120901705)) (lf 774704900767711243)) (node (node (lf 18143619751945) (lf 837764092986343468) (lf 18143619751945) (lf 18143619751945)) (node (lf 102816283967642) (lf 5460866824533992112136) (lf 102816283967642) (lf 102816283967642)) (node (lf 57731273252903) (lf 972868785957175334) (lf 57731273252903) (lf 57731273252903)) (lf 981884780365135883)) (node (node (lf 2214830105) (lf 8486457135990288580660) (lf 2214830105) (lf 2214830105)) (node (lf 48933703852041) (lf 6272559594774731063308) (lf 48933703852041) (lf 48933703852041)) (lf 8121024600) (lf 1117004866834595916))))) (node (node (node (node (node (lf 286725) (lf 1053958870097805396) (lf 286725) (lf 286725)) (node (lf 4362346521) (lf 8486484157588052852788) (lf 4362346521) (lf 4362346521)) (node (lf 119310502125705) (lf 7453151215494289850380) (lf 119310502125705) (lf 119310502125705)) (lf 16712130745)) (node (node (lf 106507) (lf 918834384642424856) (lf 106507) (lf 106507)) (node (lf 12416589989) (lf 7527172404258653405242) (lf 12416589989) (lf 12416589989)) (node (lf 7583965257) (lf 720657311219318804) (lf 7583965257) (lf 7583965257)) (lf 3309887)) (node (node (lf 14026940553) (lf 9150395794262824747036) (lf 14026940553) (lf 14026940553)) (node (lf 16174686353) (lf 8412670170690432434248) (lf 16174686353) (lf 16174686353)) (node (lf 14564360392) (lf 936833391868379162) (lf 14564360392) (lf 14564360392)) (lf 837755296490422283)) (node (node (lf 396334361072549896) (lf 981879282807078956) (lf 396334361072549896) (lf 396334361072549896)) (node (lf 483383) (lf 7969624018563054534664) (lf 483383) (lf 483383)) (node (lf 135255434215590) (lf 891813892698193962) (lf 135255434215590) (lf 135255434215590)) (lf 1116992771199516683))) (node (node (node (lf 1138823) (lf 1053967666459263076) (lf 1138823) (lf 1138823)) (node (lf 15235063971) (lf 8043618185729653817398) (lf 15235063971) (lf 15235063971)) (node (lf 129206509478091) (lf 999883789067042828) (lf 129206509478091) (lf 129206509478091)) (lf 3260681)) (node (node (lf 112711552868493) (lf 125351036977176) (lf 112711552868493) (lf 112711552868493)) (node (lf 96218878664867) (lf 8634058113476532584506) (lf 96218878664867) (lf 96218878664867)) (node (lf 6107603027) (lf 5903651740395191353366) (lf 6107603027) (lf 6107603027)) (lf 3178833)) (node (node (lf 12013723795) (lf 954848888547180572) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 9150639012831959007304) (lf 12282388627) (lf 12282388627)) (node (lf 122060489179290) (lf 101165808025632) (lf 122060489179290) (lf 122060489179290)) (lf 1080949679992307723)) (node (node (lf 120409073868947) (lf 8486484153190006341676) (lf 120409073868947) (lf 120409073868947)) (node (lf 55530505150531) (lf 999887087333539848) (lf 55530505150531) (lf 55530505150531)) (node (lf 13282160193960349040712) (lf 972874283515314224) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 1080966172666970123))) (node (node (node (lf 1409392645) (lf 1117021359777448042) (lf 1409392645) (lf 1409392645)) (node (lf 12148056227) (lf 9150485880549023481910) (lf 12148056227) (lf 12148056227)) (node (lf 42336231399437) (lf 828759097855049740) (lf 42336231399437) (lf 42336231399437)) (lf 3227925)) (node (node (lf 1187979) (lf 1117004865827602456) (lf 1187979) (lf 1187979)) (node (lf 26941055131661) (lf 1080973869248479296) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530389) (lf 7969786155846221561878) (lf 119311307530389) (lf 119311307530389)) (lf 3219847)) (node (node (lf 117108525670547) (lf 8634031075386093895708) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691307031) (lf 8634103163766457532500) (lf 3691307031) (lf 3691307031)) (node (lf 6913040483) (lf 7305676355290286866468) (lf 6913040483) (lf 6913040483)) (lf 1116987273641295883)) (node (node (lf 88521223397517) (lf 9150404814656219037748) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217785703672605851654) (lf 7969786148149640167432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 925775) (lf 114361558171728) (lf 925775) (lf 925775)) (lf 125353654517824))) (node (node (node (lf 581639) (lf 981879282806915096) (lf 581639) (lf 581639)) (node (lf 1324114368157466630) (lf 9150611981338590085174) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5302214727) (lf 7674521155976508391444) (lf 5302214727) (lf 5302214727)) (lf 3227941)) (node (node (lf 1140957193) (lf 1080990361923141656) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 1117012562409111616) (lf 11879702699) (lf 11879702699)) (node (lf 5973385241) (lf 828750302701420570) (lf 5973385241) (lf 5973385241)) (lf 116557292929048)) (node (node (lf 100615985488019) (lf 7822230229749414133804) (lf 100615985488019) (lf 100615985488019)) (node (lf 136351858475188) (lf 9150639022727563657306) (lf 136351858475188) (lf 136351858475188)) (node (lf 57181383442500) (lf 891813892429758502) (lf 57181383442500) (lf 57181383442500)) (lf 1053941277911760948)) (node (node (lf 10805829783) (lf 8043681235024925491252) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453641) (lf 999910177078067208) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023635) (lf 999917877820325958) (lf 2023635) (lf 2023635)) (lf 1117002666804314119)))) (node (node (node (node (lf 155659) (lf 1117009265149542484) (lf 155659) (lf 155659)) (node (lf 10805821596) (lf 8486529193584326639668) (lf 10805821596) (lf 10805821596)) (node (lf 114362699792520) (lf 666609717644263436) (lf 114362699792520) (lf 114362699792520)) (lf 2031856)) (node (node (lf 1155211) (lf 1035927976698888216) (lf 1155211) (lf 1155211)) (node (lf 828759099600830600) (lf 8855337977568157040698) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 132505178595529) (lf 7674611227969055965204) (lf 132505178595529) (lf 132505178595529)) (lf 3227973)) (node (node (lf 7674638256168252833928) (lf 7822239228152575868956) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959857203) (lf 9150539933640156676168) (lf 3959857203) (lf 3959857203)) (node (lf 136354006204616) (lf 999889287967440928) (lf 136354006204616) (lf 136354006204616)) (lf 918820090991050763)) (node (node (lf 50031738740763) (lf 7527172396562072010796) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362469408) (lf 7969660047360073564168) (lf 4362469408) (lf 4362469408)) (node (lf 1108012517094375590) (lf 7674737340853250474026) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 900822189115768890))) (node (node (node (lf 1204363) (lf 1053968765970890854) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 9150422830154240180278) (lf 12013887651) (lf 12013887651)) (node (lf 120410416439491) (lf 7305631306099873546252) (lf 120410416439491) (lf 120410416439491)) (lf 3195149)) (node (node (lf 112711552966797) (lf 136347495432216) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204227498147) (lf 8634103149472806371386) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698586323) (lf 7305631311597431685142) (lf 14698586323) (lf 14698586323)) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 1053928081825726492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 8634031101774372962380) (lf 1482805) (lf 1482805)) (node (lf 122610177917086) (lf 122056528658464) (lf 122610177917086) (lf 122610177917086)) (lf 837764092583575563)) (node (node (lf 8043618171440365453450) (lf 9150620983040286703660) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55531042086981) (lf 828752500516749320) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925227) (lf 114361557975108) (lf 1925227) (lf 1925227)) (lf 1116994971498381370))) (node (node (node (lf 4630683653) (lf 900805692213133336) (lf 4630683653) (lf 4630683653)) (node (lf 12148121765) (lf 8855355989767643299894) (lf 12148121765) (lf 12148121765)) (node (lf 42336164282380) (lf 936849886958714892) (lf 42336164282380) (lf 42336164282380)) (lf 3227927)) (node (node (lf 1695889) (lf 1053958868151468056) (lf 1695889) (lf 1695889)) (node (lf 26391299309580) (lf 1053954470104891456) (lf 26391299309580) (lf 26391299309580)) (node (lf 14295908500) (lf 972878684648833046) (lf 14295908500) (lf 14295908500)) (lf 98965106622488)) (node (node (lf 117110136348821) (lf 8634058096983858167836) (lf 117110136348821) (lf 117110136348821)) (node (lf 100617327796375) (lf 8855473099850629562452) (lf 100617327796375) (lf 100617327796375)) (node (lf 15504023779) (lf 936849888569327652) (lf 15504023779) (lf 15504023779)) (lf 98965106720820)) (node (node (lf 87971467575444) (lf 8633913994989921583156) (lf 87971467575444) (lf 87971467575444)) (node (lf 927851487757353094) (lf 972878683709308936) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1974385) (lf 936857579513495620) (lf 1974385) (lf 1974385)) (lf 128651921014848))) (node (node (node (lf 1630343) (lf 819754091852234776) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 8855491097756464660534) (lf 15503515811) (lf 15503515811)) (node (lf 14027448519) (lf 6272586620770541846548) (lf 14027448519) (lf 14027448519)) (lf 3309863)) (node (node (lf 2214731785) (lf 1117024657037197336) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605713) (lf 1117018059967332416) (lf 35737416605713) (lf 35737416605713)) (node (lf 8120901705) (lf 999887088541499418) (lf 8120901705) (lf 8120901705)) (lf 126452897726488)) (node (node (lf 819742003734659206) (lf 819749694476828716) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 32439015923739) (lf 9150621013826612281444) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369781412) (lf 122058140074022) (lf 15369781412) (lf 15369781412)) (lf 1116991671687872523)) (node (node (lf 14966579351) (lf 7822338320538517733428) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852101) (lf 999917873659576328) (lf 48933703852101) (lf 48933703852101)) (node (lf 1728691) (lf 999917878491414608) (lf 1728691) (lf 1728691)) (lf 1026932874555457612)))) (node (node (node (node (lf 548883) (lf 1053962166686400523) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 8634112153373526245428) (lf 2617548835) (lf 2617548835)) (node (lf 58829040083011) (lf 7674521151578461880332) (lf 58829040083011) (lf 58829040083011)) (lf 3227907)) (node (node (lf 1155085) (lf 900822184887795736) (lf 1155085) (lf 1155085)) (node (lf 101166882275464) (lf 9150503897146556252218) (lf 101166882275464) (lf 101166882275464)) (node (lf 132505178546321) (lf 972878684514615316) (lf 132505178546321) (lf 132505178546321)) (lf 3211591)) (node (node (lf 1812127763) (lf 9150404801462079504412) (lf 1812127763) (lf 1812127763)) (node (lf 3959840803) (lf 8486529204579442917448) (lf 3959840803) (lf 3959840803)) (node (lf 6107578394) (lf 7453250305681208459296) (lf 6107578394) (lf 6107578394)) (lf 981870486713761803)) (node (node (lf 102815008792731) (lf 7822338316140471222316) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033746499) (lf 7969669054559328321544) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642343) (lf 936849889374634032) (lf 66528037642343) (lf 66528037642343)) (lf 981886979388424203))) (node (node (node (lf 1597587) (lf 1117019160485757030) (lf 1597587) (lf 1597587)) (node (lf 55528357404707) (lf 981884780365217846) (lf 55528357404707) (lf 55528357404707)) (node (lf 8043708269824413548682) (lf 828752500785184780) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3162383)) (node (node (lf 7527046286980976582794) (lf 1035937872303685656) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 129205167022243) (lf 8855473085556978401338) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698569875) (lf 6272631657866327261206) (lf 14698569875) (lf 14698569875)) (lf 3309929)) (node (node (lf 46731190542357) (lf 8412616103305648078876) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557064724) (lf 8855473095452583051340) (lf 3557064724) (lf 3557064724)) (node (lf 122610177917086) (lf 891800694129475616) (lf 122610177917086) (lf 122610177917086)) (lf 918828891043889196)) (node (node (lf 18143888236557) (lf 819754092523339828) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926090784102505085681668) (lf 828753600028393480) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 129207851638955) (lf 936857586492899398) (lf 129207851638955) (lf 129207851638955)) (lf 112159514787904))) (node (node (node (lf 11074084997) (lf 1053928081825431576) (lf 11074084997) (lf 11074084997)) (node (lf 15369412773) (lf 8486457137089800208438) (lf 15369412773) (lf 15369412773)) (node (lf 114362968260748) (lf 972854491232108556) (lf 114362968260748) (lf 114362968260748)) (lf 3195163)) (node (node (lf 1302663) (lf 1035947767908483096) (lf 1302663) (lf 1302663)) (node (lf 97318390292621) (lf 1026937269984591936) (lf 97318390292621) (lf 97318390292621)) (node (lf 5570617367) (lf 7674737329858134196246) (lf 5570617367) (lf 5570617367)) (lf 102258473893899)) (node (node (lf 954862087519248530) (lf 8855464061865049227292) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1107986675685277846) (lf 9150666041026793046100) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15772475619) (lf 972867685371641892) (lf 15772475619) (lf 15772475619)) (lf 918833289358835764)) (node (node (lf 1302559) (lf 954862082686713908) (lf 1302559) (lf 1302559)) (node (lf 1035941177349128326) (lf 936823494653018120) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454063665) (lf 122059749982276) (lf 62129454063665) (lf 62129454063665)) (lf 131950724382784))) (node (node (node (lf 9740205138888510980100) (lf 1026919677798285336) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127005875298467) (lf 918836583665762362) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966972615) (lf 7969687075554907602964) (lf 14966972615) (lf 14966972615)) (lf 3244331)) (node (node (lf 5436088337) (lf 810733699129049116) (lf 5436088337) (lf 5436088337)) (node (lf 1369155862660481040) (lf 1080992560946430016) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 5973385241) (lf 7674638252865355120666) (lf 5973385241) (lf 5973385241)) (lf 136348502523928)) (node (node (lf 18143619768329) (lf 8043600165833586163756) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550815898) (lf 9150639029324633423974) (lf 12550815898) (lf 12550815898)) (node (lf 1892455) (lf 999907980068044838) (lf 1892455) (lf 1892455)) (lf 900819990092513334)) (node (node (lf 2214846493) (lf 9150503893848021368884) (lf 2214846493) (lf 2214846493)) (node (lf 48933166948361) (lf 5903624713299868942348) (lf 48933166948361) (lf 48933166948361)) (lf 16577781943) (lf 1080976068271767563)))) (node (node (node (node (lf 1138821) (lf 1117012563415990362) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 9150666023434607001652) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 828747003226963980) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3350935)) (node (node (lf 81000833945388945089052676) (lf 109955995140120) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10994520700901422022666) (lf 8855392020763685584954) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1080978823360086160) (lf 122055723352084) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3162443)) (node (node (lf 10403094675) (lf 8412553052910864777244) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 8634112164368642523208) (lf 12148170915) (lf 12148170915)) (node (lf 122610245001371) (lf 891813892027105312) (lf 122610245001371) (lf 122610245001371)) (lf 1035913683047514123)) (node (node (lf 120409073885339) (lf 9150503889449974857772) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235342531) (lf 828750301493461000) (lf 15235342531) (lf 15235342531)) (node (lf 62129454227529) (lf 972874282441408560) (lf 62129454227529) (lf 62129454227529)) (lf 1035930175722176523))) (node (node (node (lf 872488965) (lf 1080992562758418538) (lf 872488965) (lf 872488965)) (node (lf 55528894275589) (lf 1116992771199598646) (lf 55528894275589) (lf 55528894275589)) (node (lf 8634058124478159274122) (lf 828755799320117260) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3293455)) (node (node (lf 647185) (lf 954875276826345496) (lf 647185) (lf 647185)) (node (lf 8633913990596238000266) (lf 981894675969933376) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48384216547396) (lf 999889287296352278) (lf 48384216547396) (lf 48384216547396)) (lf 3309935)) (node (node (lf 83417800140907063963435012) (lf 8633995046589074866204) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101167217918100) (lf 8412697198885266473044) (lf 101167217918100) (lf 101167217918100)) (node (lf 655392) (lf 972865487422292000) (lf 655392) (lf 655392)) (lf 1035922479140667403)) (node (node (lf 17594132414476) (lf 8412535051706494795828) (lf 17594132414476) (lf 17594132414476)) (node (lf 1630279) (lf 6494019600652427411464) (lf 1630279) (lf 1630279)) (node (lf 129207784521898) (lf 936859785516154954) (lf 129207784521898) (lf 129207784521898)) (lf 119852807749643))) (node (node (node (lf 738671712145571973) (lf 94562295316504) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 125905692565637) (lf 8634058111277509328950) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 5682272796012252938260) (lf 1695823) (lf 1695823)) (lf 3211553)) (node (node (lf 1695903) (lf 1035953265466703896) (lf 1695903) (lf 1695903)) (node (lf 792728653582860428) (lf 1117009263874179136) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1777753) (lf 999913476552523798) (lf 1777753) (lf 1777753)) (lf 9328656408)) (node (node (lf 1237015) (lf 8855491083462813499420) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 8634112174264247173210) (lf 12416639157) (lf 12416639157)) (node (lf 15772442787) (lf 7305676356389798494246) (lf 15772442787) (lf 15772442787)) (lf 1026919680147488820)) (node (node (lf 2080595991) (lf 1053941275965259828) (lf 2080595991) (lf 2080595991)) (node (lf 57729259987013) (lf 7674737322161552801800) (lf 57729259987013) (lf 57729259987013)) (node (lf 811059) (lf 7674755370644922777670) (lf 811059) (lf 811059)) (lf 136348770959424))) (node (node (node (lf 13490004101) (lf 1116991671687872536) (lf 13490004101) (lf 13490004101)) (node (lf 11208532105) (lf 1035930175722225722) (lf 11208532105) (lf 11208532105)) (node (lf 7583965263) (lf 7305631310497920057364) (lf 7583965263) (lf 7583965263)) (lf 3211569)) (node (node (lf 11879456909) (lf 8412526031313100505116) (lf 11879456909) (lf 11879456909)) (node (lf 16174686383) (lf 8043699260418551283784) (lf 16174686383) (lf 16174686383)) (node (lf 5973286937) (lf 7674737332057157451802) (lf 5973286937) (lf 5973286937)) (lf 774704907143184412)) (node (node (lf 48930482233365) (lf 9150422824656682041388) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362559543) (lf 5903588682303826657288) (lf 4362559543) (lf 4362559543)) (node (lf 6912794663) (lf 122056931606566) (lf 6912794663) (lf 6912794663)) (lf 1035927978913873974)) (node (node (lf 35736342732817) (lf 8634031088580233429044) (lf 35736342732817) (lf 35736342732817)) (node (lf 57729796874249) (lf 6493920523659648335884) (lf 57729796874249) (lf 57729796874249)) (lf 991336) (lf 981901273039798279))))) (node (node (node (node (node (lf 548869) (lf 1080980466318344203) (lf 548869) (lf 548869)) (node (lf 87045020344130017658339344) (lf 8634058110177997701172) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 119311039013001) (lf 7674512144379207122956) (lf 119311039013001) (lf 119311039013001)) (lf 16711884985)) (node (node (lf 221195) (lf 954863182198259736) (lf 221195) (lf 221195)) (node (lf 11879620745) (lf 8412616119798322495546) (lf 11879620745) (lf 11879620745)) (node (lf 101553901283135817486237712) (lf 7674584206371291693076) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3350935)) (node (node (lf 11879587985) (lf 6863008536317934354460) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026328720) (lf 8486457146985404858440) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16644776148) (lf 972862188887408666) (lf 16644776148) (lf 16644776148)) (lf 837755301926486044)) (node (node (lf 396334361072533512) (lf 1026915279751872556) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 483359) (lf 999876092217098248) (lf 483359) (lf 483359)) (node (lf 127008761233574) (lf 972878685991010346) (lf 127008761233574) (lf 127008761233574)) (lf 1116992772475125814))) (node (node (node (lf 1204359) (lf 1080989262411497483) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 8412553067204515938358) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 6051252709085342334988) (lf 120410282221763) (lf 120410282221763)) (lf 3293449)) (node (node (lf 95118293049477) (lf 126450682822680) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816082665643) (lf 8855419042361449857082) (lf 102816082665643) (lf 102816082665643)) (node (lf 745555) (lf 7674539171474529533974) (lf 745555) (lf 745555)) (lf 3211601)) (node (node (lf 14161207443) (lf 981870486714056732) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 9150666034429723279432) (lf 12550824099) (lf 12550824099)) (node (lf 120410617757850) (lf 891800691847757856) (lf 120410617757850) (lf 120410617757850)) (lf 1116978478555529244)) (node (node (lf 6862900449933387776138) (lf 8634058105779951190060) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 46734412161093) (lf 720650714149552136) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196222757368004680) (lf 122057602695216) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 1080966174479351866))) (node (node (node (lf 2483134469) (lf 810733698323546136) (lf 2483134469) (lf 2483134469)) (node (lf 15369281699) (lf 7822338321638029361206) (lf 15369281699) (lf 15369281699)) (node (lf 44535388872717) (lf 7969786150348663422988) (lf 44535388872717) (lf 44535388872717)) (lf 3277077)) (node (node (lf 1187975) (lf 981901273039798296) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 1117002666804314176) (lf 24741897609229) (lf 24741897609229)) (node (lf 14497259730) (lf 101165136642070) (lf 14497259730) (lf 14497259730)) (lf 85770966892568)) (node (node (lf 117110136283283) (lf 8855392004271011168284) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957927) (lf 8855464092651374805076) (lf 101717107957927) (lf 101717107957927)) (node (lf 7181475939) (lf 7969759141945038684196) (lf 7181475939) (lf 7181475939)) (lf 1116987274916986924)) (node (node (lf 86322065875085) (lf 837768491032854580) (lf 86322065875085) (lf 86322065875085)) (node (lf 127007083520195) (lf 101164197117960) (lf 127007083520195) (lf 127007083520195)) (node (lf 876647) (lf 122060287705176) (lf 876647) (lf 876647)) (lf 126452897726528))) (node (node (node (lf 1122439) (lf 1026915279751708696) (lf 1122439) (lf 1122439)) (node (lf 1324114369164140550) (lf 8634112154473037873206) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 647243) (lf 7969669061156398088212) (lf 647243) (lf 647243)) (lf 3162407)) (node (node (lf 2214731789) (lf 1117019159478976536) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 1035953265466703936) (lf 11879702695) (lf 11879702695)) (node (lf 729161) (lf 7305631313796454940698) (lf 729161) (lf 729161)) (lf 116557561364504)) (node (node (lf 86871553228934) (lf 8633886968994110799916) (lf 86871553228934) (lf 86871553228934)) (node (lf 1531963) (lf 9150666044325327929434) (lf 1531963) (lf 1531963)) (node (lf 57181383442468) (lf 909828290939273254) (lf 57181383442468) (lf 57181383442468)) (lf 1053941278180196404)) (node (node (lf 14966595743) (lf 8412616116499787612212) (lf 14966595743) (lf 14966595743)) (node (lf 57730333745223) (lf 7969930263337716285448) (lf 57730333745223) (lf 57730333745223)) (node (lf 2023603) (lf 972886378143219782) (lf 2023603) (lf 2023603)) (lf 1117002667811340360)))) (node (node (node (node (lf 286731) (lf 1026940568519524363) (lf 286731) (lf 286731)) (node (lf 88521290514576) (lf 8634103146174271488052) (lf 88521290514576) (lf 88521290514576)) (node (lf 118760746303624) (lf 6051207673089068548108) (lf 118760746303624) (lf 118760746303624)) (lf 3162371)) (node (node (lf 1269899) (lf 1080963973643681816) (lf 1269899) (lf 1269899)) (node (lf 101166882275492) (lf 9150485882748046737466) (lf 101166882275492) (lf 101166882275492)) (node (lf 132505178579145) (lf 101165002424340) (lf 132505178579145) (lf 132505178579145)) (lf 3260741)) (node (node (lf 1204243) (lf 8043600157037493141532) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 8412697192288196706376) (lf 3557187619) (lf 3557187619)) (node (lf 1794139) (lf 828753601639006240) (lf 1794139) (lf 1794139)) (lf 918820095219302428)) (node (node (lf 85231410240267290920763402) (lf 7822320301741961707564) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 999880490263674888) (lf 1597507) (lf 1597507)) (node (lf 62129454243941) (lf 999917875941277738) (lf 62129454243941) (lf 62129454243941)) (lf 918836583665713163))) (node (node (node (lf 1335435) (lf 1080990361923141643) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 900819985864589366) (lf 15235113123) (lf 15235113123)) (node (lf 129206509461699) (lf 7453205258689818394636) (lf 129206509461699) (lf 129206509461699)) (lf 3244301)) (node (node (lf 6346382602072256233604) (lf 918844280247222296) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129205167038635) (lf 8855464078357723643962) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916739) (lf 7969714098252183502870) (lf 14295916739) (lf 14295916739)) (lf 3178857)) (node (node (lf 1220629) (lf 1080949679992602652) (lf 1220629) (lf 1220629)) (node (lf 3557179428) (lf 9150539935839179931724) (lf 3557179428) (lf 3557179428)) (node (lf 14967062686) (lf 87967910101024) (lf 14967062686) (lf 14967062686)) (lf 837764098019508268)) (node (node (lf 8043618172539877081226) (lf 9150638997438796218412) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 46734412128261) (lf 7969732104954111623176) (lf 46734412128261) (lf 46734412128261)) (node (lf 7181459531) (lf 118759604551748) (lf 7181459531) (lf 7181459531)) (lf 109960223064128))) (node (node (node (lf 4630814725) (lf 954848888546885656) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 9150503894947532996662) (lf 11611185285) (lf 11611185285)) (node (lf 43985633050636) (lf 972878683977744396) (lf 43985633050636) (lf 43985633050636)) (lf 3277079)) (node (node (lf 1302667) (lf 1080980466318344216) (lf 1302667) (lf 1302667)) (node (lf 24741830492172) (lf 1080976068271767616) (lf 24741830492172) (lf 24741830492172)) (node (lf 14497259668) (lf 122058139942934) (lf 14497259668) (lf 14497259668)) (lf 98965375057944)) (node (node (lf 117110136283269) (lf 8855419025868775440412) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968320663) (lf 9150621005030519259220) (lf 135801968320663) (lf 135801968320663)) (node (lf 15772459235) (lf 972878685588357156) (lf 15772459235) (lf 15772459235)) (lf 98960341893131)) (node (node (lf 87971467575436) (lf 9150422829054728552500) (lf 87971467575436) (lf 87971467575436)) (node (lf 8486430125394151096454) (lf 122058139828232) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584161873) (lf 972886377069330500) (lf 7584161873) (lf 7584161873)) (lf 128649974513675))) (node (node (node (lf 1122313) (lf 837768490630152216) (lf 1122313) (lf 1122313)) (node (lf 12282355879) (lf 9150639002936354357302) (lf 12282355879) (lf 12282355879)) (node (lf 14966989007) (lf 828747003763834900) (lf 14966989007) (lf 14966989007)) (lf 3326247)) (node (node (lf 3288473609) (lf 8633850931400998748188) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 1053968763756265536) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120901657) (lf 828753601236353050) (lf 8120901657) (lf 8120901657)) (lf 126450682494987)) (node (node (lf 18143619768341) (lf 7379517379178834346028) (lf 18143619768341) (lf 18143619768341)) (node (lf 32438948806682) (lf 8855491123045232099428) (lf 32438948806682) (lf 32438948806682)) (node (lf 15369781412) (lf 101166210678822) (lf 15369781412) (lf 15369781412)) (lf 1116991672963498036)) (node (node (lf 999887088878043286) (lf 8412634130898297126964) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 57729796874309) (lf 972852293282758664) (lf 57729796874309) (lf 57729796874309)) (node (lf 135255098540210) (lf 972891875701358672) (lf 135255098540210) (lf 135255098540210)) (lf 1035940071326973963)))) (node (node (node (node (lf 548899) (lf 1053962168901124186) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 9150620987438333214772) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 7969669056758351577100) (lf 58829979623499) (lf 58829979623499)) (lf 3252619)) (node (node (lf 42333143932933) (lf 954865381221548056) (lf 42333143932933) (lf 42333143932933)) (node (lf 101166882259080) (lf 8043735281518988918842) (lf 101166882259080) (lf 101166882259080)) (node (lf 1080978823360118984) (lf 122058139926548) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3227975)) (node (node (lf 3422740499) (lf 837755296893321244) (lf 3422740499) (lf 3422740499)) (node (lf 3959840787) (lf 8634103157169387765832) (lf 3959840787) (lf 3959840787)) (node (lf 6107512858) (lf 828759099197227040) (lf 6107512858) (lf 6107512858)) (lf 981870490002604060)) (node (node (lf 120407194837147) (lf 8412634126500250615852) (lf 120407194837147) (lf 120407194837147)) (node (lf 6644359235) (lf 999881589775319048) (lf 6644359235) (lf 6644359235)) (node (lf 62129454243913) (lf 972878686393663536) (lf 62129454243913) (lf 62129454243913)) (lf 981886982677020730))) (node (node (node (lf 1597603) (lf 1117019159478976523) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 1026920777310011446) (lf 55528894275619) (lf 55528894275619)) (node (lf 8634004080183119200394) (lf 7969732107153134878732) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3211535)) (node (node (lf 7527046286980775231620) (lf 1053952271081603096) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6862972516324592599178) (lf 9150620990736868098106) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1744981) (lf 6493992586751244533782) (lf 1744981) (lf 1744981)) (lf 3342697)) (node (node (lf 46732801155093) (lf 8633977032190565351452) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 9150621000632472748108) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973352481) (lf 999910178688679968) (lf 5973352481) (lf 5973352481)) (lf 918828887084204043)) (node (node (lf 15944730714125) (lf 7527091336166825705524) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 7453232278088559411208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772434634) (lf 972886383511928902) (lf 15772434634) (lf 15772434634)) (lf 116557292929088))) (node (node (node (lf 10000375941) (lf 1080949679992307736) (lf 10000375941) (lf 10000375941)) (node (lf 15369281669) (lf 8634031089679745056822) (lf 15369281669) (lf 15369281669)) (node (lf 114362968260748) (lf 7674737324360576057356) (lf 114362968260748) (lf 114362968260748)) (lf 3244315)) (node (node (lf 1433735) (lf 1053962166686400536) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 1035944469373550656) (lf 95119232770189) (lf 95119232770189)) (node (lf 5906251846) (lf 999907978994302998) (lf 5906251846) (lf 5906251846)) (lf 102263909990424)) (node (node (lf 954862087049461892) (lf 9150611967044938924060) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076626847213796245654) (lf 8634103167064992415834) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007363) (lf 999913477492047908) (lf 15504007363) (lf 15504007363)) (lf 954862086109429812)) (node (node (lf 2214846491) (lf 981883680853590068) (lf 2214846491) (lf 2214846491)) (node (lf 1646665) (lf 972852292208853000) (lf 1646665) (lf 1646665)) (node (lf 16174948529) (lf 114356189265988) (lf 16174948529) (lf 16174948529)) (lf 136347495432199))) (node (node (node (lf 9740205143286557491204) (lf 1035926877187244056) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8486322024707295297670) (lf 954865381221597242) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 999913480378728646) (lf 6125039689778361270292) (lf 999913480378728646) (lf 999913480378728646)) (lf 3260715)) (node (node (lf 5436219409) (lf 7379508363183486566428) (lf 5436219409) (lf 5436219409)) (node (lf 1369155863667154960) (lf 1117021358502264896) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 66526426865737) (lf 936849887898239002) (lf 66526426865737) (lf 66526426865737)) (lf 136347495104523)) (node (node (lf 48930482233367) (lf 8855256905078282829868) (lf 48930482233367) (lf 48930482233367)) (node (lf 12550750362) (lf 9150666050922397696102) (lf 12550750362) (lf 12550750362)) (node (lf 7047274567) (lf 909818391173873702) (lf 7047274567) (lf 7047274567)) (lf 900819990360948790)) (node (node (lf 4362346527) (lf 8043735278220454035508) (lf 4362346527) (lf 4362346527)) (node (lf 57729259970569) (lf 6051198665889813790732) (lf 57729259970569) (lf 57729259970569)) (lf 136356019617974) (lf 1080976070084001868)))) (node (node (node (node (lf 1204357) (lf 1117012562409111563) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 7379535399074901999670) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 7305604284502109274124) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3178761)) (node (node (lf 81000834017446539126980612) (lf 112155286831128) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994736873683535806474) (lf 9150539925943575281722) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1080978823225868432) (lf 999907978860085268) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3195211)) (node (node (lf 12013707411) (lf 8633913981795782049820) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 8855473093253559795784) (lf 12148170899) (lf 12148170899)) (node (lf 120410684874907) (lf 936849888300892192) (lf 120410684874907) (lf 120410684874907)) (lf 1053928083772227612)) (node (node (lf 102815008776339) (lf 8486457131592242069548) (lf 102815008776339) (lf 102815008776339)) (node (lf 14161633475) (lf 720650711733633032) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738633) (lf 7969930285327948841008) (lf 66527500738633) (lf 66527500738633)) (lf 1035930178205564986))) (node (node (node (lf 1409359877) (lf 1117021358502264839) (lf 1409359877) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 7822320307239519846454) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1679437) (lf 7305676342096147333132) (lf 1679437) (lf 1679437)) (lf 3326223)) (node (node (lf 647179) (lf 981896874993221656) (lf 647179) (lf 647179)) (node (lf 8633913991695749628042) (lf 1026930672914726976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48384216547348) (lf 828753600967917590) (lf 48384216547348) (lf 48384216547348)) (lf 3342703)) (node (node (lf 83418980732527781374738436) (lf 9150503880653881835548) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 99517749035156) (lf 8634058127770183745620) (lf 99517749035156) (lf 99517749035156)) (node (lf 5906235424) (lf 122056528953376) (lf 5906235424) (lf 5906235424)) (lf 1053936880133685292)) (node (node (lf 15944663597068) (lf 8486322028001467220020) (lf 15944663597068) (lf 15944663597068)) (node (lf 6912811079) (lf 828755799051681800) (lf 6912811079) (lf 6912811079)) (node (lf 7584178279) (lf 122059348181066) (lf 7584178279) (lf 7584178279)) (lf 119856096297024))) (node (node (node (lf 73735) (lf 900814488306286616) (lf 73735) (lf 73735)) (node (lf 125906229436549) (lf 8855419040162426601526) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436465227) (lf 5903633724897170210836) (lf 5436465227) (lf 5436465227)) (lf 3244321)) (node (node (lf 1695919) (lf 1080989262411497496) (lf 1695919) (lf 1695919)) (node (lf 96768634470540) (lf 1026940568519524416) (lf 96768634470540) (lf 96768634470540)) (node (lf 729173) (lf 999917874599100438) (lf 729173) (lf 729173)) (lf 109960223064088)) (node (node (lf 2080579607) (lf 9150638988642703196188) (lf 2080579607) (lf 2080579607)) (node (lf 136901614297269) (lf 8855473103149164445786) (lf 136901614297269) (lf 136901614297269)) (node (lf 8634112179769926238370) (lf 828759099599880230) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1026919680415924276)) (node (node (lf 253979) (lf 1080962874132135988) (lf 253979) (lf 253979)) (node (lf 40136939708425) (lf 7969885227341442498568) (lf 40136939708425) (lf 40136939708425)) (node (lf 679987) (lf 909835983359918150) (lf 679987) (lf 679987)) (lf 918844280247222283))) (node (node (node (lf 13490069641) (lf 837769590141796376) (lf 13490069641) (lf 13490069641)) (node (lf 12416589991) (lf 1053944574500143162) (lf 12416589991) (lf 12416589991)) (node (lf 5436448841) (lf 7453205263087864905748) (lf 5436448841) (lf 5436448841)) (lf 3244337)) (node (node (lf 14026940557) (lf 8486313007608072929308) (lf 14026940557) (lf 14026940557)) (node (lf 11879686289) (lf 8412634141893413404744) (lf 11879686289) (lf 11879686289)) (node (lf 8120901657) (lf 999907979262738458) (lf 8120901657) (lf 8120901657)) (lf 810733703893778460)) (node (node (lf 48929945329673) (lf 900814488306450476) (lf 48929945329673) (lf 48929945329673)) (node (lf 532539) (lf 6051162634893771505672) (lf 532539) (lf 532539)) (node (lf 127008828350631) (lf 828759099868315690) (lf 127008828350631) (lf 127008828350631)) (lf 1035927979182309430)) (node (node (lf 2214830097) (lf 8855392017465150701620) (lf 2214830097) (lf 2214830097)) (node (lf 57730333745161) (lf 828743704692031500) (lf 57730333745161) (lf 57730333745161)) (lf 991320) (lf 1026937272333533268))))))
set_option maxRecDepth 524288 in
private def p28399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x63e043818e84c7018c131409f810a027a14fc089053d064604381908327021c0c943c580ca0f1204dc0850135106e045841a84d3018c134426780c6099a0b1c06102c510660458418883b022c20e409d810a027235dc48108910a8e04482a2883f022c20f42a181120a8230ac6c10c291ace36086b28ccb1b0433246458d82191235cc6c31d65183e361860e8d6f1b0c35c469d8d861a72343c6870d7d1ad634386b68d571a1c35546918d0e1a42356c6ad0d791a2e35686b48cc31aec330461b8d8a1a2a00cc61b0031185630a80188c1f183c00c4e9381da017c7494e5b80c6396a737c11500c239ba772c1d71dc936760488d9c9c77016c71d4e0980da3822703c1051c0d10d60498434816f023405b40b3811a02ca21bc093086d10ee049843a84ef01ac13b42bf81220afa15bc091056d0ae604882b88577024415d4e038122380a15ec09105790f3e03683ce82db01a40b6408180ce0202058c08d016102be04680ae816b023405a416780d2059a6fec08f1bf906a604781a8834f023c0d341ad811e06b21e8c06d07a10f4e03683d29c4b0e647124df980d637e2749ce9300e13b9604381130366063a771c55b00713b8608d816980d205a20b5c06902d531fe63f81b50366301263fcc2f036e31fa33ec06903ca05aa32cc08903be0dac32c818e8ce719f433943d580da0f5232cc65905453b7e0f385329d47079c10880cd0a65196675186588d0b1ab434246a38d0e1a8a76ec48f08a5194e36186529db704440b781629d2f07940704e579d2e0a8a061c0c30ba6395a288c5110bc1099603182648c7718ec0614ed980c60d147344ed7821611b40704ed5894e3812769c10b122f11bc07046978d2e027a483c9070702245a768c2fd01c1191e35d86469d9f174c2434ecd8716081a765c6930c3d38ce02f8e329d9306c41044eb7872a3ada734ce6901851a7e362869e9d8f024417280e08873024c21c463580be030c31a86c30c3e01d40028e5c9d8b0c0c0704ec3820e082a21ec09308793b0603582e701c1000e1a280029d7f00f404f4e3385ee38cc72d4ebd80be0f941e24ebb8d4a121a31fc63f01853ae606186350d86187c03a4eb78b62107a75ac3eb0c2f017c30b4ea582ea3a92759c6350185395e72b82f69cbb39741324e2180b63882758c05f1d6101e602f80789d6301040384e7b80be39ca733c05f00860fdc039466d87160bda001c05f00061ab4336826300260014733400380be189c32880029cd339ec13346138032030c73486128cf31ab433c4eaf82363aaa756c0df09393aae03481ed02cd1a36360868c8d371a1c34d46978d2e030a31bc637018539ae1b580c31cd6063a749ce93040d3aa6311862e853b0dac14e4ea781120a72752c05f01da076410381630c9a197a751c6bb0ced3a8635586870c6523364668133026e2512466c8cd0276215231ec63d01853a7e18683308c87190c36286208c3b03e430e4e9d8202082274dc30d065d3a6614f8e97818639a433946718d8619c274ac21d0afa09a2335c6c10cd53a4e32f86238d82188a748c175040d3a3e08482109c57014c715462d8d8a18b272cce5905e93a1e36286729cf739ec3354e7780c63a1a34bc6350d8618aa333c0e905920bd230ec08d00a202ba30cc69b0186187431f46118cce19b430886190c3e1a6473b46398c72030a30bc0c30c6a18e430886170c3e1a5c73bce7700e93a3606183c50c723a2e36086969d1319b435686989d0f08741324e8581c200b40b34e83822a39e2001c0710006058a740c62d0cfb1b1433e4e7f812639f623580e09cf339e4061464d8d82193273dc6c10c7139e631d864f02c51a0630c86809cef001c1e2464b8d86192a73ac061008203b40ba8e7380e239560618e550c3d39c635d86589cc7398c3334e6f83ba058a736c6c30ccd195636286548d271b0c3494e6b8caa39a636286368357023c0d54e6782c601c4732c64b1cc71b0c30f4e618d8a190a711c0931c45397e30c866c9cbb19b406186190c7906be04781ae9cb7087413141af824606ba72cc0c31caf19ec72ac6c30c69394e23c84528457023c0d74229845208ac2f74e5183f614ea727c0a308b5219e10288669c9b0c6419e4e4b81be14ca724c2250071391e25385149c8b0dd41bb83270571390e2f78e41806600d42af4e3f89d638f60b084d89b3b0ba415c449f8856114a24bc497019a127a62acc550592367271dc337023e0542708c3991c2138e60498471073210f271bc11b02a138d671a8be707c62f7a71ace2d17d60f9c5ee4e338cce1b0c33d4e31819203342964e2f819a03741054e2d87f20f845f143cd80da0f32715c06702020202327c6bb0c9d38a618d833a9c4f034c06c8038844b088c11285ee9c4b01b423883cc9c4711cc21e4e218672054270fc0670212101c0404c9f88de3872634cca318d2134c64f4e1d83ce14b270dc5f10c11386608081e50415084e08d8152841b084c064820c9c2f11bc24e4e1581b6083a709c107060d384604984710869383e237849d019214c2706c2550ae514be0f382088a5714bc06e852a9c0f11b47034e0b80ce11b420183ce9c1311b420183cc9c0f100c24e4e05882e144a701c227056d3806090812b039937fe27785fe9bfb04ac0d44dfb895e12c401c4df9844e0ba413b4df7894e144a6fac2ef0595) (ReplayFast.packedGroup 6 0x992819c5e90bda08c2818c2bf205f0c841ba502d83d2059a815c21504c940a602880f90101409e71383cea013024c04885b12011232606e80cd042121d61d085ee8eaf016c2b846e582ce0d6a366c6cd0dca214409b89408dcb04cc09d88c88d9b21d447e813513f11b1e36386e502761b3237fc7570dfe04dc3884757826a04cc3ab4e8580d23a12812c0990381408e2cd85fc9dd3103c7748410a0431404263501f8bba0cca80ec5470ac9406e1d4859f0ac912e62ed84b90ad140662158458a02f15342b55015863e051c19f5013815a0b7a780c09301223c02808cbb51ac60f7c6b2500f825e0cca12dc08d0122096c170500d849a0d0278ecf1d00e9402e27d85fea01316ec3d15007812602442f185bca00b04d47f14c3d859230f2801c093011e1492800c3950c253ffe0b08cce9ffb120429c4ffb85d60b427fcc2550ad931be63d8c6f036a2ffa7fbc13706613fd612882dc9fe70c2c7f64ff186160cc27f7c08d011e07427f6c13306613fae11c8e9a9fd3151c2b34c6d812231b47f481b5036e31e27f4cc6d011a02445fd81b318513f9e049808f1fad3f967f28fe70d9e04ec3734fe7826a04cc3ac4fe58d921c0409b871298bf31745f881b518bd3f8e25184e5097d3f860e88fdf825e0cc27eec54705363f6e20b85b29fb3023404781ce9faf12b42934c6d811a02440478c1b19c606e46364f3d88ca3cf27eac24d05c13f4e2528e049fa3127422b4fcf805a033c0b64fcd894a12fa7e5c1b718613f267328162845b08b411785ee9f8f14cc064849a9f8b042c24d4fc380c608543074b7d81d203cc5be4fc19bb214dc6964fbf81fa0b540594fbd820e3eee0f380e09f730b941698221056d3ede02a80809f6b167c2cd8b1e963316542cc859116313ece25285149f63151c2b44faf888611046004fad981205e45f84fab821203ec6034fa380b6055a318ce710c6202720c7c1dd022a063a0c6c0471f45002e23385b101d6110c04e862b0ce21a7420d841d0016005c79f818d05453bce0268ef28c870fd425d864300e53ea6088811517e5190e321813e9d4f085c1638ea69f4f155c339c5f50bdd0bce17986731d4d3e96234857707893e8e22182c9013e3a0417a4fa18ba60bda7cfc1e9024605b27cbc4711f2d3e6e04c844e9f230a641b94f5f81fa02ca41bc32106e520be05681d29057110429c48138946137c25f47c98a8a178239ec5450acd1c76126833a82b704740d3415582b6007c0aa46ef8e7a1c7404380850dde06f239ec08b010e1cf428b88128f3b3df4263473d8f923e7c417808501123d7c3e4879d033a3e7c417873d010e02140448f9b18360abc2e0882a8fdf12b4263473d9ed620dc7c8873d0f9207440ce879d86fe1e7239ecfa10e7a02b43f74fa19f0a1f227cdc1c71f3620ac7cf85c1105d3e7e7b5860b106d3e6e7b588370c163e6c21585271f3b17a42db4f9b905e1fbe04580851e921fba7ccc0ff09351bbe0fd86ee9f2f0e641e74f95815a0b8a7c9c5dd0ad13e46305882e9f1f03fc0594f8d8bd615c27c5c4ad09913e2618d83789f0f12b42664f85810a02247ae4f8384b60cfa7b3c0ad1ecd3e060ce81d09eff13cc2ff4f7d8bd215aa7bdc2af06f13de627184be9eef10ac2904f75833a148a7b9c30906613dc610285409edf052c2664f6d8aa6154401c4f6b89d217fa7b4c4790a713d9e0e9845b03e211e42a04f65895a1482762c2fb1d893d8e26e85fe9ec3053419f4f5f8e7a3d7617782cc9eb704ec0df4f5984aa0cea7abc2af0b713d562a7856c9ea70abc1b94f51861a0dba7a7c22105713d3604580851e913d2e04580891e853d26240844a9e8f021c0428f45840206f27a1c5470b653d0625285189e7f022c23386b88cbb023407d80e0840f081c32e809a9e7b0e541f58ecb878a3b2c03a491783ce042448b438987160e2279dc04301de0fdc03a4f398aaa16da79bc38b0c7a1a141c44d29985e111c6944f3580a202c2799c1e90246069a28dc51b1bf9172e2e785770b953cc6094831b034d3cbe2f78225007215441304e938716076c7494f2d83c20d140b14ee38aba3b8a795c46f0a653ca6287852a9e4f129c26b45358a1e14d272dc21d06d60a8c33a866b1cb53c9608382109cb70d1472d4f2381b60842790c3d508193c7e1ce839b0bdd39ae0448e6a9caf02241b58e569e3b398c1324f1b88da0f3a78cc4a50a253c5e18c833a9e2b10140404f13868605aa788c03d07e2111c787c0731d533aa404e4f0d83da05b2785c54f0ad53a5e0348e969e1315142b44f0786d6194c3388f0500260a8a782c36b03be063a781c15302b6047c19d4f018aaa16f232ec62d0cb93bfe23a83d49dfb11d41e94efb8a9e16f277cc65303213bde223809c9deb11b41e64ebb8d723aea779c4bb027d3af61608ebc9de315d41ea4eef844a0982776c57b1dd70e441e24ee988da0f52773c033024a0cf41304edb86160cba76bc10909313afe08d81669cdf05d47374ebd836202ba75bc3d70a150d6607d821086a30d442f383589d133a241e24eb383ca084234bc0850d2d39760318e5c9cd3018c734461180ca184273ac1d91ce90a76044829c9d2b022c75b4e2d80ca3a52362c1d91db51b0e0368ed68d83118475e46bf810a3afa35ec3fb1c5901d602f807480e3017c038407780be01da039c05f00e5)) (q (ReplayFast.packedGroup 6 0x3d0c7a88a98a1f309442b650f78bb616ca87acf51123943ce0fd88a48e3f07ec45447198e323d0c38f47e38a7e1f8a3ffc8051e861ffa363c6c7194543c609d87cd840206ea3e0c7c11e861f32863d0c71e86139c58250c789ce2c22423c205108d27464e889d913c2167c86350ef844e0ba415f4a7f9ea229fa876c13b040231ea875c4010b0d43a6010801f057e036c0d350e78196032415f8033034d439608e8158a1c7042c12782e2a1c30bfc1714fc1884611440528fc0a1bf0a9c0d180e09f830b5c04a8fc10ae6062414c841321be3d0c4a08f4515a9437e4a28f4515b143767a88a9aa1ab27e47a189fc9f830b5c2b9809521aa3f0286dc4bf21b3177c19850d79ea2247a86ac1890532104c86a8f5b1ea2247c7a1891ca1ab062414c809308260a9c0d180e121aa3d6c7a18718a1ab3d6c38f50d38bfe2bda7e0c2d5012a06242ec8fc121a23d142e08902a1a317044ef4fc19202277410090d09943137465085371f8212ec6414ca199423752868c1bd1201433e2d985dd0a8e0dbc4e550cd89e213cc4f5475d8eba3d0c3b250cb8bfe432650e85c11435431e2fd89e0994312ec65050c589e613d443e50c38402150282ec1e3041d39ae0ef8e6a9caf077c72b4ee782363b9a0a0c04d02813e8607b8fa09f8f11bc7e345cb88d2172a719c0ef1c65415e2f583749c6b11e471a504b82264172023c04720ad1f1e1f5904a87d30fa43e34fb58b223ed277bc0eb1ded3c460758f108cdb03cc3364e9588ca3a5283cc45f20f143060f59074a0cf07ac833505f808a417a85fc1e502cd40b6091902c96fb03bc5be50bd8b1e1cf2362c0610d891afe07286bea1770c6c1b9451b83d6146a701c2e91c05428685080b0a173427c85880b2a16f016413050b5887210dc01b839f1eea0af2859c28b0bb142c60108023215f0ae406f8436a15b15f430850ab8bb61462854c19d214f148c2f68378a14b428405980b7019a425c21c50a3810e02247a850a18046015c7c3843aa13f032c06682b9006e10da84ec54b0b6520560458df71029426e11c82cea13304bc19a5097833a420284ac32106a518062cd8600828312ec0a050938bd61622848c175000535d618d83748c2335d4308508f843a09a27e5c2f904c133ae1d68fb09847308c7e58ceaa11b1be427186e6a117237c46183ad119d41362ce85970b422db271ac3e517752c762e185c116391bb63768e348d7b1bb45f586bd17dd1bb682686eca1132d3c1d68b36a10f163c2ce859b16412c6658d8b191629421610a82629e6b03e479a508380a6084a840c4ad0a4541fe0f5815aa0fb03ac2318696a0f7156401c50798726110420c4d9d844e367283bc04f07de158c1db507588e641ce28e8530869f156c21485b68453024c034834f069a08a42f783a1007141c626f906f89d22b7210fc21f04ed41b615782daa0d715f41325069894a12f2833c51d0351081e0dc80e7040d308e0dc81b31845419636886f4a0c70bbc1c64bbb97760fc41fb8de2a0c312dc282505f8372039c04e505d808a06dc09f505b8bd2133282ccf7d0999412e1f1904aa0af0b2404f4bbb9776373282ac3431cd1414e305850ca0a30f9c1f98bd28f8f1f1c6e783ff1ba11f1e1fa87c687d30f7c1f583e91bb5413e10e8e5ca09b0fa41f583e51bdd411e1648e589d6f2f8c1ed8bda97bf2f7c5eb83dd17dd334e0ce902e97770ff46e847c787ee379a376c6ed07f60ff46f346ed9bc20ffc6f1453f89ce1b4466983d700da019c29f850b17bd14fe2738cd31d6e14fc3768bbb0afa411a376c06d00d615dc2c386ed040a1f1a825c3dd17a92eee03580671775411e368806d00d6161c82350498a9a15b266cc69f0cd1334e82486d100d233641ef8cd32072412c6974cd98da201b40348cd9207234d4825c1750bfa1bd2824c3d70da20ffc1f5850b01b2035403685331bc9411e30088348b0f162c2f18586a0730354063821099cf331c0ba8d1a985b175c14a4c1f983e339c0db8c2c983f06e40d98c1e9d6f40e41fe83fb1d6e0f5c368806d0a16379a822c42b0b6d40e6273806d1d6e019c5ef83d72071410e056845aa0731b442854fff842a397275bc6d100ce0f8c1f283e11d6e2fba765c4dd0a7535d600b80051d95342e1db8cbb8c3618825dcc5450ac91b4681c86d0975f32ec5d781751a151b467ff806b1aea35e40348cdf20822ee406a80c7042234ec0ba83610da135d67ff8d75208201a40368cd707d203540638211196232a40368067081d35d62698fff208205e45dc836100da01ac6ba86d1868a1b42820c06d00d2019c5f68b9709a62f8281ecdb909a6333a81cc0d901aa14ca5c9cbcd02ee2e4a6f4c16f1725318e6f4817502f6318a6f4cc7b02e232aa660c1751a4532b60348067172e2e940b78b8e977332b406a80d90a662ee40369039207a37a4660503f979e333c0b88c969983035406c853300d233027ffccad01aa03642998069207e181c81c903d19833ffc3be4bb981aa031c035806900ce2ee466081750422344a81fc06d00d635f66f48d7d0aee35d26f4c57d0af237a281ec06d00d640ee2f8858a995b32b436cc6d9207301ac0348350995b0d8436cc6d907021b42654c6df040a1eba37fc161195232cc2bd8cac8d8f1bfc3634f8d9f1a0cea81bc137102540d62da85828713076c1c446118c22) (ReplayFast.packedGroup 6 0x23360c487cc845324441898229019a037423587ff1199443e0c48374919b083c14c88cca1db08040e048cd88262334871d0e30b823d0c78c8b58919b23348768b51128a2b641008d390b9e34fa876cf19221a2532869cf1918d3170c5ae4a539e322d8a50ac4a50981233686a8f19140d0b4e8638b5084530c4c4888e390532104c21e83a104521144169856b2202434a169c479087a00d4011815907420e7c15582a71c72285488090ed05a6294c24e80c9020a06a41ba832104ee440c30388cd02da31a2529ca53221e17bc3048321080e09dc14a50ed85c60bfc24e8a5321da443e30185f3119a05a463450ed8bde1824190840704ee0a4a529c60721da103a50ac9dd1202080429e4229887a0e8471c82990826116c16b85712202434c71c843d0742104c1cf80350046056416b82d50ae2440414c8a1514a60a3c6fc8229064217cc1aa4a538c0e08342048a52942b28542e18a18a2070a541698292a20317c42c150ed85120a2c1714aef95ea170c57750d39e8617042e38b6aa18f170c5a550c392ba04ec5a84b1f8b82171c58f4ca38b82171c5a64911993a244226bc4bd09ae0f6429c4c9d89161bb618085d88d7b1bb435e49e79e86279a56ac13b026e212a488c3011221294e466911919452446189843d074215ac189860b2186294c16b891108260a640f890ed087a00d4011815905560a9c22d8479091e40c456a8f43220644042a04ad5993a444c26f854092230b5c21e80230c1600d40ac841308b6123c86990c715aa104c14c8f43087a00d40118159122225041008c3319da06dc641491188260a647a182ab054e40c44884ad585322b5414c910105324472863cc9d05560a9c81890c6a1a7104c14c90ec94a70aac189860b21860a9c14c841305c6025452981f1206243b48698f432222440e6fb8b3ca1a7434c889910f220543b688b90ec94a7104c189843d006a008c0ac90c30c160b8c2288a52a22b080429d4a5385560a9c14c9031222a446c88f8f4312220e04529491186ca244288fcad5194244767a185ff15d9446e86990c7a2260d9486350d395b22bdc27990d2a22b270488a8f43137944567a189d8938327741c089c0a2270e0452b51119e86443c6fb894aa21f04ec0e051039bee2532876cdf7140d435e07b8eba922343b41c08910a18f43b486b49bd870226f2861c3012185328e46690c719452b5656a8ad8a1870c4c0c4911305c6443c12890c2a1f7128c87d50c38532104c30591151e86116c23c848f2186145c59e50c3a206430c88851199942328a88ac2990826445456acf4315a944567a18f4115bd443e88a82e30312094421e803500460564209845b08f2123c305910f0a2e2cfa887cc9d126e430c8874c9d925a2ba456c8ac302760eac64e5115887a06241d08299082644542b591179e8637dc5015115882627f47a08a06a22711442ec51119e82252a887cf411299435e1c089128627435c1894aab9e862abc2df8aaaa1af024c21380ad123e435c0e88523096a443c171822100b6442a887c2e5057e00840ab50d7923e108c213819b032e02b486b910f05c5435e04990d6a21f442417f8ec6a21300a406b82bea1af0884127910a923f067487f491d80b60b8a189c3130a4617a425a90ff123a435c48f84270532024c209910f21c543764fe85c113fd435e21382990126104c48f860b221e3d0c7bccf6b1691247e54d837f15b1247618990ff21de148c25a85e90bca128421380930826247c86b891d221e0a647a185850b8242745b5491d884e024c887829908263d0c86e860b1ef204ec48e4f799ef2441e1bf8ab0a1bb4434494491d86fe247286bc4270532024c20990d7221e284286bc4270532104c88390dd220a435a883cf4313960dfc4ec491f8626148c25090ff220e247c884510fa1ba44148854b2389e6180258ecb1d1645247e886837f123d443609d8812a2170afc06b8038a21324b426f90e6a20f27341bf89dca20b08842b650ff8a4643f62f68374a047408c5a250fb82763de287ac13b1fe1439e09d84be94233d0c2e08a10a1bb09742b850d7812600e4033806d0ea63f06247840c94ff078c07049d184660cd23aec13b06610c4e7e083128e3304ec19a43138ffe1c6487490e50846439c22d847903120a642098313093a175c305905d05c608cc86e841309be27443ae8f4314fe3a6c48e4a7fa1863d4453d475d8eba435c8618a7f07562ba286bce9b123d29fe09d8c9c93a3274453f8f43218623f253fca0f13d243ec2cf8a1a8627062414c848f21ba43bc799818905320c4c53f818905323d0c87a813b21ad43de87b84bea1af0a640c487cd0f8129fe0c490d70276062486b87cd14fd0c4e86789cd06de0c2418989c106b617cc865d0c521951d4e29f87528e331c643ffc2510ae51c6615581a508b6108c21382990126104c38c87ff21f9438e7a185c1168d1c6615581a508b6108c213809321fe1c6424e80c721c5440e27884f31635440627884f31e862c6a49bc4f109e62c923e0cf430b822baa3aec93721862b0a38cc45b0eba108c14c80930826124486f801b21ca417438c87c10276080464150ff88f2108c14c80930826124c86f84df0e32430c3e0475d8556069422d8423084e0a6404984130eba43f686f90e3a1c600e287dc90113ba283c4f48201075634ba86ed0d521ba))) (q (q (ReplayFast.packedGroup 6 0x200c40291429007104c84e880322852c1e8058b06a27313dc15591391efe210489b9143812615ac2b983a104ba00e28a0c233065d44fe7bf8a1aa27b3cd4171513b939a10da89cc4f70532104c2d9854321f144de25a81a50a4544d62358436a26702541714a0d941e427450650fba1b2130227bc29914a2447c20984f721f63d0c898d13109d243fa898c5ff21ff182c5a950fb968a42745a185b30a8644047bc44f78c1613da87bc13b21ed13de27b829914a2244420990fb1e8643fc279912d92be2ce488bc13b075a128c26050ff9e8643fc09d85ff16720eb426150ff8bfe257a87dc4f714a2244420990ff16e243ec4a950ff8532443488b44f78c1613da86fc20113df137c29d49e7894617ee1d684bc8a070c847d344f78826294414c90d51406447c04990ff0dda11ac21b802b21be041424a850313ce13dc2fd859f07d227bc1d38bd68bf7280c27985faa23f0e642388436a21311ac3764911833a148c85384b5073e0aac21b80cd01ba389c053891094a308a485486c68e23094416d46c784521b1c20988370e2229427a0c30b1943129c2f04a51994237dc1c08a5099432b4c3dbc3770312145a388c2290e223d0436380dd087a44bc01a802302b2104c65087b69e83078c1bb4ca18c16116c04a8377031232847ad8f410bfe25423dbc6c70452104c1bb8189225e116c04a8f4111f63d144eb471184520ddc36381a9006a327421e46c78452429c0d181a50312108c21386c722121edc388912d2261442604990e59d8a447c16d822306e51b1e11490a70c16442400d90e50d8d44c618082de8d8f137c28386c6a25f11442eb82dea213024c1148423214e068c0d28427221144b604a8f44a23f3b1401c80ab05bd442676282db05be02ac1218038a1c70e7c0958e2708793f8606490e2955711ac26384af095a10f23e0c5f70bdd0a963e0850b05492a96235849c8f83123c88442a5a25a0a9418990ef1c720a642098fe1094217942f4858d154a1f041bf8aaa954b144c5524fe1854a0c4c7f0911f02a21322896c2a5098e12bc21e848b22110c4e1528313140e447c15580ad224e410c235843d0742024c6fd912b0c1a4084301849d0bde04241b881cea257182c894c48f0a15449e04991228b2b051401c431386260aac04982a5140e447c6fd8595224b0ca41ba51239bf6131a890c5f306c2182288fc0230156447621e846b08b5442e0fd8540a213116c16a85d8a1e743cc49450cfa19e43a627d84ff116d433e2738b2486270aac1528a070126433c6fd8312a1c706a406680350879433e00f8023123b06a406e843c86270a94189843d01ba06a400f90308627008c81842a5812612b421384230a460c4c884891d015a066c0cb8f6f2216088415282e301c2042c82149e793ce27a2818d0310b2924762568523123a40c608e84cc923b12b4291831321d21652189c423084e024c0ce81a5062612b400d85948fcf14fc3f347af8a7e1eba300c12f0f9916560a884cc8627069415584ad21be00e4052845b099a042c48e4229862608a405686010b2a3f8411581d11f46055c171802105ca0afa7f0c033006a0afc5a6c0df0879165606d80dd0b292a96552837f15c12ab60c48f509543104c54dcdf716c9280e5568a1a8c0308a41898b4d14062a8430080ad0532104c54d85b30bba42ac0c48fe09ecf177c28c4b3f89220382503c02b140d2a8630082ab054e104c59f8aa115b20e0428b903114ad2cfe59f84df1ece04bc86d4b4d862608a414c8a03169a433c7b590e2a20b0a647a150e38c16104c5508f431691433e50182990826433c7bf8f431679433e305841321973d0c5ad4b4d862608a4056860108262d3428b85130312177c7f04b4d8c162cfc5a5cf7f16c92ace2ef832e955f0c041714aad9e86284a54cc0350046055a300ca030c01281e06c843c9407410c4aac46b1695252e1d0843c922308440e746018532104c86a841305323c645038f43140508a618982290532104c488894b15322ab45a68f430b822d1c4aa8601155d2ab614c8413169a2a6e7a185c116b12a66114891108262a6454d8f1912892a6e14c841315663c6454d4a99862608a4867891092970a642098b4d155a3d0c4a590cb15322acc4a050cb969a2ab420982991e86252c550c4131e31252e59e894b21962a82556c299219e2ab454d89451567062c7a84aad969a433c8778e390c162ab44a9895f0bfa16442c38958955b104c3008e3915722ab42fe85910b0e2aca867caa5129a2cfc865c13b1d3d42ae85585b292230c4c1148911169b272c15f80df169710f44e6c3a10ad5272e117910492230a6420990d512223d0c86789cb1406062c47e4911939a281c480860183163d022cac2bf006e10f2114c911045218048658b4d21c617042ca90171695438e2e08b52969b0a642098b51213a405c5a650cba196244418982290c023dfc87145958b2a17f288dc309221d438e15382ab0532104c87185c116ca257c09d8ff114de3d04818c1892061438e2098b79213a405c5bb50cb9222437448882292195408e0f4812303512c8e11985709423042424e460184522444189829908262844871860116a2408c5a9460194a618044af8b2312a5180609d911909e63f343008b56a2333c645b24a119422286c5078a19164627f288bcf431efe255a888cdf7167d) (ReplayFast.packedGroup 6 0x140c2f784370ab2033401c90a1155e44c62568f7980b6133247ec8fd09ef08043e6812f1d961322114c2292262182c27b49cb864217cc2f744ff93960ae227bc22909ee405c7b585c7169d13de11484f71ef2104c27f8df71681453e190837a89ff13fc209914ea2ab024c210803906520dca8a7c5470b660a643db44ff8bfe13fc4634f7984523de24cfc2eb133d45161b98b4b8bce160a114c60b045213dc2098f1916953e4e7c9832e8453182c1144f5b91e242e44ab422989ee08a471c89cd087a10ec2458f5b08263dfc8a75109874e13c48344a0384e6280a114c22909ee104c8848f191c72104c7bf89a9228a08e42e38b611db6161c1398a60a2133c647bf8a0a8d8f0c241b9422989ee08a4884843884531b1c114830120252b3678c89a69497292c1c08acca2a70eb4260515185720dca8a7c5c71e322d828a2cf1916b542e611c8fe8a017179c2f585829da306a41bb4b0788f217624a0c68b0d3123365098593142d13de305894109ee247c8a344f78c1642e44a084f716a6171c80b8b4e89ef13dc4668093226e3b44583900b16112c1e04984f7119a44dc7688b06a20b0e3488282d0960f171c2b5854d160d44fe19785dd06123e442d950b98c1642e2882c1b9066942e627b88cd128242e4837d06f0bfe2b7285cd105222a42e42748b52a173445489f84dd036213a45a482391fd23ec41f990b9161944fe27489a2a20b2804100896389d214ea4a0c60b1282247c4b18f7f12be171c80b895a89af128c26b4ed19da23f062b5819d20ad28362fa835692c713dc4668941012644dc0d88ed11efe3f0409d8a0d0c162bdc56384f1097e171c2ef8af312c60cca506cfc10276137c10081bb141a12fa87bc4a10a453f064a090df13ba171c80b89da9da3123c22d856b0c3a17ac7e0806d1da142e6247845b0c3a1042854c54d1ff717d48a24ed188b615ac2b985e90bc6016479749419efe2504768891f229d3b467bf894109ee104c7fd8ed1215242e411c90f6a1ff04dc42650f78826182c7a182991db620dc48a50a98c1624127fdc91f21ed3b4688290a8965b08e438c4b298c162bda4a0d10d1281283e7a18299106d25ce0c4837a928325044b9499f83e20e324b9c60b227d25064a0860b12e63dfc4f04983860a3b424b9ca0f070227124a0c60b0642104c4a089659f223d0a4a0cf7f142523364a090a9119a25944a285c71286447c2c38273124a0e044864965919a447c27b841312ca2684596809912e6273421b846b0c162d4c22685ff12ce17f41f98b0892e713dc466896513422cb404c911f08262d14226844b075211e458490ff12cf17fc26e840892cb23344a0911f09ee25944e6843708d63d6c4b985c7165602644b38ad692e7171c4cf4965919a13dc209911f12ca25cc2098983165208e47fd80992037112c4fc82d09ff7182c5974b298c162d224c1c60b134525ce3058a0092cb25942e3897313060264226844b08f22ca411c8ffa965317fc2fe84dd07e61024582498396522cac11c832f0616161c1398a4692e7171c4cf8587130609cc1c0897293f311e44f6c2eb0bb125964b289ed13f202642a385c713f6112c80d847913c642be2ec858705021032466c94121522334857860b1efe257a8a7c60b12bd42be4a090a9119a447c85789cd086e11ac7ad860b1efe45362e3895aa15f13dc4a090a9119a3dfc85790b8a1ab0c2c2f050af8826435485790f78c16255a86ac60b127d42e630588f0a16b08e476d50af875a3d0c22682c719d521d61cf8874a14f171c4d64f5ba09229462c382790bb1258e1199048919b258c4a084f71199283625081890a4523367bf88cd0276182c85381891eb602643e68ad0919b04ec30590a7119a262a4b1c94109ee42bc4b1860b13ea25a450689e092c7258c2098a510132112c23c857304663fee7fd85d892c7283c4b150af9efe13dc20990af216a0eb422680990c1625a285ac60b13e942be3058a1294a3274c507c4f32229283604c8967a14e06247a2494189ee283c5288967141a44c414c84131e86024c4a090b5033a037c7224a0d92ce13dc5078a51053242e48578d9d0532447c2098a0ca173104c27b8299141e29444b390d4a15f268459690af168928367a1909d0b0e2d0a501c5f52129259e27b8a0f14a242e46ce8299223e104c30589671efe280c4af8b3916e206740e883ad0a4604bc25084c094073d0c2d989570a86152c0ce8b6d0b1a1794291496789ee3dfc3058a0f14a20a6488f841312ce280c4d78b39215e2dc2501c2990826137c87b49679406259c7a185b3141a150c88050af84720b3e04c82ce941f00cc01a90ae92cf259c50789f1075a42c604c844c94a342c44e684371396389a27bc60b09ed24461859140900b3dac5a944f794a2244440284f7228f3dac4a444f7900a13dc8a3914d22962b728a6d14b20e217fa8a5c37306120cbc11982db05d64526100838ca28f27541b98321070226e28a2c2730b11201627b87111009450e11985728e230c04388512d8b8e276a87dc13b21f520165288911100a3dfc5b8912d1435201627b8a511222104c7bf914312ae201449f5143a2862bb44028ad0a287450c09d87cd03120dda8a1ca1313ea20161d6844d100a3ec289cc0ff01612016119809505c1200e180823305b513de15584f70c1644e414c9137202e)) (q (ReplayFast.packedGroup 6 0xd8484a495392ba437c57a494d92a6437c574494596a226844a28b4504722b6449ec2ef22091c9e0f881cc8667247c2098601044a1c9c1998acd1e322b8478c82ef071a081446b4333923e0cca393c91f0e4d21a604c90ec90ab0bbc8a4471f89be14e2281c601044a1c7c42a8869202e204c09d8502918344344af4869a186204a42acb51202e431a393c41322211c7e48f8601044a104c80b833321a6431a199ca5316a1089611284ad0a46062438f8225095a13340978333226e425c477895304722152199c601044a425c256852303121334263812f129a0ccc49e81bb03f623043938868927b13747fe893c929b08942568601212e148c25684c709ba13340978189066625340df80951ed2116a4d3c2c90669253680b85038b862562199c95d037607ec47442258c0226fc54d8cbd099a131c26e831316c62d944d38b57204208e458888d7090a170c5ae85f1044a39444a6422591ae3dbc0a28225006e140c130816906662972112ca07012610f401c846b044a355a65ec601082612bc21e80df019a11ac48e8b63134e0c1c57082ef1b42173c6d34a9b95362d8c550d01718d12a6e7be84cd025e104c86c8512937f18042fc860c92cf015c05746018c0209d44b3860b1541259e4b386012259259e13a82290c02182c2098a9b137a182c20984af087a122c54d8e390bfe259c87446018c161802480c1fb03752156496820d10aa08146418d0d2262054238fc71f0f9a200c88a471f8e3e04cc454471f8e3e06ea300c229095a148c0c4909704ea26fc50d89dd0c0224024dfc2750452425c2568523031226fc4af8af70f9a04cc475496588d644ea2a5c50b098d13de85a8a6e84eb182c13a433382c232f2152c239066509d615282751ed613dc5058ed513e913de1528f6b04ea10ec1d0839f004600dc21c846b140e38e4114841309ee259489384cd0ad63b4414c8fe11e8616cc2a58b6c9da30c0416f81c706ed25961528275087210ec01a80dd1ed6104c768829912ca3d0c8658b33206243924b2c2a504ea10e406e843b006a0e841cf8229082615c411984cd025e407c87244f7854a09d47b5843b006e273421c80df05720e8471c841312ca13da7f0d0af0a152aae140858692cb45148538239227d13de5998ed516b509d67b58275054a13da48ec4a10a2513de5058313882637da13ac31304ea410c1149129155509d618982291ed60a945038093082613dc2f684af087a122c8ab8dfb12ca09d227fca6107022b9213ac2a50bda12847b58e3909fe405c13a8f6689ff0a947b584131fc213fc1bc81890a32456a27bc413123a13dc7b3912b225e0ccc11c898b070225e2895ca61216a26a27b3caed12ab0e0453244f792aa453419384f6923b104c1909155225613dc48e8fe11e860a648538379047206241998f6722b7171c5b04fe18b8e2db248ec5f50ab217ba27bc4ff099a116c0e38378862708a47b582a5082613dc7f08313123a133409788370f6e456a7f0c4131e860a6448e8093098e13348ae845b00ae02bc0658fe11c89457626e8f68a2b73fc4530471180ae03f405744f7854a3dac11484f706262474266812f106e1c447f88a6489ef3dac152841309ee37dc5ad51599b3a0dca13ac5e90bca09d28aaca0701260c84895837522aa37ec8abc0a908b5455622d81c7099944ae8958aaaa29b281c4aa89cd09fe116c21e80a922a9452e23f8538a25f177c289512d88760e7c4de8228a143177c1994b4d8a2e144c0c485db0b1b42841bb44ff939a2d3427f427584ea1632872ced121430a642d9491d8bda12bc258891d06f540c62ed8e04a0370fe41f983e71b99403e2f583729eb7116c30e840c89ef25544e6845b087a037c06680dd09fe02bc00f8ed0866719cc19942a5845242841529017212e3d6c27b914c9eb7405c613c5c715e527662a982470ad9092e2a9824b0ad90a961149097054a12b429190a1201e40c461389d9203623c449c82391eb6164c4ad8edb122a09cc852ce250b0d406e27b898b158e08e485c8fb107e60fbc29c4c27a06208a484b82a5095a148c850900f0826309c49f893111e208e480d8fb1088e131c26e8541040a2162613c229095a425c89b852320620a94850900f21ca2b444c5809904724294266820d115a05440fd8c26a1cb13dc1144c27a262309a818c22921422bb484b895709ef12b4291818909ed403e0c4890509ee2782762c0991e89283e2fa827306b52766818848f099a015c22d4727813206fc339c12f09990a9685086730846109c11484ad0a46068c89b909701260a948978a0f0e4e1f644ec47278126452c39389d8941f1dac87249d99d8a1762401c4dd13b11d3619383728ce708a42568523031244dc84b84130e9a42843398aed0a8e16cc14c85c710062bcc5078a3d099a0c2c8074673895a19cc27b8381122919ce256841306423e443394a0f864212b42fa85030bde10dc2ac80cd141e389a339cf43213a16cc5b685430ce542864df82289ee704bc7b949d9825e3e2a300c5ff09ba18047c549bf895a26f62ff88fd89ba131a3a6c74d11fa276488f84131e8644b414c900b06e523f64de911f08263d0c2e3829906e6179c2f58583070226fa3a6c8fd064208a484b9137095a024c3a685c722ae276a507d0a122620b8247ec229095a148c0c490970826283c47e51578bea) (ReplayFast.packedGroup 6 0x2cae1af8b2a96af0c848ac9094968b02a40e94b3f882e3d0a4f3c4df13cd1446723911b0a212cae0a6833c961313ac29c49c1826e0cd24c2c3630c1123064608189105627044c28e47164621924c2ce471309270646081891056182c4e08b091c8e2364591c205161713ac29d4b099c8e0bbc8748ae18b82235a4e0c60b1382391c2e08ae09383391c57148c193820dd454d8f73118127061ba831b0642182c4e090d1070217044e148c191820d62581c19d1eea149c8188b4495672acc28a4afd88e614b257dc489167d2b6611c832e957b164c39e4a19833a3f5a503c19d06e927ce78f83d493e307340e788bd80ae055a420c4e709d622c2014c0291057067448f903106ea17b4405cb450a4d1fee0ce8d748ecb037424c46e5824e05a226bc109042208a606e849a844b104c7294029844a17e4114831b04be2d7445e802900561d92112c4d7044a430c86388410451089626b86e5044a2d4c5b284df10551b9630582250dca2b644f889fd1432120443c84f50a71135e26b87fb157a08a23fdc6e515b217043058a0889af135c3fd90c3218e08a4306848f08a6281c45e47fb844a27cc11487fb101622f23fdc9f30452129445e8e050ff527ce3728ad90b82182c4f94ad986362792565c473087127961b18f58916711ac21c44d79166135c11482250fc622f2420c841117922ce26b822911d227944594abd903a22f24f2c53f117b0c6c12f8b5d219122ce7bf8b1289af135c3058cbc89af089445984d715f62b2427389f71179135e45989e509ae2bf24f2c8b30dca23a44e9838121be0c844db48e98636437a459c225116627a458485c10c162c2a459c2250dca279418d837503123ecc45947658eca42ea459c225116623a456948b393d222ca12fc14904be0cfa459c8b3157a299e27a89f7840a14ea4f4c47f0a0527964f289e90c1643724f4d109122627a24f2c9f713ca135e27884d68dcb0cb43724a49804200cc0ab492d833a43f2474cb03118e11fc47446e59f82405c56c8a67125a2c8c3728b4d082e171c565838114912c8e112902f03122c8c372c5c70dc92c8e5a68fb3082e171c595492da18624b40478b5695b3182c8344a67a0d208945338b230a9a2b640c4911c964741a42a68f7d1395299e305822522260b4c6348a670312415c59150c7925a023c86351138c160894817818905a631a67d98c6916c5431e2b586d1218d2b6656c8fb315c20e0452e4ad9a2262b62533ca6d0b86299a893c5e50a4d2c8e5918edaa23b0dd42b68309228144662398436a0d33f04114d0690452282c1128f7f13ed08a611290691ed6280411489f5094a381450d506984523dac8348b650b8e405c5b050e584da1622834d11d09be44744158fb303120dd41908fd321c920ae8348b391056446288ec22516a63b54597511183123eca886c321220b0dd4878c1891c8d43a6102838ca1cb2ce45278b4d061616bc28850dfa21e3eca86cc1371175434e0e681d101f602ca866c4172155432e12b8572a19315ac863c5530aa2292a861c02301522572857c4f11489429e85389eb09e22802853d0cd09f6278a114c229123e0674818901f0a6540c606788c0a03f11bc21184529fa3023404980c501a63f427f0c9bd06e50ac6014823105620382768c4df09d213ac46847658eca292a741c3cd0b0d2d760478374845308942958b5d0c1a08a476e4e4589ce2c325aec52b16ba32f271fc16706a132f665e8dff8aa215aa65ec95d011a02a40518dff08a6127406c8cbc9bff2574054808d140e32f64ec8a4a96bb08941148459011a02a45abc56b0bd6154c2a880d79496035c8a84b5189d213ac43e4b4588e614ca3cec5010f392ca6242853896233dac86449f393e628244898a188ecb035c15c47619bfe21ea112c225202e15ac2f485eb0aa615442668375028a052c0a6808f00721d942e3876095d30dd41bb809113792b36047809106ed2a8627588da953703140678a5384223f62525c9bd007206641ba49bf9c8e26a24dec327065200e21acc1cd06b207424aed11d08b1253607f849c928b0e8c01c4225844a12b47f39097033a149c23988c10a65244e20b8b4c9223018474148e989fa3dc2281c4e70a710cce86c8514844b0894489850306661704550433396c62d9c2e38b5f0a9a0ccc2b7891114bd140e80b860b16c2171c5b24225922608944a2895d0a062d342e384170b822cd42a6856f1c8e08cc0c4894c8a0723a42818515031226fc24089bc937f140c28a81890a72137487e84c6937b40bc52548e996f2129c1998a6d1c7e23a24aec45308b211e429c84dd098e133c2f68959838e0dd24a2d0170c1625144ac8b4d0b8e105c59b495996520e04537832106ea0624281851492a7137426745038942177c281494d86ea0c24197494588b224b40e39058925b415c2b546c78d8e0cba489c5ff137a13742f484cf0ade23be09789d0844b024c1128473218214c4460c0db1c89089619682248dcb17045af42258c02089437290970826171c5a685c114be2d7c185854d16460cba372c3330c19140e7ef84cc866717cc190837306ea36740ca81990dc9089619986010a0608944a288c1221a23ba460c601044a140c1998945129a254c460910d1259230611c8edb1bea0a64460914f0e32244a460cedb1efe42f40c488c121e2244c2f9895904e6)))) (q (q (q (ReplayFast.packedGroup 6 0x3d5c157900e9e6f02b422c404781d2011a797c11b217d39e60308e789d13076c79b4d878afa3a248354d7987e2010c03949a7934e0e32544c301049a0a5a4f7c25120911f9e02980808fc70c347f64753894a1b7e09a84be89f715347fc44f389e609542b685eb04be0cfc0a68a9b13de431a279c4fb09e602b41288aae89e713ec86589d909e637fc2b9856b046617a42f585e3099a051429f803900d2458c3a9453f811a024c22c44f3a1961434544802700ce01a406380d502ae08443f187e70a7e13cc36f4a898a1a13ec3ba90cb13b2405c2b9856b0bd217ac2f185510a9e0af48b28d791da2459c01c8d550336407c29980db03da458c1b28daf1b92361c6db83dd19f20dac79785c71511459e04780930a4d35e627d856b0aa21dd44ec854f057a178c2f58573219617344ae808d014600e42868ed122ce14ac6e383430a563b44814850d050a09ec8b18165042235e25efc3e917bd459e29583651b8d45967cb8f1b08a5458e1aa827b06b535e68898d789e5f0d9413b8cf91b0e333472d8d6a8f5f0bf42ec44fb8ffe13ea3c6c5f504e6161207cc0f9016513ee4ec877509f62a6c3c690cb1bf615cc2b584cd0bd6178c0a28f2e8f1b14fc3d7837f0f1943e613f835aa0af17ac2f183549efb09ac11844fba19613ec7be90570ae53df67c785d889f715ac2f185eb0ae609e414283530ad615442b98233219627643ba8f0b1efa13ea54ac6550c4113ee27d8753152a441487c8e27007245360678532a14f0dfc43f5057a29a455254ac5ff152932a62fa858889f7429c76d84fa8eeb3c2c01447538ea614fc76d877489f713ec82b49ef8fc614fc65489eea2c312b4258822aa2bf17ac2f183529e47032c791515b83c608aa8aac1d3039e04747d1514d91923b5c2ec5145864a08aa89fc2e105c60bec15f4d4b83a6073c0a18d4a9bd30c2419e4d8385360b2a5c5cc63173a37a45c54d7f895e13326a5c08f0071350e70190a4952b38f41bf8a94987b35fc61e8d429a8f361c6cb82c5189d311e8608374988710f424585d8986f30dc6c18c47058e352a61bcc3705860b246214c37986e0b146a3496b87020dfc4b5513b9e561492896c5e50b0935560cd8d54a2570b9415d51298a66149288ec2e50b711d960648764952b2a5454f511b9a9e313c1648d969def012477b4caf84420af2633c31b06791b7e5c686de8adf10ec2a8856e971b2e546408b8d02ea319a5cad11b172a05ec657511b82de05c45d150e58b620a7a719c39f086913ee27d90e4952b128c54a84bc9b47109c2294d7997da363c6d18e331af1444e69d838b1b45442678d85d8a20b12d40cd90f92232149a87cc5210a4610dc0cd8e26a1cb28fc2798a44a15f17d427185ee945b28b48574a1f86fe287a86ecadd06fe2a7a868c1270bdd43261f183fd1791431e2b685eb0aa2154c19f90c3828600e285cc31d063e00e2271c3232171138627184e0a1730c9401c4e459c8a0d62857ca83070a28f2850cab90b8e2ada84acdfb007205142644a95953e2a541d38a8ea0f702b422b50698bda0d4a82bd0af14b540c66cb838b1a41210626f88409faf29dc1c28a32945b0e041bf8a2c832f065c2934f918be63e427e0c11f024217ba7c8c32506a539160f381cc9c7b2b445728add22122b1a6aac4b50a4531564da8385138d263e12882e08e4f153c87c44e19c8a13d427044ed805a1c9a271c4e309da263a5a8c5ed098d138627088ba9597268c272886a84eb2b2c13a4a1b8532286a581c19d0a4d295e19a812f099d0ae615c82e50bb1286e20985b293fb26b411c8a16934309ac1ab49558b262dda47ec8e9067523062538e3c80570eb40154727803a055c7f7451198aa3552015c3ab160100a67b5802b118200a4576851106422552288c02b0a210ece8828b5a854b1c9c723402b805617b41d988fd0bfe268458188c1135e0a941d949a1960600ac18d88c10bfe286a1d9cb0300560c8418d83b316a213cc4fe8a57216a26825a8c5ff07652c0e7b588c116a2151c01583211f2225e45818f4113513e465a883b3054b00ac18485ed05492d46015831b118227845a889f710f93dce2ab907a997b15648724b4d894e13640ae835a968308e4550c375065e26fe0c486b18bbe1452015cf6b005519ce11c84f78ce60cd2015c6b10a1e0ecc460802b09ee0dd40c489bf0a2a08e425090a089ef13dc50d46b186ea067446080d795ca236c55089f680571ac40a6833f04a609145ae8b4116ba00ac06b4b4184a60914489cdfb099923a61228253007120ae2fa82730aae0f1c2c446b19ed60eca2d7c4130a250ece01488c1076616bc1908f668b5f0ecc288c8c100522dc45038b5b169a16bc28843b3918220ac1d989af135213de2a38f72876720ac4608b4111d20ecc184832109ee32f425285470bc10ece4608b4110560ecc86f8b64876723045a088e91056244c2e381b106ea06247d98a0b15ca08e485c8fb107560ecc7c88239213637d416585a901d2027431686b09227244c675823914152c0e2f68b0291d32d043fd831b118223a486f8a6711b523a646088e915c92d064608b530a8e2d044608fc1140206744d182391db640bc52d4fc196a6151c3fd8b4196823dce2888b4c9ca7367414844f789ee286a65ed12b141531a607b85d31cb11c9e0c487270a750c1618284950bb1) (ReplayFast.packedGroup 6 0x31f23fbcb810fee2dfc1618b828fef0b141638baa8fdb063c7c487ed06fe2b3477d87a30c161e9e2e087a68fdb2b343c58773870a1dca3bfc37d0f59115604680911fe9063e0c7883108aa3e2239cc5e72125115630584548b172fdc2b18c0088ab115480385f10fed115604980910b761fdc00e8455107a03142c5858304fa17ac19d8081019e034c299802d0a022a6c4cc8fe5192d115641e80cf018a0234016801d0122023c145828906c60a0c16e80810b16140420389971332072c7f284550efe3fc43b144558126023422a809119ca1fb47d78c87191a301c39c8c9a907b024c04886090506162c2dd87f690632efc30585f3012602442dd8e210fef20c441647ed8fda163c3fb48319062171c41e48318b1e1704412482d906217044164ea78126023422b84071fa13886139858a977f024404787dd229e0d6e1bf87ac831f063c1ad8bbf17cb1e7c1bf87ca977f0d6c5d8858f177e2f0e3d6837f0fb92efe30587d5176f0dfc3d34bb18f360dfc3e2435b86b62d761908b5c86b7063c8da835b0af61dfc1c087ca971f1e2c3b8c3810ee10d6e068802f04ee024c5db809106b615dc2dd882c970f024c04885bc86b716c45d9418fa36a0d6c8dc8fcf20122e5c5df8575011a00b4048808f170e2e6c5e1836b17ca1a5474386551d4e063c5d881b1036e38845c74be581262f941ca8465078a0f745ec500981a645325dfc0d30062033c012801d011e14cc5748bbf0126023c5f28b9b06d640225dfc091177d46e62f8836117790d6e06980d1019e03147c485f506b546de2fa8bbc9f131e1c1c087dc977b09cc2c485eb06a50d6e13985890bd63a141ad4ba98122023c7c447438e8620f414d87a697032e045d482c9177946d606980cf0a662f828d9c501099d46c67cb8f1b08ad0cae01b8035065546be25084cca35b09cc18091ab852246a681482e28ae3416c2b851a7806a12cc8b8c52722e214828d2d021095e25728d1c039034a2ba277dc09101263bea8d0c24d05b5467e1888131066146762128452a3334664500519b90da221c09d8848a3330eb44fa51978a3a3872134c21504d146562ee832ea32711c422951918c5a02726bcc0f11af1463e43e823911c125264a48137120946364738137142d462e07e81d2818703dc0615189a05a0d6a83fcfc1007135ce293907f0a4135861558378987707ac1ba400b9ae635840058c3aa3070c3c19840f980a203e260ec5550b712f168c18bc51839461e22880571f1d461608e81210a453c5e1ae8f16a30706e460e518191ce13945a7517f8bca41a253eca7d070a28e2856c4692159342e0218393088a342c6ef4739858e111439c4ddf81ca01d26bbc46d07a535c61d4856499cb33146bb857d1bbd33162bc85771ae131f663e8c0298eb302463a81b5190131f663e81b518e1307661581b318392f160db8ce497272e4c0c0817519992e465c8818102ea33125c8cb9102ee2f128bec03302a145ee7e08150a2f304540c8422d845a0ada8bbc39508ca0f128bac03d00e545ce04c886aa2e307ac0d34c5d83da05aa5c4cc5d02ea2e228b7c089010e306a179c21705860bca8b6c6910c6524ae429820512553ace0808eb2a2cf0d640f281cc9337014c71b499980a6055a4cbc101042126560b581690192007c040447188e20e641ea498d8af240ac33786b50b4925c621585268e7325c44ce85ff12e21ce44ce498188be121a4b8c97106c2182c4cd8981131a16742cb8997202e26624c0c60b130226547c6c5010c1227962f284c69303266c26f8ebc8e6b1cd44b8c97107022602430c36304aa3e3239cc4ef10c11cd68b3899d06be17cc78b8e4d00b6182c4cd83190e6a1ce44f289970b3a163c4c68999105609cc4748ee706ad459e18c835d22da459c4cc516d86ba0c6439a87390bea09cc1ab8f59132e167c4c6882b0676094c77388e8a2cf16447ac8996a0cb17a429185270742446281cc47308692b2e2748aca96570c645954f9984e617d42aa85849e1f10cc2904f059bf20a3a767c4511f313af62e785389d7301a45748123007139f62be85791b751a8615982a7005110760f1808f021239f214ecf051d7a0a72150c0f71d9d002e2d884670886002c1628007000a106c14f86790d41002e22182c50b6203dc233800b013e18ac338869d0542062c20e4cb180be3ae254ac03f022606cc0768191152a01ca656c3f5088a3c3a15dc2bb056e08bc2db4643807e190a5a6c3451ad5230607780748fb33dac3ec481d84660a4a3b5c5551ead006e8208f630036419406c80d50a661b443b547a982e205ec658476b81aa031c03482110fb232b41028c8302e232c200dd041004e006c832815702a204bc26e80d901aa14cc81c86d10ed623043c187a900d6425c1908b4d10391ea674f87a891830e143d4909711822072820cf6b01b2035429990410da2031c03486f509d6337c0ba82111a7540e6368903909d240e427586f4a073459c2ff80d901aa14cc368916d00da40e469982050de9459e2ff80d901aa14cc368916d018e01ac8b386f50422081468951678bfe036406a85330da245b406380690dea08441029167196145b636887d89983333c6608bce9b0f11a410a8d86a2d7104c2db51698316391a8b3c3450afa1e0c2fa8834a2cb0f7c6eb51638bd6178c1ab501f8bea32a42f5835a9fdb)) (q (ReplayFast.packedGroup 6 0xdb400584ef0b221c047f387590d961b3a2c8c6e109de00940058ba90b221b2437186e786ba3932365c0251fce17e4046808f0d951b8e0128fe70bf2023404786e30f261b2c36b46e3804a3f9c2fc808d011e0df43bc86d30d9713e437346c989de3f9c3898f7f001516463858c6d17521e2c2c88efb04b61f4414d87328b232ea43c580910e5616443998c1d05361f42277c53f0d9213bc38186cb0e562ea439987d10f7e1ed43e28fdd0f151b2e370853f0d9213bc3818ba90126023c39586fd0dc61cd439f873b0d961d2439746e38dc61bc43a546e38122023c3f587910dc61d1c0c581f919c51bc6046808f01321c3c38386f10f4607e40c58c188e1f023404886e90f2e07e461447078132024c0468fdd082e1b5c0fc8c2e8dfb1c5c383871b0e1e1c8c7ee86fc8e97024c04788110f361bac4128749831607e420b8ce88b23002c3e285910f951cae04680911fa91c0e5d48091183a002c5f28591176113be364853f06da1b84005802d003a02440a8875f09de164460e87628d9314fc1b686e1005a007477d86c902a213ba364cefb0a7e1b8404980911752096c381872b0d921c1c38787230dfa0a6c20b8d15040a1c2a395cba90dc2024c047872b0e6a1cfc365872f082e062c0fd8ce88e572ea43708093011a1cac3a380990e921b5c3d1841703f630ba3a4c6e1011a023c0c5829b183207ec37847478f220a6c3f9472b97520244047872b0f221b8c0c581fb19c51cae049808d0122023c04c8c411836105c0c587a28e072ea404680910dd21c5c3f5873b01321e5c0fd8c2889df1d6c38087550ece105c27746e78a0e308c63a44ef812602340478c7f09de33a40dc8c2089df024c046808f18fe31ca1b6c36d001617e437384ef21191b9e196802d003a2a6c0a8895286db17fc005435b803a00bc1ad400b80160db441086e70e0500967f38025011a00c4016801d005e1caa381c6f91fce203427a80cf004a03140468031005a007401787dd04220814381872b82a6352c0ab4703811a023c0e58c81026a1caa373cfe70a0d0db600580cf018a0db4529872a86db143c00586f901a6033c062808d005a007404781b103f6082c2988c3319da06dc0c58c830f5a2ea40a8435b860209820c7c0d3019e024c04791288017002c069803107aa002c0698031079a2b340c7836d011a033c01680c5042214040128031003a00bc6a5815306c639341ad436d8be226120c7c02d003a063c2808a9b02a2133a1adc703171d063e566835b019e0314108801d005a055c046808f03963f940c786e7061a1c041008c6d06da31aa373c74b0f2640dc36b435b8ea21ee436e418f819e0314108808d011e0074016815703963f9419888130eb1002e0c7800b0dce0d6c3ee474386ba0c647ac435b831e002c3738ba906b51b9e18c835d01a6034406780c50be63a141aa400b831e2ea45c7818f0dce002c03787470e861f723a3c6e7031e002c037874306fa1e1a3a1c0d1005e09dc062836305260a54126860b060d1b9e0c78ba90dce40ec139860b1e021d0c3d1837f0fa11d0e3d387038e061dca373c00b00de063c3738ba90efd1b9e5d487ad06ba0c64139871d19520a5414987470aaa0bac1198d831089063e005818f177e1b9a16ec23305b91b9e005818f0ede1e1c37c86e71fe61caa373c00b031e1dbc3c3830b1fbe3fba0c7c18f0dce1d0c54d80cf018a082400e802d02a2033c0b6808f0e921dc40b8817b19491dc61c086d28e93024c0468083011e2fcc6398c7118d6039401e81db07d611946584743819e00b4373816d031e01bc54d86dd0ea2033c062802d003a023c0a882090e1604cc5c48c6a8e070dfc3b846e78be60d843058b5d177a1b9c5db85c306fe1e7a373c7d50b861f2a0c7ca9b031d1b8606780c5042111561f58bba831f033c0628209003a00b40a880d301a2033c06286e71fca3a14046808f0e0614040c787a90d921154370470380de1d0c0bf8b948dcf007401681510dce1d0c3a4870b22420e043814749819e0234016808f18ea05e40c08c5f18f60d840b64743a2421b4c1c086dc8dcf00740168151012602340478743106231fc1f587490dc2140440986e68e93033c046802d011e1ec40b38c6318be0d840b087488f630fac3f687b10a021ee681b87b88fdb0344046802f03f22fd463d80e5007a0d8479e85750af609dc63b4743803a00b40a887010e861c1c5ae8ff10e051d0e067802d0fda05b43a147ed81220d841b58c8a8e870dac0488c6d18f231840ba86c888ab0fac418418f81a6033c7f3852c831b1194800400b907a2dfc3f6818f1df6263c2f983610c1618245ae882d1df61154049853f01a6031424d800b011a02443a18577178236346c08c3f1b1609f42e780eb031a35123a1cefb0b861d0a3cbc7970536205a005c0d3018a0a54753849b105a02445c08093198a023404785790aee002c6784b818af215dc6ae498f97862d743f6483d96fe063c77d8091011e2e0c4228839131e0c043a3883d0ada17ac1bc87ad05362eac140828b17012eae0488577178120f60c787ed17062dfc4c783010e8e20e477d88450122023c13c8287107a0a6c8a787ac931f0344062808d0122263a5c1c0d1018a0234048860b131f263c1834b819ab615ec6c24b7f8fda42a40c7483d978215ec5d9477f8f0e1dfc3ee4831983e) (ReplayFast.packedGroup 6 0x2fec1b585a317ea0e2c47f82f304fa2fda31ac8ff0afa3ffc3df406384ca018c231846908ce1dc46038c03180a15d43d48c0116f6303479d861f1cda3c4c133406380c623fc3e5812317e6021c31e86810c6a2dec2d18bf50cda174460646358f96048c5f980870692037c01a82650c6a300c2be8f131cd118d61ea83cd0aea0f5c31a47cb8246077c5f947c5980a15d423847798a4610f21a4c027005a09941a4867781c620844c080e0869319dc6058771006a3bfc6018c5d06922fe42be812317e6021c0ef90548ee311a423387ca8cef099433b85f502d519de2ba812317e6077c1a48bf900c6049c09280330bde15543b88bfb043a0dac33b82a30b6230143bc8035004e00b4132845d08c611a421b8c0718062bec77a4677810e043c33b8e871ce218dc0c9846908ce143c6018e3918091dc61ba82be86930d243b8461788d21e1c5bd83e50c2e15dc6064771824e049401982770ee2300c3cfc57f0b0217ba3b8c033077a1f1435a8b7b131e302c239846f180a301c3cf8770931f20844c0cc0708de302a3e2c027005a099407087c516f61e1c0828c068f8b00b4013826501c2038c019827708d215d40918bf3010e26043e28616930300b4013826501c2075c6058bf51f563ef43b84963980e3eac0828bf516f605d41f580788f3f300c13b82790aea2aac5fb8b7b0f3e30324a0c26502cd2096231846908ce301c6018c0501261b0a408c4630c71162e076818100e509964128b7b04ca0f5c2c5881118051e2e1f88c0084cb0994603882118161e2c4b18b7a8f170994603878b08be30142c58c03128230242028e24928309946038c0b03ce14dc5fa481181ba03244c0478b84ca301c410878b102225024c0c3cd10a7008c040481190222fe41328c071042214c0ea8ed892f705dc6044853810e2fcc0f58c0a904303c407a88528f1715d42c58c0304ca301c3c58b7b0b462fd44108405105b14dc60448218b16300c06e83d28f1715d42c58c0303aa30040218cb1011620b22c5c94104ca301c230881117f2018c0ea882117ea03d460581eb17e63ea41a280870c7239e4745866b02ea2dec2c583d7181a3bb4600458b90222fe40648fb7130109961328bfd104a1e2c5bd4265904a2dec1328407080630246018c0b03da134c5f8426581ba0324132881117f230344128b7b01023edc2c58573004625ec74185d116d525ee2ba857b143d09964128b7b0b4620445fc8c0d019217343438bf7042a0204011898f0cfe19ac132897b0aea287e7058c02931f19b45fa498d84ca19ac33f866c930342145fb4825930203b441249819816258e4088bf903aa258a4bdc81117f215ec1338c0b03da25ae1a28bf092c707b40f38bf121222fd2416c4711809204641288111059250e2008d76902320440ba894197e207b460548458cfe188c42248ff81e603bc429cbf50b462dea408cbff05062042422cf3b180120f6234846308ce300c6038c0510631004712482d8d6a2dea408c811104b2fd4410c1e71815205e4068bfc902330345bd80ed101a2ff42e8866d0cfe1dcc3118eb117ed203613f8bfe85ef174417b479388ea302a3c3c2810f0e2ff22d1c5a30d6b0a0c5ff466f8baa1c5a2d1cc0d17f2300440885a318120fcc343880c8b4720446068bf90af21e4c5fb858b101a40ac1eb866f0d6a168c2fc850a8f27303408080551f6e387c2028c070f26300a408cc0d0ba21e42406cbf70b1626323f9c9410b511fb61fb8c008fd7174c86b47dd824a43423eace6300e91f462998c0a8f9730142388c0282db05d40b647c587d630323dfc68717ed1ee6033810301c11ed61b381b1034d1ec60ed86b88f5b022431c45cb88c2300c2e58c0a8f530e6470447a7808630023d1c57b18191e7e0208f3c82db05b45f8479b8026098a3cbc0f100e91e4e008879197fa1e2e1458bfe8f0f0044606477f85860bd21a4c34917fd1de6044904e8d6f03dc1f290ac8d5b002c60646998a3a38e2343c28917fd1a0e000800f1e39172e0f384750a6516960f0902d17e107de5f88fad000500463418fa10aee0f8c2e980f708c2019400883c50d323a2c34586ad0b4a172c7a586868023004407b846100ca07dc343c3830c7107de00b80070022174c07b868305ea0b042bb83e308c20194311866b0d6601d413285a916f62fe413e8bf705862fec6ce85ad0b961a1c31f81f712c51a0e1f184610cfe19ec3418e8b0d6e1aac7d285cb05420e3c1ca85ad087e301488c8c0a8ee32ff407b83e5215a2fe43b8877384f62ffa3b8cbfd181a15dc1f285d301ee2fdc02080750c4e1a2c3b7cf6b0b511d9e8358c028ec714dc686475f8676393402d81528eb70c048d04759978a31ba3aad10715d91d463a88a37070a29ea3a8c38106fe289a3a5ca7d07020dfc514474992d625b41c2897a8e8f087c14b473f9a422e740bc8caa8e7703b474847358e6a0b1c1618c128e6b303c1628cb68e672b74498813b13c11cbe6738bc68e570e447d24723a1122db238dc1111cf1056602b81588e2f11044c0435b86b60b82389cea1090d1c3e0d18d748e17214c4a1813711fd1c1e85388808e070c04380c23320d91bf610288868de314c40c780e08dc704143f346e18ac62c12367c381143d1b2e1f283d917b51b261f78de08b2305347f744ef84e60a521b6c1f90375002e3708fd90dc2))) (q (q (ReplayFast.packedGroup 6 0x2dec23c83f1021a2ffc1a3834b017a189c31486810d5630342ea848705ea10fc160820d213e380c50385b51c6617ba05ec21505d22dea008c34302be2fc40f0800501c608545bd805f0d7218e430f865b0c9a00441748c008023057c5f881e1000a038c10a8b7b00be001c1328c071f56042c5fa8bfd1cde0e2c7448bf30f6a1cea001c15f17e2078400280e3042a2dec001834302be2fc40f0800501c608545bd817517ea3eac600804305d20fc4658861f001e39b41314005843a07dc60380c1000a300c05e801117f208545bd88ff1802010c1f88cb10d06022c3e242e980860fc43cb421d83be16945f941f7800a300c23685ca818302f40088bf9042a2dec47f815f107a07da002c00704ca087406081670009087610a8b7b017a23fc0088bf90f46168c6064005817a00445fc821516f623fc0028575181a18942d1400597e202f40088bf9042a2dec47f805f0afa11a43778e5d000a39a2008c01105d22fec05e88ff042a2dec60685d10ee62fdc422877e80230044603806b04ca302c23786ad01c1004603580bd04ca303400580e10f26004460140bd97fa02f4606416d82da2fd205ec3490af20874034806b17e22fe41c480bd068a1df205ec21d042a2dec0368c0307d601ac5fc80bd068618445fb828517fd184613480410fa90e265ff821d00da01ac39c8285067e006a10ec349042a09941c48ec717f6087473b8e6d0c3e08545bd87ed042a2dec3d38074871308545bd845d0712168c3c98c028b470fac3084389843a08563c8868717ee193c60685d10b462fd42bc82151319099e13381a685e70e6c26642e588c20f64775426786ce0e220fbcbf103c207da10ec0bd16f5057e0038940817b03b45fa8821180e0994747406387d63e92013c00317f1001e05e8c0305e62fcc0038465181643046024007800e2fe460580bd18060994013882111fe18d46038bfd01be0874172852d17f615f48478cd902bd009e05e8c0300c62fc40038bf918160bcc5f98027005a099c0ec8bf50b462dec30b8917180e1adc5fe88c91f79185e06580df1c3a066c82e426780c62fc40038bf9068a099c0038bf9017a300c2be8e6918160bcc5f98027005a09940458c0508e6147471880e084cf302c1798bf304ca037c133808b20e63012133c00717f2018c5f880610c7219ac05e8c030afa099a003cc0b000e0ba45fd808905ce2ff447f806317e201840f0863f0d46057c06f82650a59057e1798bf3017a300c287851d1d2a3012003c655181618d41798bf3017a300c0318bf1000e057c33b8b7b02ea2fd434d8c050116185a003c655000e2dec33bc0bd0f0e300a003c0bd1806018c5f88655181618d408780330cee0784003469b88e6465a33bcc0b05e62fcc132808b20ea3012003c0611cf218fc73d83430d36001c13b85750d811956605863505e62fcc05e8c0300c62fc40308027005a0994603891708de2fd407081d90a5a1474602808b0d72187c4b18c0c8c6b009c016826501c62084070846f180d0bce1798bf900c62fc431a8bfd11fe0d1435a46358c6a037c05e8c0305e62fe40318bf103ba043c13282e517f60dac1a28e2d181619a432a8535032518d633b80bd180611a41798bf900c62fc40ee808700c218f472f86b50ece2ff431a906b16f6001600281611ce51d9e0318bf105e62fe45ff80bd180611a40ee808700c218f472f857d050a40ac5fb46b5817a300c234806317e2077404382f317f215f47344677804e00b4132867685e7009c016826505e6208447f8c0717fa0b9c7698c0a85e70bcc0318bf103ba021c05e8c0317fe0a0c6068b7b0aee3ad217bc46f0a590bce05e8469180502f60318bf100c202f417986250d6a2fe4606876717e6021c0ee87710c7a1a044068bfd07020bda3b8c2f30d6a2fe41388027005a0994071882101c211b46034767825204ac3cf46b5817a018c4b5464f8d6a2fe2312c45d0b9709943e8421d80c62fc4016826504390bce01a879307a908760858ec1068a2fe205ec793006a0f342e5864f0c4a1e2c5bd80bd17f20bcc5fe821d18010bce13282f305ce209205ec78b16f6172c32786250ca2397c1eb87710ece2ff405e82f28f17168c201840517ea20b4603476787ae1d9c03a477191821d9e00282628b970f5c0318bf1021e00d40f0816307aa15d43b38b7b1f5a05d42008bf51802301c60685cb00862084179877117fa2fe42ea8cb10bb209cc3c047718d0639a23b3c5a3080a25ec5fa42f380c62fc4030810f006a1d9c17382e517f22fec0f0808905e618e44108c07079a10046068579211e397c201865116f63eb4796476780c62fc40878027005a099407086c30f72038c0838c0716f62fd40ba81d902c639e432780010c4a1e2c0394349901a2fe2179c66b1de2423a10ecf3b181908261a2826280c70d240318bfd05ca0b9c5fd8bf9041219a410e85751ced087610486690692018c5fe82e717f20b945fd821d0ece0d2406f803507a908260918bf30692018c5fe82e517f60dac1738bf9043a1f2c06f810f006a3a1c32a82a3032616b42d8850f087a3012031c2091806018c5fc834901be00d413883d48413018c5fc82f316f6017c0918bf306920ba45fd88ff0f96032c043810f04ca11a431e8e6b0d0206c43b8838b04122fd23b8c8ff05ee3032179c12317e60d240318bf905d2) (ReplayFast.packedGroup 6 0x128c25f40c78906184a036c14d099901ae3fb8c3702f21c1a034c2331ea9019e2878434803741047b18b4d00ce1f6406a80c700da01ac03488350da21bd400d821106ba081437f8782906b2ecc41a4b4d80d601b42c346d984aa3d52033c0670db103665a68ccc80cf0354063821101b2035403480670a6633025dbc14d099a17b419e4bb386c6006a5d8d0450bd23dda3ecc6d10fb12abe0ce8bb11ef62abc5814bb18bda2bfc1bcc2b506f12eae1578376952712b46fe46cb8d962fac8b28de28d9738d43658be2950b2a4c542848115192a4e23f848515252e5624584930de129fe0478a7e8187118c0614b939a7e14dc6f84001813200025c7c2c318691b261ee86c89713376c6f383d91bdd2e1669285d51a2d2e0e6f28ded07c637ca5c0cc571bba11146e64b7f81ee03d468b4b7b810a022c6104911810e2442582c5b716092de66918c51036a33ea540c38515012dde1c88b5c8de70764088816f0de639e25b9c3c720152d7603284691d192b4e2538ad2963312ec02683b8960b43bc16f4aff896a12cc01c4aaf886626f2555cabb06fe2be254ac50b0fdd29f606680c90a6529ee2ae82ad0b71294e15782de825b069425a812c8cdf03dc1f7866e9453032406e849c944f18047b24a1f80ce014c83f487b9cfa35ba42bc38910ae04ec43d47eb88c61faa038c5d11b3d00fe01f80ed02f601c24ffc10b093927ee27484eb117527762f684af096223a47b049b38bce17ac2c24981815a25723a9c2ad0aba3df2333c4b102a1198e27a875285bb07ac0d54095812a0b72023c0471d02199a11fc60f0cc608fa4bdc0eb12f509762b58f6d04ba15ca483c981120d263e0068dc8931b090c127803893030dfc1c2890892f7110c22f869692d70f5c03a494992d6252409a8133140125ae4688859027621f24b1c38106fe26ca4aaccd11972158c6634947861a3fda491c8ab0402215a426c84d040a248a39fc1d70e7d1b2e1f186ca928b109c8d3494183ce0842150c463054120f6019883c922f17a4896490383ca3a3a47fc0e522e900f601e8dde919711ac76740fb839203ea460c4070dc507a6042916e835f07a40d742b1864e0ac243cc46318d121162f88584907b007c882482d803e3b9a28fc51f21c51d1e3a38294904b016c72448218fde05523cdc03502d119ae326866b0f363cb231ec06103c218f240bc0e9208d203628e8e228e570f7439547ed8bc617ac2cc47cb829605147b942258a72089428947358e6a0dba2cac7cb13ba14ec10288788aa737fc2b585e90aa613347b785948fab141c20847d18a021fba3e5c4eb10f11b7e25186de8f8b164c2a28d708f7f37e41b947b9827606ea3dac7b516ee171c5bc47b58b82170c5ba42d181320b423d3c19d21a51e8e2aa8559057d1e7e2158d73096a054c02b90188e6b022474c47078e0e1cd46084793856a08c23c8cd0f197e05d45da478b86d6356a3c3c461090d1dfe02483b522da02723bed1950acd186603286188ee7457c2c2468b87de1a2a3b8c14b12891d9e0ba817717091cfe0bd8a948e7704cc09b89248e1715f42af8e4100420542383c0950e6a32d41648cc28d8302541628c3c8d6f3c7c1e646b5804200cc0a946ad81963852345c4470ac62bfa343c70b0d0e04d409d88768d0f232c09989fa8d0b158c03b8cbb07711a0e23584348c87044c3214681839e015c0e6467780b601640e8418d8116063232ac3630e39194608e81a88c9f015c89c40fb81f618d602b80b086bf0d7c72645999e3e0f42006c00d209a18d42cf859916d518d68268b730ac241344aa42bd806e0d3c15e46198e5611a430c46318092039c0da86310321189e15782e08c4b0e8421d42598292096230bc24f155d172e79c8c1d1c2240d22d4c56b21963db22d2c48f08b5168e1268f1684b30964002457d806a008c0a84389871204d409b89028713251c09989fe869711ac22884388693024c2398fba868f332c64981711795099e1338df10ba23682133c5cf0ba6369a132c1e31d39098e1909144843b17942f68354842b2e4c39f4209863e050c7c141f78642057a0b6c30b22823d520afcf75188e2c0a086c2af0b79038e0a79131000903062298459017b03fc057402781e618e2008c70707020e14449400f80a63c52006cb191f6a421c5934007884a3ce2000c6250001001618d833e8007021c0df400182be2fc400280e3042a2dec0f0800117fa041c5fa8175004e205c000c00501c608545bd805f02be2fc40f080010d72187c0018c01042a2dec02180068003000c0af8bf10002003c0068bf71802001c30f8e6d04121dcc5fc4007800a038c10a8b7b000e099417480711f5605b2006c2eb042a08cc1488005000600445fa8fab042a2dec0448bfb0002057c5f880e31bf215d40068179181a17541fe80750c4e1a2c2ff85a8801b08545bd800d02be2fc40f0800501c63ac405e86270d020e047d04011842a2dec0438bf301163014000815f17e2001c0ba8e930362419c605400380062fe40088c00817b058c7328eb08023004400680010686057c5f881e1000a038c10a8b7b017a2ff40858107180e2fd41f881751f9201ca05ec011010e2fcc0458c0501122fec006834302be2fc40f08005042a2dec0038265017a3eac5fa81750716058c752865103621a1413340bd85d6001407180cd042a)) (q (ReplayFast.packedGroup 6 0x11b422c80a309392efe24b8bbe97af2f5c5f383ef07e22fba5f3cbe707ee37ba716c5d7052d22be45c8481115d0cfe2f684af18be0cfa711cfb91bb52c7e476859d11c1263e4c789fb89ce27ea58ecb1f163937765f88ddc918711fc24288c29c4317941d14e1f9ad605e465f45798af215dc6b24e1d9c4a32ea70ac2711e7210bc0704ddb8b7216ec0498a4a9a7b34f45f7817519c12f5e6ed8dd307fa2f5a705cccf068a35b2704c0350046054a6fecf0306811b2e23689fe88ab11543654dfb87d23ada6d5cdab1bf60ff41f78bc69bf72f441f88db29b4b3edc040814f068101c60388da50ba637ba6d3cba90636319c6ef8da69bc317ac1d14ddf8bd6155c2ac8ddd98be0cf26decdbd1b5d373649c8b0d200a22ea109c33b067a016c1094dbd979a0f7c6db4cbb997636026d5cdc517960fdc6d64da7898a17ba2b8c4852215092e2b8853f1afe257402c8913049602bc06680ff087a114a6d0c321128a138a1d2cfa718022ff2063c3a5018d0d6e048808d06b60b7a569c4a315a531c601b8301131a31c2643cf470e491b363668c7a94ff388c300473b95aa1cec4504857990e054a1c4c8570712233a4eec87314fe23da32ec6ad0cb9096e17382768413096c104825c80db277403648478402211a6cfcbe3055640ca497c205125d2146428820121e532b61e8839b098d16463e891a484930394656419f805a067a0a6c14d0491038e2c880e296f704244a0483d806a20f23b8c08716f51a16262877080830104342418d80ca06323afc3190ebd32b60248cac856300bc15846c185d61b02321c17f0c85363607987b097f72b345fd4d8b89d246026c2cacd1d71301e29f855297ef2b345fb4a1b9dc2301a494cb9514363cda428c929040a21426c0cdb31b760f646e242e1833223a2052c0a521c108c61368230857f0b8c17082f9057d31e663b843701ba056c63c4a9187560ea45484817810a205a6b9d12b051d2a7654e8a588fb3091412983390fb135c662f88e90681357613983529a9730bc7144d459e2e051c47448b391661022038c5cf00e10ee613683b8953b0e1454e4d1785b23d7a68ac1691dc212c426443b9855608c200cc0190d220ee2678c5f71f8107be10681ee99db35d485d81950d420382674cdf905b5339e053861699570c043ad8df9049a32aa672c1a319ca14942f68c3a99cb068c293419f806a007c5fb8ae9054e067c0704bf588020e8a12fc25f04aa2fd2640c48f19023b72671c1a5224904b6194812c99b3338c129824519b133362c3911f1999338e19d834102922fc266cc6ff17e20cf2666c9170a41331618d8e2919873d3c1b946b5863a1ad25e9c75b049a0c046fc91aa8f8f03fc16f445588aa1f1c5e983ef17b932ee8648bcb07d636d2458c133116132e63ee86ce996f355412b4cb598021612658c0cd060d32ae89e82909953049c1aa4ca580b2016c0e9425793b2095c01c4c9b8196037c24d4c8d9da217fa645c2011255124e88c86008917124c24580e0990f39047e04c8188e23d6a63fc983052131f6180906c98f342042398c768e171c2c8bd42bb857616ea63bc4ad1ae531d625685ee98e72f8c5fe44958822014c267448d891a12540704c7185560b6a637c43b0156257262fc14f18bd31b62998c6b83d6149a634cccb02ea2f2a5e1c32117860dd261fc4ad187d318e238840c98c317b47b784e298bf051c01c4c57872a2d72626c32123120dd2625cb4d005130fe8988eee86af046c1ab4c378946439a617c25318530dd46338c23823a054a610c429018129ce86c89ea945f10cc2db49dd8b222772367c6cf145e1b3c1c28a72983f058466847d997c61322221c7d9183e110c2208c48983f36ac2238c4a8fb331346de84451b5909663ec81d084933fbc12c80050492244a60cc50b099d304e0a68c66982340b45074b9197223462607c4e306ad30365478e9f13d5300e60189ea98170a4c1478103010130268169166980f3e7c8b34c05829a1b9a3c6c5e90f19300e11c899294ff21cc87f46b58d6a0cfa00dc01b14fd2bfe00d8afe904b006c41249dd803627724c6c01b1319097600d825c8f97006c3e545538036154a4c1c01b13051dc600d87708693006c1a44c0180363dca5ffc01b1cfd244e00d891297fb006c8574bfb8036468a378c01b0de12fe600d912297ef006c7f045a9803616a25fac01b218d2fce00d909497e3006c85c44e38036138a57dc01b15f523a600d88e8937b006c4de4ae980362ba25f2c01b1d8d197600d865c81c3006c0704039803600e25f1c01b1bf521ce09d813510e52f160fc838c978740b41aa4bc19db63fc4119812f133f3e544cf882e977f2c9c5808bbb177d107600d80ad105e410c79b841d03a12efe2408dd2977b08e43be4b95815a0b82557c4a30f9124b600d897103463ddc215849f172a0acc2dd47a7925a2c0a071c01b01c612b40ce814d155e25c43d34bbb961a00ac58d4bb380362bfc7878038969b17bc525c01b1dc523f600d88fc906b389479c47f7855602b43ee839f08b11f7600d8a4a8fb3456c0e941598036023489181588f070724383c15102aa048426346ff803605248614425855e403c0864303803602b41708f9505f60c0c41781d114fe122c83d842508e6108c37f913f000a180237fc0330556456a37ac7dd02cd1b461c883b481ab) (ReplayFast.packedGroup 6 0x185c306898509ba00441e5ce51120d0df636f8a9c85fb07bc28342bb80fa38a41068ee1057638c2173c56310a10aee03e829705260b9c714820d0a0e182c1838a7d05750be62f48b8717c507be17c8253048a0f2c1be82f903de0f2c12282530c160bf45fc43cb801a07bc17c83cf0796319c17c8253048a2ea45f18c5f0636003428084dd17ce0fee7b4840c879f101c14385d887970034280879a83df0be4129824503de0df417c81ef04a609141e585e517c6261417e43cb83de131a1becba917f10c7610088ac85f30cec17c8b5085fb002c2fe8a2c85f300342808e290f3507be00685010c1906b618d8c288207308c1ba4025804a2c7a038c7510e962efc2a285650f8a0eac5488a4706fa2b22012c5a10b3e237a006c20d001a03145d483fb00e200947e780d3019e08342988cc10da60e1436b40719f9e2e2c008400d9ed6003438e85e7063601c43048a2c80e31414006900d0e3a0c7462f824d063607bc0818011201a1c7418d831f02d201c436741038e3a09342f681ef151217ac210829680e3083465d839918ee37ea006c00d00e20c6c6a54071801a06b4038833d0bce18243cd40719ed6083417c83fb00a6420c37181031e06054c12a827d006a01c43058ed12062036451e4071819a3dac0388e1b079e2132038ced100e229c20d6c505001b06b47b5820d001a28dc18d8c6706ea33140978e490312032c6d282fd0c16085442c87cd11590bf618d8cc50196369417e83cb0f7e0a5251bc00d1367182c3cdcf6b145900360d6800d063638a46338cc5048a051c62f80db01be06a43f7879b10ea180c306479b8a663d921e5ca371b4d00361e5824504a62f8c263800d07f60f2c12282531bba041413e8255019a08cc3cd8a3707a621366c086ce8f3700d465a89b30d9d00361e5800d048a094c5fc400d879609141298ddd1afe0f2c12a824504a61e6c4268a370c06003251bc5f10a1521361e5833704aa091412986cf17c608cc42689b38ea21d2c5df873c801b0834008800d17d521366ef85ee8f371e6c6ee43cb86760f2c42683fa92db080444e484da05203247988a7d16f10f2e19d831d202a35c4367834106760a5c2f68ee10bd6108465d83cb07a61b2e06f8cb08843125c365842113fd0f2e72d820d19760f2c29982bb998200420d6c2bb0e3a0934806831b03de06b471a42f99dc2083471841ef87f640a408182e2835b0aec38e831f063617b418e900d029e37746bd81ad049a05a42958c0b03de0be48d4829685f30c7417c82ff136609da15dc2bb0c16364415d8e1504a621344b6833d02a60474109825506ea3b442828153006a083451b86ce85773854129884d12da0cf46c88153023a084c2828bd706ea386c1298153006a083415d8b830dc638c25ebce1504a63644426896d067a054c08e83751b223854129884d12da0cf41098153023a16b41068bd71cb925b618d8bf1057a362a426c84d0c1621346c88e1504aa094c122849719f2386c72f884112da2fc401c83d1067a04741ba8b8390821b3c35e83fb14fa2e0a4b6c0b712d933e66c88504977f1d2c2c9875085770f3c7cb80df0575213670a8253016e09541228d91041a14347688bbf1cbe25b45f88039067a04746a18c4f1a4233e40da884c9a873b44286820d06ea28de6a183d1146e1b8c6de4d43983a350c79c496d841a00d40a9896c946f0fe4143827d221240c406c8b89146e164c51c4bbf9b223b442868e1504aa351c7b58bbe9a8f083470a82551b22094c05b84971cbe351c0a9811d066e14342d683f917af095412283fb050e09f40658bd706ea0ada6a3ced10a1a25b66338011067a179c2f68c6717160fec143827d019640c406c822d1a8e25b272fc82d02d1364670a8d911cbe0fec14381050bb136063a587510b26360272fcd910c16385412982451bba30842ad803517c6397c18d85ef0a1617dc79c87ef073229443b281a89cbf36443058e15048a094c6ee8035041a05a472e4d919c2a09141298ddd0ab600d45f18d91063617bc72f83fb019229f45d981a89cbf156c5f18a2f006a06a406d8e5b0a9617c43a34d91848a36441fd80cb0ab62f7a5ebc9fb0a1640c406c8bd7147a28ec2cd8a369b2336446bf4d7b806a35ea6c8c03502d208346c88dfb002139762858e309cb7036c0648306835306a41ba4e499f3e0dd2720cc8b114d385670a83411e06014c7148e35841a3b842828e31842a004270ac33b0682047c714831d18be36440d6814f1c2a032c06480cd056e362c714814f18be364429880b71c522de61068b79120d385671480111b4a0cec1a08e29063a317c6c8820d1dc237ee2958cc0936738544d94def91d6236c44d88e1118a3f744354d91886631da6c5c5eb0b7a2fc24a2c945031e00e26bdc43322e12fbe6c58bee9a0f3b442838ce18a56371a618c26f1c7d16f621485bc982f072422c480b9016148a2c0c2950b02103a5aac3ad16a92fbe5b08fcd169d2fae5e88d2502ea3342331c96116aa2d9c33188ec97cf0f1c1ce87c0884310841d14bdf856e16e25ebcd7b1b22338472d8d0697ab11c4217849b081122ce23888b294e32aec1c28a7087f73edc040805306810fe61fd8bd707fe0fcc1fc8bd487d32f7c1f490511bf52f6e2ff885887f72f5c1fd83f507da2faa1fdcbdb07f6375a3b3cc170ece30c2051c4971c4a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x68c8ac8587078e00345d4836304620ce4142837511d217640958479099a3b4429c4231801a0d8c0d18f6b04fe11dc18d91590b0e3d9c1e483c7060a2ea400284bf202a317c0a78c0104620ac405782991876169421b8f651ed616042cf8b3f09fd12fe002831b17521ad41ba84bd1846260c367427f9ed611dc006831b17520d8c13f824d06021d6c4f7800505c61764153864f091630ec4fd850b1be635646ec85631ecd12f606d915084ff0c6c0d19159175200341b1827f0a161f6400683630a16429418d8005202a053c3f7833f8a1627ec1068e49035214ac0648deb1a76356466f80810116119c73a8bec84ff003410683630636068c8ac85871ed63924768850d1b9a09fc119833905122e344688255097a185a13fc31b000a1ad470485570799068e23b8ba9001a307479c82b505660cfc29880050346317c1e3858704fe0a0c2ec915d081d0a2e26e85388347003423b8f39183a0acc19f85310db21444002812f06c60c1418d8ba91da238240d1828b04fe161c1e480e10faa123c387868283471764247848d0d0630ec16981a321ee12fa459c8ad1ca224c236cc00d08ee3ce460e82b3067e14c4002831b06c63d8437f8507078e161c141840e8a630c6c5d4828504f617642c3848f091a0f1c3418c3b226e23a2288c33f001a307415a8ba9000a144462f83c70b0e0a0c7b1840e8a2300341b18c8c867f22cc006836308ee3ce4852827f183a0ad413d833f0a1a3b442ec846b000a1dac8c3847905061b6418d8e490a221fec37f8c47069e3b5c8898e3c8a231434768820d120e24242888531122f12f445d49099ee221aa483c8ad0a62262a459c00d06c63ce48528c1d056a09ec646833f97520cfc2a5484d964a2c0420b8b128f930aac85d47c5984e2bda39cc5bf15ed1bfe18d8ba90e721bfa3e0c00504a609145d487dc8ecf0c6c7a94739856a0dca36fc31b1752051c369c14f14960dcc15a86d28daf0e0453546d397c61f02367c07d05210b3604c82cc8d9302ac02e442f821610ba30bc42111c117f626182d28b43037c13b459f949e0e04568458195ee159e1c08a6e8aaf037c8a845318ece2ebc1648b90897b23841d588d0863b0c7442c44b9922e132223bc00d06c61832217d11d060d10b643a803886770cec14b43db87b60e141c08a7487b728841bf8a3087972ac414d89aa87533cac22943a385f213321a0caa508b10cf6371845a86771c44183810b08b5085652580911bb507be47588c511c233ac46840719e3e389c4f9400d801a01c45d4831b182638a466c871d005239242ad834f067616dc217887503de182c2fb41ef8732440452885870a0e3b440f78ed704fa09e41f482152062227219dc00d00e22ea466c831b0e3a00a4714825518ce304c19d83410f7e0df4295834f0ab639241ba833d038608546e3884100fe2f542db437d833a12cc219852686830cec70d860c867701c4714831b001a2ea466c871d0052156c1a78c130a0e0cec3df850518ce392412a87fb06ea070c19e8341080a37ea1a0c7fb0a560c6c60985050e3a00a45d48cd9069e0d0403f840719da10bc23b43418e3a0ea219ec52b1c16221c44289e711150cee19d910085a72b741c08a5a80e300341ed89b3001a2edc6ff80710e961d4412d854506fa128c06a83cb0bc1028e65182d280e300342ab8071078e0e8c88081ee80e301c40068f6b145a155c88084b90146114a038c071073a3fe419e800d176e096c1be874b176e096c251875106821f241e5c12f1bd10df62728010867b01c40068f6b145a0cee1e384bc80e301c43cd833b06fa261219dc00d00e20cec5db833d025e13741a043a9881a326c1d3c2fd0e8d0e8e2ab8e210b050df62f285e307450cee2f68de080e301c41d0879b22020cec1be807f074e22cc204842d09350e9e3cd8861001a2edc1d091010c0621d4184875104b62abc3a5437d881a11ac7e28c9b0e8d0cee1d0879b220221840068bb70d9e1d4412d874b177e0eac1df8dd083df2edc1d0858716e6160c19d850704fa09e42c040718ab616dc2ad83a7220201c40f7807f17aa00342ad83a7220201c40f78433176e00d426e837d201a04bc12d8fe300210df607c837d04b107be01b840d03de093429840718ab60e9c880800d176e1b6403843a7885e0ea41e583a708111596082849a8a63156c01b8c9b17bd12f65db85051c3512e6049839919b1108626184b909790f8666c855b057b0af42de43db953633621e7c55b0b6d0ea61e5849707510f2e0068bb70a0d0ea618f86ce874f126c03f840e86fb04bc1a0c0d504b50cde61d8532863f0cdc80d831f1bae0f846e8433797121b246e983e31b9d0c7e1f683db1bc50bf60858306857710cc1d141ad873216da06cc0d9035a2d2212dcfd706fe0e0451141ef852e096c149407180e21b3a0d6c3a707562cca06cc3a907562cba006c1ef0576094c0d680110576094c0f781ad001a036415d8255046607bc30582fd063e139454e431f8ea242f43a542fd920e1d443a585450ace163c1be400d81b2003415d8253041a07bc70d831f066e308c1ba82fc863f0cf418f8169171609f4202873885fb13741e540d981b20c6c0f78c2f0575036600882bb049a095410681ef05fa397c10a8ed1050e09f481880d914661b7c48442bb83de00341a0833b1c5237f42f380570576) (ReplayFast.packedGroup 6 0x4482081c06d06be0012036c06d000a0d742d18ba9001a040c66c834f0051040e002835d00da168c0068f1704a60914726831b1752040c13f8375097a2bfc08e88fd084e0b4a081c00506ba003403685a31e2e091472681031da2094c0a98507184604844b88ce080db01b47b580050dce04bc76882bc832f2bfc21385270a42065c0e38f2b08ad01b603682311ed613ec0978ed103de0dfc459424d877e22ea118c00d049a091412984fb028e251400285a304620034640800506ba27ec2858ce084633dac12f824d0466095419f837f0461097e0068f6b09f6097c097879f0cc6170c5f7425f801a00141ae85a3028e053c15882451e2d08c655b8ab1217a2aea0f7c813153d06a6060853f0859050e175913280e313f42b8400d825606a40388ba90636336438e8143001a17cc0a4c875079e00a20a1c12b00e20c6c38e81a9005204ac0d48071182608c46834071835204ac00685a306321b9c6028f170292050c12281ef0be60d4c13e86090a0a01c42068f8f06aa40b479781ce83df06a4095800d180a1d0c12f8f6b1e2e08cc0f786e7025e13ac15ec0d521b909ee062808084bf06a40958f6b04f6003418c87430dce3c5c0978149028608cc12f8a4b19b20af430583cf1da2141c23884330a5603546f28b4f169215dc39e42bd846604bc1f085f310ea16da13dc06d035304ac15e82f906361c7413d8375034a06a4006427b82560af4714827b063630ba13dc12b057a38a4129824505f2319c0a3827a85f304ac15e8e2905f2319c122825306361c7413f83390a8a003219ccba9028e2f8c52589cb00090be67b5812b057a0c6c38e8c67025e08341be852b0672081469142bd82560f2415e8213801a0c642f991210a02084a15ec4fb057a3dac095800d0b4604bc19c837f21410af609582f909f614247b583c9049a141c1068ed111660af481844bf8a4607b440543c98256003426185f310c20be418c8511097e0f24126825310ad1446095800d09860be427d85310a1300342568fe71af63512261cf6b0a223b442848e0d01b213ec0978e0907a2373c2618557969e0efc5864511952a0be6095800d05f213ec28888610be6155c42b801f0ebd155e17c812b001a144430585f309f60c640a3814f06a609ac126827d22421404038849708aa2c72288cf6b05f204ac00685a309f604bc12682550a2237ba06cc0d9177515162f9821384260d5223bc27d06a10f863aa83e10e4642f423b45318a0a448217cc2f9025600342d1831904260d4470190570b710be67b5812b001a168c18c84fb029e051c12f8a4b05f217cc097837d0a232c8c19c44fb825612fa17cc3530bde09ac17c44c184d609bc5ef44bf9c9a003223bcb5516750f862b485db0a8a13045a743cb87962dc215dc2bb00710f2663c887518ed0df6456886b118a21a442c433f95f21ce45794339931624c456881a320490b8646188ae817b257402b80bd015e114c066894a85a70ea429042b184be0ac215ec2870a0e103c15e8ee885772bfc15d42bd88e20f3a158ca4b057a00e213dcddb0122292c517803884bf033c5c3816720ad093678b800484632ea41be8cd883530c647148245097a30c4662412d95360f82095c35d0009040e5d4814f1842317a002c00d06c600143cd402b840a068a002c02b0ffe00ac23b824d06020b8c002831b12b200ac23b812b195600ac3e4824d000a2ea40818c5f02560c6c23b800d06c604b41e48edc825b00ac23b812b17a5040e015824d000a11dc18082e300ae1f243b3812b001a0d8c70481530abe33c2015c31b1752040c12f81030052040c036800d06c63b44081812d0462008c01b800d06c61fec095831b0bfe00ac7b382d304f604bc0028289035109ee7e684c3075a2cc2118c1030dfe1f02015c5ff001a0d8c081812d05a63d9c01584c3025e0014117c233084106a601a85f70a0e01c4207412d86362ea41a786ff000a0b841ba41039c1a04ac006836302063dac3e286d70b8e159a081c12d025600345d4847706c6040c1198339048a094c14285d9091e244c7b582d31ece167c1d684211e124602081c12d0636001411781a900fa040a117c12b001a0d8c36f41a9800a04bc0068477025a0d8c095831b0f7e0a4438881a909ba16942ff82d31ece167c1d685fc835304b409580051c123ba2096c12b06362ea423b800d035204b412a8f5513b208c2096c00d06c63dac23b81a9063639245d4812d04660ce4122825312260834768850d05a62e3448b8616825b00341b1812d08ee06a4095831b175208c435a8373045e00dc0198021056217dc63a42318f7e155c25e8c7e825b003423b812d03530a2485986e3000904b623b812b001a0c6c7248ba906c60cfc19c824504a60a1413d85d9017a04b4489820d1c923b442868b8d035104b61298ba9025a23a45258a2e8353143476885d9041a2f6c25f8765035200d48848230897f0d3c8d8823187d225b4118433f801a0d8c095831b1752001419f90150da50f262fb8874867f0014006836302563824768850d07a20fa42ff8dcc856306a406e843d067d09fe1ba84bd0ca108c65d18d191a2234c46958b7d07be42b20d1c8ad03f624c2095c31b08ee04ac0d1824d060200144ac82e2834704ac0d18028825711dc13f812b049a0c0400282e3060a17642478634825713ec13f84770636)) (q (ReplayFast.packedGroup 6 0x142c2f981970afa0934149898d1c760d5a126c5f30aba182c2c0828d1cb61ad203ac0750a15068e1e980dd0d69065e285805d00eb1b4c161405d9ed601740cb83010d16182c28589fb0602365c1608ce10b9a09cc5e680ef0ebe0bd433f86231b5e36f40218074813727ec285809b0afa0f446db419780ba182c4fd850b04e6065c140827d2052372488d86631355065e02e860b13f6142c670827304d6065a07ecf8b192a03f42ab419793f6142c3af8db70136199c2ab80fd192a16046a78dbd18062c6a07eca73077e463204dc9fb0a16083469081a3040a0934645405d80ba1b24139833b224214142f98197092e0b0413580fd036209bc262814b028a36ac04d875f05762c7204dc4970a561f1458e8b4d179e36c46e1834d008603c403a8cc10c4203ec316809b18a109be139833b224214146048f87098103f619d91210a0a13742f9849701fa15f46d5833d0e7206a4342826f13191a161068beb052e0bfc31a868510a225540ba8743975a158c5e34739841a14ac69188511b9636c46608563023626346a840fd841a03f40d48b8b05c214e207ec4971b5603f238eccbb16391306295903f0f8909be39c8fc0832f09cc19d826f04d644840cb84c10d930a04345c27d2351065e282833b0be610740a581450072410c5148e8f032d1306139833b224214142f984c1098a1a2c5148ebf0d9238ec1aa46c9945209cc1378297014a2ffc1a0805705aa05442dd87c08d170cec2f9845b00ae054408d90571f811306139833b2242141413584c1049e244a260c27304d60cec890850505861b245f142c3899a141207ec20d0a56348c5e78c9702f60cf202ec273067609ac02e84972242141407e828104fa40a4260807b1c56052c0a284c5039e020406480cd14fa0f4c6e586850d160aec6ce82c30e3a2c72161c79f187a35441618d988e3b164c2ce89e916691a2e2f98263189608aa260c505067617cc260857d1336014c2b8c4e306a91306814827d092e3e1c2958dcb1aa231446d8868b1b8503f6139833b224214142f9849704de09ac26085710b02052c0a284c5052e36ac72d8e13060e033407e83d3039e2c7415d8263169915c613585711812087439144c184e6125c137826b041a13042c082971b56396c1838ebf14fa330419e46859a1230ac68d868b1a3d1306139833b224214142f9849704d636ac2668b1d0bd22f0c3a1433d8d0a22d203dc1d303a2078c4cb405d80ba40a419e805d205209cc19d91210a0a09ac489845b00f60d0202ec27306764484282826f04d601742608581052e0c1c0858e4e898317cc2b88bc30e390cee285898e80bb09bc135805d0b020cea02ec5f30db209ac02e84cd187e42dc2f4895d1786130202ec26f04d60a5c18380fd00b91f16295849705c2370a3e0c3251c851e7e43389868f2732bc6b9405d80ba244a3c1d18f10d5065e0568f37032e073c13188748ee7078c7924765995217ba3b1c37f19a62ada3afcefd08e20f441cd85208eb711c46bb8452800321ac4628155129202d400088588ea7137c112474d86fe2a3a3a1cbdf0982447414a473d8916115a112c4a504491ce60d490568e473de4130471d8be630fc2ae8261216e084a388c23913811c3e1898f3686830d0424b46ff8be609cc3b946e78ab60664525898d014e189a36fc273000a167c7d1899905251b662be8d7e8c33142c4fd8df286470c8c30c46b59f2238fa25fc2730d6a40b425f86d38be641a2367c6b5205a0014604859f1e5e27c20d4d02d0352176a35ac27306a10aee7c3814b028a292c15d46858b8622e2335cf6f0fb9199e17c8bf30296133a2cfc3250236167a331c9930b2626b232ac3211ea5194671284588c9f0b641494631a18a280219cc3390071186612187528c2f26346cf45fd8ec6355a2edc4ad101516f64c589a906fe44344be45a38642443a2cfc2731419160602d8260893f10ac24f85b70bd225c47bb81eb1e5515c6149829704de0c1c709918a8acf175c22b456585561d32181c233025e0c0a2afc0a7049e01f40a5805c8abb0c8c13583528ab3131c33384ce8a8b455c1af85318852114a288cc6308a5142670e845285a70b4c27dc42900710f861f085e92089094e6aa82528923124472744c3884a020225ec14b1689077667d81dd199d10b654c895c884b041472743e188562c0a1e7d01904550f2608d89f086bf0d7c3ee43b982963e1a1cbc375065227c21becf5306320ca44c6436386123d4a1afc2b517ed0d762158424867f0c9c19f434f8aaa2ff21a2c23905950cfe2ae8792867300bc638425f8ab2097a18dc3450cd50c662ad85bc85f312bc26342d3828a1a1215ec02318dd0ac60028eee82b3015c0ac427f87ba186212fc3270771096604887f684ab015c3c14253a0062eca125c1dd122101061fb8040848b075c318423183f60702114d02306e9084e00f814b04b106a60f69080829f13ac7284149819208a20a3c8db082e2312096c67721a504ae1cb8b5c8207016468b406d9f0e092a006c409081e11ac2b24005801a04ac00283190bea3572006c06d06c600345d4831b0caa00142f9810302923362006c06d06c6003408180050b462cac30585f30dce04bc096860909ba03540514103800a040c0a3806d06c6084c298414780da17cc18c85a306c600340a3814f06a609ac0d441ef8a02) (ReplayFast.packedGroup 6 0x17540fb46cf823a05440ab81b1038e12dc61c86c9888e1dfa0c1c4f1176a198c0c18c8902fa35ac6b186c9003e02041eb8407080a35a46b78d6507223dac6b285791f4a173c3f946c99d5635b20c1c11b09e22ed40028999025e05740b4917f098e13740c144f183e201bc2788d6c8d8f00140aa46b5800a055a345c62900791a1628790788cff064408a8cbe8cd314dc68744f19a1e13c45da433b88c60cea331ca7d1ad9172e311803c8b7b18dc0eb81d90b7733bc8168cbe8b3f0fdc6b744f18f2205ec7578c8889c7080442744e1815a406225fc1d105322ab2246c19d175510861b084be87570f8401442598486094a0e9c5551ff505360e9892282870a6c72040e984020e340a190ec81232bcc048895b040216f455b814d045e10fc160883307020e0c535838d205e3fb40c48b750f9a3d1402280e90b921a5a117c14d05822bcc048895b0b7a2adc4198b37040208bc5b68381070629ac81783210caa06241b98b751e8a0a6404b8f4312f614f2117c7ff029901a60348718829b2bcc4d68005142e02444ad814d191604b20a6c09109c504b64d381c081c70a6436340918c1a1384071814d0b7a2adc41c8259135a04b414c86a101223d545b68239068a3b6c1758a6b0bb20c84246819506e904b612c89ad025a2d840a68f0b16da08e42dd832f082644ba096c14d0b7a2adc0ce812d175626b2096c14d0b7a2adc1f0819d058208bc5b68f5504664264096422f95e642d43b18a6a81c705342de8ab709e62db41178b4f075626b42108b6101c612b43398a16884313841d589ad09e62db45908239066a04bc27382a4875705342de8ab70ece285c12cc14d0b7a2adc63e865504663b6c535422f89e62db4590814d0b7a2adc27883ab000a09641178c7c84b327f4210414d8b7a2adc0148b751072053459b8259169e167c5b6825d107a3f4c5b0459f829a2cdc12c89e7169d09665ba814d166e20e42a98b6d04b23d0c14c8b75166e09642de8ab70b96167c5b045cb8b7a1edc55b42598b7a2adc209841714322d820a6c5bd156e00a42e58b4f029a285c1808ce720263e5412c823309ed172e2de8ab70b3e1d4c5b045bd86fe2bca2cfcaf319a61b5a2c0c2a705bd15f657d90428aaf2bec83d4231826608c2271c4e312b5153e8b58f1889c704cc47344e1800a285a260c4c111ee21cc4f144c193ba22c44994469922a04ec52d4455800a165221bc8850902223a1f4c51d20710f3e0ca902e86af276c102887686a700848be434d877a0d3414082870af2354c6c38d6e869b15dc5e8433b8b9e121a182c03909c62682142c14b17c5095e12b8f6b164d09ee1b082f484af095c546827b050a0bd62f98bc2850b0d8413dca4307022b1212bc37f1589091e1b08a02841f155441a91008343007413d4001939a0004785843a80030bd400085d882b71d345634001867643042b9800104f23c2c66640018ae60cec86089cd012632dc18082470ae60cec4e6809304ae06840ad80011f2d056e0ad8f33139a0bd40008f0b086e3dac3058e2f06990006799815b000a182c1828287050a083c5c58f6b0001095e2b9833b21822734049913704ad091e2b98247139a15cc19d91312182024c01c91851f0d0d361438285171632ec45d433d8bc617ac87c905686770cf419d856c867b153c832433b939a024c19d84730a4612d412b433b9e1610da0d0c1a104ad0bd6785896485770aec2b585510a9e44d420642bb9e16447a15cc0650116119431c42b78b1e0eda14dc1fb1255074e0fd892e8123088415c8091091e0a6a048c2f5051a016c02c82b71f02015415c809105761a8419d84cd03a617942f686771192172c4f981e3091a103219dc60b05ea0a3402d8059056e1a8402a82b90122074c33b81e3091a1f5217fc00506c90ade17a828d00b2016c11082b70196036c10881d285eb3c2c15d42d982ee05e45d342b984420aec00282b9056e032c06d80df0f5e1264785828d216e007c1e786768573182c27982b885870fe478d83e88573088415d8005216e16047c0828d0046182c35082b9194a0b0c110828d00aa0aec00285810c1608cc14c85d905d609e414282f50b6e384422a82ff099a45fc16c42ff85b20b2c2de84e10bfd0bd6119915f1b560b66165897f070225ba161c1f1000a11e434185b70bd21c8c76885408573182c04882b9091613cc0ca867705190aee0148cae8573088414dc2b922ae3c2c14641a383460f741fb8ba0851b0884002826084df3fa4119892884d321ac14d889a849b0f643c341f781ee396475d82c1087e03e20d1cd2707d62e7a035c06b0e91065e0e9877303a103f64648a1081b30f4c1e880cd10a5026e74b821c80eb11a46dc405d9ed601741a18075013615d470d89fb1ad633848bf80fd0b3e20840d8854b02ae3e8c45e8daf0076353c62780d9087e065c4cc8bcc832f09a407291910cd103f670d89fb19c23e2c64a86cf1291026e03a805d01fa04bc0cb89fb013633848bf875f03ee131c6d780d9181a36f402984c2832f01d489040fda24227ec67080fd0ebe36da03ac50b0dfe0174285819700ea068c029808101921ad20d1d02900f501d60cb850b0be6017403a899b00a615f4607419780ba142c0d185f30c1614140cb826f049a052c0a2835306420a5414982ff05b2388c1a0871c84df1b4c266419780ba))) (q (q (ReplayFast.packedGroup 6 0x358c0a981c9036203ec21f84511872012410d8bb51182100c0908d6b1aca134c65f422fa18233ba10dc8ff01ca3aa207dc08d02a611ac331849b0082086c07d8d6a8437230461641f789d218c20a9cd6300aa0f5c0208d6703ee046c0908bb51ade086c0a9805700b608bc61c421b9ac601040fb8121176a010c6b3805507ae00640d8821b187223fc07284451d51086e0fb811b0082001445e41f79ace07dc10d8d6a845f35042b18d0a83ef023402a84011aca358c4608bb5008635bc1eb81f70c3e1a4c2bc9176843732fc04680550082134c6b68d6508de100c10d84dd1c123b4470d83d484372ed426e8d671ac6010400c81b1049230e40e38ed10a56449c30441f7976a006403b40fb8c163b42046c0fb011a35aa0bfcd0f1ada079c33182108243046c02986b4823f11d486081eb1ace1a1429640fb9ad2010400c80fb02fe2ed400281551332047c0908d6d0a0e14ac0af8f91002105fe0e480191ac635e431486ab0c3e194c0378d0f01ea01541eb81b11e2230e40e38cef010e075c6b68eaf197e45e40bf87171bed072602086c681f735a46b1805507ae010433181f7176a003c6b28d6f000a0e4423081550362072461c8049088e3bdc04e80fb0c5e0b9434682b683ef083400c81b103923c4461c417f81ea00645da805f1af2187c23e86b880ab015402088411ad50156282804180aa35ac020808d9ad2198c29b8d0f128235b202ac0411ad2198c6b18055087e02345da800f1aca35bc07d81738af20b9207dc3910d2a3a2c30d86a920ee35041438d5f01ee1754126408d811a00640788d790c521aac19d8d6e811b198c1ec83f11aca003c5da405589ba01046b4801900aa140404685ff118902366b181731aca1184032850107ae00643318447088230e404680fb00ae18d40598d0f0362071c0a28cef010e075c0bf8bb503ee35bc12e82871a82158c7b588e082ff075c00c8d790c3e194c6b68eaf197e1354289917882e70f5c6b184c50032198c2028bb51ade03c46bc800b0c3e18a432986ab0676111c2208c391ace03ec02b86351c220e6488f84711a1e06c40e381450a1e0d3c67790811e1a075c33f4055808235a400c850b0c160b82020c21b008213140bf81731ec901066b18055096e0064331809308d6126411f8d6b118210042808bb5057635bc6b283910082350411786830b0e016c26280190cc606a41a885f7104a0ac40cf8010845f08fc6b5801900aa198c23584990a0209047b588eb0a02171c875822e848310cc0bf423f80aa11ac26e87ef1c66131a0b9cc6b1e55015621f80551a1e05cc10dc7ef02ff14ac6b64173896e23045da8d630b3e03b40b98043003201cc310861b0da20ed46b2838f1de905ce021801907ae10040398d6502e3188430d86d080ab10fc25b805507ae358c11f840708022ed46b78d6500861b4434486930e5501563718055185a284202ac46b182e38ba00cc0191a1e05cc5da817f00aa35a40b88c3902e62ed46b18c2d04360f5c200803d1ade359430f83910d263e9210dc0551ad2198c70b8d6c82e701546b480191a1e05cc20388c104363064286421b8c1603f20b9c0551ad2006468781731912014c00287070482266410d8b7b1aa9086e02a8d690032086c68742418032343c02a8d69047f1fbc10dcc9f1ad905ce09780191a1e35ac0b98cbf1c3205c481681d08417040c149417180aa35a400c8d0f04160724644821b176a05c44818cbe84370064687820b038a072464480551ad240a42038d6b02e6459c65f420b8032343c331820b047e2ed400c8d0f03ca32fc0b8821a847f01546b480191a1e40a40288407000a35ac2ac81551c3232240b98cbe80ab015400c820d1a1d015602a80191a1e07240e28e451ad9086e64481c90cc614bc6b642198c16095a02ac0551ac502760758713013905fe6b58e1f02fe3cbc644405580aa027e1f78d6e80ab30e402a809f05d62ed402f844701d60064687846305d21884311862d1dee1afc0d88ec303aa1eb440e82ca83071a44345409f80aa2ed46af8c390b96111c35482a080ab30e404f805500a635046448d6f0ac6111c02482190cca1a3483b81830775086600c8d0f0c5e3bdc0d881b704ca33ba04fc663010230e4223804901d635bc04f82871a82158c2e7833b0d523a2c34686b30e560eec2d58d6509f210146b54183802e04dc120409f9ade001461c844701d6006468786631abe0a3c2ea809f19de078c0c184870d4e18b47648ef6830711e4230845f1aca359c6b6839908b60fa204fc4470542111c02480eb0d521a9c346862d1dee027c0d881b705820b146448d5b02aa0a3425b85610775006633184f1176a060c65f817702de35ac644800f00a623046b28d631ad20e441ec800501ea35bc3678cef022a006461c81b5088e3bdc3648245043218cc78c8d5f0d5619ba00cc183197e05bc64484f1176a014c33181771ad6358c4608d69001e35941c883d9000a03d43678cef022a021c23081d900c200643698219830632fc0b78c8909e22ed4029866302ee35ac6b188c11ad2003c6b2839107b2001407a86cf19de04540438d6f00c20a1c6a0804f20ee1a243078219043613542f040199ade198c21f80b3058207dc1438fbf003235046ad83ad075e085c11f4019850e3efc6a08d5b009e158c10b80188da7021c0fbcd6f1abe) (ReplayFast.packedGroup 6 0x109c019801f17f5035606a91372006148425980eb01560ce2075cce508ae159c2c0848a81ab0d74002860081770a9c2be40b3800a270a04fc4a309be14ec06a853903b603d4231871b09b1023609a81331371017e02b811d038e0542028c87106fe21ba026c0ad097e2e52020c0370046098201fcf9f18ba027a00bcb931be500260bf80171ace119c0048d628033017c72a858a8013076c01f8d6b002e359c0458041191212ec02a8bb500a201840048065197e35940468019088235a426784030fc1006600b8d6707260104644804d00320ed4344868f0d3a191c20c813f0a1e06c40d9902319dd023601f80fa80a300fc6b5808d002e359c045803f1ad6076c02a8bb50082322425d805101ea039c0798d691872357c6b780b30d121a4c3958d6508060a1c6a08573099e1b82059c0171ace0e4c0208c890976013458c83b50ac610fc0818d4080a3005c6b3808b03b601545da83930082322425d804d003218e431b8f3f0c8a1a34743865b076a10fc2228c3900a23cd407c81b10582054c7798d5f00263efc8728d5a80ab017c1fa80ed1caa0152039c66d1b1a19ea01fc0b31ada00fc6b280731ac502ce6b680171ace00fc6b2839508ca358c07583c5016603b4079834d1abd02ce00b8d67007e359423283950166358c05d8065011616f2075c0b3002e359c01f8d65072a119434a80bb8d3e005c6b38663017635a42378499087e3ca420c40bb8d3e3ca483c40b3802e359c01f8d6508ca019404580191ac602cc2038bb51ade03b473387b10c3d02ce01f8d63002e359c6b4844101ea35946b785cf049a1aa47458172807f005c6b3808b0082322400c86631ac6013401f8d6901ea117c0598405176a35e430f869d023e33bc0eb8e7a816711d41e6839b002e0276636852a807f11d4200849d079a0bcc82940178082322400b80b31a1e02ec61c81b9013a20c405d8c390166343c0208c89037202746b1804d002e006401f843f04822ed4808821a817735b405d8d650166343c00b80411912389407583d7080a33bc5da8f290e7d03ae0f58120817702cc68780bb08a235a421f80411912358c00c80eb19de021c08981d703660f64230839100ca03d402686b90c723aec30986410d123a2c09e83b704ca0b92075d0c11ad902ee05d8bb51e6a35b405980412182073205dc0bb1ad2358c6b680b31a1e01046448413003235e430f8653218233bc08981d7036637dc0c840bb8166343c00b8831007d02d6287843c816735b42398ede80e70f746b740179ada01cc0778c39002e02b40208c89024633bc33180b3036614bc68740b381de30e40398017015a358c33181b71a1e1ab41a44017808232246b580ef187201cc6b184bb009a11446b483ed099e10fc0918cef0226006433180b3015e06c477986410c9219c4329869107760ed42b08017016a0a3414e8d5a816b01040778c3900e6133c6b186631912048c6778113087e11446b480b3015e06c400c8d6b1de601341f684bb0c921a441dd8d410ac635ba059c041191235ac25d804d07da00640288059176a35046bc86210c3639841dd81410472218a039c473008232240918cef022603bc61c8d6b0032198c6b18073016a02cc07c81b100462ed47798643086a190405d850f1df101ce0208c891ac60134239812319de044c04380ef187235ac00c8663058206ac011805100b210d488c8bb51a82143c2d6805f07ea1cfc68783490552356c10b829f0cea188c30a8d7900e60e446b480eb1ac906ae6b18473008232240918cef022603bc61c8d6b0032198c05881b11de6190432981ab0872143c0ef8190836f01046448d6b024633bc08980191de6191429b8d69036e07b40e441ab8b5a06c467780410cc607341a482a91e0e356a091c0ef1872198c6b6851d03d6048c0d890670356007c01a8129015e3d4c4064123841635a46b580ef187235b4239851d1ac60fb40208c89097601340f586630126038400c8123197e044477986410c9219c434884d31aca384434c843f076a005c11782dd038a19a2117c5ad06ce0acc1518d5a824735b40f581231c7e3c32105c0ef1872198c6b684510a3a07ac1f4834b006a008c2ad822b1eae02ca077cd6d045e03bc6878d6d008232240dc809d1ad607240f681b70c8a09120dbc65f047d03be0778b7b1ad903be0208c89013a06dc677869b1ad903ae2288e2508062ed4077820b1abd027e3728522813b35a46b1809f1ad2358c77b862f0c8a00647888bb50082322402282491ad603ac25b825d027a02746b284050a09027677b862f0d1a3a2c3158447010a019404e839105ca0edc3078265846e42f212ec0411912044408985ba81d73bdc317864501d601143648015027d092677b862f0c8a03ac25d8ef3002a1b2204ec461088e0f6404e424188a2090461c862f0c8a09741248cee84bb010464484070032418482542499ada07ac28e82f6807f11ac331803f04922ed201fcd65007e187c3498d630e5635ba01fc041007e3222124c407093109160208c890366044c00c8d6b1de6358a120c041191210fc228905f187108fe331846b0082322432b8ee5047e357c5f2878a847f075c00c81528393010464481c9176a03b43218d62839332fc26987a91ac9054e0798ecc824311d483940fb9ad602361f98d6e80ab010c2c540418032010402a83d7011a)) (q (ReplayFast.packedGroup 6 0x71c053812914f60e8c04482fa8253071405382ad05aa16d401c8e01025217bc2f985f105e7181478242098c1602b4043808b01120c5c1798f4d10761e947a88f430ed2082441342f3833a15bc17482f310290ce67a6831d8fa60c661bf87a4862f1fd418ac5c10fe10bee42085051b1d04d609a805085ef428c17242f39e96203a174c08b1bed0b96002876c85bb3d443d542d9800a271a049c45308b602a404942c99b3a1e4a0e4c1c913d50b1649f820115a10aee5228381158d0ade05683412085042e0858340855700bc01682a28553346c69285631a110a9614484768127024c27d42a380722a6c0a842a180a2211c0fd88f4853f1bb4306402b80560c72012c0250431060669e82d903010a7657c90ed12c1088e2b280288443088c110837284e3133c029855884cb3a6c0d1425f81963ab2125c4e709d60862103d161039d06065cc8181196507fe02881b59d3e068a046d19b011a243409b88f283630f441e980370b41069e4a98538831b3204095c48f0dd904661c689f90a79045e0028117043227ac0998938822f02442c988cd11c204cc4ab40558b36024200cc4e31141004e2e6825f090217042e185c51ffa45a41c2853d09d6139c1c3837f03fe3d340d3801303120da40da824b02563d2425084a90826107c29486a30f7618fa009c25f090217042e28ffd070a14f4275838703fe3d342e685c309ce069c08b84df09ba45a40d8836700263d2422781bf082601545bb8393025e1c6c26d8265083e128479986a3099614a43fe863e8027097c24085c10b8a3ff41c2853d09d60e1c0ff8f4d0b9a170c27381a7022e0dfc0d88367012e02641038019002604640c6812b09a209947998b9b1c0e33fa132ccd71c0e2e5a095c4db025617820c6cffd09ce170c2ef831509b62ddc0c686ba823312ac18b8118822f06c41b38265013206d46818f3319ba004e31e8e790cf2004c08b829f06dd099621f844f18b6015479a8be8834f10fc0d883671f8e29f4132853308e611d40d381b5089e01545bb8b811e6a2f720d3c1a704e23ccc6808c5719f909c666d8c5719a9069e2698e7919fa043c0d34265887e07ac0f68265194e018438d8e79037e004c08b80990e6909960d881b3036a092c63286351829097e12f837f0b82053c454425f8b86097c138849f04c909c61bf825f0aaa41148b4827109d6228a138ce51114509960a7916911a9097e1bf814f113d09762738b28849b0c645fb417f82fe071471741a38182224c126825d09ba1b540d18539112e1214091821884bb224c0608381224221fa126c60b113103067b5889a817b048c285406d80b21b64036811f017a1d5c060424986c200140f7805c84333dac45d8219113a0e04126885f000a01444418249116e072411c90bd1f3222d2126c883113a09341bf8894849b092432a88b6849309242e082568493182c7b588ba83470e0404f41478346051a0bfc1e302fd047e08f849282a7076c0a942438486097a122c7611439031e23d80c6848310a45ea41ad8ab606b211fcba919d908be16490ec843704cc480420b887e095c24b84811b8507260db81c90ad6082c10d832d09e615cc1198335025e416c260421b8a9a3c2c58e4217958e0bbc4c9420b84163c2c2b983610be609445ab420b9e16082c12b82170b822a2a10bc2570b820dfc561420b8c163dac0ad41c9836e1ddc0e48dff0b5200cc00f8cb88393242c0dc8a3f20b223bc2b941b9a2861c620dbc1b70c1606e20dbc1b7157d06e67b58b1a836f06dc1c08a40836f06e419081b7040224d4669837521e22c3a0dbc2570642418c4c88f53162e3dac2df81b7163506e61bf8a86836f091c58a41ab85f616020c8c2391279063e4358969026e268a0bfc1c50cb905ce39d88f4828f34d469783df174d04fe380832e827b16b446d811d1bed048e2808f63024604f409f814189ba0c045838538827f3d8c28086f90aa62384002805109ba21ac09f88db0ce61314152413f8a023d8c00286f90aa601443c183b91d36226c50c819d005210cc574413d9ec6140409e88c511da13747fe413d827a3d8c28086f9027e154c470413f8a0204f400280511ec613742b0813f11b61c3c3c18335025e0a9209fc12111d61704476413d9ec61404091c4dd10b24454456411f80b229fa028c11f10fa21c4028838104f621b208fc5f9023d048680c84ad1f0e017c4b84095812a3d1208fcf6b10f904760a388ea81f700144f540ef88d22712075c8c522e6216206ac97d06fe262a02cc00501de03ac190837500b21474300405981de03ec06a80eb0756114c22c85d70c3a0164729883681df10ac5d88ce5075103ae08e860b01aa0eac0c78f6b01f603bc2298ce508b2123c2eb848b0c3a0164148827101d503be0c780fb01aa338c08e8005075616a43008023101a182c1ba830908260ddc14c8f6b1ece3d0c07740fb800a03ea08ec005023e0c84256892d1f0e289c08e805706ea147422c411f800a3e1c305811d00ae014c898845b06ca38b208ec4ad125a03ee06a83ab01f60302081c57910f503ee300818f0856109c40689bd06e903ae04885c701d503be4af85950eba2d4a075c95f16a62bdc49b911481ab03bc0c780eb01aa327405680ab01f6146c04e40fb8a4e17b46b08afe81df0c0407784270126263407cc2e305b602ac155803881df) (ReplayFast.packedGroup 6 0x20e002805100d201b442c802b071a021421f802511a2252438c8047808e43b2036c7ff0003009447680690002001403688c5023a032c086885901d6112c23c8117010600ac1068d29219602da08bc86b000a1e0c4f682d0821b032c0348028819701a4000806d023a23ac0028051034609a40658e9b213a238411980a1a0920242036c06900da00a4050406d800a0144034802511da04344708859037223440369059025e07fa086c06910d600140288239019600a442c8b2d066a23440978116819721ac002805104720992012c06911d6001402880cb11c20434012886b0f060bbc0c88d8310b200a4060410d819601a4042402580d223ac00088db000a0144086812f004a068c74d8233133e21640c58f51094e16c428c4025821a04bc00280251292045e0438c18804b032c470800500a201a447585bf0122090c086812f0a8e173437c8bc104de267c4488025049e20ac3ee410d800a014403488eb03fe3fc444885bf0122042e2fa82731899032e3ff80ca811316fc04440cb80d223ac43582ef0196068c8a18d82819721ac177800500a2450c07182ca817f038c6fa406980d202861bf81a280d300147858069055e1e0c0508321017b000446d800515420142050c381112101a6034800107020ddc1b98891032a098a045c195042101a603488d1000a01447f6886b1e1623843c186730efa0cd409790b5010e22443c6811680d32164002805100d22384596886b06c61d72034c00500d20142026c12f00990006000860c811327bc048400186fe03040028059118a0224045886b0eea2164075802b1d8a07040c48949095a0004293408b8ffe02261bf80c100b22314002805111c20224435808b10b2445c46884ad09ee1c0c042408b80b21234042408991c20dfc060800500a208e419783350612281c00280510472252425684f6810f048c2674085918a238404289e711a1021647580bd0fde04f2041c9cd023d000e7b580870db600143a78085010604cc00140879e8e020e0418709010e1bec044860b1f0a1c92043c0a10106021c04580bf0a2e1c5205fcf470142021c04585170f7902e627580508143020c05080bf0e12032c3e980b906ba004c3c440b9817e032c05c87d2817f3d1c05080830116021405f835d0e1a032c7a487248197182c04440bf81061c141bf87088143022430580a10f9e17043e940a18112020c30580a10b823d1c39040a18106321a044c7db01061ca40438085037a07e437b4083810602fc04180890f0a028466987aa8143020c17b408981060b9404180a10e8a020c04580890196210c7a187ff1051032e04190a30f56123405fc2e9103d0286041808701120b74160802901063b6c85a82331eaa20a2041c0cb0106028417483810ef5028613d80a08107028466980a1010600a41f080cb0c1602fc39b8f4d0e8102fe305808501123d7405f40cb8106028401482e90f7a0f843d9860b1e9a1f4a050c083000a042c06580a082171e24851874e8197182c1bf87a505de43a436a40a18e620dfc3964083810604a40864083825202840cc860b035a032c57e80828197182c0d68087010a022406480dd032a306c0e882af087a35d454c8591056d020e0508087010a30942b280a10252066430581ad0ffe020c06580df0d4208fc5ca90131f963fb415e4083814204a40cc9043010615f430581ad08d62ffc212841d02163e548098a5300b60dc44c0894b0a3e21d44e585f10c0a1d1a0d6c08301160214044845718821dc415381950aae383c62c419983320284094808b010a14ac62c4199825202840cc862508760e7c4e5860b035a0c5a0ccc083055e3d5c37381e882530284094819d091a029c0ce8771033200147c0819d0ee22a6488c891e833306740e784231dbe247a094c005025213840cc808701121e847a885948333182c2e0831c8253182c0d783191e9a04a2053c1cf2102079c2ed40a18c16066408680a1033207140568bab014d0716043808b0a2e20620ccc0a1015a07140cc87d307020dfc3c0902f0f4906660568199035e02b4104848102510826043808919e60b5467a85d11a0907164658149227506be04380890f123d44002874e8333123405340b99e9a1eca053cf4d0629028630580a10172066c053819d015a0ce418b40a7814e08542db40b98172043617487bd06fe1e5205cc0a1014e066405c8215021902e630580ad062e021c04580891e9a20ec85588188143182c05680a1062e02e431284390876037401a839f0456272c0d6cf4d0fa602fe1c0878081730c5c0ce83388143028486080a704b2028439382330c16071c05380ad017e02e43e1837f0f3102e653d82d70c1602e460e86ee81730e8c05c87b302530dfc3c740bf815a29ec0e380a701061dac3778913017e02e485e87f4817f021c4008fb3101d02e60458085089a0eb42e188068143082405080a703320abc6ed40a18106082486081c5038e028405380ad041602e409482db14f6094c70881af086a16e406f8555067a1bbc13b8d7c8173430430588cb006a10cc0d78ddb05aa182c0d6855b017202fc88082410c0e0a3c6fc8343192e333c69182670de5082e104860b014e02b415680350ab60e646ed82d52202082c2f982f284170014377803501060e641cf90c1169a0cac1b0820b077e36e2105c20b0fbd0ab604182092182)))) (q (q (q (ReplayFast.packedGroup 6 0x116c200818b04e61ed20c5d01f0f69025600281a900ae3684507870a80bf001409f81ef00563e1c04a85a512ce017c53e9080812b07bc0028094827f14fc0c5848f22ae04fc7c384ad0352368c0a28c6100720e94135851121660d4209fc1ef0a7e062c24790430aa6001476e813f0a5638e420681af059236246e58db10796158c6a882870082310a0d7c48f2165062e0f7860c826308cc19a8130827f07bc09f818b015a06462d2860c831700140f786d90316183209fc1ef005204fa0c5c11f1db904fe0158b0b000104c659189e0812b02544b4824513c22154482409583de1fbc7c3812f09ba12b4098809515f2269c14e413193164454478409583de19cc8318aed13a215ca042c65108da253201fccbb0111004e04a80850c162b8c0988005027e14ac04a80850026275c51a88a309d6058481b803f0a02286c66f413f812a228c04a808513ae40dc0f7818a812b00141c08095137602143058a090b8617045028f990b2904762cb8088812b2c8c04a40d789fa022204ac0d710ca004c08e85ad012a08e474d81398052068a04ac0950702222208ec8d7023a3c2c469411d81ae219411c826501ae219411c80850c1623645de8edb0b1e222412388d481af004c16080d7117e02b41bf81a3023a235c31382331db61954444411d810a182c08e40d790ca021430580d711ae04762e088d881af004c374808514f6035c30588d909023ff40d384dd02962fe206bc8c70702027a04ac09501ae0214890811d02630974044411d810a140446990371679035e80b837f010a17cc1b08bc30b862a8a04ac09516b2405c5af8f0b0b8e2d8a04ac60b010b3dac06b408384723e4a039c32106e60dd4159819501c101c6244919c80db168c1b6401380da182c009406d80da3dac572406d80e23dac4a8800514161ffc4d4808300d901c60028f6b12a201c45ad8b6500da0bac1bf8aa9141601cc4d48083810a06ba039c00512a2282c100881b0582025414c8f4309fe0e0c817853d03121f347a2813912f501c67b58b5b06fe2aa403889a90caa0e0453040719ed6206c0028a0b12a208e40398f9901222af4098401380e2004c553837f15c5004e038808314f2004c493408380e2001404188fb00262722041c07101060dfc48d40838402020c1c0837f144a047404481ef152e40dc0d1411d890a14f2041c37f1ed62aa2038c08300e20474002838113ad04761c08ff10266228a038c08300e2297c08e85c114b902561b983770612062404a832e823b00144dd8a3514be080442a89751ea60e3418482eb027d020e038890f0702249a038c3211ed601c44a885f3036e06e2038c0831ed604740388190837308a41aa4191832226a412385c313490646190865506ea062410d8ae0810700147b58a0b0be60c841ba902306c20d52038c00500e221544eb407181060644038408390aa2b92038c0710372020c83141c989ba436a0dccadf0372062a038c08320c62b7c451879d00e106465de8b2d032216740cc8ae503de022208ecae3129e08047b58b67023a0014504894f11b204cc1068ae3040214ac64184eb02aa140469d41b786c22542038c071011101562c7805481f7171c07d415b96d217045b540fb8b862dba044c0fb0112056c56040e3a06e027a044c15b0112038c12b85c1041e2b0a0adc219040a0476125853a81f7038c2e1825681c7182c04440cb9c4a16dc2aa87ec814303dc06540899ed603ec563808901420e04522865502b5028608e81c904ad022608e8257011206dc4c982170472038a044c11d04ae028439380891649028608e82571326085c07182331eaa028459240e39d360b2c0718a8e8393170459240a18b7e028208ec2bb158e056c19081e916261f940fd8939040207247a98b25205e14f40c483830a2e0e3420b811c8393264c56381fb12720aec00289eb06861f940e48131840208e429e8335065e0e0c09c81310bba0c3c1c68569018e04720fdc1e916260aec00289eb02b60c840fd899309e62d040db41fb8576056c32a81e90576056c3f481fb0826213405681ab079e1cf20fdc1e91bee2c4a0f4c15b03d20c8415d41e986ea281c0c48939000a2b1c10089eb0f721f3488a88031619021e07b8086838b0c9c1bc4069987a01a45c78c44835f08bc19a41ad97c2335c0ba8d32833341bc0c5c18b15ae00fc0cc8adb224213741b084210a563af46e5418b8332170c56d403f800a06b44508a3313aa13ac1c28ff302c2062c53b8925007e067450387a719be0ca42398edf13e106b651989d509ba22847f9818b070a249453b819d140e1e9c1bb85ed06521a847ba89f114fa0d220ccc60b20dd062e0b08ad309b103060ed81530cc20302039ca611db6282a001c00300e5027e001809e818f000c063413d800609fa013c003004d04a60018810823b000c3f540c38006030a08bc0030c250436001887881d7000c7e140cb80063aea060c0030c7502f600186b8816f000c30a408780063962042c1330001020e0fd8201114501b68a48ae480d330f436082c71a91011e267850b00fa244a012c3d502050006456800500a21be403488eb004a23b4000806d008e02140568bc111220dfc2e380c1012206ac8178321017a0654119857d2359011e002805100d201b442c8025010a00ac21f838d0106011c097808713f64452023c0470669) (ReplayFast.packedGroup 6 0x7c42fe41f58a120222063c3b1018d03a6192876481cf03a4073809281d307d4122821b0b5a03a409541f5843207d408f42198b8602420fac5cd03e9039e073821a83eb1dac588411f84320dfc10d40e981d2060c10d811984020462074c21b01d20e0410b40e981d21e9c009821b014e0854888902e81d3024c08f860107420e6486085c706ea2d2c04840e786fe0e0410c8655042d025e1988335233e460c2ee830904660dd41b98f5301d2062414c809304c606ec0df85b303ea039c04b85c9082a045a13dc073000109d61bf818a84df08ac10081c6828f051c044424783f62b2c112423188120c7c044422987f20222110cc1d0121084e1268239049d083e002805881f311fc04440ab8a060222053c04b00b202ac04484e7014d02ae04985cd0ffe01b402580590142151c05587ef002609d42958fdb082e0a646df883705fd02ae26e89f702450286120826d048614ec1c685c90706139c050853c814f14ec8a5826c80b31ffc02c835b0a56180422c80ab08a6175c0538033006e088407c40a7807a2f8c2a5404b8096029c104c0590a56180479b40a780960824053419b8336004a104c03d0112139c104420b952a004a104c9f70001029e10d825d1d360c0c74f404b8096029c3cd41b98702094a053c0a716460002053c04b01261ffc03685470436082418580a71942004a053c83d033a425c0538f0d00020bfc1bb816105ae2552095c37f0431012e04987ff00da04ac0258119040a0002025c54704c6090c10d825d1d3e0c3474d85c9025e012c2f08237070e069c25584a90906045a095c32102564434009412d8fc60002049c21304f6024c11482130702083c8178cd3025906de84b80128127084c0db82c10416080429e8093071906de137827f036e00f486741b788aa06dc11481b9048e0264118800084ff06dc1149115042506de13f8029036d09fe1bf821284f70dfc0db426f842609bc1c0820e84df0d0c002859501c62012036cf6b00d903be7b580ee80033dac000426d9ed60b120c7cf6b031d00ae7b5802a81ab3dac06a40919ed60242135cf6b233109a67b58aaa84cf3dac39942659ed6169a131cf6b0fad09767b58a8284b33dac57c42579ed62cba129cf6b149d093e7b5899c849b3dac4fa42479ed62ce2121cf6b15a109067b587f8847f3dac49f422f9ed62582115cf6b11e108a67b5895e84373dac4f042199ed6273a10bcf6b138908567b58a0084273dac57b420f9ed629ba105cf6b107d08267b58a3c83f73dac4d141e99ed626c20e3cf6b131506e67b589ae836f3dac55c41af9ed62aea0d4cf6b153d06467b58978831b3dac498418b9ed624820c3cf6b12d1060e7b5890482e33dac48a415f9ed620220adc59301110566608837a828b355400940fb81f6056a052c0ad1f2a410c0528301068104fe2568012818303cc060413385860222098cf87002504b68788012825712b40af4121833a10b205dc1950176404a054c5210025024e1c1810c80e707e4099812c80db00040028a130126255c09980730002024c7b380051426255c099806d15d9024e5768755070229941908cd3076501ce74f8ab080e33ecc0cc405f8d7a102c044404d815a0abc1be8626809308cc026403d800a017c54d80490a02408402f80730bd2199c01e826d108900f60248501204201c401e87d10a5612bc77482830116100c8c9408b9afa1d2a039cf8d009101c602491b30296408425787d100e22b343ee405f809246cc81084b10a020d4c0ac84a10fa2004c2d784588093012401e879a8093012402f80730a7e35fc0458093015a0d7c01440938a7e0d7c4ae408b892202a45a2808b03a101ce02f853f009205140a580710cce0a1401c8191015a00a4214853114962fd2038c14b006e01c44ae82b5049901c605681c7038a00a202fc0490a5600f47b582ff005608346914049807a183402c879a808f11d404e403d9ed6001402f853f007a048403881ef008e114c8ab8531009202441ea852b025613340a28073012504ae5f1807384d635f2024c413002624741a7404780921004203848f00be14fc01e81ef000201c424880731e16011c26685e90256244c1358323085e0a4414685b88257001409080a90425011e09781450296292c169800504d60c8c21780468093001402f8121098e12842f480130b5e16da023c131052100f602f80050242017c29581ef0b5a00040238049027e0244015820d000a00f41388405050634cc69f857b1a2500f669684b7087e0f5c5d28043007a015c2ac8e37025606b41c886d10d121a4434e86290f2e0f0c69c841b08a234da01ecd2d008610fc22c8c3308e200f40b88d32827f001402f804906a61b6429f81ef06860f5c2ba85550bea09cc6398a1f0a56016c02b802b041a2e946898d0d18660394308404983de133c26e802b0a75011e29f81ef00020124266802b041a1794258855d008e2e2c0b381ed1a4501260f78005000204bc09f84dd00560834024805702a2046c6fd806f030d04ae20091928093346c25b843f07ae116c6158407080201245ce812b1a3904fe00286d9098e09c48bf82731dd104ae0c186d080bf04fc0f7802b00be025676584ce80bf001409f81ef00be00ac36c895d00ae3b2c2ac405f827e07bc02f85f5031a183202fc13f0a7e07bc7c381a90fde017c3ff812b012a)) (q (ReplayFast.packedGroup 6 0x8e42e882d080ab00140368071045e060c1bf82ef177a05c40c5834500aa0c8414c815880e300040fc906300e60912015c00300da071c06a81e904560e0c1c08191000a061c0858065012201541e183c100e1000e071806d0006071c1c180050456093c0e385cd00ca061c8cf802b046e020c091824f00ca021c22782fb08ca205a043c06508c2021a041c26f018e14f2015c0391f26029c6fb844104de14f2001c0e300da00e4001823f000a060c11c80a7065e020c6fb8ed506220c3c2228ab30cb2426a001c0e300da000c0158005017100ae0718243070609b40368243071a0bb4002813d05c9000e01c8099000600ac0e0812f1bee04c2001c003088200ac29e40038b9a019403680b703b63e6c23080f500060b3414c87ad0d66039c80e8bb90442024a073c2d50aee0b6a05bc06d013201947cd90b108c20e540de81c103be044c073823b046a08e405b8117071a0a1208bc0f70571039e7cd82cf05a215a47d880f70a92395a071c0e7007200f403681170256022480e809302be071c1c082af01c606420afc06d203a024c5dc8091177a00147cc8216825700e401e80aa82472f140004117807200f416282d50a71039e01c803d00da011409182f3055a0af43cd800501ce09a48d682331f2501c63be8237047a01c48cf81168247011401c803d077a01b4091809102561e6c0e980931fd208cc8d685c1035d04ae00280e706fe04b40c64123807200f41574119812a0d22077cf291b8502e612682131f25029e09f84f6812b036c725407185e207f41c64039800a00e410d80a7033100e604a803901de02540388005007204aa04ac095000a01c405c4095812a00140fd914704f6085204ac045012a03be1bf81a8812b011400280e706fe025440940e39f320242053d03700010286712808508a5025e5e782d31b710216042849680b3016416482d5179501661758bd0808b00143068045032a039c02c818d228e01c61c080e280b3039c02c811920e1016688a8c370331011630680451fda024c2e68195027e00140738059014e02840c68097029e04bc26484dd024603e429c4045808a18340778fed041d011607781950372062421f82c100e2063c8a3815f04123d141008383008a41f429e418fa22206e2077c60d01de0c841b98299037206247f68093032a0b0486682430b92001407380a7048208fc0c78257142a06ec0df8335009e07cc0fe869681df00140774209a28e1f340cc40ef837206240ca80e7041203bc199420981ce1ffc0368fed0126151c3068059041106e67f680930c1a1ffc0368d75205e0ddc073829904a601640dc4253832a35d481780e706ea0c2419880ef81de0e041334247829e00020fbc00501cd07160ce801283570a34229417182e20e040c6418f84ae04ec11f4179999637040bc8177179638ac68f4095831604ec0d44039832a1dd4003c0390356001c0a591af029614540c4868103e20252003c195035600a4129806d048e001c13f856904720712003c247000a001c036818f04d500e60ca8029159a07dc0198037007107de0ca8acd00521f742ad8195035600a418985b6800f07dc0d58f29000e00f430c4007807a0654566802905e6001c60e8f39056a10a433585e50bda1adc81a4217842e0e0410d403980720ad46ed4285800a086a131c19d06e9094e0d5910d032a071c1c08190831f065419684b703561294129824f031e454a129c26304a608e40d58f93066a12ec112427f8a86153a129c2391db6094c1d68f9284c70c8486f81aa848f06540fd8005042a06ac0148f0b00da098c4df8ad883ef06540148f0b00da07dc0e281ab04c6091c0ca80291e1601b4388800084c706540fd8ad906120dd20fbc1c5032a00a40d581891e1601b40fb81fb0d622b620fbcfb3035706740d541c5800a08540e281891f6606720e2c19500523c2c0368005042a06ac25281c5049a001410a81f70bf50716002821503ee08920d5cacd032a00a40e281ab050a3e7414e41c58d420dda0d5c1950052098c0e281ab0d021f720d5c60d04fe3b7c0d5427f84fe041c08485d884ff0d2487e801284c7098c13f829c8413129c70290d504a506e62a38f43082e3d0412941958ffe01b40dc80930a8e06540ce83750bda0a74209858c837306540ce8baa832b06545d58209032a1ffc0368093205e0a9c20b81b904850a9e2a3858c832b18340c48195054e3fb418b8fb304ad0c5e002804a854f0a9c7f68092854f105c28b4209832a18320d5c19d054d065605681ab159a08246ba9043032a122a104cfed04110c5664c8c8f05860af46498d7719210c362c180908607332c0b78d1e80d701ac0ff430190a20ab40a642ff8c16125a17dc2fb0892084a17dcf93049a061c7cd818285ef2fe4191804a85e702440ad806c85d70b4c6e242e983ce14d2172c24d177a093a05cc1830172445216ec3d7090d01de1eb807680f30f5c03c426587ae099216dc3d70edd02261ec808885ab0f8c04442d387ca0222165c3fd01110b261f58088858f0fd404442c587ce0222161c3ef01110af61ee808885770fdc04442b7890a0222159c3ff01110abe1df8088855b167404440138a46004a153c52500250a762938012851b10ac00942858862004a13fc433002506960d28012833b067400942638966004a05dc4b50025023e04780ba8433) (ReplayFast.packedGroup 6 0x11bc19b809d08e20082020c02f009e179c071801b001213d4020846f066e0042020c005017600bc25b801b0012010423683d5153236c425d8c968083038c02785e7005e13d481e80379c920042017c0e3017602e4017803703320e0452a40378332170c043402f93ca013a00dc04f0bca11e405d823108e2006c02380a8803702e423c80bb046211c4229804f0bca131c00d802f1e52371c01b85cf002d00de6d884eb211500a625884af0c2e00a200dc0bb0172001407180370082083479188c91dbe039c0848a1109ae006c01e80ad03a2292454c827701dd039e46480bb01ce0f4c11840e78176013c4648edf041a038c05c8041006e178c017841101e641ec2db81010116039c6d880fb01460eb41ed410184fa0a0467440f388e208c2020c0e3009e179c01b80bb06ea0dcc0f18df9132e440a01bc8c901763c8c07180b91c2600140178edf009e179c3a3810100360dd4020828f04ee00dc1ea82270bca01a412a84c900410106020821f01df0f54045406980d21d22017c04f0bc615aa010c74b04b6137c6db85771b91003e01b802f0042003a066c0cd01de041401b83cd046103be0778037026503be0668037079a018e0318cbc81d7017c26384750bda1ada073c2f907a900063ce800081c7448400040c1a202000205dce1b000102de302800080ef180c00040658be60002031c5f1000101662808000809f182400040278c0e000200ac1990a820e0437e40038006213a007c35f0445002e4b18c548013003c077801500fe00244648f231d66006c76f80130bda08741ba800a801300246e1400b80b20042004cd1f00160054077800500b2014429981d503d607b467b8ccb022a009c00883670326195c329864d0636196c0b1800906160a046ca815303660cc2013c001001e347c005853303da07ac00a8dc5000a17cc0f782a520ae35342b680e91b5a27c4173400b81de03740058ccb02ce049c81680630025002e0008015001e002c89084051b6a01946d6834300ee324c22e81d902221b14027864d004e3652005c001001e005403e80ef1b8a002c02c8011016e02ec67b819d1b8611d46da85770286300488040bb80b200441b38077192603740b58ccb022201840ed845d002a03bc0c981b30cae030418d8d950502002203bc00f002a01f40778059000a01dc00880b702a2055c0ce813f00c606da05bc035034a2ba203bc00103de2664363819b01760514031c473053900566e180151d46347a00ac001016e003c03b8343082214045e58dc500b2001407680790c3e1a4c32580e30dbe2a647578eff199636d40ec8163002a018a071c343192630243628cca816f0004007860b0822140426e80051b8a3af4048409594fa067405b839680ef003c206800f00b22f2c0778dad008601dc30f86531b86317453e8475012a332c0f086f1002207ac1b38cf7022a064a007c00f1b82038c6da82c51b89038e07180e701b22f2a073c00f1b820b1c6d640e38002386c007c505001e03bc098400f81c637146d682bb1796046400740e39b6a371415e8dac80b3039c5e580e301d6389402c40eb81d6347c07180f301ce0d1c0bc8505041a23242628dc303860ba414e40f381d6347c0f280e71796038c0b3803511920f3402c40eb81ce2f2c0bd8c691926046c7558dc281c7038c4648edf1b85038e000800501ce2f2c68f817b18d2038c649902d03de046c4f8815481cf000400280e71a3e042c08b8ccb06060764649811d0a0210146e28dad133236d4087804f1b2a03cc09e404f8722371414382811a9a00242b1804f0af603ac3578264823b039c08b830319261f9c08cc0cd019214cc6e141178216039c68f902d19ee075c08b84051b8a36b46da82030279045e08b85050215045e000902d000a042c08980e71a3e14040d09029132a09240e5860b202e05340a1811d1b89044e000811b1332140475f80c90fcd042e00080e71a3e37040bb817d1996324c8908ee081cf265c0f38dc281c701bc0bd8c691dc2324a001c00303320e040a78886800700040cc8003224103561b0800081230e2404840c7856e14f205cc60b000102de08c8f29033a0dd42f6829c814f04141a0409981320b2c1618bd881332fa415d8dd480db385c77e803e80b301640368dba8127216c11c888a81230014106814d02aa31ea043c38114b1020e4ef8381138501ce5a38a6715d501c60008af106fe0e0455a82f514d101b61658db480ab0af415d8bc8803306641028018809706640b98ad5026901164538381111900e6000879d05fd00ae68682191ab1001e15781ac8003001c04880010b8e024a000cf0b0001001e80b80008007137488a400180022c8c01c8003008a0974002821b1d3e04bc0d38479053d000e03681c70006001c12e80051fd6086a001c005038e086c0368239007206340018243059e0a6433980390bda04fc01589731c8d00ae0c6916904b9000e01c803d000600e41258f270415000e03880390006015454d802b065a012c2af860d02820bda025c05500560cb4001803900e618347cc804a80e70abc04840718006001c3cd405580da00ac02a803904720ef4339877d0bca17a42bb830c80ab000c00380d4805700140018007023d000e001802b048e011413a402b808a063412e812d03ed000e071806d000600ac02a818d04b2090c002821b177a))) (q (q (ReplayFast.packedGroup 6 0x455401982b0806b006c15480f501da002420380238e862f4200fc0310026019400a80b9003601640038005041a3a8c7918351003e0a047928107060e0cf413c81d5058203a44aa80610046100426b8075087e10740568157007600d434b80e5179d00d66248c530ac630d2011c013000e00c400a8351003e09e44aa80611e4a3a8c0ea828100122f3c6d8804301e225ac3118128803f083400a8013153623240188065003e00d41928354803f0054009803106a2006c751820d00b2001c2b0800500462a6401b81dd003e101c20282a500122554030803901ee01d42e9810d017a0b0435290d3087e0b7201ccd9b1b26158c6a4401f80263a8c4648f23041a2a6c1ac80c9013601945e181d1052e0ac416b903f003d00de0118013119201940f1817f1d1e265c206829708e227cc1ce839b05620c8458240358026019418283d500fa103414b8e8f03c619da018c015006240b401680150036016400283c9039900c646489031d6642fc01a8f20805b006c00a80590172001404881550b86008610680050d0e008200fc1a319f60dac6c440158172005400480070ac2004c03280050aba007c02e801d005a00c40d09027012d005600385610026001424b8fd100b9001e00d8007017200542828037056e002407e849714523cac6918c070b86050a01bc015017200dc1578070806f00fc00d80150a0a001c05c801300ca00dc01c800901f22b3c1bf8205150a0c842cc8db91d46347201bc0b9006d00fe00d80150a0a02e44728041055e00de3ad8db91e5229f409887e700d9005600380b900260d0c00d8059002a01c47858037013e233a01bc0b900c6171c57a40158172005401b80630b822bba01bc0b90026006c02c80a30686027a00acf0b000f006c0038059017200542e1807311bd001e00386eb0026001402e4007802a004c03280050aba007c02e801d005a00c406280cf01a2034c0d090271d0a0844003401f80260014804805c802b004c00d800510462b9c46e8a671686016402e4013817200540b4803502d60374092801f0192006c62e86e51f3e01dc50d85ef006e15543bc804b0162004c2c383cd21d6114a019c64f0529004e00a8169006a007c019816b01b6006c6c2812501ba1b9403b85ef006e1e8c50d854d008a004c2bf804f010e00fa027c037002a05a4092801b0dca01dc2f7857f002613741fd404b802a05a401a801f006605ac06d801b1b0a049406e86e500ee17bc01b87a3143615342aa8045000a0afc16f82790b0e0f3402c90eb08b6013c0044045806a007c00a803301b6361406486e51cb602bc116882d00d100de00a8169006a007c019816b01b6006c6c2807701ba049413b89f302061d2a009c01502d200d4019899500fa00dc50d8d850c3a004a01bc01500363e7c002811322ce005400d899500fe05a40b580dd033e00d409284071f3e317437280770bde004c79a84530ef215540808015003605a40928995080a01bc0ae84dd006e040c14d81848027006c00a86e518ba3e7c0098995080e01640b48125006a05ac06e867d000a044c22d8067088600dc3ac88f91232251c49d402590a21b3200ac0150096094480b8233000a3c2c04485eb0aa202040288e9b03461efc66180df004a0112040c005002a020480b8f0b014a40dc04e83571615029605c801b00b2028a04ec005017240dc2e18082811315ac00a4081802a405c00a804b04a202e40408089007e097c1d34089802a012c12880b903620f4c36582948103006c282804b01b23edc0828a7d001202246dc404b8ae60052010c14318f50056010800500960054040819902c20e1481b900505b2333c47a8f29012902061c08015817200540318a3b0b8628e2025c021002a020405c804b0b8601561c088aa80970e0445340218172008400a804b0702223c2e1888c8097229c2e188aa8043005402580550012006c02c88c907a63a8c0108db080ab006c02c80b901f9012e00d8059002a012c06c809d118201540528d1b057a3492052c0150036016402580d9013a230402a80a5198e0af466840a58036012c04e88c1002a01640b7831480ab332402a8d1c813b005400d80590096036400480891b760b0c6d440898036016416a80891b6501560b78c908097006c02c872f009600241618bea8097006c02c872f002a250c02a8bea802b00540258063840a3b2c00d404b802a006c0258059017200140cc8063013a40dc4da409d983e173c5844063a06e020a00ac0150036012c02c80b909ba018c23c808d033222ac2e08225035622a2046c3810103027c44340638516006a00ac04b0036001405c8059009e006c26e871f0029013e027848100c6227c1c0843680c712040318081206e291a040c381206e0662031c9b70702274a027c083009e28ec21b8a6714b1013e1c08199206e22aa025c0b90096125c00480f9056e2b3c1c08a4c8097023402780632086013c046804b00c702e4002808104be021407e82fd00c612f413084c3052d02068ab8e4f010207d2046c0b901560adc106814d1a4a0b541658d1d173a40a4328408793fe1f1c24e404f8a0a006a025c0b91fa2001407e882f00961f2c05080c0809702b48aa80a4808f072400d40418036016424b82e1001100be04683810095008604482c31b75006e0208dc7005e12dc02785e70bca038c00d80090176) (ReplayFast.packedGroup 5 0x1400a855905560a8c00784110036001c000833f0051000600c8015001e104400384c7001a17b42f4801f000203742c289f28003004c0028019002a003c20884c7099e006c09781ff027e00044cb8f290ea213ac00b802b0ac63762007c019099e131c257800509620a8c1558559001a005401e80b90292326c26b846d01c203fc0078206801b0064263813f1e5212bc25885e9099e004c0028015007a007c05c840f001a001c03e82710b120a8c04585b70445005605c80152052009c0538024804f00540d08007003232b425c80530fce03345fc4025803208c200ac025004e004c00c8d15003e02e400a82e101d600646f88ded05662fa200ac015003e00640c080eb0131009e01280b90032028402f40258026009480b80191a2a005400f80b91452125c0428fd1197a199c26381470bda2a4c180837503020042012c01905f204ca00ac0b9003203f400a8228804302e400980210b8e170c53680251e16298a012c0210026171c2e18a6d004e00947f6837f1455009e01080130b8602cc0138977047200b452c805914ad00b601080130b8602cc4bb82391382223a013c0130042170c05c802d14c6056c013402d8042004c2e180b90b8e3c2c53640278042004c2e180b90b8e29b444780d7019600641578de6804b00842e18013017228ea011c0131101008601085c3000a02e41a1808280430e0401085c70b8602e457a89891fda2a02010d0b50b860e0401083810b86171c05c816d15e9008605c8aea800f0a0c003401f816e001a00dc289000d00660138006802b08348148e2b00f5002600489d28027035400340098902277a003c007002609cc1a88013000e09cc004829309de005405c8013000a033c0b28e5b202e46dc4c683c700b90056009806506a2457c37a4009800e002400a80130036016420286df04e63fec60491628013001c05c80130686006c002801f202e0164203820d01220024010802300320a840238137013d008e5c28287055100860028155041a009200fc007002b004c00281a1202e0172003c01f0062001c0108955055207640308007003e005401082a9002600c44aa802d00ca0d0c0028033004605d402880790c3e192c3628bc3036900ce009803100660a041a840338042005400380390036101c004801f05520e2c06140218062004c1528020805b005400f8007003600d40168021080e2dfc0044021846600540098065003e00c405c801b00b2001c0028021153632940198a990ae100ce00281cd171606240288e9b03462acc0ce4021800a055404890bd004100b600a8013003e006c02c80070ac209e4143917f005a004c0328005194a)) (q (ReplayFast.packedGroup 4 0x2122002c5c10006001c4f787270042238a000c003000e22ac0008727001d00060038005000601440118001033243d476d884b04663d541c281388007001c0028051001a2294001885d04723b6c0114003800e00340058003000a0144011800903463fc40248e9a80130024003800d0016000c36e804d001f1704454400d800e004c0088001001e000c005800509da02b4004804d002a073c0e888c91532003405a8458802b00040568121105e065c0f8808f018d003e0048007000a014400781a3002a0e040098093017d00561c0801310b5003e0288e9b00260e04049400b8002001c00580130119002e0008199114a279c44f4009800e0154009888e8007001c0028009002600040018051027605540058ff11115002e001813b21f6083438c8ff10ac622041008c848013001c425838100262122003c0050012001c000813716460662004c00700260004275812f005e002c041800f1fde0e0458485c108f200242a28594801f27dc4da400d8002098c2f680950389001e0028001000e3f8c0cc40078002001c00983811fc626e2003cb230002066427290da8007000c000c013003234540028015007a02e426384cf0bda04bc0068001003a01f424a805700b6052c0a48c9b0d862a4c171829106ea380c03540018032131c25784b1099e) (ReplayFast.packedGroup 1 0xb90026001c00180010702223a001c0010006001c00280130702216c42a80110eea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28399 : (runProg 6 (evenMask 217) (s28399,get4 s28399 0) p28399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h31 h43 h46 h48 h54 h58 h61 h63 h64 h76 h84 h96 h98 h107 h112 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u47 := (R u63 (R u48 (R u43 Z2407 43) 48) 63)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u55 := (R (R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64) u191 191)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u23 := (R u55 (R u31 (R u7 Z1149 7) 31) 55)
  have u119 := (R u55 Z2825 55)
  have good : Claims4 f s28399 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4567,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u48 Z774 48),Z5380,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1849,(R Z6893 u98 98),Z1849,Z1849⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z189 u76 76),(R (R Z4800 u76 76) u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1002 84),(R Z5518 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u48 Z2044 48),Z7078,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3550⟩,⟨⟨(R u71 Z365 71),Z4948,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1221 84),Z5661,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2282,Z7383,Z2282,Z2282⟩,Z4060⟩,⟨⟨Z564,(R Z5236 u96 96),Z564,Z564⟩,⟨(R u63 (R u31 Z1560 31) 63),Z6719,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2659,Z7636,Z2659,Z2659⟩,Z4359⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z5420,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1898,Z6926,Z1898,Z1898⟩,Z3352⟩,⟨⟨Z287,(R (R Z4828 u76 76) u96 96),Z287,Z287⟩,⟨(R Z1047 u23 23),Z5560,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2083,(R Z7164 u47 47),Z2083,Z2083⟩,Z3668⟩,⟨⟨(R u65 Z422 65),Z4977,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),Z5700,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7449 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z4107⟩,⟨⟨Z638,Z5273,Z638,Z638⟩,⟨(R u65 Z1704 65),Z6786,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2683,(R Z7724 u47 47),Z2683,Z2683⟩,Z4407⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4714,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z888 u20 20),Z5448,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1925,Z6976,Z1925,Z1925⟩,Z3412⟩,⟨⟨(R u7 Z315 7),(R Z4855 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,(R Z5593 u96 96),Z1076,Z1076⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7224 u47 47),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3854⟩,⟨⟨Z464,Z5015,Z464,Z464⟩,⟨(R (R Z1340 u94 94) u122 122),Z5766,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R Z7491 u28 28),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,Z4243⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5323,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u43 Z1779 43),Z6822,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u63 (R u55 Z2827 55) 63),(R Z7759 u28 28),(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩,(R Z4446 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4773 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z915,Z5486,Z915,Z915⟩,⟨(R u7 Z1984 7),Z7041,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3472⟩,⟨⟨(R u71 Z333 71),(R Z4892 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5628 u96 96),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u43 Z2244 43),(R Z7288 u116 116),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z4004 u76 76)⟩,⟨⟨(R u43 Z503 43),Z5054,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u84 Z1429 84),Z5830,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2560,Z7581,Z2560,Z2560⟩,Z4294⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5350 u96 96),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1823,(R Z6866 u47 47),Z1823,Z1823⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z7823,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩,Z4473⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4581,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z805 u76 76) u96 96),Z5394,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R (R Z1865 u98 98) u116 116),Z6897,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4805 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1010 84),Z5527,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2057,(R Z7097 u28 28),Z2057,Z2057⟩,Z3632⟩,⟨⟨(R u71 Z369 71),(R Z4953 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,Z5668,Z1235,Z1235⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7401 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,(R Z4071 u96 96)⟩,⟨⟨Z599,(R Z5244 u96 96),Z599,Z599⟩,⟨(R u31 (R Z1574 u23 23) 31),Z6732,(R u31 (R Z1574 u23 23) 31),(R u31 (R Z1574 u23 23) 31)⟩,⟨(R Z2663 u116 116),(R (R Z7649 u28 28) u47 47),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4371 u96 96)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4687,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z5426,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1903,Z6934,Z1903,Z1903⟩,Z3359⟩,⟨⟨Z291,(R (R Z4834 u76 76) u96 96),Z291,Z291⟩,⟨Z1053,Z5564,Z1053,Z1053⟩,⟨(R u57 (R u43 Z2097 43) 57),Z7189,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,Z3691⟩,⟨⟨(R u65 Z430 65),(R Z4985 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5711,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2347 u125 125),(R Z7462 u98 98),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z4115⟩,⟨⟨Z647,Z5290,Z647,Z647⟩,⟨Z1724,Z6794,Z1724,Z1724⟩,⟨(R Z2691 u20 20),(R (R Z7741 u28 28) u98 98),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z4414⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4736 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z895,Z5459,Z895,Z895⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z6993 u28 28) u98 98),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z3420⟩,⟨⟨(R u71 Z320 71),(R Z4862 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R Z5598 u96 96),Z1088,Z1088⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7250 u28 28),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R Z3976 u76 76)⟩,⟨⟨Z483,Z5019,Z483,Z483⟩,⟨Z1375,Z5777,Z1375,Z1375⟩,⟨(R u57 Z2516 57),(R Z7512 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z4256⟩,⟨⟨Z689,Z5332,Z689,Z689⟩,⟨Z1797,(R Z6841 u28 28),Z1797,Z1797⟩,⟨(R u63 (R u55 Z2839 55) 63),(R (R Z7764 u28 28) u116 116),(R u63 (R u55 Z2839 55) 63),(R u63 (R u55 Z2839 55) 63)⟩,(R Z4451 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4780 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z943 u23 23),Z5500,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u55 (R u7 Z1996 7) 55),(R Z7050 u47 47),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,Z3500⟩,⟨⟨(R u7 Z337 7),(R Z4898 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z5639 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u48 (R u43 Z2248 43) 48),Z7301,(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,(R Z4020 u76 76)⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5206,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u31 Z1459 31),Z5853,(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7592 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4303⟩,⟨⟨(R u71 Z742 71),Z5359,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1827,(R Z6875 u47 47),Z1827,Z1827⟩,⟨(R u121 Z2961 121),(R (R Z7830 u47 47) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4628,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),Z5405,(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1870 u98 98) u116 116),Z6905,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,Z3318⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4811 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5532,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2069,(R Z7130 u28 28),Z2069,Z2069⟩,Z3641⟩,⟨⟨(R u1 Z389 1),Z4960,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),Z5683,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2313,Z7419,Z2313,Z2313⟩,Z4082⟩,⟨⟨Z621,Z5252,Z621,Z621⟩,⟨(R u1 Z1663 1),Z6753,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,(R Z7683 u116 116),Z2668,Z2668⟩,Z4380⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4700,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,(R Z5432 u96 96),Z859,Z859⟩,⟨Z1911,Z6942,Z1911,Z1911⟩,Z3376⟩,⟨⟨Z295,(R Z4839 u76 76),Z295,Z295⟩,⟨Z1060,Z5575,Z1060,Z1060⟩,⟨(R u121 Z2119 121),(R Z7199 u47 47),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3794⟩,⟨⟨Z446,(R Z4989 u96 96),Z446,Z446⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5730,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7470,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,(R Z4203 u96 96)⟩,⟨⟨Z652,Z5310,Z652,Z652⟩,⟨Z1731,(R Z6803 u47 47),Z1731,Z1731⟩,⟨(R u55 Z2735 55),(R (R (R Z7745 u28 28) u47 47) u98 98),(R u55 Z2735 55),(R u55 Z2735 55)⟩,(R Z4424 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4745 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z903 84),Z5465,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1954,(R (R Z6998 u28 28) u47 47),Z1954,Z1954⟩,Z3428⟩,⟨⟨(R u71 Z325 71),(R Z4866 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5606 u96 96),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u43 Z2191 43),(R (R Z7255 u28 28) u116 116),(R u43 Z2191 43),(R u43 Z2191 43)⟩,(R Z3990 u76 76)⟩,⟨⟨(R Z487 u76 76),Z5034,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1388 u95 95),Z5783,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u121 Z2541 121),(R (R Z7528 u28 28) u47 47),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4264 u96 96)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5340 u96 96),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1815 u107 107),(R (R Z6846 u28 28) u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u55 Z2885 55),(R (R Z7801 u98 98) u116 116),(R u55 Z2885 55),(R u55 Z2885 55)⟩,(R Z4456 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4786 u76 76) u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z950 84),Z5506,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2016 71),Z7061,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3517⟩,⟨⟨(R u7 Z341 7),Z4935,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1202,(R Z5644 u96 96),Z1202,Z1202⟩,⟨(R u48 Z2253 48),Z7325,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z4036 u76 76)⟩,⟨⟨Z548,Z5211,Z548,Z548⟩,⟨Z1490,Z5858,Z1490,Z1490⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z7612,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z4316⟩,⟨⟨Z758,Z5369,Z758,Z758⟩,⟨Z1831,Z6884,Z1831,Z1831⟩,⟨(R u121 Z3046 121),(R (R Z7846 u47 47) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4639,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z819 1),Z5412,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1893,Z6917,Z1893,Z1893⟩,Z3326⟩,⟨⟨Z267,(R Z4823 u76 76),Z267,Z267⟩,⟨Z1023,Z5545,Z1023,Z1023⟩,⟨(R Z2078 u112 112),(R (R Z7135 u28 28) u116 116),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3649⟩,⟨⟨(R Z410 u137 137),Z4968,(R Z410 u137 137),(R Z410 u137 137)⟩,⟨(R u121 Z1265 121),Z5695,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7440,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z4098⟩,⟨⟨Z631,Z5263,Z631,Z631⟩,⟨(R u65 Z1698 65),(R Z6762 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2674,(R (R Z7694 u28 28) u47 47),Z2674,Z2674⟩,Z4399⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4704,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z882,(R Z5438 u96 96),Z882,Z882⟩,⟨Z1921,(R Z6961 u28 28),Z1921,Z1921⟩,Z3385⟩,⟨⟨(R u7 Z302 7),(R Z4846 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1072,Z5582,Z1072,Z1072⟩,⟨Z2145,(R Z7205 u28 28),Z2145,Z2145⟩,Z3818⟩,⟨⟨Z457,Z5000,Z457,Z457⟩,⟨Z1328,Z5748,Z1328,Z1328⟩,⟨(R (R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64) u176 176),(R Z7480 u47 47),(R (R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64) u176 176),(R (R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64) u176 176)⟩,Z4212⟩,⟨⟨Z663,Z5317,Z663,Z663⟩,⟨Z1736,(R Z6815 u47 47),Z1736,Z1736⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R Z7751 u28 28) u47 47),(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,(R Z4432 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4749 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,Z5470,Z907,Z907⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z7024 u47 47),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,Z3446⟩,⟨⟨(R u71 Z329 71),(R Z4880 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,(R Z5613 u96 96),Z1114,Z1114⟩,⟨(R (R (R (R u43 Z2212 43) u47 47) u59 59) u171 171),(R Z7276 u116 116),(R (R (R (R u43 Z2212 43) u47 47) u59 59) u171 171),(R (R (R (R u43 Z2212 43) u47 47) u59 59) u171 171)⟩,(R (R Z3998 u76 76) u96 96)⟩,⟨⟨Z491,Z5047,Z491,Z491⟩,⟨(R Z1392 u95 95),Z5825,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u121 Z2548 121),(R Z7561 u47 47),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4276⟩,⟨⟨(R u7 Z710 7),(R Z5346 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1819,(R (R Z6860 u47 47) u98 98),Z1819,Z1819⟩,⟨(R (R (R Z2927 u116 116) u118 118) u119 119),(R (R Z7812 u47 47) u98 98),(R (R (R Z2927 u116 116) u118 118) u119 119),(R (R (R Z2927 u116 116) u118 118) u119 119)⟩,(R Z4462 u96 96)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4795 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z997 84),(R Z5513 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2030,Z7070,Z2030,Z2030⟩,Z3524⟩,⟨⟨(R u71 Z361 71),Z4941,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1209 84),(R Z5650 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2258,(R Z7358 u28 28),Z2258,Z2258⟩,(R Z4044 u76 76)⟩,⟨⟨Z555,Z5220,Z555,Z555⟩,⟨(R (R Z1498 u94 94) u125 125),Z5869,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u55 Z2620 55),(R Z7627 u47 47),(R u55 Z2620 55),(R u55 Z2620 55)⟩,Z4332⟩,⟨⟨Z770,Z5376,Z770,Z770⟩,⟨Z1835,Z6888,Z1835,Z1835⟩,Z3071,Z4545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4570,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u48 Z776 48),Z5391,(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1851,Z6894,Z1851,Z1851⟩,(R u128 Z3103 128)⟩,⟨⟨Z194,(R Z4801 u76 76),Z194,Z194⟩,⟨(R u84 Z1004 84),(R Z5519 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u48 Z2045 48),(R Z7079 u47 47),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3551⟩,⟨⟨(R u71 Z366 71),Z4949,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1224,Z5664,Z1224,Z1224⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z7389 u47 47),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z4064⟩,⟨⟨(R (R Z570 u28 28) u140 140),(R Z5237 u96 96),(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,⟨(R u63 (R u31 Z1563 31) 63),Z6720,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R (R Z2660 u116 116) u119 119),Z7639,(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4676,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z5421,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1899,Z6928,Z1899,Z1899⟩,Z3353⟩,⟨⟨Z288,(R (R Z4830 u76 76) u96 96),Z288,Z288⟩,⟨(R Z1049 u23 23),Z5561,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7167 u47 47),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3670⟩,⟨⟨(R u65 Z424 65),(R Z4979 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z5702,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7450 u28 28) u47 47),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z4108⟩,⟨⟨Z641,Z5275,Z641,Z641⟩,⟨(R Z1706 u98 98),Z6789,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R Z2688 u20 20),(R Z7727 u47 47),(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z4408⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4715,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),Z5451,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1928,Z6978,Z1928,Z1928⟩,Z3413⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4856 u76 76),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1077,(R Z5594 u96 96),Z1077,Z1077⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7227,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3866⟩,⟨⟨Z472,Z5016,Z472,Z472⟩,⟨Z1341,Z5774,Z1341,Z1341⟩,⟨Z2507,(R Z7502 u28 28),Z2507,Z2507⟩,Z4244⟩,⟨⟨Z679,Z5324,Z679,Z679⟩,⟨(R u43 Z1782 43),(R Z6826 u47 47),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u63 (R u55 Z2830 55) 63),(R (R Z7760 u28 28) u47 47),(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩,(R Z4447 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4774 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z938 u20 20) u23 23),Z5496,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u55 (R u7 Z1987 7) 55),(R Z7043 u28 28),(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,Z3488⟩,⟨⟨Z334,(R Z4894 u76 76),Z334,Z334⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5629 u96 96),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u43 Z2245 43),Z7295,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z4008 u76 76)⟩,⟨⟨Z514,(R Z5195 u96 96),Z514,Z514⟩,⟨(R u84 Z1435 84),Z5832,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2576,(R (R Z7589 u28 28) u98 98),Z2576,Z2576⟩,Z4296⟩,⟨⟨(R u71 Z733 71),Z5353,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1824,(R Z6867 u116 116),Z1824,Z1824⟩,⟨(R u121 Z2955 121),(R Z7825 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4582,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z806 u76 76) u112 112),Z5395,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R Z1866 u98 98),(R Z6898 u47 47),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4807 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1013 84),Z5528,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2059,(R Z7108 u28 28),Z2059,Z2059⟩,Z3633⟩,⟨⟨(R u71 Z370 71),Z4954,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),Z5669,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z7407,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,(R Z4072 u96 96)⟩,⟨⟨Z609,(R Z5245 u96 96),Z609,Z609⟩,⟨(R u31 Z1614 31),(R Z6738 u28 28),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R (R Z2664 u116 116) u119 119),Z7667,(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩,(R Z4372 u96 96)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4695,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),Z5428,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1905,(R Z6936 u28 28),Z1905,Z1905⟩,Z3372⟩,⟨⟨Z292,(R (R Z4835 u76 76) u96 96),Z292,Z292⟩,⟨Z1054,Z5572,Z1054,Z1054⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z7192 u28 28),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,Z3696⟩,⟨⟨(R u65 Z431 65),(R Z4986 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1282,Z5712,Z1282,Z1282⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z7464 u98 98),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z4116⟩,⟨⟨Z649,Z5301,Z649,Z649⟩,⟨Z1726,Z6795,Z1726,Z1726⟩,⟨(R Z2692 u20 20),(R (R Z7742 u28 28) u98 98),(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z4415⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4738 u76 76) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z897,Z5460,Z897,Z897⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6995 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z3422⟩,⟨⟨(R u71 Z321 71),(R Z4863 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5603 u96 96),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z7252 u28 28),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,(R Z3984 u76 76)⟩,⟨⟨Z484,Z5030,Z484,Z484⟩,⟨Z1376,Z5779,Z1376,Z1376⟩,⟨(R u57 Z2518 57),Z7518,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4260⟩,⟨⟨(R Z700 u110 110),Z5334,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1803,(R Z6843 u28 28),Z1803,Z1803⟩,⟨(R u55 (R Z2848 u23 23) 55),(R (R (R Z7766 u28 28) u47 47) u116 116),(R u55 (R Z2848 u23 23) 55),(R u55 (R Z2848 u23 23) 55)⟩,(R Z4452 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4782 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z945 84),Z5501,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2007 71),Z7053,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3501⟩,⟨⟨(R u7 Z338 7),(R Z4899 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R Z5640 u96 96),Z1182,Z1182⟩,⟨(R u48 (R u43 Z2249 43) 48),Z7303,(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,(R Z4028 u76 76)⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5208,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u31 Z1461 31),Z5854,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R Z7593 u28 28),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122)⟩,Z4306⟩,⟨⟨(R u71 Z746 71),Z5361,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1828,(R Z6876 u116 116),Z1828,Z1828⟩,⟨(R u121 Z2962 121),(R Z7837 u47 47),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4631,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z5406,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1871,Z6906,Z1871,Z1871⟩,Z3319⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4813 u76 76) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5539,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2072,(R Z7132 u28 28),Z2072,Z2072⟩,Z3642⟩,⟨⟨(R u1 Z392 1),Z4962,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z5685,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R Z7420 u47 47),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173)⟩,Z4084⟩,⟨⟨Z625,Z5256,Z625,Z625⟩,⟨(R u1 Z1666 1),(R Z6754 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2669,(R (R Z7689 u28 28) u98 98),Z2669,Z2669⟩,Z4384⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4701,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,(R Z5433 u96 96),Z864,Z864⟩,⟨Z1914,(R Z6943 u47 47),Z1914,Z1914⟩,Z3380⟩,⟨⟨Z296,(R Z4841 u76 76),Z296,Z296⟩,⟨Z1064,Z5577,Z1064,Z1064⟩,⟨(R u121 Z2126 121),(R Z7200 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3795⟩,⟨⟨Z452,Z4992,Z452,Z452⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5741,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7471 u47 47),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,(R Z4204 u96 96)⟩,⟨⟨Z653,Z5313,Z653,Z653⟩,⟨Z1732,Z6806,Z1732,Z1732⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z7746 u28 28) u98 98) u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4427 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4746 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z904 84),Z5467,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R Z6999 u28 28) u116 116),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,Z3441⟩,⟨⟨(R u71 Z326 71),(R Z4877 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1103,(R Z5609 u96 96),Z1103,Z1103⟩,⟨(R u43 Z2198 43),(R (R Z7270 u98 98) u116 116),(R u43 Z2198 43),(R u43 Z2198 43)⟩,(R Z3992 u76 76)⟩,⟨⟨(R Z488 u76 76),Z5043,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1389 u95 95),Z5784,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u121 Z2542 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4266⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5341 u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1816 u107 107),(R Z6856 u98 98),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u55 Z2888 55),(R Z7808 u98 98),(R u55 Z2888 55),(R u55 Z2888 55)⟩,(R Z4459 u96 96)⟩⟩,⟨⟨⟨Z163,(R Z4787 u76 76),Z163,Z163⟩,⟨(R u84 Z952 84),(R Z5509 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2018 71),Z7062,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3519⟩,⟨⟨(R u7 Z342 7),Z4937,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5645 u96 96),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u48 Z2254 48),Z7338,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z4039 u76 76)⟩,⟨⟨Z550,Z5212,Z550,Z550⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5860,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),Z7613,(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122)⟩,(R Z4320 u96 96)⟩,⟨⟨Z761,Z5370,Z761,Z761⟩,⟨Z1832,Z6885,Z1832,Z1832⟩,⟨(R u121 Z3048 121),(R (R Z7849 u47 47) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z821 1),Z5413,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1894,Z6920,Z1894,Z1894⟩,Z3327⟩,⟨⟨Z268,(R Z4824 u76 76),Z268,Z268⟩,⟨Z1032,Z5547,Z1032,Z1032⟩,⟨(R Z2080 u112 112),(R Z7147 u98 98),(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3651⟩,⟨⟨(R u65 Z415 65),Z4971,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),Z5696,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2334,(R (R Z7445 u28 28) u98 98),Z2334,Z2334⟩,Z4100⟩,⟨⟨Z632,Z5265,Z632,Z632⟩,⟨(R u65 Z1700 65),(R Z6776 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2677,(R (R Z7695 u28 28) u116 116),Z2677,Z2677⟩,Z4400⟩⟩,⟨⟨⟨Z35,Z4711,Z35,Z35⟩,⟨Z883,(R Z5440 u96 96),Z883,Z883⟩,⟨Z1922,Z6964,Z1922,Z1922⟩,Z3386⟩,⟨⟨(R u7 Z304 7),(R Z4847 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1073,Z5584,Z1073,Z1073⟩,⟨Z2151,Z7211,Z2151,Z2151⟩,Z3823⟩,⟨⟨Z459,Z5002,Z459,Z459⟩,⟨(R (R Z1336 u94 94) u122 122),Z5750,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64) u176 176),(R Z7483 u47 47),(R (R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64) u176 176),(R (R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64) u176 176)⟩,Z4224⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5319,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1738,(R Z6816 u116 116),Z1738,Z1738⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R Z7752 u28 28) u116 116),(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,(R Z4437 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4769 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z908,Z5471,Z908,Z908⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z7028 u47 47),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,Z3469⟩,⟨⟨(R u71 Z330 71),(R Z4881 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5614 u96 96),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R (R (R u43 Z2215 43) u47 47) u59 59) u171 171),Z7278,(R (R (R (R u43 Z2215 43) u47 47) u59 59) u171 171),(R (R (R (R u43 Z2215 43) u47 47) u59 59) u171 171)⟩,(R (R Z3999 u76 76) u96 96)⟩,⟨⟨(R Z492 u76 76),Z5049,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1393 u95 95),Z5826,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u121 Z2550 121),(R Z7568 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4284⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5347 u96 96),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1820,(R (R Z6861 u98 98) u116 116),Z1820,Z1820⟩,⟨(R u57 Z2945 57),(R (R Z7813 u98 98) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4463 u96 96)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4796 u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z998 84),(R Z5515 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u48 Z2032 48),(R Z7072 u28 28),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3545⟩,⟨⟨(R u71 Z362 71),Z4944,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1212,Z5653,Z1212,Z1212⟩,⟨(R u48 Z2259 48),(R (R Z7359 u28 28) u47 47),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z4055⟩,⟨⟨Z557,(R Z5222 u96 96),Z557,Z557⟩,⟨(R (R Z1499 u95 95) u125 125),Z6713,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2623,(R Z7628 u116 116),Z2623,Z2623⟩,Z4339⟩,⟨⟨(R u48 Z771 48),Z5377,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1836,Z6889,Z1836,Z1836⟩,(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),Z4546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4574,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u48 Z777 48),Z5392,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1853,Z6895,Z1853,Z1853⟩,(R u128 Z3104 128)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4802 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1007 84),Z5521,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u48 Z2047 48),(R Z7080 u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3611⟩,⟨⟨(R u71 Z367 71),Z4950,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1227 84),Z5666,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z7390 u116 116),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z4067⟩,⟨⟨(R (R Z571 u28 28) u140 140),(R Z5239 u96 96),(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z6727,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R (R Z2661 u116 116) u119 119),(R Z7645 u28 28),(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,Z4363⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4680,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z847 65),Z5423,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1900,(R Z6929 u47 47),Z1900,Z1900⟩,Z3355⟩,⟨⟨Z289,(R (R Z4832 u76 76) u96 96),Z289,Z289⟩,⟨Z1050,Z5562,Z1050,Z1050⟩,⟨(R u57 Z2089 57),Z7173,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3689⟩,⟨⟨(R u65 Z427 65),(R Z4981 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z5703,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7451 u28 28) u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z4111⟩,⟨⟨Z644,Z5287,Z644,Z644⟩,⟨Z1718,(R Z6790 u47 47),Z1718,Z1718⟩,⟨(R Z2689 u20 20),(R Z7728 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z4411⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4716,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z892 84),Z5452,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1931,(R Z6982 u28 28),Z1931,Z1931⟩,Z3415⟩,⟨⟨(R u71 Z318 71),(R Z4857 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1079,(R Z5595 u96 96),Z1079,Z1079⟩,⟨Z2166,Z7244,Z2166,Z2166⟩,Z3868⟩,⟨⟨Z473,Z5017,Z473,Z473⟩,⟨(R u31 Z1358 31),Z5775,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u57 Z2509 57),Z7505,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4247⟩,⟨⟨Z680,Z5325,Z680,Z680⟩,⟨Z1788,Z6835,Z1788,Z1788⟩,⟨(R u63 (R u55 Z2833 55) 63),(R (R Z7761 u28 28) u116 116),(R u63 (R u55 Z2833 55) 63),(R u63 (R u55 Z2833 55) 63)⟩,(R Z4448 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4776 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z940 u20 20) u23 23),Z5497,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u7 Z1990 7),Z7048,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3491⟩,⟨⟨(R u7 Z335 7),(R Z4895 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R Z5630 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2246 43),(R Z7297 u28 28),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z4010 u76 76)⟩,⟨⟨Z531,Z5198,Z531,Z531⟩,⟨(R (R Z1443 u76 76) u96 96),Z5833,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7590 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4298⟩,⟨⟨(R u71 Z736 71),Z5355,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1825,(R Z6871 u47 47),Z1825,Z1825⟩,⟨(R u121 Z2956 121),(R Z7827 u47 47),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4584,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z807 u76 76) u96 96) u112 112),Z5403,(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z6899 u116 116),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4808 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1017 84),Z5529,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2062,Z7113,Z2062,Z2062⟩,Z3635⟩,⟨⟨Z386,Z4956,Z386,Z386⟩,⟨(R u57 Z1242 57),Z5670,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7408 u47 47),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z4079⟩,⟨⟨Z615,Z5247,Z615,Z615⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6744,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2665 u119 119),Z7668,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4696,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z5429,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1908,Z6939,Z1908,Z1908⟩,Z3373⟩,⟨⟨Z293,(R (R Z4836 u76 76) u96 96),Z293,Z293⟩,⟨Z1056,Z5573,Z1056,Z1056⟩,⟨(R u121 Z2115 121),Z7195,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3756⟩,⟨⟨Z436,(R Z4987 u96 96),Z436,Z436⟩,⟨Z1288,Z5713,Z1288,Z1288⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R Z7465 u47 47) u98 98),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z4199⟩,⟨⟨Z650,Z5305,Z650,Z650⟩,⟨Z1729,(R Z6796 u28 28),Z1729,Z1729⟩,⟨Z2719,(R (R Z7743 u28 28) u98 98),Z2719,Z2719⟩,Z4416⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4739 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z901 84),Z5461,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6996 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3425⟩,⟨⟨(R u71 Z322 71),(R Z4864 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5604 u96 96),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z7253 u28 28),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,(R Z3986 u76 76)⟩,⟨⟨Z485,Z5032,Z485,Z485⟩,⟨Z1381,Z5780,Z1381,Z1381⟩,⟨(R u121 Z2535 121),(R Z7526 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4262 u96 96)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5336,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1813 u107 107),(R Z6844 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2878,(R Z7798 u98 98),Z2878,Z2878⟩,(R Z4454 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4784 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z947 84),Z5503,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2010 71),Z7056,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3505⟩,⟨⟨(R u7 Z339 7),(R Z4901 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1196,(R Z5641 u96 96),Z1196,Z1196⟩,⟨(R u43 Z2250 43),(R Z7304 u47 47),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z4030 u76 76)⟩,⟨⟨(R Z545 u107 107),(R Z5209 u96 96),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1464,Z5855,Z1464,Z1464⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z7594 u28 28) u47 47),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z4307⟩,⟨⟨(R u71 Z749 71),Z5363,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1829,(R Z6878 u47 47),Z1829,Z1829⟩,⟨(R u121 Z2963 121),(R Z7843 u47 47),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4635,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),Z5408,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1877,Z6912,Z1877,Z1877⟩,Z3321⟩,⟨⟨Z247,(R Z4814 u76 76),Z247,Z247⟩,⟨(R (R u84 Z1021 84) u116 116),Z5540,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2075,(R Z7133 u28 28),Z2075,Z2075⟩,Z3644⟩,⟨⟨(R u1 Z398 1),Z4964,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),Z5693,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),Z7428,(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173)⟩,Z4091⟩,⟨⟨Z628,Z5258,Z628,Z628⟩,⟨(R u1 Z1672 1),Z6760,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2671,(R Z7692 u28 28),Z2671,Z2671⟩,Z4391⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4702,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z871,(R Z5435 u96 96),Z871,Z871⟩,⟨Z1919,(R Z6949 u28 28),Z1919,Z1919⟩,Z3382⟩,⟨⟨Z297,(R Z4844 u76 76),Z297,Z297⟩,⟨Z1067,Z5578,Z1067,Z1067⟩,⟨(R u121 Z2128 121),Z7203,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3799⟩,⟨⟨Z453,Z4996,Z453,Z453⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5744,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7472 u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z4210⟩,⟨⟨Z654,(R Z5314 u96 96),Z654,Z654⟩,⟨Z1734,(R Z6808 u28 28),Z1734,Z1734⟩,⟨Z2764,(R Z7749 u28 28),Z2764,Z2764⟩,(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4747 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z905 84),Z5468,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z7012 u98 98),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,Z3443⟩,⟨⟨(R u71 Z327 71),(R Z4878 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1105,(R Z5611 u96 96),Z1105,Z1105⟩,⟨(R u43 Z2204 43),Z7273,(R u43 Z2204 43),(R u43 Z2204 43)⟩,(R Z3995 u76 76)⟩,⟨⟨(R Z489 u76 76),Z5044,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1390 u95 95),Z5786,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u121 Z2544 121),(R Z7542 u98 98),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4272⟩,⟨⟨Z705,(R Z5342 u96 96),Z705,Z705⟩,⟨(R Z1817 u107 107),(R Z6858 u98 98),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2897,(R (R Z7809 u47 47) u98 98),Z2897,Z2897⟩,(R Z4460 u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4793 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z958,(R Z5510 u96 96),Z958,Z958⟩,⟨(R u71 Z2021 71),Z7064,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3521⟩,⟨⟨(R u7 Z343 7),(R Z4939 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z5647 u96 96),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u48 Z2255 48),Z7348,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z4042 u76 76)⟩,⟨⟨Z551,Z5214,Z551,Z551⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5864,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2613,(R Z7615 u47 47),Z2613,Z2613⟩,Z4322⟩,⟨⟨(R u48 Z762 48),Z5371,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1833,Z6886,Z1833,Z1833⟩,(R u121 Z3059 121),Z4543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4642,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),Z5415,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,(R Z6922 u28 28),Z1895,Z1895⟩,Z3328⟩,⟨⟨Z269,(R (R Z4826 u76 76) u96 96),Z269,Z269⟩,⟨(R Z1044 u23 23),Z5548,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z2081 u112 112),(R (R Z7149 u47 47) u98 98),(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3661⟩,⟨⟨(R u65 Z418 65),Z4973,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z5698,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2336,(R Z7446 u28 28),Z2336,Z2336⟩,Z4103⟩,⟨⟨Z635,Z5266,Z635,Z635⟩,⟨(R u65 Z1701 65),(R Z6783 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2678,(R Z7708 u98 98),Z2678,Z2678⟩,Z4403⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4712,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z884,(R Z5441 u96 96),Z884,Z884⟩,⟨Z1923,(R Z6972 u28 28),Z1923,Z1923⟩,Z3388⟩,⟨⟨(R u7 Z306 7),(R Z4849 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1074,(R Z5590 u96 96),Z1074,Z1074⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7212 u47 47),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3824⟩,⟨⟨Z461,Z5008,Z461,Z461⟩,⟨(R (R Z1337 u94 94) u122 122),Z5762,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64) u176 176),(R Z7484 u116 116),(R (R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64) u176 176),(R (R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64) u176 176)⟩,Z4235⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5321,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1765,Z6818,Z1765,Z1765⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7754 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4439 u96 96)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4771 u76 76) u96 96),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z909,Z5484,Z909,Z909⟩,⟨Z1977,Z7037,Z1977,Z1977⟩,Z3470⟩,⟨⟨(R u71 Z331 71),(R Z4889 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1125 u118 118),(R Z5615 u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2242,(R Z7284 u47 47),Z2242,Z2242⟩,(R (R Z4000 u76 76) u96 96)⟩,⟨⟨Z493,Z5051,Z493,Z493⟩,⟨(R u84 Z1422 84),Z5828,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2551 121),Z7571,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4290⟩,⟨⟨(R u7 Z716 7),(R Z5348 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1821,Z6864,Z1821,Z1821⟩,⟨(R u57 Z2946 57),Z7818,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4464 u96 96)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4797 u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z999 84),(R Z5516 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u48 Z2038 48),Z7075,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3546⟩,⟨⟨(R u71 Z363 71),Z4946,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1215 84),Z5655,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u48 Z2260 48),Z7378,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z4056⟩,⟨⟨Z559,Z5233,Z559,Z559⟩,⟨(R u31 Z1554 31),Z6716,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u55 Z2632 55),(R (R Z7630 u47 47) u116 116),(R u55 Z2632 55),(R u55 Z2632 55)⟩,Z4350⟩,⟨⟨Z772,Z5378,Z772,Z772⟩,⟨Z1837,Z6890,Z1837,Z1837⟩,(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),Z4557⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4579,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z779,Z5393,Z779,Z779⟩,⟨Z1862,Z6896,Z1862,Z1862⟩,(R u128 Z3116 128)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4803 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1008 84),Z5526,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2053,Z7090,Z2053,Z2053⟩,Z3613⟩,⟨⟨(R u71 Z368 71),Z4952,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1232 u96 96),Z5667,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z7393 u116 116),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z4068⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R Z5241 u96 96),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z6728 u47 47),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R (R Z2662 u116 116) u119 119),(R Z7648 u28 28),(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4683,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z5425,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,Z6932,Z1902,Z1902⟩,Z3357⟩,⟨⟨Z290,(R (R Z4833 u76 76) u96 96),Z290,Z290⟩,⟨Z1051,Z5563,Z1051,Z1051⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7183,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3690⟩,⟨⟨(R u65 Z428 65),(R Z4983 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z5705,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7461 u98 98),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z4114⟩,⟨⟨Z646,Z5288,Z646,Z646⟩,⟨Z1723,(R Z6791 u116 116),Z1723,Z1723⟩,⟨(R Z2690 u20 20),(R (R Z7730 u47 47) u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z4412⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4735 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z894 84),Z5454,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1937,Z6988,Z1937,Z1937⟩,Z3417⟩,⟨⟨(R u71 Z319 71),(R Z4860 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,(R Z5596 u96 96),Z1082,Z1082⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R Z7249 u28 28) u98 98),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,(R Z3974 u76 76)⟩,⟨⟨Z476,Z5018,Z476,Z476⟩,⟨Z1369,Z5776,Z1369,Z1369⟩,⟨(R u57 Z2512 57),Z7508,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4248⟩,⟨⟨Z683,(R Z5327 u96 96),Z683,Z683⟩,⟨Z1794,(R (R Z6840 u28 28) u98 98),Z1794,Z1794⟩,⟨(R u63 (R u55 Z2836 55) 63),(R (R Z7763 u28 28) u47 47),(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩,(R Z4450 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4778 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z942 u20 20) u23 23),Z5499,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u55 (R u7 Z1993 7) 55),Z7049,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,Z3498⟩,⟨⟨(R u7 Z336 7),(R Z4896 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R Z5638 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u48 (R u43 Z2247 43) 48),Z7300,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,(R Z4012 u76 76)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5204,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1447,Z5835,Z1447,Z1447⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7591 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4300⟩,⟨⟨(R u71 Z740 71),Z5357,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1826,Z6874,Z1826,Z1826⟩,⟨(R u121 Z2957 121),(R Z7828 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4627,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z808 u96 96) u112 112),Z5404,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R (R Z1868 u98 98) u116 116),Z6903,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,Z3317⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4810 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5530,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2068,(R (R Z7129 u28 28) u98 98),Z2068,Z2068⟩,Z3637⟩,⟨⟨Z387,Z4958,Z387,Z387⟩,⟨(R u57 Z1244 57),Z5681,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2295,(R Z7413 u28 28),Z2295,Z2295⟩,Z4080⟩,⟨⟨Z620,Z5248,Z620,Z620⟩,⟨Z1659,(R Z6745 u47 47),Z1659,Z1659⟩,⟨Z2667,(R Z7682 u47 47),Z2667,Z2667⟩,Z4379⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4699,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R Z5431 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1909,Z6940,Z1909,Z1909⟩,Z3375⟩,⟨⟨Z294,(R Z4838 u76 76),Z294,Z294⟩,⟨Z1058,Z5574,Z1058,Z1058⟩,⟨(R u121 Z2117 121),Z7198,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3793⟩,⟨⟨Z440,(R Z4988 u96 96),Z440,Z440⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5715,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R Z7466 u98 98) u116 116),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z4200⟩,⟨⟨Z651,Z5308,Z651,Z651⟩,⟨Z1730,Z6802,Z1730,Z1730⟩,⟨(R u55 Z2731 55),(R (R Z7744 u28 28) u98 98),(R u55 Z2731 55),(R u55 Z2731 55)⟩,(R Z4422 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4741 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z902 84),Z5462,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6997 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z3427⟩,⟨⟨(R u71 Z324 71),(R Z4865 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5605 u96 96),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R Z7254 u28 28) u47 47),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,(R Z3988 u76 76)⟩,⟨⟨Z486,Z5033,Z486,Z486⟩,⟨Z1387,Z5781,Z1387,Z1387⟩,⟨(R u121 Z2538 121),(R Z7527 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4263 u96 96)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5338,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1814,(R (R Z6845 u28 28) u47 47),Z1814,Z1814⟩,⟨(R u55 Z2884 55),(R Z7799 u98 98),(R u55 Z2884 55),(R u55 Z2884 55)⟩,(R Z4455 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4785 u76 76),Z141,Z141⟩,⟨(R u84 Z948 84),Z5504,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2012 71),(R Z7058 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3506⟩,⟨⟨(R u7 Z340 7),Z4933,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,(R Z5643 u96 96),Z1197,Z1197⟩,⟨(R u43 Z2252 43),(R Z7322 u28 28),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z4031 u76 76)⟩,⟨⟨Z547,Z5210,Z547,Z547⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5857,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2610 u98 98) u116 116) u122 122),(R (R Z7595 u28 28) u116 116),(R (R (R Z2610 u98 98) u116 116) u122 122),(R (R (R Z2610 u98 98) u116 116) u122 122)⟩,Z4308⟩,⟨⟨(R Z754 u95 95),Z5367,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1830,(R Z6879 u116 116),Z1830,Z1830⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7844 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4535⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4636,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),Z5410,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,Z6913,Z1879,Z1879⟩,Z3322⟩,⟨⟨Z265,(R Z4816 u76 76),Z265,Z265⟩,⟨(R (R u84 Z1022 84) u116 116),Z5543,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z2077 u112 112),(R (R Z7134 u28 28) u47 47),(R Z2077 u112 112),(R Z2077 u112 112)⟩,Z3645⟩,⟨⟨(R u1 Z401 1),(R Z4966 u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1254 57),Z5694,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R Z7434 u28 28),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173)⟩,Z4092⟩,⟨⟨Z629,Z5262,Z629,Z629⟩,⟨(R u1 Z1675 1),(R Z6761 u47 47),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2672,(R Z7693 u28 28),Z2672,Z2672⟩,Z4392⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4703,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,(R Z5437 u96 96),Z873,Z873⟩,⟨Z1920,Z6955,Z1920,Z1920⟩,Z3384⟩,⟨⟨Z298,(R Z4845 u76 76),Z298,Z298⟩,⟨Z1070,Z5579,Z1070,Z1070⟩,⟨Z2136,Z7204,Z2136,Z2136⟩,Z3800⟩,⟨⟨Z456,Z4998,Z456,Z456⟩,⟨Z1322,Z5745,Z1322,Z1322⟩,⟨(R u48 Z2472 48),(R Z7476 u47 47),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z4211⟩,⟨⟨Z657,Z5316,Z657,Z657⟩,⟨Z1735,Z6812,Z1735,Z1735⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z7750 u28 28),(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,(R Z4430 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4748 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z906 84),Z5469,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7017,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3445⟩,⟨⟨(R u71 Z328 71),(R Z4879 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,(R Z5612 u96 96),Z1108,Z1108⟩,⟨(R (R (R (R u43 Z2210 43) u47 47) u59 59) u171 171),(R Z7275 u47 47),(R (R (R (R u43 Z2210 43) u47 47) u59 59) u171 171),(R (R (R (R u43 Z2210 43) u47 47) u59 59) u171 171)⟩,(R Z3996 u76 76)⟩,⟨⟨(R Z490 u76 76),Z5045,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1391,Z5824,Z1391,Z1391⟩,⟨(R u121 Z2547 121),(R Z7558 u47 47),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4274⟩,⟨⟨(R u7 Z707 7),(R Z5344 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1818,(R Z6859 u98 98),Z1818,Z1818⟩,⟨(R u128 Z2924 128),(R (R Z7810 u98 98) u116 116),(R u128 Z2924 128),(R u128 Z2924 128)⟩,(R Z4461 u96 96)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4794 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z969,(R Z5511 u96 96),Z969,Z969⟩,⟨(R Z2024 u119 119),Z7069,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3522⟩,⟨⟨(R u7 Z344 7),Z4940,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1207 u20 20) u23 23),(R Z5648 u96 96),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2256,(R Z7357 u28 28),Z2256,Z2256⟩,(R Z4043 u76 76)⟩,⟨⟨Z553,Z5219,Z553,Z553⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5866,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u55 Z2619 55),(R Z7621 u116 116),(R u55 Z2619 55),(R u55 Z2619 55)⟩,Z4324⟩,⟨⟨(R u48 Z768 48),Z5374,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1834,Z6887,Z1834,Z1834⟩,(R (R Z3069 u107 107) u127 127),Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4643,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z5419,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,Z6925,Z1897,Z1897⟩,Z3351⟩,⟨⟨Z270,(R (R Z4827 u76 76) u96 96),Z270,Z270⟩,⟨(R Z1046 u23 23),Z5549,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z2082 u112 112),(R Z7155 u47 47),(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3663⟩,⟨⟨(R u65 Z421 65),Z4975,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z5699,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2339,(R Z7448 u28 28),Z2339,Z2339⟩,Z4106⟩,⟨⟨Z637,Z5272,Z637,Z637⟩,⟨(R u65 Z1703 65),(R Z6785 u98 98),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2680,Z7723,Z2680,Z2680⟩,Z4404⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4713,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z887 u20 20),Z5444,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1924,Z6975,Z1924,Z1924⟩,Z3390⟩,⟨⟨(R u7 Z310 7),(R Z4851 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1075,(R Z5592 u96 96),Z1075,Z1075⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7217 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3825⟩,⟨⟨Z462,Z5010,Z462,Z462⟩,⟨(R (R Z1339 u94 94) u122 122),Z5764,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R (R u48 (R Z2479 u47 47) 48) u64 64) u176 176),(R (R Z7486 u47 47) u116 116),(R (R (R u48 (R Z2479 u47 47) 48) u64 64) u176 176),(R (R (R u48 (R Z2479 u47 47) 48) u64 64) u176 176)⟩,Z4240⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5322,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u43 Z1773 43),(R Z6819 u28 28),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u55 Z2826 55),(R (R Z7756 u28 28) u47 47),(R u55 Z2826 55),(R u55 Z2826 55)⟩,(R Z4440 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4772 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z910,Z5485,Z910,Z910⟩,⟨(R u7 Z1981 7),Z7038,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3471⟩,⟨⟨(R u71 Z332 71),(R Z4891 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5626 u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u48 (R u43 Z2243 43) 48),(R Z7287 u47 47),(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,(R Z4002 u76 76)⟩,⟨⟨(R u43 Z500 43),Z5052,(R u43 Z500 43),(R u43 Z500 43)⟩,⟨Z1424,Z5829,Z1424,Z1424⟩,⟨Z2556,(R Z7578 u28 28),Z2556,Z2556⟩,Z4292⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z5349 u96 96),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1822,Z6865,Z1822,Z1822⟩,⟨(R u57 Z2947 57),(R Z7821 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4471⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4799 u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1001 84),(R Z5517 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u48 Z2041 48),Z7076,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3547⟩,⟨⟨(R u71 Z364 71),Z4947,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1220 84),Z5657,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u48 Z2261 48),(R Z7380 u47 47),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z4058⟩,⟨⟨Z561,(R Z5235 u96 96),Z561,Z561⟩,⟨(R u63 (R u31 Z1557 31) 63),Z6717,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2655,(R Z7633 u28 28),Z2655,Z2655⟩,Z4352⟩,⟨⟨(R u48 Z773 48),Z5379,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1838,(R Z6891 u28 28),Z1838,Z1838⟩,(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),Z4566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28399 ok28399)
