import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s36625 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810733703893778460) (lf 57349) (lf 57349)) (node (lf 12013854883) (lf 123158187999296) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115941660810297348) (lf 7305658325498614562824) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676963) (lf 891813892429758502) (lf 15906676963) (lf 15906676963))) (node (node (lf 106507) (lf 15436144742) (lf 106507) (lf 106507)) (node (lf 10994466657705893576714) (lf 126458870415456) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410416455883) (lf 828744804203675660) (lf 120410416455883) (lf 120410416455883)) (lf 69826438324303)) (node (node (lf 5570207763) (lf 810733701947621404) (lf 5570207763) (lf 5570207763)) (node (lf 12953460909) (lf 1103503964563554326) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192721) (lf 7453277320681902964756) (lf 62128917192721) (lf 62128917192721)) (lf 69826908110942)) (node (node (lf 84122774184073) (lf 7527172400960118521908) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819259563) (lf 1103503968053215306) (lf 12819259563) (lf 12819259563)) (node (lf 1843401) (lf 8781587010278994346006) (lf 1843401) (lf 1843401)) (lf 3195179))) (node (node (node (lf 1204359) (lf 1026919680147488820) (lf 1204359) (lf 1204359)) (node (lf 12148056227) (lf 123158724870216) (lf 12148056227) (lf 12148056227)) (node (lf 8412634141899923931268) (lf 7453277314084833198088) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 531485236082032678) (lf 891813892698193962) (lf 531485236082032678) (lf 531485236082032678))) (node (node (lf 112710479093893) (lf 94568200896536) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 1103463281693196296) (lf 97318390292645) (lf 97318390292645)) (node (lf 43985633050636) (lf 1071933684510359564) (lf 43985633050636) (lf 43985633050636)) (lf 62129789599792)) (node (node (lf 29139004497941) (lf 8412670146501176623132) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170915) (lf 1103489671851704356) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353737) (lf 7674755343157132083220) (lf 132506252353737) (lf 132506252353737)) (lf 3326211)) (node (node (lf 119857371906194) (lf 8486457135990288580660) (lf 119857371906194) (lf 119857371906194)) (node (lf 12953575599) (lf 666607513789169672) (lf 12953575599) (lf 12953575599)) (node (lf 14967070923) (lf 101166881308704) (lf 14967070923) (lf 14967070923)) (lf 3211591))) (node (node (node (lf 4630683653) (lf 1080973870792310856) (lf 4630683653) (lf 4630683653)) (node (lf 30239724199971) (lf 1026932872340865100) (lf 30239724199971) (lf 30239724199971)) (node (lf 8486430125394151096454) (lf 8781505937789120135176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504023753) (lf 891817192172601406) (lf 15504023753) (lf 15504023753))) (node (node (lf 1187975) (lf 900803496814116888) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 1103464381473275916) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 675621310113693716) (lf 1695823) (lf 1695823)) (lf 974931)) (node (node (lf 99516339658901) (lf 131951865233436) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098979476296319124) (lf 1103490771766001706) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14295916691) (lf 7231871356900223533078) (lf 14295916691) (lf 14295916691)) (lf 3244303)) (node (node (lf 1302679) (lf 126455917625396) (lf 1302679) (lf 1302679)) (node (lf 141300197695665) (lf 7231799291609604079624) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321375) (lf 891820483057057824) (lf 15101321375) (lf 15101321375)) (lf 3244383))) (node (node (node (lf 319495) (lf 14630469643) (lf 319495) (lf 319495)) (node (lf 12416508041) (lf 14227947604) (lf 12416508041) (lf 12416508041)) (node (lf 14027399365) (lf 5534689831825006821388) (lf 14027399365) (lf 14027399365)) (node (lf 16175177957) (lf 7305793463174249873470) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731785) (lf 126454038577176) (lf 2214731785) (lf 2214731785)) (node (lf 8781505959783715651750) (lf 1103478675661520916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966972619) (lf 6125057704176870785044) (lf 14966972619) (lf 14966972619)) (lf 1108019663920054450)) (node (node (lf 30238650343447) (lf 119858310889516) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322647) (lf 134705074077790) (lf 135802505322647) (lf 135802505322647)) (node (lf 1728711) (lf 936849887629803542) (lf 1728711) (lf 1728711)) (lf 3211553)) (node (node (lf 53330676293649) (lf 126456051843126) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161600707) (lf 999873890375434248) (lf 14161600707) (lf 14161600707)) (node (lf 6778806339) (lf 936849888569327652) (lf 6778806339) (lf 6778806339)) (lf 116557292929035)))) (node (node (node (node (lf 548869) (lf 85770967531548) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 1026926276613275712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 8781397851398063046664) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676933) (lf 1071957877524906022) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217707533) (lf 868363) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611234467) (lf 15033417824) (lf 11611234467) (lf 11611234467)) (node (lf 113263389532354) (lf 7674521151578461880332) (lf 113263389532354) (lf 113263389532354)) (lf 110620845065368920025317422)) (node (node (lf 1220755) (lf 100066027552796) (lf 1220755) (lf 1220755)) (node (lf 132503030833297) (lf 134701985955872) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901350691461298454544) (lf 936849887495585812) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 17248952545)) (node (node (lf 12416393367) (lf 900818888634728500) (lf 12416393367) (lf 12416393367)) (node (lf 12752142506) (lf 5534653800828964536328) (lf 12752142506) (lf 12752142506)) (node (lf 15101239449) (lf 101166075904032) (lf 15101239449) (lf 15101239449)) (lf 3211569))) (node (node (node (lf 1597587) (lf 12080701492) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 1080973869248757832) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 855785093397463048) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 8781559999676346351658) (lf 16577847527) (lf 16577847527))) (node (node (lf 918820095555379332) (lf 8264961083723387158552) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318390243469) (lf 1103473177297993736) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871749) (lf 7453232280287582666764) (lf 130305886871749) (lf 130305886871749)) (lf 16175194321)) (node (node (lf 29139004465157) (lf 119857237147676) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282388627) (lf 1103503965503078436) (lf 12282388627) (lf 12282388627)) (node (lf 8265082710607389065360) (lf 101165136347158) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3227913)) (node (node (lf 2147721228) (lf 954862085505450036) (lf 2147721228) (lf 2147721228)) (node (lf 12819292335) (lf 828743704423596040) (lf 12819292335) (lf 12819292335)) (node (lf 69825498701915) (lf 104465953177632) (lf 69825498701915) (lf 69825498701915)) (lf 3342663))) (node (node (node (lf 11074084997) (lf 1026932874287022156) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 13691076684) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 8191237149027105013768) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892553) (lf 1071961177267748926) (lf 1892553) (lf 1892553))) (node (node (lf 1302663) (lf 8043735262827291246616) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 1103478675124649996) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 828744804740546580) (lf 7449747535) (lf 7449747535)) (lf 679987)) (node (node (lf 117110136316053) (lf 810742498040643628) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638307581975) (lf 134702523875376) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569923) (lf 6494019608349008805910) (lf 14698569923) (lf 14698569923)) (lf 3178773)) (node (node (lf 14966841503) (lf 12080627764) (lf 14966841503) (lf 14966841503)) (node (lf 140750441922736) (lf 8191029983444245594120) (lf 140750441922736) (lf 140750441922736)) (node (lf 53332689952801) (lf 1071964470836232224) (lf 53332689952801) (lf 53332689952801)) (lf 3162467))) (node (node (node (lf 1368199) (lf 1080987064931844192) (lf 1368199) (lf 1368199)) (node (lf 11879620745) (lf 1008926171754922074) (lf 11879620745) (lf 11879620745)) (node (lf 13490495625) (lf 6272559594774731063308) (lf 13490495625) (lf 13490495625)) (node (lf 15906676909) (lf 8191291225207982391364) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436088337) (lf 10201579544) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605713) (lf 1103490770289606676) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040845519) (lf 7674584206371291693076) (lf 16040845519) (lf 16040845519)) (lf 8523800679)) (node (node (lf 10256632915856606773254) (lf 125355869110316) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 1103496270666399806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826967) (lf 7674701301061115166742) (lf 1826967) (lf 1826967)) (lf 3178789)) (node (node (lf 87046201075363972919787536) (lf 12214845494) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8338874188302428700867) (lf 828752500516749320) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 106993846205060452603936802) (lf 7453376408669798318116) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 702645113813434392)))) (node (node (node (node (lf 286739) (lf 918828891043889196) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 131954281152576) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342661) (lf 7305676339897124077576) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 8781532975879558823974) (lf 1892455) (lf 1892455))) (node (node (lf 81000833945388945089052676) (lf 1032199) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 15301853284) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 792710503452639244) (lf 1679437) (lf 1679437)) (lf 1080995317645164718)) (node (node (lf 12013723795) (lf 864776897476165660) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 134703730999328) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 7674701299961603538964) (lf 123709085573321) (lf 123709085573321)) (lf 3162371)) (node (node (lf 828746454143238280) (lf 8412634130898297126964) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 69823350956087) (lf 828739306377019400) (lf 69823350956087) (lf 69823350956087)) (node (lf 1794139) (lf 936838887815544864) (lf 1794139) (lf 1794139)) (lf 3326257))) (node (node (node (lf 872488965) (lf 1026926277217255488) (lf 872488965) (lf 872488965)) (node (lf 12148056197) (lf 8265096220299510841420) (lf 12148056197) (lf 12148056197)) (node (lf 98531217785703672605851654) (lf 936849886690279432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 936849889374634032) (lf 15503777959) (lf 15503777959))) (node (node (lf 253969) (lf 864774698452910104) (lf 253969) (lf 253969)) (node (lf 1062946280693907596) (lf 1103486371437723656) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724033677) (lf 891813890684928012) (lf 114912724033677) (lf 114912724033677)) (lf 16175177905)) (node (node (lf 83418980732527781374738436) (lf 123155772080156) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3557179428) (lf 134702523793446) (lf 3557179428) (lf 3557179428)) (node (lf 1728595) (lf 909809593067241494) (lf 1728595) (lf 1728595)) (lf 3178765)) (node (node (lf 10537304204) (lf 119858847760436) (lf 10537304204) (lf 10537304204)) (node (lf 35738356162593) (lf 7674512142180183867400) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451407) (lf 114361557975072) (lf 69825364451407) (lf 69825364451407)) (lf 3342667))) (node (node (node (lf 13221601413) (lf 1008922873824018516) (lf 13221601413) (lf 13221601413)) (node (lf 15503646887) (lf 119860995244116) (lf 15503646887) (lf 15503646887)) (node (lf 114912455614661) (lf 8191246156226359771144) (lf 114912455614661) (lf 114912455614661)) (node (lf 1974473) (lf 999906881764573252) (lf 1974473) (lf 1974473))) (node (node (lf 1695903) (lf 119856968712216) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 1103490769752735756) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 8191029990041315360788) (lf 6375989319) (lf 6375989319)) (lf 2007251)) (node (node (lf 117110136283269) (lf 864785693569187884) (lf 117110136283269) (lf 117110136283269)) (node (lf 531454995955236886) (lf 1103496269726875696) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 5704925204) (lf 7305703369191469744150) (lf 5704925204) (lf 5704925204)) (lf 3293461)) (node (node (lf 35736342749209) (lf 112162400469046) (lf 35736342749209) (lf 35736342749209)) (node (lf 5033730115) (lf 765686706262507528) (lf 5033730115) (lf 5033730115)) (node (lf 6510215200) (lf 936859778536783904) (lf 6510215200) (lf 6510215200)) (lf 3162487))) (node (node (node (lf 40133852274697) (lf 123154363039840) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351817) (lf 126458467762266) (lf 1351817) (lf 1351817)) (node (lf 1646729) (lf 7231790286609372577804) (lf 1646729) (lf 1646729)) (lf 62129856929895)) (node (node (lf 14026940557) (lf 8412490002516081475612) (lf 14026940557) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 134700240994326) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62127843434569) (lf 7305658332095684329492) (lf 62127843434569) (lf 62127843434569)) (lf 2023655)) (node (node (lf 12282224791) (lf 131952938975276) (lf 12282224791) (lf 12282224791)) (node (lf 12953526455) (lf 1103496271069052996) (lf 12953526455) (lf 12953526455)) (node (lf 14967005383) (lf 8781532967083465801750) (lf 14967005383) (lf 14967005383)) (lf 3309861)) (node (node (lf 2885984291) (lf 918839885556187200) (lf 2885984291) (lf 2885984291)) (node (lf 55530505150531) (lf 7674584199774221926408) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007363) (lf 8781587017975575740452) (lf 15504007363) (lf 15504007363)) (lf 954846692946640920)))) (node (node (node (node (lf 1106053) (lf 11543830572) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 116561655005256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311429) (lf 828759097586614280) (lf 125907840311429) (lf 125907840311429)) (node (lf 65427854647335) (lf 8781587019075087368230) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 95118293082253) (lf 8486204919017992585240) (lf 95118293082253) (lf 95118293082253)) (node (lf 26391299309604) (lf 16107044970) (lf 26391299309604) (lf 26391299309604)) (node (lf 44535388872717) (lf 891789696731185164) (lf 44535388872717) (lf 44535388872717)) (lf 1974385)) (node (node (lf 1220629) (lf 109961632350236) (lf 1220629) (lf 1220629)) (node (lf 3691405347) (lf 1103473179177041956) (lf 3691405347) (lf 3691405347)) (node (lf 114912724066449) (lf 7453376399873705295892) (lf 114912724066449) (lf 114912724066449)) (lf 3252619)) (node (node (lf 14698127507) (lf 918833288486420532) (lf 14698127507) (lf 14698127507)) (node (lf 69823216672799) (lf 7674476113383164837896) (lf 69823216672799) (lf 69823216672799)) (node (lf 6308978762) (lf 882796790993436704) (lf 6308978762) (lf 6308978762)) (lf 3178821))) (node (node (node (lf 1409392645) (lf 954873081225707592) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 8412724216084984234060) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503794375) (lf 7305766411889671651336) (lf 15503794375) (lf 15503794375)) (node (lf 135805726941351) (lf 7674728336952530599984) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385055) (lf 8043681219631762702360) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 1103496267042521096) (lf 3288719403) (lf 3288719403)) (node (lf 936861435992506508) (lf 8191237151226128269324) (lf 936861435992506508) (lf 936861435992506508)) (lf 16174948529)) (node (node (lf 117108257235091) (lf 125354795368476) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740181) (lf 1103496269055787046) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107586627) (lf 7305649325995941199894) (lf 6107586627) (lf 6107586627)) (lf 3293453)) (node (node (lf 6375612447) (lf 8486529193584326639668) (lf 6375612447) (lf 6375612447)) (node (lf 4362469408) (lf 6051207670890045292552) (lf 4362469408) (lf 4362469408)) (node (lf 12913288357932668928030) (lf 909831583300042784) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3260753))) (node (node (node (lf 7231862348606289805445) (lf 14228185172) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368229) (lf 1026937270387376212) (lf 1368229) (lf 1368229)) (node (lf 14027399367) (lf 8781559980984648679432) (lf 14027399367) (lf 14027399367)) (node (lf 60480320978986) (lf 999907981276201030) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1140957193) (lf 8855446045267516456984) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 1103464382010146836) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 101165002129428) (lf 14027448519) (lf 14027448519)) (lf 2023603)) (node (node (lf 7822230218758660702340) (lf 918828889097732140) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015777091751) (lf 134703329247300) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916693) (lf 855785094336987158) (lf 14295916693) (lf 14295916693)) (lf 3277079)) (node (node (lf 35736342732817) (lf 1008906379203444790) (lf 35736342732817) (lf 35736342732817)) (node (lf 13624713411) (lf 882780298318970888) (lf 13624713411) (lf 13624713411)) (node (lf 140752589668560) (lf 828753601907441700) (lf 140752589668560) (lf 140752589668560)) (lf 83571943604235))) (node (node (node (lf 9740205143287027277830) (lf 15301640203) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1515657) (lf 1026943867457142880) (lf 1515657) (lf 1515657)) (node (lf 99739700883462732043010058) (lf 8191020978444014092300) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129856897071)) (node (node (lf 936845489248239752) (lf 7527082315773431414812) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106114751783085) (lf 134702523662358) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192781) (lf 7453250299084138692628) (lf 62128917192781) (lf 62128917192781)) (lf 2105581)) (node (node (lf 13745439023113) (lf 100067638165556) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288703129) (lf 1103496271203270726) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108007568218308758) (lf 8781541974282720559126) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3260711)) (node (node (lf 11476967587) (lf 981890278997311552) (lf 11476967587) (lf 11476967587)) (node (lf 55531042054213) (lf 6494001586253917896712) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778798148) (lf 7305703377987562766374) (lf 6778798148) (lf 6778798148)) (lf 83571944275992))))) (node (node (node (node (node (lf 90117) (lf 954848891969896476) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 1008911878103760960) (lf 15235080355) (lf 15235080355)) (node (lf 112713432342723) (lf 7453232278088559411208) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789637) (lf 909828290939273254) (lf 15369789637) (lf 15369789637))) (node (node (lf 352267) (lf 15435874315) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 15033253984) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410282221763) (lf 7010438364923710062604) (lf 120410282221763) (lf 120410282221763)) (lf 69826438324271)) (node (node (lf 3422740499) (lf 98966515908636) (lf 3422740499) (lf 3422740499)) (node (lf 11879686289) (lf 1103512760656707606) (lf 11879686289) (lf 11879686289)) (node (lf 101553310987325458780586000) (lf 7674638249566820237332) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 69826908110910)) (node (node (lf 101715094462613) (lf 7822320306140008218676) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564851) (lf 1103512764146368586) (lf 1564851) (lf 1564851)) (node (lf 1843353) (lf 747687700647411744) (lf 1843353) (lf 1843353)) (lf 3244331))) (node (node (node (lf 1335431) (lf 1035926879402246196) (lf 1335431) (lf 1335431)) (node (lf 15369281699) (lf 1008916276150272072) (lf 15369281699) (lf 15369281699)) (node (lf 8412670170696942895236) (lf 7674638242969750470664) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911075) (lf 936849888971980842) (lf 16040911075) (lf 16040911075))) (node (node (lf 112711552835717) (lf 8043591147639215128600) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 1103464381204840456) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 7305649320498383061004) (lf 114912724082885) (lf 114912724082885)) (lf 7583957040)) (node (node (lf 46731190542357) (lf 954848890023739420) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170899) (lf 1103490771363348516) (lf 12148170899) (lf 12148170899)) (node (lf 123709085524113) (lf 8191291198819703324692) (lf 123709085524113) (lf 123709085524113)) (lf 3350935)) (node (node (lf 1286173) (lf 954862084163272756) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 6051198663690790535176) (lf 12953575583) (lf 12953575583)) (node (lf 14698569931) (lf 882802288551657504) (lf 14698569931) (lf 14698569931)) (lf 3227975))) (node (node (node (lf 4630814725) (lf 13422362631) (lf 4630814725) (lf 4630814725)) (node (lf 56628540137507) (lf 125358016593996) (lf 56628540137507) (lf 56628540137507)) (node (lf 1646665) (lf 7305793433487435923464) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 909831590682116158) (lf 1892581) (lf 1892581))) (node (node (lf 1302673) (lf 8265060162915189489688) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 134699569905676) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 6051207677487115059220) (lf 5436465227) (lf 5436465227)) (lf 974899)) (node (node (lf 117108525703317) (lf 10470015004) (lf 117108525703317) (lf 117108525703317)) (node (lf 1098977826827436180) (lf 1103496269324222506) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1794259) (lf 7305658333195195957270) (lf 1794259) (lf 1794259)) (lf 3260687)) (node (node (lf 1564831) (lf 12080463924) (lf 1564831) (lf 1564831)) (node (lf 106115624272048) (lf 7305586267904576503816) (lf 106115624272048) (lf 106115624272048)) (node (lf 14967070927) (lf 909834881834975264) (lf 14967070927) (lf 14967070927)) (lf 3277151))) (node (node (node (lf 581639) (lf 1026943869403299936) (lf 581639) (lf 581639)) (node (lf 1515687) (lf 131955623329876) (lf 1515687) (lf 1515687)) (node (lf 114912455598217) (lf 666609712812425228) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175177933) (lf 7453376422963449479230) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473609) (lf 1080947480969691160) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 134702523645972) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 6493992585651732906004) (lf 16040714443) (lf 16040714443)) (lf 2007269)) (node (node (lf 84022336846697872777953286) (lf 1008900881645305900) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 134706147819630) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728663) (lf 1071957876451164182) (lf 1728663) (lf 1728663)) (lf 3244321)) (node (node (lf 87045020344130017658339344) (lf 1035927978309894198) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235342531) (lf 1071931485487104008) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 7305793448880598712356) (lf 7181492323) (lf 7181492323)) (lf 123154362793995)))) (node (node (node (node (lf 155659) (lf 10470088732) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 126456722931776) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 6494019600652427411464) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676901) (lf 7305766428382346068006) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143932933) (lf 9060728938) (lf 42333143932933) (lf 42333143932933)) (node (lf 11745452195) (lf 126459138850916) (lf 11745452195) (lf 11745452195)) (node (lf 119860593524939) (lf 8781325796003048243212) (lf 119860593524939) (lf 119860593524939)) (lf 110621361578709332299202606)) (node (node (lf 12013707411) (lf 8043645193033766928412) (lf 12013707411) (lf 12013707411)) (node (lf 12953460881) (lf 16443179040) (lf 12953460881) (lf 12953460881)) (node (lf 114912858317001) (lf 999900282278887444) (lf 114912858317001) (lf 114912858317001)) (lf 17248952513)) (node (node (lf 10268876937) (lf 109963242962996) (lf 10268876937) (lf 10268876937)) (node (lf 1564735) (lf 630578716770140168) (lf 1564735) (lf 1564735)) (node (lf 14295834777) (lf 855774093314916384) (lf 14295834777) (lf 14295834777)) (lf 3244337))) (node (node (node (lf 1597603) (lf 1035927978913873974) (lf 1597603) (lf 1597603)) (node (lf 12148121765) (lf 13422641224) (lf 12148121765) (lf 12148121765)) (node (lf 56629748359235) (lf 882806691161735176) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040911047) (lf 855785096081817648) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891648401540) (lf 100065759117336) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130303739076749) (lf 1103475376321282056) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 7305703363693911605260) (lf 112713566560397) (lf 112713566560397)) (lf 16175194289)) (node (node (lf 46732801187861) (lf 8412724189696705167388) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466531) (lf 1103512761596231716) (lf 1466531) (lf 1466531)) (node (lf 8855378520966094717072) (lf 855766396733489174) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3260681)) (node (node (lf 1946320908) (lf 8265123228703135580212) (lf 1946320908) (lf 1946320908)) (node (lf 12819292319) (lf 7231790284410349322248) (lf 12819292319) (lf 12819292319)) (node (lf 53332690034719) (lf 107764488110112) (lf 53332690034719) (lf 53332690034719)) (lf 3162443))) (node (node (node (lf 13221568645) (lf 1080976069815566412) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912193109417990) (lf 131955086458956) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120437257) (lf 8781532959386884407304) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175112393) (lf 891820490707484740) (lf 16175112393) (lf 16175112393))) (node (node (lf 1433735) (lf 8412670144302153367576) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 134702523580428) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 7231799298206673846292) (lf 5302214727) (lf 5302214727)) (lf 64877763379250)) (node (node (lf 99516339626117) (lf 98967589650476) (lf 99516339626117) (lf 99516339626117)) (node (lf 279253416822489110) (lf 1103486374122078256) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 14698569875) (lf 7674611229068567592982) (lf 14698569875) (lf 14698569875)) (lf 3195157)) (node (node (lf 18144022470681) (lf 105565330604086) (lf 18144022470681) (lf 18144022470681)) (node (lf 140750441873584) (lf 8781325793804024987656) (lf 140750441873584) (lf 140750441873584)) (node (lf 6510329936) (lf 909835981346619424) (lf 6510329936) (lf 6510329936)) (lf 3285391))) (node (node (node (lf 1630343) (lf 15033171975) (lf 1630343) (lf 1630343)) (node (lf 1450149) (lf 8855464095949909688410) (lf 1450149) (lf 1450149)) (node (lf 1712329) (lf 6493920523659648335884) (lf 1712329) (lf 1712329)) (node (lf 15906480301) (lf 8191264204709729747014) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436219409) (lf 6641602571436743295004) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446957) (lf 1103496267847827476) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092566125297862) (lf 6494001592850987663380) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8523800631)) (node (node (lf 10671562903) (lf 126455380754476) (lf 10671562903) (lf 10671562903)) (node (lf 106115288719541) (lf 1103512763341062206) (lf 106115288719541) (lf 106115288719541)) (node (lf 2023623) (lf 7305793441184017317910) (lf 2023623) (lf 2023623)) (lf 3195173)) (node (node (lf 87046201075363972785569808) (lf 109964048269376) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1613893) (lf 7010501413119470108680) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 7674737337554715590692) (lf 15504023779) (lf 15504023779)) (lf 774702707851493400)))) (node (node (node (node (lf 548883) (lf 954857688062918700) (lf 548883) (lf 548883)) (node (lf 55528894275589) (lf 12885934144) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377215173) (lf 7453250292487068925960) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029808365607) (lf 7453376409769309945894) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 81000834017446539126980612) (lf 1106046) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 15435907174) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 101164465258508) (lf 44535388921925) (lf 44535388921925)) (lf 131957436039342)) (node (node (lf 14161207443) (lf 105563585773596) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 134704133701664) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353743) (lf 7305793440084505690132) (lf 132506252353743) (lf 132506252353743)) (lf 3187075)) (node (node (lf 1302685) (lf 8486421107193269551156) (lf 1302685) (lf 1302685)) (node (lf 69823350956079) (lf 7231754255613330292744) (lf 69823350956079) (lf 69823350956079)) (node (lf 52232909905995) (lf 792724797103849504) (lf 52232909905995) (lf 52232909905995)) (lf 3162431))) (node (node (node (lf 1409359877) (lf 105562176831552) (lf 1409359877) (lf 1409359877)) (node (lf 15369412773) (lf 954875278302806092) (lf 15369412773) (lf 15369412773)) (node (lf 12027736542807803314182) (lf 999900281473581064) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407143526599) (lf 1071957878195994672) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385041) (lf 105563317338136) (lf 385041) (lf 385041)) (node (lf 1062944631225090188) (lf 1103489669972656136) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323533) (lf 909828289194442764) (lf 130306155323533) (lf 130306155323533)) (lf 132507057660081)) (node (node (lf 83418980840616371454885892) (lf 1008892086894460956) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3557179412) (lf 1103486373450989606) (lf 3557179412) (lf 3557179412)) (node (lf 6107603027) (lf 936831191234117654) (lf 6107603027) (lf 6107603027)) (lf 3195149)) (node (node (lf 1302559) (lf 8412724202890844700724) (lf 1302559) (lf 1302559)) (node (lf 4362584112) (lf 8191020976244990836744) (lf 4362584112) (lf 4362584112)) (node (lf 69825364451359) (lf 122058139484192) (lf 69825364451359) (lf 69825364451359)) (lf 3178833))) (node (node (node (lf 11074183301) (lf 1026937272333533268) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 8412724220483030745172) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512069) (lf 8781541966586139164680) (lf 13490512069) (lf 13490512069)) (node (lf 131956832239816) (lf 1071964475802632260) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 1695919) (lf 8412724187497681911832) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 1103496267310956556) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 738671705165398036) (lf 7449731143) (lf 7449731143)) (lf 2007219)) (node (node (lf 6641530511650192507012) (lf 105564659515436) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 531458844581478422) (lf 1103503966308384816) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 46734747664404) (lf 7453277321781414592534) (lf 46734747664404) (lf 46734747664404)) (lf 3162391)) (node (node (lf 53330676293663) (lf 116560447045686) (lf 53330676293663) (lf 53330676293663)) (node (lf 5033746499) (lf 792708304429383688) (lf 5033746499) (lf 5033746499)) (node (lf 15101321425) (lf 1071967769371164704) (lf 15101321425) (lf 15101321425)) (lf 3252619))) (node (node (node (lf 9739988966106397196292) (lf 1080989263955099748) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589961) (lf 14630600794) (lf 12416589961) (lf 12416589961)) (node (lf 1663051) (lf 7305577262904345001996) (lf 1663051) (lf 1663051)) (lf 69826572574827)) (node (node (lf 11879456905) (lf 774704904928591900) (lf 11879456905) (lf 11879456905)) (node (lf 11216124826914795126800) (lf 1103472078725873686) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192783) (lf 7674593213570546450452) (lf 62128917192783) (lf 62128917192783)) (lf 16577781943)) (node (node (lf 6715326495144419672198) (lf 11543756844) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719513) (lf 1103503967650562116) (lf 106115288719513) (lf 106115288719513)) (node (lf 14161600663) (lf 7453376400973216923670) (lf 14161600663) (lf 14161600663)) (lf 3162407)) (node (node (lf 3422855203) (lf 954868681233039424) (lf 3422855203) (lf 3422855203)) (node (lf 55531042021443) (lf 8191093033839028895752) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007331) (lf 6494019617145101828134) (lf 15504007331) (lf 15504007331)) (lf 981868290710913048)))) (node (node (node (node (lf 1204357) (lf 864790093561856052) (lf 1204357) (lf 1204357)) (node (lf 10773348927598900822020) (lf 8855419050058031251528) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377182341) (lf 7010555456314998652936) (lf 125908377182341) (lf 125908377182341)) (node (lf 531485236082262086) (lf 828759099868315690) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 112710479126669) (lf 702645111867277336) (lf 112710479126669) (lf 112710479126669)) (node (lf 26391299309580) (lf 1032298) (lf 26391299309580) (lf 26391299309580)) (node (lf 43985633099844) (lf 909804095509102604) (lf 43985633099844) (lf 43985633099844)) (lf 62129856716849)) (node (node (lf 29138736029715) (lf 918820093004709916) (lf 29138736029715) (lf 29138736029715)) (node (lf 3691405331) (lf 1103478676735262756) (lf 3691405331) (lf 3691405331)) (node (lf 132506252353741) (lf 7674737328758622568468) (lf 132506252353741) (lf 132506252353741)) (lf 3260675)) (node (node (lf 1794205) (lf 8043735278220454035508) (lf 1794205) (lf 1794205)) (node (lf 11732417495893667069982) (lf 8190984947447971807240) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6107578442) (lf 891803990382395424) (lf 6107578442) (lf 6107578442)) (lf 3195205))) (node (node (node (lf 2483134469) (lf 1008916276754251848) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436549) (lf 1008918473831350348) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007486173379) (lf 7453340364479616499720) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143297191) (lf 7453376415266868084784) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647199) (lf 8265042148516679974936) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 1103503963624030216) (lf 3288719399) (lf 3288719399)) (node (lf 1062963875027697804) (lf 7453376395475658784780) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 141303419117745)) (node (node (lf 99516339626131) (lf 126454307012636) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 1103503965637296166) (lf 99517816152213) (lf 99517816152213)) (node (lf 1745107) (lf 7674584207470803320854) (lf 1745107) (lf 1745107)) (lf 3326221)) (node (node (lf 4228112407) (lf 1026919678201331764) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 6124994647185017716744) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321435) (lf 936853181466918944) (lf 15101321435) (lf 15101321435)) (lf 3293521))) (node (node (node (lf 1105927) (lf 116557293273172) (lf 1105927) (lf 1105927)) (node (lf 12416589991) (lf 125358553464916) (lf 12416589991) (lf 12416589991)) (node (lf 1646791) (lf 8191291192222633558024) (lf 1646791) (lf 1646791)) (node (lf 60480320782378) (lf 1071965575314260038) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 2214731789) (lf 123155503644696) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 134700106776596) (lf 12819226791) (lf 12819226791)) (node (lf 14966989007) (lf 882786895388737556) (lf 14966989007) (lf 14966989007)) (lf 1859795)) (node (node (lf 7822230220957683957892) (lf 112161729380396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091735) (lf 134703463465030) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295802005) (lf 882806692101259286) (lf 14295802005) (lf 14295802005)) (lf 3293463)) (node (node (lf 53328528777233) (lf 8855446061760190873654) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161584323) (lf 891787497707929608) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 7305658340891777351716) (lf 1859683) (lf 1859683)) (lf 105562176487435))) (node (node (node (lf 10268778629) (lf 125353386295396) (lf 10268778629) (lf 10268778629)) (node (lf 828759099600830600) (lf 8855464099248444571744) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99740291179273090748661770) (lf 8781316788803793485836) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 69826572574799)) (node (node (lf 1204243) (lf 8043591149838238384156) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 1103489670912180246) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192777) (lf 828759098391920660) (lf 62128917192777) (lf 62128917192777)) (lf 2007277)) (node (node (lf 18143619768329) (lf 7822284277342989189172) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416622745) (lf 1103503967784779846) (lf 12416622745) (lf 12416622745)) (node (lf 1843413) (lf 7674755344256643710998) (lf 1843413) (lf 1843413)) (lf 3309863)) (node (node (lf 12013838499) (lf 119859653066816) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 828753600028393480) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778798116) (lf 8781442903887011250214) (lf 6778798116) (lf 6778798116)) (lf 1080947482513244184))))) (node (node (node (node (node (lf 155653) (lf 1008892087498440732) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 1026926275271098432) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853827) (lf 7674593206973476683784) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789605) (lf 936849888703545382) (lf 15369789605) (lf 15369789605))) (node (node (lf 614411) (lf 868359) (lf 614411) (lf 614411)) (node (lf 10994736874783047434250) (lf 123153758896224) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410416439491) (lf 7231799293808627335180) (lf 120410416439491) (lf 120410416439491)) (lf 69826438291535)) (node (node (lf 5570224147) (lf 810733703289798684) (lf 5570224147) (lf 5570224147)) (node (lf 16174686381) (lf 134701180551200) (lf 16174686381) (lf 16174686381)) (node (lf 101553901283135817486237712) (lf 855785094202769428) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 69826907979838)) (node (node (lf 10268893333) (lf 8265042163909842763828) (lf 10268893333) (lf 10268893333)) (node (lf 1564843) (lf 1103512765488545886) (lf 1564843) (lf 1564843)) (node (lf 1646745) (lf 765702099425329184) (lf 1646745) (lf 1646745)) (lf 3309867))) (node (node (node (lf 1597575) (lf 98965107064884) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 125357748158536) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172895966150788) (lf 8191147077034557440008) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007367) (lf 7453376411968333201450) (lf 15504007367) (lf 15504007367))) (node (node (lf 112711552966797) (lf 8412526029114077249560) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119232770189) (lf 134699301470216) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323595) (lf 828753600296828940) (lf 130306155323595) (lf 130306155323595)) (lf 16175194349)) (node (node (lf 29138736029701) (lf 116558702215196) (lf 29138736029701) (lf 29138736029701)) (node (lf 1499315) (lf 1103492970386636836) (lf 1499315) (lf 1499315)) (node (lf 132506252353681) (lf 8781587009179482718228) (lf 132506252353681) (lf 132506252353681)) (lf 3178761)) (node (node (lf 18143888187405) (lf 8855392017465150701620) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691372719) (lf 6124985639985762959368) (lf 106115691372719) (lf 106115691372719)) (node (lf 122060489244874) (lf 891809487940616224) (lf 122060489244874) (lf 122060489244874)) (lf 3260743))) (node (node (node (lf 9463472261) (lf 13422878792) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 126457528238156) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453701) (lf 7453367386077380771848) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175128777) (lf 936853188446388286) (lf 16175128777) (lf 16175128777))) (node (node (lf 1433745) (lf 8855355973274968883224) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 1103472078054785036) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 6124994653782087483412) (lf 5436465223) (lf 5436465223)) (lf 811091)) (node (node (lf 99516071190661) (lf 7527082324569524437036) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098979476296204436) (lf 1103503965905731626) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1728707) (lf 7674593214670058078230) (lf 1728707) (lf 1728707)) (lf 3293455)) (node (node (lf 1826975) (lf 98964503085108) (lf 1826975) (lf 1826975)) (node (lf 1153027620231119024) (lf 7453160220494521352200) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1008928926708908190) (lf 936856480001851424) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3318163))) (node (node (node (lf 1122439) (lf 1035951068658057312) (lf 1122439) (lf 1122439)) (node (lf 1368201) (lf 14228111444) (lf 1368201) (lf 1368201)) (node (lf 1646789) (lf 6051198665889813790732) (lf 1646789) (lf 1646789)) (node (lf 16175177901) (lf 7674737351848366751806) (lf 16175177901) (lf 16175177901))) (node (node (lf 5435957257) (lf 10201415704) (lf 5435957257) (lf 5435957257)) (node (lf 35737416622125) (lf 1103486372243030036) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966972615) (lf 7305649324896429572116) (lf 14966972615) (lf 14966972615)) (lf 2007253)) (node (node (lf 10256524826167014998022) (lf 123156845821996) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9076653869361651925142) (lf 1103489673596534846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827015) (lf 7305766419586253045782) (lf 1827015) (lf 1827015)) (lf 3277089)) (node (node (lf 87046200935750735069642768) (lf 12214681654) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161633475) (lf 6125057697579801018376) (lf 14161633475) (lf 14161633475)) (node (lf 7181459523) (lf 7674728330355460833316) (lf 7181459523) (lf 7181459523)) (lf 126452897726475)))) (node (node (node (node (lf 286731) (lf 10469212171) (lf 286731) (lf 286731)) (node (lf 29140078338083) (lf 12885770304) (lf 29140078338083) (lf 29140078338083)) (node (lf 117111747322053) (lf 828755799051681800) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 7305793449980110340134) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217805837) (lf 16107044871) (lf 42334217805837) (lf 42334217805837)) (node (lf 95669055742114) (lf 15301689444) (lf 95669055742114) (lf 95669055742114)) (node (lf 119860459299010) (lf 738667307118886924) (lf 119860459299010) (lf 119860459299010)) (lf 131957436235982)) (node (node (lf 14161191059) (lf 8412580074508629049372) (lf 14161191059) (lf 14161191059)) (node (lf 16174817457) (lf 134703328296992) (lf 16174817457) (lf 16174817457)) (node (lf 123709085573325) (lf 1071957876316946452) (lf 123709085573325) (lf 123709085573325)) (lf 17248821441)) (node (node (lf 12416393365) (lf 7822338320538517733428) (lf 12416393365) (lf 12416393365)) (node (lf 35738356211759) (lf 6124949611188743929864) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101141145) (lf 882795691481792544) (lf 15101141145) (lf 15101141145)) (lf 3260721))) (node (node (node (lf 873787397950718084) (lf 12214919222) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11611185285) (lf 131954818023496) (lf 11611185285) (lf 11611185285)) (node (lf 56630151028807) (lf 891813890416492552) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911015) (lf 882806693846089776) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828892453732493) (lf 8265006119719660945432) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 792728653582860428) (lf 1103478674856214536) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886871693) (lf 855785093665898508) (lf 130305886871693) (lf 130305886871693)) (lf 132507191877809)) (node (node (lf 46732801122309) (lf 8486511165991677591580) (lf 46732801122309) (lf 46732801122309)) (node (lf 1466515) (lf 1103475378334548006) (lf 1466515) (lf 1466515)) (node (lf 8855446076609906933904) (lf 882787994900365334) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3293449)) (node (node (lf 17594132365324) (lf 8412697181293080428596) (lf 17594132365324) (lf 17594132365324)) (node (lf 864796144030826654) (lf 7305577260705321746440) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825498701903) (lf 108863999754272) (lf 69825498701903) (lf 69825498701903)) (lf 3195211))) (node (node (node (lf 10000375941) (lf 13690830855) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 13691240524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 43985364631560) (lf 7453376393276635529224) (lf 43985364631560) (lf 43985364631560)) (node (lf 1974501) (lf 909834889216999492) (lf 1974501) (lf 1974501))) (node (node (lf 1695879) (lf 954846691000483864) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 1103486371706159116) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 7305586274501646270484) (lf 6375989323) (lf 6375989323)) (lf 2023669)) (node (node (lf 117108525670533) (lf 819749697295401004) (lf 117108525670533) (lf 117108525670533)) (node (lf 531458844581576742) (lf 1103489672657010736) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1744981) (lf 828759098526138390) (lf 1744981) (lf 1744981)) (lf 3227925)) (node (node (lf 35736342749213) (lf 900819988146356278) (lf 35736342749213) (lf 35736342749213)) (node (lf 1597507) (lf 738665108095631368) (lf 1597507) (lf 1597507)) (node (lf 6510329888) (lf 936857579513495584) (lf 6510329888) (lf 6510329888)) (lf 3309935))) (node (node (node (lf 1122313) (lf 15033491552) (lf 1122313) (lf 1122313)) (node (lf 12416491657) (lf 125358956118106) (lf 12416491657) (lf 12416491657)) (node (lf 14027399305) (lf 828743704692031500) (lf 14027399305) (lf 14027399305)) (node (lf 1080994217999302828) (lf 8781560015069509140550) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 9731940489) (lf 7527046286976412385308) (lf 9731940489) (lf 9731940489)) (node (lf 62125695672337) (lf 1103503964429336596) (lf 62125695672337) (lf 62125695672337)) (node (lf 1712209) (lf 828753600833699860) (lf 1712209) (lf 1712209)) (lf 7986798647)) (node (node (lf 12282175639) (lf 1080958476085968940) (lf 12282175639) (lf 12282175639)) (node (lf 12416639157) (lf 1103490773510832196) (lf 12416639157) (lf 12416639157)) (node (lf 1630359) (lf 7674728322658879438870) (lf 1630359) (lf 1630359)) (lf 3227941)) (node (node (lf 1335331) (lf 918839884214009920) (lf 1335331) (lf 1335331)) (node (lf 46734143692867) (lf 7231862342004387381256) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369789635) (lf 8191246171619522560036) (lf 15369789635) (lf 15369789635)) (lf 810731504870522904)))) (node (node (node (node (lf 548899) (lf 1008900883591462956) (lf 548899) (lf 548899)) (node (lf 10773132750418740527108) (lf 112163608428616) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377247941) (lf 7674611221371986198536) (lf 125908377247941) (lf 125908377247941)) (node (lf 56631493189671) (lf 7674737338654227218470) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81000834017453136398098442) (lf 1032203) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 24741897609229) (lf 131956831289446) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 855760899175350284) (lf 44535388921869) (lf 44535388921869)) (lf 1080995317645164718)) (node (node (lf 1466515) (lf 864776898818342940) (lf 1466515) (lf 1466515)) (node (lf 3557187619) (lf 134705073340448) (lf 3557187619) (lf 3557187619)) (node (lf 123709085556937) (lf 7674728321559367811092) (lf 123709085556937) (lf 123709085556937)) (lf 3195139)) (node (node (lf 14698143901) (lf 918833287144243252) (lf 14698143901) (lf 14698143901)) (node (lf 69823350956063) (lf 7305541231908302716936) (lf 69823350956063) (lf 69823350956063)) (node (lf 51683154083914) (lf 101166210138144) (lf 51683154083914) (lf 51683154083914)) (lf 3309887))) (node (node (node (lf 2483101701) (lf 12886007872) (lf 2483101701) (lf 2483101701)) (node (lf 15369281669) (lf 116561923440716) (lf 15369281669) (lf 15369281669)) (node (lf 12027736546106405347334) (lf 1071957875511640072) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407143526567) (lf 7305766433879904206896) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647185) (lf 864774699795087384) (lf 647185) (lf 647185)) (node (lf 1062946280693858444) (lf 1103490769484300296) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886822541) (lf 936849886958714892) (lf 130305886822541) (lf 130305886822541)) (lf 17248952529)) (node (node (lf 83418980840616371656237060) (lf 8486529180390187106332) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 29140413874196) (lf 1103489671985922086) (lf 29140413874196) (lf 29140413874196)) (node (lf 5704933443) (lf 828752501456273430) (lf 5704933443) (lf 5704933443)) (lf 3244301)) (node (node (lf 2214846487) (lf 1008905279691817012) (lf 2214846487) (lf 2214846487)) (node (lf 4362584096) (lf 8781316786604770230280) (lf 4362584096) (lf 4362584096)) (node (lf 12913153249393756454942) (lf 130854232637472) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211601))) (node (node (node (lf 13221666949) (lf 116557293109332) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 1008922871877861460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 7674755336560062316552) (lf 13490512069) (lf 13490512069)) (node (lf 61030076604459) (lf 909835988728627270) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 927837191354318982) (lf 8486511163792654336024) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11745452199) (lf 1103503963892465676) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 747678904554356756) (lf 7449862223) (lf 7449862223)) (lf 2023651)) (node (node (lf 7822122132367603810436) (lf 900814490588217388) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015777091763) (lf 1103512762401538096) (lf 105015777091763) (lf 105015777091763)) (node (lf 5704810516) (lf 7674638250666331865110) (lf 5704810516) (lf 5704810516)) (lf 3211543)) (node (node (lf 35736342732825) (lf 8265123229802647207990) (lf 35736342732825) (lf 35736342732825)) (node (lf 6644392003) (lf 101164196823048) (lf 6644392003) (lf 6644392003)) (node (lf 17248821471) (lf 999913472794427424) (lf 17248821471) (lf 17248821471)) (lf 3187075))) (node (node (node (lf 79791760533807327459983364) (lf 15301640199) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1515697) (lf 131956025983066) (lf 1515697) (lf 1515697)) (node (lf 58829979623499) (lf 7453151215494289850380) (lf 58829979623499) (lf 58829979623499)) (lf 62129856929839)) (node (node (lf 14026940553) (lf 94568469331996) (lf 14026940553) (lf 14026940553)) (node (lf 11216124835161333678096) (lf 1103473178237517846) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53331750395977) (lf 8781397857995132813332) (lf 53331750395977) (lf 53331750395977)) (lf 2023607)) (node (node (lf 1253401) (lf 7822239241346715402292) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 1103512763743715396) (lf 12416639129) (lf 12416639129)) (node (lf 16577716423) (lf 7674737329858134196246) (lf 16577716423) (lf 16577716423)) (lf 3211559)) (node (node (lf 6644080675) (lf 116561118134336) (lf 6644080675) (lf 6644080675)) (node (lf 46734412161093) (lf 8781388844198808289288) (lf 46734412161093) (lf 46734412161093)) (node (lf 1035953273856082082) (lf 828755801064947750) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1008889888475185176)))) (node (node (node (node (lf 1335429) (lf 954862086109429812) (lf 1335429) (lf 1335429)) (node (lf 10773348927599370608644) (lf 119860189937736) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 8412670172896167502018) (lf 7231916385199915925512) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 531485236082262054) (lf 7305703380186586021930) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 112711552868493) (lf 85772107743256) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741830492172) (lf 16107159664) (lf 24741830492172) (lf 24741830492172)) (node (lf 43985633099788) (lf 936825693675978764) (lf 43985633099788) (lf 43985633099788)) (lf 7584202832)) (node (node (lf 29139004465171) (lf 112160655638556) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282405043) (lf 134702523777060) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556881) (lf 8191246162823429537812) (lf 123709085556881) (lf 123709085556881)) (lf 3293443)) (node (node (lf 1794207) (lf 8265096207105371308084) (lf 1794207) (lf 1794207)) (node (lf 11732696719070564040734) (lf 8781280757807751200776) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 51683154083914) (lf 936839987327189024) (lf 51683154083914) (lf 51683154083914)) (lf 3342661))) (node (node (node (lf 4630618117) (lf 1026930675263766600) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 123158993305676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503777987) (lf 7674701293364533772296) (lf 15503777987) (lf 15503777987)) (node (lf 9076870067985174806694) (lf 7674737344151785357360) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647215) (lf 8855337958876459368472) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 1103512759717183496) (lf 4228259887) (lf 4228259887)) (node (lf 1062962225558880396) (lf 7674737324360576057356) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 9445818464107209818288)) (node (node (lf 117108525670547) (lf 1080949679992946716) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973625493) (lf 1103512761730449446) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698586323) (lf 6494001593950499291158) (lf 14698586323) (lf 14698586323)) (lf 3162383)) (node (node (lf 6375596055) (lf 125356405981236) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744825) (lf 6493929528659879837704) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025195727) (lf 999903577189629984) (lf 123710025195727) (lf 123710025195727)) (lf 3342673))) (node (node (node (lf 73735) (lf 14630469639) (lf 73735) (lf 73735)) (node (lf 11879637129) (lf 126458065109076) (lf 11879637129) (lf 11879637129)) (node (lf 13490512009) (lf 8781587002582412951560) (lf 13490512009) (lf 13490512009)) (node (lf 58830449360938) (lf 999913478834339920) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 3288473613) (lf 1008889887871205400) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 1103472078591655956) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 891794094777696276) (lf 16040730831) (lf 16040730831)) (lf 1859763)) (node (node (lf 7822230220957885309060) (lf 954857686116761644) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107859607) (lf 134703731900490) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098995421161226388) (lf 891813891356016662) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326231)) (node (node (lf 53330676293661) (lf 123157516910646) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 909801896485847048) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 7305676355290286866468) (lf 6913040483) (lf 6913040483)) (lf 109960223064075))) (node (node (node (lf 13490135177) (lf 1080990363466727526) (lf 13490135177) (lf 13490135177)) (node (lf 1400875) (lf 125359358771296) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 675616912067182604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 69826438324327)) (node (node (lf 1543675923) (lf 8412526031313100505116) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 1103490770423824406) (lf 12953460911) (lf 12953460911)) (node (lf 53331750363153) (lf 7231916391796985692180) (lf 53331750363153) (lf 53331750363153)) (lf 17181868268)) (node (node (lf 18143619751945) (lf 864790091615698996) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526425) (lf 1103512763877933126) (lf 12953526425) (lf 12953526425)) (node (lf 1745097) (lf 8781559988681230073878) (lf 1745097) (lf 1745097)) (lf 3326247)) (node (node (lf 15235063971) (lf 8412724209487914467392) (lf 15235063971) (lf 15235063971)) (node (lf 55531042021381) (lf 7010510420318724866056) (lf 55531042021381) (lf 55531042021381)) (node (lf 55531914428452) (lf 855785095410728998) (lf 55531914428452) (lf 55531914428452)) (lf 10201653272))))) (node (node (node (node (node (lf 286725) (lf 1026906486007955484) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 125357211287616) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 8191102041038283653128) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909316706469) (lf 999900283486847014) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155085) (lf 1106026) (lf 1155085) (lf 1155085)) (node (lf 11745468587) (lf 131956428636256) (lf 11745468587) (lf 11745468587)) (node (lf 981897982156300482) (lf 7305586270103599759372) (lf 981897982156300482) (lf 981897982156300482)) (lf 69826438291503)) (node (node (lf 10134659219) (lf 8043600157037493141532) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 134701314785312) (lf 132504104607917) (lf 132504104607917)) (node (lf 101553901350691461298487312) (lf 891813891221798932) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 69826371108926)) (node (node (lf 10268893321) (lf 8412616116499787612212) (lf 10268893321) (lf 10268893321)) (node (lf 1466539) (lf 5460866824533992112136) (lf 1466539) (lf 1466539)) (node (lf 15101239497) (lf 792723697592205344) (lf 15101239497) (lf 15101239497)) (lf 3178801))) (node (node (node (lf 1335443) (lf 1080962875676033076) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 126457259802696) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167501956) (lf 8781442887394336833544) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007335) (lf 7674737340853250474026) (lf 15504007335) (lf 15504007335))) (node (node (lf 774704907479523460) (lf 98966247473176) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130303739125901) (lf 1103472077786349576) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082829) (lf 7305658327697637818380) (lf 114912724082829) (lf 114912724082829)) (lf 17248952559)) (node (node (lf 46732801155093) (lf 8855419025868775440412) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388643) (lf 1103496268921569316) (lf 12282388643) (lf 12282388643)) (node (lf 8855446076609906966728) (lf 747680004065984534) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3211529)) (node (node (lf 2147721236) (lf 116560312827956) (lf 2147721236) (lf 2147721236)) (node (lf 106115691372703) (lf 6493920521460625080328) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 936845484885409824) (lf 1826911) (lf 1826911)) (lf 3293511))) (node (node (node (lf 10000343173) (lf 954875280248963148) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 1080976068272013388) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 7674728314962298044424) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974503) (lf 999903583229689918) (lf 1974503) (lf 1974503))) (node (node (lf 1695889) (lf 112160387203096) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 1103473177566429196) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 6493929535256949604372) (lf 6376005711) (lf 6376005711)) (lf 811059)) (node (node (lf 117108257235077) (lf 8412526040109193527340) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 1103512761998884906) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 8781397859094644441110) (lf 1728659) (lf 1728659)) (lf 3326223)) (node (node (lf 12819095703) (lf 131953475846196) (lf 12819095703) (lf 12819095703)) (node (lf 140750441922744) (lf 7674521149379438624776) (lf 140750441922744) (lf 140750441922744)) (node (lf 1843297) (lf 999906875724562464) (lf 1843297) (lf 1843297)) (lf 3342687))) (node (node (node (lf 1237127) (lf 123154362876000) (lf 1237127) (lf 1237127)) (node (lf 12416589989) (lf 123159932829786) (lf 12416589989) (lf 12416589989)) (node (lf 13490495625) (lf 6124985642184786214924) (lf 13490495625) (lf 13490495625)) (node (lf 15906676941) (lf 8191246189211708604484) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288604689) (lf 131951596797976) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446959) (lf 1103489670777962516) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040714439) (lf 7453223277486374420500) (lf 16040714439) (lf 16040714439)) (lf 2007221)) (node (node (lf 10256632915856673923078) (lf 1026915280154820652) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076626847213796245654) (lf 1103490773108179006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023647) (lf 7453340372176197894166) (lf 2023647) (lf 2023647)) (lf 3326241)) (node (node (lf 87046201075363972919820304) (lf 131953610063926) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235375299) (lf 6493992579054663139336) (lf 15235375299) (lf 15235375299)) (node (lf 7181459491) (lf 8191237164420267802660) (lf 7181459491) (lf 7181459491)) (lf 1105931)))) (node (node (node (node (lf 548875) (lf 85770967695388) (lf 548875) (lf 548875)) (node (lf 55528894275619) (lf 105561572851776) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840344261) (lf 7231889363602151653384) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 7674728331454972461094) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 80999653353768227677749252) (lf 16107233392) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 131956697071716) (lf 1417261) (lf 1417261)) (node (lf 119860593516738) (lf 747674506507845644) (lf 119860593516738) (lf 119860593516738)) (lf 131957436235950)) (node (node (lf 1237139) (lf 8486367050803601473564) (lf 1237139) (lf 1237139)) (node (lf 8855301943827497320592) (lf 134703462531104) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132505178595533) (lf 7305766418486741418004) (lf 132505178595533) (lf 132505178595533)) (lf 141303352131776)) (node (node (lf 12416393353) (lf 8265060178308352278580) (lf 12416393353) (lf 12416393353)) (node (lf 35738356211743) (lf 6493884492663606050824) (lf 35738356211743) (lf 35738356211743)) (node (lf 123159531028632) (lf 891802890870751264) (lf 123159531028632) (lf 123159531028632)) (lf 3309873))) (node (node (node (lf 1089541) (lf 918839886160166976) (lf 1089541) (lf 1089541)) (node (lf 15369347237) (lf 13422805064) (lf 15369347237) (lf 15369347237)) (node (lf 12027628456416746422278) (lf 909828288926007304) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16577781959) (lf 891813893100847152) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828892453707908) (lf 8412580072309605793816) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062946280693907620) (lf 134702523547656) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306155323589) (lf 882806691430170636) (lf 130306155323589) (lf 130306155323589)) (lf 16175177937)) (node (node (lf 83417800140907063963435012) (lf 1008892085552283676) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 1103478676869480486) (lf 1482805) (lf 1482805)) (node (lf 8855446076609772716176) (lf 891795194289324054) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3326217)) (node (node (lf 10537312397) (lf 981883681927544884) (lf 10537312397) (lf 10537312397)) (node (lf 1581121) (lf 7453151213295266594824) (lf 1581121) (lf 1581121)) (node (lf 69825498701855) (lf 111063023042592) (lf 69825498701855) (lf 69825498701855)) (lf 3244363))) (node (node (node (lf 11074117765) (lf 13691314252) (lf 11074117765) (lf 11074117765)) (node (lf 15503515811) (lf 981901274113589332) (lf 15503515811) (lf 15503515811)) (node (lf 43985364615176) (lf 7674737322161552801800) (lf 43985364615176) (lf 43985364615176)) (node (lf 1876169) (lf 936856486981271620) (lf 1876169) (lf 1876169))) (node (node (lf 1433759) (lf 116558433779736) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 1103489670241091596) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 7674521155976508391444) (lf 7449731147) (lf 7449731147)) (lf 2007267)) (node (node (lf 117110136348821) (lf 100067101294636) (lf 117110136348821) (lf 117110136348821)) (node (lf 531458844581576726) (lf 1103490772168654896) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 5704925252) (lf 7231916392896497319958) (lf 5704925252) (lf 5704925252)) (lf 3277077)) (node (node (lf 53328528793629) (lf 109963377180726) (lf 53328528793629) (lf 53328528793629)) (node (lf 4765294659) (lf 747672307484590088) (lf 4765294659) (lf 4765294659)) (node (lf 53332622835744) (lf 999907975236206624) (lf 53332622835744) (lf 53332622835744)) (lf 3342703))) (node (node (node (lf 40133852209157) (lf 15033171979) (lf 40133852209157) (lf 40133852209157)) (node (lf 1515685) (lf 1026940570264436826) (lf 1515685) (lf 1515685)) (node (lf 14027399305) (lf 7010429357724455305228) (lf 14027399305) (lf 14027399305)) (lf 1957999)) (node (node (lf 11879456909) (lf 7822194192156302082076) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446929) (lf 1103512760522489876) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750412361) (lf 7231871355800711905300) (lf 53331750412361) (lf 53331750412361)) (lf 1684415537855905846)) (node (node (lf 12282159251) (lf 11543593004) (lf 12282159251) (lf 12282159251)) (node (lf 101717107974297) (lf 1103492972534120516) (lf 101717107974297) (lf 101717107974297)) (node (lf 2023575) (lf 8191237156723686408214) (lf 2023575) (lf 2023575)) (lf 3260709)) (node (node (lf 2617548835) (lf 112163071557696) (lf 2617548835) (lf 2617548835)) (node (lf 46734412128323) (lf 7305649318299359805448) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789603) (lf 8191291207615796346916) (lf 15369789603) (lf 15369789603)) (lf 918817895927611416)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026915282100977708) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927599370608674) (lf 8412670170690432434248) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 117111747289221) (lf 8191120055436793167880) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 8781559997477323096102) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112709673787525) (lf 8412417942723020161048) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055082509) (lf 15436071014) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 882782497342226444) (lf 42336231399437) (lf 42336231399437)) (lf 131407076245678)) (node (node (lf 1728659) (lf 8412616103305648078876) (lf 1728659) (lf 1728659)) (node (lf 3557187603) (lf 134706147213344) (lf 3557187603) (lf 3557187603)) (node (lf 132505178579145) (lf 8191237155624174780436) (lf 132505178579145) (lf 132505178579145)) (lf 3227907)) (node (node (lf 1286291) (lf 112162266251316) (lf 1286291) (lf 1286291)) (node (lf 69823216672815) (lf 7453115184498247565320) (lf 69823216672815) (lf 69823216672815)) (node (lf 6308978770) (lf 855775192826560544) (lf 6308978770) (lf 6308978770)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 918844284206678088) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499013) (lf 119860458373196) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736546106338197510) (lf 7231979435594699227144) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726941383) (lf 7305793455477668479024) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385031) (lf 7527172385566955733016) (lf 385031) (lf 385031)) (node (lf 1433647) (lf 1103492968507588616) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697860) (lf 7305793435686459179020) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 17248952497)) (node (node (lf 99516071190675) (lf 1026906484061798428) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557064724) (lf 1103490771497566246) (lf 3557064724) (lf 3557064724)) (node (lf 5704933395) (lf 7231862349700968775702) (lf 5704933395) (lf 5704933395)) (lf 3260685)) (node (node (lf 4228128799) (lf 123157382692916) (lf 4228128799) (lf 4228128799)) (node (lf 35738289045536) (lf 675614713043927048) (lf 35738289045536) (lf 35738289045536)) (node (lf 105785658228184424664121374) (lf 891817184522125344) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244369))) (node (node (node (lf 13221798021) (lf 14227767303) (lf 13221798021) (lf 13221798021)) (node (lf 12416508069) (lf 123159530176596) (lf 12416508069) (lf 12416508069)) (node (lf 14027399367) (lf 8191264170624869285896) (lf 14027399367) (lf 14027399367)) (node (lf 60480320979018) (lf 936857586492899398) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1187857) (lf 1008889886529028120) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 1103512759985618956) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 792714901499150356) (lf 14027448523) (lf 14027448523)) (lf 2023635)) (node (node (lf 7822230220957885309074) (lf 109962706092076) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107957911) (lf 134702926594110) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916741) (lf 8781442895090918227990) (lf 14295916741) (lf 14295916741)) (lf 3227927)) (node (node (lf 53328528777241) (lf 119858981978166) (lf 53328528777241) (lf 53328528777241)) (node (lf 13356277955) (lf 855758700152094728) (lf 13356277955) (lf 13356277955)) (node (lf 17248821457) (lf 1071971067906097184) (lf 17248821457) (lf 17248821457)) (lf 3219847))) (node (node (node (lf 9740205138888510980100) (lf 15301927012) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450121) (lf 14630764634) (lf 1450121) (lf 1450121)) (node (lf 58829979639883) (lf 7674512144379207122956) (lf 58829979639883) (lf 58829979639883)) (lf 69826572574823)) (node (node (lf 14027202705) (lf 774704906270769180) (lf 14027202705) (lf 14027202705)) (node (lf 11879702701) (lf 1103478675795738646) (lf 11879702701) (lf 11879702701)) (node (lf 62127843418185) (lf 7305676346494193844244) (lf 62127843418185) (lf 62127843418185)) (lf 2105589)) (node (node (lf 18143619768341) (lf 819754095341912116) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526453) (lf 1103492972668338246) (lf 12953526453) (lf 12953526453)) (node (lf 14966907031) (lf 8191246163922941165590) (lf 14966907031) (lf 14966907031)) (lf 3227943)) (node (node (lf 2886000675) (lf 8412697187890150195264) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 6272640657369000624136) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 828759099599880230) (lf 1876069) (lf 1876069)) (lf 1026904286984699928)))) (node (node (node (node (lf 1597573) (lf 1008905281637974068) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 1008916274808094792) (lf 11611185315) (lf 11611185315)) (node (lf 7822338331541218279556) (lf 7305703361494888349704) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 495452590436827174) (lf 8191147095726255112234) (lf 495452590436827174) (lf 495452590436827174))) (node (node (lf 95118293049477) (lf 702645113209454616) (lf 95118293049477) (lf 95118293049477)) (node (lf 26391299260428) (lf 1103458883646619656) (lf 26391299260428) (lf 26391299260428)) (node (lf 42336164282380) (lf 999876089398689804) (lf 42336164282380) (lf 42336164282380)) (lf 7584202800)) (node (node (lf 46732801122323) (lf 8043735265026314502172) (lf 46732801122323) (lf 46732801122323)) (node (lf 1482931) (lf 1103486373316771876) (lf 1482931) (lf 1482931)) (node (lf 132505178579089) (lf 8781541973183208931348) (lf 132505178579089) (lf 132505178579089)) (lf 3318163)) (node (node (lf 1794195) (lf 8412670159695316156468) (lf 1794195) (lf 1794195)) (node (lf 12953575607) (lf 5534689829625983565832) (lf 12953575607) (lf 12953575607)) (node (lf 122610245066955) (lf 891806189405683744) (lf 122610245066955) (lf 122610245066955)) (lf 3162439))) (node (node (node (lf 2483200005) (lf 109960223342664) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 1008918475173527628) (lf 1368103) (lf 1368103)) (node (lf 15503843527) (lf 8191210127429340741640) (lf 15503843527) (lf 15503843527)) (node (lf 16175128805) (lf 8781560002974881234992) (lf 16175128805) (lf 16175128805))) (node (node (lf 81605370723245044590002182) (lf 109961363914776) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1103463281961631756) (lf 7449485359) (lf 7449485359)) (node (lf 1062963875027648652) (lf 8781587004781436207116) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 974947)) (node (node (lf 117110136283283) (lf 10469851164) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098979476296319140) (lf 1103486373719425066) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14295916739) (lf 828753600967917590) (lf 14295916739) (lf 14295916739)) (lf 3211535)) (node (node (lf 6375858207) (lf 1026919679543509044) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744817) (lf 828744803935240200) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321423) (lf 1071961172301299744) (lf 15101321423) (lf 15101321423)) (lf 3162463))) (node (node (node (lf 188423) (lf 14630838362) (lf 188423) (lf 188423)) (node (lf 1450151) (lf 1080980466318524500) (lf 1450151) (lf 1450151)) (node (lf 14027399365) (lf 8781650052977196253192) (lf 14027399365) (lf 14027399365)) (node (lf 495454789460115498) (lf 1071971072872398928) (lf 495454789460115498) (lf 495454789460115498))) (node (node (lf 5435957261) (lf 125354526933016) (lf 5435957261) (lf 5435957261)) (node (lf 16040583343) (lf 1103473178103300116) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 936830091722489876) (lf 13893198023) (lf 13893198023)) (lf 1728691)) (node (node (lf 1237015) (lf 116559775957036) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 134704134553680) (lf 105015642841239) (lf 105015642841239)) (node (lf 1827027) (lf 909828289865531414) (lf 1827027) (lf 1827027)) (lf 3178785)) (node (node (lf 53330676293657) (lf 125356540198966) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624729795) (lf 936823494652723208) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 891813892295540772) (lf 7181475939) (lf 7181475939)) (lf 112159246352395))) (node (node (node (lf 7379382255801213173892) (lf 15435874311) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 25841543503907) (lf 1026943868799320160) (lf 25841543503907) (lf 25841543503907)) (node (lf 113813212455107) (lf 6124994649384040972300) (lf 113813212455107) (lf 113813212455107)) (lf 61030076833839)) (node (node (lf 3422724115) (lf 8486313007608072929308) (lf 3422724115) (lf 3422724115)) (node (lf 16174686383) (lf 1103496267982045206) (lf 16174686383) (lf 16174686383)) (node (lf 62127843385361) (lf 7305703368091958116372) (lf 62127843385361) (lf 62127843385361)) (lf 69826438225983)) (node (node (lf 17593863929864) (lf 105565196386356) (lf 17593863929864) (lf 17593863929864)) (node (lf 864792845495992472) (lf 1103496271471706186) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1745049) (lf 8191291199919214952470) (lf 1745049) (lf 1745049)) (lf 3162411)) (node (node (lf 11476983971) (lf 1008911876761583680) (lf 11476983971) (lf 11476983971)) (node (lf 97926090784102505085681668) (lf 7231871349203642138632) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778552356) (lf 882806693175001126) (lf 6778552356) (lf 6778552356)) (lf 83571944439832))))))
set_option maxRecDepth 524288 in
private def p36625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10d60318434849b0184126424b80c2092a0b4c05f02d1059602f816482cf017c0b3416380be058a23cc08508f102460408090812b020404a47c989f2126a142c083050911f6042847c8e2f1f4c38b476d8fa61db23a6c7d30e991bbe3ea86ee8bd31f542f447c78faa3d62388c7d50e211eae3ea87aa8f2f1e5c3e747c58f2e1f1a3dec7970f791e763cb879c8f871f143e647718f8a1dc23cdc7cb0f851d963e587648e2b1f5c38a476b8fae1e6a390c7d70ed51bbe3e886ee8bd31f242f440178e42005a38dc71b002d1c5e38b80168e2b1c5400b47118e22005a79ec0e100ba3cf2758c0531d610d0e37383428a4701a4291425580d20952220c06b088105ce033817280ff019403f460f8dc6183a2aec6e50ab90d063738340868b1b9c1a2433f8dce0cfa0c1c1831e813a7e3738e9e9ce701a47394fab85be3c9a7d4c6ed0d953e9e33386fc9e7b3cf40394fa58ada38ea7d1c70f0df93e862d687009e33038c78c4f9f8cd60aba39ec66b096d02fe05f84c70b921cf43ea875f0f6607a417585068f2b1f143ca4f9d9c060d246af47b18f2e1ec27cdc517096d1dee04080dd052e00ec047471d802e1c743bd4f9981fa05dc0b14f97838a3e1a742c04b1d093e5637586ca9f270b6434b4f9189ca18f27c7c29701ba3b6a124c061049102fe07584c7017d3e360328f8c8e871d0c05f4f8d8b06160403f4f8b81ee3e2626c80d49f0f03dc26d80d49f0b3bec0494f8385fa03523a7c7cb0e9d3e0634d85049eff020c38c4f7d8f3e1c927bdc4910a551cfe05f87ad0e7d3d761e98f5c9dff3bfc05f4f798f421eb63eb87ac8f470c2406a4741817e1cf43a087d50fa61c943d18075001210ba7b9c0bf0e7a1d043ea87d30e4a1e8c7b9842e9eef01a416780d49eeb112c2814f73801201da775c3491dd53dc61a487189edf00c40494f6d8b8e16e27b5c7290f053da602e844908613d9e3d985049ecb1ae429647478e8e02fa7b1c0bf0e7a1f5439280769ec3156c0c2858e9ebf01740bd81649ebb195423e4e918b923a427adc7290f6d3d6639e80be9eaf3b7c1244f4f80ba3d3a7aac7290f153d4e0bd8f5181c201e602e80789e9f00d40394f4d82f6038415d8eea9e97184434b4f4980ba3bda7a3c3b105e93c1e2e485089dd7017478387c50ef6091c00880071dd53c1e02e872d0eb63c1a77fceff04953d1602e817b02cd3bc600b80bf1de21c523c2c7c50f093d0e0fc82b09e83041c79047a98f2e1ea277dcefb017d3cfe39f80be9d2302fc2848e910e793cf678f81e29e77017406c808f00ea3ce639487348503020c1404f379e021d8a79ac7bd0f2e1cea39cc7850f8a1ce278bc0ef05523c5a38fc71f0f7923364668121024e248a466c8cd0256226a38ec7c50e393cce22c852a8e8b1d1405f4f318c8e1a5a797c27506c53cb628d86bc9e5716a42e64f29810e06c2793c4dd01a93c9627485c48e4703b43914f238d2e191c3494f2180ce071c1ad81728eff1f543bf4edd817e3bfc76e47778fa61dda78fc7630e531f4c3944f1980c23c6278ec17b03c51c6602f87188eaf0f6425f4719817e1d0438c875702d13c6e13782ae9e3300cc03947338fae1cca76cced905e53c5e02780a69e17020c03081f71e160a0c3ba87818fae1e0277fceff0eed3c560308f0a9e2702fc0488efb8e7a1f54398477381ba0a5c1794723808a029a38fc0bf0e461d1a389c7730ef61c4c38f87250f4e3bea788c741017d3bee77d80769e1f1f4c3d14f0d8ef61f143d34f0b83ee0922784c3d3086d3c1e039800502c53c1604782f10f131ccc3eb87889e07135c06a4efd9dfa02fa780c7d30ead3bfe3e987409dfb1d0c75281628f1f1c7c3c74efb801210c23a9c7d50ea53be602f803501c205ec77bc0731daf02fc76b87249dcf3b9c3b94ef58faa1dca3cfc7d50f3d3bce05f87410e321e8c2174ef18fae1cfa777c75f03c93bb605f87410e321d5c0b247598eb21f2c3bc4eeb82c601cc774c7531dcf1f54392474b8fae1d2a772c71f0ef53b8e2ef86569dc303a40f14edf8ef602fc38f87449dbb07dc1234edb85e23b6605f87871daf1f5439e4ed58dd21c0a101c2331d59080610082030dc13b4e36485969da305b41b34ecf813612fa765c6e71d953b3617183b29d970c741a04ec983f600b2763c5330b2d3b1637587049d87077c1da4ec183ba0ed20a4c6e5063e05241a04ebf8d4a1bf275ec027005217d275dc2071d730b641464eb785aa0a32297c667082a12da293c527018e14ba75ac6eb07220d32759c01b0052107a758c33b0216054a745c3df1d153abe26f83df091d3ab63738377067d3aae3b987d50f0d1e4e3ea87929d5301ac37884409d4f1e94752c7cb0eb13a8e2208ea18c4a18bc3704e9f863e0cfa0fec0cd005907ee0fd81fd0dc13a76270848e9d3713a406a4e998986141a74bc5a90b9d1efe3ea87be9d2b136c2964e938f3e3a463ea87b29d1f04dc112802c9d1b0b4c34a4e8b89be121a744c4db0a5a030c2e24e878e1a1bf2741c3d91d05114626c806b08a20f5c2204e8580ca03d4231807e9d07128c26b84869d0308ec114802c9cff11d42ca4e7d8da239ee33586fc8b3b16c42ce84cf0e0139e623a859a8a4718ec73945118a22148c06a4e778a7e15040164e7585d61a8a739c1ff05aa0952738c2eb053139be27b84fb1479) (ReplayFast.packedGroup 6 0x225c0938920903b048409588ca8fdb229447e8123133d1fa63f487f102561fb2401c81d1002049c401481d8246048440e51518a76453e37a86e0a29b0fe42a986c50bf9452e3638334a2930fe48a3c5df0bf1450e0b686f50b0a450a8a2c36f1d95450e2a185a5084e15e28a0c3f70bf144fe89a86c50cad44f62ee85f8a277023425051398ce63b8a89bc323027e0d0a89ac5a90b2944ce33891318bc6195a897c66b014a0ac2896c391076944ae7298c35088e396a894cbfb1bfe111c700512782320cd2807d00f00ed35366a68df7069238aa892c5a70b9d448e1088298a2431bb42f186caa23f14cc1fa854ea23b04642a8511b87f617fa88cc4f70d39445e27d869ca22b1aa429651138d5e14b2888c11921dd443e1088334a21b0fec2fc510b8cc21bf2884c313220f0484199510586260cca881c68b0f861d12880c4750cad43fe23a865ca1fb14cc0938550a1f7188c37050f98bd61b8287bc5df0bf543d629985a91cfd43ce2d48596a1e31b9c37e50ef8a661542876c051015543ae33e8ed4840b081410386e0a1d3020c15c874488fb132c1e984371ef211f2873c06103de1c42800c3d72001439626783d30c2e10da871c6170869438604284cd0f8d437e16381bf1e21437606e80e71715436e0f78214828b05141a250d981de0a8c05550d789521bf286ac6b909b214aa869c04900fd43462a2857507c61b82424c5df0bf920f602b8fea906f20f441b83f9109120f61fd83f5107940ae17583b286a740ac217434b86961b0c1a94cf585760afc67a50cf85220a02866c0312197125404850c980a6056231dc63b04a9431e1378be6a18b096c6a350c39f6e1cd2860cf39011d42fe1378bf0a17b0b5c06a50bb81c601ca85cc2d1075942de38a8726a16b00cc0394eed80be3bb27b5cf6b050142ce14990b183ee0a02857c057005942b60f88295050142ae2f890a98de61b82853c60f0cce19a40574283857207c41488282a14b1a6c17a442789be109a668ccd10aca3332851c65921430e2c84fc27d0711427635f8700a13715ec2c0841ea1330e7c84bc325071142562d886810e01424e2ee85faa1230c041e5508f82820d020aec22b067d055e0ae801b02ad42363398702a11713a434a442787be110220ec41d003e109a844c0f10155421e02884ab07b2107a842c3130661420e29e855ca1030c7c1a1507f814a06c283ec4150ab941ee37a857886cb1bd41b250798e121bf283bc31307220d3a83ac4150c1d41ce37a816d06c941c6339865aa0df16a42cc506d8e160c341e5506b881e12fa834c6e31f4d419e38586fca0cb077c2e85063829a1572830c5ef0bda00b282fc4ed0b95417629e85a48f470bec3d1505b829e0d0a82cc2eb0535415e09581aaa0ab0df41e550538dc61bf2828c6e50df9413e0fc828ca09b0ddc74f504b810a020c820504986020f12823c1dd0351411626d90438a4a0352820c5df0cb940fe299859aa07b01843d38f0f1dca3c440068248a077021426787c6a0730144054475789161d5c2475037886240d67be8076a05b40b460d82cb184d40ce3a98730a0630694047439b857a0ec41cd502f81ba125c01e8f56a05b0afc15e8c40a0573df403a5029808a02a22e1c5c3204f150c2d250258cd612f2811c0c7018a1a4a7f6c08f1fda0792810c3b1036e3cf280fc1bb0692058a80ec5430b76169280dc0df007a1264049471d8e3a092280cc03500ed18de235852c8c6718cc31b86e0a02f17d4370501585a20c3a809c3e307c21b82808c7a9085d403e77382489f3b3e74721500d89b21102805c277185d40262998594a00f07bc7a78ee7048d401618e833ea007117403f500188aa11027ffc4c70f8d3ff603381c701a93fee018844b093201d479c80909ddf1d4c77746b38d761acc37e4ff981b200c40394ff781a614a21d1c3a301a93fd616881c91f0d3fce0e48e9a9fe30f3c2174fab838e019c7d54fef83ca02447f6c7330ec13fae7cc84229fa313a47e8436186c20d7c3704e9b85be3a6a3a6c74d0e693fa678f81e49fcf11c403f4fe5893202427f1c1651d4a1c6a7f0c4d90a513f7e35a86af0df90aae15586fc877b0ef437e4fdd87ae107a7edc02b08413cde79b81649fb31f1c7774f678f8e3d9a7ebc02704793f5609d822100593f4e0d1815a9fa30b7c34a4fcf8e72023a7e6c28f01553f2e235858e9f9307ec11e4fc78e5201da7e2c6e706fd3f0e08381729f830f5c22a84229f7f0e2c1da4fbd8c1a108a7ddc72900f13ee60038fb78e5201ca7dac0f1096202aa7d9c3d708453ec60398faf8e4a1d4c3e94fad9e0205927ccc3dd07b61b827c7c2df07593e2e10a876d0f053e1606e803b052e3c127bac3f71edf13dc24d4f698ef23a940b44f5f8dea0da27aec777048d3c367868430817f03ac05f4f0581023c127acc0811f1d3d5e0408f849e9b01847ab4eff80c23bfa751c06b1d451c4e03187129df306d477c4e8f828a3a3a7a3c0e51ee93c1e2638f069e830af47a34f3b810a3d72784c4cd1e113c2e0408f3a8faf06d47cc47d580d63e2a3e9c1b51ebd1f460da8f4c8f9f13147b447cd81023dba3e5c2c11e1501de02e807680e70174039407580ba01d2123c061048d024e04080928507020c141443380c610ca218c0630861023e040808e88f7021423d442f80c610ba21bc063086d)) (q (ReplayFast.packedGroup 6 0x2ecc0328aa1088621b42bd85d30baa2ec48d491e3a3461bf28f0c06500d22e9415d91df84ea2e9a67ac06700ca2e7c0da80cd018214b40348ba500d62eb402d86b922f62e9c5da8cf501ce134c30b91dd086e003c0098eeca3bb1e947878ea51e22002c0b251d38b8e474a8edc2971ead4766010801921e2056230cc2751845040e15d805b1e7e45c438a86190c2a040c08286caa3af05ec3fe51d5858e3baa8e9c4fd0b9547462538c72a39f09bc6744d1180d233cc15d80e303de019c66780c919be200c0da87d11e9e3bac1a387251a223bd47c782490c2e34928e6c02500321b94371842315cd472e0188ef6a38f356c0bd8daaa3831244035806900ce016c22380371c0235746d68e2f059203840da80730e4a1c9c396903b0e661e3c72a82f5094e07740488cb0a37b395c8b9c4471c9d3ef601280191f7933468b9800f086d1ade06680c10a5a01ac5ad8fde89fb110c035806900ce0194012801909fa1adc6688b5b185a38046ae8e59234e46f4683855b0b1e108c0ba85670abe36b4301860d036a1b846ef8f4f0e4a1d4c0b38349070639028deccd100ca019c08c81910d6e01940358cd1185a019c6ae81790ff946c671082931c5d1d360d2874c9a1f19342104cd1987e112c35b844300d6019c6878cd10e7e45e66b5817b1b8133466878c3f0d6e019c85a817d02f6334285ac06b00ce34bc0bc8cdc9a1f30fc22586b709de13f427d844300d6019c012801918a61ff42bf8d0f084642d2687cd0f089601ac03390b5a35235ac01980fd1f623702687c06b00d2019c6878d431b3633c46b2c03301fa3ec2687c60d0c061b8c035806719ee34bc6bb8d390ace157c7a786e10e5a1e3c68783831ac9343e03580671e8209d46a84cf78dc645e40358cf70e4a3d3c85a8ce499ef01ac02d875302ca059c00580fd06921f1c68782c1070a33da8bcc06b037606d46db8dcf0ace157c1c186e0a0fb14ec83e4c53831a1ff261fc6b700ca01ac6288c5309de13f461f8175031a2eb45ed806500d6019c5e181b501fa01a46008eed05820b1c60883851871314e032806b019a03240428c5f189930fe03586b700ca2f6c03286b700d6019c5e181b50886163c0348c0109de13d427e84ed187e45e45d680fd02ee46c416482bb18a61aac60f51798ab6213c032806b18a203340648663096e317e2d085c4987f13ec4474bc58cd6029425f46b789f61adc447482b8ca609d41378611183a2fb43d7c1ef22e11cfe0c6855b0b1d1b5e06580c9068e0eb461f46b789fa13d427784490f5e1c2c35386b708861be436b882b0e7e45e2415c59100d2019c032805b180e2eec6048bf90b420afc601808507a611e43d88747036a2f3a39fc5430b22019c032882b0b421cfc5e591c1178920ae06580c900d6019c0328c5f0af2185c37a86f1075a30fc415473f8b22009400c91bd0afe108c31f91c7036a1cfc8e4c61711011cfe032805b184e316415d808507a61cfc23c51c780ca220430b8be2a37b164403291bd17c62f748e0c3d321ca3de423c51bd8ffa077c41a5179888a112427784f509da01946158c49238216842bf84b70fde20bc0ef8bd88daf033406485c500ca01a46038c5f0c2e01ac0339179187e1b5c2bc86f50de220aa36bc06b00d2019c36b86db0dbe18f41b4882aa2f303240328069180e317c30b82c9019a032c0128385075a305c1a381f70f2e1dd48bc848f18ad1ebe222844909de13d406680c900ca46f462485c500ca1ebc62451c5819a00948d947af8b220194559806917fe168462283d308f21ebc78790e51d7e312a8e0c065088a019c2248bc10886163c0ba818d17b246a40da80fd02ca1d543d691c10b22168462291c387a611e28e0c0cd019217128dfc5330a9d46f60128019088646f43268422a37b110c8da9050a3772064414821110ed46e61a48efca36f08442ff51b5804a0064331860908411d36048874d026146ce3318488a3633bb42bf87d8a35f0b2415d8c350d5630628d6d1a7185940de00a8007206d46ae18991209c8f0e4472351a980d646a4224844b1a2546a60358065175a11145d5519180ce01948c851a78892112c72551a58e4a1e7c21751a3804a00643048422a34319a437e519f824e15528cec7f509f61fea8cdcf4f0e4a09143e351999eaa0bca8cbc6e9232b19dc3805191a31a46445d4806700ca464e0bb8bbea323019c8c6918f80ca2f528c6d18d02f605f4664518d99b205e46944f699ed209328c5cbc702ee2ec2889c0cd0182444a8c4c0c1019a461e7ef852c987f019c0328bc9069230fa8c2c3911d89460e07e8eec900705ec0be8cce8fd3200c3f4518180d6019c0328d5d185a05ec6d6517f80ce01946b08c3102f636c28bec5cb0fe945ee06680c1222945e63c091778caa0a128bac72b0f4a1124217800900e90e6e0db839a9dd33ba40b35173857640f28b8c2bb1e991c4e3898248a2df1b6c36f8208a2db07bc8b5c2c904913f1e2818fc70f6d45a602280ed00fd459e2738440a2cb366c2248d9ca2c7031c0628696a2c312ac8afc3d9090d457615f80dd1e21456e04183851829456602f81bd0e89455e2a283e70dc145562d08e8a8f2f0b0412646898c2e0bb6042865503ee3d3412487cb0efa0bb43cb8688a2a714742ec48cb814a19ac25d48a589c60f9c244481d86e20f1a3f6c7ed103a) (ReplayFast.packedGroup 6 0x1fd42d487fe999301ac06680c10a521cfc2588c7300ca01ac5d6808100ce33340348cf1019a0304296805b0b1e05d472886b919fd2ece22186b1019a030401280191bc6345c6648423176633ee2eb86fc8d4b175c2c186a49993378c22182ed00d6019c2ad8d07199213440de8cd900d233b40338cc900ca2ea406680c100b605ec0c887d91ca215ec7b28cfa9bc701ac0328de30ab62ea468384491a11378e03282ed088601a4033805b1bc6134476f8c311ac238140de8fbd1bc245fc6d8803501c201cc392879f0ea6059c3e9800b0026466c21b4edf85da378c221801900ca169c0358067004211245d48fbd17aa172443685831dbe05626f1c2ed00d6341c72b8dad0b9201940358c2d2302378c6d64edf867e1b7c734c6d90af1397606580c90e1a0eb2728c0e30576387e3e38eed0e4a00140394def96f2112c5b64dd583ee3d326e7c211066d348e1608f149a2f033406084af236a14aa687c88f05d620d265cc0e300d601a46ed8ca7006a315e14b90c30f9930960dd8eea982f0aec0da805b06920ec412387db1dbd301e0608443019a14ac01280191a1d2fde00c908917e7199437e47fb857607bc14b8f57012610b439a877704911fc6034806505760ae45fb46b1804a006437286e308450bb668b87fb088601943f882ed0ba6175c6198be100ca1ac413a8c248d63019c0328bc9036a039c0328abb019a030435886d79fbe14aa358c18d00ca2aec3448c490dfa12440328069180e0aec0358c510196016c0118cf70cd612cc62b828d1736132c60b803d05263d5a344c55b0d490bb63f88d170ff6110c034806700ca016c65c82ed18b630cc6038bc9088a13140c68c490ab6348c13791d917e61c340f786d717c206d40748275184a0aec12387790eee3a94788800b02d10bb63fd8d170fe232e422180650baa0bb42228689031a162455791e318551a26032802500321ac43448def18551ac60348065004a00646f78bfe8d4b348c8ec46898d4a211c00184c50182019c03280191a462f045ec81b501d2373c60786891056199c334860b01562fb401d8b928d130b0403286888d4b019c03288471a462f045ec81b501d21314032805b1b9e303c04182c10f8e1cc46ea882b0d131a948e286b1189631143448c1c9bab03340608065004a006433386690c1602ac2448bed1726311414a84950125373e065806500460a343348665054e20ac0408b929a47156c8d14601804200643738600908f43c4010801920a20562300c6e502b10bb665c87f100ca1fec68b8c310af6019c0328bc717be06d40c68ab90baa110c010801902b21bf419c85bb0ace157c8d186e1188e18041768837906e211c1fb885285db18040348065180a03340658025004619ac331848f0bea0a343498c550c22305462e827509960b041768c22997301943f8806b18a2157c3f8806500d630b468b8c510baa1fec0c68ab50886008400c857b0ace056442c86fd0672468c3708c430c020fe443b47f19a2e1fec8e98cb90af61fc267bc0cd01821abc252852a8fe3111c22583eb08860334060806b00ce33dc2e985d71cb235dc6e78b7b031a05ec3f886fd1fbe0fe429586670fed33de0358067004200648de8d75031a05640aa8dcd067a068c070817b036a348c6f54cb99a2e1fec8e9844300d6009400c8cb90ba6175467b818d0b12375421191a320a5378e01280190886108c2fb80e100d601a403380210892357470081b51f7a377c01a81ef1e9e1c9c39587210eca086c0f2832f1fa533de68b91d30ff632e42ea85d3088601ac012801919ee37bc6ead1a71c9d33de3fd8d1723a632e42e985d51baa33dc2bd80e1088601ac0338021003205640aa86e7067a068c37e91a31bca11246b58e1f1bc5379607080671ada379470fc1b51a453756221806b004a00646f38ded0ab6108c20f818d1ba937b66d884491b59379e6e084491b8932e6221806b004a006465c8de71b8e37b46f7c55b0846375420f4ded831a36ca6f3c5d71a39375633391d8997333dc0358067004200640708cb91cce39646bb855b031a06d40ac8155067a068c6918dec997333dc22184491baa175c2bd80cd019603040108019004637bc5b98e51031a05647ef86fd067a14ac259866b1bce32e43f5828d04ea0a5c14a8e1e9bdf009400c842320d2107a6eac0e100ce008400c8e691cba35fc2ad818d036a3ef40aa8def0346348e7f48f4e99ef110c0358067004a006467b855b0846107c37186670dfa175c2ea8d1d02f635dc2248d7e9a3b37542248dce99ef01ac0338cf7089245e267bcd1d19ee35b268ec5d31ade05ec6e34cf782f637125d9c64d0a591fee3fd8bb300d601945d68067199a474c67b87f502f6337267bd1d3176601ac6918d1b0ff615fc0ba806b00ca2eb407291a900ce33340348cf10886009400c8fbd0846180c67b84f10c9a21a23fdcbb300d6348c68d91a915d2347422185d50ff616248f147fb80ca01ac5d68067199a475c66e47efa352110c0128019083e10842c487ef09ee19343fd4d2380d62ecc68e85d31a2f474c4364d118a7615725d9cbb3088e474c2218d171a2247348c44d118892019c6678d091a221fd40bd8cde9a23473c1be82751a22340a68bc4431766111c22491cd0af647946918d170bae478a8f2c57b239a174c68a91a30baa1bf25d9d1d300ca))) (q (q (ReplayFast.packedGroup 6 0x184436b8d511b4a387471d81bd01c20b042668f4c8daf01ac03380e3057609243ba8ef51dca1ccc39280730dae34e41218c868daf45640bd84cd1b951a9637c85a700d6019c02d8d751c7a37342ec81bd02f61f643fa8e510b5a1ffa121c297012501c603780bf00d637040358e4b1a26063403391d71ad501be05f8067088e1fbc8e3887d0fde05d42248447017e1a943f78447017e019c0378ccb02f6336a037c87d0bae1b5c3f7807100de05d422380bf05da2e8c121857b23b1090e22380bf0fde05ec0348d9905da06f4268844319ee370c04283d304ea090c6d14ba3892201a4033805b1a8234b40dc88470966321413782751a6e1fec6a7487d8fde05d42248447017e110c033887d174605ec3008d6c97473714300c0cd0182180429647ef8892111c17684d1017e110c06680c100d601a4032805b0fde06f45d191bd1bfe2e94296917b0d7244ac716861701c633447284ba58b061ff25d1c443017e111c22487fd031a160c43e46a58d4a3452300c6011fbd21f68e691891a291fce2da87c50eb91fbe0338d5b18a6332a36bc449088e02fc1768443019a030403587ef0dae06342c1852923791fbe26880cd018201a4033805b239a34546658cef0a561ad40de86b917ee336c67e8c7102f6020472846d78892111c05f844300ce1a246b691d71b891a962248447017e019c6b68e4f004200642e3857b02aa05640d1833d1b8a05ec6f246898c0213fe06680c10dad02fe2218025003213fc20f857f0032110c01284ff084218243068bb300ca107c2ad8557017e1ac417685a7019a032c060806b00ce15ec2bc85290de21bd4352837f0fe6193434a87ef17622e9c5da86890d3621f23f7c4d100d2019c2248ccf19e633a46818d25037a07bc07187e58576185c3f28f4c8d4b0bb42d3806b00ce110c012801909fe107c2ab85790db2156c210860d06851a260348065174a185c5da44ff88862ecc27f818d0ab60064012842305da1cfc05f86890fce1fbc61386a51745309e0338065037206f45db46a589fe156c5d9818d0032009422184230e7e1a243f387ef0e121a9405f8643175e033406580650d2a472462e80e917c52ebe0348065180a03a45e74ba38e121c3413a85c7004200640ac833d09a20334065806900ca016c5d187470f8a16e4321869506da39744408baf0c2e1bfc5fe4baf80d2019c0328c0917962fd46138be3188207bc60b4ba38e12008400c815917460db472e4ba384ea03340658065205a190c34a47ef817e11245d984ff0042156c00c818d02b20cf4012844308460bb439f82750d4a0cbc2fb84d100d2019c02d87ef01c206e43fe806f02f635146aa8d3b057607bc788876d04351fbe17680bf092213fc2ad802100322ecc0c681550346056419e84430e7e171c35282750fde1124268806b00d2019c6999165193a369c0de84ab04860f4c6e847ef88921344035806900ce016c040803101b2024439887370eca1fbc69991651b4e36445cfc1bd0ff51fbe034806700b606e40f287c702f6351415d8d5489ff13fc1f5844f17660bb405f84ff173e06f4268806904ea1fbc5d184b1095633cc6818d21010a0f4c1214ba380d2016c63b8c6718d6128c63a8c63010a05ec72847ef89a212445cf81bd04ea01a402d808101b21fbc251826f175e33ac66b8ce3174605ec7a7919b1dd12ebe06c8031010201a402d8baf02f639440398ce10e4e0a5c3998092975f01a402d8cd50ff6334a5d1c05b19ae3404671817b1e123df47a747ef8fde340a5cfc49100ce333c2588c61198206e45cf8275198d2e7e0338065173e03640188069198a016c3fd826f1985090e15d80e300b63944788806f1e1e040c21b801104861c623f9c3c10df91fbe06c803100d233cc02d87fb239d13fe17680bf09a22ecc03284490fe61fbc0328baf0c1a2e8c8f08067173e06f4248805b09fe1c7c07591de8e3f1c7c28344ff89fe33925d7c081010a2e1c2558bae99cb01940348ba503de47840338b9f037a016c3a387c50b723d3434c80cd0196019430886770d2a2ed23f9c0bf08922ecc03291e105da019c5cf81bd00d22e9424884d108861fcc672869909fe194c308826f207a2e8c21b81ef001e3d32672c06523c2019c5cf81bd019a016c5d080e90a0e1ecc3df90e10f8e16d45d780810b2245845c347f3817e019422482ed0fdf17245d040bf97660bb403587f31bc6346c05f85c919b902fe0358065175a3f4c0338ccd037a131c072806919e2110c02d8025003202fc7b28f110e8e1ddc3de87ef0842124428386990ca61844137824903de33923f7c60d19ca3be466e40bf80d601945d68fd3098e019c6668443004a006466e817b017e10843f7860d0fc633fe77c8ce4817f01ac0338ccd00ca2eb40bd8fd3037a03942d3805b092202fc63984ab1a321694870853d0e4a3ef47a78ce4817f01ac0338ccd00ca2eb40bd8fd3037a131c072805b010200c47ab80bf19fd45e63a387c50b69414e0f782469fa701a40358cf1057633fe13a8cfe9ecb03340358081010a31cc8b08d189e2b19dc30d4edf80d6019c36d86d50af1378e2ad83eb0aaa2162683c67719930e4476a47f388861fcc3588d1719f51fce221806b17660bb42d380cd0182019c29484a30e7e333468c81bd099a33242ab85a50afe01ac0338ccd00ca2eb466e817b0fe6) (ReplayFast.packedGroup 6 0x594780876308862eac62780e909fa07940d181a517ce2e5227ec5c909f92f9e074806500d6019c5e181b501fa05dc0b2875b0f1e3a940348c010182016c00c80a7051e2fbc6088be7054613ec2788c1f0fc60aec3a14bef80ca01ac0338bc3036a03f40bb81650eaa1e040348c01058242c25d5c0cd01822eac2964be781820064053828f00d201ac0328c010546307c15d80e705e50bb60d282ec975b030400c82a5014d2eae032806b156a3f7a5d2c08303ee1c52432c03905db036c0484267834a3fba05fc6db0ab901be05f806f04ce0bb4432844300ca2e945d08cf502ea2e26688858e90cb033413380c108860bb4296806f00ca2abc7ef42ed80de02fc035806505da30b4615844518610bb605f806f04ce0bb4035806510fa219462785c910d9219605f806f1712063422182ed0b4e01ac03382670b1e15642bc86f1174e21f40348065175611142e48bff1896185c4324bab80d2019460291c918b92e9e06680cb0d2d21f6035806510972f645ef844517b520ae2228c04902f2e642228b928c0330742228c2284cf01bc05f82ed00d601943008267102e2f6c0328bd900ca20ac13a8bd2905720ac2eb887d088620be37e88138576019461384d10b4e016c344881319ee43743088bdd207a3c22415c44500ca2f7a40bc26700de463a133c60100de02fc176844300d601940dc8267155e30b461584d1088a0f3c61883bb102e12945c8481780ca016c04080db0e8e1a9616382c118520e1460643bb80ca01ac61684d1019a032c3d484370c22185c40b8c3484cf180403780bf05da110c035806510fa0eec5d6806b00ca310c3528b95007a036c0dc85a71056175c7ef82670df920ae032806b172a310c2ec8c4f0df21c34384849904de12fc13a884b105e0ad460f82eb10211a96032806b00ce2f0c2d384a50bb2313c38684c701d209bc13a8bef183e07bc60b8c391cba0db40d78ba6894b175c34486fc84cf033406580c100d6019402d80230a56124433584a5051a313460884cd05823d5c1498295183e099c5f743bb8af60eea344c6f9019a03042598bf70a550eee17685a7017e01bc41586f90bb201941dd8bab176a12cc3528b868777063417685a7017e01bc41586f90bb2110c03283bb0d1212cc3528b928777110c0c6806f05da1804010801902b20ce42d3882b0df2176426881b90196030401183cf176a146c33584b30fce0a341c48be5108e0eec187484780ca016c423874721ba036c5c748478576211a5f2c4d10b4e1ea421b861110252ed622180cd018214ac33088369767019c0328bc1176311145e3482b85da169c76f80bf00de21f430086fd0bae2e24010818d003215ec0ac833d0c1e1c2426881b910562ec441b482b8886019462382750ca603a44158c1d0c22334241bc443106d2ec605f806f10fa1bf42eb8b890042063400c857b02aa06bc25f482b88861114074882a971301948d48bb090fb019401080190dce1b94550818d02b11a9606d8081017e01bc30082ed03721adc26880650d4a09bc13a8bed183a07bc01d91710856040a352c2ed017e01bc300826f088a036c04081b909a2169c22180cd01960304032802304ea1a945568c2317ce175c0f78fdf0dfa14ac409866b0c220a347a688478582302a352c3cf088a036c04084d10372169c22180cd0196019402d82bb0e8e1ea421b86110c2e204c15a86a5052e2fc45fa88178d521a52409c0cd01821be437d85d91fbe14ac33386528d6f110c06680c100ce019402d8aa317822e24222803d01b62f1c7ef852b04de09d42488bb90ff62ef2352cedf0af6183c40983f9102d180603780bf05da110c035806900ce01946008bfb17762ffc26881bd088a30142eb8bcf00e301940348aa9019a032c060805b00461bf47ef852b04de09d4248866b09662f945fc828d171a010c07387f123b501be22180cd018201ac034806700de01c422586a51c0233c46a18e15166e063430085d71b3605ec37e8fdf0a5609bc13a8491096632e46fc46a580de01ac352887d0d6e175c4238b5b0df92e9e010801902b616240a948478bae01ac4238ae90df9211e0c688468d6f21f40378443174e1adc0358ba519b91ade03784430d6d2e9e066887d0182110c29686990a5201c401b806f05da01ac02d80e103722e9c8c0917b0d7201cc72d91c10e4a135416487e30f8d2e9e0dc80e1019a0304294806b00ce016c5d28ccd02f63f4c8bd8d1f09aa01cc39290e10f8e346404091d0974b0634300487d8d4a01c4225806f017e0bb42d384430196032403580671cae346c6ba8def031a06f413782751c7a21f42c785591dbe15e430786f10dea194c83383ad1b9a39945d1c3490fa121f615d80e300ce01ac6ba80cb019237342ec817b0fa21c347758347075a39923ffc17b0fdf3fa403946d78de215e2352c071089601bc176844300d61b5c3f786a503ee07bc3ff826f1bd51ffe06680cb018201ac01186af0a5609bc335828d1bb91fbe0358067199a346c67b8fd31a32337404284cd04de33fa36bc071006e112c03780bf05da110c06680cb018201ac033805b004646f46ae86af19ee06f42958e55230236b43358085099a03841468e2105823bda352c18d00e200dc225806f05da110c06680cb018201ac033802304de09d435286af19ee14ac248866b0cce12cc14686530fce)) (q (ReplayFast.packedGroup 6 0xcc02d81ef0ea212ac13a8dd11b4e02141e990b71e3110ae0f7808101b23d3c39287531dea439c0b2842b01720922603c0fd18152eae15d8b9181ce3bb21ddc06f023246441dd47d98af6468a352c491083d0eee5d58065077630c40f584c500de019c5df80fd023206445ea87d9036a03a47d6806500ce2efc0da806917f6016c3528f10877701940338bab00d22fec0f5806f02322e4461583cf180e1d74752819117aa1f6460c85d3077630ca60cc06500ce2efc0da81eb00d22fec22180cd018201ac02d852d22f646bc35c912b1832134c0738742980f01945d5806f00ce2efc07e8bd5036a05920b1c039010203f40da82ed01b61cd43988f010e2e1f1c12081629723301c248806f00ca2eac2218aaf18222e4401c8067177e03f45ea8c43836a0bb4620cfad0e69304668b80cd018212c42948bf5a0f214aa5d5cbf501c2038c6d08bf501c203640f58447088603340608bab0d7214ac64984b11b552eae0358bf501c237b23a8c0c1004a006421080ab175617dc14787510ee208625fac06f006601cc6088bf500de019c392875303d611246d88d61187306d4612c0fd02c92fd6032806f0232019c0c884430d621c9c39981eb089200cc06680c11a2e33ec2948491096230945fa85a722f9309669482ed19012fd603787250ea603f45fa8db3182f06f40b24bf597ea01ba608c7250ea607ac223806f00ce356c07e87d31b552eae0608025003202a420f81a318212e5614b81ef05763e143ff83af0e6a1db43bb90db048e0cbc1a3837e8fff0a5c04747ef837a058a278c2bb01c630921f6c2eb077107ae03581eb1b5a0fb413a8da489df06ec8ea43ed80de01ac03381eb1a5e03f40348d9b02322e5485a8f1905761c943bf8753203e36dc1f68c99070a42cc6cf43ed80de2e540f5806b1b5a0fb40d180671a5e03f408c90b500d2366c78c87250ea6407c396878f0576038c0608019014e0a3c1da82f087db01ac0338d2f01fa046485a80691b363c643928753203e36dc39387210e961ccc0718033088604c42a684ef1b9a13c46e083f507da024464c826f1b1e439c04287df094e372a278c06b004a006420f84910962024464c44ef80d201ac6cd8443004a0064276844b1bce3ef42118d8f0bee07bc10c8291070a367a0f5c06f172a00cc221806b00d2019c070817d175613bc3ff84f1017606d46a18d751aa2112c27e8f191ad61c9c395872f0e421d943de81eb0fde21b42c487fc8fdf019c03580691a86009400c8fbd083e108c69c84910bee07bc28382eb043113c65ca806f02fa01ac03480670fde38546ba8e3d01fa13c23f7cb9500de05f4070803309fa1fba608c54d02611ffe2778b9501c201bc019806b00ce304427e82750ffe357227ec5c709f930465d58b9500de019c0358d75181b03f40be8c0b81c200cc7d84bf581fa3eba277cbab172a01bc0be80e1018201ac03480670032068c0d284ef1c2a35d465e81b5014e0a3c5fa8f17054637ac7138f4f03de0b047b54bf580ce01ac6ba80691c2a38f46068f191dd61c94732877f070a42c471344ef80de06940d18b9502fa038403580c100d2019c02d8019089613bc6ae8d43190e35ac05480a709560a3c13a8d731aa2303404284c31e321c9439687c70f1e073417844ef834601bc5ca844b034a01ac0608069003213bc7008ca71c1a02a40538275095612d46fc8e13010a130c5fa8bad070a376c70582bd1df12fd613a8f1a89df01bc07e81a3172a06940be806b09de32c413a8cab09e33ebc78c44ef819200840d08bab172a01ac032806f0232030403380190152029c33584ef1e2e09d41a28b5b03222fd48d386fd0fd2175425585570b4913be2778c0d0182006405480a70cd6032401081a1036a112c0be80e100d612ac2d08def1c6e399c37e87d10b92131c77583471816398472e87e289df303406080190152029c33581b502fa03840358443096e1ac437e8c111816131c27784c9098613c47358e6d0baa1a9c4344c118106021471283851dd6398a606c06b05760b1c1608e35070a3872605c1b502fa0384019805b1ded1ffe0da87fe97eb2eac5ca806f02fa0464035806700ca395c0c884fd0fe92fbe0da80e10ffd2eae5d581b500ce01ac0dc8d770ba6019c0358afd17cf110c8c44bab972a01bc0be80e10066110c06680c1175614a4296849117ce2fbc5fa8fde97ef3ce478c4bf58232110c03580670dc61ac457e8b6d15a206c407e81a50e9a0fe44034bef819a0304221852d0a5205f4035806700b6129c7ef8afd16ee021435c86a9169e2df42678e5097cf033406084430a5a01ac0348b371fbd2eae5ca806f02fa03840198bab1f6e1d8a5d5c5c7172a01bc0be80e103ca01ac0378b95175606940338c8701fa01a46538cb102fa0384019844317ce345c65b8cf704de32ec0398ca30fce0f44873872497cf01ac5688cfa9757068c06480c10042006405484a7203a06825cac06b00ca01bc2218067156a2f0c07e8bdb02ee06d40b28f010ec62eac5f38c4f17de036c5ca4bef8b8e01940358067178606d40bb8ab503ca06945cac4a517292f9e2e3806500d6019c5e181b501fa05dc0b28f010ec61d743e28ab501920304010801901d207940d181a5172a02a405381a10cd6164437e85d518a2131c2da4bab80ca01ac0338bc300de2f6c0da80fd02ee) (q (ReplayFast.packedGroup 6 0x2e945eb8601870a2f421cdc03901fa310a0b1c17501fa110c034806502c630445cb8b8b171a0214265827507362e3a0b1c06517be18640328c55099602140348c0502ea03f41cd40b580e2110c0128019016a15fc20f40b5905601c42558443016a10ac032816301022e645c584fd0b061f8a0b1c0710956124422180b508560eec0f5806f02320324032802102c62f7c5e98b8b098a03ac30081bd17c216840d881a08c0300e40328069179e0aec02d8f57052e1f7a0b1c0710956124422180b5085605d403780fd03d601a4032816317322e345c784c507370aec27f43558b4206820b1c1b502ea01bc07e87e0816b128c6284071885605d403780fd03d6110c06680c100ca20ac1aa839b00e218040da80b50a521244253816317261f860d28c4110c9058e22180cd018214a42538491036a03f403283cf0082058c26987950e660bb48bd8b9c82c703340608529094e06d4034806502c62e345c782bb01ce460a0b1c0cd018214a424881b500d2019402d80db02c6460c5fc82bf22f630223edc6d10ea31b342bc40b582ea0e6c30080fd0b8e174c2c487db079e010405a88370dc62ed467d40b5836a019424884a70ea202d4268826717351d46034806500b61d445fc8163171d1d460da80fd00d201940738267171a1d445cd47db836a01a40328bff183a312415d80e709a23bb2300c44300ca2a9467b80cd018233ec8c3407183d610ac1aa839b10560eec0ba806f01fa01a4032805b00e2180426583d30fb62ffc5ec8c1d186e0aec0da80e723711f6e07e806900ca016c02087db179e2f5c80f87550e2a07bc3efc26f17991f6e02080fd00d2019402d87db18362fe480f87550e2a07bc86347db808203f403480650fb62ff415e84fe8fb7039c0da80fd00ca016c15d8f111dfa1c5c1a481ef04de2faa300c44300d2019402d8bdd1806308461d81b501ce0aec1d883491e6e07a477e85c709a645ec62c407183d610ac0ba806f01fa01a4032805b00e22f746018c45036a0f3c0208795174a0e1460944ff836a2e42038c1eb077610ac1aa839b105605d40378443019a030430080710a52444c25e4071873605d403285d30bae162403881b5037a2f82038c7db0dfa0f4c2658443019601a4032802309fe1244812828d0fbe01c45e78bd310262f82038c4cb00e20f4c265806500b6058c4238be517351f7e034806500b62ffc5ec8163172513fe22184fe8fb7019437d86e3156612f441b4601899603f4221806900ca18042e984a515762a945548aad0ea306f45d546018886033406080650a5a1d440da87db0c02039c5568fde8fb701a40328fdf15520aec556475180ca2a947ef460189963bb21cdc39b010a110c06680c100ca180425384b3156e1bf425286b50a59180622180cd0182019429487df0b1212943f083f515650e6e0428081088603340608065153e2e5c7ef8cf719f614b21aac1eb08561d44032882b0c020eec43e80e7036a05d403780fd00b60d5434c839b188e0f3c0208c070fb63cdc3ca81e3174a1c540d181a5182a07bc40b8bad17e11f6e03280830fb630543858c3d870a0f22603c065076230f48ad8065188e01041e781b50ea203f402d87950e2a07bc85f47958eaa05921cdc1eb08561d44032882b0c020aec43e80e7036a05d403780fd0182016c00c8445098a13f41cd83b1186e313c0f281a3070a303c04181a50e3e205c24880a88737039c0da839a86ab07ac2158065105618041dd887d01ce06d40ba806f01fa301c1aa84fd07373cdc0f443558ea20aec43e80e702ea03f41aa901f06921d6c3ca839a86ab01946238041079e21f43a88c3d06fa06d407e806500b61f6c1c28355182a2e9479f4c0780ca10ac41581eb0c020eec43e83af0762301c26283551879301e032842b105607ac300887d0762301c40b87510576039c0da817500de030402d8019189a111427e8c37189e07940d180a7051e0e1460781f718a70a043c290e8989f06d407e8f36989b21f41d887510576039c0da817500ca30f48c1806522b5301e0f5842b0ea20194415860105760eec43e80e7036a05d403780fd00b6020401c81a51e6e07940f184fd075e0ec46238c3d079e0d543e381630e920fd4098435580ca2ae406580c909a6134462e8c5b21163e3c314862306aa157c370482b84ea0eea3a8c06900ca20ac5ff442b877605d40f5806f0886111c3a88c070856304462682751b4531360348c111b322c3407e80cd01823c643928753182e371c619c5d3230d10ae603875103d6111c0378033077605d4221806908563664647826f18a203646c1849104ea315c6c9442b877609d46038751077607ac0378c33085603640718c908857110c62884a3092205d407e80cd018210ac78c87250ea6305c6268c4f193e1a642e9852c98a303340608025003214a42c4841e989b3c64393873300663134049442b806603f4648842b04de361a627c03301fa3c6415d87250e5a1e3c1798c4d193609bc04283d321ce3232626c0fd1e321c943a9901f006610ac149826f1b160e146c24c33980e07ac223806f00660eec0ba80fd192e10ac1378d8c980f01bc0ba8c0698231ac46084c19810202146544c0b857e1f1a3a8c1eb00de0eec0ba8c070886111c224803301fa01ac0348de71b3a1d4464e826f085636423a8c75104de36423a8c0691b3a) (ReplayFast.packedGroup 6 0x219618f8388908f05048a24811815201444084837809e08f2417c6470ca21102415c3d90ab9205e30b8712902b1b142cd4813902202ac05780c70336122a408c01f009a420c24647ff89d20b6406a47fb8bc619723fac085010619742f1864311051fc608c833686c70c941b147418e82000c00783528fd71f1c3f4c00f085d1f960bd91d48fc705f401990208fc3138c3efc2d90d211c4e81b87128fb313a40e485c48f2f07dc3cb47a180a6056a3cac3fb10911dbe4c38a170256245a3b6ca5d07f6291230cc0310c311da603280ed1d351d3e0c3846d22d11d360f782c7048d1d2607690288e3b23b447883fb11dd1ade06f84c91ead1ac63708f990d5f17cc016468f8e161af2346c62b22cd1a260ff8eb68c33036486080728baf138462f45d5821e3c8227ec70917e5129601990ba88d3071c1d6442b8d1a034c34743bb85460e6e02880a684cf0f3c262901b0e6a07ae787842e8207012c234807e816b0c4c365406f8c2e45aa00bc06700ca005c0f5810300de2edc22184470856033406091870892019c699406f8206019c00b83bb03d601bc221806904ce00cc223844902fa10ac1cd8491016a46246a28c8904ea0bb45fb8d54816b0e6c2218447085603340609187092205f4070844900ce0334064806900b602d46a284ab04ea35ec6aa808509960f4c15d8f190e4a1eac3e38479037216442e28d7e8737110c0be80e1089200cc03380cd018201a401280190a5202d46a284210bee183413a8d3b1aaa07bc7a787270e661c8412082191f9a3222133c065002e019c081826707362f1a133c06500ce2a8c5f34241834a1ffa081c01703d601bc22181030482111c21580330ba6175c2e38067019a030437e84a51a2e34b46b78c8501c205f40dc86af1ef6099a215c0670d622bea120c10300ce019400b83bb03d62a8c67d85d300ce01945e48c27176e01a45dd8aa30886345c34486b68207005c0f58443016a1f64033801700ca040c5e38443077607ac05a86b104ea2ef40348bbb04de2ee40f786fd01d61314032806700d22eec38485d51792309c12086110fce45c2120c06500ce01a45dd80cd01961a543f28bca8207110c0f58017016a019c1dd806f0232032c03480250032008c01984491a8a34cc40180e10ffa16242118fbd0bee34ec0f78f4f0e4e1c8410c828f04ea3554148828d1a9502d60338bb3088e11246b640718dca163a00bc06f002e05e405a4017802e01c403783bb03d6110c0348065016a05dc08182410bae174c5f08aa504ea2f3c4178bd2848301bc00b80b502ee21f20b1c57902671bc432941038232110c5c440b580e21ff200bc07100de005c0bb87fc802f0eec00b807103d601bc3fe84430d620334060806900ca016c0bc8bcf17be345c608827517162f4c01c90dd19f614a42488162802f01c403780250032005c0bb84fd0fea426c038806f002e05dc27e80e9036a03f408c80b5082a18340b28f010ec607940d190810fd102d6037801702ee01c422184fd0fea009400c857b0845005e0f58449088601c403780fd0776046403280b5002e2e2c13a858f17a615340758133092212ac83e8bdd010a0f4c3ef81eb089201940348bcf057603ac1dd84c500de03f4221803f03de439c12081030f661a640de8c3f0a0d04ce0328069179e0aec06080250032108405580a90bee183414781a3179a00fc0f782190ed21dbc3b68ef50e9e1e2c123813305e20d1c19783af06fd005e05a81eb077601bc0128019213611240328017007e1f7a00bc06508922e2c2558bdd07a612d40348bcf08861ac427680fd085614bc00b46018eea091a215c08500ca01a45e7827517a60aec83c824180ca01a45e7805b0ca618441378241179902d60f5807100de0eec01c80b5085615ec2248443004a006430084210c121c72300c06508922f7424a808709da110c25d91b504ea1d245e9442b80de07ac1dd807100721864300849101be112413a826f00ca2f4c0348bcf010e016c5e682b508551d26224806500d22f3c06f805b233a058e0b187de8c03186430081eb0776112438ec01908860094210808700ca183413a8bcd056a2f4c14b881509ea204230cc0cd004a12a4244460180de07ac1dd80710af602d2215c2970fd6058e0f782bb04861fec39a81611eb902d606f8039010e112422186b100d2019402d80250032107c24880b502c63ef45e78bcd21ae175413a8be1173e2f4a0b1c4430b1d02d622191a3004a006420f84ed097501c60f5806f077610ac03880b502c61314276806900ca18045d78c03010a186413a8bf88c3301940348bcf036a05d407e8eed057a1fc41c28bfc8c03160c0f5806f077610ac03880b502c615fc00b839b89fa21b200bc443098a03f406680cb00ca016c5ee808507a63ef45e6803f03de005c3d490e5086e3d2c5f1424183de1c720b1c17501fa110c034806500b6009400c8163010200e43008c55180a2f7c26583d3036a069406d839b0922107c2a6813123061d243a9871104821f5a300c16308860fac0ba8c51092209d401c80fd00d201943008bcf1806036c17684cb07a61d3439887ab237e11e2300c039010e03f4221806507362f4c5ee90dd0576132c1e98619037a06ec5f08bd70ba618043d090e522f62f8a300c06500b62e94300461980b60e6c01c808101fa019477e87950692))))) (q (q (q (ReplayFast.packedGroup 6 0x44d454d4c3f860a0ad2601c9c7180626da60acc15178a135c24783e7104530f637583910e0530de1f59146977b222c4db49af851209f44d78bbd14ff29fc2048c15184303342474a7f8dc6029453f4c15881210645ecc197005926be13e8473135e2f625dcc647137126be239827d207e26bc82089ac94df1bc431e4a6ba08229ac8388a6e934b205432e485b933626944d147518ea209f4239885b14c629848388a6490b72ee43a8830910b609f42398c37182a41c432e89430bb61b14363812b184130ee1c58702986f29d46088940977311cc13e87511771309e0e0810f0341308619a855304160fac3074c1b982229ca42dc751061209f4239885b1386298460aca73182724fc608c533106530265418c079536222c53949a5934a26a2601c9b1172e27225f2d10513c92f8e2718be1a2ae123a52fc1dd035920e61808838934b26945cb899c90c724f40958a5e8ea30c24431875097bb00b41968bd18a8e1b82431c4e308fe143c1828862911714cc89a486390e611cc35e870910c612fc326888a924326bc480897d136a27144c485a903ba34745f0488b810e222a457c3ad0a8e05bc83d488b84fa24844454863895622bc15a805710c529ee53d8a829793183c1528a7f9fbe12fa53dc5a914e528262d4918493f316a40ee85cc92ef26bc480897d136a25dc4fc89c493ef03ac7b34751860a0c244fb848f005206840e083d907ca3abc25f87511fbd27e62d481dd072236f24fbc309091e007c1ec83e710e609f42398087054a129c8538a7b141e24864fc904113ee282452990471241282682b893893ef27f4504906f13ed283e38485d893f327e45078923208e2952507d057127d27e64ff8a0f20de27e253dc27d17ba1c24445c88b17b241044d689bf110e26ca445c9a3135e26d44e288878a6643ca439c70b060e30f2347c50f09c61a3a184c19b061121c602982b48cbf178c33e865e90d307e4307486786020ad2431c6510845216e8208a9120e22a3a42ac057097d104620884be908304ac882483382561542412c419078308e4307430987820c223fbcd051a1a1bfc68543c1904a0a240cf848107821c2424184730fee20ca407c5550b0623323fbc27d0fee221c820907110e6005c32788408fef222c40787f710b5214636383329067207c016851d013a2f42412c481090609f42398829103e147404e84bf104a0fac5ec88330d8a153a41dc9410256298a402c6771da92006183868e8783168c24086fd100a454c40f430990020f04240848304fa11cc184882510ce21c441d907110d120ee00b883b0a2e41aa412c289033e20940168419097d0c26144819f0902120c13e847310a2215440f802d0612218c52a892f025629ea184c51f061212fc02b82b494f72f1c43dc20b066d218e8208a7b20e229fa428c27d08e6214242ac8672082218a418c12b06650f0640083c117c9209e0958336904708bc30747f7825621542a843c18782120424187f7104a209c4118858904f030429686bb10712096144819f103e00b407b82390569208e3fb83c10946120423985170a32190440f88231792082c19b812b1015208e41188252266209a3fbc289033e0f0424084830fee20c429680c117c520c61e087f7090209f42398519103e221c820887b20e221ca3fbc4ed090209f4239870b0a3e207c3fb8bb710612f8e5f1802c97f30fe442448af8c1a0ad242ac6c50cb9214e18083c2907308bc15a482183ae22ba404cd0919b2172468543c1897e1204241827d033e0a241e0885310722fe21e0c289033e12fc24183c1081e10643fc802c900f04ac2aa47f9802e21121e0c4bf0902120c5fc8289070a067c25f848304fa11cc2088bf1005a0f04418882117ee1fde403904110110f0613e806700ca21541e0919103221fe482087f690ab0ad413783c29073106401680171071214e239840f082200b442a904110a52fe6211801900ae2f1c40f4bf782562fce0ee81a6906719742fc89ba904320848208824906320c4820883297e304240ad4beb83ba28425f3c6510fc12f9640085a30902120c0cf82890dfa201440f802d17a22f8e07b822d05692f4625f8057178f0c0c15a48058d9a2f1a400c4810906021c25584a7014602744008805103d21464d990411369207e143819d01a9201640f880520ae2142400c2a510022f425eec6bd05b23cc25ecc99f2082268a5e8c27d08e6067c144802d10aa41044298bc99dbe183a400c2a51002183c103819f1dbe00b2400c087179220025e6c55117971b241994bc984fa11cc143819d01aa2f2482b9041100d2f2682b8808978f019c035857897770b643494801833e0a8c043827d08e62eec5e38bb90e162004144802c903719742ef89bc90032004823881a978f1af413e8bbd88e62ee25ddc2d91e452ee64e489c720e2270a5dbc1dd0ba12ed60728fc69767036c7f64baf84623f525d6c0dd1e090906073824097571ba478a4ba581ca45d25cfc08122b92e761fb913c973703ac8524b9980c2437a121c03b04852e5e339913e97271b948a84b91806a436a5c7c4d321c52e3606f8fe4971703dc86a4b89807240c250bc0df1ff5245e0748f0691df039c7a048ed89963cea441c0311e15175e0e285d686ab07141aa43bb81de0eea176c03905d918ee16e863a90fb07247c747d780be1f5a3e6c0d90f99) (ReplayFast.packedGroup 6 0x2ee61b88362920b24144e14949a1421c0a482c473120a24de771891b0c8a45244c5491b939219f44e0490588e626fc6628bb88e3b1c74530864d0e3a168c4d388f992be296c478c21121ed1c760cd85a3129223e438e891b11e6281432689368e3b19342d1819b129223c438e490186263e52478c473123a265449c471d91e21c748a348ff8422421247cc473120a23ac48088f90c7e331447f48f988e6240447c88fd132b0fec820849f052a1e524a4c64d0b46330c4a4812b12b2334c6e78a4092b304ac4ac8cb712cd25262398995129202343b7849f07ea192c4c44cc38c9a330a670c973198a25aa661ccc30b4633840958cd319c533a6298855099c7373c5214ce192b624d44b44cd3811a415a661c64d1985333e37890f8998b178c33e8656998726f42ef910d132d32ae82083fb1dc60b1424f8795011a022c0f88f8b215926062398999198619148a48980982b2404479891b126e2816108911a933b1bcc1b1497584221e52407c19b127d20060cd89388edf25244dd899507f6023424f45a3901e29840cd880f124a168c0cd880f0ede20046558c9708e625d453289f512f6295c83c86d30d9a1b3c371819d0712296c1d68ee30cde19f452e82510c7925ee0ee83b707720c441718cc5066125d64bd898d135225d44ce90790dc6267c2ef89839dc6450433e89830c8a26824bac1dd076e0c94896897493db0c14157497d85c60aba49ac5df2219203e3b785a3199e24d460a85a303361dbc400897d13da27fc83c86e3140a0fec4074c1588e62a0c83c86d30dc60e241c58a8d14920fec7668c14926b333c2d1819b0ede11cc49a893120f21b8c67149358b461dbc49a90790dc6334c82b80871909334e2398cd2926b168c0cd876f100224d2667c5a303361dbc40085c7126b333c49a4cab818a034c17d84890562007c05448018e160c1c65582af0562013c05480c501e22002667c30519210ede0ee83890716411c1db808705c60ac249ac76f0b46066c2398935199e29e44978a3b19ca26d2667ca7d199e28f249ac5a3033633845468935138533960958cb699c31dbc2d1819b08e63384671c939199e2472670cce1140e333c4f74ce197ee334e4de8997199f0fec24f8ccf1091334607880a8999f082c666c0870565332e3ca8cc7860a331610582ae998726444c9867d1dc533061f385f48edf19343b74cbd84160cc2655c4d709c61af2651c4d70911305624f8087182a0ad23b7c27d08e61dbc52d904114c11dbe651827d0b46066c2398cab0edd32e65e58552996f0fec2aa4caba08224d652483fb0ff71554095893e8edf328c13e85a3033611cc5218a8d0ff61974362854f0aa20fd4095876f0c8a24d2654c4f50935329e27a85d0994711cc13e881a993f0c948554c9787be137c2444c91845e0aba640c51b141d234e19283ab07111a3e2d1868f0612070c068848f07ca3abc1c486d9038215e2457c6e915151a3e18485a30d1e3abc0d08029065a123c1c480d3115d208e48189f913611a3e3858307055e0ac434782ab091e1b4c0148389038606822d1c309033a208c2d188d300ce01ac0658c81071241ec1d64c85860a0ac2640c06b00ce168c7344c59894e1acc15848d3861212040ce819f0906234a4d7c7a3005a028c15848d38f460abc15880a3043e00b2411c48120ce0c1c36982b10712129c1d088019e6220020b1c1dd03aa234a099c9af18b2293c144816318b62f1426b848f07ce208c4d78163149e31641448c5b178a135c24786e50afa31741c3813322ad317e09e802c98bb0a245278c59050e316c5e284d70a3e064c06a4c5b87b22f6262cc01f082e028c62bc48f09ae12fa62ac1d70ba131462d48c4f83ae17325e4c02d02a620aa410c821121929fe00f84170146123c28784be913703441d6480983ba226a0b1c289135e293c53f8e7702c62024542c6e50dfa25de2bd870e9013058c4d78a7f070a0e1c1448287149e09f454286e50dfa1c2453f880912ee11cc8208a7f149e3abc2ae83d9005a043c83d857f06fe29f45368a9113be281c2d48e46950b0a2437284150aba042401683e71791202637286fd0e1229fc404855d12ef0424490c57f02a5202653f8871149e3abc248828f09460f64255848f005a031c2718109021e24842bc907b0de215fc1bf8255101224bc54288d702421fda404ca0d127e07744048d951b5236c46da8c931b6604a403082c7037e1ada490c92112ee01fc0c7836494ff006c00f8873834203442474163870a1b944d78eaf10e63a1c53f80d10342006c08488710aba105406881a1021e058a60ac20b0bfd29fe2478029003e0f640d088710aba030c0a9852d031a12fc15183c294d7105c8314871881a21c4084855c9037206c4e149af8902120c0cd819f103e14f400c88710ff120fe00b883e90e310342ae858b02a5207e0cf82890a7a207c016809d082e12fc2ae80f710e11d46014801f02b10c263a8830914fe30544d7827d08e626945354c4986260cd2610c6c90b3530561448c15149f009461049af935e293c6248a60989b0e2c3824c4988e640fa471ca290b0a238a623c5450059293e527907f02322f32620c11920fd29fe1848751051209f453f8c4108e6310c239865f2082191c5454c43a0822a42620c3090ea229cc53085331882146c5e283eb0a9d310629984731506)) (q (ReplayFast.packedGroup 6 0xfdc2bd8ca912c9259e18481e111e2206a408c335102217f240dc6e520ce198c330866512d2290c046896711be162c5218473144a162440d4967824206aa40dca7d09ea1272409c3d90e73015421041e18c9a0c240cd81e10a7a067c40d89ad102626044b384730a7a3204248873912ca084429e88708e733b8c82082c5208e2fcc08c81290aba0fac5db884901be084485687390125204e184819b03c214f40cf881b13020c2429e819b033e25f44d681e1103611cc4cf89ef1402254c0468211093e0fac1fb88130aba27ac2c588b302a6075c4c8499f861214f40cd819f12fa26b40f0881b08e6267c4b28a3d0422023424f83eb07ee204c2ae8a210b16236c0a981d51323264464649ad8612066c0f0853d033e206c4b489ad1902281c0cd893914fa2fcc4d7c121134126b6503893912fa290c4d68a7c903711cc4a589af1902240c4de897f136e206c0ee81a70352046414a89b38aba0fac42449af920625fc4be8997136e26b6046904693531bc437048719092204419b440d8cc6103443885170aba013425f497d92fa12240158025003e16245e4497d89ae283a4acc08d093e06ac408c3eb0cbf04642ae41e183c21204241866506121b9483c819d033e066c099865f12b2281c41a881092b325f44ac8939101620424bec86d14fa20463d188108cbf1994414897f136e197c48148118cca20424bdc32507520e224acc66512f52046157880d841643da32fc9af06560eda0f0c66506121b9483c853d033e066c239895903c2284c50385df0cba3b8c13e867d198e282c424881107d6272c2ae8313224d0786239865f12fa267c4a18909127220348c285af06260e443758eb50bbe41042d686cb06660d3c1da82c1020205dc0f08eec92fb2a2453e89dd208242141c8827d041625f41d9499f83ba2fcc0908bb70b9a267c4d08ee30dfe0ed24d0c57f11bd267e52688e909ea162c517465f8dca14f423983250cbe09f4408899d076e250c662893a933b2a246628a8090230c9429e86e50de6327c37084890be6031c40881fc8cbf310c820865f0cba2a2c2ed90a89327039c3d7481190220acc4c8c53d0d1f015c029855c86130c243478a60930f0e441d9486990d20a324c1c9a9198a2682347c64d0d1e0c2453284731dc619f42d147ed875a0e22347c30914b5168e3238a5c86130c242d186630916135c50785a30612198c330866508e6260c2d183090cca1984331868f0c8e1fb2347c4730d1d0c2618485a311ed21a62f788689307270c6038a7912c6281451d43098b460c242398c088613168c18488f7941e135c47b498191ea23c449c496791e2254a4acc473137a191c48d8ee2928f015c21147ed88e61fb2469c67d0dd21c02184c64d06111dbe128899c86130c242d184730ede251c81f847312c223c44694947977a26c23b7c473207e29da347ca9112e6265452643098ede168c3478947061225624aec31107112566147847312b229f44c08a3c92b30a3c4ac888b130228da4acca6d21ea290a4a3c5a3061226f44cb89b1128b14cc491468f928a0c263478309126d25162398a91149a410413e8cca926f0c14897492387f6153a47ec0d300560a3247bc51b09151dbe3b785a31836270a475c28d07111dbe326876e8fdb3314540888b14e11dbe0d187ed0d1e1dbc09585a308e623ac4788cea91d743bc53648d394fa222c53648cd91a606823f6c5a3091a00a424580d1034606823b7c5a308e61fb449b876e8fdb11cc31f89c9198a27023b7c1a3135a26fc299888b1366160c3f685508b471dbc2d186630cc2199437c8473033623ac47b8a33124625740468a5904220a7c24e82e309da06ac4668a0f14aa411c82a89f291ef23ac2d1876f0cc2296c478866512bd23ae2d186630ede198423989a31352267c2ef898313191dbe2d186630cc21994239819b11d6305433186610cca23dc3b7812b1b9e256247bca411376334c4b348eb88e623dc47e89950b4619840cd893911fa23ac66988f691fb168c0cd88fd0cc6247247ec8eb11ee168c331866119ee290a47bc8eb0b4619940cd88fd128a251c47b847313030fec77190410d061e5424f849b042642b406f8fce928f23f44a28ce511d525162d186650cc6256a47ec5a30cca19844b448eb928a23ac2d1819b08e623f44ca86630cc2260247ec6630cc2264447e808d0cc619844c88473093e0fd43228986928b264c475c19b0b46199423986610cc623ac4a38cab1289264e2d186630cc211cc4c984730b4626e423991309373198c3308cf50cfa264e4c98995137133d64cc8995137d1c761898fa88b47168c38e847314ca2984662863f14b924161dc829f034a0cda47cc30d0789168e2d1871d1003269c47c8a608e3b20040cd871d128611cc49f8cc50c7e24ea38ec71d19022412661c6f306cd241640086e320ce24145098473141a331431f8a0a920b330c09588010c962fdc88289dd064a2412661c8011392270c2398cc50c7e2702482c6e30b1e150c8a1880f8dea43e2400c905101e24142d188010336240c47888f4920b168c4828cc319e933f662489e499ef08444134cf5825633ce5468dcf12dd33c65f98a8299df1a241b14bb98d122ee2661c5a319862412671d10513bd330e2398ce3198633ae67086452292255a671c47312d2330e095833706661b1c32e829520ad) (q (ReplayFast.packedGroup 6 0x104c20a83eb11e629e4539841307d616a45de8a290942021c0d8811917932f2c2cb4a2989f213d45144bbd882a292253cc6e30cc2419c5248a73141a28ac2d484f50942173c04381df0362050c47249bb8bc619f48518ed491ef26ec47988f714f229d45398673146e2ee627c869c94f30f9c47b852f09da29cc523c94d14e923de37186610c7e419c5388a730bc619f4875838b11ee29524ddc9bb11e5278e33989db8e0227563608596937716a432f8596933f1bd41b1465f8a621b2432f496d88ea3312479ca8911e6299a4a8c6db0bde17b462f855c91e72a0c47983e712a22a1c51e867308ea195c3628e7892a314bc2768a87129b19cc34e4869a13206bc434855d051639da49ec95d066123f623a907104fa0e241c5881090f7046443d48f391e6299a47bc659064a427a479c3e70dae2a0c4798475147923ce31f899c902b17ac40d46d78dc63f7c29743e78bae0cbc1f3463783360f9c53283e714ae11cc8378a50893b11cc89943e787ce25cc1f3881503362584239906e87cf103424e881507ce066c31b819b1d5e10342398a9d226623cc245848d01a200a41f283d90aba04640a18173220a1b5c4f148f38cce105447b860f0416421432189e28c6f11cc8378a750ce641c431b8657091a1b1c1f283d90aba046419a882b85221a7a31bc667082a23dc307820b1a22046462489d687cf066c31b86e30e1e1bf4333848d07ce206a40ac40d033612744798637151211cc40a831310560c4c333841511ee32f4307481593b620544ea4637a13218dc24588fd091923de36d88f68c6f10543338a4f2132065c43480c501a60a2c24783e50c6e267a40ac673102a195a479c19b0dc61c3c47986fd0626199c415c333091a04641f2882a91e71b8c239870f0dfa199c24683e5133a327c4ee48638d8e0cc2408c6730cae1afc381449d937612744088a6110c624f4479812b12da25444ec9105129927661cf90990dea2ee24b6cbf711e524f6408849d13762984546821111c7209c49f486392c624bc67b8a788ff70bac482449d937612744088a6107d61fea24ec9bb102210342398a8313b21274239893f12de29fc524449d92da218c49e8a47011a06b424e81d709ea238a53fc4f9011a12724ecca9b081a20444dd89211506199c5308a990dc627641d7893f0256150c82b81a7010e075c0e784bf11ca13b453f85eb0de2183c370820b064a33f253fc8851526450c33b9197100a279467e86a10b5a0e5c7ac49d9902226ec4ec8a6094b319dc34f49d9927e28340958cf09377066c490c811150611cc6038a60919b0bac34f481190222334490853d0aba04644088cf2907f42641cf8cee90231034490819b08e62a0c41f83eb082a104c40887c9149120fe490819b0a7a11cc41f8921081a066c29e86670aba046454c893f0356021c25f896f09da14f42ae81190d4626b614b83369023291c4b6893d102228a249bc3d9091923de20a855d0cce293c2f783e7091e042406884d7133e0682206c40d11ee24da32fc65f06652646108908513b125662d48704926f04cc2068921953611cc539906f15051036184857b0819207e0eb81a6881b0c24099840d103e14f437290670cca066c239883f949224fc4ac896e903f04cc4e181330612066c2068a49127e28345418bf3024223942c58bb709ea28aa408c4f52275103609983090a7a066c206883f0902120c32688110956207c4e188cd87d62a348db896e903f198c0ce87a3103e0ac2408c3090336067c29e88110cc6157425f804d124120461848133033626042768a83127e2edc50641e184222042099c1e111ee11cc09989c91047331432389c082670784099848d07b20f941848473104623342ae864d126e09f432390410cba178c54549378cca0c140d782b0919b0784099848b01a2123401481a0904719342398647119a23c46704133826626dc0f089b113920c242398cc51382208c49b8531226924de4c0897f136e26c44e485a90dca46144bc83250a822642411c309130225fc41189c8826704cc4dd86630612078453f8a4f135a24dc5e249ad8612198c37289ac937704cc18481e10a7626ea52ac9d713f60e4453b49bb930211cc4dd864d137e177c4f98a3314822044108895312e62826504894e94831b24189913513d128ce4b288ff13b927ce4eb88ff12c126fe5368a9114fa281c50489de93771b942398325132219342a088cd0bbe338410888111842259e5388cc514ed23365488cc51515150637985f30dc104ce18489810cc607843728473137628cc0998c590a82259c2ae84bf0232233404389f3140a41bc4df4a3388e623c43238ce0940b44144ee49f3a20a275a4dfc9431512297c50949bb861226040f0864d14da2a4453e8a0713f224e24dcc689071126b662e8c58919b042446649918cc6293c1928991032e267c73b80a1082e12fa4cfca6b005a0f6425f81af0ab9264626b848f07ce2e4a4c0c6e512fb198c833493798b60a2449b48738d9220422a0c53f0a8221ca4b3c6630956321240dc3251725078618486e508e614f40cd81e120ce1994331881b1206265c4ac894a90370c2429e81e10dca419c3308665033611cc40d88f5127208442ef9041102209f418990991211206e18481e10dca419c33284731036259c4be864519c125f637290670cca198c4ad847312ae) (ReplayFast.packedGroup 6 0x8a60cd822912e6258450489528453168c0cd86e7053a27a44f289d7132a278c4e889e70cc63f7c114429d863e0a7454d8a0d025b0e44096429d8336068c68a886504fa16ac3758895072241043828d0b110e02142d785ad0416217461e829d053221243ca86831a2d225644389fa8b570c7c0d18891112a284c53b8995134a11dc76385ab1a1e0e34888834304160a7414c88491a2f037401e8f129a2b066c1c58d0f901a342e18f83430232050468586eb1a1e0ed438281df1a2716a44684d0fa1de27ea685c8e91d86284a681c39f06d61bd41b145a394ca295c2d189a712be23c453045a394c20c7c0cd8a5113c6298c4dd85a299ff3cd42814cfd91fe279267ac7ab0e6133ce87b869f052229a2096ca0d076a077c09688e499df07dc629c2b918a533ae47889a699c32a0c5338965132a28f2669c6630df926e6093914c86c70c944dc83629997014c7eb4cc7a13a19624cac475132932ae1fd85550f2a04641058342991b077c8964c858b520e241c589d50e09317e27c85d098bb16a44cc49e38b52278a62dc12717992fde23982eb053e021c73888490caa0fac5fb89a298b30fac2fe4c578ce629a2621c7050d860cca610c21118070cc436385fa97ef13b425c4a698bbe1962527c05117b127361088330931311d424d4955939a255447f898894770fe48df4a1f824e08448a649c5824e44124cec04d02b102260cd808892cf0344294420386da0d02096c37b211d02263278089063e080c096491b8a8a1b82096ca4f025908a683791bf08e60fac25b412d8452246c52b891b12ce299c0968a3b223e287a096c91b01120c7c51e847511fa04b44ce491b8452246c5328a5114c2271423a8a34938b2e5c6628a5d0c7e298a48dc91b14e628ac88f8a48923702244e28a77063e263450e8a3707ea1b8c42f891b0a9e14c44dd86e10de229c24e2c089138a28bc88f8a4c938b16a44e2911f13de17340ef9185118e211c4e849c5942a11d44e28cc50c7e289a4e2cb97145926ae33989a385d61a824ccc1df0b99263e01680cd01960eb4432498d829608ec1a1498589ea41924c1c6731879218633888cc90b70a5424f478385d20b943a14717859a0e2229bc2eb0ce61a7a29ac4e10911088e1ba8ed0825b18fc54340c183e21c5c3c182808113193c060885b044603041148a6913062fdc50e89d714e621744308961146e29dc1fa84f50626153c2aa84a10b96126c36285350a6e04b404484cd0b5e0cc410682950e2e19643418f10930708a440a42238446030442dc85b130626c4443903f133211d44e24983931e261488f89aa90b708a44c6899b134611d442d863f1305088e0608222933f049c45f4815947a2ef45338e791505088e1148a690446267c1b9881517ee28dc50e88d107ea467a111c22914d220541118689064a0e145fb8a3713f6287427a906511a205b47af4223864a0e241c58bf7146e287411183f5101e14c42a74bf7910e40fc52684751535205651e8a2114ce2a0c23a83f5133a18fc40a4a6994a2295c5308a3508ea41bc532499fa1321a241cf899e947f14cc73c4a2388ea2692407c6e3101d259e53491bf147e0fd4511491b8bde17b45ec46378812183a060c19b018207f6333801f0142106447940c183361b8c3338a4f20ce08a40fe80c10c6e0fac207864313b2246c4b38bf7237e29dc5398a1d14ea19cc88b4bf793ba2a045de91ab1505259e52e8a5714a2299453089218dd219f449046378cce183c137826b0785030611480c107d6190c31b491b938627244bc89b71362246c37589218b521c0231bc38b033630848df822394ee29cc8758a708183293c1d081fd0326066c371866720ce183c3278643044603045ec854517ee3a24621847303361b8c3338a4f20ce18dc60189c28c6f11cc0cd89210c6e40fc4b34c4397ee12f41f4809b1f112fde76784b708fe03520fec1970326066c2f785ed03fa2fdc5ec4c2194ca29848758a5c977b299c2998a56949f41a4520c64d0e1d254650d8388819b2ef45ec40c181820332184c3091f3503360668a4f0a5a12da1f3c5ef0446183a114c9510836102c20a83e7063e053c1a1822914810f9e0cd83e712a2105453c83e712a2105431f8997138627244d8896d1381301e2f186710cb125460cd864d0a7615740a783e7180e254440d89c7138626c44e48979183716a460ac67318131bac3804c0787ce14ec2ae814f136d254629d855d029a04f42f785ed12a207f40648bf78b8a3b7a5dec0cb051929e64e189b1132e11d46014a4784de064240ac81514cd29060d890ed032e03040164a2989ee128250dc32b065a00b247bc5ef04112066687881891e7315c25e43e783360f9a449c3d9091121a623a906e902b2a1c51e8a2108ea3dba209c475172d0f9e40a88f307ce29dc209841507d62a6c36bca4d145e11d465443e787ce29dc36b8a9b149a11d454e91330a762a5c2ae85eb1036046452083328daf1b8c3309067149a284c2bf88e90afa077c6538a2e87cf0f9c33384bd01421b5c834870f11262544434907d20ea27a408c820b1891205647b8413082a23cc514881514f22ef42098a4709f213d450d4bbd882a28da53cc5a920de11d44f1841514952056371866120ce205451b8a1d13f613d4832857f11a120562d4906f11a611d452289ef102a46144e84a2991ee)))) (q (q (ReplayFast.packedGroup 6 0x12dc28a8a2f12ae28b450488728b371bf425985d88637270c4e3894b14120c6a114c95f134e23fc4e942038406066c2cd864514e614cc11446458406166c0cd8823033619144a28a3b1429208e4118645128a26ec3248a448c8b258451b8795042232ac4d8459b8406257c51a8a610336294423a85df0b3628641fb865d10b621222cdc19b14a211d453288fd1dc6298c33e864514b90a7679a850684070a741018a61138625bc10880250b06160447289b91455080e14e82030336009442f88690a3614542cd8533229225524b1c9710422271a4aac5df145e262c48089d9139d166e53b859b14ea426447cc67304fa29a2434c0250e1a066c2ec85a70b06160476389611362234450f8a1c90bf33ac4af429d8406066c012829d14c229cc42f851510d1217e0cd885f14e50a7610186e712fa0a74012819b1a061b9c4be859b0a661c34878885f096644740d8485f8a66009438685d90b4e165a2cdca7714ea275c2cd851512c5166e38685d90b4e305214ec95f12aa2992101c025033623e41018a73237e0fe42c08a2a840723e40cd802504061c2433190f10b3614cc42f91bf07d60fe414e895690bf066c47c8203004a198c38490f10b3614cc8df88f107d60fe414e898a8b3725844d8821110be2fe450e420391f2080c4b9914912ae26ec324896a8407066c47c8203131e14cc2cd8a0911e2271a4c7c8f9033626c4108898f10be28724c7c3f90bfd217e2c080248407009410191490b02255a101c025040613b428a885f12c614cc2a7859b07f226ac5164963a292287242fd14913d5080e4b182030dea1b9c0cb885f06da0d0419f8309035e455c7cc84b892c700944b1898f0a66153c1fc855102320d0c105903f17ee1604516498f94ee29544eb8a750dd642324b1ca131412284247cc8f914c925565048a6291f329844af80251412298c384866321e233aa439c54f07f22552434ca3b1455208e53b894514991b5e12c83668b3725cc5098a9d033629dc2a881190b362fdc1058211068627222a0c391205514761fc8a14845329844918a48825b19c467940898a3a143406a4025804a022453e8089004a04b454641e18bc61962096c089004a08a4548812d03c20c944ef819b14da16a44348a431302305454741e1825a00940448a910452066c53685a910d2290c4c08c85151e09f43398cc6825b00940448a91140e04b419289df0dd60e440cd895914d904b60128089140e2a4411486e510ee065c0cd8a6d0b5221a452189bb230a14ec545854113bd00960968025063e07844da8963064a26420f0c12d004a0c7c4db86df0452259418881e0825b208c36b812d12dd208e36b8025063e270a36bc82303361b5c1148025064a0c4436f81e1129e258443989729047009418f819b13621b5c11489c911f229e44cb8475104523e64c089e3138d07862ef81e08daf08a401283110dbe1b5c1998119186e157236bc0250452066c2bf831f1362263c4e440258dae00944b2812d825a08a2438c6f10dc21abe2f886ae8a8329ac64f8541005920fe203855c8daf00944db802504522a0c0a783430416177c29d86d68cbf1ef43b3459586e220fa202c3710e1623e2096c53b10dd00960128229025a197c4ec853b10e216a42ca8a4f042210142cb4a4f92de253c439c5a9182a25c44c0886912b5165643885a912f21bac2ca827d189a0e222cac5a90b2921be10888148cbf08a429d857f025a1b9401288730dea21bc2d4898f190a165c3448205070a1b241b480670cbe0ccc7cc8119149e06c24c7c5a912fe2664453486f90de2722439c2290a7604b401288730b52263c40a821112a646144a7498f92fe46144bc487384520094438c9c90a7621be40a821112e5205619b833102321b1c36bcc590ab916564e189790bbe197460a8475138e26044cb44058d8a21ca096c229004a14ec0cd89b112c229cc1088870819b19f453440258452053c1a08377004a053c1a1819304160d040cb822104620db44c7853f0aba0fac4248a0d025a2792012c14f06820ddc54d85df0b2a053c1a0837b068608c41108197004a0c2473b855d07d6101420386d6804b00943fe8835019a077c7df83888b2b053c1a1819b0416065c42f85fd07d6157429f8309844208c4016429d8cc6145c18484b70b4e11cc2ca4229811208a452d8a7d1522066c4438a6c84530a744b28229136e084487b8a828b4714cc36542e986fa41b214ec5a303360ba414e431b939223fc4f442e98b46066c1748c5d15350ba62d1822903360ba444388f113610ba647889c884471bd411142298dce08a4174819b06362a1c4be881486372a0c4b28a0915110ba61148a830bbe2594544831f0b4628040cd8a67177a33844dd82e913ba16ac105884907d60fe481f8a2108e62fdc54386631f350c6633184be85d321bc3758391230a30f4365909507660ed42d9868306320c6c174917106963bb40bb85508453168c0cd8229053b25cc44389608453168c114819b053a2ebc62ec88714e52ebe2d1822903360a7444385a30452066c14e904d04161b9c3ca8a3712fa29d4504c67319e5211e2a285f113510a7653b831f22220ddc1a042298b4608a4423831f03360a745048a0d14e631744724a09863e26ec44386e710be29c41b6833f06822ebc44ac545215516ae1b68e9e853b29dc101d1110405) (ReplayFast.packedGroup 6 0x61c742459f89c2167a1acc35918d937560418dd49f1f0e146344f8b8ad23182136cf8904d9063e0c78c6c9f1303ac1648449102d1f2e14887ca84db2e1c1368c6c9f0b15dc63c4f81800600348074f7d9eca31b27bdc25718d93dbe63582bf01d6112440b8f6d98ce3dae1318c6c9ecf06246364f6583122f427b1c27918d93d7e30b83cf09a610da7aec577105e31e429684d50dfe06fc7b64f598c5243ea7aac4550d193b3e33283051d9d15862b585610dc13d2e5938b2109322b1278ec0e11e393d064fa8913025625fa79dc84113d13ce68e38c2a9c8f014437186e51c8d056e02a815a9c8f0f647234e2d80a238b279bc3d908453cd67768d151e63004c2174f2983860e22791c0f519d53c7e01584229e37178c8804f198a7626a278bc08d025606b278ac1d5034d20e633488389e27082c1564f0d9b5205ec6ac4f0b83ba0ee2784d1b119613c1e2ad84229e0b0f4c77ec4cb086d3bae213900d097502fe20a80bf1a2d2546775828912a13bae0cf802c9da312042de85a4878319a420d83c08bdf17bc1138d169d9f08ac1574317862e04741994ecd8dc61b3c366865304be18f2762c8db09f2231a761cf390f993a0674089a69c171b9437389c71c16298a75bc44916453a6e37182510ca53a2631e86529d030fec4cb4e7181ca038c5a84e6d850e0e22735cf7d1a8939a63548b749ccf129c07884d70a55398e07582f09cc30b2415d8b549cbb07bc728c2bb0491392e1378aae8f331e7c3cc4e478956109271ec4b1207138e60dd8c249a1f03946874e35926204ac52b4e2d8dc61b947d94e1d914e084446f4e13924a049c4814e0b824e239a6f6c8e1024e27026f5c099056937962ef80b49a3f0b8c68f459f87ca167c2474de3803a3f6a6eec0e31e9d32ae655802c9ba3038c6e84ddb862a0cca6e8c0e701d62f7a0f3c5c903cd372e232873e9b8f017407182b90e8537161d882bd1f09008e0158023003a25426c7cd8f1e9d327e0228c9e9b87013c8444dc18ce619626dec4e91b25178635587e087e30a5c00a80090eea1ccc3908243043217841f885f885070a0c3388d2284970b1c125481789a6205a6d3c0d900ed368e0db80e90e8d276e2d489da9b3f0dc41e14d99806a01d26c9c2df0d251e363b2878c9b231b94743442d80c610b43e3408f8062023a69bc1b502f634da6c7cf5505e1363616387c688630f4c26584309b1700c403a4a03811a2282499c01b00521082496c17718d9243e30881ef04911e763ce873a913324b444c81df121d24560238158916b003c00a8f4c913f227c50188b503ae245244fc89f1266075446e489f83be077444f4d8787b214d21e2c3c51b0b1be41574d838cca0aba33dc67b1f4135fe071919900ed35ee02b823c9aef25140ac436b86d6401268fc5df1a3e17ea6b9c287004935be0758f809adb06bc0d04d6b80ba3d8a3c8c0eb05e614143de87909ab706f46124d4f85aa03526a2c4cb07a610ba6a1c10f06a9350623680f50ba626aa69dc0f109ae129c054801f090d34e6071807680df134c0f7806e9a6f03840f18f1f00e934b636e86d506cd34965fd86171859348685b80769a3f29a4105827d055d347633480bf0c1d090601c824097370afc5cd4c3982ee30e268dc0a52049346638685d8904b19ac4124d178cce41d23b4c1c90ed1090e06e8242971711645c54b8981b62e225cac0d91729345602f91dc80df185c786806e9a1f112c01b8074974b1de43958073000e09221a9c17b174a112475287d3002600141a9404980923b22685c18517a1340e83c8024935b26b41dc4cfd80aa3acc0aa4ceb808e01fa2a8c1230aa1338606780d10d25334e213900d096d331e0b78366995726d45044c9f81da02aa31cc6390dc13216299855298bb06c408490c898b301540ac4c4d8a8a0fa24c7c325131d246e37a891a9477458c35e423b847628ea5d4d18d17aa464c5d44c23882a12fa5fcc40b0a7e15724b3c0c312cd2e3601e8b8c97ef0c7c1a04bd18382043c0b9495587b200b2382c7051d8a25525e0c38b06c91a5e16f8696977b13942204bb58dd641da5d7c31d229d29e624184b694d7308c71c84471c7929566f68bd494773a041918a3a949f1bcc4da86e0947704ec1a04a1f8ad20642504c6f517a127ce09d802c86470c84191802c936b0c9c4da49e380a23ed24dcc3570dc126d6194802c9357136c294499580c239424c8c4f50941151e37a854706521b824c7c6f51da125d60a0834492ab1ba44f0474180c61d024a2c10b021a1b8247ec5c102e215e21d1c3a107451d5e25d875708fe3a72439cd6d178211246b5486984fa21a238fc69b0e3d21a6239865c90bf031406183ac90b725ac10889c09047124c5da45138a26410a101c203103b15ec0124645804a166e386839f10390c6e1bb906c84530c2419f4203840608a418d451d87f614722c9c1191e5108a601286d30e12334c192831f033608a42cd85930bbe1914299882312e624044a74823a37e0fec47f89d08c8b25844ba8a368b2733f44b7431b84060c9418f83110636066c2c9859b13e614cc8df83fb1492274452685df1f29166e4cb89c3129626544d8459394c2274c5318a5114ca177c7ca86731dc6164c60a431b804a066c192831f0da608a418d89f30a6646fc1f583f90aa204640d88597207e169c239859b0df2)) (q (ReplayFast.packedGroup 6 0x13041368c7b09c613a463a8c79010a0f4c31c8ef301623f940de8c611ec62e1c6a287a70f523b94397807920f605d423e418f8576138c63a84e918f218e404290630982063c5c380351ad61c660dc8c628d1705ec7d6463381ae01da23ec34702e509ce3458c6b18da11f41318c6704de03d45c38c65018a318c35484dd04e61a443198c728d2318ac3484633a05a18ca31ac18902e6158c2b789b88c6707bc15d8fef01623f941248ef50e4a3d3c0bd8fbf18c20d6c63781b7116909ce1398c79022e3e2a23ecc6d1fd21a2c6358c6d04f209bc5c38c650576318c7f786a909ba11ac29685d318f209cc23e8c6117463be4637848781063e3a23ec6a909ba01840588fe5157e06240b9847d06ae158c6348f590fbd11f604180b11fca15a40b98c79068e09cc0dc8edc86b30f5c7aa42dd87a610da16ac1b921c10b361d881e884e713446398459203d098607b8f26822f045c7f2826105a63e1a08bc0b100d631cc265811718e909866318b8718d604542608fe504c2319c13990450c5a1a52139c5d718ea132c8334261822a2e8c63784c11fca03540588abf0706045c63a84cb18e615c43199162822f06c41aa411585ba0b7c6338ba318dd02c67f280210052043c6308bdd18e602c426084d309a2132c2628c7b18f231d463b85a1090e175c631808905ba0b4c16f8c6718d631bc7b18ba3170d02c60878c6106b203ec0108fe504e631e4058811518f640f427480d5022e31dc7cb80f518c631ac5c3817b09fd045e058827318f2045463d903d1ede2f74639810f18c20d6407d8c63036a0d4c7769037170d04565ee8c73022a319c30b827318f202c47b7810f18c20d6484588b4816304546338bdd18e6043c6308359022e02c41308c7b0c2e002c63782d105ae31ac6348eab1a4631dc3be87a921ca3d7c63a8e8318e102c6069811518ce09cc63c8bdd18e6043c63080fb0162418c7f78c7718d63ddc16982cd02d231ec634875b0c2e1e5a130c11518ce043c630835901f60b7c16c8c6f18d206ec1a48f7e822f0454633827318f2043c630835901f6168463a8085022e098463d82df18de06ec7b84261822e09cc63c85a118ea164408a8c6717ba31cc0878c6106b2185c005847d18de195416b8c68822f034c1398c79021e318407d80b120c63fbc63b8c6b1eee0b4c166816918f631a43aa87ad022d045608a82d518d2020c1ac82cf18d63fbc0878c6100be0b6c63781bb1e223c0407d8c631dda1f4c4968261170d045e5ee8c730b2216844768c74822b09cc63c8117022a043c630835901f6009c55f8f6f1ed231ec31a903d04aa0d1c38c81bb141231ba7b4d00f04ca2e1c5ee8f6918e5403e1398c791ede043c63080211fca31dc26d8c6301aa06d407a8b8702f609cc63c8bdd18e6043c630835901f63bb43a08085088e31d463885a11d053dbe0108fe501ae418c06a84db18ed09ce7b68c63201e31ac5ee8c731ede31ec30b810f18c20d64636909f01c209ca84fc1bd11693dbe81e8f6f18c540f6014903c9edf403c63582d31ede043c63081bd06b203ec776817b125a09ce1398b86a01f403c7f6509d8c2e22d2807cfef021e31840de8bdd18e60d6401488b50c2e31ec807903d810a31d4271819f091d403e0878c6106b206f407d900f1dd922d681e88b5086d42561d7887ca11706d46314bdda11618bc3128029003600840138abf17b9423e63790bd18d13dde0878c6100423f947fa80f718de3ddc1a48c66a11700a4845845b0881422e0878c6106b203ec00d80c70982139426f84d918f231d463b81bd010a418c776817508b601fc8078b86a0f701dc003824684b7096c63350779e1e351283ac56918f13dbe0108fe501ae418c06a84dd18ed3da612f8f6e86b30adc7b48c7b004e41d41ac862d04a90d6683a825b18d60af41ac4f69a0ea0afc7b4463988923fb231ac6350c7141d663382c118d20b1c838c38518dd3a460dc8e90a0db140c2488e8b20d716442da4f2785a63c9a68acd15085d1e5e7728796a0cf1594639506381ca3fb2821c4451fe140de13c892ca0633e34296502d8c221a5280fc4d1203e31ca7f2cfed1fca070c63750299d4a1f4a80fc4d5099a31ec63a900787be1a327f2cfe5200e403e0bd8c62a00f3dac6338349058e318c0708ba3200e31941358c6aa01b318c0bd8c608fcb1f946314ffb88ae109a7f7c0e31fd90d661ac8c6e9fdb3d8c5c34fe984c6319a7f2c1c118c13f6e2b68c7284b7096c6364fd581ca35aa7e9c4c307a211ea7b4c25f18d51f0e635868b84ea31b2126cc7b0d3613240758611056e15b4630805f0376002c63382d518d243a43e1868b0dfe3f1a005c1bb00be0d240058f110e321ddc008824c8017002c0068f689d571a6c07582b705b60b5c6338c6904da31946918eab1f413f3e04181f722e127de34d89f69f9b134c26a8c731f8f159463c4f8581ee31dc26284c71f0a31ca7dfc17502f605cc6304fbd8572433a504c2db157e009c08a8fbd0dc2282437882549f7b009c16d863506b20952748c4c71d21095e636825718c93ede00882489f6b06dc15e87c69f63020c1618f109dcf091c77380789f5f3e648574fad98da0d74630418f8576131403180eb018e13a42718c7918ea021463181b91e223c3c6a2844518e2063c0814fa981ca01da7d0c29105e53e6e1ae8c6c9f2b) (q (ReplayFast.packedGroup 6 0x13148d2492d80ba0aec77b410d821a311a48fcf930d2e0e22424c3f709411fae33290508fcb04240d047dd809a33423e1c04d01511e6e0c58f228f0b0dec4ba47718cc641e211bc14b046d1d66332822d187d1d0620b855c8e3308ac2d547138cd60ad211bc23721011ab6014801f02a51a2e345891f0242266a345c123024e23ea31cc9410242271a2f0c70d078d166604082b905263b622bbc6650cd614aa2b9c4750b31121e338869c88fb19a4307445187d611cc68d4439856a0fac1058848886708dc0a8834285a700b473b883e85831be4139c4b7097a096e07880a684af131c0df87c6849b04246b6424b81ce11f20fbc1a51b89063e1a487d70eb2092a08bc047200502ee16986ad061d02c62539089003e328a00ac0e91ffd00360288954801312ac87640059eda31b400282bb04ea31aa002c0151ec607dc00480f9016231d4631818f18e600346308b87049a319c00287250ea63bd422c84270c223edc3e940b1801a31847b184cf099a045a002cc63049a319c0068c611ec62e1c0bd81f7001203e405d8015031e31cc06b80730162001463884510c2240a45d2424d84ae00346308f63170e05ec0fb8c6b0012035c7a787250efe093408a8c68849b02ec00a818f18e618c473941f7802a002407b81f718ed02ee00a83470176319c0fb800d18c200247b18b8718ee03dc63187d118d502ee1a380bb001a318400480d71ec62e1c7bd8c6518c605ec7748f4e83ef063c63984c71f8d063e0068c611ec6131426984d118ee045e63d811718f104560f88fbc802b005408a8487001a31840048c63036a035c7b18b8700ba387a058cf63170e00dc00480d71ec62e1c0588fe50ee201ca08acf6d001a318463781bb0012035c7b187e5170d00567b18b87201a003600480d71ec62e1c02e80b11fca003407b8c7718c600543cf818f022a3efc3458c6d18ce0d6c2b68c6f18e606dc16384490fd5063e0048f8500190456006825b1fb600543cf8009001a318c07b8c7701ae3d8c5c38449098a2e3c6a2843518f631d430885e118d20b043a081b920e90056006825b0e4a00240068c6301ee31dc06b8f63170e15b42b48c7318f2112426281b900f204540ba82c718da1754637400d9fb631ac0c78c67057607dc392879f1dea0034126871304920054219424d9ec603e4004400d83ee1c94635818f18ce0aec7b18b87089231dc3898569001a31e20fbcc6b031e319c83a82bb09a21c6408ac00901ae3d8c5c3805d116a1c4c63b84490229063e0588fe51ece3e6c0b941159ee6000c3cb400d89a21e7c00480d71ec62e1c02e8437001e1c643e34009801a0024639818f00123f6a006c27318ee04540048c7300d61f0c7b58c6705763d8c5c38fef01623f940fb8c69049a31c401b844b06ae35ac7c08725010a00343088ef518ea109c12384df068e42f4637834918c216140b9424d83ee31a41398c77022a0024639806b0f863dac63382bb1ec62e1c7f7805d1fca0f5c21c8f11010a31d426f90bd01aa31bc16c824d001231cc0428c750883137c800443983ee31a41398c77001231cc03587c31fca10e42b98441217a035463782d9049915ce0fb8c6920e21f0c7b58c6705763fbc7b18b8700ba002463984df18ea139463c90e10f0e09cc63b84e718f61a6c4778c6283ef09cc63b8115001231cc3e18f6b18ce0aec7b18b871fde017404181f71baa43a478886110f0a1ca41ab8c7107ae10e4213916718ea45dc63d44399ec62e1c1398c770e520d5c638800908a631ca1abc03708963ea2139c273001231cc2bb835718ea02140048c7309b2045403587c31ed6319c15d8fef1fca15cc6ea8439211d15ce3e18f6b18ce0aec7f7835718ea02147b18b8700ba04540048c730c22114463880370ada403477b4439822a1f0c7b58c6705763d8c5c38fef00ba02c47f28f4d1dfe001c1a383491dee18e46304357801231cc7fd800918e6184421c8c7b0fba31bc0048c73022a1f0c7f78f6b18ce0aec0058c610ae60f7c26c8f63170e2afc7518357174a1e6c7ae435781623f940ba817306ae31b23eec00918e6136408a806b0f863dac6338fef1fca42f46348459084e18447e785778ada063e2b28c61037a31e208ac18f18c20024639806b0f863d8c5c38fe51f9a31ec2bb8c79098e133463b8c751e06045463145778012419a0c7c00918e615dc63c84c709aa063c63b400980121f7463085690e3231e23eed08b00111c4e30b818f84e631ea004c7c31ed6319c15d8fef001231ec269909c801300241398c76801310a43e18f6b18ce0aec7b18b871fde3f947c4818f0892131463d87130c22002463482d901aa019c63089b9125a02143ee8be718e926e60dd8a0918dd00267b58c671ec62e1c3e182bb098a3fbc22487130c223e2463d8429031e002463782df137228247fe8c6094132afc0de8c791fa21a9c75f49b99ed6319c04184c51ec62e1c22487c305763fbc496c05d1ee500267b58c6703ee020c2628f63170e11243e182bb1fde01747b984c51ec62e1c22487c31ed6319c15d892d048e1df477a87251a720024808492d837631841a38f7c91db0ae47d047df894614aa3cbc4491f511dc67df8c628eb707bc01a8fa904321dc4396463982ea05ca23ec2bf1e2109b61c283c2831f31cc633826d18ca063c63d8f891fd909b615d806320c6) (ReplayFast.packedGroup 6 0xb4a4a8c01712a126d600b8a4e92ab005c830488f802e3e0a440c01712a908ee00b823a8747005c1d14323802e0c8a044c0170111144e00b851290ef005c4da4309802e0c22436c01714351ac600b86b08f47005c3d14859802e3fca427c0171fe9211600b8e8e81ab005c06a4511802e1442016c017005920d600b8e76905b13f41014829863e0dec0ae481998824412405ce7b04051ff61758f0a8ff31b9c3b847e786023f3230ac66b014a0aca280cd1f0d3d0ff61bd8e9e87cb286428e8a24865b0cb418f815287b704dc114c01704510e3e171837d078501be14480a500d20f6c1f2902480d3005c5ec4067802e052c4f94065888e383a00bc01708ca1fe200bc01704ea005c0348ce904d6019c0328d3517d205ec6c4406980d201943fc8ce90886019c79c838f18ca01bc8c0438f8ff201943248ba700ce31ca122c2c91f1d05861e783fe80df0f3c0374017802e11ac3fc40178ff2005c0b08829048a0dc441683fd10ee0e3c8dd864911021774280857d10b244344278bc51082202a280c8770c9222041f5913c87fb193c3fc438f8ff2058400b824506e220b48428828848b01a4032827b0c9e19241058877212622020b0c64f0c9221dc440801706ee01a4032827b0416424a065c66320a1032638683ca80d7111c6e6405b8e123b72010cef50e4a34e200cc4c5085d005e3fc857d108a2ebc5d288810ffa005c42c8119024e20a41379080802f005c3fc8845106a1ff40ef8ede802f1fe476f88590ba2211441a8baf002e01ac034806700ca016c01080190ffa1f9c0648d9b1a4e33545e784c502b203941b6882d02c23dcc1c683b48193211441a8baf00d6019c0108019019234bc66e815906da20b41a483b4819321145d7802100321854436899b02b20db44168245019213143fc87e707fa2ebc00b806500b609d4327865110ee223c8868501109e3dcc7e6881917a5032641688450ffa032441a80cb00ce0e3c0b083ad1a5521b61fe87f9175e09d4327865104de335c43b8819221a3f3a1fec7f9108a005c41a806b00ca008400c857d0b020554436880b03ba1ff442c812317423374327846b08ca21dc66f8cdb07e60ff44ba4fe58cd241427edc22b20b53f4e239901c908b005c2c288449f9f213c7e6c0a50e253b7e2c0886c975f2ebc674c7f90b0a1ff263ac1b903c92ebe010801902ea2ebc63a854d02b2464263ac7f90afa21625d7d1910232019c032806918ca3f3441a80cb019221647e7886d03be34a44cc85a71dbe33a45d7882d075a0d2463a4fcf8b021fe27e6c57d0ff13f1e0ba858e9e73019c0328f389f830e1c3704fbf84b23a22391c7490e7a1c8a7dec6f707953cd653685a914f934560468004801f3cd40078d149f6f39dc2ae4fad87f61282655c91b19553ea6370854b8a9615240164fa189921a6c28447a18f42056c3074f9b8a4a1af27cbc17907e1138e27184889def038c02e82bf09a63bda7c7c0d9102d3e2e06180d10a593e26206905c93ef13244fb4f87880629e27c2c03301c205f40394f8181060ae47884f7f81ee14b263bcc7918ed3de67b68f791a890e6e25d839b096d3df6052866b11e53dee27d84869e27021c789478982da0dd41b2477384861e243b945eb8bd611f27bbc0df1eed232602b860d1f81228e10f822d00591e3607382f10f1a07a2345c68b119204ac4514f77892a130c7ab4e139eee384c0918121134d3dde467889d0256229a31cc63911cd15460908bcb0aa13dc65408a8311a62a22682cd051b5205dc6ac49ff92661572497c9970242247246bc2c7058637d2404c80913fe24bc0ea88d697d72a1c5f589409edf04e40a3802c98e31ba46384f45836a3d1278cc6e51e313c760da8f1c9b8f020c6e34d6f899235ba7b6c4cb23853dae2498fd29ed31c2c3f54d8b898a410a08bc18b022d02ee07b80ba9b0703646c54307860e360a6d3c0311b4d3d9e2718bba9a9f01a46a7479b88da1e6a71ec0f11c790126032804884cf11141334baf8dce2eba47ec6f511f93d8e38691528fe71fcc6124ec980a63b227afd1690afe421a7aec7a90e5e01ca047c293011d1d1602f81bb0e891f7e26b87de9eab070c85e4f27877e1bf274ec5a11d393c7e16c904e9e1b06fc37f9102922346b472b48b1829a04f435748099012075c0ef891090132024458467985ce19e434f4f07992e4172779c3f90a9e1b142fc4ee99cf6009276ec6e32215094e12982089d7f19ac8284eb38bd6345a755c17518d53a8e27685d89d071b8c8d04e1f8cca3a1a6eac6e520f132463348301192135b612a8e730711348e02b8f1f0479334609581a698f710742118051097531e663c8a950cfa2a6263cc6730cee2a4a63bca97153a19c454d4c759e1a30a2639cdb51ac605ec61a43f18102017406c91ca842b07bc0308297007602043ba83f10e661c8438a877b062e0852638c5e30cfa1872637c08d053d31b633b869c98d7156c55f4c6980aa3c1a633c0550ab63acc0ac4c659b2a34fc0bd8bfa84ab0b6c12a4c6383860eb2630c39f064a41ca623cd07129d1e7601e83ff0f3a024261fc46708392f9e274869297bb11ac2934ba58c921fe234bc4e90d2d0d4e2628352971f06d40f24b878d5a17d475e801d02a52afe02a87510845282600e802702a926e60a5813b0d5d266e19e90c886f30de419f49758f2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xff40a48bf71d3e1b9c138851d0ad6404a28ec41d02323f7c7068911144a14742aa4e0d883a244450c4137827e0ff409b85850ca504de09b813e9aeb27d4532918513a534ae531867314c9349e6938d2b14b5051611881449a9731dc54b8a0b187a2782695c3f507f2290a693c3f707f228d245ece6f117930ae7928fbe9463075c0ea8a00827f3a7c118813f1a4d19b646d81dd116504fe2be813e8ab32a5c4f09185141504fe5fb8e9f0462347c2bd813e8973111c6d6413f946234ac25c831b17ee04fc79b80cf03423a7c11880c5014e30ac37385590ab63f7c18c8d4b1222289c4f589cf145e28ac33e8c3c89730c6c74f8bf71e6e08841198231027e16f406280cf01a6029c0d0852d0ab612e4241866c897312e4336c66d1f051566378855897ff2ffc5ea4d2f819e030c187447f952219cc546431b8636161412a431b86364134115802508fe34ba529c3fb14c511fe2be825487d311fc1f4437788b615e21a2d0d300fe011c1a2425586ee095251cce9f04560092518c22b1d3d095612a82711d3d0f2e8ab84b90cd90dae52983f514710cfe1fb83f914610c6e3868377067e0f2a184c63104f5095612a831b1d92194c184836a90e306142bc425584aa0cfe1bb826b1d3d095618d887104aa0c86119865284ab0ddc19f827b064209541e14d558de21abc31e4975806e25d245cc8b9118216a445d4d4b8aca3c1a67ec55b19f932263128560980b32246a582931aa92f0e22584491c6d2ec6014842291b3136429648bd945a285427c8a20916f22f445b84f9117523167c783d9064518b6316827a9187231446c84f7118521ce6028bfa868321cc6ba8bb117850c8e1918340918b13d427d88c4980b38042248e04980301542114bff9fea36c2032c06517fd0556014801f02a92ffe6028bff088a3002032c06508961124706406580ca3852801c0330062001260ecc1d088a307a7ffc0e103d131166078c4b0caa31126bac44b088e35d2615d0d300fe05441a24911922230ac8b98c30842b07bc10a8e508ab31b9c18f8bf70ab21b742f885f3068316f41a04ffb89ea292a615d1a7088a30aa7fac44b1b553fce02a8c69005205522acc5590dc13fbe4aa887717252fe61d887d71a7917be05f84150cce2fe4479804f002e17bc05380c701e2123c29749b5a1561abc4da4139817e345c09c814712a93fb605f84150bde08e400b4deb8f4637ac06a43fd84660ff2060d04b1dc6410416280c09fd30fac8414fcf882a420a7dbcf290fc937360158305114619946e64fb58cce102453c4d39829a04f44aa4d1d978a22044654a29879e25d24fec08d1451225e739827a904319a4117847d1a3a0f9c2f6814d1a71058e44b8163104227f21edc31f07b508960a782249f371c247cd4fa181d63e82047c0d9011d079e07481e686a703841a9483f8a360c6229fc53f107d348602e8d20972b00c45ca459981ba1662496c0e312593ce6273869093ef0afc4fb4ca987ea32a24bac44912e9363e01a90209257039c7da401583720052005c2c7001524360718d8e902f0b2440b41e78372079a11dc23b1e7121a630a88691a35225e486889703be24aa7d7c4f71ce93ea63328dd4978f19ac04e8bc68fdb3ca43f64edfa102054418f8ede884b015421246f381121762184c31d0de60db412883670dce05bc44a83089f1f08c402a83449a5734ac74f4f838e1e4142104c24f04110f6e1bd83db17ed082614482089ee719ac25f84b70146027424083a312a13dbe1808cda9cdb39b406a469389ba1a4a3acc09f0eb139fe2998e7e80cf3ce4118822100cd3d562d390269e730cfc1a2814b0645019e033832306813c3626a8f0c9e6f318c18f8e9f209e0e22781c05300590d0e19083429dbf44dc5e74d9b8b4e366a5e7c6e5179d287e0ab80048f0b0dec3738141143e1e1209bc37b0dce0c7c74f8bf7044208c409b86af13513b467528c248a97152c2d24ec9846616aa75ec3711d5b0c040644e8f864a26ea46ac6691d0d226644c81d503ba235228fc51f0a1e035273bcebd0a8d2ef68688bbc880b0e7c2024e4d8a7615e2707c6e50a7a1b826e6c289055d0eae1d483ab01a916f60a885bc9b8704840ea8cd89b3711cc82e4ca390ee331c0a945bd827e00b2242c5bd0b4a3b4468c8485194534e609e802c908b0e7c1b8876e84af0af412b43a7874e03521b7c31d228a0dbc422833e80af146c7e688cb178a015c79b487186ee2fdc18f8ead044208c4373810d135221c44dc813f026e34ba4d4c10d135134d62a288709a5f0c7c75683771a5708c4693cbf71a3f04240aa4ce9813e108266ec37d0b1d336e1be80c899af07548964a1f836213f43b88dc3193e287c5074cd592b22882659c09f005932be1808cab8e1a0f22620c6730a012fbe2ef8a2a97d300d45f74be38a7a21ba5ecc7eb00492f4e1be9048979f14ec438430385ee0c0c06a45578dca1b845f18557096d0b4e1698495092632ba169ce4d093232ca112c197046e420411282d29413053c5fb434394120d0a447c30b111d005e00b8fb68fff005c3ff4baf802e3ea22a5c0170a952e9e00b8caa974b005c76448a3802e228a5d0c0171edd22c600b88b0949f005c7aa410d802e0432357c0170d5d21c600b88709373005c4dc4a1b802e3c0a006c017001927ce00b8fae84c3005c13042d3802e) (ReplayFast.packedGroup 6 0x1c667c38f728e2f014c7eb81528daf048478a40c188e60302362c2510be917ce07a852a841317cc10442538be6094a2abce0f0aad1a2e0338fc88bdf0b2c786432b81d23a42104c32b041112160d1868a832b12140ca45bd8cee44622d5c70b17b10dae15f871e867f0cfc1b5454b9102152a2bac3250f110c9e36d8d390ab9094e19382528ab303cc15a45419d863fe2289c2bd07621e3225cc29719610ea60c4857886db06f43f942c19f3208aa119c8d108ea231a118ca4314da11d4546422b83f6405a114c6651bd508867e785ee82c729f449c81dd140d02a607b852880cf02a4033831d0dce0db41288cc3112a05bc114415580a215720a5ca6b17863072033c0a90e320db476486f500ce08ac101836318ee2a444578c3a80cf02a42d5823104421b9c18f8ba706da3b2c37a8ec90e32019c73b85f5198227cc16086fd0cc6052c12c898e8297052c0aa415d811212ea096d1570979019e0b1812d1d3e08cc18f815d00ce009411585810ca5058e0968e9f17ee082c11982310232058c68f858507ca15541d44163825a019c37a86e7063e3a7c1188221174e08cc66084b902c6417225cc12d17ee0c7c0ae8e9f0442226a1d4c3a914b50f9669383e488ff294c52543a98bfa1b142ee855314b90dee29d857d13fd0d0e401918a8673230c45b431b806a1e5a115c6f506c60ea418e8e9f0442033c01287090a2617640b1c5690dad052e2be865282930f3c4ba412d86da02a2066ca311096077c49840a9825a1934096865100ce0334054812d0dce13f418f837b1fb6163a054c0cd045642040968665060a0ad4026814b02921fe405491631f350526066822b210204b43328305056a013404381190636019c767827d0f0a052c1bd831f0dce052489b85bd02c6194405487dd0e92030c0d0882f0e2e0ce482e85a7068615644698a2f1512293427a884886872834678893e867311cc1ec88ea82c705242be80cd0f0a08ac84081490b7a101c18d806706f604b4767827d0cca0c1415a86e722d23f7c39e8a7908e63abc47589be829304b4033837b02910336096864d063604b406680250dce052c4168a8d1516277c54885750cfa1bb43814151947a247476089ee819b0c6c033837b025a09bc066857b0ff2420418f8155068611fc44d848920390336033831b06f604b40a586510c9a09bc13c9081063e1b9c066858f1fbe20bc0a88dcb02c6150444f88091096226425c86e90cfa2e7419c870282a3198c373831f0b1e20bc7ef908102a2372c25b831902c611cc05380c50fda09f4475c54120822022417c427177a4172066c31b00ce0dec096814b0ca21934137827921020c7c3738fb704fa226c013802b034203444178dcb1fbe058c2a0889f1012212c06688989137033c3f2484b916628c4489454180d60f864f58a2f225a273a0b1c163144a01ae4258de7089601aa067c0cf051a3ca20a5c647025b04b418d814b14222a744f38c771879052e0a5812d18ee0f8454b8a9b119a25cc2a0887184fa301a414ca2b142a11d450e47c384fa19623c2c2890a8112e645f89cf19ae24621f0c31b025a31dc0a5831f07c20e2c25c83910712278413e81e087c30c6c09688051a95052e18d8a0d025a282c2f18a1313961bac339831f0e060e2c1c4827d1b8104b6321814b063631dc096854104fa0f8454c8a69151d0f8618d814b025a150413e8c7707c22a6c5348a9087c30c6c0a5812d0a8209f418f8c7707c21e143e18d0714d227923e1ca6915251e16546898313bd15061159081063e0c6c3f680c505ee3e7c15681af0f850f8650689bb141504b663b812d152a28444f38cc9153904b61f0812d15362a5c4b98861142504b663b8541025a2334623412d941a04b44a9454194162a544f0854112d51c5e0b189df152244b450343e187c2277c5488c3d140d06560ca80d4829719240a5865287fb156c7f9433993a227bc1c88a4c864315ec20e414b87fa08ac840806706420ff4115814b06721b9c4dc820913511a5607b90150e2e0c3a1fec32106360ff2336ca0705d625a21fec20312d20ff42baca0713be14761c88a90897328341c889e488ff034c10e88ea87fb2a3c8158a068643019c137832121010f8623f8a8e8643019c131832106f60ce43738bd11912042437883e10db615e40e285bb03410f8637886e114de150c67081a087b72394473867311d10c861908652879719b444e432180ce0dec190858e868b027c0d8432180ce09bc76f410d91ca451c46f406786361b9c08683cb00ce13f479b85810dce1fe406287091dba1e14504841d068a3f7c5078565105a2444512406787961604033413b97aa12e46d540679d3e0c8408686e7063e3a7c5fb8067046204ec69a43cb9472043210ec0d31135085e64f81b0800f085c003821c829319442c74145818a031c34a413f803e00ac5d7848a826f1aa4293410d863e1b9c09f83db021a404c1f0851d005220a418d8f37019e06842ba85a4821b04fc2c1813f0b0a147409f83db0636051441483fd026e0f2c36a8c4d07d62fdc015810d0052159c0a485a50341052618d813f17ee04640a4819d0aaa295c6ba8a510b52299228ec137027e0f6c01488290636120c79b80cf03410f2e5fb802b021a0c7c37391571f3221c41608f37018a1bf405386631d2a0f2a09bc1370ca204fc1ed831f026e)) (q (ReplayFast.packedGroup 6 0x146c52e8a27148a0fd424d84731526407446143c397d20f0c38587eb14ba019c4e082e90ca219344708a2715160fe48cf47a5850e0ac21e1c06713820be449d87a513c24424470837d172e2ff41e14b9786022fa217cca9517fa2fa45cb82f919562a04143912f183729140cd8a71152e104c5494b9783262a4c60d8c2d152e2a545408b97185f066c5384c2d97fa32bc5f44c1b952a2fa43d289e108e6066c5498a7108ea291446580891502306c54b4bfd952e1e944f086eb07162ff2614c3eb0bf1307609081d703592fa660e8be912761e944f08067138244244284c1d8f4e2fa444f87a5220a27825fecc790e052fa63d38025177e00943d289e10b0627144704be786e242425efcded177f15ec52e499f82422142429c64d151521462bf88e0909f214432c47a58dea1e923d3c06713811e962ca8783873e0dc4429456ba0d2080c54544318c8610aa1dfc60d08390b26484812b13a509fe03389c284bb1cdc266808501b62e243a181e3041a09fc3c18298848b062c11fc55b18b1050e1be830d048a110c12e814304d6097c13b8bff14aa36245ea823f1b29050e13b8565048a0df4186830b0886097448882c9077e15a442c819108623b340a1856b1f4e31a41c185671f3115ae20e84e58c8631da164c30d06fa0914221825d02ea068c1d78bdf0982139427482c900ba03842b581b703c63cf43af80030f8e0b2c218456b85922f7c272837d061a0914221825d0ad63912164c37d18522f7c27283af06fa2fa427487a501d205d40d181b71dc21d7c4cf8c35185e0b2481d47a586fa0c34122844304ba30c2164c2c90596097c5fe44319cbe30d42248e5a84bb136c42785e11efd09161be830b061a091442785e10b0a3a52122c25d048a0df413b8bd484bb09141be825d04ee1594616425d848a0df417e830d17ce097413b8c350c2e097c5fd425d861a0bf41be8c1d17ce09140ba81a3075e10c43d287a70eca3b9412e8ee1036a09dc2b48bbe84bb30c472f825d04d238148b68de0983b09145f4837d201509162b4806d06fa064412280e101b203940d78c9c848b0df40368191038a2fa40ba81a3061601e43938733048a30740d7888f10b2311c2728daf18fa43346d84c7d9932205c12f8c8e983b05d403c872b0eca068c1d78f1d048a1c9c399837d00da06440e28be9061606bc447885909ca357c60e8c8b190e205c12f8c7e983b00c404884951ac109160ba80790e561d94393873306fa01b40c881c517d2068c18582fd075e035427284e9183a06bc1228f1d036e320c6b390cd1ad1091612281bb1a6234cc8668c7c848b01b412f8244983b0df417e81c50616035427484e5098205d403c872b0eca1c9c39987250f561e7c036819100ba2fa40d183af03c606bc6238c1d1b7236dc6dd8c9520760f4c21884950cfe11ea623cdd3194200c48658dd6983b017416583f12076326a5f4c4e117bf071444744359fe210d472986171bfd2f6644d894a8c6f07f431b4bd79a2623a231bc66712aa18dc0344bc3a1420a6211cc239044e00b23f7c0fd0fdd2ef680180729763289c517867d14552e9e031808509963c4253cc2bb20a529ae07382970ef607541784a39a00a316248ac1b1021224523c6c02514a6198c28d878d1471294e326819b040615ec1188a6d207e296a51cc64d146307e4033823c90d3451c87b83eb041621a2504d19713d119c633885008c07084430146ab8e1a41a2317c67313d1180e03389788ad7112472044e781ba3e0222ac4c309263d1a11fcdb103de019c22a83591b6a0b2411f86110c5e092477a87250ada180a11fc56b1b620394105806700ba01b422d8565084e36cc6d784c7010a08fc2b68d290c0606f476b423f847e09ec1648db509ce1aac746460381ca01b458583571e9e36ac0ba8ba918d6156c02a86031aed23763a9879f09a23cc460b48ad806e01d468780e11b3922a646e88a9072222b24ffc01b1761033e06781a0937f03147fb49b999be2f7c0bc8d32935327ac48c88bf1b86262a4cfc05d00c630b24c7c4d509a639624c4c6ad194525d65f48af88fab3874450463d8faa18f247bc4e91f2120d670084d11c0d15e614488f684a70a2412945458a8a31342bc84e10b891b6e76288e68877028c45b43e988760fa21e0c6db078220d22a3c6030a8d23ce45182ac86531bd419448eb944e25ac54a8faf148902b605688a09187262453840ad918e055c70980ad1a2a227245ec51f09750c9e3018326916f147c18c48af927e04ac530489f94ba04ac49d489b92be04ac47a488b919611cc44548998ce64462228d14708a2195a44bc09d01f10d862b18360912b23d409088a090ab267c4c543298652331a425c6ad0a7d12368ab848c9093259445081d711e920be19481070a4920b652683fb14c909165eb8c951b2e36dc1228dbe901322f45438ffb1459200e6e6802c8ff31fe489e896a8ff346dc89e89c08eaf13ec636452584a2330a04dc5250cc6026c3ab47f3864a26d23f6c6b309751e663cc816080f70a24011405980f601620a3c6d320f101660518147082e01623cbd0f713851e36050885488230284208478583f600b22fdd14b0bf51c7e3a88c5911e500366f1893300191c6637885790db6098c537450b84aa19ac38c831f04aa142c28c83a3033a39b203ec37d00fa0c041578649112d) (q (ReplayFast.packedGroup 6 0x32940478e051b2a090419d873b0f7a131406b85c90372141c34c81e287cf0e042cf8f5922c50d56040808f1c0a031c15c80151c0e1684247433b811e38140638491092a224c70142418096081c24884951c060f64120841f0ab633b2103c24304e237620f1c04b01da32940408d9501e637dc0478e05098a018c06b82071c060f6419d81750316061c6768d3f034a03f412087350e621cdc780892b0eca1f5c60b8dfd03c60d1c84a8e0684830f9c120860d1bb10cee02580ed194a02046ca80f31bee035c1388dd900760a5c19d873101262e243bd849119da068c67e433b87b2023c06b8b3112561f1c6fe82b91bea138c3f084a9070218a431186430aae3faa103c0ed194a03cc6fb808f1c0a131403180d7018e12541388dd900760a5c7ab82b9177637d2047c0f101ea32945fd82071ff20cec70480f517f636540788ca501ee37dc06b80c7018a1c9439387290e660d5423e808f19da13a427386a90d21139e5fd805d010220d449584e706c113a65fd80310ba6159489480550d522f7424882430126376414782930c1a28c46fa443586b238020a2c62b02890d561aa84e91c0610d42b844e9867638241aa8457200d10d66ca80d701ee37dc07a8bfb0e4a017416a83c3857a0ae41b0c4e91bf9023e3938733034a09045c4808f1bb20a3c78f8df486ab380419d8e0906aa132c41a8e030ba6175a1aac7250f3e10bc7f88d45079a37fc70184a309c5081e07a8bfb00ba03c465280310102365407b8df701862cc40ba8c6502fa07f467681070ada15a470088351c0e06e41aa86330e4a1ca43cf892b09ce3fc42178dfd1bea37fc1e68361040e0154016435581ea2fec6ca8c6502ea05f4676856d020e44a42ad806718b10cee07a8bfb01e2329401880d7067610d470383c322520d5403a86258ad231921aac43506aa381a2b8c5651c0d10d619d80f71bee0afc33780f517f601740788ca5006202046ca80d709aa06e45cf8f0f0e5210d48948f4901ea14662b68c64886b2fec6c18c650ada10d470043558e4e1ccc392833b1bfe03dc6fb82bf01ea2fec02e80f1194a00c40408d9501ae0d5449587c71bfa06d469f8519092e380c6a181a3011e13a228cc093052613a61c28df486ab035c07b80f501e232946ca833b1bfe0d543938733018e2cc426984cf1c02380c1ef91550922146417684271d5233b42b88625128a2e921aac72d0f1e1c9c39987291bee0afc5fd805d1bb20904121877b052e33b424b81a305e2380c0e68109173e0d5426a8e068677365419d847d837211460da8e07083315a469f433b8786380426980f71bee0afc07a8bfb00ba03c465280310102365406b80c316622e7c79f87c70e521ccc3c38f491f0a05d463281fd14d633b42b1856f02de37642ad81fb13e60cec62c43e7884231a424882ed19d90f0e07b8df7057e03d45fd80f1194a00c40408d9501ae15942b68e0718ca13540dc8f48846b2fec7028873089640046ff41fd9b2a2fec632817d1f8633b20a3c5df08a102860508419097902fe0bc8540811720ec4e3406f89d2022c83f81090dc601bc11c84091a360e1c8ab406fa0fe04240cd81fd12aa01ba045c4e920fe042436a8825045e01be23e8409051200b202dc3c31416016c49d808b14ba01bc54081dd00ce33444e0406f8f4e01bc0a38a970116016c44f893b14ba20c45498c7706221b0c4a4884e811702fc037808b1d7e0f0c06ec57b148102fe545857b0786282c02d893b15020774037808b0cd6124454b828f10fe3b048968393072a27841dc832515260edc5f990470bbe09f401c80dd0cb21a047ab408b952e0f0c037828f1416016c49d887f148a15ec54081dd017e199411a8a8b1d8244b41c9839513c20c941db8a93208e09f4045904114d23ddc37f85ce846b02fc1e18a0b0af62a04522864b144e13d48328850817f2a54522857b15020f0c505805b1276077462f406f92d6016c49d806f14ba019c4e08cf715160f0c505864d152a31dc466406f8786282c4b5806f05d62a5442980671382016c49d885b133e0cda037c067138225ac1e18a0b00b624ec0378a8b10b62412037c06f148a019c4e08667082a0f9c05f820b046a1fc400b40bf80de291403389c112d60f0c505805b127604e405f88e102321d660ea856b935a06b2037c06712d60f0c505805b12761244637885b1516193c32688ea80b7016c1e18a0b00de2a544b582eb0eb22a2c03389c110b6448c1d9827d071624f202dc06f152a016c5408c1b00ce27043b6856b14b920562ef88688edb0f0c02d806f0e1e3afa3acc05b00de009433486e307863e8a037c06f152629143ac8a97185e016c8378a808eb311d4617406f80b600943268a8b0eda297411289c1060a1d648978fcd00de082c40a476d80b600943d3856b8786282c43d8c5b10320e2c470857513c1016e3d3805b07160f0c5058a9707222784192838904fa066c538832f0ad6165c37f857517be213c549456b8a662efa02dcc2f065e15ac522805b1516230c54a814710b60cc436385fd0eda0fdc2c38a26918715ac4618a4480b7016c54a88c395262a5c408c475102115ae1e18a0b0ad62a54815896b10f70ecc171907f10f63f322b5c1470e1215aa274c22f0c29051e5cb86651f52051c27488c3141d13a6274891e972f0c143328dd50e121af4461c4ed0a42) (ReplayFast.packedGroup 6 0x9047d8813f1c01020e001810b03460e1c6fa8083070637f446b81491c0e06fc0478e0501ae09145fd8d950b920d541d881a503d233b40ba8047065909160478e050292381c263823500623f52085c10b1b2905162b68d3e82170b4c652808f1c0a052470384c7000608d406b80c30b9206e40a28dfd048a34fc1e18dff0b6a1f043e28f010ece30e40f28ced021631921e1c49919fe2e320a2c1491c0e06e40478e050b920b4c65280d706aa07940f383b11bee03cc5fd8c650ada051470043558292381c0dc808f1c0a172426382350ebe1d9c3df87bd0b6e245c37f869920463822169c08f1c0a052470384c70006035c06180ef1bee36542e481b903f209146fe83b103ce1d7c3df85b4848b04440dc835f02e616d40ba87c50ece07920fcc08f1c0a05247038d950b9203b406b8d3f18ca2e3c3b1872903f1078e7018085125505260a481e3040f159470041e383c637fc0768207194905260f18dff011e38145fd8565029238020f1c08f1c0a078c26484c5086a38220fccbfb046a3d420f1c08f1c0a15942b48d3f03c62fec0f58d9483c707e4700823501ae03cc2338df71b2a06d400782bf03c507e600186251b2a05dc676810b80ce042c12241eb8aca07e470040498986380a001c00303d638041698ca506aa01241038dfe87033c3c6c54207811e381424c80f31bee08d41c08e091ade1ed439982068703018c0478e05098a12641e18dfd046a035c1c087d90b8e11462818e931b150f0e6ca80f31bee02044958731040d0e060478e05093208d42c885a11ef2380a024c2d3194a023c70280030092124424a831a80930d5423380f31bee0b4c652808f1c0a07ac700823500923764121873b0f7a35bc0f1c1e31c1101261aa8003018e030c59884670096159c2af8f9900921b843038feb0af6067c2e2435585a632940f58e0100062fec1aa8381011e381426285a7046a035c6d3872f0f7a173428143818922000c1698ca5011e381424a8e030932361c6ff435597f6023c0fc8e048637361c70142d3811e381400181eb1c0203b45fd8d9503f315a41a98d3e83d71594001c003011e381470380b98b923652001ce070006380405c8ca51b2a0204031808f1c0a131c11a80d7018e07ac00a87b30a06124424a849903f2380a0f5c14517f603cc1e18df6828b06e40478e05098e08d406b80c7027e1edc3e085030922125424c8e031bfe41ac8af413f80da08d40478e0501862cc478787291b0605d4632817d03fa33b408386f50ac6362c00c8dff079a156c5d28a388173000c7008e070172380c0768bfb011e38147038235028a04fc6ff4145898e00dc411413f9c060f4c6ca81b901de37dc031808f1c0a131c11a80d7027e37d40f58f80827f014470180ed011e381409f8145053b0a943068a30828b2fec18d8dd8827f0f4c0478e05098e08d48d240b981de37dc0478e05098e08d406b80b90e4a1cbc3cf87bd028a140c7d083cd0922138c70440b99b2a06e40778df700c6023c70284c7046a035c0638b310172140c2848fa109221a64704813f1bea3e0414e8f0f028904fe45284e30fc218a409f429d818e0f3c0fcc8931bfd051611a808f1c0a131c21740b99b2a018c0478e05098e08d43db87b31e1e02e43f48014817303bc6fb80ed17f6023c70280c7057e382405c8489079a1f3c308891e817303b45fd808f03f23812001c08f1c0a381c2638003053a380c1ef80b9194a03b40778bfb1bee0afc0a28e090f6e138c39481f989560b4a05cce07011e381426380b90e6a1cec39487bd028a37dc079835517f502e67038003053a380c1ef80b917f603cc6fb8d95057e0ae47048df509c6124412182ed1bb233b408481f91e0502e614e8e030172023c70284c7046a035c1aa87250e5e1efc3de906c86ab01b411a8354853b023c70284c7046a0a743db8729078637dc07780f3194a2fec1aac5191b050b4e1ab8dfe853b08d40478e0501ae140c24a8493194a37fc0778df7057e0a72001c08f1c0a381c2638241194a03b40778df7028a2fec6ca808f1c0a08d406b851900ba1edc3d98729002a000c03a4145846a023c70280d70a123e8434c81451c1109060478e051c0e131c11a80d7010215b469f805f037a090214ec3591c1109063e391790f6616442818491092a3a2c701423586aa110c0478e05018e09041ac862b0ada159411a84271a7e381c07980ed05a6306402f8df7194a36541038731002a0ae47c98df484830d54221808f1c0a035c0638b311c121144703829d1bfe40041eb8611191215b469f805f037a09041c08df701de32946ca8c650b9211f4676805510d911f60d28eef18710e061c08ca500a221b21c0c08f1c0a382434d8e07037a017c26480d7010217bc6fe83810b3237d2120c08f1c0a132406b80f301da37dc6528d95057e020477d8240853b1144703808f1c0a132406b844b17f603cc0768df7194a365434d8499040e172414e44518aca0d56221808f1c0a035c4398e0101e603b403184c5088a37dc6528d951bfe020412087310e66078c70482bf1e7e005422841e381e637dc031808f1c0a13146ca80ed194a02041208731125637f439d87bd0f56035c19d81e31c0e0d547018f6d0b221f646de85c707cf1a6474c435581e637dc6ca80ed194a02044958dfd16620f641f383551be9078e0798df701da)))) (q (q (ReplayFast.packedGroup 6 0x34fa0c0ce0100c6000c676802f0002381c41a81b91e7e309415b8d3f0382286a08bce0109ae0004598818117f611b46a0852b0a52381c08b8ca5008a13f405541819c02000c676806d01c2059c392872b0f3e1d940c081a3034a329469d8e3d0b4237fc89482408303135c000818108d614a20c0c02f0b8e174c0f281b91c0d059e0018f8519d904fe0018ced0922129c1768ca4822f171c6ca808109a2018c0018ced005e00040dc80db034a3f640f282b70ec6286c78081c1184a34fa082c00109ba293a04acd5b1a7d00260018ced005e00040fb83b10a2632940f4828f0012078c3af40499a1e3d6c22a403b80ce054a001c0950006160c2bd803a8007000c0f5403d892212ac0248502800702540d185c7000637fc01e8bfb1b2a04240828e0501b2110c43983d718d208ec2c1823e81b303640178d8302ce1cac703876518e904160018dff012a2cc42ad845f19f612bc304841c807b000c6ff800103f9000e00180db1b29000e0d180950b8e00040018d3f007a1e6c08b81411c0a380422184c5078500f601e83eb0346171c017800117f6285c7028d95036a2e3c5d987630ec21ca43998d83012244a424884d91e662e2c09f8df6800700f41f580950346171c0178001166215a4703800317f6285c7028d95037207943b187610e521ccc6c180912252124426c8fdf1e65000e0a085870005025604a846b020905963cf8753085e004c0b2416781d200bc0188d830e4e1ccc04890cd09220c6a001c107008e06040014095820a161404a416197f600bc7dd40959c0a041422180011b2a03a40b38dff02c22fec08b80471c02019c1e7809482c3058401781671bfe068c50b81eb835e32920b3cd9502ce34fc033808e82cf04142298e0108ce0d4c5fd416181e600ea0a0c18b19d504160b08dff01e600bc598858f031606146ca8bfb1a7e038401b81670d3207e403a87250e5e1d4c3de87d303d604147028141053a068c0d786b3194a37dc09f8882853b2864122c98b106624620a0c14104aa27ac5108bb7123107e60b381611bfe2cc40fc8fdf1c09090641a8ff083d707ac48b8e0682cf05846ff80f30b1e062c5fd80371b2a03840c28d3f023200bc12080750e4a1d4c7a2806702cd09060b08dff000207e489488d91c09059e882898a82c3058470080f3000207f45fd8167083a09040c28d951a7e0d4c0858e04848303cc2c74235867238120fec18b0205059e0b08e0117f608d47028f611a7e36545fd802f096232942518e0303fa132c1e980d91832124412084371ff206d4392842d0ea61eac0b3847b0dda178c33f861c84832fec06c8031005e3d7211ac1611c0200bc2248d9503d60d4c7038d3f0b92061445d416181e601547d9810912aa0f5c20f866702c206bc3218eea82c301547d983d7083e199c03387a08293362c01e84990f3103ce2be80f31c0a05842bf814882c315fc0798e050ab637fc0fc854d005e000445d8ceb17f600dc68787250e4e1d4c3b5816107fe38040098565118215b470385af02ca34fa0fcc001088a112c700811717f505262ad8dff005e1264652916917f6112c45f40f3805e00040a480f303f215f47f089ab1c0e41743cd91290afe22e20fcc1490002135c2be852881e711840a48b3101e5079e14b8540829312442a6855b1bfe1e6c5fd80011662365407081e7029207e489441fd87a6132c8d28d8283f313648c341e781c200dc01780750e4a1c9c3a9876b02c20ffc70080130ada1f4c69f4149806e00bc221845700ea3804393876b02c104fe1478293052e37d43c68dd88217193429340f39fbe149a017c02f1b29023e083823e805f05d4000802f17f6023c69f817719da011c7f340958212054c0ac81a3035e153465284990f39023e0178bfb02ea023c7028001020637fc2b6847104e209dc70091691bb237dc652829704cd023e0178bfb02ea000423782711e4645a413b8dd919da32946fb808101b606946e2877b1bfa1cc42b685691f56380470388351c12018c0dc8c0a805f01b4632856d005d00ee0338156805f01b431288351c0205f46768c65020e03840ba8067047e37fc8948037206a3fc2001c06702b1000606180030db236540008ca501da2fec01781a3007605d40be81fd19da0c7402689888077000465280ed17f603bc6fb81491c0e36540478e05046a035c041803b1be9020e02e81b9098e3e043948f508077000c36e86d90dbe2cc47e0402f800232940778df701da2fec0a48e071b2a06e40478e05098e08d406b803b0ec61d943948dc71bea020c4568d9900ea37fc6ec802f0539020e0018001194a03b40618175064a07f201dc001194a07e40778df701da05247038d950372023c70285c90006035c06181e703ca0ec40ba8dfd06be07f2000c1491c0e36540478e050b92131c11a80d70102042c28187b50f661ee439987650106079c0488001007600c400a8dd917f609a46fb82e50129020e0798ced0106030c0d187e48217023c7028499067637fa079c08f1c0a05247038d950b92131c11a80d7007206941e18dff067633fc04840838b22023c70281491c0e131c00180c3070637f41c38325037e37d40418ca501da03bc5fd8df71b2a371c2e483b10eca3ffc0ba81fc8107000c1c18dfd070e235c6fa81491c0e06fc0478e05098e035c0418df701e636545fd85c900ba) (ReplayFast.packedGroup 6 0x11601e8103194a01046ff80091c0a172407481b9005e01146fb80751e021d8c0f281e903460eec46b83b280eb000c61c8cec80930adc01e8103194a01046ff805100022cc416582c51bfa37d486c82a3096a3c9c1874045800633b4004803d1c0a1724074800d1c0613340228507028a1eda022c00319da03f4004803d1c0a172407481b9005e0b9c0f487631e02305a020c00f007a040c65280091c0a1724074800d1c0613340dc8085000633b4017849300922fec8b48041088a38040c382771a7e37dc02f80fd06d6382406c8eed0eba0adc3de83e71e7101061f580e90a061ee43b281e503461c8a007c009007a38142e4800d1c0600bc0208e01001e37fc024845d17f501062218041001e37fa020c00d1c060f4c004803d1c0a172407484cd0926140c3db8f0f0031003e221803d020632940048e050b9203a40dc802f0002119c0b087630f6e003c0f2403d801206e40068e03000633b4017803d1bfe01040598045088611b422b8bfb1c02038403a8729174d011601e8dff00120034701800319da0114652849705da1cd43998f01017203647004045816600f400481b9001a380c0018ced008a38040fe8ba7027e3c0405b9128808b02cc0068e03007a37fc1e8800319da010400484cd03720214017800109b215b406c8d3f1d4a017c07e87430e3613fc0708df717f6042c02282ff206104fe05980090372003470181fd20ee2e9a08bccf508f1041626c810517ea3f82082c4b30aee422205cc0b3001a380c00484cd0372021403181fd1e7d02de3a781e2816702cc0018ced007a37fc020800d1c0600bc05b8d3f01722fec2b68e012252059205cc0b71a7e07e400082bd057e37f47d58e08816f02dc15b800d1c0600f46ff83d1000633b402080090372021401780fd18723f8c05c8bfb03d6329408581051bed042e0f682691bb207c46fa82a30519041615e82b9057e37f46fa81051c1102e6752872b02cd00f60018ced017234fc61c8ea50e5600f47c28bfa807b00f405cc00d1c06002426681b9010a000c676802f1f2a2fec01980e103823d2400082b701aa137470482cb058a0d8201ec45f001a380c000804b1d0a07dc65284b10afe3e340858c3e801f068c01e90388013381c0068e03010a000c676802f0aca380403184cb0172003c09f8e05020621cc2228ca5022e37fc8b4827704e2061c6fb8dd91a7e03f40048dfd0ed2382415f84fe801303a40068e03010a002427d818191de24ac3c3413f9c0e02e40008b3109b630ca007c00f1c0d040e0018ced034a040a08bc1b50831003e2b28e01001a380c001800f19d902e62b28e01001a380c0018ced0886003e2b48d4504ba34fa006c00d001e15c2006c00d194a36540018ced034a040c0c08116801f36540dc800d194a000c67681a50206135c06d802f0002115c2b680d91a7e1d5423e87330b8e04fc294400d9b2a003c70381b90476129c7028d95001e381c2e484c7047e03a42568491001a37fc0178001166207a41d780b90e4a1ecc687850717f61a640228f8d1f45003e103829d048208ec2538e05001a37fc22284c51b2a03a40178001038a035415b85691a7e06d4007429d8476129c702800d1bfe11142628d9501d2124470385c908a1090611d84a71c0a00346ff8445098a36540748491005e13842408e07047e06e42e481e50a06068c3d988dd184e34fa11dc23b1c0a36540068dff000633b412085650ad2380469f84c5088a3fc412ecea7187109066ca823b1c0a03a40068dff005e381c0dc85c9047e07940d1874917f6343c05c8724847f02e43af423b9b2a000459884d7022e0f7c22b8e6704763f8205cc00d1bfe1e7c3a98d8b1c02159406c8e06801b003405c8ca4847746cc83c41fd81c2039c5fd81f984ee37da0b2ce6b00e9040e70280df000633b401c802f02062fec0b28e03218643320b2c0b903f1040e0fc8e05000633b400081031b2a061c69f816501be00e40fe41f99c0a37fc0178a1717f608ec0fc8e0084772e341c08734846b191c21341fd892a30e4819809083f3037c0018ced007200bc22e85650ada381c69f80d901fa1d54399874b171a02440988dff092215340258fdc82cb02e470140d9800633b4017856d01290036255805107b200bc84d8465210e00342bf864d1cce08d205cc46507b2000c676802f0002036405c85650ada381c69f81bd184a1d5475287330e56360c5fd804b020636542bf86a505d9036606c8e050946045c6ca40d9800203645fd81650afe040a06cc1f91c0207f469f85691c0e36540018ced034a172406c41fd86a636520b2d087194a07e41ec8e01098a0004025807f083e12440018ced005e061c6ca8d3f05da06d40b2873083f30f64276800319da0004221887300963d7c081857f083e32946ca818709220bb469f8735028b3c0461c40b98aca381c22184df084e00040a28e8b0b2202e470287df0a5218fc19040b9800633b401784c70ada34fc05c836c828b12442558ca5028a000c676802f037a30943aa873305da36520fbcd3f03d706d40018ced01fa017c0d280db007202140178001187211f43aa8f011d4a171c399874b0ec60bb4098812f0922125c2a68dff0096118c20f89ab079a381c12e871a8303000c67684a7027e329439a87330102036c78081810ada078a0c0c00319da06042b481e39872)) (q (ReplayFast.packedGroup 6 0x2e4c313853b0dca42ac01d83390dea055415982af06020804102816f07163cba102cce90ab908061928b930c4e1bd429d86e51a221d043588275065105be2bd80cd076a28044f58ca713dd055602383251726189c0b78bcf02aa0e1437a8f2e82ab00ec29d8155056905be37a816f070a0da2023c32500760ce43298665060a0abc37a853b0dca2e4c10285f51f32157201dc339007619943298251040200ec335853b064a1b942bd8229172619947ac824d008e09e44178d54849b093418088b10641093613d88b106e20c82100c339040200ea114c6e50a760c9419c803b1d4208063328652807700ec00e801f0672013440d85f5056a08a431382751a5900ee19c83250dea14ec3728b93049a00ec10086c4807708a437a832506d22e4c696824d0af60ce429d86e50dfa0ef43878353004e081415981af00750d4e32385f4849b0c945c982290dea1b9437e824d1a5a0da41de86f5064a0da42bd870f060a0d361c282ae8677374476c82bb057e351a126c32504521bd45c983e31c9a019c35681c50676066c126433b84be0ad2114c55b0af60cec1a6819b04510d365e28d1b1f9a135c35c8f7e845315ec19d814d0ada15a40b8816f06720c9437a853b0dca26d4828848d0ca61ad4353830509d636146b98228867705c43f2816f064a1bd429d86e50ad216948ab833b02a625441ad900486771b9437a83250a7616948ab8e0f0672007402685f505660ad41c282750edd0ce62bd83391d060dc452043398cd214ec1178339083615ec3268e830aba0134433870e86730c945c985ed1fde15ec0b783651d0619341cf870e86370c6c0a943218642202406685d0865b28945038a7d148626144d0432195062a2451e8a871132288203fd1690ab201fa18ec6b90a4d033606683ca86370c6c033855b02ad0c6e014858518d21b8c2a342ff8bda313217dce13066501ee03d802485c32b8c37e42d3912a252a162c41d0846014438942a980c23632152c38505590a7603389c6851735c4625817b1b910a0635788f684e706e426a824a84db019c1bf41f18722261c1da82ef03e10526222814884d31934218425d8be20fa210fc37318c1082610f820884830ea42c7423f806a3d2202bc06f00ad08f60938cb684770a5c52f42398242207a119c6130699081e4e781fd944a0c943218a2f145607e64dd805a804300d40108a7883ef27ac175895683e30c4c61e9185210a3ad426a81b90f5d07ae1b8904883d30bec3d241e384221fea0b3c8a11296049c4af40a38146253a0b2c121126105867899046828f28ac4148cc5145d05160a28bdb01ce307a0a2c0e301c2369209fc23311c9040e033898a81b30b244bc40978bda183a03ac8c714062272024c07500921c2401281030cc602cc04b80d90d6a0e6a04bc0c50186025c45b40b380ce01d438481030092009433180b304e5042e145897a8207040c203819f082e21b45e78103082a019c7c485a700920fac085410380ea198c06c81030092067c326806707d6191c32884230056152c2d3810b8ff2016c54888d31519040e02886b50975036603380b2816f3a7420640b3881a120c74e40a78dc6333a047c185011d027637e86d3071101d632380750092198c04e84bb014e066c1cd40a781de28ea051c60313bd027603a851b09da191c7aa80958b963dc203ac6630b421bf4373840c8093198c024819d00ea0c1404a82b5055e027414387ff0a3e1af204ac0950cc601d437e8edd0196067402480a3050e0a9445e40a3860a1b4c2d3866305620e2404e838b10b21af428b850f0756191c05b4075833a1bdc0cf80a3014e1e8c7cf807504723f7c7da407581461bdc04a8075013a067402480a701aa1e8c7cf819f0166228a05cc57f109502de3828a9114ca3bcc51740b38dee198c3538fdf0ca2096425b82e1080e0e0c2b3883c8157284c54481dd1285029e04a85c28147025437b8075033a027414385c301a902562d080498092067c2d286d10a9201d4051880280eb067433184bb0fda1e9428f404980ce1032022c673028d01067098a1e807b45a448a402f8dc6235200cc04d021206bc0a9400f86fa0c04136912e801b00ac00f823c8013349461a400398061e5a000cd95000633b40178001001206e401e8e05020603a42e48ca5008237fc00684912072068c0f287631e02003c00c8094801f00240dc803d1c0a172401780e9020632940208dff000200342489039034607943b18f0100a202ac007800319da0f5c21081e3021e21b403482390af1003601e8103194a003c006805f00ba34fc0598bfa801b002401e8e050b9203a40068e03099a06e4042800319da00bc0228f111e7e3f643c081a30092006403a4049807a01046ff8e0501d200347018009099a06e4042800319da00bc1eb804900eb460c69f4049800200f40818ca5008237fc02880a7051e043c613802d12a20e140f682811be9011601e8103194a01046ff80091c0a1724074800d1c0613340dc802f008a34fc03a801906b2382415f82c51bee37d402483bb0d32068c283865f03c90066007803d02063294700801910e602ce0c391688033003470183d31e1e00f400c8e0480eb00f40818ca5008237fc02880091c0a172407481b90b4e0034701802f00021d8c3db81e503d23a640d182e7014e37dc15182a9021e309c2a5916f0b49) (q (ReplayFast.packedGroup 6 0x227403388a720ae06ac46781190a7a15742c383eb13fa22fa159c19b065a1934473832305662392196c3390646231c472819b11a228fc03f88ce86470be406588b306461f9c19683398406237a196c0cb0d5622ca194c3eb237d0c8e06588b300ce229c19483230f0644144554323819622cc355832900ce229c3ea833685f30c8c17c8119067241fc03380cb11661c3419183391cfa0be408c88e5065a237c10589b31c250cee23983eb0e790ce619688df11ca082c46387950af6233a191c20b00ce229c19b8067065a237c1018322865b019c453832d0416032c459908513b222aa196c6e30196235445942f984160ac60338337114d09361fd822990c617f20b4c64d11be231c323805b0ca22e7445f40cb80ce229c472824d11be0ac41d78169102a032a102c491008d032e12688df0562019c45383af113a032c4638ce5008e233a065c20511ce0be4384822911a20ca487780cb119d0ca603383238af6384a17cc229075e236c0668bd70b990b0619b877314bd0936102824c8563081447388e50c9a228403388a711e2237a102c067114e0ac446f8205058222840f182031139081615882048583239433582b111be310447442b180ce229c15882c111ca0be419986c306221b1c47483219b82428484642f980de04647f68e128583239411482b3827e0a02158c8a111ca190c430805a850344cc100424d8c9a239a114c22911d108b641886c9106508a603388a70452239c11688df033622740f188a111ca0934133c66b1881095e7718d9b0e010936116820484633f4c771422d8452239c4728983115608ae19289bb040108a63268049040b019c45383af02d10806321805a82e7417c4454169918e237c4728169126a233a0b4c8df11ca231c19785df008e1f542fe83f70afa22fa0aac997120602344a5414f99ee28920a4c4a7211104f6444904b0fea21e209dcaeb15c21a6c5774117874a0e9a061c6631e59011e01d813d008d021650289b6808f011c03f857b0afe0332040c91d13de077451e4047808e02142be803b01860f842be88130af6324c03f803b051e020426b85270a5203d411a813a810302046d840c3810a324c023807f0afa00ec1478daf018636c424a8a15010302046d682671b5615fc1fe40819b62037c04081171b562ffc80d8731028215b42b2827710be34a46d98da11b52017c12b411787ae1ce2061c57d0af6149c3728fde808f021403f857d00760a3c2bd857f04da033466c8c930072030c6d6814f1b5e132c1e980470b222f44841819d012636c44df8e85075a2ea46d485d11151024e06f8495022e024a023c03b0afa01fc2bd857f04da033466c80851926030c6d6814f1b5e05541e984cb00720a3c2a681491b56011c6d880df092a024c39a8f0f086e44f4118404784da259c74281731752011a0a4cc93029236c44b381a082ab03341368027003600a449983231b56125c49788c6829f00ec2be807f029e14ec49b855c829f15ec2bf80cd04da2f44841837b1bc62204462804b175226a446d8ca7118d030e2bd857d00760a3c2b68565192e34a46d981bd19b203f464980811b5e13340618fe101ae03dc42f80f51b4236a45d482bd1dd9030e6d78d291b6606f466c80fd00be324c01c8db101be3ddc24a82b701261cd47808c2502d2030c6318d0481870e5c1c689f0810b01fc3a4857d0076030c3ee814f0afe156c2bd80cd17fe02120a7c03b0279030e01d80c3027b15fc13640c38af601fc2be803b0afe1d2406180cd027a2fdc4d4413d97fe04ec0788fe081871d244998de31c7a014481c802d01860f5c0b98ba9117e033452a4085917e27ac5178a21191a273a03fc08500fe053409e86af00763c640a6813d0d5e1bc42bf8bd10336064c436843d0af6156c2a24085810a15f40a788210ca5053e2ad807e810b0c1403f8665029e4144384808501e7175c206408580fe19940d782b5028e0ac47b4803b20a215f4147857f04da1c241c2814d027a00b40d78bd10dca0e1c4238d6d01e61a9c136869902aa02146b18db506920802042c05b04da2ec430b80851b5a09c47ef83d717fd0216030826d0d3206dc1008d4d1f3a0d241388fdf010a133c19d4201939622ac0ef89dc82ab01846ac8cad1c8638ac6d48e49036a020406d82bb099e3b6203fc57b02aa16ac29d855d00fe0f741eb801f005205542bd857f00762f4410082050de239340e28f190706066c1c385c505020c0413183c4840b15f403f853b0aba102c32942018a76157403f83dd07ae102c2be857b0076194c2bf8bd10de239340e2819b185501fe2be81550a7615742bd857f007641fc1a284210c9a08bc293866917a201fc404864305f207ec45f88e911b61d5c47341fb868626e20aac53b007615f40aa81fb20fe08140d841fb8af605be5208fe482ab15fc136857b0a7615741f58bd10a7e06c40439169175222fc463899111b5051e7a182b4808f09b409f80cd1b5d00ee2be803b04de1b9429d86f5064a0ce401d8047058205545c981fb1982346c11583e304e209643298fdf06ce24442b4905d028e016a0aac0470afe00ec19c83250dea14ec3728b930582019c5c3855c808f00ec116803b02aa09440234155864a2f3a023c26f065100ee2bf857d008e19ac3c1803b0a761574192833907d62e4c2ed857b0bf20cb2023c047064a) (ReplayFast.packedGroup 6 0x3de3548ce10c69036e5688b4105262d3a059c2d9051a0074015848f09c602cc7b34013851e38bc0098f1f016212e46ef40139c5e0a3c7108f090522004c6ef40bd8ada38ec05e801b0222044c2b78b77051e1b8475d8e25052237a4302868a817b15b471d80bd0ada38ec5bb828f0ac615bc06d8e2505260a4465d8de9009e1e1206dc56f0ac615b45bb8ebb1f8102f6015856d051e158c2b780bd1d72389205ec01f16ee0a3c1498291197637a44f182ff0d1502ee31586528153266c19e8cca8027013c0a4401182fa004409e80130886043c07b81b9034a036c7c2872b0eca07942e485c70e4e1ccc17684910c3200e479e872507e20b941d98c0d055202a409f831d1c6502a613a813680233e1439387330372069406d872b0eca0794176861900723cf40098443021e03dc2e485c709221d2c3928ef50ea61e4c02e84c1017a16b42668c39195204c409a8011032a0ecc1ce8347015202ec12486111eca0432054c05d034a18640dc80391e7a3e1439287270e961ccc17680db0e561d940f285c9002613346548135032a1304221810f01ee171c248813f015238ca05dc443026e02a47b28d80802704f407b81b9034a036c7c2872b0eca0794393873305da1c843a587251dea186401c8f3d0e5202ec09781350026004407e810101fe153c49184970436047c1d9829305ca196c7a484d10b5a05a41a7834b0dda09220b4cef5048e05a208fc1b91dea1e4c3bf805d20420a647d885ad023d05a60b486210d7e187a0b4c5e90dde1b2a08fc2c3050a0e74890865704921afc1a840bb8372069406d8f850e561d940f285c90176043c07b87270e660bb43a5876b0e4a1e4c30c80391e7a1ca402e8195076630340b4811f052a0b0c7d890850b5a0e7208fd1230532083408f41698b92126c16a82c7026e43140c48169117e386422f8e10826f355c0b48dfa823f04dc009811f080104de09e81370261065609e80db034a00e414b82e5032a0cc416a811f062a126c09bc3ef0e21043e09e81b9034a036c7c2872b0eca07942e487270e660bb4248874b0e4a1d4c30c80391e7a01740368087021e0b8c14b82930fc60b947a482d50982134461c81951952126c1f78137025e348418a8330826f171c08f813701f207042b68d69149e30120e0ce65070a389a09bc13700ce16144534195826204d407f8330821f06e40d280db1f0a1cac3b281e50b92171c393873305da1244087813f0176110c09b410f807206940dc8f3d076609d40dc81a501b63e14393873305da1244392875300723cf43948195038213442668c3903fe043c4528fa483ff354c64b8d50838304f43a9805d07e20aa47d8838d1be61fbc0b48d48832b04f40d28619051e3aec7c287270e660bb424881b901b61c9402e8195058e0aa427782d509a207fc087c10f038218d42b68b4e83ff354c6a883df09c506560dc81a51f0a1c943a98619051e00e479e822109a230e40ca81ff068e148c2b68d3c844306e40d28f850e4a1d4c30c80391e7a0fc41c6828f1d760884147868883ff3aec0ff822197f22cbc0e0810f0c6907fe75d81ff0c760e1c1ae8af70ac106566fc8d5102d30d747b240f7827a06e40d28f8500723cf4394805d09aa09cc0b483f0817704fc0dc81a50c3200e479e80f7017505a616583b281ef0a3c17280f707660b1c16180010d12386a07bc2b7075e0a3c07b86b9061d02ee09e813f0372069406d8f850e4e1ccc17687250ea600e479e861900ba04647a482d509aa134461c806d02d215b472a8491075e02ea0b4c1911aba115c45f40bb851e021c2b7856d0ac62d6c72d80bb114a3f04784413f834a18640dc80391e7a0a3c0b482e5027e0eca0b4c13d1f0a1c943a980db007206e47a484d11cae30e42b68d60827f0b1c16180010d12388a086c4cd09a235f42138d78818f15ec14e8a63018e049c077c58300e9031e2c08255138e031c065d10513cd031e1cf8d190e1a0f2407b857b14c643bc53a82fd0a86065203ac041015e239c03a86db11ca253447440af82d201d603a80cb116626044728067114e239c1ed80af11be23c434e91471dc62284276833a815f239c02080af00de0092057c8e50082236c03a8067114e088408c857d117e0cdc7bd820b1d66016a056c3eb190901d60338075113a233c11688a680eb01d4020802480eb01d4057806f015902be05780a500ea11cc81283eb021902be03a80ad833604fa03ac07504fa239405788e70c9a02b2057c07504fa23948208c070402237a03ac0cb116601d44678041015e082c18380c711be0c047cf82ad118e1b6c0438fac818f032c4598c9100e902be03a80af0196324445940af819622cc03a88df060223944678067114e1e544638337225e384a056d04111bd01d6020802500ce384c02082b10faa193c2c7404180ce0be419182b3046204fc19688a100ea15ec7098157015a010406280c7015e03bc245801d1a02339c146829119f10cb61918231027e231c06588b3065a00bc46f8d910cca239c2be8f75117d0cb6159889d019622cc03388a7119e21043c188aa84630acc19180cb1166019c11888e70c9a0cb43ea8f691c3e19447098157083a0f94573432d8462239c32688df00ce0c8c46388e50f2a233c2dd8f88846323a447280cb11661c34339832d1d0608c446f432d85660c8c03a88a1118e))))) (q (q (q (ReplayFast.packedGroup 6 0x2761078af88017097c13b800b05fa07f43248023013a034421f826104ea05da04ec00b111e07f4324802304ee0a04005809d02ea0df42c18f8b01ca2d7a04ec1fd0c9209dc005830b05fa1bdc03885c704d609d458e8aaf013a0f1c58581a31ffa25d204ec6f70dca1bec3738157040d002e0fe86470da6027434a800a81cb09ac3088aaf00022c7407284491e9e2d6c392862b1dea45b45b1400b83fa1924011827704be09d404e81710c222d7c557800101ca11241108b5b16ae18ac2b68b6315f2132400542219a5e42e204ec09d03fa05c411081c9038e09d4324827704462be45578b0b049305ec03a422380461b8c37285831f1605ac0c887db16be10f4557844b18022d62110c2f70759027613a81fd02e208845ab828f0dee1bec04e82a105462b2c16782d1044609dc12f8aaf163a184437186e500020b1c0f782490c921dd406d873309221f32111c2ad04450b46371851d140d0b3e37289f507222992156c64903f9088e37186f70dca1bec373802307f22d6420e89ff0446056c170829f8b06384a111c2f70dee064c18180890b7e1762110c6e30dee1bec4f389df13d2027447c89e482e3088c0b881fd0da60882111c6cd0da6088c16882cf1e5d0a0632381fc844707f436982510c92088c13080710dee0a042ec42618d9e1b34130863c850307f43698569044309d429241fd8dc607f413b827504d6194c58e8aaf006a11ac232845b16b62d7c5148b58841f2abc0bd8b0a83fb09dc0fe42079c260b820fec2750dc61b9437d8aaf0d7219445af8023089611245ac8b5b083a110471684ba83ef133c1f841e395522ad430b8abc82ef2abc0b9cb5f08922d6a0a7c5a902e504f60da82ac82031ba42ee80b5187a44141c88bb5076a261c08086870d0a05dc0e0410382420cda059c6e92119008e011810280af341c09e402380ae28b401180b3029e28bc5128a2b105244e2059c0b3033624620a7c057145a008c51580b31232066c41482808047015c51680b31232053c4f581e30bee01bc4ab81f720560e2c01181190639008e0d8819b010e065c82c829f04fa082c011863683c7015c0a78a2d0166246451281e312ae07dc10883370b260a7a0f1ca2f144a015c51680b31232053c4f5887b10320e2c4e78325145623e41c440b380ae28b451780b30ce628aa059ca2b00ae053c4f581fd144a28bc0f182ff139e0c94516884314d23b8c13e8389071602cc3838703076a0bbc26686c3039a314c107833083fb0bfc2fb820683c7053c4f58057145a078c17f8206829f09544c5822112320c1c4ab81fd1432053c2fb812b063b441410341fd80ae28b4183895704aa262c1108919063a28940fe89cf220a4424842811900ea082c09c8589142a20245108a7f22763fa4414431d84aa262c1838c2112ad0c1e1838a2a862b4414090830e860f28bc110891904aa262c02b8a2d0ce60c14183430f8afe01d2182d0990076087c13e8e13109d088602b8a2d04420c145128a2f145600940228221145628bc5108057145a2854209819b14390c165158221004a01bc0cd82211442285402b8a2d143a104c51742458c863244438805a8443015c516859b139e08841c58a2f0dd6423451542218bc20df42cd89cf04aa262c45f89c50af6286202bc315080a08843268a2500ce262c02b8957042215ec50c83370b06215202bc2210c9a28941878a1d1f5228642998245060a015c4918a14848b0c3c50e82211f5228642998067048908864f5830f143a210c510831d1232077451785a914563b042e7839513b641bc1dc847504410c761878a1d1442019c4c5831d12ae28bc32685a9144a0cae1088ed306610c76332830f143a288451785a9063a11cc41480a503d20c8e0c988bc863b0c541878a1d201200ec50c431582060c744e78a2f0dd60c3c50e8313062a168c50c431d8c9a2fbc5124315863a1c2c3f58314863b273c51789eb07221bac1878a1d19aa0c543268a2f139e1bac512830f143a3ea450c85331bca28aa18ac9cf0c9a28944ab806711fe262a187c1030336193448c830f12ae289467b8be314310c3e081819b145619341878a250092285448c8ce5008e2862187ca25009228547b4893514310c1e4e782ffa212210403a857f14310be642089e482cb05944db42e581fa0702162c947058904b67cc812c8287050c82a42d583de0442161c8cd0cee080211dc23b066d094e61e918509aa0e4418983b3076a421475a80e703720792113c3c1044e094a158c667184504c6098860083e31b3c3718e88827b04f40f84181827a0602156c13d1fc508fe09e823e855304f47ec4293827a3bda148c13d13250a1609e874484e704f4496424b827a24aa123c13d0495005609e8014846304f47a4422d827a0caa110c13d13ed086e09e8da2841b04f477841ff827a35aa0f2c13d0f5d070609e84fe832b04f44ca4169827a45620a4c13d22e104fe09e90e6826f04f45cc4135827a3bb2098c13d0e2904be09e8746823f04f43e34113827a3c42088c13d1e99043e09e8efe821b04f476c40ff827a3be207bc13d1db5036e293841d10120f9472740bd9752064403a40b3876627aa058c37d00e9009e5338f0b13f5006e37b83c91f89004e2b784c109a2133405e856d00260a3c05980b101b61aa400d86230855006e07b8027003600a40888baf091d) (ReplayFast.packedGroup 6 0x110c069800d00161b8c372827b0ca600140628b2107ae38b41ac85650ada30045628b2b16522bcc56e84c9037a3e5a002c61105761124225800b1ce2110c72e87750eee3bd477287330e4a3d3c0028def0c5615b45ba856515f613240b48b72800b05d437186e50dce10744ff8abf0922090c0028ae915a205e47238afd16ee15a479084c316f604dc5b3400582ea1b9437386e3157e38b4002856d02f22b02048c0d3001a002c37186e516a22ab45978e7102e61c9477a80910886112c2248b4d169e23241ac8653163639844874091801a002c5a88aad1ce205cc39387330e4a034c5978023012205dc0d18b49031a060c58d803500161b94373846508b62d345a78b8d079e2b2409f80fb1339060e005826f169105de04886e50dce055c005818d169102460058ae1001a2d445568e71012200340058b51155a39c40b987250ea6002c5a4818915ee30e4584409180ea05cc393873300160244570817d161102460ba800b0dc61b94373875102ae068c0bb8ac900622e340488b4d092210920bbc1750dca1b9c005899d020e2c240bd8af682e7002c37186e50dce0d5c5a681732032369c03b807916362b24019817515c22d24054875102ae0294212417380160d5c5a686e30dca110c2248b4f07ae38b46008ae1177a15b40bc8af681a70034069814984c62d7a069c26304b2002c03980d30dc6194c2218b49163a05242158b6282e31b8c3738177140d056e3718a8f0dca1bec3738d7b106e2d6425f847e81a701cc006863101a5052601a86e70d36271c15f86e31afe035e1088a8e81a71924131808e818b3adc593408f82e6008a009cb2b163e3f44594400d88d61b8c32980d7018a169c009808f001a002c30880d31f7a09ec58e8b0b16920c245b18e9b05b600d407081b9057e263c234809d0461034e00580d304c615b40a48b1b16122d545978af709aa398407f414980ba038c0ad8b0516562c6457981b909aa091c0a4817b1f71056e0ad84d5099a2cf45c182151cce2b5a0adc0e302b62c1c57881bd03c9056e07181b903ca2cf457a82bf01fd035e00982df0d250316009808f001a056c06280d681a71b3413181f0818b004c006800b0dc6031406982df05ae0b6c29685d30ca62ca45a98b3b170a2d1430882150f962b5432a8e671701056e006800b0dca0d1c74d827b06ea0d6c2c785d316a62c5459d87d11601035e00586e301ae056c5948b53162a194c13186111676397477a87251bba3e140bd8aed03062c020adc6e50392174c66e83ac81af002c7de8b6103920eb2047c013001a2a9404785d3157601cc0dc86e30ca618440068aa700162ab4554821505222a7c2668e67156d023e55286e30ca61844553800b155a1b942c78175011e2a8c0da807304f62aa40c68e5d15423b443bc408f801606240b68fbd04f60b6c2344013802611ac0068aa71562002c55681cb0c222a940db8073155208541488a9f098203c4733852d156e174c2668aba80e7098c557401388d6023c0e58611001a002c009815b00e6171c2e980d703220c240dd40d780161bdc1e486cd0da6098c1b48fc502ea05c406b80e31bba1c943958ef50eca397459d8b07166606fc16640d780162d2c5848b2f031e2bda039c6e50a4e163c7e384910322098c0b880730a5a3a540fe4073806a002c06b80f100e61c9439387531dea1ccc1038b4b1c722bda103ce5d04862b1a0fec4d90fb5056e08c800b0d9a1b4c0ad863106120da40b8801a82b7002c01181bb02ea0634316815b088e2d6a0adc00b03fa2d3c0ad8b6c83fb002c0fe8b4b16122d5457b84d3059603fa0fec05d1bba1c940ad8b65161a2dd4269824a82b71b8c37286e7083a27fc258815b034637743938733006a1dec5669021158506ee372858f0ba61f6a009c6e30046023c0e5861100161b9437382070ada004c635810702ae26740d18d0b1d36051422381fd169905160058b4f16ce2c3c6e28ad080271b94103856d0b1e174c2e38023011e002c36681bb088e2d3c5b38b5b028a2c3c5748b7b057a098c0db817d0a2607c4009823e83771b94103856d0b1e174c0e5861100161b3436881bb04c6006c0f888fd041e2db45b28b4d161a2dcc59a82bd01c606dc26888b4841f1b8c36986e5083a022416c83888377072c006800b04f62d6412781ba840f008c04780350396003400581750312061413d83090c5a093c0dd8b5b088e2d945a68b75161a06dc14941bb8016003437186d30dca1bec368841d13fe128c25881b10ad20ad42d280ce811f072c00686e30dca1b9c58f846b0046081c59184471642107425184b1164a2b1426581bb15e6023c56e85691652004458241bb80162c6c15e86e30dce06ec7cb83f11d562b72103c00b1636038c3188b190ada2bcc277817b160907f659a8215159d07466958a6083971b8c235865282ef08444bf417182ea002c0c6818915422b8456f8ae509e22b62006c26f04b205c45ac8aaf00ba002c5a480e30dc61b9437380010576118446483bf128e2d6c24884a301ca00345ae8031051e132c2a08f571616072c0e88bac82e32abc01b817104b200040bb8aaf00162d245b185650ada2d8457c84d5037a0274139417780162d240718b630dc61b3c3668fbf16b6110c40b417181762abc5ad844708d6008a05dc6e308b202ea072cb5909622b2a068c0150e49)) (q (ReplayFast.packedGroup 6 0x1af400980210b0a15b40c4808e80431b343688aff06ee1f6c011835908962bea00dcb6d16e2112455940138dca1bec00580050ca2191c0af87db084e1bdc35e8359096e1b8c1f28012802b0aec0398aa88027002c00286510dee1bec35e815f0fb61a3400f802906b22dc45598b4d16e6131c0de8013032a2cd41318b5880271b94373817502f20564573400d801639c40758aac800f19440114005800a02a4005800d1ce2006c0ba80790e5a1e3c07d837d06ea02440698031000e00cc0b882f1057605a2003c0050046002c06980770c9200c400d800d015239c40ba80790e4e1c8439280d700ba02441758013000e2ce401091051721001e04880d7001a0014011801b0b1a03ec1ba80a9001639c40ba80790062017439282e70dce001c04284f303a6047a003c0050046002c06980770c92003400d809101ae02a4738817500f21c9c390803100ba1c940098035000e016c58380830041001e1758007043207cc199401385ce2c1459383b10d360054009407784de03ea019c6e712fe31244e5403181f609bc00680050046006c054800b1ce205d403c87250f5603ec1be837501ae024406986e30c9200c402d8033160e2c1401080770cda020e00680050036035c04886ed0d3602a40058e7102ea01e4392879f0bba44f46c5861a80ef1a6c58b8b0500161bec14782af0eb609f43f085dd0cb22c447b585f88067008c2c686e50dce016c0198f4101b2341c05540338d36002c738817500f21c940d187e300660e142158b6a80671a6c0198b3d16662cb47e88083167500ce34d877f00ba0aec00a8033022a004a019cb3f168e3f445a24031800a002c06980a9001a39c400d817500f21c9477a877f01f60df406b809116722c4c593803103461f8c5b4838516860a0c34e403180161b9437d86e71e820bac1d88bd9069a2da200dc0fb01ae0034054800500460244069803104de192400d80d11625006e0058e71006601dc392805d0d3603445838b05057600841a3801b0baa05cc0bc807481a305f403a403181f609bc07d80d7001600340548e71000a008c04880d30dca1b9c32480d1160e00c458c8adf00ee055c39381a30e661dec563899d020e092457a40d182b6002c738805d0dca1b9c15d80d102ae04ec56d8add203200843928347002a006c7e88aec81a30aec0ad869b001639c401186cd0da61bdc37286fb0dce05dc5828b2b15ba03441e4801b163e0da41d88107133a056462c84111e9627ba068cb0500ba17547e88af3165203447a9417783460aec02e800b0dce40640108b950e4a1cac1a3876504da006c1d785d502e63c74561801915b505ce5788b03002a3f44580415b80161b943738b3916262bac5938157006a00840d1834704da006c1d785d51a6e2bfa09bc649004503ee07d8725001a034c04880050152035c011864916be1a6c5b1800105760174585801516c23f445ab856917462be207dc00d000a02a40118b5f06ae11945ac40d7801600340548e71000a024406986e30dce271c06b827b00020aec07d800b1f7a056c58540d78dce271c005800d015239c4002809101a604dc15d80d7075e0dc417a89e70f161ca480c80770066312206bc091001a034c00280a9026e035c7e28347004205cc0adc15b142105ce1378b0482b7008c03a81df0b022a1a06bc091001a034c00280a9026e0aec0058e7102ea0dd403c872d0f1e0bcc4f386e7138e421437389c70dc6035a09bc00b1ce22ce4583813702b600cc0188169831a2b7a0adc0770e4a1cb439787530f1e1ef4477891716662cec0ad837510fa2cf415f84c91f422e6c0e981fe82b73f141a3835b1e8a2bd209bcb070046002c37b83af06fa0f2401880770e5a1cbc3c787bd1736245c59e8b3b0c923f42018c6e7006600c456f8019158d03ee0ba80790e5a1e3c179828f151e056c0f688ff1dcd02a6054816902e62a82054c169154204dc07d8ab30122034c55482bb00c2003455c80050dca1b9c3a881771576060c55e84c9015212442498535156d060e0c18005001a2ae40698aa900c2024415d813702ee2aec0118ab50c9213147e88ab103022a920c1c005001a2ae40698aa900c2024415d813702ee159455d40a9955e05a455081370122034c55482bb001a2ae407580050dc61b943c88505051e1edc3dd80a90eee1e3c55382f514f20ebc1a38fc482ef08b45524169826e05a47054173831a2aba0b4c005027f16140114137800a008c048800d1572192434d842b157903ee00284650045001604880d3001a1b8c221800515722aa407d8ab3026e2a9c32981ef0c22394410a877d153e1ea47168e47156a2adc26282dc826f001472540fb800a392c00680051572111455a86e30886194c3158abd0992184404880eb01a62aa4553856d03ca2a8c0da8aa4800b110c04880d3001a002c3718e71000a2ce407d8b71088e2de4329861116be09bc2b68b2715fe397477a87251e9e05ec58940fb801a001422180fb04de2d7a07dc6e3001a194c30880fb16f2034c59c8091164e397410a877d15a61ea47238f0516fd03ee37186e5083a00340698b3901221bec1eb8e2d128e3bac5698b270c220852002c4430122034c37186e5089611240028b35166e107471688c906b212445638b19167a0afc34d8772800b1124225800504de2d6437288c916b5001604882bb0896) (q (ReplayFast.packedGroup 6 0x1b8c29582710176194c58e8b5b04ca184400082151cba2b2c072877d1cce0f3c3d48efd16b9003635486f7001a2d6c2b285d8801b002c002847100462d245af80eb0d32171c37186e50df6018c262844516b230fc02584230922283c58583d90a0e12ec3d9876904962d5a002c00d0ca20012006c013155e004c00886e500362ad4011800d1566111455c85d30ad22a8c00286a9157a134c0058aad057e163c0ba818d154a0b94550400d8026004400685691545003637186e5083a004c00d8ab500c6002c55680050dee1bec00e80210962014472386bd1572108c0068e4b002a2a9c55b84c300162ab400880050d3200c40198aab11da1a5c3c78285156100ce0158eb880630044002869900161bec1478bc7055e04340d987fe8043004c37186e5083a12440058aad000a1a6454f8021157a0afc3b98e4b154d008654f86e30dca1074248800b155a001434c86fb0d5212ec1ec8947058a2a9c3b982bb05722aa43448aaa803b191c002401b8aca0042009c0110aca008c37186e50026349c01186e30dca107400880050016006c5a68b6d0ba61aa4586858f16ea15a40ba82bf09a62bec0e08b5901fa0634573401380460044002869900161244009801d0896111c5bc8b4f0d522df42b482bf15fa0084591877315a2129c5bb84cf01fe2c3a010c44704de2d6a00ec0230dca0044002801b16da174c354858f16ea15a42698afb00162d3400286a916ea0afc00e8b2101fe2c3200ec00b169a00143548b75057e05d407180110d321b94373801d159e013c010828f014a0bcc5f8878b15ce1ca42524021809e096c0d78a46803b1bec04385d70979004e248801100161b8c37286e700262d3c00e85d30962163c56881750a820a3c14b8d23164500760058b4f0dca00445bc801d0b1e15a40ba8afd00422ddc2618031166e06540da8b0e8063098c5ad40218dca001400586f70df61af401180110dc60f647238c01128e2b4457480c5161e03e4010401d800a002c37b86fb0d7a1b94371802300222c3c00e8b7707b2391c600894701f22b4457480c5004321640d28144803b004458785c716f2001400586f70df61af45a780e30dc61b944ff849100ba1a6423984c31d3231ec3da87b3079a1eb4125847916ce164442c81c901360682009c6e30dca1bec02e80230022001400586f70892004c28d80c31626007463d8b7f0056132c0188b27004205ec2b48afe806300ac589800b16a2004400286990dc61b9c6bd8897030221645b440219626002c5a88e7100ba004400286991bba06043968b690f1e216416f88ed112e0a345a1401d9626002c5a880110dc61b941ec8e471802251c56980f915d62c9c42c817d034a363c5b440138dca1b8c011844909220044005858f0ad205d40098b5115fe00745bf83d91c8e251c56981e7164d007601184490996002c5a8817502922ce40ca81b51625004e00884db000a01240e285c48023017c37286e3002200d436886cd0026001420e851b04820f5c25884a31f66007400582c513fe1694369873f0362033a008c013006a017c0198021000a004401880230dc61b9428d8d268063017c0108005002600d401986cd0dca1b44120858f0ada05d40c6803100ba002c5848af115b6038c35481bd184a2c5c78082bf09aa044a018c03500be1b942c7818d02ea008400280130066004401b800b01c206e40188ae10d522bbc15f84d5046100c601981b900be1b942c78175006a1b4436682410ada0084002801300ba002c7c287250e521d4c6128af70d5200c4581401180161b3437286d1169a2c3407180110a3609042c7856d02ea063457d8d6515cd004658686cd0dca1b4403982410b1e3f840c680f115ce004456740738b8e01cc03b84cd192e2dba03bcb0d0b8e01cc734856d15f605ec0dc800b169a038c15f823f04de2c82039cb0d0372002c5a680e300ba2db435484d116ea091c15f8f01025e1f140398afb037605ec0c68c2515cd01ce58681b9031216e437f85d516c900ce02f8023006a008400980050dc61b3437286d100e62c042b6824100662dea039cb1502f606d40058b530d522e1415f80e3004601cc5b98037088e08c45bd84cf046a2e02039c00b16a60afc37186e5083a128c2588b8103ee2b5202fc46b002500d6009846b16162d8401a80210026001437186e50046017c28d841d16b2111c2b68b5a80bf008c0dc800b1692038c02e86e30dee1b9437d8071030a15b40b582e116b6111c5ac841d09461244072851f16ba0bb415b90e10e6100d60098021006a00dc0028b6100162be45a481bd0d522d8c15f84d5013a002c5a480e3046100d600987db08ae008400586e30dee1b9437d8af916922d6471683d7083a251c5658c0109222c741708297017d00ce223851b083a2dca010c0211576004c00286e30dca1f6c22b80330a3610741f28ab28067115c55186e50b1e2abc0ba81bd00be002c5568005031a2a945508c251e021aa455e803189aa091a010cabb00261b9455780210ada3f2c55a84d100c6002c55680050dc61b94290851b083a2a9455981b9079e1aa455e82471e1e10dc13181e280430624557401380422abc0108013154615b455a8ab9000a00c45598445000d00c601080131546062437b86e508ca00c2010c0050042001c37b86e5088600c62ec858e8043002c00286f70df6) (ReplayFast.packedGroup 6 0x28fc52d40cf818601d403389bd000e24e4090808d140e44144ec89de800f019c4de80c300ea0234072802514fa030c03a800d152201fc0688a5b1486034c88f80068187160c0068a910afe3cd407e408d8186023400680cf14b614cc06b88331271033e067896901ae24e41d780e314fa058c4d780e081c7033c4b480d71272037c2c488de81bf0754090856a819f023406b8939075e2a440678f3502c646144ef803b19a2296a067c08d001a035c067893881af2a441d780d701c62a4406b80ed151e25a48158a9101ae03b45478969151a260c4ef83250dea19cc046800d10ea0e2c1ca839306c60e241ba827d00ea0bac4d1884f134a0a6c14c865901be130c092811b07aa07d410640e1935a297a062c19b018a29f449c89bd01c208e403a40e1833624e44de808d140e038452d812b043e338a070c175134103162bd8a5b011a281c0cd89390b0601d42c082550aa226f2046ca91033624e404680c503aa03d2062c0c3152202340cd8939034e066c062408d81fe0e444ef83250716019c4de808d14b6316c3c488de811b29f407f839113be019c4de819b075e24e401d896901c22a3c0248a43011a30744d040ff833629f47608938809f1c2c02740e581fe277c4e280e481ff281c75e8645140d035e53e80d701fe15fc4cc88de81ff066c0068a7d01ae03f67638a5a81f7066c00640f98b5227544ac40f58b06237a071c0e30336003403f8a5b0cd60294503819300ce26f440c887b13be0e2c81f909708e60a1c0ae40ed80f2023c52940e39486066c54680e301cb15ec52d40e3947e0032070c7fd140d035e2e3819b1e69034e5478a4309f2171c548819b1e6a172a068ca5b18a2053c49c40cf8af6304452d40c59272048409588df0b12296a027c665009d030e03389bc817f0c94113880e8177221c4fa400f8176087c0078f3b14c902ee03389c8801f003c4a1405d80ba3172057cc0f188a1f2c5f64005800a04b2054c0050209027600287f28137001470f4095800a1fb2048c005108d023e00284fc810700147744079800a1dc203bc0050ac101ce0028d0280e3001448d406d800a41e2034c00517c1018e002897c80bf0014743405d800a0aaa028c0051fbd013e00286fc80970014370404180820cda022c9c9152225cc4788a9a808344140514037800a1a3c345403586fa1782015c07f14ad00a6386801a8027102c20d8876802319cc4e1400d8052004c51b801114da003401a83fb005500d60088a6d228e29ca015c07f14a100a603389b1002628dc0088a6d12c2084419886c70bfa0fdc1fd80230afa294200fc3f7000d00463268a7514ee004c0088a36802700340098a750c9a29b401a8a73006e080c326801f1efa00a402a907e805300147be80a50cc641e42118069044a03cc3f68146803f080c0158029003e347435d880d1f9900de1018517178a232c2018067016d004e002801314da199c53b8a730ce600340378961004a3a1c46689fa802729dc0068037002500fe2ed85f8806f01145394035800a0034405906914d9009e27b8022801b009c2c1800c80670fe40034027804e0104006403187f2008a013c02700ce26c40ba892900ce12145e68a50804f15ec006402181ce043200ec10104a5003600689fb14ce00743268067136224a4006801d0d3229b40138ec1057a0084528812b19ca0b02010c067125200345368a731d82009c15e82e3136200740108961006208ea010c06712523b041c589b10bbe077442e828f004209f432c904114ee0e5437f85cf17e6411c0948f76806304842bf80ae80430e24188816106610076010801d001a27ec53b89d707223b045334021803a241c03388fb001a242c493805714ed0076494800d13f6299c00e8a7514ee003419281dd1d820e2c1ca8393071209f442e8a730ce619640d380270d7e17942f38129023a0bbc33d820c803b019c4d8401b800a39ea00ac70d03d5003653b8015001a29cc03389b1080a29d43398304802b29dc4b080671362003400a8a6d045629ca00ac2112126211402d400d801a275c4948067062a26c2009c067136230844b0400d80ce00344d840118c9e008c2de8200801b24a44eb884114a1002e0228202800b0034002800b0dee1bec00880130d7a11bc1388279030e09945b180010ada005430b8b5a8027004400286e30026194c13c826504e218440c380148023007400d85a7001a001400586f70df611c400886bd0ba6191c006800b0dee1bec35e84ed0129004600680050d9a004200ec5650037006c002846f004613b403687db0852113200dc00d000a002c37186f70df61af4238865304f209941388611001a002c58e8b6315f22d845af8b4900020afc26a81bd01d60b5200ac005001645a458e8b4900020854565401184ca07c2006c00d04f20012006c013001a001437186e50df6008c0088b5f002a2d6c1ac862b16b2109c2b284b716c20cfc2e48b0a802b2d7c038817500460014031818715f200542228b58802b001437186f70dca1bec025841d08460f341ec84bb01da0504138826505c22c740008b0b007e07bc07e813c802303d426e9114801b004c0058b4900222d7c075800d000a1b8c329826504e218443158001163a2d6c15d821503de1314565811122d2061c58581b515f1004e23880048023001423784dd000a03d4006800b1692)))) (q (q (ReplayFast.packedGroup 6 0x1a64008802f000e005477184732232451c4a6899707d613b439e4113802a2724017800d000e19cc771847504ce265a017c64d138e190c01789c9002a016c4cb8113022a26dc24e901c822b13e4636411392da0032017c113005e25fc037857b0b06240c03a8e131e29044e32689c7002a044c122897e822719341d7870f20d1037e32180068103190402d4049802a013c32689c912fe001c2ef81131206037c13e8049001a43fc4cb807913f226da024c04f02261934003801512fe1994024806d0102025449a89a681bf013c00389030bbe25fc4e4866501320e24188832512f21bac1c891850d96169c0998115001a4174024806d01be26dc1058ccd208d04564e489590a6626dc7d489a68227066c006804f12fe19940368095134e26dc44389c8820f44144cb41058232048c8a280748103041448e8081020d04464378006820f274418a8841146902061928081000e293400a8e8f00b6150c4074081923a020484c827d002a041c0278a4b14d204363398a4c820f00542ef895b04220cdc41385fd02323fa451a4081923a041c040810d19a228d2086c5f70a7a21bc023895a820f27bc48e85f7020e28d4403858107c9041e2c486d700e904160338996806700cc89e410387ee008a080c55d0316063413d40ff929603f6882894e81eb265c108895a8133026404780f501f3019c03e40f58132013c326804681330e14332809913d9039627a80228133023c027820b01320e2c00a864d01be191c02d819b001a039451f8a3d12422932074c3b313dd039652b80f914c9037e00381510f2a030a04cc067070a023c06f912f00361aec04c40df8ca2037c071c64d000d037e0118015011e0e2c02791490187295c4fa8ec1124902de8a38014816343dc00a409981e6232a04ac07d0c9a026203ec64d00fe0054003809500fa02e405b4095807601240068981010e30dc2bf8d11019a04640d680851e56250a03ec665097a025421c401580fa00543268a98802b030c03e86690162005434c8a8480fb005403e80b101be292406180d592ee006a03ec0df1492030c058857b01aa01f206fc0c30162005410240c3816215f4011896f002a283406f8a9901862a0c27d8e7481bf25bc03380d71385035600a8a0d153646140248a7a818715ec058ca610162019c4e188af179902c607d8a61153616440588a7b1d8d02d60ee80e0816309fc0588a9b01aa001c05a86e9040102d654d8015141a298429980b112de02d44f280e3064a0e2c2e388850c9a2a641f680c3127e037c3c4807481870e4c1ca853303463b1c81f859d0dfe030a06ac96f0422080c06a40e3802a28344b7902b1532035e32680d19842001a05ac3910dd602d2058ca610a6600545068a9b016227941c886eb00ce270c05ac0b504a60c4c1198702816300545308a0d00ce270c2e38a9b0162023c54c80d110f62014524805b0c86160c003823d00e903460d18015141a270c1478a9b110a0e2c1ca83931d8e40fc2d886ff01860ee4177812f0f62035c1e88f6b205e034423d40d7a33e034e2ba807481870ec4350821b01d21ec41548f6b233d02c66098a6080fb00ec4f2401580fa0034061801501ae29240588023223e034a058c07d001a030c00a80671386038c058807481c7005454d807d018600f453d800d1d8e162c53040d78186005403e800d007a2a0c54d814f01a701fc530401580ce270c00a8313066624fc03389c30186048403a8f6f00ce270c49f807d0186048408e812915360054006828f110a2a0c53d80d30dd606a44ac906f0b9e0e641cb8f7681a70c4c54d86eb001a22145418a7b039e076c4ac8701072e42142cb906f0a72133c106813503de0d4200ac0671386030c4f2839f043e01d4069893f0472005454140d393ca087c03a8067138601f400680c3016301fc87e8a6080fb09fc061819b00fa01d449f8121220a034a03ec0d7033624fc05880070afe298403e8a4901c633944e140e3863e0de203ec57f14c2035c0588007018619ac032878300f9035e071857f01ad038e0cd893f00ce270c105810300e9035e0cd820b04fe03564718a6081a71e0c4f240b18336034c49f80c300ce0c043c18839045e324432189c313ca1d247399109016209ea069c0c301aa270c06b80d317c9035e03781191fda22ba06ac50b081e0952069c783018503467d680070c9e0172061c06701862a0c4ec89e51386034403a89c50af62982068ca9b13ca1bac386857f20aa00d40548c3a819f080c8348006818b1bac381838b221200d403a40c393b209fc2e38025127e030c17c8a608187279418985c7004a24fc883830e815f279431789e681530c3463b864300ce0c3400881d1000e2f3409380751de604fa008c9c90022271a04bc6670812025a04fc53d0019026e192804a81330ebc023406b832e066c38f40698b4a0032032cef3004501761fa8022807b00bc03f8ead1ede0c0465585d50e1a019c01485810046107401e82b307ca026c02f805d03860a9404c809f054e02a46c9852b01aa0a2c68c82db18ee15942b380650c2229bc6aa814b068201ac36e817b033201a405740a98b7e346405484dd0e32194a046c3f9026d001e00380670189001e061807500ce26f40038939011a08e453e408d818601d403389bd000e24e4090800d011a281c0678029220a290c4ef803b151a) (ReplayFast.packedGroup 6 0x29942d491948057017c012400b804a001600a800b007a01ec1c280fb0326023c002821d075a42e46c982db225e0474015857b051e01bc041867308ea15cc81f8e3f1c52385c2d985b113ea215c1778cee8057002c01e8005011e01740038a9d1422279c00e8080800b01ec1c1800b070a065c07d808f0af61bd4002802b149628fc53140058cd6029430a8005114500ae005857b00f60e2c07d806f1022002c01e807b07060e141c580fb032e023c074802b05c602441048cb311e501ee005857b00f60e2413e828700ba001c005808f01f6028400a81931cf2177c32e8a6908e6043404488ca814300542998a6518ae298a03dc0fb001600f4047831f064a00bc03d853314ca27d4531805713a5020e526810d13de30f44e8407b80ba0c7c0178387064a0c4407d8007002a177c1988e7904161854526806b92022742015c01500b631dc78d80ae801703ec005802b0106002c180806b00f62a1c02e8007225e23e400a4083801601ec387801b005700ac51e400b805601fc03d806b00ba001c0418015029e002c53140838b52020a03dc06b00f600ac51e85a900fe020e7638a34805701ac00a847520de28fc015408180ce00ba035c0fb00d6005403f806f949a28fc532406b814a020c03d870f00ce06c403f80a50cd6003c035405d80de193400a80a101f603cc0b780c9153a2a245268a6508ea1f2402e91330101032600a864300b631dc2f1896d0f860322079c64301f6193400a806f00b631dc78d80f28193293437480c881e7178c52686e90cb209f42bd80c9946a02bc299838b12ba1b2a057ced514990286100864d0c2231dc00a85e30f86324203dc0a50132028403d80af032e08dc68e81930a3d02be07980a5014219ac19140459512280400e89dc806b160c014c70d006a056c0148045024e03f403a802713b24424199833713d21b0c051864d015e1c0a014c067008a00a401a80c8818f0114014803500ce031c064c70d02b6045a063c0fd0b36055c013815c808b00a468c84ed01fa019c38680150276031c0649069129a0112064c0290276031c00a80351956346427680c90baa0e84349815909b203ec38c814700b505660c980291a3200d465583a10a2204ec34980fd02b2031c27680c90baa019c1d185f301e206c4633857b002a01d43218c7705162534526805d14c905661018006827700a40288d18824f019c48180fd004e27640ac40fd8e1a2f9c033802f009e009c076d1050666279c4f486c706221b0c19080148053019c014815f005d00a6093837102c200a43268007004e373c07e402982c200a40338997002a046c23a80ed132e04ec0aa849e82c3019c0af812706e225e44e486eb0b4e0044380415f806a049c1b881570b4e009c38689e91886056e1c583c88053018c093837102b6019c4bc80270052057619b86ab0145056e03385a702ae27240088c0882b344144844127819200d601a884500ce15ec093802702b2265c4d3858100ba15520acc0350af6049c1808075004e055c4e889d3233e0cdc02e86410145055e013910482a344144f44127804e1c34093857b0b82176413a830d00ea0f1c67080a9038e31cc3cd8d0c824f0bf438681270de500d62bd80348297394c0968e5a806b0c3463b842b00b600d40a5805b061a0c0401389d9220a28244f3414b8b4e0c341718067004e1a7c54e80c71daa055c1c582750fed031651f80fa806b0c341718067139229644e34027818a009c0338035029327240958942806b019c2bd80271c26336c01a838b1ede276406c86eb01521c0a062c57b004e019c7098f6f124a269c0a48a6513b2036405480c48293019c2bd802719b6384a013c119036200f438680270bb203c427680ed00be12cc2c08583193e14ac06384d909ba19145e880bd0e32016c07d8015028f31dc63685e322022932013c1c5004e0dc406481278b7e223a013c70d0286019c0768119007a06c42bd8bd100ea051c64f85d303f616040a48127146a009c5314149938e009c4cb41478e1a00f4067410d821a292a0a2ccb51c620a5c6f04121824223fc4844141809e011a09fc26d0ab602f207fc94b112a03fa09ec9971842256a04dc6f5013504ee4cb864d003e001a09bc5830af6240c70981a6826b00446794117826a283c09a864d000e00bc08b8155132e13b42908103094104d60178117132e04cc4bf89c91296240c4e3880500b604d489d857b132e269c740805d0c82001a09ac70d1d45045e099897f0e1a3d8c64085d909da143409a8979022e04dc1718d9e826f1a8c4e3413593921bac0088702826700bc4a58133138e40ac017894b0266271c175813502aa0a6c13e838b13920e4484b8978826700bc09a8155120606a401781330c9a001c09a8155132e240c0ea88a70b1a040c25084ed141d04d60998135138e04dc48181d50b06229a09bc02f07da252a09acc810267240c4db81dd02660a744e48f2b081a044c0344133936e240c01787fd1295008e2278022825f1114011412d888e008a092c4490045048e2258022823f13ec011411d8b22122a006c19d0019046e2dd800c822b067c00641138a860032049c4c30125015602a831a814319940f440498cce0282017c02f0092271a017c02f000e272434c8113002a004408a805b0dd244f408d82571d01045608a8136823719ac28041159392)) (q (ReplayFast.packedGroup 6 0xe3a00cc0350011004e09b8003120626dc00980751c26207a009c9b7138e17442c2811e8013000c4bf81330b4e269c481894b139246144bc83250012271c3fe89b71d8e046a004c9030012004c0ee8583136d004e1da838b0f11002600181330b4e269c48180751c2607544cc81ad136e021c0aa883f015a046a001c019002615f412a802f0006082c0048c03000d004e2bf857b003201fc001857d002609b4066803f04e201445ea809b024a048c6d68dab0ada04fa00cc57f003209bc00140198012000c033853b04e200dc05087170ade02f2001c06700360104024807f00ce00bc00c80030afa004c2bf8075009618e4065404b823e059450240498afa000c00c8067003601040248971023e2592024c00900ce15f40018019003601040688047936e047c4e340418b1200a200dc57f003500fe004803e80370064004801b007f0354023401b802600240038019000615f4025857b04da0134066811f12c6362200cc57f00ce00644c0803e803300240338003002609b4050857b019a362400c807d008d006600480070026191c02d85dd0afa14ec051801901ea02e4331801b1852157200dcc6b19a6029200cc0e5136e23fc4b2400380ce15fc00980030012006402580490af609b4003870f019a006c03b8d888033014402040038afe012c02480190cd615ec00140198096014c2bd8d1100060c0400c82b480070024009800700ee000a029c049018e0104025804909620fac004801310ce001c03b85fe807f00240a080070afa00fc081813c808315fc029806700120154063804b010a029c0278040814f0024003801300ef01d407f821100ed01060048007002600548a383eb1a22046404b80ff008204d44b1409781da00ba042c0b1000d01de4db8c55120501560048013014215ec04d405380ce0122026ca33136d012600480a1001215fc02680070afa004c2bd807700a6040c024405380aa02bc6e78053132d01de03a892f05a6040c0908053a276240a026c0750012001c2be801300fe15ec026892f020602da026c02f010a441462a8908809303d42fd8996807f191c02440098afa00242bd907d0c9a202429380130a7615742bf860d00ea013404d826d00fe00fc8b48277028a36c44b281df12a50136004857f00ea15f42bd907d0c9a20242938013009a01fc10b8052809b15f4004857f002601342bd907d0c9a149c404827900ea014e5e881fa809b00242bf80750a761574306857d0af641f432688090a4e00fc8b482771b6220e40a28848807f3424618817d1b610026326857f007e014c758804d082a15f429d860504e209bc03b80a700b610ac63b82590011014e0268667005500260a58008809b013401f860b0055013601f857f00a615f4009857b0a4e202404d82550212054a01fc64d009600fc2be804d0cce105409c857b1d66345c04b807500b61b5466980151c9a169c064852f08e60312064c57d082a15ec3338e9501e23a7425e40a584da03346d58dad025e04b404d879b17a901362bd804d0026012c2be8527101215fc04dc26d019a36c2026c04d061d022613e805c809b05d401480150afa05d400986431012149c12a804b023209a463b8df1003232fc41c815501fe0a54427404b80fe207201fc0130afe2f4201dcdcf000d004e009803b13b1004e01f803b002615ec2bf804b009a0534052808909da0ac40644089819a1934044404b807e004c20d8d10802700fc04d80cf0a76157400986f5064e012a067c03f00ce02942bf809b0af641f4066864d00ea149c4048cdf125e059462f86388137042404d40c98c9a2022062ccc51286313c544409b8afe00fc03381530a760c9c04d40a58c9e00fe033803e80ab25946e789b68093012402d403f8af6028429d809b007e046402a857d0afe2e1c0508845002a01d401d8007019a451c0bf812301131744052896480ab15f4050853b00aa15fc062807480ab028429d809b0bb6001c01f80890afe01542fc803b12ca15fc03a80a111ea001c081895b183a315404384ed063103164db89031392313c2d385a9081a01a2057c07518aa23d201fc53b0aba0fac003803f0135022629d811080e7031400a405d80ba016a038c015147e269a024d13d000d00f68cf80748057012407d802b007a14cc050801500e227a403389c9062644841004071814203ec015803d00920054002802500be14cc03889cb040226ec188912080e301c40248015010614dc4f38c3d0cfa094c14e40718c9a0282024c049064a01c4039405d802a31dc0f04049832e0c94015803d01f602844aa898d00ba40fc239804880e7065c0c9802b007a03ec00280a100e641a432686450e1e40fc2398049005a042c0448329096d01ce033805d800a01cc012805f002a03ec015803d0a66020c73c89ef132e0174525402b800a00ac82880dd0141029650083ed150d007e00f82288143001c00282028107001400580671296160c2bd816700f72f344af406f8df20014067406d87660e2c1c480fb04fa288a02ec32505d640ac1c5838904fa448c003864300b6301c00a403d800a257c03389a700ba298c005805f13ea0bac01e8007042242144e9832517860014815895e807b0804002895f00ba298c53286e90cee00f402f88cd13e90176002895f00ce269c53280fb00da193452b80070b520caa01eca5701f6) (q (ReplayFast.packedGroup 6 0x224157401980b6178c33980b318e243dc243869f1756018415d8e6301d613143c580f70eee0e643a64017805e00443c18011009e2a7400a800512862a241d7828f13d2004c88480750032005c00385eb0c820fac08f869d0d460cc433a890d0045005e008804f153a00542ef83010c92082408f85f90d3a0fac0818031021a07447cf8059178e027c00b81011a9e09745d04019809e2a745448c7700ba09f41808f9f17722932008c0670022044c00c8007002a00140008011011e00bc001802101320074022893114ae0c947478ce5100e0e2408a800d00b628f41f582870876027200ec005000e00bc04c80251226249400e8c5b01a62422012c005000e005401785df0132009c00e81dd176e3344012402793ea3d045e6402583ba00bc147885713a60c945f983b9076a0e2409482bd072a09f40d48f770cb900860008011011e006400380150bbe0264002828f1286284c54480ab0042027c04a831f10ca10cc13e8289022a00b432e8bf3208e0f34239803901264494034402180ce2a240108005007e00ba010ca65142600140198942802300040028011004e01e401280211286284c5448a6500672fcc082801a804b0004013807901f10086013800101320044192838904fa001400c8007002a01e4534868309220a3c0198021124a215c52b80250186411c0ee839500721adc74b4021804e000404c8011064a0e2413e8019000e005403c8a690d06177c32e84770d320a3c76388870b661bfc43583b300420ed2019c0bb1401009e000809900220c941c4827d0032001c00a8005051e288c52689ef14d21a043418067005e009c7d48094804f213448e8033146a32140d381ab066e010c0e681d91ead00460338010804b24944fa8bf314ad004600c8007002a0004002802f000600440128079008a05442d48bc8804b177c0a88bcb1cf201aa008c0d91e82007400d40018006000400a80670021007e76a870300b61b0404685528003007c00a8005004a009c000894314262a24033801b17e5000600c8007000a184419283470bbe19cc6e083211dc609f4361838907161c1c06184cd006e0ed41d982e7037203340738251021e0dd40004037922628044188091005e0dbc082881f00e9009e00f8019002a009c0034025803e006400a8007004a009e02d913d0ce23a3c335882c804b007c00a80670032001c00285df005e0094532801b011a32e2012c02f064a001419086c3053e0cca00fc019002a001c002828f128222345088067005e0c5c001883b14c62fcc19b8cb9150e084c1f5803108fe0fcc3358515018212da00cc0810032153400f864d0049006600280150032009c1158942804f193400a8019004e00dc1928347025620c44138807062e376c36386c30416010c1f583210bd6284c448805b18ee44cc30e867907a204c201bc00512822a7441388071d1e082c1f585eb00b5009e00c80150456299200cc015065e1934008c0110031007e326832f002a007c19280bf03f100965328067005e2a7400a80051286284c334832f003e0c9405f805b180e09f41c483b707162a241da858903aa01d200fc011002a000c00cca6313ea29944c189d2802300140178011025603b2008c027128100260048011006a0092008c009005603ec0508667000600440338071132d004600480a10056198433380150106000c008801914c627d44e98a3505d60c9403640198012009462d80ee8023000c00480250022160c03a89c514c9004600480a1005619843338025000600444fa807313dd004600a80030b0601d44c189c514c5002600180090032004400f80370cc6017c01d864d0082001a01dc64d000e000c4a7890919ee274a01bc0110c9a001c00c8009065e000c01b803b008203644e980a307f60cd436385fc80830cbc1898041003a25cc00d910e80830cbc4a98f41221d00ee19789d101ea421201bc035003f004400c8009000600dc01d80410c9a001c023804912be084400f404987f60934108889b0aa9011e1978033020d01060088063006d00ee48489d313ba00ec03189d08077253c78b81d705d201d201bc00300120cbc00c803701b224244ee89cb016a253a01bc0110012000c1898037113627340714037a20a0022008c0110032279c00180091076441200cc01100120cbc00180191136035c04540198006002437a859500f600440048019006e250450885830eb201d200cc019006f193401d4019928228445438beb01c1004601b801100320c9434c8009065e00540208dcf000e139419b882b109d01060018e131e8205b41ba8bc1205500de4ec80198012006401b894f12e6015c4a9403780120cbc0018037007f006c0a84037801200640138037007e000c4e98cf7000d00fe16189ca806f0cbc00180571e824412013c9431212015c4894019804e006400a4027804e0052019ca3502562472013c0090006009c71a832f01b2006c3398c150b52044c2d3803300b601a42398ee301bd00ce2f191330e3a11cc29891970b4e16a4034401b8292299200cc0090032004e36383110d86004a00cc3330011004e189832113d100460018009113601ea004c0670012191c00189a700b6193401980068013004c4e380091206272400c89b703ae01d410f89790dd600448cb805b0c92011c2e5401183ae01d44e489c70b92004438186a10716) (ReplayFast.packedGroup 4 0xc0048081002200243c1801d000e000452b893110822772000c007002200243c1832f00020054009800500160bea002c01100121e0c0008015002632f4002400b8012003c00a80010d320044006867300160742007c007065e16a400d90ef14c9003600889db14ca002e0078e7f1499001e008800b0e1a00a466d81430bb20b8c05484ed0d420006000864d000e0004008804f00ce2002003c0010ca2193400c4001953a298c00e8a87110e002400089e7000e005c002820b00ce00344e3401d806a0042003ca4b14c6005400f80070f2a00740338962803b019c00e8a63003e001c23f8011138e467c07e80750c920df406d401d94960054531801f000e1e541058a9d08fe004402d8c77003a07840338301071609f44e38d8517a600f200fc011001232443218088803b016c63b8ed480330194003401780de00aa008c011001100063c18000801b022c6244005801a004401a8017000a00441c38d8507060f2200bc30100210016033801700320014008804f002a26ec02d80030116211404b4019802200bc0278017002a00143398019003a001c2ef867300220014534827d064242641c486eb0716000c164801f13a500762f586410d3a0fac08f8809126210544038a5680330054008804f075e0a3c00c80070cd20054339869f05c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36625 : (runProg 6 (evenMask 217) (s36625,get4 s36625 0) p36625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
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
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h77 h80 h84 h93 h94 h107 h108 h110 h116 h117 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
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
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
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
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s36625 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4058,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),(R (R Z5636 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1736,Z6811,Z1736,Z1736⟩,⟨(R u116 Z2587 116),(R Z7590 u28 28),(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4702 u60 60) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1044 u29 29),(R (R Z5845 u60 60) u124 124),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1899,(R Z6907 u28 28),Z1899,Z1899⟩,Z2839⟩,⟨⟨(R u1 Z396 1),(R Z4948 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1219 84),Z6222,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2050,Z7122,Z2050,Z2050⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z574,Z5352,Z574,Z574⟩,⟨(R u93 Z1484 93),Z6662,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z7286,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4290,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z892 84),(R (R Z5691 u60 60) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1761,Z6833,Z1761,Z1761⟩,⟨(R (R Z2638 u52 52) u179 179),(R Z7645 u28 28),(R (R Z2638 u52 52) u179 179),(R (R Z2638 u52 52) u179 179)⟩⟩,⟨⟨Z291,(R (R Z4782 u60 60) u124 124),Z291,Z291⟩,⟨Z1103,Z5958,Z1103,Z1103⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6945 u80 80),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z452,Z5015,Z452,Z452⟩,⟨(R u121 Z1270 121),Z6370,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2073,Z7158,Z2073,Z2073⟩,Z3327⟩,⟨⟨(R u77 (R Z647 u69 69) 77),Z5377,(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R u93 Z1581 93),(R Z6733 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u77 Z2336 77),(R (R Z7434 u28 28) u80 80),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4502,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z928,(R Z5739 u117 117),Z928,Z928⟩,⟨Z1814,Z6855,Z1814,Z1814⟩,⟨(R u116 Z2695 116),(R Z7734 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4848 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),Z6034,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,(R Z7038 u80 80),Z1977,Z1977⟩,(R u57 Z2940 57)⟩,⟨⟨Z478,(R (R Z5054 u60 60) u124 124),Z478,Z478⟩,⟨(R Z1337 u94 94),Z6466,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u121 Z2119 121),Z7219,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3385⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R (R Z5410 u60 60) u124 124),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1650,Z6756,Z1650,Z1650⟩,⟨(R u107 Z2434 107),(R Z7461 u80 80),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4643 u60 60) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1004 84),(R (R (R Z5784 u60 60) u117 117) u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u116 Z1856 116),Z6884,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u126 Z2809 126),Z7769,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4896 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1177,Z6126,Z1177,Z1177⟩,⟨(R u71 Z2018 71),Z7082,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z499,(R (R Z5290 u60 60) u124 124),Z499,Z499⟩,⟨Z1386,(R Z6558 u28 28),Z1386,Z1386⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7252 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3470⟩,⟨⟨Z778,(R (R Z5501 u60 60) u124 124),Z778,Z778⟩,⟨(R u65 Z1700 65),(R Z6790 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2515 57),(R Z7526 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4106 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,(R Z5642 u127 127),Z859,Z859⟩,⟨Z1744,Z6817,Z1744,Z1744⟩,⟨(R u116 Z2598 116),(R Z7596 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z263,(R (R (R Z4715 u60 60) u117 117) u124 124),Z263,Z263⟩,⟨(R u93 Z1054 93),(R (R (R Z5852 u60 60) u124 124) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6912,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z2848⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z4964 u60 60) u124 124),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1224,(R Z6306 u80 80),Z1224,Z1224⟩,⟨Z2055,(R Z7132 u28 28),Z2055,Z2055⟩,(R u126 Z3304 126)⟩,⟨⟨(R u108 Z582 108),(R Z5359 u117 117),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6714,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u108 Z2281 108),(R (R Z7401 u28 28) u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4306 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z899,(R Z5702 u117 117),Z899,Z899⟩,⟨Z1765,(R Z6839 u28 28),Z1765,Z1765⟩,⟨(R u116 Z2644 116),Z7677,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R Z295 u69 69),Z4806,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1114,Z5978,Z1114,Z1114⟩,⟨Z1956,Z6965,Z1956,Z1956⟩,(R u116 Z2910 116)⟩,⟨⟨Z457,(R (R Z5034 u60 60) u124 124),Z457,Z457⟩,⟨(R u121 Z1277 121),Z6390,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2078,(R (R Z7192 u28 28) u80 80),Z2078,Z2078⟩,Z3353⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R Z5381 u127 127),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R u93 Z1590 93),(R Z6738 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2404,(R (R Z7444 u28 28) u80 80),Z2404,Z2404⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4530,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5748 u60 60) u117 117) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1825,Z6860,Z1825,Z1825⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7740 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4860,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),Z6058,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),(R Z7043 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2947 57)⟩,⟨⟨Z482,(R Z5204 u117 117),Z482,Z482⟩,⟨Z1358,(R Z6494 u28 28),Z1358,Z1358⟩,⟨(R u121 Z2126 121),Z7227,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3412⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5417 u60 60) u124 124) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1656 u80 80) u94 94),Z6761,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2463,(R Z7467 u80 80),Z2463,Z2463⟩,Z3765⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4662,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5822 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 Z1860 116),Z6889,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z2816 126),Z7809,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4903 u60 60) u124 124) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1196,Z6142,Z1196,Z1196⟩,⟨(R u71 Z2023 71),Z7090,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z519 u43 43),(R (R Z5301 u60 60) u124 124),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1393,Z6582,Z1393,Z1393⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7260,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3488⟩,⟨⟨Z783,(R (R (R Z5508 u60 60) u124 124) u127 127),Z783,Z783⟩,⟨Z1706,(R Z6796 u28 28),Z1706,Z1706⟩,⟨Z2530,Z7546,Z2530,Z2530⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4210,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,(R (R Z5650 u60 60) u124 124),Z882,Z882⟩,⟨Z1751,Z6822,Z1751,Z1751⟩,⟨Z2613,Z7611,Z2613,Z2613⟩⟩,⟨⟨Z269,(R (R (R Z4729 u60 60) u124 124) u127 127),Z269,Z269⟩,⟨Z1077,(R (R (R Z5862 u60 60) u124 124) u127 127),Z1077,Z1077⟩,⟨Z1924,(R Z6935 u80 80),Z1924,Z1924⟩,(R Z2874 u117 117)⟩,⟨⟨(R u65 Z427 65),(R Z4987 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R Z6326 u80 80),Z1235,Z1235⟩,⟨Z2061,Z7140,Z2061,Z2061⟩,Z3317⟩,⟨⟨(R Z593 u80 80),Z5367,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1560,(R Z6721 u28 28),Z1560,Z1560⟩,⟨Z2295,(R Z7406 u80 80),Z2295,Z2295⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4446,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z904 84),Z5710,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1788,(R Z6843 u28 28),Z1788,Z1788⟩,⟨(R u116 Z2649 116),(R Z7692 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4834 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1126 u94 94),Z5994,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1963,(R Z6994 u28 28),Z1963,Z1963⟩,(R u116 Z2917 116)⟩,⟨⟨Z462,(R (R Z5040 u60 60) u124 124),Z462,Z462⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6410 u28 28),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2083,(R Z7196 u80 80),Z2083,Z2083⟩,Z3372⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5395 u60 60) u124 124),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1614,Z6743,Z1614,Z1614⟩,⟨Z2415,(R (R Z7448 u28 28) u80 80),Z2415,Z2415⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4562,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),(R (R Z5766 u60 60) u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1845,Z6866,Z1845,Z1845⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7745 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4881 u60 60) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),Z6074,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),Z7050,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2952 121)⟩,⟨⟨Z486,(R Z5243 u117 117),Z486,Z486⟩,⟨(R (R Z1365 u28 28) u155 155),Z6514,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z7241,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,Z3418⟩,⟨⟨Z764,(R (R Z5462 u60 60) u124 124),Z764,Z764⟩,⟨(R u1 Z1666 1),(R Z6781 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R Z7474 u80 80),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,Z3850⟩⟩,⟨⟨⟨Z159,(R Z4670 u127 127),Z159,Z159⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5830 u60 60) u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6893,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,Z2826⟩,⟨⟨(R u71 Z364 71),Z4931,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1203 u20 20),(R Z6174 u80 80),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2036,Z7100,Z2036,Z2036⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u107 Z538 107),(R (R Z5310 u60 60) u124 124),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u84 Z1425 84),Z6610,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u107 Z2226 107),Z7271,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3495⟩,⟨⟨(R u1 Z817 1),(R Z5607 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1718,Z6801,Z1718,Z1718⟩,⟨(R u121 Z2547 121),Z7560,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4246 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z887 u20 20),(R (R Z5670 u60 60) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1757,(R Z6829 u28 28),Z1757,Z1757⟩,⟨Z2633,Z7626,Z2633,Z2633⟩⟩,⟨⟨Z287,Z4746,Z287,Z287⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z5869 u60 60) u117 117) u124 124),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1937,(R Z6939 u80 80),Z1937,Z1937⟩,Z2878⟩,⟨⟨Z440,(R (R Z5000 u60 60) u124 124),Z440,Z440⟩,⟨(R u57 Z1250 57),Z6350,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2069,Z7152,Z2069,Z2069⟩,Z3322⟩,⟨⟨(R u77 Z632 77),(R Z5372 u127 127),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨Z1572,Z6726,Z1572,Z1572⟩,⟨(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R Z7415 u80 80),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4474,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z909,Z5732,Z909,Z909⟩,⟨(R u107 Z1799 107),Z6849,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2657,Z7707,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z314 7),Z4841,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),Z6010,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1972 u110 110),Z7013,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u116 Z2923 116)⟩,⟨⟨Z470,(R (R Z5045 u60 60) u124 124),Z470,Z470⟩,⟨Z1317,Z6430,Z1317,Z1317⟩,⟨(R u57 Z2100 57),Z7208,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3378⟩,⟨⟨(R u7 Z714 7),Z5403,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6750,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2426 u43 43),(R Z7455 u80 80),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3692⟩⟩,⟨⟨⟨Z87,(R (R Z4582 u60 60) u124 124),Z87,Z87⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5775 u117 117),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 Z1850 116),Z6873,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7751 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z335 7),Z4886,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),Z6102,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),(R (R Z7072 u28 28) u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2957 121)⟩,⟨⟨Z490,(R Z5264 u117 117),Z490,Z490⟩,⟨Z1372,(R Z6538 u28 28),Z1372,Z1372⟩,⟨(R u108 Z2166 108),(R Z7248 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3427⟩,⟨⟨Z772,(R Z5490 u117 117),Z772,Z772⟩,⟨(R u65 Z1692 65),(R Z6785 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z7491 u28 28),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3895⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4687 u60 60) u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5839 u117 117),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1893,Z6898,Z1893,Z1893⟩,Z2832⟩,⟨⟨(R Z386 u80 80),Z4941,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1210,(R Z6194 u28 28),Z1210,Z1210⟩,⟨Z2044,Z7112,Z2044,Z2044⟩,(R u126 Z3201 126)⟩,⟨⟨Z548,(R (R Z5325 u60 60) u124 124),Z548,Z548⟩,⟨Z1432,Z6634,Z1432,Z1432⟩,⟨(R u107 Z2241 107),Z7277,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3503⟩,⟨⟨(R u65 Z843 65),(R Z5628 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1726,Z6807,Z1726,Z1726⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7581,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4034 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4082,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R Z5637 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1739,Z6812,Z1739,Z1739⟩,⟨(R u116 Z2589 116),(R Z7591 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4703 u60 60) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R (R (R Z5848 u60 60) u117 117) u124 124),Z1046,Z1046⟩,⟨Z1902,Z6908,Z1902,Z1902⟩,Z2840⟩,⟨⟨(R u1 Z401 1),(R (R Z4950 u60 60) u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1220 84),Z6230,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2052,Z7123,Z2052,Z2052⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨Z575,Z5353,Z575,Z575⟩,⟨(R u93 (R u77 Z1485 77) 93),Z6670,(R u93 (R u77 Z1485 77) 93),(R u93 (R u77 Z1485 77) 93)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z7398 u80 80),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4294,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z894 84),(R Z5692 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1762,Z6834,Z1762,Z1762⟩,⟨(R u116 Z2640 116),(R Z7647 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z292,Z4791,Z292,Z292⟩,⟨Z1105,Z5962,Z1105,Z1105⟩,⟨Z1951,Z6952,Z1951,Z1951⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z453,(R Z5017 u117 117),Z453,Z453⟩,⟨(R u121 Z1271 121),Z6374,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2074,Z7164,Z2074,Z2074⟩,Z3328⟩,⟨⟨Z652,(R Z5378 u117 117),Z652,Z652⟩,⟨(R u93 Z1582 93),Z6734,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u77 Z2339 77),(R Z7436 u80 80),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4505 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z932,(R (R Z5741 u60 60) u124 124),Z932,Z932⟩,⟨Z1818,Z6856,Z1818,Z1818⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7735 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4852,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R Z6042 u80 80),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),Z7039,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2941 57)⟩,⟨⟨Z479,(R (R (R Z5056 u60 60) u124 124) u127 127),Z479,Z479⟩,⟨(R Z1339 u94 94),Z6474,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7220,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3386⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R (R (R Z5413 u60 60) u117 117) u124 124),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R (R Z1653 u80 80) u94 94),Z6757,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u107 Z2438 107),(R Z7462 u80 80),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4650,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5786 u60 60) u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1857,(R Z6886 u80 80),Z1857,Z1857⟩,⟨(R u126 Z2812 126),Z7776,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4898 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,(R Z6130 u28 28),Z1182,Z1182⟩,⟨(R u71 Z2019 71),Z7084,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z514,(R Z5294 u117 117),Z514,Z514⟩,⟨Z1389,(R Z6566 u28 28),Z1389,Z1389⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z7256 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3471⟩,⟨⟨Z779,(R Z5502 u127 127),Z779,Z779⟩,⟨(R u65 Z1701 65),(R Z6792 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),Z7539,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4114 u60 60) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R (R Z5645 u60 60) u124 124),Z864,Z864⟩,⟨Z1746,Z6818,Z1746,Z1746⟩,⟨(R u116 Z2599 116),Z7598,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z265,(R (R Z4718 u117 117) u127 127),Z265,Z265⟩,⟨(R u93 Z1060 93),(R (R Z5855 u60 60) u124 124),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6916,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,Z2850⟩,⟨⟨(R u65 Z421 65),Z4983,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1225 84),(R (R Z6310 u28 28) u80 80),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2057,(R Z7134 u28 28),Z2057,Z2057⟩,(R u126 Z3305 126)⟩,⟨⟨(R u108 Z587 108),(R (R Z5361 u60 60) u124 124),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1553,(R Z6716 u80 80),Z1553,Z1553⟩,⟨(R u108 Z2283 108),(R Z7402 u80 80),(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4350,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z901 84),(R (R (R Z5703 u60 60) u117 117) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1768,(R Z6840 u28 28),Z1768,Z1768⟩,⟨(R u116 Z2645 116),(R Z7688 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4811 u60 60) u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1121,Z5982,Z1121,Z1121⟩,⟨Z1957,Z6985,Z1957,Z1957⟩,(R u116 Z2911 116)⟩,⟨⟨Z459,Z5036,Z459,Z459⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6398,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2079,(R Z7193 u80 80),Z2079,Z2079⟩,Z3355⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),Z5390,(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R u93 Z1591 93),Z6740,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2405,(R (R Z7445 u28 28) u80 80),Z2405,Z2405⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4542,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z942 u20 20),(R (R Z5750 u60 60) u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1831,Z6862,Z1831,Z1831⟩,⟨(R u116 Z2704 116),(R Z7741 u28 28),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4862,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R Z6062 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z7045,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z483,(R (R Z5206 u60 60) u124 124),Z483,Z483⟩,⟨(R (R Z1362 u28 28) u155 155),Z6498,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R u121 Z2128 121),Z7233,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3413⟩,⟨⟨Z759,(R (R Z5441 u60 60) u124 124),Z759,Z759⟩,⟨(R (R Z1658 u80 80) u94 94),Z6763,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z7468 u80 80),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4665 u60 60) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5825,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6890,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u126 Z2818 126),Z7820,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4921,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1197,Z6150,Z1197,Z1197⟩,⟨Z2024,Z7096,Z2024,Z2024⟩,(R u57 Z3031 57)⟩,⟨⟨(R u107 Z526 107),(R (R Z5305 u60 60) u124 124),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1421,Z6598,Z1421,Z1421⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7265,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3489⟩,⟨⟨Z784,(R (R Z5596 u60 60) u124 124),Z784,Z784⟩,⟨Z1712,Z6797,Z1712,Z1712⟩,⟨(R u121 Z2535 121),Z7547,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4214,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z884,(R (R (R Z5652 u60 60) u124 124) u127 127),Z884,Z884⟩,⟨Z1752,Z6823,Z1752,Z1752⟩,⟨Z2626,Z7612,Z2626,Z2626⟩⟩,⟨⟨Z270,(R (R (R Z4730 u60 60) u124 124) u127 127),Z270,Z270⟩,⟨Z1079,(R (R (R Z5864 u60 60) u117 117) u124 124),Z1079,Z1079⟩,⟨Z1925,(R (R Z6936 u28 28) u80 80),Z1925,Z1925⟩,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨(R u65 Z428 65),(R (R Z4989 u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z6330 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2064,Z7145,Z2064,Z2064⟩,Z3318⟩,⟨⟨(R u93 (R u77 Z628 77) 93),Z5368,(R u93 (R u77 Z628 77) 93),(R u93 (R u77 Z628 77) 93)⟩,⟨Z1562,Z6723,Z1562,Z1562⟩,⟨Z2306,(R Z7412 u80 80),Z2306,Z2306⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4454 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z905 84),(R Z5713 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1789 u43 43),(R Z6845 u28 28),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2651,(R Z7696 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4836 u60 60) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1127 u94 94),Z5998,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1966,(R Z6995 u28 28),Z1966,Z1966⟩,Z2920⟩,⟨⟨Z465,(R Z5041 u127 127),Z465,Z465⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6414,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2089 57),(R Z7197 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3373⟩,⟨⟨Z705,Z5397,Z705,Z705⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6745,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2417,(R (R Z7450 u28 28) u80 80),Z2417,Z2417⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4566,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,Z5768,Z958,Z958⟩,⟨(R u108 Z1846 108),Z6868,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R u116 Z2713 116) u124 124),(R Z7747 u28 28),(R (R u116 Z2713 116) u124 124),(R (R u116 Z2713 116) u124 124)⟩⟩,⟨⟨(R u71 Z332 71),Z4883,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z6082,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),(R Z7068 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2953 121)⟩,⟨⟨Z487,(R (R Z5245 u60 60) u124 124),Z487,Z487⟩,⟨(R (R Z1366 u28 28) u155 155),Z6522,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7242,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3422⟩,⟨⟨Z768,(R (R Z5471 u60 60) u124 124),Z768,Z768⟩,⟨(R u1 Z1672 1),(R Z6782 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2485 108),(R Z7478 u80 80),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3854⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4682,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1013 84),(R (R (R Z5833 u60 60) u117 117) u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1871,Z6894,Z1871,Z1871⟩,Z2827⟩,⟨⟨(R u71 Z366 71),(R Z4933 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1205 u20 20),Z6178,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2038,Z7102,Z2038,Z2038⟩,(R u121 Z3059 121)⟩,⟨⟨Z540,(R (R (R Z5312 u60 60) u124 124) u127 127),Z540,Z540⟩,⟨Z1426,Z6618,Z1426,Z1426⟩,⟨(R u107 Z2230 107),Z7272,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3498⟩,⟨⟨(R u1 Z819 1),(R Z5613 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1720,Z6803,Z1720,Z1720⟩,⟨(R u121 Z2548 121),Z7567,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4262,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z888 u20 20),Z5684,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1758,Z6830,Z1758,Z1758⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z7633 u28 28),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨Z288,(R Z4747 u117 117),Z288,Z288⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R (R Z5871 u60 60) u117 117) u124 124) u127 127),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6940 u80 80),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z2888⟩,⟨⟨Z443,(R Z5008 u117 117),Z443,Z443⟩,⟨(R u57 Z1251 57),Z6358,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2070,Z7153,Z2070,Z2070⟩,Z3323⟩,⟨⟨(R u93 (R u77 Z635 77) 93),Z5374,(R u93 (R u77 Z635 77) 93),(R u93 (R u77 Z635 77) 93)⟩,⟨(R Z1574 u29 29),Z6728,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R Z7416 u80 80),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4486,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z910,(R Z5734 u117 117),Z910,Z910⟩,⟨Z1803,Z6850,Z1803,Z1803⟩,⟨Z2658,Z7712,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z315 7),Z4842,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),Z6018,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1974 u110 110),Z7016,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z2924⟩,⟨⟨Z472,(R (R Z5049 u60 60) u124 124),Z472,Z472⟩,⟨Z1322,Z6438,Z1322,Z1322⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7210,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3380⟩,⟨⟨(R u7 Z722 7),(R Z5404 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,Z6751,Z1637,Z1637⟩,⟨(R u107 Z2428 107),(R Z7456 u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3694⟩⟩,⟨⟨⟨Z88,(R Z4586 u127 127),Z88,Z88⟩,⟨(R u84 Z1001 84),(R (R Z5777 u60 60) u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6875,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7753 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4887 u60 60) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z6110 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2012 71),(R Z7074 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z491,(R (R Z5266 u60 60) u124 124),Z491,Z491⟩,⟨Z1373,(R Z6542 u28 28),Z1373,Z1373⟩,⟨(R u108 Z2177 108),(R Z7249 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3428⟩,⟨⟨Z773,Z5491,Z773,Z773⟩,⟨(R u65 Z1694 65),(R Z6786 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z7494,Z2507,Z2507⟩,Z3923⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4690 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1017 84),Z5840,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1894,Z6900,Z1894,Z1894⟩,Z2833⟩,⟨⟨Z387,Z4944,Z387,Z387⟩,⟨Z1212,Z6202,Z1212,Z1212⟩,⟨Z2047,(R Z7118 u28 28),Z2047,Z2047⟩,(R u126 Z3204 126)⟩,⟨⟨Z551,Z5342,Z551,Z551⟩,⟨(R u84 Z1434 84),Z6642,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z7278,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3505⟩,⟨⟨(R u65 Z845 65),(R (R Z5630 u60 60) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,(R Z6808 u28 28),Z1729,Z1729⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7587,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4094,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R Z5639 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1740,Z6813,Z1740,Z1740⟩,⟨(R u116 Z2590 116),(R Z7592 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4713 u60 60) u117 117) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1049 u29 29),(R (R Z5849 u117 117) u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1908,Z6909,Z1908,Z1908⟩,Z2842⟩,⟨⟨(R u1 Z402 1),(R Z4951 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1221 84),(R Z6294 u80 80),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2053,(R Z7128 u28 28),Z2053,Z2053⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R u108 Z576 108),Z5356,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u93 (R u77 Z1487 77) 93),Z6706,(R u93 (R u77 Z1487 77) 93),(R u93 (R u77 Z1487 77) 93)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z7399 u80 80),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4298 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z895,(R (R Z5696 u60 60) u124 124),Z895,Z895⟩,⟨Z1763,Z6836,Z1763,Z1763⟩,⟨(R u116 Z2642 116),Z7667,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z293,Z4793,Z293,Z293⟩,⟨Z1108,(R Z5970 u80 80),Z1108,Z1108⟩,⟨Z1953,(R Z6961 u28 28),Z1953,Z1953⟩,(R u116 Z2905 116)⟩,⟨⟨Z454,(R (R Z5019 u60 60) u124 124),Z454,Z454⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6378,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2076,Z7166,Z2076,Z2076⟩,Z3351⟩,⟨⟨Z663,Z5379,Z663,Z663⟩,⟨Z1584,Z6735,Z1584,Z1584⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7437 u80 80),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4506 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,(R (R Z5745 u60 60) u124 124),Z935,Z935⟩,⟨Z1819,Z6857,Z1819,Z1819⟩,⟨(R u116 Z2698 116),(R Z7736 u28 28),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4856,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),Z6046,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),Z7040,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2945 57)⟩,⟨⟨Z480,Z5197,Z480,Z480⟩,⟨(R Z1340 u94 94),Z6482,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7222,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3388⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R (R Z5414 u117 117) u127 127),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R Z1654 u94 94),Z6758,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2451 u127 127),(R Z7463 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4654,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z5788 u60 60) u124 124) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6887,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u126 Z2813 126),Z7777,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4899 u60 60) u117 117) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1184,Z6134,Z1184,Z1184⟩,⟨(R u71 Z2021 71),Z7088,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z515 u43 43),(R (R Z5296 u60 60) u124 124),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1390,Z6570,Z1390,Z1390⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7258,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3472⟩,⟨⟨Z780,(R (R (R Z5504 u60 60) u117 117) u124 124),Z780,Z780⟩,⟨(R u65 Z1703 65),Z6793,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2524 57),Z7541,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4115 u60 60) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z869,(R (R (R Z5648 u60 60) u117 117) u124 124),Z869,Z869⟩,⟨Z1749,(R Z6819 u28 28),Z1749,Z1749⟩,⟨(R u116 Z2602 116),Z7605,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z267,(R (R Z4721 u60 60) u124 124),Z267,Z267⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R (R Z5858 u60 60) u117 117) u124 124),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6932 u80 80),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨(R u65 Z422 65),Z4985,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1226 84),(R Z6318 u80 80),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2058,(R Z7136 u28 28),Z2058,Z2058⟩,(R u126 Z3306 126)⟩,⟨⟨(R u108 Z588 108),Z5363,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1558,Z6718,Z1558,Z1558⟩,⟨(R u108 Z2286 108),(R Z7403 u80 80),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3548⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4362 u60 60) u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z902 84),(R (R Z5705 u60 60) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1771,(R Z6841 u28 28),Z1771,Z1771⟩,⟨(R u116 Z2646 116),(R Z7689 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z297 u69 69),Z4831,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1123 u94 94),Z5986,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1960,(R Z6992 u28 28),Z1960,Z1960⟩,Z2914⟩,⟨⟨Z460,Z5037,Z460,Z460⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6402,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2081,(R Z7194 u80 80),Z2081,Z2081⟩,Z3357⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5391,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1604 u127 127),Z6741,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2409,(R (R Z7446 u28 28) u80 80),Z2409,Z2409⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4545 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,(R (R (R Z5752 u60 60) u124 124) u127 127),Z943,Z943⟩,⟨(R (R (R Z1843 u44 44) u52 52) u164 164),Z6863,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z1843 u44 44) u52 52) u164 164)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7742 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4864 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),Z6066,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),Z7046,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2949 121)⟩,⟨⟨Z484,(R Z5218 u117 117),Z484,Z484⟩,⟨(R (R Z1363 u28 28) u155 155),Z6502,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2136,(R Z7238 u28 28),Z2136,Z2136⟩,Z3415⟩,⟨⟨Z761,(R Z5450 u117 117),Z761,Z761⟩,⟨Z1659,(R Z6779 u80 80),Z1659,Z1659⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z7469 u80 80),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,Z3824⟩⟩,⟨⟨⟨Z141,(R (R Z4666 u60 60) u124 124),Z141,Z141⟩,⟨(R u84 Z1010 84),(R (R Z5826 u60 60) u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u108 Z1862 108),(R Z6891 u28 28),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2821 u117 117),Z7822,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z361 71),Z4926,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1198,Z6158,Z1198,Z1198⟩,⟨Z2030,(R Z7097 u28 28),Z2030,Z2030⟩,(R u57 Z3033 57)⟩,⟨⟨(R u107 Z529 107),(R Z5307 u117 117),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u84 Z1422 84),Z6602,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7267,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3491⟩,⟨⟨Z811,(R Z5604 u117 117),Z811,Z811⟩,⟨Z1714,Z6798,Z1714,Z1714⟩,⟨(R u121 Z2541 121),Z7549,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4226,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z885 u20 20),(R (R Z5661 u60 60) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1755,Z6824,Z1755,Z1755⟩,⟨Z2629,Z7613,Z2629,Z2629⟩⟩,⟨⟨Z271,(R (R (R Z4731 u60 60) u124 124) u127 127),Z271,Z271⟩,⟨Z1082,(R (R Z5866 u60 60) u124 124),Z1082,Z1082⟩,⟨Z1928,(R Z6937 u80 80),Z1928,Z1928⟩,(R Z2876 u127 127)⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4990 u127 127),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u57 Z1244 57),(R Z6338 u80 80),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2067,Z7147,Z2067,Z2067⟩,Z3319⟩,⟨⟨(R u77 Z629 77),(R Z5369 u117 117),(R u77 Z629 77),(R u77 Z629 77)⟩,⟨Z1563,Z6724,Z1563,Z1563⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7413 u28 28) u80 80),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4462 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z906 84),(R (R Z5715 u60 60) u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1790 u43 43),(R Z6847 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2652,Z7698,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z306 7),(R Z4837 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1128 u94 94),Z6002,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1969,(R Z6996 u28 28),Z1969,Z1969⟩,(R u116 Z2921 116)⟩,⟨⟨Z466,Z5042,Z466,Z466⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6418,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u57 Z2091 57),(R Z7205 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3375⟩,⟨⟨(R u7 Z710 7),(R Z5399 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6747,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2423 u43 43),(R (R Z7452 u28 28) u80 80),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4574 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,(R Z5770 u117 117),Z969,Z969⟩,⟨(R u116 Z1847 116),Z6869,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2735,(R Z7748 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4884,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1167 71),Z6090,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),(R Z7069 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2955 121)⟩,⟨⟨Z488,(R Z5254 u117 117),Z488,Z488⟩,⟨Z1368,Z6530,Z1368,Z1368⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z7243,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,Z3424⟩,⟨⟨Z770,Z5481,Z770,Z770⟩,⟨(R u1 Z1678 1),(R (R Z6783 u28 28) u80 80),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u108 Z2486 108),(R Z7480 u80 80),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3866⟩⟩,⟨⟨⟨Z163,(R (R Z4685 u60 60) u124 124),Z163,Z163⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5835 u60 60) u124 124),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1879,Z6895,Z1879,Z1879⟩,Z2829⟩,⟨⟨(R u71 Z367 71),(R (R Z4935 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1207 u20 20),Z6182,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2041,Z7106,Z2041,Z2041⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z546,Z5317,Z546,Z546⟩,⟨(R u84 Z1428 84),Z6626,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u107 Z2232 107),Z7273,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3500⟩,⟨⟨(R u1 Z821 1),(R (R Z5615 u60 60) u124 124),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1723,Z6805,Z1723,Z1723⟩,⟨(R Z2556 u117 117),(R Z7568 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4274,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z890 u20 20),(R (R Z5685 u60 60) u124 124),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1759,Z6831,Z1759,Z1759⟩,⟨(R (R Z2635 u52 52) u179 179),Z7636,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨Z289,(R (R Z4749 u60 60) u124 124),Z289,Z289⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z5872 u60 60) u124 124) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6941 u80 80),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z446,(R (R Z5010 u60 60) u124 124),Z446,Z446⟩,⟨(R u121 Z1265 121),(R Z6362 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2071,Z7155,Z2071,Z2071⟩,Z3325⟩,⟨⟨(R u93 (R u77 Z641 77) 93),Z5375,(R u93 (R u77 Z641 77) 93),(R u93 (R u77 Z641 77) 93)⟩,⟨(R Z1579 u29 29),Z6730,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R (R Z2321 u13 13) u61 61) u173 173),(R Z7418 u80 80),(R (R (R Z2321 u13 13) u61 61) u173 173),(R (R (R Z2321 u13 13) u61 61) u173 173)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4490,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z915,(R (R Z5736 u60 60) u124 124),Z915,Z915⟩,⟨(R u107 Z1805 107),Z6851,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2665,Z7713,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z316 7),Z4846,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),Z6026,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1975 u110 110),Z7017,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2928⟩,⟨⟨Z473,(R Z5051 u117 117),Z473,Z473⟩,⟨Z1328,Z6446,Z1328,Z1328⟩,⟨(R u121 Z2115 121),Z7216,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3382⟩,⟨⟨(R u7 Z723 7),(R (R Z5406 u60 60) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1639,Z6753,Z1639,Z1639⟩,⟨Z2429,(R Z7458 u80 80),Z2429,Z2429⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4641 u60 60) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z5781 u60 60) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u108 Z1853 108),Z6877,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7760 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4888 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),Z6114,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),(R Z7075 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z492,(R Z5273 u117 117),Z492,Z492⟩,⟨Z1375,(R Z6546 u28 28),Z1375,Z1375⟩,⟨(R Z2187 u110 110),(R Z7250 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3430⟩,⟨⟨Z774,(R (R Z5492 u60 60) u124 124),Z774,Z774⟩,⟨(R u65 Z1695 65),(R Z6787 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z7505,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3927⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4698,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1023,(R (R Z5841 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1897,(R Z6902 u80 80),Z1897,Z1897⟩,Z2836⟩,⟨⟨(R u1 Z389 1),Z4946,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1213 84),Z6206,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2048,Z7120,Z2048,Z2048⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z557,(R Z5348 u117 117),Z557,Z557⟩,⟨(R u84 Z1437 84),Z6650,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z7282,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3506⟩,⟨⟨(R u65 Z847 65),Z5632,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1732,Z6809,Z1732,Z1732⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7588 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z4042 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4098,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R (R Z5641 u60 60) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,Z6815,Z1743,Z1743⟩,⟨Z2596,(R Z7594 u28 28),Z2596,Z2596⟩⟩,⟨⟨Z247,(R (R (R Z4714 u60 60) u117 117) u124 124),Z247,Z247⟩,⟨(R u93 Z1051 93),(R (R Z5850 u60 60) u124 124),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1919 u69 69),Z6910,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2843⟩,⟨⟨(R u65 Z415 65),Z4958,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1223,(R Z6298 u80 80),Z1223,Z1223⟩,⟨Z2054,(R Z7130 u28 28),Z2054,Z2054⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u108 Z581 108),Z5357,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u93 (R u77 Z1490 77) 93),Z6713,(R u93 (R u77 Z1490 77) 93),(R u93 (R u77 Z1490 77) 93)⟩,⟨(R u108 Z2279 108),(R Z7400 u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4302,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,(R (R Z5700 u60 60) u124 124),Z897,Z897⟩,⟨Z1764,Z6838,Z1764,Z1764⟩,⟨(R u116 Z2643 116),Z7668,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4797 u60 60) u124 124),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1112,Z5974,Z1112,Z1112⟩,⟨Z1954,Z6964,Z1954,Z1954⟩,(R u116 Z2909 116)⟩,⟨⟨Z456,Z5033,Z456,Z456⟩,⟨(R u121 Z1276 121),Z6382,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2077,(R Z7189 u80 80),Z2077,Z2077⟩,Z3352⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R Z5380 u60 60) u124 124),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1585,Z6737,Z1585,Z1585⟩,⟨Z2401,(R Z7439 u80 80),Z2401,Z2401⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4514,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),(R Z5747 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1822,Z6858,Z1822,Z1822⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7738 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4857 u60 60) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),Z6050,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),Z7042,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2946 57)⟩,⟨⟨Z481,Z5202,Z481,Z481⟩,⟨Z1341,Z6490,Z1341,Z1341⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7226,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3390⟩,⟨⟨(R u71 Z748 71),(R (R Z5415 u60 60) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6759,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2454,(R Z7465 u80 80),Z2454,Z2454⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4658 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z5821 u60 60) u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u108 Z1859 108),Z6888,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z2815 126),Z7800,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4901 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1191,Z6138,Z1191,Z1191⟩,⟨(R u71 Z2022 71),Z7089,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z518 u43 43),(R Z5299 u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1391,Z6574,Z1391,Z1391⟩,⟨(R u108 (R u107 Z2221 107) 108),Z7259,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3475⟩,⟨⟨Z782,(R (R Z5506 u60 60) u124 124),Z782,Z782⟩,⟨(R u65 Z1704 65),Z6795,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2525 57),Z7543,(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R (R Z3967 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4118 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z873,(R (R Z5649 u117 117) u127 127),Z873,Z873⟩,⟨Z1750,Z6821,Z1750,Z1750⟩,⟨Z2611,Z7607,Z2611,Z2611⟩⟩,⟨⟨Z268,(R (R Z4722 u60 60) u124 124),Z268,Z268⟩,⟨Z1076,(R (R Z5860 u60 60) u124 124),Z1076,Z1076⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6933 u80 80),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R (R Z2873 u117 117) u127 127)⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4986,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1232,(R Z6322 u80 80),Z1232,Z1232⟩,⟨Z2059,Z7138,Z2059,Z2059⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u108 Z592 108),Z5366,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1559,Z6720,Z1559,Z1559⟩,⟨(R (R u108 Z2294 108) u124 124),(R Z7404 u80 80),(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,Z3550⟩⟩,⟨⟨⟨Z35,Z4426,Z35,Z35⟩,⟨(R u84 Z903 84),(R (R (R Z5707 u60 60) u124 124) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1787 u43 43),(R Z6842 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2647 116),(R Z7690 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R Z298 u69 69),Z4832,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1124 u94 94),(R Z5990 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1962,(R Z6993 u28 28),Z1962,Z1962⟩,(R u116 Z2916 116)⟩,⟨⟨Z461,(R Z5038 u117 117),Z461,Z461⟩,⟨Z1288,Z6406,Z1288,Z1288⟩,⟨Z2082,(R Z7195 u80 80),Z2082,Z2082⟩,Z3359⟩,⟨⟨(R u77 Z683 77),(R Z5393 u117 117),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨Z1606,Z6742,Z1606,Z1606⟩,⟨Z2411,(R (R Z7447 u28 28) u80 80),Z2411,Z2411⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4546 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z947 84),(R Z5764 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z1844 u44 44) u52 52) u164 164),Z6864,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z1844 u44 44) u52 52) u164 164)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7743 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4866 u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z6070,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),Z7048,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2951 121)⟩,⟨⟨Z485,(R (R Z5220 u60 60) u124 124),Z485,Z485⟩,⟨(R (R Z1364 u28 28) u155 155),Z6506,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z7240,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,Z3417⟩,⟨⟨Z762,(R (R Z5452 u60 60) u124 124),Z762,Z762⟩,⟨(R u1 Z1663 1),(R Z6780 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7471 u80 80),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3825⟩⟩,⟨⟨⟨Z156,(R (R Z4667 u60 60) u124 124),Z156,Z156⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5827 u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 Z1863 116),Z6892,(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2825⟩,⟨⟨(R u71 Z363 71),Z4927,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1202,Z6166,Z1202,Z1202⟩,⟨Z2035,Z7099,Z2035,Z2035⟩,(R (R Z3043 u43 43) u60 60)⟩,⟨⟨(R u107 Z535 107),(R (R (R Z5308 u60 60) u117 117) u124 124),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1423,Z6606,Z1423,Z1423⟩,⟨(R u108 (R u107 Z2225 107) 108),Z7269,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3493⟩,⟨⟨(R u1 Z814 1),(R (R Z5606 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1717,Z6799,Z1717,Z1717⟩,⟨(R u121 Z2542 121),Z7558,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4230,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z886 u20 20),Z5666,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1756,Z6826,Z1756,Z1756⟩,⟨Z2632,Z7622,Z2632,Z2632⟩⟩,⟨⟨Z286,Z4745,Z286,Z286⟩,⟨Z1088,(R (R (R Z5868 u60 60) u124 124) u127 127),Z1088,Z1088⟩,⟨Z1931,(R Z6938 u80 80),Z1931,Z1931⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4996,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u57 Z1245 57),(R Z6346 u80 80),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2068,Z7149,Z2068,Z2068⟩,Z3321⟩,⟨⟨(R u93 (R u77 Z631 77) 93),(R (R Z5371 u60 60) u124 124),(R u93 (R u77 Z631 77) 93),(R u93 (R u77 Z631 77) 93)⟩,⟨Z1571,Z6725,Z1571,Z1571⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R Z7414 u80 80),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4470,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z907,(R (R Z5730 u60 60) u124 124),Z907,Z907⟩,⟨(R Z1791 u43 43),Z6848,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2656,Z7705,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z312 7),Z4838,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1129,Z6006,Z1129,Z1129⟩,⟨(R Z1971 u110 110),Z7009,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u116 Z2922 116)⟩,⟨⟨Z469,(R Z5043 u117 117),Z469,Z469⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6422,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2093 57),Z7207,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3376⟩,⟨⟨(R u7 Z713 7),(R (R Z5401 u60 60) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6749 u80 80),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2425,(R Z7454 u80 80),Z2425,Z2425⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4581 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z998 84),(R (R Z5772 u60 60) u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 Z1849 108),Z6871,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7749 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z334,(R Z4885 u117 117),Z334,Z334⟩,⟨(R u71 Z1169 71),Z6098,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),(R Z7071 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2956 121)⟩,⟨⟨Z489,(R (R Z5256 u60 60) u124 124),Z489,Z489⟩,⟨Z1370,(R Z6534 u28 28),Z1370,Z1370⟩,⟨(R u108 Z2164 108),Z7247,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3425⟩,⟨⟨Z771,(R (R Z5486 u60 60) u124 124),Z771,Z771⟩,⟨(R u65 Z1689 65),(R Z6784 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2497 108),(R Z7482 u80 80),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3868⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4686 u60 60) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z5837 u60 60) u124 124) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1885,Z6896,Z1885,Z1885⟩,Z2830⟩,⟨⟨(R u71 Z370 71),(R Z4936 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1209 84),Z6190,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2042,Z7111,Z2042,Z2042⟩,(R u126 Z3200 126)⟩,⟨⟨Z547,(R Z5323 u117 117),Z547,Z547⟩,⟨(R u84 Z1431 84),Z6630,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u107 Z2233 107),Z7275,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3501⟩,⟨⟨(R u1 Z823 1),Z5626,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1724,Z6806,Z1724,Z1724⟩,⟨Z2560,(R Z7578 u28 28),Z2560,Z2560⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4286,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z891 84),(R Z5689 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1760,Z6832,Z1760,Z1760⟩,⟨(R (R Z2636 u52 52) u179 179),Z7640,(R (R Z2636 u52 52) u179 179),(R (R Z2636 u52 52) u179 179)⟩⟩,⟨⟨Z290,(R Z4750 u127 127),Z290,Z290⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5954,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6943 u80 80),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z450,Z5013,Z450,Z450⟩,⟨(R u121 (R u93 Z1268 93) 121),Z6366,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2072,Z7157,Z2072,Z2072⟩,Z3326⟩,⟨⟨(R u93 (R u77 Z644 77) 93),Z5376,(R u93 (R u77 Z644 77) 93),(R u93 (R u77 Z644 77) 93)⟩,⟨(R u93 Z1580 93),Z6731,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2332,(R Z7427 u80 80),Z2332,Z2332⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4498 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,(R Z5737 u127 127),Z917,Z917⟩,⟨(R u107 Z1808 107),Z6853,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u116 Z2693 116),Z7722,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4847 u60 60) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),Z6030,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1976 u110 110),Z7030,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z2939 57)⟩,⟨⟨Z476,(R (R (R Z5052 u60 60) u117 117) u124 124),Z476,Z476⟩,⟨(R Z1336 u94 94),Z6458,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u121 Z2117 121),(R Z7217 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3384⟩,⟨⟨(R u7 Z725 7),(R Z5407 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1641,(R Z6754 u28 28),Z1641,Z1641⟩,⟨(R u107 Z2432 107),(R Z7460 u80 80),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4642 u60 60) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5783 u117 117),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u108 Z1855 108),Z6882,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2745 u61 61) u181 181),(R Z7762 u28 28),(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4892 u60 60) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),Z6118,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),(R Z7077 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2963 121)⟩,⟨⟨Z493,(R (R Z5275 u60 60) u124 124),Z493,Z493⟩,⟨Z1379,(R Z6550 u28 28),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z7251 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3469⟩,⟨⟨Z777,(R (R Z5497 u60 60) u124 124),Z777,Z777⟩,⟨(R u65 Z1698 65),(R Z6788 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),(R Z7524 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3931⟩⟩,⟨⟨⟨Z189,(R (R Z4701 u60 60) u124 124),Z189,Z189⟩,⟨Z1024,(R Z5842 u127 127),Z1024,Z1024⟩,⟨Z1898,Z6904,Z1898,Z1898⟩,Z2838⟩,⟨⟨(R u1 Z395 1),Z4947,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u84 Z1215 84),Z6214,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2049,Z7121,Z2049,Z2049⟩,Z3231⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z5350 u60 60) u124 124),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R Z1443 u124 124),Z6654,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z7284,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3517⟩,⟨⟨(R u65 Z849 65),(R Z5634 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1734,Z6810,Z1734,Z1734⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7589 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4046 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36625 ok36625)
