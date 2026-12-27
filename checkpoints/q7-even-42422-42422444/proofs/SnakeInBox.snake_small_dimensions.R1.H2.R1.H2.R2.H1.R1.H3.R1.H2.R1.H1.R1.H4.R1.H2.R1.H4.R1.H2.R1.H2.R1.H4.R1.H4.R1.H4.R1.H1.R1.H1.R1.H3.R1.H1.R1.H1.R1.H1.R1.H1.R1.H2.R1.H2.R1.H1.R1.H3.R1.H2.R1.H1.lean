import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s33606 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918828891043889196) (lf 8191237155624174780436) (lf 155653)) (node (lf 1335331) (lf 810742498040643628) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 1080969471202066496) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175186156) (lf 1130534359092019232) (lf 16175186156) (lf 16175186156))) (node (node (lf 221195) (lf 864793392365174842) (lf 7305631313796454940698) (lf 221195)) (node (lf 90067113590792198824411146) (lf 1035926877187260468) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 8412724216084984234060) (lf 1728595) (lf 1728595)) (node (lf 3449251) (lf 1103500669115629636) (lf 3449251) (lf 3449251))) (node (node (lf 1812127763) (lf 136347495596043) (lf 108864000032838) (lf 1812127763)) (node (lf 16174686381) (lf 8855473082258443518004) (lf 16174686381) (lf 16174686381)) (node (lf 1126021967331803290) (lf 137999716098084) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3440955) (lf 6493974564656153624584) (lf 3440955) (lf 3440955))) (node (node (lf 120409073885339) (lf 8412526031313100505116) (lf 120409073885339) (lf 120409073885339)) (node (lf 450591) (lf 1080990361923141686) (lf 450591) (lf 450591)) (node (lf 131407143526599) (lf 16442884116) (lf 131407143526599) (lf 131407143526599)) (node (lf 3285391) (lf 7453205258689818394636) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597575) (lf 864790093830291508) (lf 6493974572352735019030) (lf 1597575)) (node (lf 1351717) (lf 7527136367765052981292) (lf 1351717) (lf 1351717)) (node (lf 118760746303624) (lf 9150611986836148224064) (lf 118760746303624) (lf 118760746303624)) (node (lf 2056439) (lf 1130534359360454692) (lf 2056439) (lf 2056439))) (node (node (lf 81000834017446539126980612) (lf 1116994971498381370) (lf 972878685319921696) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 864790090139303988) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308436063486509076) (lf 1080983764853276756) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3244303) (lf 1130525565817438282) (lf 3244303) (lf 3244303))) (node (node (lf 46732801122323) (lf 1035951068926492768) (lf 8191246189211708604484) (lf 46732801122323)) (node (lf 12550840499) (lf 918839882200645686) (lf 12550840499) (lf 12550840499)) (node (lf 123160269373598) (lf 134702523547656) (lf 123160269373598) (lf 123160269373598)) (node (lf 3342663) (lf 8781397851398063046664) (lf 3342663) (lf 3342663))) (node (node (lf 1279039888305586188) (lf 8043618171436002656284) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13624713411) (lf 8486403096093294919738) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642343) (lf 1103478675795738646) (lf 66528037642343) (lf 66528037642343)) (node (lf 3449251) (lf 828744804740546580) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 1080962874132037643) (lf 7969759134248457289750) (lf 2483200005)) (node (lf 15369281669) (lf 8486421102795223040044) (lf 15369281669) (lf 15369281669)) (node (lf 981897982156300426) (lf 109958277005384) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2040053) (lf 138001058709546) (lf 2040053) (lf 2040053))) (node (node (lf 81605370723245044590002182) (lf 1116998268757737483) (lf 8191327236412815376420) (lf 81605370723245044590002182)) (node (lf 1062946280693858444) (lf 9150485879449511854132) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 794713) (lf 1117024657037197396) (lf 794713) (lf 794713)) (node (lf 3522845) (lf 1103512765488545886) (lf 3522845) (lf 3522845))) (node (node (lf 188435) (lf 1117018061242564708) (lf 972886378143219782) (lf 188435)) (node (lf 1098979476296319124) (lf 1080973869248479286) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6913040483) (lf 1103475376589717516) (lf 6913040483) (lf 6913040483)) (node (lf 3490135) (lf 7969885227341442498568) (lf 3490135) (lf 3490135))) (node (node (lf 6375596059) (lf 1008892084881096732) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 9150566947541339553850) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630363545428901930) (lf 1130491477735243802) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3441023) (lf 7969687075554907602964) (lf 3441023) (lf 3441023)))) (node (node (node (lf 319495) (lf 119855827861558) (lf 891795196571336726) (lf 319495)) (node (lf 12416508069) (lf 1008900881645305900) (lf 12416508069) (lf 12416508069)) (node (lf 1062962225558880396) (lf 1035937872572366920) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3113076) (lf 1130534360165761072) (lf 3113076) (lf 3113076))) (node (node (lf 1187857) (lf 1117004865827602443) (lf 972878685991010346) (lf 1187857)) (node (lf 16040452263) (lf 8265123228703135580212) (lf 16040452263) (lf 16040452263)) (node (lf 16644776136) (lf 8486529217773582450784) (lf 16644776136) (lf 16644776136)) (node (lf 3375405) (lf 8191020976244990836744) (lf 3375405) (lf 3375405))) (node (node (lf 5972959241) (lf 1117024658312331376) (lf 5972959241) (lf 5972959241)) (node (lf 32439015923739) (lf 1008926169741606966) (lf 32439015923739) (lf 32439015923739)) (node (lf 13134604253569890156580) (lf 1130491477332590612) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3506533) (lf 7969660049559096819724) (lf 3506533) (lf 3506533))) (node (node (lf 4362346513) (lf 1026906484061798428) (lf 4362346513) (lf 4362346513)) (node (lf 4899528771) (lf 8412616123096857378880) (lf 4899528771) (lf 4899528771)) (node (lf 7449960527) (lf 1130493677161185312) (lf 7449960527) (lf 7449960527)) (node (lf 85770967351324) (lf 90169885884436) (lf 85770967351324) (lf 85770967351324))))) (node (node (node (node (lf 286739) (lf 94567328809004) (lf 111060607123476) (lf 286739)) (node (lf 3422904355) (lf 900814488306368556) (lf 3422904355) (lf 3422904355)) (node (lf 57729259986953) (lf 8486484164185122619456) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175169712) (lf 1103478676735262756) (lf 16175169712) (lf 16175169712))) (node (node (lf 1269899) (lf 102263910203450) (lf 6494019610548032061466) (lf 1269899)) (node (lf 102816082665643) (lf 7084387492795500675124) (lf 102816082665643) (lf 102816082665643)) (node (lf 5704933395) (lf 8486529206778466173004) (lf 5704933395) (lf 5704933395)) (node (lf 3178761) (lf 1130514570432561222) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 1008926172627337306) (lf 1071967774337515594) (lf 10403094675)) (node (lf 16174817457) (lf 9150666023434607001652) (lf 16174817457) (lf 16174817457)) (node (lf 6510338139) (lf 138002266234954) (lf 6510338139) (lf 6510338139)) (node (lf 3309887) (lf 7969714090555602108424) (lf 3309887) (lf 3309887))) (node (node (lf 8043492070650799079562) (lf 9150395794262824747036) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926222913568) (lf 1117024657037197366) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726941351) (lf 1103503964429336596) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457393) (lf 7969759128750899150860) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1335443) (lf 98965106884660) (lf 7969714098252183502870) (lf 1335443)) (node (lf 10773132750418740527108) (lf 8855301941074556616748) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979623499) (lf 1080969471202246720) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056419) (lf 1103490771497566246) (lf 2056419) (lf 2056419))) (node (node (lf 95118293049477) (lf 105562176651328) (lf 107762877497376) (lf 95118293049477)) (node (lf 1351106279510409228) (lf 8486367063997741006900) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5973270551) (lf 123152416637012) (lf 5973270551) (lf 5973270551)) (node (lf 3408153) (lf 16846094424) (lf 3408153) (lf 3408153))) (node (node (lf 5704687637) (lf 1117015861950873696) (lf 122058944790596) (lf 5704687637)) (node (lf 12550824083) (lf 1026926274868150326) (lf 12550824083) (lf 12550824083)) (node (lf 1843297) (lf 16442785800) (lf 1843297) (lf 1843297)) (node (lf 3457357) (lf 7453250292487068925960) (lf 3457357) (lf 3457357))) (node (node (lf 88521223348365) (lf 8855274910680699322396) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 8043699252721969889338) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227529) (lf 1103489670912180246) (lf 62129454227529) (lf 62129454227529)) (node (lf 3187075) (lf 8191029990041315360788) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 1116991672963498036) (lf 792716004769005590) (lf 11074084997)) (node (lf 125906229436549) (lf 981879282807242796) (lf 125906229436549) (lf 125906229436549)) (node (lf 42336231399437) (lf 8486484168583169130568) (lf 42336231399437) (lf 42336231399437)) (node (lf 16645021926) (lf 16845717546) (lf 16645021926) (lf 16645021926))) (node (node (lf 1433745) (lf 109960491597896) (lf 999900283486847014) (lf 1433745)) (node (lf 7449485359) (lf 8412634130898297126964) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769429) (lf 8855446081551400173658) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195173) (lf 5682227753418909384712) (lf 3195173) (lf 3195173))) (node (node (lf 86871553228934) (lf 1080990363466727526) (lf 13556842570) (lf 86871553228934)) (node (lf 3691405335) (lf 1008918473160097846) (lf 3691405335) (lf 3691405335)) (node (lf 7181459523) (lf 138001058463756) (lf 7181459523) (lf 7181459523)) (node (lf 3473755) (lf 118756383326216) (lf 3473755) (lf 3473755))) (node (node (lf 10805829787) (lf 1080949679992766492) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311491) (lf 9150593969139103825978) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177901) (lf 1130496975293464602) (lf 16175177901) (lf 16175177901)) (node (lf 9328574471) (lf 6493974571253223391252) (lf 9328574471) (lf 9328574471)))) (node (node (node (lf 1368199) (lf 123151745204235) (lf 8191264178321450680342) (lf 1368199)) (node (lf 12416508041) (lf 9150611975841031946284) (lf 12416508041) (lf 12416508041)) (node (lf 6375989323) (lf 1117002666804592712) (lf 6375989323) (lf 6375989323)) (node (lf 909407) (lf 138002266783818) (lf 909407) (lf 909407))) (node (node (lf 2214731785) (lf 123154362794068) (lf 12349472816) (lf 2214731785)) (node (lf 62126769446957) (lf 8855419039062914973748) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232909905947) (lf 1117015860944126048) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178801) (lf 7231799291609604079624) (lf 3178801) (lf 3178801))) (node (node (lf 1261056276323008520) (lf 774704903452196892) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 137451504222362) (lf 1080983764853276726) (lf 137451504222362) (lf 137451504222362)) (node (lf 1099004218327990436) (lf 1130494775867523092) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457383) (lf 6272568601973985820684) (lf 3457383) (lf 3457383))) (node (node (lf 106113677910173) (lf 8855473069064303984668) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217785703672605851654) (lf 918839882737614912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131957436235982) (lf 1130500274231050272) (lf 131957436235982) (lf 131957436235982)) (node (lf 981870490002604060) (lf 8191102047635353419796) (lf 981870490002604060) (lf 981870490002604060))))) (node (node (node (node (lf 1106053) (lf 1116987274648551468) (lf 9932963860) (lf 1106053)) (node (lf 12013838499) (lf 1008900880973873196) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745161) (lf 8412724209487914467392) (lf 57730333745161) (lf 57730333745161)) (node (lf 811059) (lf 1103489671851704356) (lf 811059) (lf 811059))) (node (node (lf 24740957921293) (lf 1026922978950807610) (lf 1071957876719599642) (lf 24740957921293)) (node (lf 783720904639398026) (lf 8043618184630142189620) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698569923) (lf 8855473095452583051340) (lf 14698569923) (lf 14698569923)) (node (lf 3326217) (lf 1130525565549002822) (lf 3326217) (lf 3326217))) (node (node (lf 12013723795) (lf 119856096428122) (lf 15973417070) (lf 12013723795)) (node (lf 1466419) (lf 102260219002934) (lf 1466419) (lf 1466419)) (node (lf 6510338079) (lf 1103464381204840456) (lf 6510338079) (lf 6510338079)) (node (lf 3547567) (lf 6493992579054663139336) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 85767544553500) (lf 1286173) (lf 1286173)) (node (lf 12953452704) (lf 8043645209526441345082) (lf 12953452704) (lf 12953452704)) (node (lf 1108016365720846502) (lf 1103512760522489876) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424627) (lf 999900281742016524) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1089541) (lf 1008905281637974068) (lf 6493992586751244533782) (lf 1089541)) (node (lf 15369281699) (lf 8043681230626878980140) (lf 15369281699) (lf 15369281699)) (node (lf 99740291179273090748661770) (lf 8043699260418551283784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859763) (lf 16845684774) (lf 1859763) (lf 1859763))) (node (node (lf 6346382602072256233604) (lf 1008911878976176192) (lf 7969786163542802956324) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 7527172400960118521908) (lf 130303739125901) (lf 130303739125901)) (node (lf 1540279456575832086) (lf 125351439925332) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 3195163) (lf 16443621486) (lf 3195163) (lf 3195163))) (node (node (lf 99516339626117) (lf 1035953265466703883) (lf 999906876395864132) (lf 99516339626117)) (node (lf 1387172460461703204) (lf 1116998268757737526) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 193520556769312) (lf 1130534357481406472) (lf 193520556769312) (lf 193520556769312)) (node (lf 3424597) (lf 972878683709308936) (lf 3424597) (lf 3424597))) (node (node (lf 86321998758028) (lf 8265006121918684200988) (lf 86321998758028) (lf 86321998758028)) (node (lf 1613893) (lf 1026922976333430842) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004680) (lf 16442900502) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3416479) (lf 6051225691885624573972) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 105562176487478) (lf 972878684648833046) (lf 13221601413)) (node (lf 56628540203047) (lf 94565114216492) (lf 56628540203047) (lf 56628540203047)) (node (lf 182524098150412) (lf 8486511190180933402696) (lf 182524098150412) (lf 182524098150412)) (node (lf 206716307144792) (lf 138001058758704) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1695883) (lf 1026932871938015243) (lf 7453376409769309945894) (lf 1695883)) (node (lf 385063) (lf 9150503893848021368884) (lf 385063) (lf 385063)) (node (lf 8120901717) (lf 8855464095949909688410) (lf 8120901717) (lf 8120901717)) (node (lf 3211559) (lf 7305541231908302716936) (lf 3211559) (lf 3211559))) (node (node (lf 1543675913) (lf 1117019159478976523) (lf 14496366680) (lf 1543675913)) (node (lf 136902151184565) (lf 1117004865827602486) (lf 136902151184565) (lf 136902151184565)) (node (lf 15369789603) (lf 16442818572) (lf 15369789603) (lf 15369789603)) (node (lf 3408225) (lf 5534689831825006821388) (lf 3408225) (lf 3408225))) (node (node (lf 14966579355) (lf 981870487788011548) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 8855473085556978401338) (lf 125907840311429) (lf 125907840311429)) (node (lf 1080994217999302828) (lf 1130512368456482842) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 774704907143184412) (lf 87970862596116) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 4899086345) (lf 126450682740747) (lf 8191327228716233981974) (lf 4899086345)) (node (lf 12416589961) (lf 837768490630168628) (lf 12416589961) (lf 12416589961)) (node (lf 7449862223) (lf 1026932871938080844) (lf 7449862223) (lf 7449862223)) (node (lf 3195139) (lf 138003608961118) (lf 3195139) (lf 3195139))) (node (node (lf 10805715085) (lf 125353386082388) (lf 118759067680816) (lf 10805715085)) (node (lf 91882494649641645491191824) (lf 1008905279691817012) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1558297154224275482) (lf 9150621013826612281444) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375413) (lf 7969669054559328321544) (lf 3375413) (lf 3375413))) (node (node (lf 85232590831888008332066826) (lf 774704904928591900) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 532535) (lf 123152416636982) (lf 532535) (lf 532535)) (node (lf 61029942616135) (lf 1130500273425743892) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309929) (lf 5903651734897633214476) (lf 3309929) (lf 3309929))) (node (node (lf 123705863938193) (lf 810742494550982700) (lf 123705863938193) (lf 123705863938193)) (node (lf 127007486173379) (lf 8486421113790339317824) (lf 127007486173379) (lf 127007486173379)) (node (lf 1080995317645164718) (lf 1130511269347491872) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 85770967531548) (lf 7969759133148945661972) (lf 85770967531548) (lf 85770967531548))))) (node (node (node (node (lf 1597573) (lf 98959670804491) (lf 1071938082557460500) (lf 1597573)) (node (lf 15235080355) (lf 8043618180232095678508) (lf 15235080355) (lf 15235080355)) (node (lf 119310502109321) (lf 9150593972437638709312) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056437) (lf 16845668388) (lf 2056437) (lf 2056437))) (node (node (lf 42333143932933) (lf 102263910383674) (lf 828753601639006240) (lf 42333143932933)) (node (lf 1417261) (lf 8855274923874838855732) (lf 1417261) (lf 1417261)) (node (lf 12544308436063486623812) (lf 1008926169741606996) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3260685) (lf 1130534361642156102) (lf 3260685) (lf 3260685))) (node (node (lf 7748434236364146507923) (lf 1117012562409111563) (lf 1071978769453793374) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 1035930175722176566) (lf 3557187603) (lf 3557187603)) (node (lf 123710025195727) (lf 1103473177297993736) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162439) (lf 828753600028393480) (lf 3162439) (lf 3162439))) (node (node (lf 18143888187405) (lf 1035913683047727132) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 864793390150582330) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 1130491477466808342) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3252619) (lf 6051207677487115059220) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 1026919680415924276) (lf 7969741119849947774998) (lf 4630585349)) (node (lf 11611185285) (lf 918828887621337132) (lf 11611185285) (lf 11611185285)) (node (lf 120410282221763) (lf 981894675970031688) (lf 120410282221763) (lf 120410282221763)) (node (lf 991349) (lf 1103512761730449446) (lf 991349) (lf 991349))) (node (node (lf 7527046286980775231620) (lf 105560230330375) (lf 107763145932836) (lf 7527046286980775231620)) (node (lf 792728653582860428) (lf 8412616116499787612212) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8120901717) (lf 1080990361923141716) (lf 8120901717) (lf 8120901717)) (node (lf 3375389) (lf 1130525566756962392) (lf 3375389) (lf 3375389))) (node (node (lf 98966046916740) (lf 1080989262411497483) (lf 118760544075846) (lf 98966046916740)) (node (lf 101716973740197) (lf 1008916274136809526) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101313184) (lf 1130491476795719692) (lf 15101313184) (lf 15101313184)) (node (lf 3359063) (lf 107761266884616) (lf 3359063) (lf 3359063))) (node (node (lf 2214846487) (lf 8265060165114212745244) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 8265123232001670463546) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076604459) (lf 1130525562327777302) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539325) (lf 828747003763834900) (lf 3539325) (lf 3539325)))) (node (node (node (lf 7231862348606289805445) (lf 112159514787894) (lf 107762206408726) (lf 7231862348606289805445)) (node (lf 15503515811) (lf 8486484153190006341676) (lf 15503515811) (lf 15503515811)) (node (lf 130305886822541) (lf 8486529204579442917448) (lf 130305886822541) (lf 130305886822541)) (node (lf 1121531563521802424) (lf 16443113520) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433759) (lf 112157300195339) (lf 122056931524646) (lf 1433759)) (node (lf 11879702695) (lf 1035926877187506228) (lf 11879702695) (lf 11879702695)) (node (lf 136904298930377) (lf 9150621008329054142554) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162411) (lf 6493920521460625080328) (lf 3162411) (lf 3162411))) (node (node (lf 5972877321) (lf 136347495776267) (lf 999917871512141912) (lf 5972877321)) (node (lf 1531963) (lf 126450682986550) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 1103464382010146836) (lf 1876069) (lf 1876069)) (node (lf 3375461) (lf 6272559594774731063308) (lf 3375461) (lf 3375461))) (node (node (lf 4362346527) (lf 8486511165991677591580) (lf 4362346527) (lf 4362346527)) (node (lf 1026930679425286276) (lf 7527172407557188288576) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856929839) (lf 999883787524096026) (lf 62129856929839) (lf 62129856929839)) (node (lf 85771235541020) (lf 8781370836397368541204) (lf 85771235541020) (lf 85771235541020)))) (node (node (node (lf 13490069641) (lf 136348502523958) (lf 6051252716781923729434) (lf 13490069641)) (node (lf 101166882275464) (lf 98961684086836) (lf 101166882275464) (lf 101166882275464)) (node (lf 14966972615) (lf 8265123241897275113548) (lf 14966972615) (lf 14966972615)) (node (lf 3293443) (lf 138004682702958) (lf 3293443) (lf 3293443))) (node (node (lf 11879587985) (lf 7114227723) (lf 13154844740) (lf 11879587985)) (node (lf 16174686383) (lf 1026919678201331764) (lf 16174686383) (lf 16174686383)) (node (lf 122610245066907) (lf 1117019159479009382) (lf 122610245066907) (lf 122610245066907)) (node (lf 3506485) (lf 7305604282303086018568) (lf 3506485) (lf 3506485))) (node (node (lf 102815008792731) (lf 7084360458003596869660) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959873567) (lf 125351439925302) (lf 3959873567) (lf 3959873567)) (node (lf 61029808365607) (lf 1130511268542185492) (lf 61029808365607) (lf 61029808365607)) (node (lf 3441003) (lf 7305604284502109274124) (lf 3441003) (lf 3441003))) (node (node (lf 1008894837821505680) (lf 8043591158634331406380) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1035941177416278150) (lf 1008911876090396736) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 202317723713640) (lf 16845635616) (lf 202317723713640) (lf 202317723713640)) (node (lf 1116978478823964700) (lf 972878684514615316) (lf 1116978478823964700) (lf 1116978478823964700)))))) (node (node (node (node (node (lf 286725) (lf 918828891312324652) (lf 108861583835156) (lf 286725)) (node (lf 2617548835) (lf 9150395803058917769260) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 1116998268757901376) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507124990128) (lf 1130494776941264932) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 352267) (lf 900822189115768890) (lf 6272631660065350516762) (lf 352267)) (node (lf 90068884478223274941366282) (lf 98963160481844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 696403) (lf 1008918473831350348) (lf 696403) (lf 696403)) (node (lf 3482023) (lf 1130522266879852612) (lf 3482023) (lf 3482023))) (node (node (lf 3422773267) (lf 136348770959444) (lf 1071965575314260038) (lf 3422773267)) (node (lf 132504104607917) (lf 9150620987438333214772) (lf 132504104607917) (lf 132504104607917)) (node (lf 1126020317460381850) (lf 138000118751274) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3473723) (lf 828750301493461000) (lf 3473723) (lf 3473723))) (node (node (lf 120409073901723) (lf 8486313007608072929308) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732417493144888000542) (lf 1117019159478976566) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 131407143526567) (lf 16845537300) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375473) (lf 7969732107153134878732) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1204363) (lf 900818890580885556) (lf 828750302432985110) (lf 1204363)) (node (lf 29140078338083) (lf 864785692092792876) (lf 29140078338083) (lf 29140078338083)) (node (lf 118760746287240) (lf 1035933474525855808) (lf 118760746287240) (lf 118760746287240)) (node (lf 2023651) (lf 1130496976098770982) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017453136196747268) (lf 900825487650652224) (lf 999900283084193824) (lf 81000834017453136196747268)) (node (lf 1351106279510458404) (lf 8043645206227906461748) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6376071251) (lf 1117012562409111636) (lf 6376071251) (lf 6376071251)) (node (lf 3260687) (lf 1071967769841221706) (lf 3260687) (lf 3260687))) (node (node (lf 3557007381) (lf 123154362876000) (lf 111063828348996) (lf 3557007381)) (node (lf 12148170915) (lf 105558753935414) (lf 12148170915) (lf 12148170915)) (node (lf 1008928926708908190) (lf 138001058430984) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162443) (lf 6494019600652427411464) (lf 3162443) (lf 3162443))) (node (node (lf 88521223397525) (lf 8264979100320919928860) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161584323) (lf 900822187169611834) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243913) (lf 1130500273559961622) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473785) (lf 7453160227091591118868) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630814725) (lf 1080962875944468532) (lf 8191120063133374562326) (lf 4630814725)) (node (lf 99517413499013) (lf 918828889097732140) (lf 99517413499013) (lf 99517413499013)) (node (lf 981896882577490058) (lf 1080973869248577608) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007269) (lf 1130512369530224682) (lf 2007269) (lf 2007269))) (node (node (lf 1187979) (lf 1116998270033264704) (lf 891813892429758502) (lf 1187979)) (node (lf 3288719403) (lf 918833285667848244) (lf 3288719403) (lf 3288719403)) (node (lf 729161) (lf 8412724223781565628506) (lf 729161) (lf 729161)) (node (lf 3178785) (lf 1130534363252768862) (lf 3178785) (lf 3178785))) (node (node (lf 253975) (lf 126452897759334) (lf 8781623065464292442182) (lf 253975)) (node (lf 1098977826827436180) (lf 1117002666804314166) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7181475939) (lf 1130496974353940492) (lf 7181475939) (lf 7181475939)) (node (lf 3359067) (lf 8191246156226359771144) (lf 3359067) (lf 3359067))) (node (node (lf 253975) (lf 1026906483659014172) (lf 253975) (lf 253975)) (node (lf 97926681115941660810297348) (lf 8412724206189379584058) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1630361895557480490) (lf 1130493676758532122) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3473791) (lf 8781343814799604269076) (lf 3473791) (lf 3473791)))) (node (node (node (lf 581639) (lf 119852807667723) (lf 8781541974282720559126) (lf 581639)) (node (lf 11208532105) (lf 9150593961442522431532) (lf 11208532105) (lf 11208532105)) (node (lf 129756131000460) (lf 8855473093253559795784) (lf 129756131000460) (lf 129756131000460)) (node (lf 2056429) (lf 134703329247300) (lf 2056429) (lf 2056429))) (node (node (lf 1140957193) (lf 1117004867103031372) (lf 1071957877793341482) (lf 1140957193)) (node (lf 1071953480082866342) (lf 8412697181293080428596) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 136354476007624) (lf 1026943867457142880) (lf 136354476007624) (lf 136354476007624)) (node (lf 3391789) (lf 6124994647185017716744) (lf 3391789) (lf 3391789))) (node (node (lf 1261056276323024916) (lf 6641602571436743295004) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1414162721943142426) (lf 1026940568519524406) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 125909316706469) (lf 1103472078591655956) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539301) (lf 8781316788803793485836) (lf 3539301) (lf 3539301))) (node (node (lf 6509830161) (lf 8855464061865049227292) (lf 6509830161) (lf 6509830161)) (node (lf 6912811079) (lf 900825485704495168) (lf 6912811079) (lf 6912811079)) (node (lf 7449960495) (lf 1103473178908606496) (lf 7449960495) (lf 7449960495)) (node (lf 85767544340491) (lf 8191093040436098662420) (lf 85767544340491) (lf 85767544340491))))) (node (node (node (node (lf 548883) (lf 94565113888779) (lf 7969903248337021779988) (lf 548883)) (node (lf 6644129827) (lf 918828887084285996) (lf 6644129827) (lf 6644129827)) (node (lf 57730333745221) (lf 981890278997311552) (lf 57730333745221) (lf 57730333745221)) (node (lf 958563) (lf 1130500274499485732) (lf 958563) (lf 958563))) (node (node (lf 1400971) (lf 981886982408585274) (lf 828755800259641370) (lf 1400971)) (node (lf 102815948431523) (lf 7379535397975390371892) (lf 102815948431523) (lf 102815948431523)) (node (lf 745555) (lf 1026932872340865100) (lf 745555) (lf 745555)) (node (lf 3211529) (lf 16443293766) (lf 3211529) (lf 3211529))) (node (node (lf 12013707411) (lf 1026940571136852058) (lf 14497022040) (lf 12013707411)) (node (lf 16174686353) (lf 864793387331960886) (lf 16174686353) (lf 16174686353)) (node (lf 6510338139) (lf 2056309) (lf 6510338139) (lf 6510338139)) (node (lf 3350935) (lf 8191075019440519381000) (lf 3350935) (lf 3350935))) (node (node (lf 8043618172539944263818) (lf 837755296490635292) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115288670369) (lf 7379562422871689527354) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 1130525562193559572) (lf 131407143297191) (lf 131407143297191)) (node (lf 3482023) (lf 7969786150348663422988) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 98961684070411) (lf 8191075027137100775446) (lf 1597587)) (node (lf 10773348923200854310916) (lf 9150449846254446313516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 1116998268758081600) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056403) (lf 1130512369261789222) (lf 2056403) (lf 2056403))) (node (node (lf 112710479093893) (lf 105562445086784) (lf 108862389141536) (lf 112710479093893)) (node (lf 97318390292645) (lf 864790091615698996) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375923735) (lf 1080987063388209236) (lf 6375923735) (lf 6375923735)) (node (lf 3490073) (lf 16846143582) (lf 3490073) (lf 3490073))) (node (node (lf 46732801187861) (lf 1117015860944044043) (lf 13154189380) (lf 46732801187861)) (node (lf 837768498751226002) (lf 1035933474257109046) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 193520556818520) (lf 16845438984) (lf 193520556818520) (lf 193520556818520)) (node (lf 3490125) (lf 7305703361494888349704) (lf 3490125) (lf 3490125))) (node (node (lf 720662262378037388) (lf 9150422815860589019164) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235342531) (lf 9150503897146556252218) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738633) (lf 1130511268676403222) (lf 66527500738633) (lf 66527500738633)) (node (lf 3219847) (lf 675621314945531924) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 102263641554998) (lf 882806692101259286) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 1008900880974118956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 182524098199620) (lf 981894677043822664) (lf 182524098199620) (lf 182524098199620)) (node (lf 2039929) (lf 1130525563669954602) (lf 2039929) (lf 2039929))) (node (node (lf 1695889) (lf 109960223342664) (lf 101166210678822) (lf 1695889)) (node (lf 3154468903) (lf 8486421107193269551156) (lf 3154468903) (lf 3154468903)) (node (lf 6510288981) (lf 9150593986731289870426) (lf 6510288981) (lf 6510288981)) (node (lf 3227941) (lf 6051162634893771505672) (lf 3227941) (lf 3227941))) (node (node (lf 10134634630) (lf 1080990361923141643) (lf 8191327257303536304202) (lf 10134634630)) (node (lf 3691307031) (lf 1026932871938015286) (lf 3691307031) (lf 3691307031)) (node (lf 7181459491) (lf 1130511268005314572) (lf 7181459491) (lf 7181459491)) (node (lf 3490139) (lf 122054918258696) (lf 3490139) (lf 3490139))) (node (node (lf 10805829783) (lf 1116978477548601372) (lf 10805829783) (lf 10805829783)) (node (lf 125907840344261) (lf 1026922976736215098) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676941) (lf 1130500273828397082) (lf 15906676941) (lf 15906676941)) (node (lf 123154362793995) (lf 828750302298767380) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1630343) (lf 123154631229494) (lf 118757322850326) (lf 1630343)) (node (lf 12416589989) (lf 9150620983040286703660) (lf 12416589989) (lf 12416589989)) (node (lf 7449731147) (lf 9150666034429723279432) (lf 7449731147) (lf 7449731147)) (node (lf 25636487262) (lf 2007224) (lf 25636487262) (lf 25636487262))) (node (node (lf 3288473609) (lf 123151745449995) (lf 972878686393663536) (lf 3288473609)) (node (lf 62125695672337) (lf 9150566944242804670516) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232909840411) (lf 9150666047623862812768) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211569) (lf 7305586267904576503816) (lf 3211569) (lf 3211569))) (node (node (lf 1269787) (lf 8264916049926136627228) (lf 1269787) (lf 1269787)) (node (lf 1126002723126591642) (lf 1117012562409111606) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9003074083391570215076) (lf 1103475377126588436) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178857) (lf 6493929530858903093260) (lf 3178857) (lf 3178857))) (node (node (lf 123705863954589) (lf 1080949679992946716) (lf 123705863954589) (lf 123705863954589)) (node (lf 113812943986883) (lf 8043699256020504772672) (lf 113812943986883) (lf 113812943986883)) (node (lf 131957436235950) (lf 134702523744288) (lf 131957436235950) (lf 131957436235950)) (node (lf 1008892087498440732) (lf 6494019607249497178132) (lf 1008892087498440732) (lf 1008892087498440732))))) (node (node (node (node (lf 1138821) (lf 1116987273641295883) (lf 130851816718356) (lf 1138821)) (node (lf 15235063971) (lf 94565113970732) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125765) (lf 8486511185782886891584) (lf 119310502125765) (lf 119310502125765)) (node (lf 679987) (lf 1130512369127571492) (lf 679987) (lf 679987))) (node (node (lf 42333143965709) (lf 1035930178205564986) (lf 107762474844186) (lf 42333143965709)) (node (lf 837765199746654346) (lf 8264979113515059462196) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14698569875) (lf 9150621000632472748108) (lf 14698569875) (lf 14698569875)) (node (lf 3178765) (lf 134703462809670) (lf 3178765) (lf 3178765))) (node (node (lf 14161207443) (lf 1080983766665396314) (lf 118759604682840) (lf 14161207443)) (node (lf 3691421747) (lf 981886979388424246) (lf 3691421747) (lf 3691421747)) (node (lf 778331) (lf 1130485978969063432) (lf 778331) (lf 778331)) (node (lf 3359043) (lf 7305649318299359805448) (lf 3359043) (lf 3359043))) (node (node (lf 18143888236565) (lf 981870486713974812) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115221553312) (lf 8265006138411358617658) (lf 106115221553312) (lf 106115221553312)) (node (lf 1071983720075411622) (lf 1130534358286712852) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473779) (lf 107761535320076) (lf 3473779) (lf 3473779)))) (node (node (node (lf 872488965) (lf 1008905281906409524) (lf 7231862349700968775702) (lf 872488965)) (node (lf 125905692565667) (lf 8486403088396713525292) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 8265060189303468556360) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1728691) (lf 1130525563401519142) (lf 1728691) (lf 1728691))) (node (node (lf 7526974222789667537028) (lf 1026926277217255488) (lf 12349374500) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 900818887158333492) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777753) (lf 1080989262411497556) (lf 1777753) (lf 1777753)) (node (lf 3244315) (lf 16846274670) (lf 3244315) (lf 3244315))) (node (node (lf 810733704834072708) (lf 125351439925259) (lf 111063962566726) (lf 810733704834072708)) (node (lf 1387172460461703188) (lf 918844280247222326) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123710025179297) (lf 1130484879725854732) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473749) (lf 999900281473581064) (lf 3473749) (lf 3473749))) (node (node (lf 87971467526284) (lf 9150449837458353291292) (lf 87971467526284) (lf 87971467526284)) (node (lf 46734143692867) (lf 102261695610938) (lf 46734143692867) (lf 46734143692867)) (node (lf 13282196226605860044872) (lf 16845553686) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3441021) (lf 6125012668180596998164) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074183301) (lf 105557411676171) (lf 999900282413105174) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 1080958476085788716) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130305886871749) (lf 1008916274808094792) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905775325369) (lf 1103490772168654896) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1302663) (lf 1026932874555457612) (lf 909818391173873702) (lf 1302663)) (node (lf 7449468967) (lf 981883680853753908) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769417) (lf 9150612001129799385178) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227943) (lf 76974940848136) (lf 3227943) (lf 3227943))) (node (node (lf 5972877333) (lf 1117019160754192486) (lf 130856380121176) (lf 5972877333)) (node (lf 16711622837) (lf 119852807913526) (lf 16711622837) (lf 16711622837)) (node (lf 15504007363) (lf 16845471756) (lf 15504007363) (lf 15504007363)) (node (lf 3440993) (lf 5682263784414951669772) (lf 3440993) (lf 3440993))) (node (node (lf 14966579351) (lf 8855419025868775440412) (lf 14966579351) (lf 14966579351)) (node (lf 1026932878649893058) (lf 1080966172667363386) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1957999) (lf 1103492969715548186) (lf 1957999) (lf 1957999)) (node (lf 810733703893778460) (lf 7969714097152671875092) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 9740205138888510980100) (lf 126453166161974) (lf 972859989864153110) (lf 9740205138888510980100)) (node (lf 101166882275492) (lf 864790088797044788) (lf 101166882275492) (lf 101166882275492)) (node (lf 13893198023) (lf 112157300260940) (lf 13893198023) (lf 13893198023)) (node (lf 3227907) (lf 16443179112) (lf 3227907) (lf 3227907))) (node (node (lf 11879456909) (lf 125351037141003) (lf 122057602613296) (lf 11879456909)) (node (lf 11216124835161333678096) (lf 8855446060660679245876) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1558297154224209946) (lf 1080989262411546724) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391797) (lf 8191029983444245594120) (lf 3391797) (lf 3391797))) (node (node (lf 85232590957989897477251082) (lf 9150359765465805717532) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 532527) (lf 1080987063388209206) (lf 532527) (lf 532527)) (node (lf 61029942616103) (lf 134702523645972) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342697) (lf 6051225687487578062860) (lf 3342697) (lf 3342697))) (node (node (lf 123708011454621) (lf 7084360466799689891884) (lf 123708011454621) (lf 123708011454621)) (node (lf 927851487757353094) (lf 918839884214009920) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407076245678) (lf 1130512368859136032) (lf 131407076245678) (lf 131407076245678)) (node (lf 85771235967004) (lf 96766955749396) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 1138823) (lf 98965375074356) (lf 5903651740395191353366) (lf 1138823)) (node (lf 12013887651) (lf 837764095804915756) (lf 12013887651) (lf 12013887651)) (node (lf 118760746303684) (lf 8486529200181396406336) (lf 118760746303684) (lf 118760746303684)) (node (lf 2007267) (lf 1130525563267301412) (lf 2007267) (lf 2007267))) (node (node (lf 42334217805837) (lf 1080966174479351866) (lf 8191102054232423186464) (lf 42334217805837)) (node (lf 26941055131685) (lf 9150422829054728552500) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308436063486623764) (lf 1026940568519524436) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3293453) (lf 16443326538) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 1117012563684425818) (lf 130854232637544) (lf 1220629)) (node (lf 3959873587) (lf 102261695397942) (lf 3959873587) (lf 3959873587)) (node (lf 123710025195679) (lf 1130494775062216712) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211591) (lf 7305658325498614562824) (lf 3211591) (lf 3211591))) (node (node (lf 1279039888305635348) (lf 1080949679992520732) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033746499) (lf 8855301948771138011194) (lf 5033746499) (lf 5033746499)) (node (lf 62129454243941) (lf 1130493676490096662) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375481) (lf 6124994653782087483412) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1409392645) (lf 98965107064884) (lf 8191102048734865047574) (lf 1409392645)) (node (lf 15369347237) (lf 8043699245025388494892) (lf 15369347237) (lf 15369347237)) (node (lf 120410416439491) (lf 1008916274136907848) (lf 120410416439491) (lf 120410416439491)) (node (lf 958565) (lf 1130534359494672422) (lf 958565) (lf 958565))) (node (node (lf 385041) (lf 105562445267008) (lf 8191237164420267802660) (lf 385041)) (node (lf 1062946280693907620) (lf 8486403092794760036404) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 729173) (lf 1117019159478976596) (lf 729173) (lf 729173)) (node (lf 3440925) (lf 134704670769240) (lf 3440925) (lf 3440925))) (node (node (lf 810733704834072708) (lf 1080989264223535204) (lf 122059079008326) (lf 810733704834072708)) (node (lf 101716973740181) (lf 1026930672914726966) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709958062240) (lf 1103472078054785036) (lf 123709958062240) (lf 123709958062240)) (node (lf 3408215) (lf 882780300735184904) (lf 3408215) (lf 3408215))) (node (node (lf 270367) (lf 8412634117704157593628) (lf 270367) (lf 270367)) (node (lf 55531042054213) (lf 8486484160886587736122) (lf 55531042054213) (lf 55531042054213)) (node (lf 58830516477995) (lf 134700241584150) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359103) (lf 7305604288900155785236) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1105927) (lf 9060384822) (lf 882787997316579350) (lf 1105927)) (node (lf 15503581351) (lf 981879283881033772) (lf 15503581351) (lf 15503581351)) (node (lf 129756131049668) (lf 1026930673317609544) (lf 129756131049668) (lf 129756131049668)) (node (lf 136905573990584) (lf 16845766704) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1695903) (lf 1080976068271767563) (lf 8781623047872106397734) (lf 1695903)) (node (lf 16040468655) (lf 98963160727604) (lf 16040468655) (lf 16040468655)) (node (lf 136354476007624) (lf 1080983764853407834) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195179) (lf 828743704423596040) (lf 3195179) (lf 3195179))) (node (node (lf 2214764553) (lf 136348770959466) (lf 8781650096957661364312) (lf 2214764553)) (node (lf 3959840811) (lf 7114227766) (lf 3959840811) (lf 3959840811)) (node (lf 57731139018789) (lf 1130485979774369812) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391845) (lf 7305577262904345001996) (lf 3391845) (lf 3391845))) (node (node (lf 4362346525) (lf 1008892085552283676) (lf 4362346525) (lf 4362346525)) (node (lf 1026932878448541828) (lf 900825484228100160) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584211047) (lf 1130525562596212762) (lf 7584211047) (lf 7584211047)) (node (lf 837755301926486044) (lf 6272631656766815633428) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 900799099506311300) (lf 136347495350283) (lf 6272613645666841002010) (lf 900799099506311300)) (node (lf 101166882259080) (lf 981883680853508148) (lf 101166882259080) (lf 101166882259080)) (node (lf 16040714439) (lf 981896876067078220) (lf 16040714439) (lf 16040714439)) (node (lf 3318163) (lf 1103490773510832196) (lf 3318163) (lf 3318163))) (node (node (lf 1204243) (lf 9329000532) (lf 13289062470) (lf 1204243)) (node (lf 132504104607919) (lf 8855464075059188760628) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610245001371) (lf 9150666050922397696102) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522869) (lf 7453178234893030866952) (lf 3522869) (lf 3522869))) (node (node (lf 120407194837147) (lf 810733700471226396) (lf 120407194837147) (lf 120407194837147)) (node (lf 483383) (lf 1080989262411497526) (lf 483383) (lf 483383)) (node (lf 61029808136231) (lf 1103490770289606676) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457387) (lf 8781343810401557757964) (lf 3457387) (lf 3457387))) (node (node (lf 1008911880453079196) (lf 8264952087519248678956) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1035941177349128326) (lf 1026926274868314176) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1657386792662138928) (lf 1130525562998865952) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 810742500255236140) (lf 999900282278887444) (lf 810742500255236140) (lf 810742500255236140)))))) (node (node (node (node (node (lf 548869) (lf 94567060373548) (lf 7969885233938512265236) (lf 548869)) (node (lf 2885984291) (lf 837764092583657516) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745223) (lf 8265123235300205346880) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507124990128) (lf 1103475378200330276) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 614411) (lf 900822189384204346) (lf 6493992588950267789338) (lf 614411)) (node (lf 90068884532267570048622602) (lf 1080962874132054068) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107603027) (lf 8855446073854818779212) (lf 6107603027) (lf 6107603027)) (node (lf 3514795) (lf 1130525565414785092) (lf 3514795) (lf 3514795))) (node (node (lf 5570256915) (lf 1008926172358901850) (lf 13557497930) (lf 5570256915)) (node (lf 132503030833297) (lf 1080962874132480052) (lf 132503030833297) (lf 132503030833297)) (node (lf 9224371956382669815962) (lf 138000521404464) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3506491) (lf 7305631303900850290696) (lf 3506491) (lf 3506491))) (node (node (lf 120409073868947) (lf 810733701947621404) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581121) (lf 131948912394294) (lf 1581121) (lf 1581121)) (node (lf 127008828350631) (lf 1103500665894404116) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408241) (lf 6494019602851450667020) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1335435) (lf 900818890849321012) (lf 7305631311597431685142) (lf 1335435)) (node (lf 29140078338053) (lf 8043645201829859950636) (lf 29140078338053) (lf 29140078338053)) (node (lf 1663051) (lf 8855473088855513284672) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 1130500274633703462) (lf 2023635) (lf 2023635))) (node (node (lf 95118293082253) (lf 900825487919087680) (lf 101165808025632) (lf 95118293082253)) (node (lf 1351106279510458380) (lf 8265006135112823734324) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6376071239) (lf 1026943867054456916) (lf 6376071239) (lf 6376071239)) (node (lf 3293455) (lf 1130534361910591562) (lf 3293455) (lf 3293455))) (node (node (lf 5704491029) (lf 1080987065200279648) (lf 909834883848290372) (lf 5704491029)) (node (lf 12148170899) (lf 981890277923356726) (lf 12148170899) (lf 12148170899)) (node (lf 123160269275294) (lf 1130512367248523272) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195211) (lf 7231889363602151653384) (lf 3195211) (lf 3195211))) (node (node (lf 88521223397517) (lf 8412553052910864777244) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235326147) (lf 9150485882748046737466) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755017) (lf 134702523662358) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506553) (lf 82473304375316) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9463472261) (lf 1116991672695062580) (lf 765694407004733462) (lf 9463472261)) (node (lf 125906229502117) (lf 8855355984270085161004) (lf 125906229502117) (lf 125906229502117)) (node (lf 981897982089117834) (lf 1117002666804412488) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007221) (lf 1130514568553513002) (lf 2007221) (lf 2007221))) (node (node (lf 1187975) (lf 918844284475113544) (lf 12349390886) (lf 1187975)) (node (lf 3288719399) (lf 8043699249423435006004) (lf 3288719399) (lf 3288719399)) (node (lf 991321) (lf 8486511200076538052698) (lf 991321) (lf 991321)) (node (lf 3244321) (lf 134706147213416) (lf 3244321) (lf 3244321))) (node (node (lf 450583) (lf 126450951569419) (lf 1071965570348154950) (lf 450583)) (node (lf 1098979476296204436) (lf 112155823800374) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6778806307) (lf 1103478675124649996) (lf 6778806307) (lf 6778806307)) (node (lf 3391835) (lf 8781541966586139164680) (lf 3391835) (lf 3391835))) (node (node (lf 6375596055) (lf 1035913683047972892) (lf 6375596055) (lf 6375596055)) (node (lf 112713432342723) (lf 1008908578226700346) (lf 112713432342723) (lf 112713432342723)) (node (lf 16175177957) (lf 1130494776270176282) (lf 16175177957) (lf 16175177957)) (node (lf 3506559) (lf 6125039689778361270292) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1122439) (lf 119856096297014) (lf 111060741341206) (lf 1122439)) (node (lf 12416589991) (lf 8486529189186280128556) (lf 12416589991) (lf 12416589991)) (node (lf 1695823) (lf 9150620998433449492552) (lf 1695823) (lf 1695823)) (node (lf 2007277) (lf 134703463465030) (lf 2007277) (lf 2007277))) (node (node (lf 2214731789) (lf 119852807913483) (lf 107763548586026) (lf 2214731789)) (node (lf 1450033) (lf 8486484157588052852788) (lf 1450033) (lf 1450033)) (node (lf 136354476007624) (lf 9150612004428334268512) (lf 136354476007624) (lf 136354476007624)) (node (lf 3457325) (lf 6493929528659879837704) (lf 3457325) (lf 3457325))) (node (node (lf 1261056275651919880) (lf 774704901438930972) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 137451504287914) (lf 1035947767908483126) (lf 137451504287914) (lf 137451504287914)) (node (lf 1099008066820260036) (lf 1130493676355878932) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3359079) (lf 5682272791614206427148) (lf 3359079) (lf 3359079))) (node (node (lf 6510092321) (lf 9150611967044938924060) (lf 6510092321) (lf 6510092321)) (node (lf 6912794691) (lf 8855337980866691924032) (lf 6912794691) (lf 6912794691)) (node (lf 132507192058063) (lf 1130494776672829472) (lf 132507192058063) (lf 132507192058063)) (node (lf 85771235786780) (lf 6272640663966070390804) (lf 85771235786780) (lf 85771235786780))))) (node (node (node (node (lf 548899) (lf 94567328989228) (lf 118757188632596) (lf 548899)) (node (lf 11208532131) (lf 94563637575724) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 8855419045659984740416) (lf 48933166948361) (lf 48933166948361)) (node (lf 958547) (lf 134702523777060) (lf 958547) (lf 958547))) (node (node (lf 1663115) (lf 981886982677020730) (lf 12349292570) (lf 1663115)) (node (lf 102816082649251) (lf 7527109350565335220276) (lf 102816082649251) (lf 102816082649251)) (node (lf 6107586627) (lf 8855464088253328293964) (lf 6107586627) (lf 6107586627)) (node (lf 3227913) (lf 16845946950) (lf 3227913) (lf 3227913))) (node (node (lf 14161191059) (lf 1035947767908483083) (lf 14899675230) (lf 14161191059)) (node (lf 132504104607889) (lf 900822184887795766) (lf 132504104607889) (lf 132504104607889)) (node (lf 794719) (lf 138003608412254) (lf 794719) (lf 794719)) (node (lf 3408193) (lf 720650714149552136) (lf 3408193) (lf 3408193))) (node (node (lf 8043618171440365453450) (lf 864776894657511452) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953518256) (lf 7527136375461634375738) (lf 12953518256) (lf 12953518256)) (node (lf 135805189808295) (lf 134700107366420) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359091) (lf 12349177868) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597603) (lf 98965375320116) (lf 720658410730946582) (lf 1597603)) (node (lf 11611185315) (lf 7527172396562072010796) (lf 11611185315) (lf 11611185315)) (node (lf 58829979607107) (lf 9150666030031676768320) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056371) (lf 1130514568285077542) (lf 2056371) (lf 2056371))) (node (node (lf 112711552835717) (lf 981890277923356679) (lf 130852622024736) (lf 112711552835717)) (node (lf 97318390292621) (lf 8855301945472603127860) (lf 97318390292621) (lf 97318390292621)) (node (lf 1540282755513466950) (lf 1117015860944044116) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 3522841) (lf 2007144) (lf 3522841) (lf 3522841))) (node (node (lf 46732801122309) (lf 1117015862219309152) (lf 8191327254005001420868) (lf 46732801122309)) (node (lf 1482805) (lf 105560230330422) (lf 1482805) (lf 1482805)) (node (lf 1585320401457315872) (lf 1130522262853320712) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375445) (lf 96766150443016) (lf 3375445) (lf 3375445))) (node (node (lf 87971467575444) (lf 864776895999770652) (lf 87971467575444) (lf 87971467575444)) (node (lf 14161633475) (lf 981886979388637242) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642313) (lf 1130512368188047382) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375485) (lf 8781325800401094754324) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000375941) (lf 102258474139659) (lf 891813891356016662) (lf 10000375941)) (node (lf 1368103) (lf 1026915279752036396) (lf 1368103) (lf 1368103)) (node (lf 182524098199564) (lf 8855419050058031251528) (lf 182524098199564) (lf 182524098199564)) (node (lf 1693419988130267224) (lf 134701583761450) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1302667) (lf 1117002667811340360) (lf 1071957877524906022) (lf 1302667)) (node (lf 385067) (lf 918833287144243252) (lf 385067) (lf 385067)) (node (lf 66526426865737) (lf 8486529214475047567450) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326245) (lf 6272523563778688778248) (lf 3326245) (lf 3326245))) (node (node (lf 10604437638) (lf 1080990363735162982) (lf 8781650089261079969866) (lf 10604437638)) (node (lf 1396146124410372118) (lf 1035940071326974006) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15504023779) (lf 1130512367516958732) (lf 15504023779) (lf 15504023779)) (node (lf 3318163) (lf 9127657480) (lf 3318163) (lf 3318163))) (node (node (lf 14966595743) (lf 8412697168098940895260) (lf 14966595743) (lf 14966595743)) (node (lf 112713432342661) (lf 8855464078357723643962) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676909) (lf 138001058578458) (lf 15906676909) (lf 15906676909)) (node (lf 136348770959367) (lf 7305631310497920057364) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1122313) (lf 125353386082358) (lf 122055857782806) (lf 1122313)) (node (lf 11879620745) (lf 1116987273641803820) (lf 11879620745) (lf 11879620745)) (node (lf 6375989319) (lf 981896874993287244) (lf 6375989319) (lf 6375989319)) (node (lf 3162371) (lf 2056376) (lf 3162371) (lf 3162371))) (node (node (lf 3288604689) (lf 123154631229524) (lf 107763951239216) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 8412724202890844700724) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 50033349713947) (lf 1035953265735155812) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244337) (lf 7453160220494521352200) (lf 3244337) (lf 3244337))) (node (node (lf 50031738724379) (lf 8412490002516081475612) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362559543) (lf 1026943867054456886) (lf 4362559543) (lf 4362559543)) (node (lf 1099008066820014244) (lf 1130496974890811412) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3211625) (lf 82472767504396) (lf 3211625) (lf 3211625))) (node (node (lf 123708011454623) (lf 1116978477548781596) (lf 123708011454623) (lf 123708011454623)) (node (lf 127007083520195) (lf 8265060184905422045248) (lf 127007083520195) (lf 127007083520195)) (node (lf 1080995317645164718) (lf 138001058627616) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1026906486007955484) (lf 828755799856988180) (lf 1026906486007955484) (lf 1026906486007955484))))) (node (node (node (node (lf 1204357) (lf 1116987274916986924) (lf 8191327227616722354196) (lf 1204357)) (node (lf 11476983971) (lf 1116987273641377836) (lf 11476983971) (lf 11476983971)) (node (lf 110514274869385) (lf 1008911876761583680) (lf 110514274869385) (lf 110514274869385)) (node (lf 1666395640378834994) (lf 1130514568150859812) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 42334217707533) (lf 102261695397895) (lf 882790196339834906) (lf 42334217707533)) (node (lf 837764100167843978) (lf 8412553066105004310580) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 48933972369429) (lf 1117004865827848268) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195149) (lf 138001997692998) (lf 3195149) (lf 3195149))) (node (node (lf 12013756563) (lf 1117012562409111559) (lf 1071975470918910040) (lf 12013756563)) (node (lf 3959857203) (lf 1008908577555300406) (lf 3959857203) (lf 3959857203)) (node (lf 778319) (lf 1130488177992351752) (lf 778319) (lf 778319)) (node (lf 3178821) (lf 90169080578056) (lf 3178821) (lf 3178821))) (node (node (lf 18143888236557) (lf 1008892084880850972) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 8412580091001303466042) (lf 1597507) (lf 1597507)) (node (lf 1108012517094375590) (lf 1130488178931875862) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506547) (lf 5682272796012252938260) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1409359877) (lf 1026919680147488820) (lf 738672809240461334) (lf 1409359877)) (node (lf 125906229436579) (lf 900814490588217388) (lf 125906229436579) (lf 125906229436579)) (node (lf 113813212455107) (lf 918844282260521032) (lf 113813212455107) (lf 113813212455107)) (node (lf 9224480056518695862450) (lf 134701315325990) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7527046280383705464964) (lf 1035933476472012864) (lf 101166076461092) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 8043681235024925491252) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510288981) (lf 1117018059967332436) (lf 6510288981) (lf 6510288981)) (node (lf 3277083) (lf 999917872384557144) (lf 3277083) (lf 3277083))) (node (node (lf 85771907383428) (lf 125353654567012) (lf 909835983359918150) (lf 85771907383428)) (node (lf 11363716796102272647188) (lf 109956800512054) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101313240) (lf 1130485979237498892) (lf 15101313240) (lf 15101313240)) (node (lf 3490133) (lf 101164197412872) (lf 3490133) (lf 3490133))) (node (node (lf 1302559) (lf 8855337961075482624028) (lf 1302559) (lf 1302559)) (node (lf 55531042021443) (lf 1080966172667183162) (lf 55531042021443) (lf 55531042021443)) (node (lf 13282196226605860028488) (lf 1103500666028621846) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3473789) (lf 6272586620770541846548) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221666949) (lf 105562444922934) (lf 101165136936982) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 1116987273641623596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 8855446071655795523656) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905708437720) (lf 1130512369932877872) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1433735) (lf 1035940071326973963) (lf 8781559997477323096102) (lf 1433735)) (node (lf 909359) (lf 1008905279020630068) (lf 909359) (lf 909359)) (node (lf 6510288969) (lf 1035947768177016922) (lf 6510288969) (lf 6510288969)) (node (lf 3309863) (lf 5534689829625983565832) (lf 3309863) (lf 3309863))) (node (node (lf 2214780937) (lf 131950455947370) (lf 14899019870) (lf 2214780937)) (node (lf 16711688377) (lf 123151745450038) (lf 16711688377) (lf 16711688377)) (node (lf 15504007331) (lf 1130525561656688652) (lf 15504007331) (lf 15504007331)) (node (lf 3490145) (lf 5903624713299868942348) (lf 3490145) (lf 3490145))) (node (node (lf 999887088878043286) (lf 9150566931048665137180) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 918844288368394372) (lf 1116994970223198266) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129856929895) (lf 1130514567479771162) (lf 62129856929895) (lf 62129856929895)) (node (lf 810733704162213916) (lf 8191075026037589147668) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 9731907717) (lf 9329000502) (lf 8781623039076013375510) (lf 9731907717)) (node (lf 96768164659336) (lf 900818886352879668) (lf 96768164659336) (lf 96768164659336)) (node (lf 14966972619) (lf 1080976068271833164) (lf 14966972619) (lf 14966972619)) (node (lf 3252619) (lf 16845832296) (lf 3252619) (lf 3252619))) (node (node (lf 10805715081) (lf 126450682986507) (lf 11812012080) (lf 10805715081)) (node (lf 11879702701) (lf 9150593965840568942644) (lf 11879702701) (lf 11879702701)) (node (lf 1558295504352788506) (lf 1117018059967381604) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3424565) (lf 675614717875765256) (lf 3424565) (lf 3424565))) (node (node (lf 85232590957989897410068490) (lf 810733698457960476) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 532511) (lf 1117015860944044086) (lf 532511) (lf 532511)) (node (lf 57731273252903) (lf 138001058529300) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359083) (lf 6272586616372495335436) (lf 3359083) (lf 3359083))) (node (node (lf 123708011454609) (lf 7527082324569524437036) (lf 123708011454609) (lf 123708011454609)) (node (lf 8486430125394151096454) (lf 9150503900445091135552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974385) (lf 1130514567882424352) (lf 1974385) (lf 1974385)) (node (lf 1116978478555529244) (lf 891813891221798932) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 1204359) (lf 837768496066019380) (lf 6272586621870053474326) (lf 1204359)) (node (lf 15235113123) (lf 9150422824656682041388) (lf 15235113123) (lf 15235113123)) (node (lf 972888033719779464) (lf 1026926275271098432) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2007251) (lf 134701181108260) (lf 2007251) (lf 2007251))) (node (node (lf 80999653353768227677749252) (lf 1116994970222804999) (lf 96767761055776) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 7379562419573154644020) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974708232082422267924) (lf 1035947767908483156) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3162383) (lf 16845979722) (lf 3162383) (lf 3162383))) (node (node (lf 5704425491) (lf 1026943869671735392) (lf 108864805060676) (lf 5704425491)) (node (lf 3959840803) (lf 1116994970222805046) (lf 3959840803) (lf 3959840803)) (node (lf 123160269373646) (lf 1130496974085505032) (lf 123160269373646) (lf 123160269373646)) (node (lf 3227975) (lf 7453232278088559411208) (lf 3227975) (lf 3227975))) (node (node (lf 1279039888305635340) (lf 1116978477548355612) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 97322144410151951708749891) (lf 9150449853951027707962) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66527500755045) (lf 1130494776001740822) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408249) (lf 6272568606372032331796) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483134469) (lf 98963160465419) (lf 6494019608349008805910) (lf 2483134469)) (node (lf 12148056197) (lf 8265060173910305767468) (lf 12148056197) (lf 12148056197)) (node (lf 8043708269824413548682) (lf 1026930672914825288) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958549) (lf 1103478677137915946) (lf 958549) (lf 958549))) (node (node (lf 647185) (lf 1080969472745799744) (lf 118758262374436) (lf 647185)) (node (lf 1062946280693907596) (lf 900818888634728500) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6510288969) (lf 131948912394324) (lf 6510288969) (lf 6510288969)) (node (lf 3473693) (lf 134705073422430) (lf 3473693) (lf 3473693))) (node (node (lf 98966516703364) (lf 1117018060974129252) (lf 13288407110) (lf 98966516703364)) (node (lf 101716973625493) (lf 1035937872303685686) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101264032) (lf 1130493675819008012) (lf 15101264032) (lf 15101264032)) (node (lf 3424599) (lf 7453376393276635529224) (lf 3424599) (lf 3424599))) (node (node (lf 2080595991) (lf 918820093004709916) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 981886980462428218) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545429098570) (lf 137998776467478) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3383707) (lf 7453178241490100633620) (lf 3383707) (lf 3383707)))) (node (node (node (lf 73735) (lf 5637586955) (lf 108861718052886) (lf 73735)) (node (lf 1035923583015338118) (lf 8855419034664868462636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713499443340) (lf 8855464086054305038408) (lf 112713499443340) (lf 112713499443340)) (node (lf 2056411) (lf 1130525564072607792) (lf 2056411) (lf 2056411))) (node (node (lf 1695919) (lf 1080976070084001868) (lf 7969786166841337839658) (lf 1695919)) (node (lf 11745452199) (lf 1080962874132299828) (lf 11745452199) (lf 11745452199)) (node (lf 15034163400) (lf 1117012562409242714) (lf 15034163400) (lf 15034163400)) (node (lf 3244331) (lf 81372987424776) (lf 3244331) (lf 3244331))) (node (node (lf 5972959253) (lf 1117024658043895920) (lf 1071975465952804952) (lf 5972959253)) (node (lf 3959840795) (lf 131948912214070) (lf 3959840795) (lf 3959840795)) (node (lf 13134604255219359170628) (lf 1130488178797658132) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3424613) (lf 7453151215494289850380) (lf 3424613) (lf 3424613))) (node (node (lf 6509830173) (lf 8855446047466539712540) (lf 6509830173) (lf 6509830173)) (node (lf 1026932878649892996) (lf 8043681241621995257920) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7584211023) (lf 137999044902938) (lf 7584211023) (lf 7584211023)) (node (lf 864776899690758172) (lf 6493992585651732906004) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 1138699) (lf 136348770959414) (lf 6493974574551758274586) (lf 1138699)) (node (lf 1400875) (lf 1008905279020384308) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 8855419052257054507084) (lf 16040845519) (lf 16040845519)) (node (lf 3350935) (lf 16443277380) (lf 3350935) (lf 3350935))) (node (node (lf 1543675923) (lf 131950724382804) (lf 972886383511928902) (lf 1543675923)) (node (lf 12953460909) (lf 9150611980239078457396) (lf 12953460909) (lf 12953460909)) (node (lf 1126021967331868874) (lf 1117024657037197418) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3408183) (lf 84671522357256) (lf 3408183) (lf 3408183))) (node (node (lf 102814874558611) (lf 8043591149838238384156) (lf 102814874558611) (lf 102814874558611)) (node (lf 483359) (lf 1117018059967332406) (lf 483359) (lf 483359)) (node (lf 13208364209916567371846) (lf 1130512368053829652) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3506539) (lf 6272613637970259607564) (lf 3506539) (lf 3506539))) (node (node (lf 1008911880453079184) (lf 8412526040109193527340) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1646665) (lf 1035933474257272896) (lf 1646665) (lf 1646665)) (node (lf 202317723713584) (lf 134700912672800) (lf 202317723713584) (lf 202317723713584)) (node (lf 94567328563244) (lf 101165002719252) (lf 94567328563244) (lf 94567328563244)))))) (node (node (node (node (node (lf 286731) (lf 94563637493771) (lf 891794097059708948) (lf 286731)) (node (lf 2886000675) (lf 864785690750533676) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964745) (lf 8412697187890150195264) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175186096) (lf 1130496975964553252) (lf 16175186096) (lf 16175186096))) (node (node (lf 1155211) (lf 918836587893719098) (lf 6272640667264605274138) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 1116991671687888948) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5704933443) (lf 9150593979034708475980) (lf 5704933443) (lf 5704933443)) (node (lf 3383707) (lf 134703328591940) (lf 3383707) (lf 3383707))) (node (node (lf 10134659219) (lf 1008926169741606923) (lf 972888582535184458) (lf 10134659219)) (node (lf 12953460881) (lf 1116991671688314932) (lf 12953460881) (lf 12953460881)) (node (lf 1826911) (lf 138001997799494) (lf 1826911) (lf 1826911)) (node (lf 3522875) (lf 87970057289736) (lf 3522875) (lf 3522875))) (node (node (lf 6862900449933387776138) (lf 8855247889082935050268) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362477601) (lf 136347495776310) (lf 4362477601) (lf 4362477601)) (node (lf 135805726941383) (lf 1130522263658627092) (lf 135805726941383) (lf 135805726941383)) (node (lf 3441009) (lf 828755799320117260) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597579) (lf 918833285130780683) (lf 87970996813846) (lf 1597579)) (node (lf 55528894341157) (lf 864785693569187884) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829174317131) (lf 9150620994035402981440) (lf 58829174317131) (lf 58829174317131)) (node (lf 2023603) (lf 138001058676774) (lf 2023603) (lf 2023603))) (node (node (lf 112711552868493) (lf 918839886160166976) (lf 1071957877122252832) (lf 112711552868493)) (node (lf 1351104630041640972) (lf 8412580087702768582708) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6376071191) (lf 1035951066443415636) (lf 6376071191) (lf 6376071191)) (node (lf 3326223) (lf 16443441240) (lf 3326223) (lf 3326223))) (node (node (lf 5704425477) (lf 1117015860944044039) (lf 118760409858116) (lf 5704425477)) (node (lf 12550824099) (lf 1008911876090232886) (lf 12550824099) (lf 12550824099)) (node (lf 122610177917086) (lf 1130514566271811592) (lf 122610177917086) (lf 122610177917086)) (node (lf 3375437) (lf 7305676339897124077576) (lf 3375437) (lf 3375437))) (node (node (lf 86322065875085) (lf 837755299711893532) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 918836584202731578) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642341) (lf 138001058545686) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539321) (lf 7969669061156398088212) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10000343173) (lf 1116991671687872523) (lf 7969786155846221561878) (lf 10000343173)) (node (lf 125905692565637) (lf 9150503889449974857772) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 8265123239698251857992) (lf 1679437) (lf 1679437)) (node (lf 16712130791) (lf 16443064362) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302673) (lf 109960223162440) (lf 972878685722574886) (lf 1302673)) (node (lf 401455) (lf 8265060178308352278580) (lf 401455) (lf 401455)) (node (lf 53332287332425) (lf 1008926170412744794) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178789) (lf 138004682096744) (lf 3178789) (lf 3178789))) (node (node (lf 86871553228934) (lf 126453166194790) (lf 122059347443786) (lf 86871553228934)) (node (lf 3691405351) (lf 981896874993221686) (lf 3691405351) (lf 3691405351)) (node (lf 7181492323) (lf 1130500272888872972) (lf 7181492323) (lf 7181492323)) (node (lf 3440987) (lf 111059801817096) (lf 3440987) (lf 3440987))) (node (node (lf 778271) (lf 85769021194268) (lf 778271) (lf 778271)) (node (lf 125907571876035) (lf 8855446063959214129210) (lf 125907571876035) (lf 125907571876035)) (node (lf 16175177933) (lf 765696606900404250) (lf 16175177933) (lf 16175177933)) (node (lf 3539327) (lf 6272613642368306118676) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1237127) (lf 123154362794038) (lf 7969903249436533407766) (lf 1237127)) (node (lf 11879637129) (lf 1026915280154820652) (lf 11879637129) (lf 11879637129)) (node (lf 5302214727) (lf 1080973869248757832) (lf 5302214727) (lf 5302214727)) (node (lf 16779215084) (lf 138001998348358) (lf 16779215084) (lf 16779215084))) (node (node (lf 3288473613) (lf 123151745449991) (lf 8191327239711350259754) (lf 3288473613)) (node (lf 35737416605713) (lf 981883681927544884) (lf 35737416605713) (lf 35737416605713)) (node (lf 1794139) (lf 9150621011627589025888) (lf 1794139) (lf 1794139)) (node (lf 3522861) (lf 828744803935240200) (lf 3522861) (lf 3522861))) (node (node (lf 1261056276323024904) (lf 7527046286976412385308) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 137451504287898) (lf 119853881704502) (lf 137451504287898) (lf 137451504287898)) (node (lf 1099008066820260004) (lf 1103473178103300116) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408231) (lf 6051207673089068548108) (lf 3408231) (lf 3408231))) (node (node (lf 87046201075363972919820304) (lf 1035913683316555804) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 6912860231) (lf 9150485886046581620800) (lf 6912860231) (lf 6912860231)) (node (lf 132507192058031) (lf 1130496975696117792) (lf 132507192058031) (lf 132507192058031)) (node (lf 981870486713761803) (lf 91269397528596) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080958477897957420) (lf 122055723565076) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 981879282806997036) (lf 11476967587) (lf 11476967587)) (node (lf 57729259970569) (lf 9150566950839874437184) (lf 57729259970569) (lf 57729259970569)) (node (lf 811091) (lf 138001058660388) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 1008908580441292858) (lf 999900282681540634) (lf 1155085)) (node (lf 6862972516324592599178) (lf 837768492375031860) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107586579) (lf 9150611993433217990732) (lf 6107586579) (lf 6107586579)) (node (lf 3293449) (lf 1103500669249847366) (lf 3293449) (lf 3293449))) (node (node (lf 10403111059) (lf 1035947770391609434) (lf 1507432) (lf 10403111059)) (node (lf 8855301943827497320592) (lf 918836583665713206) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510338127) (lf 1103463281693196296) (lf 6510338127) (lf 6510338127)) (node (lf 3522881) (lf 6272631650169745866760) (lf 3522881) (lf 3522881))) (node (node (lf 8043618172539877081226) (lf 900805692213346332) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953518240) (lf 864793388674187322) (lf 12953518240) (lf 12953518240)) (node (lf 1108016365720846534) (lf 137998642249748) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391859) (lf 972878683977744396) (lf 3391859) (lf 3391859)))) (node (node (node (lf 7158066364012550996100) (lf 981883680853491723) (lf 6272631657866327261206) (lf 7158066364012550996100)) (node (lf 12148056227) (lf 900814489111822380) (lf 12148056227) (lf 12148056227)) (node (lf 99739700883462732043010058) (lf 918844280784126024) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859795) (lf 16443031590) (lf 1859795) (lf 1859795))) (node (node (lf 112711552966797) (lf 1008911878707740736) (lf 7969759141945038684196) (lf 112711552966797)) (node (lf 95119232770189) (lf 9150449850652492824628) (lf 95119232770189) (lf 95119232770189)) (node (lf 1540282755513466902) (lf 1035953265466703956) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 3162395) (lf 2056296) (lf 3162395) (lf 3162395))) (node (node (lf 99516339626131) (lf 1035953267681312868) (lf 8781623064364780814404) (lf 99516339626131)) (node (lf 29140480991253) (lf 1080969471201902646) (lf 29140480991253) (lf 29140480991253)) (node (lf 193520556818464) (lf 1130525561388253192) (lf 193520556818464) (lf 193520556818464)) (node (lf 3391829) (lf 12349145096) (lf 3391829) (lf 3391829))) (node (node (lf 87971467575436) (lf 8043645193033766928412) (lf 87971467575436) (lf 87971467575436)) (node (lf 15235375299) (lf 1008908577555513402) (lf 15235375299) (lf 15235375299)) (node (lf 13282160193960349040712) (lf 1130514567211335702) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391869) (lf 5903651739295679725588) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074117765) (lf 102263909990454) (lf 12349259798) (lf 11074117765)) (node (lf 56628540137507) (lf 1035922479140995116) (lf 56628540137507) (lf 56628540137507)) (node (lf 1495237412451287052) (lf 9150566955237920948296) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 206716307144808) (lf 1130534359763107882) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1433739) (lf 1008918475777507404) (lf 107763280150566) (lf 1433739)) (node (lf 7449468971) (lf 8855355988668131672116) (lf 7449468971) (lf 7449468971)) (node (lf 5973385289) (lf 1026940568922259546) (lf 5973385289) (lf 5973385289)) (node (lf 3162407) (lf 6493884492663606050824) (lf 3162407) (lf 3162407))) (node (node (lf 2214780949) (lf 1117019160485757030) (lf 1071967769371410506) (lf 2214780949)) (node (lf 12953526453) (lf 1080976068271767606) (lf 12953526453) (lf 12953526453)) (node (lf 15369789635) (lf 1130514566540247052) (lf 15369789635) (lf 15369789635)) (node (lf 3375457) (lf 8191327221019652587528) (lf 3375457) (lf 3375457))) (node (node (lf 10671579287) (lf 8486484144393913319452) (lf 10671579287) (lf 10671579287)) (node (lf 125907571875973) (lf 1035930175990972474) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906480301) (lf 1130511268944838682) (lf 15906480301) (lf 15906480301)) (node (lf 136348502523915) (lf 7453205263087864905748) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 4899020805) (lf 126452897726518) (lf 10067181590) (lf 4899020805)) (node (lf 12416491657) (lf 9150666019036560490540) (lf 12416491657) (lf 12416491657)) (node (lf 7449731143) (lf 1008918473160163404) (lf 7449731143) (lf 7449731143)) (node (lf 3187075) (lf 134704671424600) (lf 3187075) (lf 3187075))) (node (node (lf 9731940489) (lf 125351037140999) (lf 108863462883376) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 8486511179185817124916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1558297154224275530) (lf 8855473108646722584676) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309873) (lf 82472499068936) (lf 3309873) (lf 3309873))) (node (node (lf 85231410240267290920763402) (lf 8486276978811053899804) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 532539) (lf 1035951066443415606) (lf 532539) (lf 532539)) (node (lf 1892455) (lf 1103478675661520916) (lf 1892455) (lf 1892455)) (node (lf 3228009) (lf 7969669056758351577100) (lf 3228009) (lf 3228009))) (node (node (lf 106113677893777) (lf 9150666010240467468316) (lf 106113677893777) (lf 106113677893777)) (node (lf 127007486189767) (lf 8412634137495366893632) (lf 127007486189767) (lf 127007486189767)) (node (lf 131957436039342) (lf 1103489671583268896) (lf 131957436039342) (lf 131957436039342)) (node (lf 1026906486276390940) (lf 93468420816916) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 1335429) (lf 98965106638900) (lf 8781623037976501747732) (lf 1335429)) (node (lf 12013854883) (lf 7084387488397454164012) (lf 12013854883) (lf 12013854883)) (node (lf 119310502125705) (lf 8855446067257749012544) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023669) (lf 16443015204) (lf 2023669) (lf 2023669))) (node (node (lf 24740957888517) (lf 102261695397899) (lf 10335617050) (lf 24740957888517)) (node (lf 837765199679471754) (lf 837768493851426868) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48933972254741) (lf 9150666036628746534988) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244301) (lf 1103512763877933126) (lf 3244301) (lf 3244301))) (node (node (lf 14161240211) (lf 1117012563415990362) (lf 122058139566174) (lf 14161240211)) (node (lf 3557187619) (lf 1026922976333217846) (lf 3557187619) (lf 3557187619)) (node (lf 778271) (lf 1130491476527284232) (lf 778271) (lf 778271)) (node (lf 3195205) (lf 6272640657369000624136) (lf 3195205) (lf 3195205))) (node (node (lf 15944730714125) (lf 1026906483658768412) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 8486367067296275890234) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720617126) (lf 1103469879702585366) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539315) (lf 5903633724897170210836) (lf 3539315) (lf 3539315)))) (node (node (node (lf 2483101701) (lf 1026919677798285323) (lf 828753600967917590) (lf 2483101701)) (node (lf 12148121765) (lf 9150485875051465343020) (lf 12148121765) (lf 12148121765)) (node (lf 120410416455883) (lf 9150503904843137646664) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007157) (lf 137999850209318) (lf 2007157) (lf 2007157))) (node (node (lf 7527046286980976582794) (lf 1035933476740448320) (lf 7305793448880598712356) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 8265042163909842763828) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973385289) (lf 126450951569492) (lf 5973385289) (lf 5973385289)) (node (lf 3293467) (lf 1103503968992739416) (lf 3293467) (lf 3293467))) (node (node (lf 98966516703378) (lf 1080989263955099748) (lf 8781560015069509140550) (lf 98966516703378)) (node (lf 1387172460461588500) (lf 981894675969933366) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123709958062240) (lf 1130488178260787212) (lf 123709958062240) (lf 123709958062240)) (node (lf 3539285) (lf 1071957875511640072) (lf 3539285) (lf 3539285))) (node (node (lf 2214846491) (lf 9150485866255372320796) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 1116994970223018042) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030076801099) (lf 999881588500840470) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506557) (lf 6493947549655459119124) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221798021) (lf 109960223064118) (lf 1071957876451164182) (lf 13221798021)) (node (lf 10847144912193109417990) (lf 8412697176895033917484) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130305886871693) (lf 9150593976835685220424) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905708437688) (lf 1130514568956166192) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1695879) (lf 1035940073810214988) (lf 118758396592166) (lf 1695879)) (node (lf 11879702699) (lf 1026919677798547508) (lf 11879702699) (lf 11879702699)) (node (lf 8120967257) (lf 8855473103149164445786) (lf 8120967257) (lf 8120967257)) (node (lf 3326247) (lf 5682263782215928414216) (lf 3326247) (lf 3326247))) (node (node (lf 5972959255) (lf 131950724382826) (lf 15972810856) (lf 5972959255)) (node (lf 136352328261812) (lf 125351037141046) (lf 136352328261812) (lf 136352328261812)) (node (lf 1035953273856082082) (lf 1130534357749841932) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3514795) (lf 6124985642184786214924) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 8412724189696705167388) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 9150666026733141884986) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584211051) (lf 16845586458) (lf 7584211051) (lf 7584211051)) (node (lf 85770967105564) (lf 720657311219318804) (lf 85770967105564) (lf 85770967105564)))) (node (node (node (lf 13490004101) (lf 131950724382774) (lf 1071939182069088278) (lf 13490004101)) (node (lf 101166211170440) (lf 918833285130797108) (lf 101166211170440) (lf 101166211170440)) (node (lf 16040714443) (lf 1117004865827668044) (lf 16040714443) (lf 16040714443)) (node (lf 3260675) (lf 134706147819630) (lf 3260675) (lf 3260675))) (node (node (lf 11879456905) (lf 9060565076) (lf 130853695766576) (lf 11879456905)) (node (lf 12953460911) (lf 8486529193584326639668) (lf 12953460911) (lf 12953460911)) (node (lf 12765570287405265141786) (lf 9150666049822886068324) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3473717) (lf 7231817306008113594376) (lf 3473717) (lf 3473717))) (node (node (lf 87421711769747) (lf 6862999529118679597084) (lf 87421711769747) (lf 87421711769747)) (node (lf 3959873583) (lf 1035953265466703926) (lf 3959873583) (lf 3959873583)) (node (lf 61029808365639) (lf 1103489670777962516) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391851) (lf 828747003226963980) (lf 3391851) (lf 3391851))) (node (node (lf 864779649745649808) (lf 810742496564248620) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1035937878814244998) (lf 981890277923520576) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129856913457) (lf 16442982432) (lf 62129856913457) (lf 62129856913457)) (node (lf 1116978477548142603) (lf 12349243412) (lf 1116978477548142603) (lf 1116978477548142603))))) (node (node (node (node (lf 1335431) (lf 864790093561856052) (lf 6125039690877872898070) (lf 1335431)) (node (lf 8338730055520019054755) (lf 7379562415175108132908) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 110514207752328) (lf 8855464081656258527296) (lf 110514207752328) (lf 110514207752328)) (node (lf 2007219) (lf 137999715991588) (lf 2007219) (lf 2007219))) (node (node (lf 81000833945388945089052676) (lf 1116994970222805003) (lf 12349341728) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 7527136372163099492404) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308434414017740820) (lf 119853881704532) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211535) (lf 999910175803162698) (lf 3211535) (lf 3211535))) (node (node (lf 29139004465171) (lf 1035951068658057312) (lf 7969885260326791331908) (lf 29139004465171)) (node (lf 3959840787) (lf 900825483422728246) (lf 3959840787) (lf 3959840787)) (node (lf 1008928926708908190) (lf 1130500272620437512) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293511) (lf 8191102041038283653128) (lf 3293511) (lf 3293511))) (node (node (lf 1279038238836817932) (lf 7084387479601361141788) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13356277955) (lf 7527172404258653405242) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498697) (lf 1130496975025029142) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424633) (lf 6493929535256949604372) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630618117) (lf 98965375500340) (lf 7453250300183650320406) (lf 4630618117)) (node (lf 15369412773) (lf 8412634126500250615852) (lf 15369412773) (lf 15369412773)) (node (lf 927853687049044106) (lf 1035937872303784008) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958517) (lf 1130500274902138922) (lf 958517) (lf 958517))) (node (node (lf 647199) (lf 1116998269764829248) (lf 122056797306916) (lf 647199)) (node (lf 1062944631225090188) (lf 8855337974269622157364) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8120967257) (lf 136347495776340) (lf 8120967257) (lf 8120967257)) (node (lf 3490077) (lf 138003608305758) (lf 3490077) (lf 3490077))) (node (node (lf 1237015) (lf 1117018059967332363) (lf 8191327255104513048646) (lf 1237015)) (node (lf 1098979476296319140) (lf 109958276907062) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1859683) (lf 1130494775330652172) (lf 1859683) (lf 1859683)) (node (lf 3473751) (lf 108860778528776) (lf 3473751) (lf 3473751))) (node (node (lf 253979) (lf 981870486714220572) (lf 253979) (lf 253979)) (node (lf 55531042021381) (lf 8855419042361449857082) (lf 55531042021381) (lf 55531042021381)) (node (lf 1630363545429098538) (lf 1130534358420930582) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3408255) (lf 84672327663636) (lf 3408255) (lf 3408255)))) (node (node (node (lf 188423) (lf 9328820278) (lf 7969885235038023893014) (lf 188423)) (node (lf 11879637157) (lf 9150566939844758159404) (lf 11879637157) (lf 11879637157)) (node (lf 129756131049612) (lf 9150611991234194735176) (lf 129756131049612) (lf 129756131049612)) (node (lf 2056379) (lf 138000521297968) (lf 2056379) (lf 2056379))) (node (node (lf 7600842271574581133446) (lf 1117004866834595916) (lf 12349423658) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 1116991671688134708) (lf 16040452267) (lf 16040452267)) (node (lf 16644833497) (lf 9150666044325327929434) (lf 16644833497) (lf 16644833497)) (node (lf 3309867) (lf 7969660047360073564168) (lf 3309867) (lf 3309867))) (node (node (lf 5972860937) (lf 1117024657037197323) (lf 1071978764487688286) (lf 5972860937)) (node (lf 3959775259) (lf 136347495596086) (lf 3959775259) (lf 3959775259)) (node (lf 13134604255219359170596) (lf 1103469879568367636) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3457381) (lf 81373255860236) (lf 3457381) (lf 3457381))) (node (node (lf 53330676293661) (lf 9150593952646429409308) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630279) (lf 8265042170506912530496) (lf 1630279) (lf 1630279)) (node (lf 7449960551) (lf 1130534358689366042) (lf 7449960551) (lf 7449960551)) (node (lf 900805696441352220) (lf 7305649324896429572116) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 106507) (lf 864793387331960843) (lf 828750302701420570) (lf 106507)) (node (lf 58827831877675) (lf 1026919677798301748) (lf 58827831877675) (lf 58827831877675)) (node (lf 1071978770998051014) (lf 9150566957436944203852) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3416479) (lf 16845930564) (lf 3416479) (lf 3416479))) (node (node (lf 1812111379) (lf 136348502523988) (lf 999907981276201030) (lf 1812111379)) (node (lf 11879686289) (lf 1035926877456089140) (lf 11879686289) (lf 11879686289)) (node (lf 1126021967331868826) (lf 137998105485324) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3359035) (lf 6125039683181291503624) (lf 3359035) (lf 3359035))) (node (node (lf 120407060603027) (lf 8264952078723155656732) (lf 120407060603027) (lf 120407060603027)) (node (lf 450607) (lf 126450951569462) (lf 450607) (lf 450607)) (node (lf 13208364209916567371814) (lf 1130514567077117972) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3539307) (lf 7305631306099873546252) (lf 3539307) (lf 3539307))) (node (node (lf 1008911880453062800) (lf 8486313016404165951532) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933166964805) (lf 105560230494272) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192107185) (lf 1071944680097038368) (lf 132507192107185) (lf 132507192107185)) (node (lf 837764098019508268) (lf 107762072190996) (lf 837764098019508268) (lf 837764098019508268)))))))
set_option maxRecDepth 524288 in
private def p33606 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cb41c682f70526390294bc6190c52198c59692970c7e0cc411092a0a3070d6c1b1831b1c3f0c546eb836f1c3e4a5c5964e1f8112186432e862d0cbe2cb4541838f06820724084818e86b7375c1bd835a8e87089c2d38e1e8caf09f41c5922b1c0e351c14f8e0a86b702241ad865d0cbe0dbc3a182210cae09ac596929706aa0e4431f8b8703920cc40c586fb03e61c445b887a72301195e04486190cba188432f8b2d071e072432b818b170e07cc31c8b7109af135c3d6d1830cc11d0e04486190cba18b432f929d067e2a0c5b38b2d0c7e0e3c0e4818b03e62dc428586610f5a1ef43a184f1090a2d6a94ec62d253a3244596529d8c3218a43318a83165a0d545c3929d2543089c2b38b78a53f0724915529d8c7e0cc437d87110f4e45aa94dc27104de372c14d8dc2a40b073c90252998112197432f8109034e063294bc34f150548be078922ea52b37242dc8dd4a30b461468a52938c1217ba948c6290c424a3e2ca85f2a50b055468e527588da11a494251fd81de1c826aec0c7019a47f2699d2751aba34cc0c98d369abb06640ca8d5ca4eb35846e081971a7135966b2814f1b351b663d486d89c0f381c93a8d42a51b05546d6528b8cba39148d58e42a5131e6436952779b3e49dc6b64e0785420a74703468d8f321a32943c5b91c594a1671691ab1c554a0e32e84ab0a4e38ca940c7bd0dfd49fe721927d8956392a93dc65d24f346ac7464c2581da03ac68b4c239846176c612527782a2347291cc6db24720bba93ac29b1a7949ce023919ea4e32e142ed8b7ea4df38b42bd8e88a4db1eac34a5201a4020bba935ce2b0ae238da74ac57b0ae63a52934c65d1b8a37542bd91ab1ba145e630a866122f21e32933ce8d24ba3aaa909c61524261d62932d1990abd498e02780b0a4c31eac36d46ef8dde1b4a92fc0612499497623c9244a4b71a743d48692a4b3039c15082ee8e43021c02280b08e3f197c2eb8bce8d4f011402381b08cfb11ac2378e888cf71c84060867d0d4d19be36786d50cde19ec344871f2469495e35080c08ceb030434e86a10cde19d4344871d246b48d4039525581820fa435087990e39494e36a874d0e3d494603080631c55493e1008296a49b081c12a524b80ce0532924d22b1bd1491e32e846b08de395c8d58e54a40b022490252458cba149a921c5f71d5d49068d58e90a47f37448d58dd485e30bc4060523d813a0bb491dc69524731eac3754c259852177c61252378cc6180a377c7990d410bc635282f10cf61bba91ac00507d148ce2dc8daea46302040418dc8a45b48b4707522f810e06a48fe522d853639023c0c0870322064c058804d1ac91ad63c086b4a42b4854367522b834a4872914c7a90d9d489e3d586b0a44b0b04911c20f052d488623a85268e331ea438c521f8f561a7a90ec65f0cba486e044818aa3ff47fc0ca80871aad48660aa8dbea42f041c0a352158f521a22909c7bd0f1948462758ea5235612ac74c520f81ba149a8c9c08d232548362a185bd0d0f1a1c3ba520b8f7e1dde3d88776a4131b54060867b0d49481632f865d2409481e1038252a40b043c0c7520385da480606086e90f521a728ffc191032606546c98d5723fb013405851fb8cba11b423487899d3246ac75246838d061e228fcc23f192147de32f865d23eb02240c751f388f2149a8f8c6290c4216428f7d1e50a5547b632083550cad194624d87350ca21a1634287a4a3d70774296517f8f3a19fe33f87af22fd47a63ce86f38f621bca8eec3e3095914be330852f23ba1eba3ddc7bb0d0f1a1c8f3c7ad0cc147968ec8750a3c7190432b51e18a5a18f4241875323aa126a398c63d0d031cc434087b38f6619828efc52b0e5e47763d88750a3b7122c278519786661bd633091970de9476633f87af0cc1475e24191ba8f231e4430a46bb8d7647563d087308d571a1435551d38e961d5c38251d18e5a473e3de8742a39b1d0c3de879aa397190432a51c983e614f28e3c6150e8e1e843c851c58e5a1ce63de8738a387197c1b38369064e0a428e0c6bb061b1e8437a42fb861a0bec06f51bf805200ac2ab51bd843a0b7c14851bb898246e60a284aea36f18a430d8666a36b0b7414851b38cd617e48d8c7bb0f7a1e0a8d7c63d096e120c24c51ad802a00ac1ea42118422083c1b55187874e461a8d5c08d08e60e9c2224c918c8a0d3c19f4c8d991a32442cd85a71925324664b859d192132366478c8d0b4232228d4cf491e9a101479f51a785de469636787a90dd10dae32f836aa347032c06d81f8a34301ac1f9519f80ca03d403d519d86420cfa8cdc0d101ae00ba8ccc6610eba465e3d087b2842708441098634a32b01ac23983f2a32711d4222519180d6195432383faa31f180430482db08fa037a0ffc0f500ca106403d41fb83fe031c0fd465b89b2196a8c6c6410cb5462e07c830ea3130b6c2f85187811a11cc21e51859a4e13ac69745218c8a08fc2b6451d8a42036c28e4235849208d401751838f5e19fc3ce8650a303135c328517f8c7219828bec42909de45ee330874322f31ef43d65177885217028bac6390c9e157c3ce875b8f621d6a315c62b0c3a45ce2e78666a2e310a427a516f8f3645b63de87baa2d718e42628650a2d3045c0c45167897e12e465551658c7219428b1c21505ba09728b0c509091613ba326c6390c99) (ReplayFast.packedGroup 6 0x33432e865f052e0a4c0168299088a480c2358ea0a5e70174168834b01d64694978c6691d65469606d80d90be617bc2b785f5234a095a977cdab1bad46968d282f2a5db0a5c6f343f587ea0ff4039478f8f621e3c30a52d1a4c6055496892e31d554bae0da80db01b2197497582570daa1d3435280c1085617847508ec323564a42975c0db01b215bc2ef85f31d854a8604082d101b2033402e865f06be05b4725829705261c2410082991aaa094c0718033013a4a8436a52e985320a02971c1cd1bf14b461a5851325a1498e0aa8dab0cba37146f281cd1c66498c93a84eb1c5a46ac2558e2aa4eb0dc4968526382aa37940e68e3324ea03646d58dc5010206d406d80cd00ba197432f92e31c7617bc2fa92631c460a5c149802d0532111471684eb25ce0c0c71280eb058e0bc2973c65d0cbe2c94972c37b1721498e0aa8de5039a38cc6d58dc50cba197c1af92630a262e42931c0d902aa379416680db25c638ec2f785f5039a38cc93a81e924c638941c58e26a4c736ac6e28081036a031c066805d01d60bc414c829d053634fc9318e02a5c705546f281cd25c319a471952d98be63982964c083010a4b2291acd39253235826d5cdab0392074491a92d8a5bf036c06c846708d63a4476192dd8b1617ca927c5b91d4148d66d5924f039248d40aa8de4a4eb197493a52d385aa393a966c38705e54b2e32e8e15235612ac70952c989564a2a91ad2351b56072432e81551bea46ac2558df2a46b4a746d5816b0316072491a85b902aa379a953ce2104c239e291acdab0392036c06c92350be612ac2c581551be548d60aa8e009b57493c0b5818b0392074490281b500ba36746cc8db9253a03a49648d9f01060b34060869d0d421ea43cc86890e3a36ac6d785b9246a36fa6d5c0db01b2034c066805d0cba46ac2228dad005a0e541d0825d1b5615bc952c40307d148d606d80d900ba17cc2c5856f1b5a36f42049234a49f07240e89205036a036402e92cd254a36646dc80e905a24b2495392cb01821a843cc86d301b2033432f920704a6493c6cf52a7a40a4a9416881c91b3203a4966805d0722368c1c3885322bd4a960e4806d25a64a940748c251bd14a9696681c903a248140da805d05a24a940aa8d611bf64a6469c807f25b61b543a692a6a5b70364066865f240e094c9278de6a5a707240e892d325b305546fd52d782a2358296ac47123f54b4e28992d28ddf1bbc12b52d3a59a072406d80d90cba4b443348b2502aa0c242f78e00a5a3197432f836f16254b3e6fa91ab1be54b361a592cca2bf48140e48d99070e07446dc92c9036a0364060869d0f521ba417985f522bd4b369028db2a597020c03f8d9f0e1234d2964c65d08d211b46d791ab1b594b1e23480c0a58b0d2c6d1521f801e030490f86708dbf1d3436f52c385b617ca95fd2bf1bbd4ade10792b6a583019c0e98148a57f0d7c72752bd888a395a1c1c1bf01020e0a384c0870cbe0ab41494383870605bc384874d0d6d496e92d80c0a5771a7c060529d81164a7295cc3c704694ade32f808b05560a52952c15125494ad61af816ea5671a3434b52b186be0a02957c48b255b142427852ab81060a02327c6390c9d4aa616b8296a53b197c94e52a78d4a0304234846d24f637d2952c15b1b314a8e36f92a18e9a1a6a159c08701e60acc931529d842a0b7414b5297824604a44e352378e9a19e28afd20501b607442f78ebf9b7219a46df4d378c9e1ebe330879d0f621eba5e5c015008a06cc0c646518c72121426886508d0b1a1439a480d8f7e1d163d887448f3f1e843cf472f8e821d5c3e2435b8f621cba198c3150665062e198835b0316375a3a1c6632525062e406865d0c521884331865f0cae1d0c50d838d07220d540e4818f031648ac01481f3057a0b0414b82610476037416f85910a46180c5e5865d06f62d9c5c38b7116f22dfc938850b0b3a457a5e5c65d0cbe2ef45ea8bc517962f3c285859d1d7d195e1c2865f0cae34da50dc65f11291d0e32f874314352036331808b010e0af44064e1f9bbe19a46ed4dc38cbe195c6e148958cae2e621adc33106b6195c17e874386f6284a32bc37b06de2cb21adc65f14360bf46e1433186620d6c73686190c52198c32f826b0ace2c6c5e5837117320d541a7830917aa2a5c3a18bd286630d6c32f88950662370c14c86ff1c7e48146d18e1f0cbe0e4458d81c90cae0d2c1308e248663387c14c86ff0cbe226432e923717320d541a7839116362f5454b81c90c720c4c0c5922b03e6381c5e28221230247a419852378cbe34da70fc65f071a370e5cc8d3786e22c6a44acdcd1b960d6c32f88990532197494b80c901b2037444a8dc305360a846e48d37052a0b7c00b8ddf016219a46ed8523246e2f4c1748b99112f07cc1c8489586b6372c94b865f11320a64130826f1a2a03ac70f8dc501ba372c163865f112e22546e482e3040e0a1c36e86db0f321eac36986eb240e49341b8856f25370bcc2fa85e8a52f0b1c32f835b112e226444a82990526372414d929b1b86345413080eb1b8a377410382870dba1b6c3cc87ab0da61bac903924d06e215bc2b982f31bbe17d42f55183862a390631f83308dff022432f86fe9c3f083c14a435b86f60d6a37fc295052600a406c91f686b70d6c8c186ff0f7a1bc414c865f1c3e0dbc94b8dd70112)) (q (ReplayFast.packedGroup 6 0x34cc1fe840709ba3aa2699cdab07ea4a749188d05036a017432b8e5f01821a743d4868900e51e0632b8dab01b6033432e9285088a37041d08dce83ab0fd494e865703aa3a1472741d583aa36ac1fa929d246234140da805d0cae397c060869f0f561b6c35882f106be05bc004828105321e020eacdab07ea4a749188d05036a017432b8e5f01821a7c3d586db0d62031c066819103aa34f46998df106be39540ba800901fe0a046bc829900a202c26f8cde7032635b269ec1d5032236ac1fa929d246234140da805d0cae397c060869f0f561b6c35882f1018e0334974835f1a7a05d46f8800925420a0414c80b11aa54ba61fa92d7a53a39220eac1d50a72074c97492f725ae366297bc19302aa356a974c1d50a72074c1fa929d1b5648c432b8e5f1a0a06d402e80c10d3e1eac36d816d05e234f46f8819125b205546fc41d58cba14740ea52d99b3e34d46cd8d5d25a708149744df1832a379c6f08205053e0a020eac2f10cae36ac69e819103aa37c40c9819525a6364c3348d8aa5a70bc41fa86190c5a041c950813304ca0cfa967c0db018e033432e84410166353c2758d54a5430fd494e86571cbe34146d59231036a01540268e551a9537c61fa929d0cae397c6828dab246206d406d80cd0cba38046f38dfb1caa4a846f88e758742111269ec25f07e91e063c0840904ca39d23c0cdab07ea4a749188d05036a017432b8e5f01821a7c3d586b10d3a1ea434482f1018e097c0398001006600dc0b78de10f0234f272ac05d1ca94af66dc8d8b1aaa04040cb816ea54f12ac6df5295895636ba942c3f5253a36ac923c18b252a377a219c5b9086548663348e4aa4230d748bc51fb87ea4a7497b4e85a50a379a730d27d1b3d397e16692d29cab03046e0c69d0f521a2402e8039080601ca682c65708de11b476181cd03a6486470046578cae11b475581cd03a637e40aa8db28caf195c7574a1b839a3aaa32bc0db036a0fd494e8dab246203642f9856f08123924166865685e30bc406d80d90cc6286c92392931cc1286e1fa929d05e238fc1668dab1b960d7c6829231036a036c06c805d0cba197c060869f0f561b6c50d8e552356395c96e8e610b722ef414384ed1733082c104917880170b341af800b001a05d42168286943736ac1fa929d24620bc471f82cd036a017406086a10f321c7406d80cd0cba397c2048a1b07d20e541cd92bc9437036c06c856f0ae24b62178c0db01b2198c94982f08ceb102432bc05d0ce90bc632b83f5253a0b1c1788dab246206d402e865f23f611c40608e850d4237046f383910f320d7c5cc871d0b72286a238c46b08e13a160e682f107ea4a74163865723f636ac91881b500ba030434e87a90dd219a47258e7104c23a1470d51fb9b560fd494e9231036a01747008e4f039a3b0c8fd80c10d3a1ea437492a71d0b0a6c176465787ea4a7416382f11b5648c40da805d0cba195c6ef8e01257e072c0e68dbf1d8604048fd80c10d3e1eac358921102e9195e02e8dab07ea0bc494e82c7246206d432b8e490b7211c406086a10f321c7450dc47101b6033402e865d0cd2177c50d81cd1bea46ac2228df3072a0e841f484031be1286e06d80cd00ba197475091ab088a3a441ca83a11d0911c632e92cf08e2286a5cdc34922f1286e23781cd248117768d58ea085e30e1c93180db01b217bc0eb839105e2286c1638eb31b560fd494e9231036a01742ee920294370ba450d80db01b217bc1fa929d0bae393c14d92a685e3075c1fa80db01b2498c2f78391253a197c1788387173630a413f8e4f250b19a494252f783a64692178c3f5253a036c06c92630bde0b1c0eb83911b5606d402e83872462197c1788b9b1852178495f467d8cfa3a642338ea4a5df1a74060528580da392c0e992851b3d285e50b837b140d498e3318608a34b05546cf43f59c62498c75592ef01b603641fa85f30ade46940e58dab036a033402e865d0cbe4bdc6e080e9247e4bec14b802d0402111490480851ba94bee9188dc925f3081c904523f8cba11a4236923ea5ef46940e592f71bf14bb606c80cd0cbe080410392eca5ef020497780db01b20fd42f9856f036a033402e865d0c52188432f80e90b2a0f7c8d592f7040200241038297251611a427580c10d3e1a843d587990d621b4c0ba837b04ad4bde90492f588d23a72977c2d101b603641fa85ef019a197c16682c71c463894971c30105250fd61fa92a585aa0b4471d43f59d664b8c9318dab0cba19a47198ddb07ea392c1af92a508d611bc920d2411d414a961fa8e4b040e36ac6ed8081036a036c066805d0cba030434f86a10f561e6436d871d050e16e475091ab088a3a441ca83a10af63a169528e8487eb36ac6ed8081036a036c06c80d3019a017432e865f052e00b4100820f088a386c750803708d64824060856f0af61a7474887a90d120fd2950c65d0cbe4a82975c5b917794b8e8d281cb25a303a46fc52a19bea0d7c2dc84eb177948269048254a4c7074c8d2cdb302aa498c96892ef234a4b8c1a5813f1b560754950834b25d54bce3348e4ea5d71974286851325ce07b45b052cf8cba11ac23792cea54336ac32f81d51ce239741c592e725422c2a8d2c15524c64b441a592ef05a2017407591a525e64b8c761808105a2197432f92f51c960d7c58992eb16354bd60da80db01b2) (ReplayFast.packedGroup 6 0x197c276800b0b7210c41438899050a111c00482050416082414c816f0322026c8bc8cff1a02013c05c51ffa4de4be28d2c2e1252539d616d928e9c2711f475945799caa15e432e81d5244115e672a81d51cea469496b85789a0f07549224579a3f639540ea865d1c9247fc2bc91f31d1115e672a81bf01021b1c27685788d8f075432e91f31c5515e616a805d0182075432e920f0116075432e865f05260a5c14c8201041e47cc35087990da61a743d486c705aa01746838e13006e08a412a8253062615e28ffc08b05aa02040df805d01821a843cc86d303aa197c1ef91ff1c5a49bc12a825704020d2c14b8daf01aa05328ffc08100ba03040ea865d073647fc907808b0d3e1eac338869d0f521b1c040805d0cbe0a4c14b8299002e00a4100820f1c0600dc007822901fe0cb409c8d68a3ff022c02e81d50cba197c2bd852701ba0a5c1009208a3f7395473a8eb2a34b497433e4ebf858e0b447124ea98cc63a1616f92929ceb19740ea8e609ccf1974730c47d0a4d2f4e2ef8bd29cab144c7554bcf8ae22f3a710ce331d8618a4310865f1d22386e2cc8e018af62f3a384c2d70e11379e2db91789b8315c47574dab81e6118a6bcc5751d8d15e62bc91789abb03ac23386749a9b03ac0718d469a9703ac23685750ce934f607986089437197c04582df052e00b432e8477088911c62f983f58ade48220eacdab1bae0fd406d80d90cba197c0ea81cd08e249ec50d878125d234f47508ec306be4baa69ec66901b2036c1fa84710f023aca50dc47103aa073406c80db07ea1e0469e927b1bf607542758a1a9a674a9c7614b999bf63a92238c1d5039a072c178cdb309563aaa0ead2d107ea36ac06d80d90cba07541788dd123564b7494242f183aa36ac1fa929d246206d406d80d900ba11c417881cb039a35746a580c10d3e1eac35886db0e4a2e6496e865d173246ac32b8e211a0b39546df4b999b5a395472142f188e207546d583f5253a48c40da80db01b2017432e865f1a0a074c6ae8d3305e235e48d58dc117321ac43d5869f0182379c1af8bbd02aa17847004b9986be05ca178cd3308e2197432f8e1b05e20d7c5de85e11d650bc670d8d3301b2036c1fa81d51a0a35740e9847105e236ac94e9231036a031c02e865d01821a7c3d586b10db61c945cc8d4d235638867108e5582020d7c0ba4e219b5e002c2194d4d86be353270dcdc11a0934ce06c80db07ea341496e8d789a0b0fd468280d901b607546ae4d059a0a0fd417881d51a9611c46d5929d246206d402e80c10d3e1eac36d86b1246206d4699817306be195a699c1b5018e195c5cc865d0cbe0d7c6a68bbd235619a49274b999c0247fc1af829902ea00241404657a5e6392a238c1d505e236ac1fa929d246206d406d80d900ba197423881cd1aba195c6a580c10d3e1eac36d8d051a6646ac69e8b991bf719a47504b9986be16e427584ed050e34345cc4df39b7213ac6d74d3d9d8613ac3c44d3384ca399a238c1d507ea036c06c865d1a66074c6ae8d3d1af246ac96e8de702aa11c26f3cdbf08d636ba6bcc1d31af13576166929d1c864b7472f4d3d9a7a34cc0e981d51b560fd494e9231036a036c06c805d0cba030434f87ab0d621b6c6ae91ab25ba37046f3816f0012040414392331b7d379e699835f1b830fd494e91fb1bcd35766d68e4302024ad269ecd3303a6357469e8dc108e311c47004dc183aa3acc235927b1b8137c63cc86729abb34cc0e983f5253a34f472f8d3303a634f40b6819103aa0bc46d583f5253a48c40da80c7019a017432e80c10d3e1eac35886db0e4a37c46a691ab1aba38046fa800b0b7210c4142844701360a6405b8d389abb05b40c881d305e236ac1fa929d2462064c0ca81551ab634d415992d89a9b06446f98193032a35f46a682b31aba4b4c7094df187ea4a748d28de69a7b07541fa80db01b24b7469e4dc182aa36ba6bcc1d51a7b4a346f94d3387ea07546a5929d0cae36ac91881b500ba19741af82cd018234f434f87ab0d621b6c682816f00120a1c6998e911d8646ac9274d3383aa34ca6a5c0db01b219743c092d51d224b7c2ee4d3d83220fd494e81d50cae0b341af8dab246206d402e865d01821a7c3d586db1a0a34cc7488ec31bf646ac0c981951d42362c6aa85b91aba0a641424d3389d619a43c4c65d0f1134160ea83f501b603643c0d2dd1d19195e94584eb1c950756682865705e236ac1fa929d246206d402e8e5f01821a7c3d586b10db61e040ea81cb039a352c6998d3d02de398400480ff02020a046ad829904be48bc6cd829f1a6934f60e681cb07ea4a7469e4d4ba46234f40ba81011d7d34f61af8e609a6706446d583f5253a48c468281b500ba195c72f80c10f0207540e681cb0d3e1eac36d86b105e205b47308d331a96097c6bc8dc105320a0469e82051b35370606d80c7019a197433180b1016e0064028844508b535e695e84ab1a69352e0478197257a12ac6ad4d33836a0fd46d5929d24620bc468286571cbe0174060878103aa072c0e68e611caa1a7c3d586db01b6033432e866304be34cc95092d9259e34f414c8d5d1a9639d422f4d3d9b560fd494e923105020a141028e211c3616e49654d3381b20fd417886571b564a749188d05036a017472f80c10f02075412f80c70cc6023c15f8d3303da18041874d338066))) (q (q (ReplayFast.packedGroup 6 0xa5c93c8e8c9c270374068800b0316075432e865f1c2611d46eb8e9d031e16e401482971c9110ce0058dd708663aaa8d2c2971d1934063348d009117222c6d64e8d8016062c73f8e550b7235fa73fc06d24ed397e2dc8d9e9cab36fc6c9c1511b2535fe6d781511afd362e6dc81511b1535f6727857b1c4535e60058e1e88e30b6c00581d50cba197c6be800b08e211ec0688d789c330b341688e229b5715d46ee4d7d9bae1e06044921d031e0074084878101bd35e600581d50cba197c683cdd1240a063c6d68109111705446be478181e603e40d947258e321a22238cdd71a1610ce90284ab1b6510c60e181c71b7248146ed42f38e221c3c1c441039c7635e474c400b83aa002c08180eb01c60bcc32e86290c42197c72d8eb31b560d7c3348bbd1d5616e42ef8e9d177646ac23a84310b310bce08180e301d6038400581d50cba197c72d8d531b560b6c1af80871116037c17982651cd90bce23d84330cba18a4310865f1c6248c42ca8bba82071e0439282f303aa19740818e8d23563a7423492668207040c1798465177e119c2368e9d08e23aaa682d27525cd1c9639287809a031974920478185e61974759846f08d63a348d58e9c8e4b0bcc0818e490d8f119475442f385e61b1c081800b06be197c32e8bbd0cc618143c08eb285e74b5c17946c7837e020402e8e5505e60b1c060869f0f561b6c35892d70206002c040865d0cbe0d7c446817502e6002407f819105020a6414e829b1b06354c70c8bbf00a6032c05842f3837e3954040805d1a0e4a94060869d0d3e1a843d487ab0f321ba435886d31a021b1c00592a50cba197c1af8bbd24f60bcc9438e3a85e706fc040800b06be05d407d865f0cba222c0ea805d249a0bcc68246c79a02341c3928e3b0d8e4b82392cd01037e020402e8d07254a030434e87a90dd239540058e490116397c73f80d501ba15bc39282f38cba197c2ef85db05e62ef2392ce5501020174060869d0f521a243c48e990e4a01cc1fe83f89cff022c060869d0f521ba432f9209040249d414a829905d9397e0458e550cbe397a680cd070206002c310862907be166432e86631c621814759857b1a02335a72ec05d01821a843cc86d30d3a1ea43749207050e0dc494d4d07837e020402e8e5d059a030434e87a90dd239fc2198e55001638c410382871a0e17a273fce5d059a020402e8e31040e06fc91892089cbb395432f8e311c920b4404582df052606fc72e4e558206396a6abc35f06962c4a179c36f05e51c96040805d01821a7c3d587250d62002c0188005000200cc21781711caa355c2238191053202e272fc2931cbb0a6472ac08100ba002c93a92029a0f17d493a82f29a03175c66a4bbf8cc646923c0c5d7177d107672e84ab1b450b662b781058c1217aa081c1d5020a4a7416c810308ca34043c092d50016075420e8d069a031194233843188623a72081c1bf0206041416c929d001608243c092f11cfd082610484331a0219a46834d019d6610ce23d8e8c8207040c6808081020a4a7416c810325e201742f98e490ade395475782cd08124952081c105253a020402e81031a16397c060869f0f561c94082800b01024b5c75584751c2610cc74e4d0b88fa3aaa081c105253a002c02e92f10102197432f84771d3a342c0818e489cff4a7400581d50cba149c683c65d0cbe3a447258ec323560d7c9758ea09a03075432e85271d551c761e2841e88670e6c21946ef8cba197c2868bb882070d7c1668bbd018216ec34f87ab0d62040c0ba45dd8dde0302082c1d50cba041423285270cba1c7496a8ec308de11ac2ee8e7e8e3b119432e871b23564bd47554105820a341c005865d0c52188432f80d101ba11e423e84751c2608247188e9d0b3215ec66a8bbb0b720dbc2eb8e491812335c142c303052504160df80810e3a04140ea871b05b617bc0358e831c623924168820705091c7638e8105a5e23aaa081c105020645e238ec1bf0102017423b847b1d3a38c4746839b05a2030435087990e3a48c468083e8a46315d4757520f81160b5c06f4441811a1102682c1491a0947ee02e80c10d3a1ea4344807300064822741c65f01160a4c18280de9cff3a443348e989a7f388c3848d3e9ceb35e471d4e55872a0e6c74e8e1b8cba33fe046844497a3197c38f8bd0801739540ea800b083915e62dc8b1a883b141c933420988f23a32005ce55041203a40718d53010e03ac72d8dab06be03840ea806d0cba18a4310865f07be002c2918dc10e3633fc7598599088237e471884550a6615ec2bc841d1741370603482d901bd002e72a8475001533fe1ef871b1d3a3acc2dc8cfe9b57354c3848e488e3718a43108e748017082407180eb017a395402e8e131d3a396c6a9839b0e12392400587ab0e3634046e083e89a031024757400b8d621b6c392800a99ff0f7c31486210cbe386c7184471811a197423a844507420e54015802108e115e620384031d0511c604081d500ba38c473f82070072100c03986890f5219b40078101028e36ca104c65d1caa075491082088863023432e844507420084220866305b236ac06f42099caa075432e820908ca149a1fac2e125b9082e1058526850f01741fa428580ba11c2105c47908fa3a62104c579059a02040df805d01821a7c3d586b10db61c948fd8e9d00170d7c16681bf0102) (ReplayFast.packedGroup 6 0x7c0a34209a4b60282081d24b08d6491c23881030cba0824752866923e63a82104c35f07be197432f820b04121e245de837d0b720d2c71d478987be082c32e85270e3d1e061388da6841311e4104471f89d637cc1a58e3284170d7c32e865f16262c6c27585b904163b0a081c62108d618a42cc8471248e492c32f835f020638b46d78ea524de0d2c58c410388e211ac923924b02051a764c58371133d177632f834b1b5a36fc1be8e0082070d7c0818e3108ff0d2c6d941038c4218a42cc865f16362c642dc810288e311ac923924b0cba39147118d9f1c9e0d2c1ae91f324310d767278d030cba18a4310865f1c8616646be8b1916ca2dfc1ae84ed1bcd11ae6eb924b08d611fc035847b24ba0b6c331847101ee037c043845f0cba197c1af884f111a22644438df308520d2c716447f801611c4005871b06be11fc34e8df30bba19d234ec65d0cbe3414589838b028a369a2eec6630cbe37cc2758e331d220d2c58d842909522c3c75c845f08b601140ff447f8a7217746f9847f0ceb1c7c74445dd8cba197c58986ef1c660d2c6dc447f89d6342a238c0070cba197c68d8d13230a355a235c2db000e19743318d1d1c8a388c6cf806501ee0d2c235847b01be021c43a886508be10a442c446b9b3e002c93f444585ee037a219c2f901bd10c61af84310b7219a471044318c4218a42cc8e991d8613ac218420988fe0f7c5cc8eab09d60822218c65d0cbe0d7c3348e75177510762ca85ea85e3001c69542879a2a09c46e641d5800e34148c282711cd204162758e70801711f438d400788660414003806905e219748d5808d084a002c0ea865f050e1e246e8818f0056111423a8d00850f197404681d50cbe10c4143800b03aa19746ca841d0956149c6ed443183aa481420e8e1b00560522178c477177d001e32e81050016075400392210861001e32e81052356023400581d50cbe341c21981050cba02340ea865f000e4814143c18f0056111423a82f0800f3afc1438425001601746ef8dcb1b8a49a423780eb083a386c1d08dcf080647ec337800704a9107623a8d78850f19748d5800b03aa017423b8a1b1c3600ac1d091f71b9e372c6e88dc51b9200e420180eb00e61a243d486cf1b564932082c105050e4a74746865d0cbe02240ea818f021248146bf8105050e4a74746865d0cbe02240ea818f02124814005818b253a0df46c985b902a235b2143c2870016075432e8471240a10740e1843123e636b220ec4710cba197c04481d5031e04249028d7f020a4a942198471083a17742358eb28bbb1bfc32e865f011207540c781091a9a481472a85dd0f02021402e80c10d421e64369869d0f521ba434982990016062c17792030baa49d490482570852000c101834b0142366c1578d348bbb368c0a88d70883b197432f808903aa063c0849205249e3952143c105050e4a7420e865d03aa384c293441d9d1a4814005818b24660df493e85b91a650df672f8dbe850f002c14384311c263aba143c433020a4a94143865d0cbe02240ea818f021200a4902837d0a4e04149528433050e0224902865d0cbe07540c7802902120df4903810508664a941439205111635341ef867d0cea107437f82990bb9222e04292328e3f12ac75045dd87be1884314859900ba48c490192010af61c7c1b685dc8ceb0a1c04492051a9a197432f81d5031e00a4084837d07be19f402e8e1f0cae491404191fe86fb197c06e91a4850f0f7c31086290b3219f400586631bbe37546e2857b050e18141be8bd0850f15ec042800b1b9603ac33a8ddc820b10cc0828bbf020a3abc08281d50cba149c21981051a96022490281d50cba197c0c78109050e1e066ce81511ad10a1e21981050f02352c044920503aa353432e865f031e0074084874305be00ac75f8e7f11160fec6bf820701060a1c2348d8a9a973afc00581d50cba37546e2852700163aa46e48207010a372c07584311bb648fc72e4781820a10cc5df81051a96481475784331a9a197432f808903aa063c084878105be387c6bf4eaf8016075432e8527086135360ea80e901d649246a64e1f8736119c0428ebf03aa481402e80c10d3e1a843d587990ce21b4c70f8eaf240f4a0c6ce4eaf8cba197c04481d5031e042407d920500ba081c00780351ab60d2c9034e1f8cba197c04481d5031e04249028e7e9a970414219800b1baa2efc219800b1b96075432e85270016371404282c70862376c6a58ddc8f030f7c948410583aa197432f80d108f611c4902818f0212222c219865f01ba034432e81d508e2063c01482971aba002c23e8431020a15bc3c04d5d859a0b1c71f47819d5e392474e8e5b01063572082c663020911c60058dd6886710cc00581d50cba197c70f8471011a46ac2228dd10056063a238ce1f08e210cc0ea92410f020b5c32e865f011207540c78109240a49146bf924f8cba197c04481d5031e0424902800b031616e473f52458cba197c04481d5031e04249028e54a483002c0ea865f1ba23a34035808b05ae0a4c17f80de9c3f10cc0ea865d0a4e11c4219800b03aa1974920808d088a00ac8fb8e1ea48311c4219800b031607546bc92050f020b5c32b92310b7248ce94a8ea0a463481469947818cba197c3c04e8d8016491a219c00b1c260374068847103aa197432f84331bae48140c780290212)) (q (ReplayFast.packedGroup 6 0x272072c00b07e6028c0038d2704d238b41378e1504063afc9028daf00be0d2c12986cf0f521ba472b816b0316197c1c88df501da0e1c58582ed04fe0a6437f8e44814705ac0c592050112186432e862d0cc6197c04282f100ca09a413782850182072491580f5243a063c16081910346005437f834300f6386407280a31c0e05cc1c281f3010a19740e1825524061194234842b0a4638cc1a58a0e84ab039c6a941738c3218840fe835709b21952051ce190cc60b0414280850cba38946b88d471c1638fc9628041053e080c1298a0f0daa10a43a6869b014503961428d9d1b4636f46cd8d351ab6381c10180e70076027434b86950f321eac36586d30dd608ac12a859b05dd03061c89205050a02140b5818b1d7e3414215842d085211ac0e1847f01b203946f48de51bc20d2c97692db0daa1d3435286790182039c91a80fd086103960e18ebf240a0a14072929908e1039607281730af20e1c70392028af3351c7058e3f053e00f4104447fa40a0a1475f846b0112197432f818f01f6042423f8de51bc235841a582030082094c276c00f246e1b5223fc65d0cbe02240c7810903863afc902828508e311c4076838724060a6437f814f1aca0a6c6b64471829e35c2235d2051b32368c6cd81bb01da0e1c901829905361bfc6cf437da53a018c45c8dad04160df2218c041001d107632f92a885b30b646824287850e369a1fac0071a4504160828d0487e70bc41388e6c86bb011c044865d0cbe2f2a082c4291b4e0a1c08242d988520412143c34b1c4d04160828b20850b017c0308d9c8017002c17882691cd90a060e580de81cb03b40728d46841711ec1fa400b8016375a081c2df0be5002e0058103041504161b781048417198c30286290c423acc72d85912486197c105837b17a62f42105c67517010806276917883ab018412a41738116198c32f92250525040e00586630cbe040c04582df05260a5c00f820f058205cc07881d50cc6002c08182df01b64a4a0eac0df08f618a431086630c1210720b9c1030cbe0b7c04582930532002c75f81bf010205cc7168e571bea01841c380ed0d8e480a0b9c00b02060b7c0b980db0e8505ce331808b05be197c1498297041e0b04100801f05323afc0df8081000e1b1c0ea847d01be03bc0b98d1e83ab3afc0df80811cb605cc07780df08f649447188081037e3afc0ea86a10f321b4c33182d904a905ce0038d1b1a2e309403083872405040e08180db01b217bc00592628207040c74e41478d460302081ce3100160bc40818e671c920d7c7558173008a021c07a866309d6051c13782bb016a116c0ff85350ddd05ce32e86630cbe0af4724835f02e6396c755829d09d628620b9c663057a197432f8d471aaa13ac50c8e0704de051e1c68d048207002c1788ebf0cba040c73080ef00c206fc0408e4906be081c0ea869f0f561ac436d828105321c840a3819102e605bc0808df283ab396c6fc8eab01da4b1a0a3c0ef00ca1c8490b81ac8207002c1c8865d0cc6117c0d78e610cc60af432e865f0a7239241af8eab09d626845d48bb91722286404d81df1a71002e6eb800b000e349c1388e688017040c38486210016051c31485910e3d002e00581d30396051c2388271071e07520a3ce9d0016036c06c85ef019a197c9718103828e002c0818e4906be38c4003820b06961e04689420b81b6034c331810508b60e7c178841507e5051e00582f1028e072c2758d0504e20e3a0a3c1d31d55041632e865f16362c4c2148b0e8207188400580db0e3618a42cc80d9019a197c0818e2d1d4a49bc14280db0e363a940e98dfa8207002c06d871b254a188431485990cfa494404081b501b2033432f8105050e07341ae810304fa4adc3848293052e06bc14c8201028e10c47158d9d1bca34fc701839b0202065401e80e5001e082c04e4431869636b46cc8d350af603949044147828e49ac74a81478cba197c58c8b6502da2662081c6210c52166432f8103028e38ac7118e3706be16e45e7435d8c4218a42cc865d0cbe38ec6df8e9906963b1c2ba8b1916ca4afc0b68709035e2662143c1050016036c38d80d9019a197c218865708d60a4a082c00b01b61c6c0e581d308e209c41c781051a090a166d7834b16322dfc1af836f0bae391459582851701051e1a585dd06be367a081c65f06ba0d7c2bc400b8016001c143400b8016040c384847f07be49740a391f10e3e3404752471f8cc6180422f8db31d661c7c1a58e308e3f1c7c33ac5df24e111fe00581030e12197431486210cc616640a386750a0e117c23f8d091c5a36bc752926f06962d945bf8b4d091645f223fc6630e12117c17886210c521664759878908fe09c471347898e3e3a54718471f8cba2d945bf8429169919d60058b990cbe040c04582d70526002c0a3846b8cea1c7c23546758c4218a42cc865d0cea38ec7158e331c6e13ac2b88b648ceb197433a8b651d2a34cc74c46758cbe13ac2768ec31a1a3a545bf8b190b6e48420a3c65f0206022c16b8147052d11c60038d310cd234ba005c65f0206022c16b829708e211f423d800b1bb637440a384ab1b29002e081847108f6002a238c65f01160b5c14b801f1d0617ba005c10301160b5c32f82970016051c23886751b5d11c6005865f01160b5c1498eab09d611ae17e8d04841737c434b41478052) (q (ReplayFast.packedGroup 6 0x126a6b0c9451abb175c2e04d5b83e60e3a393c6c90e4d355e3a8852a9aab060427f4d538aa200ba6a6c50b09e5352e37587a522c935260408085177212143a391d50935351e18483929a7f15442a7802e9a73021404185c09a6b07c40f580de9a6712cc8b24d318f3e45aa697c12b033d34b625c91649a5712e43d64d27847e0cfa692c48b09e9348e1b192810d71347e32186669a3b1b043304d1ba3ce0c5494083628f5f1ebc3264d17862a0d8a68ac63b23cd344e10782909a1b021403f844c9a1718ec3504d09869e1862683c08501062eea682c63b0d3d340e3cf87789a0312fc612c6390f592f4e17e838c97a3077c0ce4bcf83ae0e3a5e5c79f22c92efe04280830b8a24c44a28bbb8a86170a5dcc48509e92ea61cf841323411a5636a86949733110467f83a108c50e6e1cd84090e4b0fa43928072972300e40758b1b881e01ca585c0e7089200fc0504657808a02ca230c5cf08c113e627c86569433032c06485ee842718d4109802f0a9e092a4d0c1090392068c0c34765853608143b2499f806e01ca4ccd14708da44ca2c3c02b0216043408285810b0e18d2104c99902a208224cccfa302b2402a1d5c3ab075218d24c5c3a507a922e6390874709dd222e8c78534910f1bd419a47bda566027a140c06705011ee606c81f68f6f15042b047b58b8e199a3d8c135027a042c19f47ab88f204123d4c47907f11e8623c91a08f330f642e5845e8f2f4a048f34795873e46823c9c39f07a91e4632086668f1b0b142b985f7234e07523c5c02904951e26097822f005d1e0637a8e408ef70e7c08247758a66472a3b9c21304951dc6322864106ad1dbe33c86f08ed315048ba4765858648e4141475fa33215823aec02902220d0412547578796172c3aad1b70ac91d361cf83d8874b0e941d18634856f0adc33346dd84521b2c36e474b8e1614aa39ec0e7007a0a8439e47438dca1a823a0d25307d11cf603f923c8e6b0184904466f80c619ba395c08325611ca616392cc8e4719048c8465b8c82196a039c05d00e5158631d856082df02040b7425380c2094a050c07f01410a0e041828282e302040b84175810205d21f4c06307d1027603f809c84af018412b442f810a10ba04fc07f013d0cd631f8334866718fc19943378c7e0cda24ec63d0939128631e84a0893f18f424f449b8c7a126a24cc63d0931157631d855c8abf18ec2af47218f421e4238fc7a10e791c6e3d0875c8dc71ec437146738f3219ca38bc7990edd1b2e3cc86ca8e271ea4977466d8f5219b2388c7a90e451c3e388870e8e0f1c4438346fb8e221bea373c7110dcd1b0638886c08d5b1c44356470b8eae1d52384c7570e951bbe3ab87408dd71d5c39a46e58eae1caa35fc7570d7d1b6e3c5877a8dab1e2c3b446d38f161ca2367c78b0ebd19e63de8678873b1ef41ce46c98f7a1dd2363c7bd0ec91ac638587728d5f1d343b846718f5619c2352c7ab0e2d1a8e3d586c88cc31ee433046a18f6e198234fc7b50cc118563cb86148d371e5430a46958f26185233cc78d0c290e76389839c801f19e400746778cee003a339c673001d19c6338800e8cdb19b4007437d836e0df2198c63f066119f604591bc8ceb022c8da443d811a10f205cc087017102d604380b48acf190c2b343438c8a0d0a21fc08d087d110e046844284bb01a412e429781160a5a147c08b051d0a4604582908527022c149429581160a521b3c65f06cd13fe32e84fe8a03197428045038cba140a27ec65d09f901ee032807a8167021c05940b1810e02c205bc087016d052603381488acb190c2b2456d8c8615b22b4c6430ad115ae321856a868319141a043458c8a0d1219fc645067d1966320865886d3197c1b443658cbe0d9232bc08922d106260448188830f02240c3418d81120632282c65d0a090fde03583f687f301ac1fc441d8116107232ac64723951866322919c8bbb0e9c8ca41ff809607fa2bcc06922c511fe0038d3088e3001c696446b800e349a218c0071a4910ae0038d1c87f7172c33343f380ce485a1bec08101fe064c0b7435d820e052e033814a85db1e2c37242d98cce172c1a7824a850f173c15d4285850a06540c98f5c850b3e040cb8fce829b019c0e5814c84ab45ec8b0420982be419a0c7c1cd0a6607e2082c06b07f503960e685248183468c29240a38f521aba005c0a31cd2030400581c9243a068c915808502d64814051818b07e60e341788d05085610a4072929d1aba369c02f81c3020a098c7038e0f1aea352402080e7041104161f980a31ca10396005816b240a028c0c583f3071a03040e4922b0cc60a1c22f82d88183002c1f980a307ea02140b5818b071a341421580c1253a098c6ae80e51aba39446f681c300be03b41c3922d2405039604292051b32368c235838706f90306005816b240a028c0c583f3071a341421583f5010a022432f8285050e3afc08280c101ca03640da818f1ca209546f692230cbe03b41c39203161609fc0a78d6c84ab002c331929908bd063e9028d991b4603b48af40e5a40a05ac0c5810506ba019404486190cba18b431486630cbe48740c78029021206cc1a080ef015e092c2b283cb00f5028e1f9800b240a001c0518d271cae36bc134826f1d7e017c7168e150696080c12986d50e9a1a6c07281c9245648746a7819102e701fc07382a1007a) (ReplayFast.packedGroup 6 0x150c1a7884323061bdc3678561077a23f241cc221069e45ac3ce875b0de6460c41f8e5710711ffe36786f686f30b641aa8093010e022c3ff8e7f11360de43ce864f0b4e0bf44488f5384760ae21bcc2d90ffe0d54049884f06f21f6c3798f529cff021c04583031cfd3d4e1a7881d1d7f0c4c447c12306651c06189833286f318e475c8379111e088474a811b067a2074189870106693a56043808903610b661aa809305b23a544274eb9810e022475c4e95869e20741898e950fb6048c19986f90dd63a344444e95903a0c4c31c808701120ddc0f9888f23021e743798d6b9d420cca16cc2d9069e24460098087004602243f9c13903611c068f4918085b30d3c1aa80931d7e38fc0118013026624441c5870105b20d7c74e8f528fd309fc43a42d98716008c00981330532021c04580250fd2206c0918d6b1eb23fac04d82a110b20b647ed47e98046004c0998087011602243f48f5d1d3a3d641508e951fb60d2c1308fe48fd33dd480e908906960a84843826121051c06043808b01121f643ea831b0fd21fcc1b18f7521121c04150830d23051fa626281450fe6030c046808b0112410481f818f0a02410c27587e892230d3c71f89110fb23dc43f9c27f0fe53dc601180130266022c74e81451f3924460118013069e04cc71f8087011239c44888f531ee63d940a78f7092230d3c0118013026639c413f8911011a022428185010902141c47d8e9110e924460118013026639c413f89109ee70a7414f819920fa09ac83c4f53810e02247a9829d053e3edc1358fb09bd337a43304f5d810e022c7c281971fd53d4637a91829d8f0234043845e9d87150c2af4e679ce209fc7334e71811639c47618195032e3f1a761ce71010e022c7ac81931ef93afe046800a922324443f94eb983e606ba759c6391d5f13243d64eab885216f2754c4cb1d4b121424d4ea1823606c274ece9d024a048c4164e9d8faa04a43f24e999f2a3d440ca8f969d2b3e741af8f949d1b120c25d849a812722840498e8d0ff205b448d887d011a022428085030a0e12044818e91828a12ec09284af238a126a746c87d0636021c044834f10923a2631f81b10236465a741c4290b85238e19987cd8df61cda1bbc087011206ba049c0870112024c3fc87cd06f220541bb808701160224471895b04fe3dd4150908891c7021c04580891ee6420c14e90848f9b0d3c04380230112380c0d84379810e022c04482b906ef0e2c0d7409381260ddc0c880870046004c0458089069e04cc42481231ea63ec414f8fb486ef064404380230026022c044826b069e04cc42481231ea63edc14e8fb4812721f41bb83790125109e245917081272054043808b1d0620540c887cd070a0234043807d0046004c045808904d608dc15e81331092173c091895b11c63d4c7de8fb70126109c9014e8385fa0ae26e3c69f0d0617e23cbc08b01120d8c6e387969cff172415e4e758d3e1b3c2ae4e71810e022c0448f7520f606647da4e698db616fa733c37b10e90e6e233839a9cbf1a1c2df4e5d8d3e396e34185fc922305b44884e578a86169c2af4e55890a39468bd84f09c9f021c044907f1eee06647dc4e498c8a199a721c315232d38fe01180cd029138ee39087c09c6f1a0c34f4e338d021262718c6390f5d38b602880b49c5718fc8ec4e278436087431a4e258a661492711c061040619b20e3c2d1038e495a114c2030451114e22986669c4303e470fc1cd01bd0aae23d83f8851f0b5c155820f051d0126024807a9c3316ac2d38c6298bb16842d2859d18b938562a185609c27340c2df4e0f8bf61a0c3d142098412383c0a8815f20ea16e48204e0f9c1e05647ce85b91f59383e7f885b9202d382e40684f09c0f0a6c95547658b721d92700c29d1c01380e02981389c03027495192aa9bf74acc04e4df9873e014422c80b50b9a0f6a6fac205053e4aaa141c2c3040a0a6c1414df388de15c41f442efa4760bba087c1cf021e05226f8c5bf1b5f09f41b24da38e121f146b6c5d70cd50ad615a80f30169358605781b29a0b1cb44a8d16d0cd524c62a0855e921b120c25a849a8d8f1b1c3ac48f58e161f1246ac355231921c611b833e827b04240c34137827a005409b44f790e213dc685893090e323544868081010a1c246b644f79b5e254443888d5121a1904040808523961884245851309ee1d2436d8d610ccd21c646a890d0966020404288f50906144c5dc87470e3e21c24a5c75103ca14b24a2c6db1ab9235632e8daf12a219044a288d512952efe36d8d04928b021404189451aba1b6c6f288f491ab021403f86670b8a2efc2e389310efa23543728da29bdb11f42f84de98d82067a6f2c63d0d3d378631e8ddd8d02126a6edc55d0e361de26ebc63d0d0246ba6e7c681094137362e2860887bb18fc34f43d387a600641ee4dcb8c52199a6dfc3a107a936f68e586230acd36e61898db38df639022b5c6310ad521c6257814510e136be47a8d2d8cfe1e746964dada2f62ee23a1c743089d36ae190836a9b4f0d6c3ad855d0c1e12626d1c8f5077a113a6cec48306b612626b0c085010617146b0894a9b3709141a14d99830206c26cad1e70d9217026c9c3090c051c9e3938d5c9b1713248b24d7f847e0d126bec69f0db6170a6bcc231005d35c636486e09adb2ee447a4d69896614d26b2c4b91a96))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac0328f3e800f3bcc003840300d6019c89d905d0a663fb2815c409221d001e0038ef29eff008400883d90b960f527bcc3d907aa172c83f4007800e0ff401080111ef20f641ea83fb8c860fea7bcc06722524164299815521513bce83d8f791de610248154ef381ae034c2928ef29e833d0488f840f22813de67bc82d912520ff447484cd1efd421e89c84112279165e03590030b2e019476e4f798a5212f47bc83fd05b2138c843508988023ce2843c0651e9142162a68566a0ff00740088e4902711d2e3a5866a9ef341fc83d902b097a3de2815c40720564562841c40322554206035913ca0ff0ff416c841108123dfe2718f7981ae034c0358525227d165e20490108b271bcc19b41978b2e188c2c94193832642040cb8f7e832706640c98f78a0fb173c05784629f63080c7d8507b87fa0b6426d507990222114113893ca0cf1e7442cc6f31c811c9624188590939003600680030e49410e2e28564a08315042ae4f1f80ce019478f503f8b9a199a81dc483093140b60358065084140ae06b80d30a493bce035806700ca3d3c77984a91e853fa62f785969fab176c8d94fa99e62055c7734f1f9e163c7c76d806700ca053c7734f1f80ce3c2c0328f029e173c2c0aa815b1f413c2e7e5815120453b86777814f1db921460aa90a285b3035c06980c50a4a0b644288f0b06aa07f2428c0d301ae149400e80111dc204e41a888509dc3019c0328f1f1de6053c7704f1f80ce3f540ad8fa890a3034c06b85251e3e019c00e801110a240ac7ea815b1fd23ea2815c06700ca0d2c7794f0b80ce01947858fd520550b6606980d70a4a0c7c81680d301ae149403382d910dd3f5606980c5003a00440a8815506aa07f47ea8fe986a604e278fc0d3018a01a40338065003a004478f903b02a205548648fe9213604e41a881fca05b01ac0349155227615d486c502592a21d3a3a5c74b0f89407e008801f0b96173c125501d830206b2428c86703ca214280bc6f306653ee67dc91baa01705540ad8fa49fe3407c816857520493fb60aa90aa9fcb12bc7e7d1c5093115ae2e682450ad60cfa7e3c06b00d23ef62a685949f731ce43a74fb789063ed48e291ba9f6b04a44864fb1858a1cd2337c66f03a93eb610182d385a60752700c04501de01ea35bc0db019607f234cc0cb019217ca21ec3a1087900261af829d0d3205bc00080091c011a6635b86b50dbe1a64395800301393e8e27581749c030b0c7004f9d81e206940584f97875e18d27c3c05507b53e160fa85389f0334d429c4f7d8db61d227bbc6c90de13dd67ba81230252270a7bac981024a2b5a7b9cf730fa604a43f04f73824a048c41446bb81361aea7b8c65f0ccd3db61dd8f658a86157275cc3b90b561572733c50b1cce183c2de920b0cd5399e2858da31bb1393e0d781ad009a02d2712c54d0ac936fe2b3856500ae36fa228c69f0da611426edc5431bb616f26ecc50b09dd36ce2eb8e150a861d6436485bc97370f1c1e7802e8d77068435d849e92130e3417285fa91db18fc7a847878e361e1a44dc5430abe22366d9876290d71bcc19a45bb8b7601f2432c0870116173412282be8b77021c04582fd09d308dc15c4091846e0d1203ec07d012222843e48093109e38fc44d863901a2033c046808b011247643df88990bde175c82b90e32212424433585bb1736141c27484810a0a22323edc639063b134c3d6409180fa024c3ed91e301a2033c32380910a3a224c18e88990be6177c88c485f8bbe415a42cc72d0e7212ba3edc84f1c7e0234011801301123ae43ed8889026a120c09281451d223e547d1850709d61404446407d86f601f23ccc08d010e009c009879908b91fa60928e8c8fcb151c8bc47c981261e5e184838c8ce3046c24d45d98a8218ec8bc451f811a0224280442d9eda112482c431f8c8e478a18ec5130a1a242216cc14520a5024606880cd011a022431285250a0901f6049808d011201f4435809110ca217c16c85070a010b6631e86a10dd6021c04484b5090607140eb849b023606ac3ec81931c9d0af631f81c5a3ca14b2048c0910fb221ac043808910be18f40d8811b012f1a04486409182da21ac27380d1019a022428f92af0a121c246ec86a080fb01f443e87fd0126024475c87d902da1fa43fe40919d721f6404980d1019a023401180130112219428085030c4a196471281351ccd01f671f808d011218e415e8d0111da1f943ec885f00fa219428085030a0e1204312862f09720b648f391d90dde45b43ce84ad0cd619341ef85710ba6163c439407d90be18e4043808902da121433091e70d82473c3648bb909e201f442c809b1eca067c0a7819c80fb11a40b687c9010e01f40458089112221dc43a827f085a3dd480e87970122025c0e28611063e0c742df86710bb24aea3f4c08b01121fa484548fb8b4e34da3f2c2bd1a02024c47687e511f609fc18d80870046004c04587971f0e065c09a8fec91f734b447d47e59a5a1f927aec69b1eb31bac24c48ed9d7234b44764e7f8b8a199a72bc42922c123f639c91ba90130c2430447fba3ce473c9574379a2ca38ac3ce42d98c721a8215ecd2d1011024e1aa809305b20de415e87fd069e1fec18d880909a204a441c48918b8e3b1a41cc3330df61e9c8b242bd85fa39fc043808b057a0ae42e785cd044220e449d895711ba) (ReplayFast.packedGroup 6 0x1fb48d287f09ee7001c4634e85905223dc478863f2349399e2d48f6c827b1af46918db302790b7616f8602842b085416e82969b67005c00a829701b2061a691c0c9018e0a5c0148186827b197468f813c92ef042409d46b98c7a0ec42418e32833b13748e5413d886e067423186bd0cba0ec40b5827d084a199c4bb813d0d722f461808608827b04f416b8297005204ec5e8413d8582083c14b80d9027a2f460948d8092ef0234333842512ee0b5c160860917a2088456b8adb1b662b724bbc297003e00a406f813b039236046a88df7033225dc1bd897497a309f421286092112399a35ec19d086e10e432e808d030a0a2c33386bd0fd600bc231805717630bfc16046bd802204ec7b98d80833b10dc21c808f08aa02b4053819d0d7926a657691b315e11af6046816b0cba09f421286670c6e190c35e87eb13522ec468d8bae976305ac31b827d176204ac68d89a297632ec406c813d1b012ec614b8029027636024d4caed234a2bc23f5c2890306037a35ec8310fd637a4474419d855a0abc047865d1d0a46a42b6827d084a06748da46b9a37a0d8e31f91e71a361b246ae8bb4833b18fc0b5827d084a06741b186090cc2469c68d86c117a22e3a1b1cbb3138e2ffc18a8d2317a1067631f816b04fa0e440eb81c9030e00a414b82df0c0a46f44d4819d0d7a1ae436d92810b8618442a18363176146f631f91b79a362eca8dacad715b646ce31d91a4a35309f40468425030a0a2c01788f7105218fc8d2856d11e13a16157856d1d09467654b837b15053a16047919d1d093b0624d8613066526a63338d1b1352175c2868ec0a34f346c8f389a90d9235724d3cd1b134d467631e816b04fa10948ce8de91a36269c8d289a4a33b18f40b5827d011a1094144818301be46746f487ed234b150c6be519d8fe237a631e812b1bd1422616f85ee9d0b19747424fa38b8618442a183631529399e31e86670c0a19047334e85855a3a1433386050c8218f413e84251ccf3e8c3d68e669f4718f42648e669d0b0ab47424e91898e13245604e67961223445834e1989061f92004c2c700111e2611e87888ebb041c3ae41c780c2071a2c3c47b0b0d377e3188366814300f40504dd5881242226e8c5d71ccd37260e08fa29b8b167470c4d7f89063a42395c5c70c110b36166872a8e5303b43944a1b8b3624c247cc34f1afd13de040865d010a37548d58dd10106372494e8dc51436377c314862109ed23ce32e865f031a00ac90d80db19fe002a41bc32106c913e60e884f8900f467403f808311f2201c41b88f2a33b201c11388f2a32b115c1589140a32317242e391412322032c05b80b522c6006422151918b92171c8a08441087e458c00c80b8a28345048c080b4a31f013c1255185841e0a4416f82d70c0d460e1388606a303005c00c916f8522037421f51698c1e13d28b1c18122bf13fc319836aa28f02040418d16a28303240658291005a10fa899c47d05be037a27bc57b0b3213da686c4791751202e8e0833287bb209c1ee8d0d10150f7636983dc9273089c1534933907a1a148b548db9a9620f246cc1f30a711a1e6ae863f0d0d202e31f80850106202c2e285cb11b2236c468c6871ab9202e405863f11a2171c49c89330d0e450241bc2a71ae2341a405c63f2266202c2e78836a267020c03f8227054e2efe37388418c7e1982405c63f101520f60948e8c901720f44054837907a2362413c827177e20da41ec6871a0d209e042807f0b9620f441388410efa1b942264841a26621048a0c08501063572899c83d0b8a20dc683877d0dca021403f85c7104e44cc2274bbf907a2efc683513b8c8e47b2899c3bd1055447e3c285fa9a07340c8b251198c621652337c32106cd0036006866ea2130ef470a50e38b52168c2d68cf098c3176c2eb8c60a13715342c75087a352426c8434c5d8b3616a42d38c6498b3317c62e8c58a193080c16882528caf03bc32b50818aaa00ba33ac2150ce917ae106825c8bd317a406e85eaa0bb01440584fed897613042628cac9de712e425f88e888630c4c8bc42d38af60b4a003c0070862100c2048ef3225510c677984309ef3121424c4ef387fa3bca79dc4ff19fd3bce8548fed1efe199a365c66b22de459234bd1e50a61001e0038f3b1de508a615082c50e7a3de41c286970d9608a41968356a05711643334f798542027279dc15100d6019c82e4ef585d20e22774d11d081e44f22cbc26b0acd10c603580651e7e019421890891e7510c62008f78800f165c77980070862165c255806700ca3ba42008ef48b2f40ac20785972101028615080a0a057165c218806b22393eae2e28e248b2f102420180070862019c255905a886340ac1fe8021003a00442188f7f07b204e419e85970acd3b561ad849c8b2f18a42cb443180ca10c4003806709563b542048faa886301ac801806b00ca10c41fe8596a157176c2be502b80ca42ac8158f2ea15701ac87d50a981ae0084845ce1b001541fe2e7830e800f41fc84580072137101c2049150a117001c845907e9f5b15cc7d650918596497a845c06b210d41fe003806b00ca46a283dc2230e6941662e486669fdb0084008864307b1165e7bf907e85e3007400886450271001e2cb80071fda0bc47bcc0651e993b4e7a384491da50bc61fe8065004200442008f3905e23de27f6c0071de7)) (q (ReplayFast.packedGroup 6 0x193a93dc4b3097e14d465451e18a1a478293cc3bd2463120c91852778c7e49d62418ddca4e312d4672526f86e22df2935c3bd207549a61d38473087d499e0c087eca4c708ec15d525f862649762459178a4b70dc45a9525597fe0dc45ad5253954249461b88a78a49f150c8bc524d954a491e1b88a7c827b04f491f52458a86499291fcf7123ff187c1b251bd860618226f4c08100fe37a22c9c59322c935ae47a91ea977b07740e249d18b4e16a463448cd8c7218ec57e48cb9752065a451c00711991c1600388a2830f001c465413d827a061c057870511f625148fa81b11c0604e4160801705ae0a5a4a2c02900560a5c06e8cfe91f7036406d92448fe31d146ab4705830e04f413e84250cbe1c145de88fb0fe2347c31f89448fe3197c68f88fb0e0a02bc13e842513a21fc431f85c30c22182c3d9816b061a35aa4e8c63f13a145a6241872099a30c4c19a48fb8e0a197c66888fb22d2347c6585169a48e32f247dc65f1a3e1c1466891690e0a334431f8ccf11f6336a4f1c02113c5334632f91bd19a21e4465f4cd18cbe33443c891b7a36e30aa8e9c63f04a93346242865f084a1e4446c8cd0a37b1e4466e51b585ca0e228b4c1290ca12ef609e8bbd030d345e0b58bb899a333a42858dd90e8e1d148ea8751096a14b424d81d7023635825decbbd23fd1fc624280af084a1de43be91d50e121fc25dec47719fe0e8483e4bb38056006409c47058cbe347c38249e381ae33fa382c27d084a46d4212827d0c7a1c1424280af0f66479c8ea91cf0fe32ee40b581b10236127c383c3b120f91c1657391a515c5061e09e818704fa109438391690e0a2ecc3f8863f234a234465989e323a62f325d9c63f04fa10943f889d1a34a23446684705830e1c1c21289d10e0a271c242863f24691c1613e84250e0a18fc91f8bb28e0b05b468b87050e122ee48de49d1827a061c3838bbd13a2327c0958e438c7e390a8e9c16d1772474c68b5169a2d21802924c6eb0ec145a623b82df2489182e8b4860b0c1a170c7be84f4a2d3479c6be91cf22d11c1e09e81870e0e1fc610e829701ba33fc31bc3af0c6d0b7616b82dc843b08743f8470784fa10948da863d23ce473c92491a50e0e2a54571816d1301492654b8ae7130a05b45dc5245852e00b467f522395a6488c56d4e8589923a12921c3112471490626484cd18a548f62d0864ca36f0dc45c341878d0e061a4f5c37115051af6379835b1d811a1e32f8d1e8c6f0e842b24187a4362f4409e827d084a1af431b86871a06061a31bc9eb0c7e18dc4a249eb9a0648f235ec9eb248618fc35e9241248e46dc92252478c7e23ea922c651199d490631f9240a487340c58388fb15f127ae5828cbd19b627ac3288cfca483337491fc48524691af635e8cbea47b469457d523982d60d9a91bc54d242d48d68f391cf2467144c27752318d02127a916d17b23f548ae3c285f8934b0bf44d252258bb619aa911cadd1ba22b52908d211197948862ed921da2762bfa90dc6411ee1486626e918ca42f191c2c752118bb632da4f5c9eb025632f2907ca9d06e229d2631c5d70bbe318a904c14520ad481e20f84dca407175c2ef8cb8a403175c2ef8b00a3ff0c0430245938b261e728fdc4851bb147ce1b88b70a3e311dc8e8c3010c0d47362428bb923a212628d4d1a919d146de09589e0a353142c66e4e85890a45948e68dd89a9705ec33349438906250a4bbd1cf0e9d05ee30f8366827b05ec09e420f9a9612820bdc08d087202bc6d9817b036213fc2498e850582083c02989769d0b0b5c14b8017027105ee6d98437087205fc0bd80af1d0a46a41604e85811a3a128d4d1a905fe483a8d4c01f01aa0a5a742c20f047225da6d9c18109fe365631983669b2303640fe4d8987c615f20c3d1a5030e3652315c3bb235d04f609e862b09fd35966308c669a4718f435089a78dd620f24bbc29701aa00ba4aac4d90a69250e0958d64812f18f404b47f1841e159a3f6c4ff0c3a1fae32e86668d7b23ec65846378c7e34ac8d288d119ed0d8e39b86fb0e01061e2eb8afa827b061c09e43058796107a0c3c637060a36cc4bb865d084a09f40b58437030e42241b186668b3327bc0958cc086c7190c31f86bd234a1fc42cc812b06c51af631f89a70b3204ac8db45999b1219a46c843058c6e10dc21c865d04fa02342128667060a42242cc828b030a1af22ccc64300223a144bb8598860b1fac14581850872023429c87ed018a029c182802e8fdb060c0fb47eb8cba199c31b843704fa02342128f850fd600444bb8d232112190c742859980d2186c30b806b0b32190c31f91a90fda25544a1812b0bb63642691c3030e55340e31c863d15bd061e69185390392061c014801d052e483c16e4bc58392037a31bc42504fa19743338bc50c8618dc0b5870723392f1621b84390cba09f40468425030a0a2c3338bc50d7b1fac01780a70a72118c07c86bc978b190c32088351076211441485430b8612e468149a987a2118a182c30508c61af602b82c0827b04f432e86bd1a3e109413e816b135247c431f8d1b178947c631f91a51a362f0a7d1c63d02564792383c6610d3e1c1c36d8fa2a3d3001c41151e58dea0cda8e0c23b0ad925168d2869f128a32ca8d9c4c7099231a28d4d1a50d3e251449b51a7877638524d2c23b05811fc668d89a48fdb) (q (ReplayFast.packedGroup 6 0xc4c8b44805877a1ffe095863d24611fce31e85c70b924a1452047a78c7a17142e492a314c9026610985c90b8e1d8c93485c5084a02643d387f30ffe4a9c402863d084a48342e988078612181a402c5c706e22a7a3ffcac91302026c3ff880522762bf2402c63d0d3e1ecc369879f089e0ec41db8ab91a66106a3ffc371154d1fce3ff92a70fe51ffe31e85c70b8a4a1a3f9c63d0b8a4a8c57b47a78132084c2e385c5084a29dc9538a7e8133084c2e485c70ec6084c2e4842506b217142e3896313fa02644fa477f8a1a19aa3b1c7f322c51b7656592a715ed10e629c8ce2860b0c4c33c42cf86161822109c68704250ace95589908427084c18286dd17a210949338969138e25ec4e18227110d084e1678305011a2f4436e9281042610e47b9870f032218241598d7908c51c3e2b6856707a2354a17dc63f0cc21bec7208611062236bc6be42cf860a1b7421b8bd10cbe0b3c3c88535096614e404684250e1e1d8c3bf87a7044e4b7c47b82fb17fd1e9e29c88f105f62fea3bfc539100a0bec51147638a7220a417d8aa08e1f075c3ff870f0f4e32fa387c1d70efe1e9c65a82270a8635c43ac87630d921c3c2de85d3236a18123bfc77f14991ffe56d877f15ad0b3e32f8791059d0b9e5269285149d0b3e2128bd10dba0c1417387ff0c7e10dc0468425059e25cc40388ef197d201e212927b0c7e198434f86e70d9e201a94dc4bf194925ce4b9906717fd25ce31f8437011a10941bc88ef996a23fc94e8c02900f18fc4038227241a38542e983b12536181a403d06717f50b3e5268a51059e288a3ffc42517a21b7418282e7086e02344148adb15ae2a84681929c85cf0b9c97045af8ffe0cda173d2e305ce49ec65f42e78c7e4b8c97484b30322201c34f86cf05ce32d411392451c2a0ec4205897318890b9e31f87b30f3e193c17384bf06eb32942d58c3a85cf18fc3d9879f0c9e1a7c36d918123ce45b4330870f0bea0ff40ed838906e60dd417282e70c0e174c906866b11de32942d7850f0e2f1c5c92b52e994aa12fc52552e7a36a181a971d2e306f232fa971c63f0d421c2c1bc8cb5195a48340ef86690a594b8656d8ad715aa2b7c68181df241a12fc33481c4a5b7131c93a52c38c024b0c30452d983ca1a5a93ac6a10e1647f6286852a8427197c1e582130aca06046ef436386c6243241ac63d24e90c16343883484270f2c231856523fa18c4182806b042535e61e88d7892e7118c8fe84228427190c1e584630aca15b43178623009e084a41ac8350dba2f4432f8d2d24ce4b6496d8973044e4b7c3c889eca5bf1094443c543110d1dfe2a1877e9c6718f471952dd8626265a94ecf710c3a483427f85d3253925ce32f879112e54b6e32f879113114b66933921b13c94a6e23182e5011e0aa293fc2270c7a198437d8129066d45be0f28388a0cf0c243954887910e35c27c2c31320ce45923d3d1650f4e1c3c94d83888eff075c30086090ba60b943bf4d718a8638541d884630c02182404785d305ca16f46b882a8910f1d64364928d0b7920d636e8bd1106a45bc095863d12863e1493f82272436221c5c352d5844e3e8a93fc65f0f2229b27c2c65f24fd0bee7b88f8505f5269e4d386f885f7187c0f682fb01be4b5c302516f8dba20d431e842525aa45bc095863d084a1ecc34f830d23aa1b6c3808b7d23023b045bb523f8f660c343cf91d5247d4b5636e8943106b10dc0468835107627ac5558f710c3a13fc0c182fb0e5520d696a8834a5af0b7c1b252d58c7a4b4e212916ea53b060c17d8604906b109494e863d086e023441a8aa71ee2187430f84ff03061a7c17d86db0c06174c6d785c0a53b4a7496652d1828a4b3e39b86ad02c54b361b88a7e88670c2c21952cb8a6a12cc3d652c78b3a34da962c4d923951dfe3bf85bca57f0ec431f91d90f3a0de495f864f0816310295fc3790966106a167c2cf24194af61b88b5698e318e435086e50cc21bec3738c710136113c95e8227256e483295ec3b10c7247643ce83790c9e12cc205841b187931c663882271c820c4c5a252bb86e2283295bc2a90ba60b9430352b39566181c0cb8267083d279e11383bd256627b431e86a10f661bac38d85610c1e150424c89e7256b12cc32a52b38c7a1a843d986eb0e36158430784b909314ac611392ab86263902954c62723d94a9e1de863d0d421ecc8d286e50e36113c14f91089f2f0eb47cb52798c7a290c93c8a66a54b089c8f252a38d3e1b6c8c052a184424212644cc8f1d82322294ec63d22dd4a6625c849a990318f433086fb1ad23202947c227066d32060958eb3066e089c6404d699ad20de291fc64f066e0ccc2ad928ea303151c2ef85bca2df4a3490640998c7a02648d246dda53248fa167c5d31b2502661de863d0d421ecc90686e50e360b3c22791090136026410286dd1be91fce8b79181228206043f94db99b72198294dc2e50c11221e1898886a5332f44941843f005a0b7616e82908e8718f43a1516f805200ac8b7474394022be456683bd01361d0a7e1c3131f854a563ff8334a52713343d652918d421bd419986eb251f184c24f528d8ba61802945c6eb09414a1e5648acb250b177c9064ec18caa12cc7604557875e155a941c4770c013f0e1108e408eff0bcc3bf4f639f863f640ca8f62a503124c0c284fea4ff1e4467a527d8b3a) (ReplayFast.packedGroup 6 0x470c1b2816b0c4e27f44ff853903ae18fc350870914ce18fc8ec870d25cd299e6928bf693ff478c8e59183240d27f65698ad90a2625ba4f3c30d255525c65698ad512e22b6212ac25520ce095404c89e1888211dc40342558132084c12a49718a1625ba1bac4bf194d0bee2e286370885095604c813b12e2095417d8c0306ea18fc8d584250882110c23b83a1250a2ff45f485430c7e1a7c3678607032e3ae4133841f17b50bee04c813b12e2095417d83758c7e171c96942fb884a110423b82fa84ab095409d89711ad232d212ac13b12e202644f0863f084a0dd4651825519590dd64fe84252356279c31f920d0f66174c3cf91d306f2193c25983750c0e065c133842093fb25cc64c49e78c7e4b1c4b98ca693c304ec4b88cb5194a25ce25f837885f7180417d85c9044e4aea4b8c13b24a504f62e4813c92df460490589668ec31d847b248ef87763db43b0cf590ec11e9e2e386008dbb02644b942138b8a084a2c9c5c70f210ace1de91cc82f718f48ec413b813246ac0bd85c90b8a171c220844301b611dc016802b00320ebc1d0824b13c204ec4aa92170272052415986dd0b260cbc3d3822714b604a428990008f4f42ec85b84ab2065164e6678c8b19da316c1db85928dbb2b9c57c8aff157a0cbc2c9c51307c64482159c09902f604ec2c985c7088600640158441075e11dc8d592170b92037401682910b8a092c06d9191084a04e415981b102d623bc31e86a123ce1c243648bb923023332328d1991ec9164e2e38441088646ac1d78477242e172406e802d052210942e385c90b8a1b7209dc17b0132171c4f085c9088600b400c85c5049600ac8c891ab084a19444f38535096627f42c9813b252e25bc3d389708b2718f42c98139036205ac6d649fd86f233d24f3c63d25962c1a328c651013205ec2e491910b8a171c22080dd088600b41488019049600ac06d91ab084a279c477c2b3027206c40b588ef025225ba477c63d1b5a23ba4f3c651013205ec2e491910b8a171c4f084410a6a12cc06e8443005a0a4400c802b01b618f421286a10e120acc09c81b102d62ee41bc8cd28ca3109404c817b0b92171c220844301ba00b414889e12322171406d86510a860064015863d0566279c242813903620d940b58311238e2ee2328cafd15c629fc1b88aa711b23dd432849e1813205ec2e38443088211dc2e480dd005a0a4400c802b01b6032c8c88807056607f409c81b28dbb18f44fe89e10dba27fa51dd17906262d22477c8ef147526f6313858e82f7486c0bd432f877a0eec61a417b865e02644de817a8b27296c5738ccf19ba089c29a84b30252164a197c32f0132109453384850c7a48d25e8d28d0cd5299e31e8cdd1d5e331a532c3bd1c652786242863d0a8e46043bc89e10e410cbe90d89bd065e02640bdc539250633fc5cc80191ee23e740bd432f8132084c1974a4f8f8a259a526d2a315dd27f69518ae492cf177c3354965876e1d8e2638495890a38ca197c9bd013210944fe832f090a18f4499876312cd0cbe212863d065e297c4b382270f660c349558b6a865f18f4526854312ca1ecc1bc84950e361c8424b832f1c2929364e38cc293fb27f431e8a4d245a2bd2526c4850c7a3a1457687638a8635f48f3917904fa473c188876293fb18f45708eaf15d5279e5718ac5254e27e24f0c31106c9271e2648378937b026409e8973a3e211024b7c63d044e1ecc7ef8fe3061a475419a8613094a126a4b6c29106c925a652f91fb14c5259e31e8ce5245a334a4b2c63d247d250e25984208fe7185c30d858e8ec7345c1b5474386220daa173c6270c62163a159c18906d1084e31b928319fd026604c82130b8e17142e487630e860acc63989c714a2026c65882270c7e1a7c35082ed0d7e0a9c13e915f02d64a5c0cf42b38e86084c2e485c70ec6026417385c5138617244b482270c7e1ecc18682b285cf1fcc3a1863f042617242e3876301321714212894305ce089c4b282270b8e2d144b1c3130c7e1e02173c63f0b8e49a42e285c9084a29548d2920d05ce09f42e992170c620d924a1c63f0f660c344a18b568fe71d0c04c82130b8e17144b187f292cb026c34f920d05da4ada4b1d269084a31c23f9c5c90b8a171c3f9863f084a48342e992bb100e288a3f9d269084a31c45264743842617242e38763013227dc561897b0136171456b863b15b6171c5619269084a1a7c90686d30ba6177c2278ad907620ee4959443984fa2eea04cc2130b8e17142e484250ec6026421c89e1130a25c44f389bc8873171c2e285c90c7a10e43a1812b254a1e9e0959278887318f46458af914ce026c09586a10d7e1bac0d081d7121a10e204cc4250f4e1fcc953809891ef238c2504099842617142e485c70ec623dc04c863d0f660c344cb894386263dd419948f78fe61e9c04d863d084a1a7c369844c8fe71e9c04c82130b92171c3b187f30b8a171c93f89ba8fe702643d382130b8e171496a812b0c7a109434f86a10f661b6c375830d2302320464447a78f4e1fcc21288ee91e34a2c3b048ef877a18f434f86d30895221e1de88058c7a4a423f9c2130b92171c3b1809912ce04ac31e87b3061a1c0450547a7842617242e3876301321e9c2e2896d0c7a1ecc18686a10dd604ac4a18ec114d11e9e31e85c9084a1e9c2a187f3100a25bc8c0877912ca)))) (q (q (ReplayFast.packedGroup 6 0xd9c8e9832706522e6a01dcfe3007603fc6518ccb096a03fc66e8ca316d6120c189863f0f660c3471987e50762025466c41218e2e16c207fc12d024212d407f413b84b2165207fc12d024204ec242863f0f660c34350870903220d64643892b124e298c5ba92ab0626089411180ff191504ee25a8ce8824304b431f86a1092a0ec48f386c922da1c24227813b255a395c090413b990e10a48bb813b1f5633aa227c6a10e1633a4285852a825b18fc3508709195a32fc72b8c76807700ec4b9863f1a56326201dcfe3007624cc096444b84fa1d0a1e1c5c52109070628984f082df17142b6412d92e618fc1fe81910ab20d6447588e7149632a463784290d421ecc3728709061a2d5418983331c82089411180ff0c1e12342478d7d0cda0a7c38a83c3089d03fe8be872122e207042a480ff02dd00ee7f1803b1d22112c5688ac115be2bac5838485085204b2243c485076e04b47bc842906b64bc46ab444b80763a4468187ac863b142c3f88dd880773f8c01d412d876e126422586d30e6502562a6929680770c7401d863f138e1a8433091e70dca1bac38586fb0d92152c6278b6b19ba245448c8a5f18fe131c1db83131c661284228852b0896183c2438489025a025423485111c82088c14f86730b7e178c92b454b8c7e479c8b686a10e124ab4090896523f631a2090c63f192a2d442e1850b062608042db866a80770c740c8863f06b21a8437286eb0e1231445ba8c8718ae24ac493930d199633a49918313076e45f48bc8429089e4c2c0e0854b0a9200ec090816f82de1ad433b4c518c7e479c36486610df61a843848379099a49049838c33188e10a48bb8313254631547208c510b8a4a8218ec63f26524c5461c831d19454c5631f9315197e4a0c63b53158c7e4c52994c63f18de32b461d8c99195210a43d686a11a6e1b94205844aa3f710a48fd5327a4724ab2992c3b709294c8e643930d199645c46745321835a06c407880b4a63f12148b8531d8bae17e298dc017005a0f5298cc04b04e9182e214860aa62f2f741db8beaa62b1eb42698c2f18724a0c62052ad890a4ab2989c2410ad94c462b292fd8aa2153c95f4fc798f60edc6254e138792384a108cddf0b9615942b383c904224afa709cfc725fa159a4d4ce130c9d02ae2e580ab135132f65ba84c7168532de65b8cbca6134c245fc530f86ce0da4969832725d14c36665848519594c2e24f8cac9d233a445608af5098e2b7a748d30b1d22134c559530b956e133456a530989a62f6a983cb55099a2ce2982c0cd22d14c0e2418e32a5a7022400d92d2851b007c10f828d01bd4c062868fb6843b0874974d2e9257d4bfe0448366a5fb08c495f52fba0a23cc40a88ff893c7278c22d52f98c724a0a933c50924ce14ac21487530e3e4bd297bd2af0a121fc297aca8325e2122c8dd52f38a8e17542df49778a5625dc27952f18a122b9a977c4750a49163e2ca858f04b617ba85dc42921754bb65678ae925062c12975c4c51c614ba606a8290a5cf0e3c1358390a5c72b84563917115e14b86032806b083d453628585df0852453296fc0b503654b4e1b3836901164aca965c08901160da2963c0c3019a07f41bb52bfa56600bc0be8366a56f0c4c64552b3864e0ca401752a5835a06c407881fca53b14248be52979fbe4aaa948c2d7052119f61b2867d0c694a365b08b4923ce473c8b84e7f8c8639fa945c5d70e954a1e31f91eea50b0e8421f52838852170a93dc4291ba149e613091e2a4cf14243f89160a47f135496c523583ca14ba6f8c5470bbe37c2919c5d70a1a1eea918c65f1cfd1eee3dd866aa45b48e42785207862239028f8c5c50f2147ae8f3916d216d45de2eb842922ee16f413e860f06d205ac8b851e197da0dc45a451d39bbe1592468c4291b5e2342707ce0f0c9d1a1e2e28686a38f0dc45b051978b2a16448c8c47b234145a606c91c29a9b175c3bf45c3a3ce473c34f86db1a9a37640b5860f0b86448613e8368a177122c2898da309dd42de289866a89eb05ac27a4ea1891648ca153c63f0f661a7c18682ed066a0a9c0478ea0a0670c4c19983892003046c0eb81ac8f5f134c2d687ae9fc7190c2e58f70999b33340d04fdf844215a27cec4b523f93d6625a91e09d83176c75cc2e90bf936b62a685689af314349124cb7993e34c465b4d718a1a47aa6b4c2a1066d354e3a3871f237534ce1d084429a63142c9124cf3a3ce176c8b6877e98cf1c7c3a34c5b98ce169c2d68c5a98cf33cc2d58c6690b3193c8ba879d0c22216268ec5cb0ac9345e113896316e133b61138db899cf17247b84ccd8c7e3472658c5f30c0d322e31f91968ca318ec3284c8994be4ac45b54c8196d60dc46074c7396ea31c61138962986b167471849bd937a0d9a533c4b3184927f60b5836893c3171c7b8480b8816101488e419f8626048c405819e8dbb154411885668467154411985668ac317740cb42558b5e385209ec6391a621eca09dd18119cd026604c82130dba171c90d813b04aa32c409e8adb197e02645288227235618fc3d9830d0e36390430892bf0ac104f609e86dd8132110c36e86378b8a18da36ec13b04aa1b745288adb1962089c4b18b5a84ab27842e3921b04a9278604c89e113f927fe2e2860093fb026422080dd04aa110c1d784772356485c1d0802d0276023421291f10522) (ReplayFast.packedGroup 6 0x84210ec5cb043a20da0cec19d02420c745638c6f18f20c8431e848506ce479c0b58513239e13c218ec19d149e0c746368c2f17d2142c25e851d09ba079475a81c4863b067431e831d25b630c218ec19d149e048418e8a9f06e229da18eca4f033a0c74190836702d61fc2475c1e503891fc626385318a161fc4956431d8c7a2f6428591d9096a252a0cec51d09ba067418e8ca9193230ec289848b09863ad48be431d863a311c246c3b71bad0c7631e8485063a0edc25b8e32863b23ac629419d82420c74190836702d6197c0ce848d0a6212f497b4531988210a46e891f118851236090831d06420d9c0b5819d084f18f4246419d8242293c18e8321084e2fdc64f8c3903ca135429887510eee37c40ce8c9c884f293c7098426890f04c41248342884f18f45ee84cb25b10c7618e8ab715e22b5457083b7085218f424a92b514990c765658447084e2b6c214848912e2183495a831c884f121c2138abc95972b4c55a863d25b5293e0908fe31afa293c55b8ac715aa2b841db84b715e210a48e6816b0e2d293e72b8ab1158a2b0c566850b098e293c9458ace949f142c5668ac30e2e2d340b58acb149e4ab272bce571d22121c56d842924462d344b84487898e121a748cabd0a1610a46e8896f157e2d3455d4e5795a62ad4709c3b71bbf131c28691df235d35f61a89218884f10a431e85c282430cb47f18121030236cc2138366990b005c0148138884f060431983290a0611d4111c43f003204e49904121865a088c0908427190a1c5c31f91e7239e05ac69c92af193d34e631f8d31a3b21d447ce4cd9a39e4ab2642c32d04460484213863f23ce1ecc8b691cf23aa1c5c0b5883d255e14348f689670c8e32725e8c50d17a131461aa8d46969b17143238fab149742146be91e291cf4a0c65048ad83023652369d32100a206c2288c48b0a1246ea287cd2317ed135e91f8c3888a331b44938b468243135c09081811b66377c28382d904220d9c31983290a0611d421f801907421b4c9904121884e135c4738e13169a15bc3238a4b02410bae1db8e32824318fc8f386c923b21efc3c2864b0ab2314465b8c850bae34e422883fd19b2289459288ad1ada144428785f90bfa0dfc175812088a3175c8f386c923b21e1466c8a2517ba2fac98b84c708a238cc2fe860f053a16fa66cc3711d72283a642cb6906e23032628c63f0d421c248ec87bf18a2170c285816b085232146b68c74969b239c2138cd90c7e479c36491d90f7e2d3470c85df0a8e16fc13e836902d634c270ccb6506e230225a6c5c30a1610a44b38bf106e22d3266cc8e7084e02ac66c816b0112278c70c83c90b96395c31892b30ace218411089629caf172c055821d06c9386631f91d90d421efc384850b255a259c5ac837117f9278e05585cb13c64c42709c4d70cbe47c26bec0570a9a0f541cf82610b2934c631f86a10e1247643df8c51196e34c418983711c323022698cb650a1a259a695c62723c532de92d8bf698a3170c956842917d2271e1b88b4491cf109c26b88e7138e18fc35087090cc21bec8ec870d0c8e4954628816b190a336c6058a5b1a562d9a642c63f0f664754242850b239612cc24d90010389292e26b86470a9a172c05585651d8e384a0cec6470339271e473863f23b21984350870d0f0a1efc37d8709196e32144e38a4b02d6336c6058a5b1a570ba48194a4b8a16292a66cc5cb23a60f249874c85a55a336c66a8c0b1d82296a62ac50d05b1239e31f86a111ce1c240b58c51a4aa4ab4611cc0b16ff0dc45b34a4f8e12293a525ca4b06e2308c3354a4b970a48945bf49c796ce2e146988b7e92e70f3c2b44965825220d2493c3130e8524565aa928d090a2d82369ce030ad1109e26b86d3084e1c5e95483668da71b4c213863f0f06239c8ec86a123ce1efc38486c90e2e36cc2838d6d182e1f1e1b88b728e2f239c3e3891523c245dc38b491591ce18fc6648c85090a23ae289917c8f8f31bc655917719310bce17987c691cf377c31f85c506ce159c18882210f011e0e8f98c1487a3176c2fd42118b96474c1e88ec704211d0e0948c8a884f06040b5863f0da61a8438487431a4632642138c6e8e8718fc35087091952331c24281c08e2f471c60247159be20ba438a854d123e4bf238ac5cb08be159c047822105511b4e26b865f0b961e4231bc9510f05135e7f1803b0446340c26b8adf0da62bd226bc2231a06135c31b46e58196149231bc22315aa340c69542239fc600ec31b8db30a0e088c372863f0e2a12d49434715997e19b466046e58c7e33a43368cea844700ec6d985071fc618dc11181811d6618fc37291d90f7e35b48b383788dcb18fc5ad83130dca14ba111c933007618fc7f18637195232ac1118db28da712d436946e5a002322a369d1d90ea2060434b852b03ae141c0d7915f2282140231bc1811b660d9c31985030c6e152e23a843e8447175c28387ba807700ec681822315d634ac56942238076088c56f8fe315a22bd46818485253a2c1a112c3b10929088e7f1803b1a06088c11284890992152c318850b092a0ec482192ed0cdb175c3dd454b9fc600ec68184890a931a843849326891f05ac246d17b255912269418ac2844b3abc56d42239a562b52096caf110622b1c41986a123ce1c2436492e322ee05ac04a8af281ff04a475440958b8a)) (q (ReplayFast.packedGroup 6 0x2cbc09083210cfa2b2c1908211247219b233ec48b063a19f2597c21102422fac592850d09822fdc24183bd1f9e46ea4fec9fd255d2b2e26584389563142c31e87ba949f142c6b643cd884a0ba431d86610dce0aa4047869f0d9e38541d8845c85e747643868ef48243197c2c9803b1562048460f837116f50486558803b04220f340b5850d149e0bcc56581210c1a13c438487c506e219ac2eb8b7885e7143452b8ccf05d207942eb82f30cd5293e2868a4f180d2b3e04783b1084a1172565c50d15964abc38487c506e219ac2eb8a129597143452d81e50982175c812852c956318ec1e6816b04222ac455bc50d24692ac632f85931562143431d91d90f7e293c6b68c0a95631434606848b255e1d1c38f91bb165d293e24592af0e8e1c2438f87c50cd6175c526d1bb165927ee2eb8970854f089c15349e38c7647621e6c03b04220d9c1908329079a4b1c1938369238619d416b80c901b207f40d7918f1c0209d24bbd16925490f369639169079925c62a185be929706046aa8503260a4bba498c355071d226e113889a924718f48f74917877616a42428760920b1a7c2a18e688cdb19b45fb48f78de61aa2475c18106cd0f3622792a503fa04e40d480cb00320f3467f845c91cf319c25748e3896a4c0a468cbb91efa16f23c0c2270f01233e2cf89308fe32cfc51a8ced15791f6e4938b248f5f0eec558443988520ef47bc91cd0e6605ac36d843906d51e7e5718ac50f070ef49814763844e14c238bc6ef0d411c560a28b568cdb2c8c245866c8cfb2c84336c5091aa64aba31bd1cf0eb114c631e91992211135e16f82908937046c259849a897b0edc893448f8252238a227c1ad035e013409c4427825223da17dc65f0cf900ee01d82119b660604982852501a203748e1412d830219ba090c2e923b21c348b741138226052a055cfb90a550256633916080773f8c09681210c9600ec19080ab042202541b388e9119e2414491816b263e1d1c7798bca842304b4090864b00760c8410891c723f23012108c12d024208446968ca8842304b4090864b00760c8431c821118de234465542119a5a0482096cfe30242192c01d812d0642084464f84c9089e47e46054211864218e4285842723f248d45ff412d8242192c01d8321090e4bfc055812d012a007c01092e9106d04b6090864b007604b417d8210889f18e496c42fb864218e42eb8eb31492123c8fc8bf684233acc650412d8242192c01d84270a1618e433688e718e90486090812d04222bc46748cc706421e0c1a88b710a3a0d9c2898145021e414a108cfe3025a084465f863d19ba12d422742118422327c31e8d308423048425e8acd15b6132c933412d824204b41088ae1097a332a108c12d0156084401d8a5f1946245c17d809519bd0bee31e83210bae123c8fc8c0e8423048425e8ad30c7a084457485c523b208963df8bd08423175c0cec50d09961d2a096cfe3033a02ac096803b190e24a404a8321195a18f44688cea825b02ac09084bd15aa18f4242812c833b3f8c108819d00760c848fc419d84220484244850d044a14740ce8ac314f20bec38b8429028a043c83444898642084e1a8834106ce068c1c742119fc602ac109803b042231dc47f84291ba202546604211842600ec28580ab0c7a12141088489012a45f446f42118c7a084c2858dd1085212d41084489890a18f48be8c968427142c09084bd044a2b0c0ce84890852084c28e8e9e844b18f426b86270c6214c497691cb208612cc11245318a1619b226bc63d0a9112f619084d6812b0c8497f848725fa171404a9043097a159a26bc3531a4d12f60be92b8830f08fc2b440ab815600ec19091f91fc6061a213c4c917961d1c956831d82d619ba10ec3b108b5061e055803b0642061c10e8cad1952326463786390852479c8e7836702d6349210ec18701560c7410e8ce91906314c9209324863b18f4623929319950876055803b0642061c10e863d06ce05ac18e9293190d0c7621483b71fda473210ec63d1866479c1b391cf02d64c7a108c8eb17e9061e055803b06420d9c0b58187043a08442858c41197e18e426991ee843b328c5fb863909ad0846108821d0fb631da10ec50b08523fb44bb4211985e4be46224187815600ec190836702d608442e2821d2366061c6258fc71bbd061e242818719b21cb20c3c321090e4bfc24c83b10aca061c97e421d843a02ac31e831d098e109c3d68c7e884f02ac10e8e13063b18f47578c4e843b02ac01d832106ce08440b585c50a164ab43a387090e8a1e7c3e2875112ce0874263852a843b08746c58c36843b142c214821d0a9a36fc25a851d09b6452a10ece8518c9084631e832106ce05ac108821d19ba312c3d78cda843b46cc298421186420d9c0b584270c7a084410e8c7f0f5e31f210ec63d06420d9c0b584271c2608465188bdd097a31320cecac315a62b6c21492228157048432f8a4f033a02ac2e591f11d8e278c1e4821d063a2bc45528ad513f620c45708af30c7a084495991e70cc205ac8e786c90dce2ee42128714863b293c0ce80ab0b96197c8f88ec713c60f2410e8121063a27dc56d8add15a62a842eb82e90a1618dc2fe431d949e067405585cb0cbe47c476389e3079208741d881210c7a0c7457389f915d22a8c25ec5d7091f0ba472e431d8ec618f40908823091e) (q (ReplayFast.packedGroup 6 0x33d431e80a30c660c4430f863123b21efc0e28cd3090a170c6f38ab0838b33d40c08d550a06141c4b38d6d0cd633c467b85d313c249a44de40a3813e048401d8ce5196a18f467a88eb19a6170c1008ab0813f048404f8a63043a31cc57a409f843a04844b7863b013e280c5368543014618cc30f8a151296297c2428a4d0e8e1f044b48a4f085229bc4f08a46814704840518a5f06ce05ac95680ff8e8e475407f40a38302252c24081c4813f25bc10e809f0c3e0c44319863b0f02048431d8b070a86252c57584850a161c843a387c109de293c2148b0913c22b4204fc96f043a048431d88eb013e152466e409f824206441ac860d070636bc113863b0d3e1b3c70a83bf076a479c36491cf0cc21bec3738543234a16fc49c82a30bc2039c04f869301461c44217850b255a14bc1be83368c1b04841b3816b0c1918de31d8485249d0e0e31d92830a62089c575421d864219144b78121043a33a43fd812d261a3424110836702d60e0c67589e1190e4c8c31b910887070c841b3816b024204b46658ce90a8624a497f85d70706234462b842508520d3c117823d190e0d0495f81a7078a11723fdc121043a30641b88b748e37171c231421d92de087419087fb06ce05ac956874723aa3aa408d871a8ff704844b7821d025a0c845b5871b02362434396850d090623f238dc34f06810876090896f025a18ec10e8b870ff62daa10ec21d06e230aa10ec12d064219bc41b816b04fa0dc42a18c0f0a164ab450887470e9230b438d91d50db62eec212842917ea171c50983430442087470a4a1382363aa2508c5d71ada482c2df496f824232b43e38cbf0a8618ec096896f194513c627889fd8e12342a4bbc63b23b2479c92287850d9217ec14d89708c1b2bac3068a86922b120c473c5430c7610c23f2c30b0c0d1f1e31d8a5515be089c6dc8b5e8f5b1e0c63f46598c761eb2306c509090a132c10944898ba2199a109c14504250c7637791ba8427239c2784211a4923852090c213024200ec65282110c7a084c090803b063a2db46718cc3090a122457683130fca44ec670448989120c76090803b04262db4109812100760dc4608421382420c7453082131a2e2bc2109c321042618320e0c16b09160702306c31d0242305409091f28bc710a446845b7899e12521e6c63b079a483224dc3530682126c32c43838b520eec2678760863b0844090831d0c1a1f1c2a1863b0916144c8be8a3b158d0c760908211063a183432f85930f8e0d640c883850a8618ec8f391cf22da122c28991790b6e19ac27883190626178c1c147c78a862b845b083130c7645e42418c988c1b122418e443986b63a3218ec121063a08442a1863b0f8e25dc090863b04220c7430685430f8e491c113843923ce258c8e78b490dc710a4750460d82420c74108865f0b26150c31d860d12ee150c4fe82e9238e175c9238227216e150c3df875b0dc61ddc70a82a9159e16f2306cc05154a305c593848b0a2618323e3cc05154a497c593443995c231c45b0431d8242084419087c7087218ec18e8371122910e621c8bf892ef0dc450847c78242084419092ff0cbe164c4bb883704fa18ec34f86db12e2175c3e34977980a2fe460b84850a26175c33587bf06b61d1474684f1023605ac4bb4439897610e24fec63b16e6332457982270626122c3b7c76f25551f1623c81968f170c4c3b74439980a10e45f6467d828a130c1f1905e8b6f35b4579438188ae3a22153c31302520cca0e2cb4d22f1048601d865f024219f4108850d0f1618fc0e28ccf16f2122c15341c58cbe00ec090867d04221e2c3208f710c7e14348ec87b30b6e0f7437e87bf061a295c5b189670cd60c4c1bf8381098205142f081c51c820d340f1907a8b6f170c8ec87bf0cd608062db82008f1714343c58ae2854f476439d91ba824304843e282110c761ecc1868a5d14b6142c31d91e7239e476439d848b255e45844fe816b040209f430882a72376284a52ec63b0a8625bc31d87b3061a47643df850d1ada19b452e92b116d1296e5b392b114b5279e11389e6949b0c4c39047c58c76048433e82110a1a476439d87c50c7647643df8a4d12ce44ec5724a4d8c761fea4b7c2010b851f1697a8ae68c1b0c4c306478b95f229fc24591bb0e761bbc3a287c51bb235b42148afb0b262b2233ec489024119b61aa87968c1b38ec6b6444380a61e2a1d6c4b524d50486108803b024219b428e8a4d15960eb428684430c1a18fc57c842924f63a7c04c8afa8c1b4a0c1b88b7888870dc45a543ad80760844090866d0a3a293456583210a1a2dc455b860d075a19f48dd8b78875b190432f842912de3a7c22183ad075e18d41b8864716ed2ade01d8211024219b428e8a4d156e2b2a5b8c48b0cfa46ec5a54acb8a1a079426081c50a5a18343a9871f23762d8a526cc1d17de301c214850d25063a7c4b78441230e110c23b83af242e306a336c1210cda29345658b708403479c8e792af248608025b8c63b16e22f2c9418a26979718ec941866123ce2aac37d91cf044e4abc0b5920706cd2dc631d8bf30ff7150c24587fb248645e25a6c31106cd293633681210422293431d8aa317d6302c51282270d3e1b3c8848bf6965f10a49534acb8c762ade28492348cdb19b4526c63b156d19b6597850b0cda122c526867d8e761d1418e92ae8cdb) (ReplayFast.packedGroup 6 0x27c259863707011a6e31d8d368cb311e421045e189761bba278c4bb19810e0604f84b300760e042e389e10a7a14d430f88eb06ce069422f8b99086a464a1c0c381098a027a1c0c09f0d361784259803b0a6a141c3e083810a4e196406880dd0916470c0b584f08703197c0c083670c660c4430f852f065e0e0433345e18bc2027c34d871114a218ec3ac84b714691c462a1863b0e2212ec4fb8a0d24be2922388c03b11d6189c96284bb0e21178634d809f097617823acc03b258a2554313850706ce23ac0b58e551845178625987af0eb249544758cb70ec62b742f08ab28ec7130c3f84759a4aa00ec962876f12aa189c32381eb06ce23ac0d2852708ea11741b283b104fa494c1138e150eb21b2490189708e23130c51746e789761b9a377c4c318811b9e2618c448d37027c259803b0a7a0c8401d81eb08620d9c1a181810d36037429385348d37344c41b46718976295232cc4bb194513be24584290a26048463384ee8c6f472401d460d8e7604822a9c59d0b4e2c022a4c22710b114be0c085028863068c1b342a3873e0fda108c59f19f5071694883648243144c090409f8cb2027a090c48b2371027e04f812104220712111c3bd0e21084630f89e1064218ec11187c70a5e0a8c2a18549090a08442188a148a93297c3b18c7e854729b464a8cdd170e0ef42a44211890a150c1138211077a0a8c5a841c5813e04840e2452f95a22c1c5018b2f15d507161908311007607142978d23007607cc1908cbf0c1a328c24585130aa5183619083290a630604227452f8c762b7c5838a870a86120c34d86ef11b2141c8dc41c586420c4419783bf0a5e07142a191b6838b18ec92e81c48a5f0c841948633007606046aa8357089e14cc88543bf96be0dc4601432f955e0dc454341c589061832090c3bf0076197c3c885d10ce218dc01d86270cbe1e441df85d1258a0c441118531038a0484197848f1ef107161df803b0cbe1e442e886370a62088c31392c5064214bc0e245318a6205ac1908329079a1dd2298c03b0c4e4b1411185310dcd1ebe31391ca8c6f0efc01d865f0f2217443388321077e18dc566878315b518de01d83bf0c4e4b141118321062218ec2a18637038a12147ae83bd0f5d1dd68e182f90c0e0b7c1b4422386420ca4319803b030235542818519044518de1909252879b004c09c8e94877f00ec22b83cd0076189c962925506420efa2a4d2b10f9a3de21dfc483077d0f3601d83cd08af07cc49843cd8c3e00ec4f0832106221dd422b8637079914be2978914879b23bc3fd8549141e0dc41e648ef8ff623ba48ac4850a8618ec24a87b3077629345044549922a2cdc1dd81290a9123be2a1863b15d22ad424192131ccd1dd630f803b13c20c8431383110eea23bc95d8a2291df150c65b9253122e472c26c87f10b5223ba48bc2270a8618ec7618759091619e247ec5d51b111fc62a187f1166923be5ae87f189160a8a3bac03b08af197c3c886270c6606046aa850308ae1dd40d747ad8eb648aa108c2111ef117862d485d712ed0f365128a29122e287a1dfc63b1c660eec3f8409f813e0f341df88eb0bc21eb21dfc63b11d60efc65143cd8076197c3c885d1079a19c60f98c50879b18ec1b38181079a0efc63d8783193d048664f812126050f361b38181079a17840e2c543196e120c31d81c5086229945a343cd86ce06040b583cd0a6318ec24585131ca10f3665b84831c660f341de8b46879b0dc45f583cd0a61027e01d809f11de07cc47586710a721f04293847d0b8e364a3e0c179260919c6475863b0ce20efc66e467191de178433845538a8618ec6608adf0bae19ac2a987c08ce323ac66f85d711d6328c241803b16d6051444683b5876a19aa109c483028a084c257816b0e7606b41ad867091df18ec47583bf190123461a8838e911b141c46c43cd84420f323fdc7fb0bbe175c3cf8cd68ff725543b781cd0a4e11f426c91528f3f191c962478b8a261e062458212813f178404f4761877616a43b045e18c760efa24dc5130916382c33543cd86a60cfa04fc65f0076164c1e681f311d647b4323876f013e312c64f8cdb19aa0eec2d483e30a82176c6d387670af9027e24d809f19ae313424185e0813f027c52c8a310906166c477476f89b214f204fc5d7013e25dc2d483550cb6312224dca491942027c89d8c9c879b197c2c988eb079a191c24d8b7f0c761a7c36d8df11c31126e6068c0b144a027c60443cd8076197c47585930f022dfc01d865f0b2623ac3c0876f09360dc45078b69044e175c1e6449b8c761e2c53d86a109061bac24d478b8076197c2c983710f0330346058a250bae25dc2d491cb09b22f723b7c8eb196d1cbe2838538854718ec1514711877630da373cc9f14922d4c6368c39044e0c4c1dc837c82430ef4090460d8c762dac3c58c888bc30eec2cf87608aa729345af41c58f3e2b4a090c3bb1861027e2cd85d512ed00ee04f81c50076154c09084c519c9170e7be91708aa7027c0e2803b024230946724549844e4a5470a452f862218ec3c043bf8a260efa217c55321010efe24586a10e1248b209dc5550275027e1df84c5013d0efe32c809e876b1cbc257438386b608921bec88d1c290a8e11383130edd0876117823d005d08061b381a306810716680809e81470fbc2ca409f824200ec04f8ce5196a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17d41aa85d123c646344ca86270c4615a41bd838f134607fc1b2857904ed2b9634d89d90c9e24244d88ae513ba16849754ae58b9217144b589d713b616742ef8ae513821e7493e469b8c9e26c434d85c90b8a25ac4eb8ae50f2d1a6e4d8864f12121a6a4e0c75b0eee3b0c4b8822704fe25fc30c89a28d37277489d89df0d36275c2a6856907622c044e0469b93be169c34d89de921326c41108b7f13ae24244ec913b13be2d1c4ee85a722ea150c4ed4b478b920c244b5838d15cb0d3c4ca8c7112fd242648489dd0b920c244b5838d069e0d544bf89df0b3a1522484c5410bb6286c2cd875b22ea1e144ef85fb06aa2b9234ac6950af9202636a87c28c9f26c4327879d0f461bcc3418b4722760d544ec8b4913ae20244ee859b0bb624225a4c35523c62654313862323f2159c7e1897e968f26c44ef917f0c9f2d1c4b58b49101227745cc89df0c9e2de42d389d9210a275a5ccd13b06aa478c4ec86270c4632442b3897f13ae089c2cd90b496932d2440489dc96932d244ec82210bb62de44ef835516fe275c2cd8a1b0eb61e144844b7f844208fc4bf863f1b7226525bcc5a10c9d2d2689d916b13bd2d1e17e8b4913ae2dc45a389de96e30d541c64b478c9e169c5a34b4985fa08ec15d8b2f13be193c2b3854d13b216845a3c60913b92cbe89d83550af209ca2afc5430d9e1b6c597855e9673197472449058c762412580c4b91602459259bc57b0ae64402565c3670c3e0da40458f710b9e470a55bc289007519de1cc80430ced17fe2ff86669253056c0aa8f9e923f08846dc486b90d63e12474c34b218d22be034806504ed219e68088be906322bc0f3886703ce315441848af9a02079a435c22104e9214682988511e650b4e237820305a512b624184ac90cf3154422483183ce143406b80d30a4a2b2c47f801d002204e426f812920291f2e16c850d03cd0f961f283e7243d1cf60a288788d8b04ac64541e7966e079a361c151029e3c320f3c91f09be079a1a3c5db20c5079e48f892900d6019c0f384c520bd079e5a381e7069e22ba0f3c91f168e0d5c48f8929098a01940338b39168e0d1c4fb8011003a04cc0c88ef1205203a400387cb00b60e140dd82d103ce1b14361868d25121c4c03983e7156d0d1e03380d3018a07f40fc8385069e0e2c4188867208e0d1c168873d1f4e04a4474473d8322075c08d81a902c63dbc354873d10d52d1e48f892900ce13148284b3980ce01a448f8929098a137c81c491f80d2019c00e8011123e2cdc4748b3906a620c409c81291f352ce659b806900ce247c81b4b37828a219a48fc867028a219c48f8355115f22bc1b88866923f01ac0339055209a15d448f8371227622ba597c971044209f415d4b019b3a1e72572c2e507192b3e0358069032d2b2e77988ff096a24a2276c20309da43224ccc507133111860578460937b17348e040a181ce0282119c5cd0465233631f88cc8e83197c4de422981c608a2169c57b0e820b4a55bc00303a90e268ec87b30e1a0c346b48388956b18f46e7448f907a0c542474ab1824a3772552c055235a04d2536c5cf0f21299611d908494c3011c03d4a5d827a2e1a52dc25b0b21220e2b286dd173520e61448368898f048c41c430b85b63882165c0d901b617ba010c6430b8a008411f8754804317143218f7110b20084382800706de220a010c5c50042131c4488609061613841654a598112023428144c790b213941ab84c72215262e8ac913f08123d3a445c2f90bce181a42cc5c5101100862e28643004208ec3aacdcb0acd1b9e07780b48d0f07cc6a3400981ce00222b1c15b029e3b9226dc4c50dcd00862e280210ea913260668524804317140108608852707cc0d940218616136c34385c5099209042b1826d04be09ac1ea8dbf004e00841cf829309660b2e29e81eb11150a4e716829309c2444c87e90e11f1e3cc488390c708ce10242ba80e30596003226dcdcd0612132413584c709b6442a264c30905f2171432190850ace18a431886230aa2262c12e804b10b1131e2638371099121661ab82768993132442c4a5781923642527c1c923e9292602a8138849311f42f94235849208d251dc27f1a3528c60d981af025e28c251acf770b7d28c6044802e945f17142b34a0f811a283a514ca2921ba3e2c14f90b0945328a414d82a11f1128a67c1829d215d28161b8836f14091d8e8968669225d05fe0bf876285270b5c1494a138a4a1402508c3210681283e1d0802e93ef27dc7e98edf02aa3e9a4fbc9f71de2056c81449f7829e0544784499988d226624dec02d005219748fa80db2115134e289850d1995132698384d3099125de31f8d0282ef05dc0d681cb023125a6249817f12d225be2a5850292d313f427f843f02fe466a477c48b0906328a264cb35167213245a14235846a24544b447cd8f9a23ba4b4c12f0681259e1b78b0c929714345e449399ef2303a498c5670c62153c2a88343122f04bc017491586460c9401748ef973a0dec59847fb8a1a1fea377c4c50ddd216665e8b5e898f21645f38c03098e306242cd309099a13245ef47c786de1f1a1c3d0eb070e42823fdc51319311fc65c7837b16451f361b8836f16391f1e2898bac8217042c08686348f5f04a47ac4775814a06ba3b1c49309fd1d66539871186f62a22377c4bb180518de28385348703) (ReplayFast.packedGroup 6 0xdac3f7c8c306da22823e8c093128218ec043808b0fa24b2c15c88a1044208dc7a888488fa321f496588a100fa0db446147c98f92319a1afc6272231024e04980d1019e0d7c1a991e30c4e191c2f9860704da0cfa1afc0930026030c03d83fd0bea034406780cd004a1f448f1865b0c8e09742f992c3100e181c96385c9132a09b41af47d180461f444d18e948fa3022c138808704de0ae41aa82690126004c061807b07fa17d406681f706bf3a740098023026603340a4835f0fb21fbc3ea87d1044e13260a28f9886bf021c0448e7113ba28842ba90910b661ac436b4093811a022426486250126140c48d409389920224045862706d6030c043801306be4634138826f01260d4c15c807b12aa022404580cd0c4e0dac32385e9010e008c4ca89a303563a74407889310e60db445b480f918a24ec43b884318e2203a462c087011206ac2cd85db1ec61fba1afc08d0c4a022428280cf004a191c12e86270186004c3298c5306be196c03d435f819e030c0118013004a0d7c76385cf061e09cc1258341258e04d21afc5e906bd13268f191cb23da034406780cd0186021c011801301160224138826f06a609a415c807b099217bc9628419132a268c0d58e9d118a234e4398371116d2316046808708ba022c51f8fe11fde3d7c5228ffe86bf0d7c46288d30b362372462c08d118a24944ab914d122523162cd891d126a49ec485435f929a24844a3890f24f6235a103c35f040e28f42ba89472596231251ec0cf01a217cc067802504ba023478e808b147a3c842b8894698db231443a837b1131231671f80cf004a0974068808b0be6231451e857510e60dec4494a3d9e2e16e479048c5819e009412e808d1dda3c7451e834b10e5132606880cf1fd10d7e1038c651c7e0d7c6368eee86bf03440668c6f06be1494045808d1e52021c766802700261e7c1ec88c51e490d7e0468087004e004c044835f1d923bec264879f07b23bdc462c45d1baa2312637c91b01a20334292808d004e004c04580890f3e0f6428186331baa0dac4424c6d89563d2a462c4491189132606884c898cb31b463247c9a5961f22636c87d14b2319e1b888c298cb21f41b888c318a74b2c5e9807c94b3022c044836901251ff604580891b550b367668f0f05423c8a103cc53040e1ff41668a59123703440668526859b18cc0448ef901163c9c1b582cc8ffb022477c808d12350b361af88a0840f191c8f183530ffa15bc0448ef901163c9c00980251e36081c84886d124c23194789824b05320b32632c08b1e4e081c0448ef9010e3b4414f82cc8ffb033401181491dd6022c793808704ca098479582b91e260a6c0a287fc98a7319462949d78b8e117a48dc50113ae246a632c0d1019e00942f9825d18ab3d142b98f1a98a7033401181491dd60514439470f81163c9c0468f3d1e8a16e44ad9237128d0cae2e5870e863300b4015832a823f0c6408f83329893312456f4c5181ea0122626c64109c12bee33286088aa7154c57b85a115f5312e322885b0252205a624c3bd15a1311e0758e58988337042c84c3b8c22390261cc3010e5530de0f985369867080c16281d4986311541ed4c2f8a8239d2611c6430e99307e3218641182130664e581291311305e08d86451d2a3a72608ccb51982166c65d4bf38c862fcc2d085a7195d2fce3218cb30b3a32e2185c30b0c012fae865834b20a926a62a385d50b4226a25efc35517a52f7620b91a08abf0b942af4bd1821600ba5e5c63b23312f26145836a977708ec2e68566861711f41854bad83a20d9a47ec5a311f92e76321866708b2173471646e7862e0cca022c0450dcd2e6684583a100152dfe2eb85be94cb17345324b798b9615b25b8c109021a13fa5a4c59b1fa92d1e25d8cba95cb2e5c1bd8b2a948b0a7c224820e9487038c03942df85be0a5a520c3b90ab928fe51e90d3226a15ec8a74a3d947a43442b890d4947b15d42b99136944328847ad49dd93ba3d5a516cf611f8206547e94a219f9a06547dd49dd9f6606547e249db9f5205840aa905093b304040b8443d88ea13ec21e49d79e8613ac79e418989ce06224e0c351231900362ba800c92530b4438941d383a6492a2b1c9290ac63b624dccf9502aa3b5a4d8c0f5039607f24d1c0470271265607a81fc88e7492c0a580c7002a01ea1d3c473074e0412420c6fb10810ebe1d7850309fe15a41d0854a92d717146c949098b920aea401c129202d0ed628c8534841f083c4fa83b5148e0de41da84c5148d200602b824a876b0ed4505835510010ed651c91e30c8e2904505918d0966188c10789f509060ed451e84d9145a051409485a30b3e0f8c5228a3f096217142b2873b07623b521dac20f13ea4c04505420f841e291c1e38a3f06a6282c8f1918d0c8e12cc520859f145a196c51e8a390a1a051424183b50bbe290a1e3c353047e34ac19f420f841e29042ce85a1147e29142e2852107622c0451c420f841e28fc2d383c7148920061b88a20878f0f1c5108787869e1e5a1e3c3711415083e4008803047e15342b483c3076229142d68a2d079e0f1c48a8a390686046c268820e875f18bc27f8503075e152a338c4c50ce11a6e2fc87870ab9193e4d8864f12121a6c57289df0cda27741aa89d90bb62dc417282fd12d626544dc85cb13ae276c2cd89c1223d26562238b7105fa)) (q (ReplayFast.packedGroup 6 0x2be40f9898515b60ef424181250d7529162e682fd24c528fe2bc8364947b04ac0cd4a3b87a60f64028845e946328c467d85df19f928c62eb85db19f128be853905702aa3cda516c63b0c7a30f2404c541244a202485547ad8bae1eb47b2469b8bb61a6a185c30b0c11258602a83d88fab25843ea8f68944303e40fe43ab86320eaa50bc1450699284e0ee867b828a19ea502c055235a04e24eec5af1435276e84c903702aa3c622e1c4290b8616f2237c123256d059e02f805d02cd018e031846e93730c1c1c949a5824604a44d6497387962de24b3c05517660f624b0c08f0faa40bc150903c92af0eac8d04953802e00a409a47b981921ee24a6c029005a4c6c19583d8928f04c4097842e92830cf4701493b8f3e191c700927323c60d4c49ac137125b268c08481ae879b0f34092812315b1249607880b6924306bc02681ac91ef09fc979410382060d92059c0f1009a02ca458cd2b06811f46192814a8cf7048c0b188f70e01169632291e3067218d2108c8b121c608442d585a519dd08468718cf70ab2438c108446f8fa211bc33d48258b92209248fcd3f0ad1090e0988242910704c445246dd91061b7469f8b9b262524762e491bc923715a43188342922715344b9490f8b9e0b02121c2431149242e092812912fd240e48181250252261a481c9c902462b72268c4d1137e048c56944d1824a04a44be437589a20dd246ec08d08ea387a46bd04f1fee054479748d38a1a3312464c50d1991231697d88c51f42057c77348c582b2054c76d48c38c7e28ea279c4291b4613ca34dc59b0a821a6a3eec9db0fb9131e18984c691770c940978d9a916f18f472a40fd81fa0d2c27648b198b2371462e8c6a915712ac80748a586420d0a44cc0371085094e1a58252911316142c68634910b0d2c86448818056052a43ece27052d21d623d810490e703e4140485585c2213e23d85ec90874854039483380ca03dc06f41bb83760b1c389482d8aea0752412c5c71c9d100e89384031e912086268929a903b2074594837b172920761b8836f162d203e57287f986e20dbc58c47ef940a285a2f5c5eb04f51f768508f0302b2408a3eccb2706f62e4a3eac7d5053e0a6c7b547d59ece0a7481843dba01211247af4219805a086451783da8fa30e5c6f9457b9d8a3a4c2bd8e348f93015c1ed479980a2190c1d08c308cff19fc2b985751d2d19fe71c85711c5117ce0288c228a47060c33743cd938a04a44c1436193c61d4215ec36f06e22c5204bc523012e037a104c37112cd07e60ee82bc83bf012c03d41ab802e00b41ec40d18a8e3aaa066c1df04f1024e2419298804f0234045808906d618cc2814023847e0f0a00dc0230f3a45ac00d40238cfe006e06680c300460824049892d09be17cc00d81f906ee0f3200dc9030996021c044801b035603440ee87f88037006c04380270046004c01283608be724b448184cb019a006c0618087004e008c0098025118607f40f280d106c304d4518813881a3021c04481ab1fa604943fc407d8ffa01f204bc0d1019a02340448a128127024c0688027012e04120efc237061d025e89d8193259608242f980cd018607f400980230272021c04481ab1d3a025c3cc831510661f540ef8e7106c23eba3ccc81d1a4622222f9c8211156123c4404097819a030c0fe80870112004c011813903563a746458833012e20b22ddc29f053a3f72104c09301a2009c63291a10f3e0412067c63b2419024e04987fd06ee033c1048880819f024c06783778ffa16ea067c7fd019d064e1a9831e819f08244074093812631941038193019e033401181490186004c044813303ee01b41bb815102b6406a1bbc9b91f5d08261b788428327064c067c377040e033401181490f32472c323802700264b4c0118139019e03442f9808d0116082444c887506da22ea3ccc0270026033406181fd25a613643cc83d5050a2214412848f11910a162048ee88327081c06680c303ee3a7400980230266064c3e487d1019a021c0118089145a05640a48e988327004c0118133011a021c04487d903260a140668087004602243ee81491d32051440d47dd8f9210240668087004602243ee88a509b2052445588b11d3212ac7db88548fbb033c043802503b63d540718033073615bc2ba825d1f891f66009802302661f243e8c7dd06e21f623e4c0cd00460d540a48f0a8e1f172c763409381261c3c965854d0f922eec03e47c9909e1f22387c87d01261f443f780d1019e17cc4398c6d0e1d21f604986430186033c43e87d1116e48c418748b781261f4443e87ef0116022403e88b706d521f604985cd0fa21fbc04389a510e6234a3f7c0870116022443e85cd134a2eec13886310c460dac3f7487d84da09c406780c318a60c3c2e285670c62188c97f87efa3c61fbc43e41938326288245bc8730c4e47b44a942cd859a22dc765829b1d9d22de14e829f1e21224e48f85668fa31f4404948778b8a180a439c0cf01a217cc012825d10e63152427c0d1019e48dc42785c50bdd21ce2ba8a3c909f1534323859524f242123e8c7d106de1f44965884386e2213a3e8d2cb0fa222043e8880f86f62152403c2690b291f46043808b25963d4c03e47c998ce21f2103ca5918a5024e1038093128221f43e889530b361f244b047d1812621f404580890fa2099c138835f18a6) (ReplayFast.packedGroup 6 0x1dfc034806b032e035c06a893d06ae008c2f7477f93c61efc43081e700d201ac0cb85d30efd21863eb82d910971364066837110f11f5e034806b032e174c16c84b3019a45943cd916d0f3a0d6c45383710cd60dbc28385131096218442d8d5518b21f5a16cc007019a40b416c48b38b4224ba454c5a70b36253a453c62f0c4a01ac03485948f4702bc487473d9f423fd42558ffa8127024c0338065003a004409c88d68e6323a48284093819a024c1b8885a8127024c78f811b08731cc474640938f46024c47f88a702361cf425d81d702c610e43544093914e046c0eb8093098a45943d286ab028a058a049c8a702361e8c42d8b0101264592453c0cd1422229c1b7884a914f0dc4066468580ce019427087dc81271a14049486789b220c23d1c7050eeb196c3e54705819a001c16cc37110ad033638287a30eea0b6406a80c500d2019406688668f470b643d188bf0cb620c23d1c775117a229c45a82d901aa0314035806900ca219c13c8221061e08ec4598a1b0d9e1e8c4a1923c914f1dd445e82d901aa0314035806900ca065c43385d304f20b941878a65046e22cc45488a7117d22a63cf8830914f169c707486785b222ba40fc5c91c9117e6034806717d50d1e2ea85f885b30b641a38867103e22fc8b2879b22da229c1a38867103e22fc45488b510ce17d406b80d50bde2b3a454c5f501ae0354033856f0bb616842f888a9095641da454c06b2289229e91288a70cd5207e2fa870501ae035403580690f3e136445a85f10bb6450c86d857522b90d1e43385f50e0a035c06a806b00ce22a445f879f103e22d42f884a5094e0d1a454c4b91151229e2e98acf1169207e43387050f3e22d491287bf06b60d4c454883d103d219e45e877585b21dd445f84c50eea22fc8b2879d06b61c1403580651152120c433881f0252107c1d8849c90cf42a432287b51cfe229c93588b28eeb1c1403284d915790b660f3850d05b2219a0f7c1ef0ee9319e7a69083227931968ab82ab227931761e58d1c98b7472c311856898b304940494c55a22e4404255905493a3316c67a89d119f92f160448bc498a714342898ae098633e3407390e8984710541514c1f87b20f5460cc5cb21092fce2009138832b428c7c88195211d2f4621482b2972b18ec31e8cb4972717243044b7989162fda249c493092200ba216c42d20c92c9e2e78462963314f40e68534962f459c67584b5198110fe23b843e830b06142498118960f022c899482d840620b2582c065008e2f42580c4bb098a2d7a2ddc5bb1ebd2bfe8a985f721e129ae5358a6f0b3629a257cc4c50982315a123c5cd048e08cc5cd4687869e1a1a578c1d108ea47dc0158e1a95cf189c318859095cb117c82e845a95b7032c06d81f69483167c2a08a40959b028491d9258848f091c2b2456d8bae371a123cd3f048e15b255ec06b08421c1234ecabd0d3908e61168239005d2af61b7837b131901ce1fe807295633064092812315bd2aae1b8836f14e12a5e84e85f721592a0e31e863f1541293631886270c5a18cc713821505be164248fd2cb238520262cd880884a70b4412943818052247a0dfc5590701027e2ac809e801306fc00448558b162152521c5c708b524265f98c1e86070c0c4844a018066290a4b4c477211102ce0d480b2842712ec109428d864e0a3248fc01512d1080619082008ebb18fc526474f802a1d722f5c5dd08bd10362f5827887af18e431f8aea85df0b14416405180a20e8422a83d6813b039c177809c88071034201840707fe3ce2206cf41223a103479f418b8316280238bc83f0075062e0c58af10982062c578850d0e2e247c58347178e2e2c140c58af10a1a14ac3a7916d1af248724c2c14520d525ae18381ef07251c5e4b585d303162bc454189850e2e14346b5877e92d72a5c4b58af8952f1c5c541898503162bc40ee863b03161a5c5784a83923a062c01d919c93ff191c84282611f791dee211877b0841247e31c818b23de2bc238bc18b09822bc2060c1cd018118ae38b84ae82db05b472842eb88fa17ba0c5c91f031612cc315418b923e12cc26c8adb157a120c0c589ff05d62b324ffcaab09061904340898506de2a5c7b88fe30b9e027c57c49eb8c8e15348429279232d062e56d818b12a305ec3c2418b83162c1448f84d9157a25442d1921c92a348842fc491f93d62aac46a813d160d20fe2e78f708edf190c81f46cb89061a0631e8ab08c0304943408e8c83171b2c55e84c303162b343658abd15b6120c175418b8ede18042e389eb155623640c587908d971b2c3b7c76f160d20ee1de926b249215723b7ca670c0214d2365c60112a91aee118891e8317261432f865d03162a5c0b68ae68c57309458346018d7618043158b070a0e174c3b784b30d951dbe41f883b0d761dba315c6bb0a0e2b9426c8adb157a27fc30085d312a21cb431591af15f20ec47d549ff95ca2b6c24184d9157a12cc2838aff07c6477439d873f06b61b5454189ff0c562be2541caff09b22af435d85d3150615042cf857c95cb195435d8ae495072be454189fe95cb1804541c47d25851dbe185853c8d77141c2e28af90d762b94583876f157a14f42598adb090618ac541872c95cb171c56685c515f22b6c1de8b0095071ce4257814515051aee35d8a0193d62aaa35dc1d70b9228042e38acd0b8a))) (q (q (ReplayFast.packedGroup 6 0x18407e44ed80c213b2114c03304510a36012828c801b10240064769802e1da20ddc0ed0375086600b8218949b13145a34a2981e22e72182c63f060919de0428676846b08d449e4a1b83ca25fa274c34f0a9a08fc0c388f9097f01543d8432586ba052c192834083b3076417e834f10e208dc32284bf09d122462e780a71761195e16f819689d309ec526865709d10c2e2e388910615283e1dd83b9174d253e4a78b5c934f2dcc1bd8bc692e308f402a834492bb12cc29e8fec908b211430c4807900e107a4abc2f712d9087e12c821e85a70ec416944bf8b9e12fa4a7c37b1769244e92581cb071d12fe1a78645046e0bf40ec8871149a0aea10fc28b043d09061208912897312fc25c8ad4929b2dec2ce8b80929315e415d4183830625242808633175925260c18502928f026428048d38a26234a34cc6990fc90dd61ba859d104106161948184926f24f411e822f126d250e2af88ea927b0cfc1a281310bf124de00885f9068124ce1f6841e92633fb44fb492f8642186448bcd1306c91e261918788922b18cc27e4285850a375479f490f9e5e102487d48ff847e306247ec1371ebd23a61538ab891bf07cc01d48dd96f60dec5e6442f885e164246dc0cb061d231e1e48d1c917f042c09a48bd8a9a3ef41cf9196916b10948c048b389ea15a2457ce03149215a2456c65f080522a632f8250914f10cc13a48a38a26330a372c0c70dc922361ad83ac90f33e1c20f486f85160aea436d04f02aa3cba185c535061614f2435c0572631219e293853890c30c045c9485b84fe438242bc429254505b6245851302d907d60fa89b890970c84648834f108b08f4418c3671422208e084813483b30c841a788708267208c0ec92eb06e204ca411c82303b120a609e881090470dc45f04817815e06ba0eccb3b03b24baa408cb4306f62e923fac209163e08241bd8b8a8fc3043c33747df91da2e923ebc27f12e119ee0ee84c10cf51f4e75f8b4285ff0bd417f80de881b462c20647cf862a226a3e5ced31e7111267c69105089243e2032c06503611e7609e8c6a86330c644ab479ba14a3cd40aa90548f13254c1a14445860e1112003c007160d1dfe0038bc48927001c2494239800e08e2123c007048d0c2e003830a8867001c2194775800e23723b4c00712991ce60038f80885f001c2174705800e251a36ec0071a7d025e0038096888b001c22246c3800e1b7235dc007257d1a1600389308d07001c5074235800e08d22fcc00712290876003821c8abf001c959432b800e0caa27ac007173513260038e20898f001c69a4461800e1e2206fc00701bd00be003802e8807416404f43e5a5622c7a1bcc429019d0bc6049912685b320fc0df42d3815e11840d8842509e9094632287b4849f19148b942238b9e02bc15f41e78d06157c2fd41d99682169c5a1413397ca169c5f340d58852376a069d131224a13ac84a40cd915a14ba062c6330a5d024e622822318bd01ae1de8bda80d3001c35d4067800e458c6aa828b0925019652781b2804706a409b4011800e04c448b4007804600441aa80070eea0042003c065004600440498067000e231c24188d1118e008c0f986810fbd019e3e5801080cb008c008801f8966235200ec54711f90046033801125ce008a008c0110046007400f8139069e22ba00fc023003e034c17e80c50022019c96f806700ca035400f90a9205606ca033c06b0046007c0f984df2059019600f80230c8a01940f9883080cb01940338069019a357c1a58c4a80d301a40328de302aa3462033c06700ca365c6ac815b1a210356970806b914642a4035806700ca035409981e709ca231417886671efe100c75988c68267007c45180d5004607cc342401f803e07640998817098a0de2099c1330fa624cc3f04133a2d61e741ad84c5098e3164414401f802200740ec8133018a034c01182fd0162019c40887f5108a048c7af809b11be007c451897310f241e4264401f81a6008c17e90a90022007c125901f1a3d07660698023061201ac034834f049e23e41a0835f03b2257443c893d115217e20ecc0d300460d3c127834500d201ac1a0835f044223e40ec85f910da1da4437424f803a004409a41e1872e0b4a0ecc23f00460c240f081d9116607862ce85a7129107660118309047e24da0c7c9a719a1034e0c781d901a6093c40b81e10f3a1e6c1ad8739205a137c01184b31052120c62c81450fa62234257424f83b2034c127806b00ca108425988db10b5093e06981d900d2019481684b310d507860358065128645920ecc18f108a21e4189874311fd063e011806900ca0d3c13c40d39146034c06ac023000e3dcc1a789331045034e034806504f103360aa814f1a1d024e7b98023018a01ac0338065003a004409c91e910623c7c462812903e6063c39e405b859a28a40ac87d480470b64533809305b2008c38287d701aa033406980c500d601a4032877f11fe049c08e887900b607640fe81e102a23c1477f85750d850786035806900ce3fc20ecc2d910961c1202dc7cf00d601a4033806500b6056c0a781e103b23bac771824f04a20f9206ac70505b2035404947d781aa253a3bfc70505b2024c06a88ff05b2120c300c4b31bc1035e31e86008047024c3eb802311460d4c8f48f73000e249c42b402385b2024c01180d586a6219a011c7d70126) (ReplayFast.packedGroup 6 0x1e5c1a781e9064a04c41a0862723c60c8c11b807d047a17e4508823f045e137c23084df08760a542f4847101ba0b8c131877a88e317a47f684df04ba1cc42748b8116f630d45c4446187da0d7c1318420887709b446243eb8c4e478c26f41e9869e1e5c0f484be87ab01e4211428f877a33020f4c323046e0a3c01d837706460a3c2308131060e0bdc136823f046e0d3c322832507aa23547f684710fba07a41f543d586ee0c8c1478461060e0bdc1a784df23c618941ea850511a2037c4d0843b0a0514160f488d087ab0d3c1918131051e137c8f18621046e08fc17b832506ee1184183826d0c8a14141ea83eb81be199c1f5858687ab0d3c19184df0a3a08fc18f826d03d20f543434505869e0c8c098828f09be478c310832506ee118418382f704da08fc11b86450a0a037c33383eb0262161e38e85d08a0b0d3c0f4879a851f0c8c1bb8685043a0424337828e87ab1c3c428428f8a0a1a141a7828f063e0f54082428f86460a3c28283770d0a08741a78237047e1d3c18382f704da191426f8fed08e2161c2dc8109021a140c5b887750fb916e67f684df2356147409e855109a616e2282c32304da04c421083230a0a0304973450590961412387c50d11a6166c451468791922142282c34f06460ddc34284df063e12cc10e8109021a08dc11f874f07aa462479d850518aa1c3c0eb878710fa237434391ef12461c546db48dd8c76166c8ec86970e762dbc0908cc490fb21f4286868690fb166c46947879192237431d91ef134d1c3e12f826d10a227a44694685864608f443e43238f0e0c8a25fc34f07190c8e1a7838d02620d3c19f84bf0c8a0d1431686270c620c8c1bb8b050e1e478c26f8fed027a1a1249ec5e922ba38c4518470f87da293a25fc34f04f604c41a7833f06ee0bdc25f893d0e1e09da48dcbd706f62e22387c62723c60fb426f8420897f04c41a7833f0c4e478c25f84df08451ab6024807b008e0d121e4c3c907251a1e5b6837b178516b653485a914dd118e32e866300162e64231455195f22e1a13bc33f04ee0c8c12e43d5a34623421e4c99707b10e4e533856b0822102c79c435187a61a1a128c3db1ffd08d601583d883b331444da413182620d3c11a8393068904c61a7823503b204c493989b900f508d60ec823504a20d446ad84dc84a3138411ac9c103b2246c1ea834f04a20f24387823484a30d3c19288c50aa2246c32281d907aa0d3c8e48acf064a015c1ec83a1073e0e8c12887dd0346140c88985ad0e2e20a22d6c51d13161ab42d688c88aa307641ea834f068a04bc2a8870f0655154648d834f12e218641ec899710510f5648d91ad09b6052c1a7897107aa154248dc4db069e0c942b58551984a26122a7c569123615442a78010930b26145a146878ad604f4178456ba24e3d24207915084a3076434389c103b200842b584db07a611c4128456b8ad60764343c68709b915ae0ec89c1069e24748e4803b0ad620a22dcd14b22b616e48734aff96fa13bc66946ad8d5a262c20290fe95f30dec5ea4acf89862be255ecc631ac9299e2619150949f099c1af439384da31441c94a1b96660dec5cf49e993d215cc2ba910293d3430c2b890cc93b728bc59b89da936b49cc1a2494380aa22fa0ecc78703b1178601691a083b307644f485e1143613844a189b494370d3c8f192190c4e07d4024833e93d307641a785e1143613844f44a1b83b2212c1a791e3063e0f1c313833f068208f409a802b07b20fdc1428b3f06f62e8a4f4d113128704f44a1446388c611020ecc13d03b126d61a7911287ab0f544cbc39f210d23c6015801902691ec63d88344806b00d40198f5e850b0a14633485b84c2465a356c6ad0b521cce2898cd28d5b144c66f44e995fe45420ecc1d90966270426d41d98d5a286c1a781d90d5a138434284e9064a414439985a9028a2df2399c7330ec305145af4733828a26743998b7c83b31ab4270834f0d0a33044f781251ff2254c0ec884b14de2f5c14a885a8d5b0d4419286ad0ec20c7c2f48c6120ae446c1a8831f078e051442fcb3d0b362cea3b0c6ad06a20c9489d83c723c6189c19f8341047a04d4015896107ee217c4788483028a1d84365899691e3415482584012099217e2f48a4f0e2a16a42eb911a8e67049442f46ad8e6626d45a08c430fd204940a287370d5a058c0eb88d090bf0eec4788f6c8e670d4419287331336051489d85e910be27a2399ca670fd21ccc3678351078e478c313884b067e08848d388dc94cf0d441928b5d028a44ec527c5e92406415a50dc9b70d9631124e8c14516e9232628988c88d0b28c4342494398d233f44e885a309d233e2487c05512c221f601581348f8b243c887456ba21e3cbc20790f8848b15ac12284bf897e0d12307c63d0d3e1b3c1dd855d0c1e38ca3d1c65d0edd0b4e3e085270bca1f12111c7a304460b5c43e42bf9d4a3de408d82d2810f022c04382be80d70ee4035430589160c1245dc48316f121be065877a8a6300b418082390b9221ba1c0c3810a611a162f4911483ef2c640fb44878b8a121c34241cba496074c0e5853890cb219445d82468ed3076c50d41778296492c0888176804f009c4a140678a3e019a10cc0250ed1083610682188657231c195438180560e02463c54f118d18e631c8b94883b198c160841d057d0e2631f838881fb)) (q (ReplayFast.packedGroup 6 0xcec3e6434180ee09d219dc07d00ea0d4c14680c7067605b4259809e851b04f4166416d8642229401d843103d205b403c828d032e4b5c175853a851b1ff4452870506420fb41f780110a762eb4146416d80fa0c84452843104ea05b4210853b025a0fbc293433b864207a445280c7059f254c1b3882300ee088e0e2827483d319d41b241a784a21f2c0a8842c8267131427840c7818e01d41a98211027a28c42f49156818f069c03a835302663804138826f04d2031c09e81e903660d0c0f886270c6201ec00c919683d33804023807b1432065c2b0874d09b6138422e84e918d6325c25e8cc0818f01f403a8353026609bc09e80c7114a1f32063c07d00ea0d4c099826f04d204f41278e01008e0cec03d80c9018e032c50c83f3032e07a44489269154a0b341fc842d044616a42064223877244aa0f4c197027a1f341b285e1052104ce322813303d20b3c11b8341114a0d0c319862d0c4e088c1e94341859e08dc0f481330c8a25841e9802d0b9e02bc20e8666859f04cc03e807506a60b3c13d43258a26084a167c07d027a01d41a984db013e0b320f4c1e900e90b369378c20840f03744b6420184b209d20bcc7d502a20b32099c20100fa01d41a981790265080603a83530402229411e807d026613841e4420180ea243c0f4c07d06a604cc2708392834f01d41a981a709c60844567893c834f01d41a9807d03d209c413782690402069c700820706862b9c0d982cb1329081e023807b09ca04f450c834e840301f403a835303d209bc0d381791051069e3228321114a011c1b388230e2e0f4c7f684e5040e04f40d341e980ea0d4c03e827b00ea0d4c7f684e506a201f432283210e2e07a419e81fb09ca3fb41b3810f13ed07a603a835300fa3fb427283510c8a1c5c452890f0ad604f412741a783b2449a0c9c04b059e01ea0bcc69d048a04940f440b5816a0dec1b88b8c816b2c3c1b78b2080eb191403a834103260c941908ce706ce24bc1008179030203744334065816a01920c9c34100ea19140c983250cbe1ff41908a11126e0d1432d86491f2e0e941b381a708ba01d4192832110e2186403e8193047e0d041a2865b027a28c447585e9223632341c386ef06e22c021c3c09f15fe33d21a2c193064a0c845088075012210c44388367125e23ac0bc80c901ba1ab429388510bd219a451740b5816a031c8fa419380ea064c1a287fd06421864508893710e20d74218892f0192096c96b819707da138402487dc86ef065c187ca19061d0d0603a8325064221c401d432580fa04f43e6918d23c612cc313832506810db69019210868b01f409e81930f99079e2cd81e6864b046c192433f8192032c2f8430f85b60c3a192c83504890be65d6852484bf0be4405825f22550be68a88bf3224d097e1ff913c840f0f4c10342498bae33020f4c81d0f9a091412485ab0776128437587a50c9907660ec81e9196909263e684cd048b1fc40fbc36f06e22c420fac371170507a61db83bb191d07661dc83bb18ed043640a827f114101d61bb8075021a196c03e827a832b07dc29e410d83b208f421d824503ea0764458823700fa08f409a88f106ba208c08681e90d3202c40fd880f032a14743d582490e5625ba124c26d04be0be412489da832b13fc34e918d096607ec0ca869d0d9610d20f4c23f00fa08840f483250976253a192c81d101e15042cd827683d31a7440e880f0a8209dc2cd81e8848b064c0fac1d9046e01f411f81fb09be07d43ee8fed04da098c1c3873116461b2c4c641d980ea0d1419f81d90f6107a63658bb518020db45ae41d980ee01f40fd835d07d61f7203ac325048a076429e82450d5a01f403a843b0f6208fc270819303d21fd221dc321106110360a28b8887f32d441b88bf4848b0ddc12243c7826a0c8e0848366826704cc127cbe706e22d0a122c24f068209143e888c4849f01f412783c704f704f43e6424f91e209144b0918d10520e4c122c32310e218b4122807d09c2064c127827b0fe90c8e21d832309c20f1c487807d0f72064c56d922f08c619141fc87b508190fe603e832503262b6c1fc922f134214cc3e291e30c4a13fc50d844108910c8e191843b868a0d04319862d0c4e18c42d284e0886b1f1c3f8432389c2064c1ae83c700fa0c8c3fa427b903a203c13d8bcb0a82157452083bb141e2d141b68be8864b0c941bbc32110890c9626e8324869f3fb4274891a864b01f409e918d0f990c8e13d879a85e3037446d427b901e167c40e42778c764992103c13305e107d63a7814a83d3203c40e859f221d05b606c80c7061d0246087836680fb0d3c3cb834f00fa07d4098864502da23e4048834506820ddc11e862d0bf2356c0588489078a117421a81f5071a4b9c17b81ed01bd05b61a7807d1ab607a41a7816d04da0e320b6c84b069e0e340f4807d06ee04c40b6853505ee4b9c32c84c882db07a411e807d047e0d3c0b681310cb6192409a8645027a46fc2f48a3108fe042a0b6c1e9047a01f409a813109660ddc11f834f0cb618e417b811b03ea4b9c0f6853301be2dc41f7841f076204f455a89cb194605b45db41e980fa04c41a78645192218b431386311ab622fc03b81e9069e09ea0f4c34f00fa081c0988645192218c4313862d1ab622fc03b82f7128607d41c781ed01be07a41f7827683d3107c098407d869e) (q (ReplayFast.packedGroup 6 0x4455f40c384fe28d419840138026030a206ca7d033a29e2201c46d00190ffe49681b287f300441ab43eb8ede18a45dd41e78baa079a1e3c227078d0f3e11387b686330c648d043c98c7e47921e3c011150d003607582c500190f1620485b0877f2d2c1b88bee867f1adc19f8d910be1016e02d87ee846b005411a43a59fa23c1c0a89026870f240c2ed83cc821b04344ad435188f214e21a7c65d14d90cae0fd834f06a102c611788f51af1013e0588015009e0caa1bbc5df0f750db6284862a86a7471475243518bd218f41b68dfe869f18f431f876915410d1e31e863f15ad0d16341845e86872f3c34b43419ebe16ec1508fea867732b40ee89ca86732c242cd8b02864f1bac24e432395ea132c56f4025804a00ba169c05304950b3e900818a859b0eec1dc8be8859702bc6b081af057b042452442b3820e113a156cc71143d0a3e172872a851b2a842a48a2284ef15041138276804b0094298421f8aaa087a034c01700d103f6008877280c710040314041808203f210fc327043d01a6012806884930644268423f83e6393a11ec6430ea908de13e89a8845f13046b8418585d20612111c5a90c1d064e0c98274843b1cec25842158cb21dea061c0c300f5076631e8bfa8127076404942138c761d7a103c28f192d07d625d8cb483d3295463b809b1395066e8058ee0830f49c465a41858ac63f247808151204105b62dd8fda825b10cc39540c788fa14e203ecb7b0b422dda03ac1db0335004603e807500220d4c13d409184e21822013c2bd0fb1004601380110cbe207a013c3210ffa00440488027047e121a013c011012200ec32280270642197c03a835300fa0a3420184b3018e040c23e8534818f004404886450cbe00ec03e807506a60a3420184b30ffa136c3039183084214d458c84790865024601380910642040c06e8207122e1e22048c075002204bc03a80112306009c19087fd0f1228fc103812d114d013631d8c2e804f197c008864520b2013400883210ffa07a401d80910bce17941b287391a260a44441802d004e0b4a048c011009a0c840f487fd032e02443f283ef11161f0406f409180220c840f4804d00ea0d4c097803b1152065c93483210ffa229438284310b22138431285370a5e0b4a026c01110c20134008832103d2031c2f385e506ca344c04840c7802201d4063812f84d6181a063c04d00220c840f4819707de024645283210ffa1e241b3812d104610cc1a0404d8022197c3228091018e08dc18085c905822294700804d04ea16242c188be818f0c8400880910bce0d94689878905210246008864519ce01f419081e9032e01d40488353018e138426d833d04de245c3dc89f6825b03644b640c7864222943c488f1040e4682008c07506a601f409e80c700fa04f403a83530f9a01f403a8353002208fc0c28213042a25cc097813d03ea46dc1b883f9025a2d7c5b5863d10ad04be008823f11061ff4452812f0dba061c432832100fa05b40f4821c842b01d41a98011047e1ff40c282130a9e0ec409e8371025a2d0c5af85b716d5084e1098223002208fc4528321078e28fc1e782148447004411f88a5064229940f482ce8427004411f88a50642084c02a83c68427084c1908a3f042b004411f8789114a0c8429085cd06ce208c02382228427004411f88a511fe2a946d6418580fa01d41908011047e04f41a98c2b0bae084c6138547030a300c10a8be712e62fd41b3812d02d6178c607421580fa0d4c60187fd0642133c10a83b11be21de409691d51271085611f854e830b01f409e807506a6084c008823f114a0c840c28be7042a28fc1674215847e229419087fd0b9a0c8c361418580fa04f403a83531856084c61385470642168c1b2827d030a2dfa109c07d00ea0d4c09e8b31002208fc4528321042610c410a421d8832104c1bb8274842b300c4758325181d084e0088a65064207a411f8dad11fe22941678aa51149004603e807506a604f43e6807d027a01d41a980c700fa01d41a98011106e09f4190813d1462084c937813d06e224145c34213827a30ac6138c210b3637c40c2c7770f0a0d1a063cc2d06e22e2203bc2150cad004603e807506a609ec0c2823700fa031c03a83530ffa0c8445287e1023608bc03b812d00220fb41b2821d086208f425982ad027a084c1fc8c81236e0d9c24584290a8605ac2e182b304910ab605783c5164d08f611e82cb1432001c29d4213996a2df466987330425087609e84df1fda147426990c122b241c4166855b0ec212841ad8d5713a101de0c28237114a0c84063821d06ce208c03b8055083d08f60cb8269084108be2aa821e843b061411b88a5023601d4190865f00fa04f41a98645045e087413288550b1a16144448943117e120402682c10b9e0efc1b384f9047a180429a423d89be3fb41fc83bd0ec5087603e807506a604f411780c707de061411b83210ffa0d9410e84b3082e104c13a82ff055a2c9c1df83f9236e0d9c291816b17a2320210ec0c7030a08dc190821d114908be65a80d713c908761b3882300ee0154211418580fa04f403a83530f9a01d419d833904c209bc11e822f067a031c1a9807d0ffa0d9c103810f122e036496b819707da08740c2852702fa065c8d580c9027a1ee40588343082611740d383f8868714ec0fd8930867701f403a8353027a) (ReplayFast.packedGroup 6 0xa8c1c94525891602aa291c59b0b3e09fa290c011060604a4290407d80fa169c0a2894c80fb051403e4521827a304228fc5a70291014e08489a10346014a0ecc63b03b1084e31d866104261bec61d451182522012284c13d14290b0e0088a9c82f705ec3a8822e8157130405540c583020312102c2c3040a381a278c54d09e10f662d783ce874705147d3420d8cba0832116c3a307b10446088814a837b06f44ec421f845a087a034c02900d1141609e8b08830f20840c344fb80f221ba27cc129110d139632f82d907f601921a7c065069e09fc27285c5027a486c5a144e590b21fd21a7cb35167e175c3a1863f0c220c4418a8e5f1b5e2c32125d1b1244908de31f87b3100a0c341d88fdf066d019659d8a2d187a1ecc186801111d1007e926801f15e62474272401f83164934272801f15da019457a8a65148a08dc577406589ca007c576924d05fa291411d8b2e803f29f409e8af500ca007c1258ac680cb15642fa924d00ca44ec577424b867213941a78ae10976183419c84e506b6092c3f4897e803f0ce42a1924d003e20ea125c35b0e8a092a0f3c1e70d3d13c632388bd0ad1139653e84e506f6138a272c33900761392274c48b0e41139606b897e85e73dc406681811b3246541b44199977e089c17482a90c7e1bd419b819905e5138e0088a93162a134e4938338899b400c4558fa48993280c0948a5488bf26944bc43c7827a05221c4c5d701b106861c481a086d72bac4ea8ebf16d5026604c8a14812b025428843019c561d4217cc63f0d410b7626c88d4855f175c0c5423d8a26313a10dc011158104b62e28609025a09ac13683f51cfd060e1c583f8825b171411e410d827a0432053ca1d06de28aa012c025014d02661e38b7c804b009432e85c71c92026427d8667015b187c1b540258b8e029c012865d09f6199c3228098804b171c053843701161fb4012851b0259009601280a70b8e1fb416e843704360be2053c5c70cba199c2e3845f0c3a14bc01285c71a7a2b92012c5c7004a02b40c18301055e0b0415d80a7000e1812157c0ad0b8e197433391ff055e117a056c0250b8e197427d8d4a804b1324940851f09fa12444eb80ad004913260088098818b03141b5417786ba044c0bb44bf8c7a18fc53c44bd956223f216dc2db0bfe17ba25cd0070556406224ec125024629e2244ce0107fd0afe2a68565175227fa125c485057d00b6016801904950c0e2a98302890f191c5258e248673121c5aa8ca9091212e4655849d17f218fc34f83390db60dec9798baf04fa4aa41b244b9893a2fe43368486893b0dc45aa448980222b52243c13d195911fe08781d308fd032606482db188106ee39481bb0dd111fe08984fe88e30a8416485f7013904d622c83d280a704dc09a80530c310c8e25c832288c7041c023813888c320943c8440d820e29221dac011026d04e6008813881df03bc0d743af9b1e363433342cb815e0b2c5934339a276329a197c5e922350cae38691b4859f004456b42878b22165423d908884bb191c27042338902140c47742178b322c22106c65f11f647da105c2890bd907f63d9830d1d7d05260a48cbb0c7e2e0c37a82a6831b18fc72f8611191505260088b028233175c85b40f1827a2ac206cc50d0e9502e6008818a80b718bc3188118809f085429a4027809e082c013805a80cb2bcc2cd8aec80b70044231801101e2166c1a040278022013c23180110416013c1a0820b04c205244b985e9042e15e4027801b04ca09a410680b5004e019412e402781b20324008805b03fa009c54b81e50eb1016e06c80c912e64b1426c862318b6492c5dd8e2d00b50196130826904ca013c00d81490416085c1068011059e17a40c589730af2005c014823300d229240a580650da602e40c68625075e34cc19c885708523a8a0c6d2c523960cac25984610d4101964b98065031a13641da877a831b0b3c20683710e210196032818c841b15e41068a3f0c620ca44594217809e0044143832e841b085c1b2420b8292099439582690c0e0b84105825d041a107a1a3c63b068d1186375870b23fa2b544858e8c8293013c008814908c2118e54083711551118600884610b3e03c2230c011241d0d5e1ab8abb0b362ae21abc5a90b462bda0a4c04f04c200440a4856902de0d5a0a4c26104320974170826510ee0984027821904ba036406480110af20994134814906af0d04318857906ca203c2d187f486832a141b88aac829300442b38bbb0b9638b48d68149149205e44f8837113e50ce60bc89f886070ce457e42878022192c027835681e34b34553404f827a15e41aa826504c200441438a030722118c027814d0fa9013e008826506aa0e445438579009e06941b4837b1535013e1aa830300220994143839101e22124492804f0e560ce4230417982f205b61a0816c860700441aa828704ca09841c8857914062a1c0a68145206a411414d9048850f0d540088b030af20994130824d060629141438b0908c2062c2a083390baa15fc3b3875b18924102231c01106aa0514543446186aa004409e8afc889304f42d9443b827a2e2221ac4e70a3910ce6499225192d09fe13f879c8847122c28988b884ff09fc6218423168212ec0948313028a200c354816306e2075c1c78be4886307943d7442396820d541b88be486631534323885a84ff))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae049806b163e024c0358097055901ae03586630042066413f859306e22cca0ccc09703320dc4504419980d60084320819906e20dbc5998b0d09ca263a056c7b3061a0f9204bc5cf012601ac599837117b101ae0498097015a0dc403540ad81260dc428880d4812f13e459a4093815a09fc01083552276024c59f85e918c208f2049c21b0bea0084049913b1579024e01083550bea04c4010809303b20c7c2f4823c8127024c098855905a629d45e980971412217c3e742d386f6024a04bd13b0041024e0988021012e44ec1aa80ad23da09fc3138bd305a6172c032885f06ae148c5d08a3313ce024a169c0ad04fe008489d835518c217a45e981310ba2156411e81d8849f120c3ae423d9226482204bc097043709fc056c66d0041025e2fa802106aa44ec55e832e804304f4010824e81271de46d789fa804304c45608021136e18fc33086fb0fa5009618a863f0d3e322c46188ed0db6046c0b5822111ee05248428dad0b961b4a010cc6902622b04010827f004a315c71587bf1a9900964088897168607cc18382fd05ee14f40128acb047d0096259816b0302313c11e87808043086c0968b4300ca00846278c45090a239c634402184360b4c51b82f30042019411383050302009404983d306da025c056436d89b622b2182c2d3146e008403282270fbd008601082f385e6190c2e28f7110210bce4db82d3146e019496a8c4485a7247412740e588ea0392166d18f05a63d7a146c391071e296422242818d6e0a020ecc34f14e903562b5864100222a0c5508b23062603546008bff0bae09143dd8c8b0a26046c4d282f317ed03360ec8bfd0f3e004432a8b2315420ce425984d306da0dec4d68b8f030223ac06683690c660ca455b8d55089e1b943ba41d996460044550831301aa30042ed8bfb0b3615040ec8145051a0ce426c82cd10121a5445d84a308fe41ca166c3df01aa30045fd869b0762106a146c50d169103561468011150603545fe837717fd0a36146850d06710a36430812d17f6288c0088aa1044e0a3460180d517fa150459192b10dee1bc418286cf17ee0f3c467824507622f6c96284d90c4e23ac1ea428d80222fec06a8bfd0b3a0a3206ac56b0786195418f8647258a12cc0088bff154203541668aa116460c4c9628bdb025a2fec61c872b144611ac138822708990b365918aa106262f6c320812d17f62fa416684ef17ee19741be822720b2288a06acb23028a0c4c5ed812d17f6226c51191d11872174c5f483d3059a035482d847f17ed0f0e00882450b062fec1e1822110c200ec2bf8aa08b072184511803b1542089c2bfc9a5079115ae09e8c028ad309a4278436d828a2a0c5fb88bb06d90f561ea819480ff327c2eb8ca080c301fc03041bb80fe06ea031c07f00c5010603f804089db01fc276456380fe3ec22b0c07f1c45071e03f81c6828f01fc0a3455f80fe1c4a007c07f001d155603f867289ef01fc39a446b84d6478a226c37d081e3c52221cd2306711106493848f16250f5e008836b87ae198437d836a8857249c65143dd924e2d821bacb5309a626fa19ec9bd00750a7e09486bc853b0a7414f82a11c790a76702829d1c110af62278136854b250419e8442852f0ff4421420d80722c6a0cfc7710221061e58b8375030e166c0a440ffa22217dc8744097a30a384204ace5b1bc9020e56889890136280a040c459035e0af40d9407f827a020403f82a5012901fe03f8081810223041b8887a80ff0204041807e810b04a419c407f80fe00ec04b808510fd025e1b78371109902161bd88528107025c03fc095010a01fc041865f0cba13dc07f8d43033e353a07fc4f70e82197432f80af01fe0a5c00580dd088103fe27b9205010a020c6cf8e4525922bc47254097810a01fc041809509ee1bfc6a18e45253e2bc429c4095802203fa040c095012e235426c8131010207cc2448085010603fc32f865d09ee10ac235819f928a0832040c095012e235426c8131033e0a9404088270f21020646a84d9026212cc04042a591e613da040c64107ba1fac040807f0252352474687e70e6e1b04697419f812a025c46a84d90262020403f882b0fc6067c42e40ff87ba1e4204bc097127e190c2268081010a1fac48c80ff0e12349207fc097127e04b44af8959010a020c3be8d5c812f11344ac8d070efa240404b87f70102021403f86bf0e1234bc5dc88471672246204bc095112e0bf44098095112e0b94042807f01060c244af82a50dc21b246ae8958812b155404b80110abe03fc042809510b903fe07f8085012a206207fc085010203fc5dc455f905e239441e87370df60a9c4314555812e24ac483886911aa12cc040878a812f025c32087eb089b00441ee40978cba02140418011108e256404b889f228e1c0c36d8d5d1a0e257c73f893e812f256400885550fee0204042803b030220e40f7844d12be339c4a3861f1ba62eb423a8096889b0604040807f0bea175c22688e1015e03341b489691ef51136042807f01061c9c22645558aaa004442345559bd224021d2c011151103be93980ef00f5066e0cd83a48aa700bc2af8bc88a9f03c42a4cd731aea199a29dc13d14dd14de55d8c3f124e2cf2298c37b1529044e0a681d30a6d044608981110c69134e33d84d280c30184494449d893a264409489748a4f18c46f84393a10e) (ReplayFast.packedGroup 6 0x19046d08e5300fa15c40a44097814236c4320864300fa025c0a485711cf502860038eb0812f0b2407681b900c63a2a035c0070fe601aa025c0870c82105c270402380463a9c0258c4c8123001c035c0650cca1814321864104223ab2025c087082e3a2a011c023014636d2011c64109be313429c8e6b07be001c3f980870c8209a4045814922ca1e9435581cf1b7612ac75e4007810e39ac137804b010e008c03286650c12001c32186411cd6186c20c8617082e201c13c4023800e012c09e808700ca190c32086650c8a008c0358091082a3874743849715be32d41138fed14aa01e429a8b19012d0246003806b0046012c09e808700ca190c32086650c8a2ac47f6815d09762b7c65a80791c3a02846fe822703d6025c264406b9d76008e00380231cd60194321861b0c2e1904332860900d61654290406b84d2021a011c007009604f404384151d4e39f470b86430c82125c2ad8cb4800f001c7538ead0c3639ac0038617010e012c20c8417100e199404886450c86190418189090262073c14f86a8800f12cc025808700ca1904332864500460b04035813707fe01e47f6867103d60324003853480d719940328023058219040c986708047190409e864300d6061c0ec80231ac6156c0fa40238c8a008c09841d9810e199432283af0046118c6fe81571b7501ae32086650c8a01ac1d7802312b9061e04386451aee008c2318def02ae36a2035c0871cd609a4259804b027a0194321861b0c2e19043328645082a18242ca8187029214f4011806a832701946b18d6f05423d7a025c04b004204f4735808700ca190c32086650c8a09bc700848905822ac40ec84bd1ac635bc150826904120ebc0c985ac809704f4735808700ca1904332864501ea09bc939807b1c02005c02582c10412132426b80c88413199403282c10c8619041d78d631ade35dc7af855b054229a20e7c08703fe021c0eb806d00ca190c30d86170c82199420b8609100e14840b44131847a39aa051c4ab1d6d028675e8ebb094a3a4a043c08700ca2bea043cd29010e02840ad8df68143021c6948645014637dc6c08e03020e05546d84087841234a404381cf014219043228e2f0262360409b821b032206a470b82291aa104c609886430c8209e62908eac8263082469480870c8215bc098821b1b0209e426f8fed1d4d086e0328c470c86191409b82a5032206a414c821b1aa109e6320864507f207cc078423d8ee201941c8421b806637ec500420980ca028413c41e7827a312204bc0070575021e69480971cfa021c756409787fa025c32180a100ca21ac3a640a38142028a0c1c64307a619940c141d98c8a04da0e7c0651cb1060e2f985ea826302840328d291c5e396470b8c47113230ca050c0a100ca39640c18131053615e4723413180ca0284756813104c219944a486430c82066609e8a6a82630284032861f0c8228fc1c6827a81433ab40328e590ade34a409885f71d62162c74584090042107c0328c47030600dc4cf839b0d163a6c93684770f3235440508447250904c6694856f02620ff42248065188e1ac4348899f0307385c1308e6a8263190c010808708123a2c73e874d0b160f4c2f980571d62111c6a88e1705922b32086c3fd089103de2cd851e8193019414e8d451a760a6c6a040ad8c82137a051c06504e9022e33f857a80d735ec2ba8d6680cb01940518d2880cb01ac03286650bba02b404585ea815b190c03283d3015901ae03280210c820324749840700d5032603280210c82104420484e11d1d02b603280210c82136c2708e81081e3aea051c2711cd5025e74584091d59022e2f9845a810f103c694406b89c23aea032c06b00ca006c739406b80ca022c332861f25fe006c320826b1c9a021c08640658c821914098806504e201ac09b80f11abe343c0aa8161012e361426f81d30a7101ae03282711a5204c46fb813102aa056c03581ad021e3562035c13102aa36c4322810f05650196098806b014634846f586650c8a01940ad81cf0a92041c15e40a39ce6186c30b826704da431470680a31cca15d42ca86430c8205242628e6f019205dc20c8da51cc605142ad8b768147190420b895d1cdd01ae3208e730262028c0cc80f704ce431409e8149030601aa051c131033202b430d861704ce028c41941999bd61994690806502b60fcc2a44131826239aa0c1c5750ae6399423d8e7680d7111403580de826319040c1406580ca3692064c6410cca191409b854e815b186c30b80dd0191025e320864501e23562035c61f0c820b5c1b287cc80cb34840aa8dea80430044010806b00ca44ec29b406b80d6008404b80ad24362e2a056c097004201ac90d83711619025e1ac87f480cb025c03280ad167d0196010809710c209fc035813100ca2eec3148790826318ec0f340ad80420dc45ef8be2812f025c010806b2436082204bc097026202b4559819900ca04c4010806b14ea120c2ec831b24362a2a0ccc097026202b40108ab311aa12cc03591ed0c461ae42b240ad812e008431f806b0cda02b4032834f23da188c44940ad84fe18fc29185db1b8d025e50f809700ca18ec00880ad1539025e161855900d618fc3d9869f061a1b6c1a792ab0fea08842b386311be22f8a049c4b312c901ae008806b0126483a035c06b069e024c04b892701a9025e0358371069d)) (q (ReplayFast.packedGroup 6 0x199a037c0070c6901960038716804b02645c48b7d13ba2a1a011c0070cce07cc040401d80de0074038802300ca04b40108c0509aa30341c48c0a803b0074012807100de2c9403280210a6a195460487a9022619f200ec065004201bc0388023025a303404b8c09164a12cc45d814507c612c439f86d5003a302a04bc02500e201bc011812d181a2c9403280210caa00442598aa301aa22ec60583130252051440186a90e761e140b284b108124c72011c06f00e2301c04b8c0d000e01c40378b2500ca008401184c3115a4b9204bc06f00e2301c037807101aa0194010807100de16a41dd87ad181501be012802308ae01ba045c7c5004101fe1fd862123d901be01288d509ba019601280650116235426c802511aa12cc03780d906722d840088927003d01be096806f1992175c663406f804a2354259850d00de1c7c3a9852a80df1434096855900fe025c2ed806f23ae328204bcb6523ae327203fc5d3004a04b491b83df095a01fa045c06500e203540458c05033a04b40388c0d0bae302a045c071004a019406a812d181a1e7c26c8c090bb62c9408984bb028a17a483a4065804a019432d802500ca136446a80710f3e025c5928113028a028458c895501160852050c071181230342ed859b0bd241da032c011000e025c0128023014223542598065003e314c5698a7b06f605142418a91095e0b6439d888d1589019601280a111aa12cc0328b6116a614348ef8fb480cb028404b8313004a2354259863b00ca145c28a87fb028a20f4094848310061cb435486fd0cf2058c0b2834d0a8a1504074837f09ed019628e8065004902860388025180a2a8c592850d1f6e033204bc071004a301c46a84d91986326c0088ae326022d8a038c01100e102461c183ac80e301c404b408b9cc2460a043c5a3004101c6691925a80d7001c16c4025827a021c0128cd300d6156c0088aeb0a22328a035c06b18fe00946698071077a328a038c02500e2334a043cb6b0022258c5754075844e084a012c3eb004600445758a5f010e2f0403a8cdf004a3372043cb6b010e0c842158aea810f008c640803b11be225c4ab8017000e008c44b806b0cbe199c15a81b306ce05f409c4075800e17147b88075178101ae03a806b178101d61bd8b6a80d7001c01182d91fc6334a025c3bb0041008e09e802300220f5c045806b1546021c0458023002201ac55181230096289411383370df21bac3f480d480d70dc404580d716a5012e1eb8075009601ac010886113a61e7c4e785db012227342cd863b1b8d01d6008802300ea025c5514075809601ac01080750122021c1b88b62812313642e6823b1b7901d601181231c864adc5898b250096048c03580210f3e0dc468a8c8b0d920c445b28df116cd01c63288cdc80d701ac03a406f96d204b45b1406b8122008c03887db002201c426780910246076c011806b026e3f4c56d84cf053e1aa4091816900de058c0b383fd0fd2123c3a1814102861cdc18b86c1147a05d43598555072a0f848d0900480e3004409b8091024601ac01180d503b6130c7e9814d07462d4a035c06b00e2076c03ac9bf0122249c4c940718122008c287406b8046024403584b301460174037807101421aa439d8163028a05040a18b2516a6264c247883d0e86120c39687370c220c5c360807502ea1acc35a855507c20ecc1ce84ad08d20dcc0a340a3812201ac25981690d52028603586f30e020d6c41e8b52812300442618023154625f40ed8a7b028a2b4c12492cf0fd1012e00880910096025e1b88a7a8097024402583711325012e04b804b16c1025e1b8809180462c944d7801108de2a8a045c99300460dc44d740878046301c06a812b1f461ffc93b8221076212cc62d407d800e20fa035c123025226fa011c13d00220dac008802300d601f401189270cda2da203ec0230cda3282011c8d5002204dc0118021096601f4043808b137e2d4c124814506aa244c7d0408b924e088c5b1408780fa18fc04389bf03fa2d4a043c00700460084246807d08a2172c7b8844080fb00444be80d715a501ae3368ae880cb05141aa891320a5012e180822e8047235426c802306ea147400884d1026e0e141aa804b0a1a3fea025c04b0c9d008e008802312f9012e0bd83dc8047235426c8ad302f6007a003c06b00fa008c25986410c8a001c09b8911083601941f7804b12ba131c7f6406580fa008c259806b000e106c3228bb30c823fb43d58534800f021c035800700ca190433286050046360460b84b31fda14d458c807900fa190c20d847901be012c13c407d810e01ac00384150fe601943328603004619040998a4d011609a407f8e7280d701ac00380870c36185c04882690b2101ae010802300d639942028e7280d7008401181831cc6102c7394023800e019433286030046001c04386430c36185c320806b00fa3aec2318e6f1b0a09a42c8852080fb021c04b826f00f9025e0038087082e1fcc32186410cca39cc29084630a9101f6043841708320ff4003809700fa3b1204bc007010e105c3f986430c8214842318d8080fb021c7498e871c3a09a40f08e3480d719042708007010e190c30d86170c823aec108859104d239ba025c0070c36185c52d40239d4e008c003808700ca199402586030fe601ac20c80ad0a663ab4050807d012e37da03ec0650c86) (q (ReplayFast.packedGroup 6 0x30dc0e240c78612034417b82650716296406380db0bde0344132838b14b2031c0a3830705fa01fc008802315ce14e40e88bad047e02dc180813d1a46020a063c445018e0d440cb41478332051c0f682f705fa247c0e88538828f01fc0118146838b04dc27084db1ff1051e00881468333004403f80f7038a14d4068844503320fbc270419985ee004403f80f7038a0bf446c80d1088a008c0a3819906ea0764312863306ca04ec14841c581a2004403f80f7088a0bdc17e802308fa11e41b681991ab609940cb4199828e247c0c48029065207120a3c31902230a3c64540f780460b9c9658e430435034606880f700fe0c242f482eb028d034603f8011078e0bf418482e50046019c175854701a2044418c80c304460254116411184f207bc247822e81a301fc1e3801101ee25dc0cc80d10516019c2a3832681a30f1c033802301a209fc6f282370db6149a068c3c700ce151c18482eb0b9600444bb80230e020c4c37b86f10cf21b6c8b684810b7a109408881d9090a034416441118cc6141c0884199802201fc18480230a0a4adc21d414780e218a42cb8e7882230f1c033854706120bac31f802307f60bec088870106261bdc37886790db616f4068842506da0dac119808908890446912843a81ef01fc17e830905ca00440c183c70046051c0cc830301ee089c9478111040e1bdc1d882ed0db60aa4047845d116a019a0a3c8cd04ee38dc0a34277830609dc13c853b0bb625442fd414787a21412079c0e71fe501fe1aa8011004603cc8f686231fee04dc457896b00fe042411f40f38cda0b741aa801101e607cc0d9848907ea01c40a385d081e70d540088023026e3fda011c023002203c41aa879700460044078913b079a0d5407983871206021c19741ad802203c2079c01100460b74078402383e614e408d81f3035a06cc14981d10022356c1c8828d06aa09c407991c908f213841e7841f004638b21e7caf100150f162eb82b687873e3487482a12165053e827814f213d0f0688684eb21190806118820087770044554425d89c209748f141e783ce060a1dcc34505150ede06b828a87670dc414e43af87fa0f0216dc3fd05b50b661fe82d8875b0ff41f44021881200821d5c40100410e8e2078020873b0ecc0104393882200821c6c4c300410e0e1f18020870316a4010437f89ce47d200ec4ff00390df6280801c86ef140c00e4375886e00721b6c51900390dae28d801c8303060400e4359892200721abc65d00390a0652b8280869f00f4238423f836608fa1a6c63d23d50be62ba82f886770cec28280a3053e0cec282891d06de0a9219dc5f503c20fac0c18067019e10942a188cd0d3e1b6c8ec87bf06760a746b6837b0a0e0a7c48a8316868b035c0e0433b80ce0fac46691d90f7e046400e4327890637948bc86db06370c4418b4319853e0dec14e43179b5e2dfa18ac2b71a9a019a160c0110579097e1dc802084a3106c12f8020841f0e4c010416d82da0944107428f862a0c4c1144255844e095494783b10dee1c6c176808f051e0aa2142c2bd044e0b020dcc5cd0141019e033828506e2297209ec13d0371060e09e8182804b04f40124083827a020a182c13d129507a609e81e8813304f404c4301827a12f2053c13d014d085e09e821685f704f42194233827a08ca17cc13d07890bce09e833a840f04f410342eb827a28c2173c13d10910b6e09e85b085b304f42da42d3827a30b2164c13d18ed0b0e09e8b50858304f452342bd827a2b4215dc13d17e90ade09e8c96856b04f464342b3827a277a156c13d13dd0a9609e8aae853f04f454d429d827a2a1a145c13d15bd0a1609e8c2a84ff04f45af4279827a2952124c13d14c5090e09e8a2a847b04f4675423b827a2eaa117c13d143908b609e8bd6845304f458e4223827a2eda10dc13d1141084e09e889c842304f44d941fd827a26aa0f7c13d1405070609e8988829304f44ce4133827a272a062c13d1981019e09e8067003a070406281b319d246a42928a5c818b04f400880c50315019e05c813d00ce03164f68123256e2e1a033c13d03fa07040d98ce9170e019c121818b260232fa033c13d03fa07044ad8067018a14bc145849280cf04f40e081fd030220e4099806705d6141c0f78cfd0422060c3ba8367102e49a45a482e7029108463d181c083fb04f42a841c1827a1544008813d03fa27b446f8b870316084400e82f90e124adc08d81c10359084609e81fd13da06fc46f8380837f04f40df8fe3030507f609e81fd170d08262cf802083fb11bc0c540df9072037a0fac13d170e175c5c441e1855e14120bfc17f0039076627e801c828f008433181f3004612240a341cf876e00820dccbb71c862b7a0d9c2fd112d068625b80208327076c09181a0830f04943f484bb25a1060e0088afd16fa249c65a4175a03a0072099c5c9026505a619386f8828f14e41fe8147050a00440b487a0828f0ff4960802b028d05a65d9819a81fb21ac13a822d01f9015e1e98057046a173c1a24167850a00820a3c7a10509044611383d8800f001c0884143800e0eaa0a0c00705b504e600383188267001c3f540fd800e03f2098c0071159042e003905881ff001c3da40ed800e45ca066c0070215032600382fa815b001c4f040a3800e339a050c0071ee1025e00384528103001c15b4071800e) (ReplayFast.packedGroup 6 0x4947e58ffd029a03042cd8fa11ff6051406140b1801e0444008897b06aa003c00882dd003e0c7c0588ad88223003c46a8025804a137207bc055183d03c61aa800e810b021400f40e581c601ca05dc76b0d6248a434881d5017601ca06bc5dd2342031c0158188819318bc06440c7837e031c06b83a3035e3bf206bd12309d6424a063cf4b074644a2062c37116b9030e2868b6e814f130425d8338814b003c8e58647041d028e1ab810a80eb097c03a409b886a4432011cd051d19003e007801100fe026c01185f512ee007c8ec850d0f7e0784335409b8136063c007807f014602941bd827e814b123c051c63f01861a84385822309c612d4182852a8047003c011891d0136028c06180a7014a09e411188ed044e21640c140a5814e04a405240a780220a7404d80a30186004407b40a5802225dc011809b014a1a84375801f05160c8c75484a106ae39fc07f81e6814b026c05180c30221028e0088137002203c405180230136137c7f68d8701fd028e04d80a3035a137c7f68fd3106a0bca051c00f0046247449281d70022026c4bb813d0022003c011891d013603c41808fed24ee07a204dc07f001d025625d83530241008e011809501ca0ab406b80c4812b03141168011091e1412033c63d090619e2011c011018a008c0c182070a221412011c06700221414062863d0d421bac33086fb0f66003c04d83c7012a10ec110837b06260cd40a4822d0046030a04dc547049e10ea04ac0c5001e36b41d884832076127c0118b16801f028c0cc8119018e026c08c8095014e019c05285d70c7a198437d812b066e1a7c36d86c106de0dcc10986c50ffe047c373818d0c22010c2de83990cee003c35a86df1bea34bc6e487ba814b0dbc0fe4095812a0462041c12b0105025603385d706e2028c05280950a11031e04d80d70421026e051819904f6046403380c70bae026c04ac2e9012904ce0c083688137019c2eb80e50576379485d86db0302448404d411981aa0dc413f40a780220eca051c1c10232029c13c80a30325029e08c8011051604b40c180a700e904660e08011026605bc09681190689070600882a501aa04ce28880a78022029c1528d2301a9029e09981c5014e064e1b78222814f04cc0e28011014e05be1b7829e814f04cc0e280a70e0e05bc1de83eb030505be1b7823a814f04cc0e280a702de04b40c183bd076204a494786f705da1b6c0c982e506de0aa411d808f0e35064e303872b00ce174c3eb823a82df031c476822e814f04cc1d8822102de060c08c8227014d04ce430813303820ec400881931a720eca0e0c133025a060c1de8861002203c40e0812d030649dc1e484b306160a120e0c12d03060af40e0872b13c6076c19541938022007c159824925aa3e8c0c1822102dd04ce430801112ee09e4099828b0cc21b040c941c58cbe39fc08c418f9a460ce4099867b04fd052621d80c5042e063a051c0a3014b004419d80a50c7e1ecc18691e70d9205240338199038a223a0e8c181003905260a4837104210716308831a809b097c0264189839206220dfd09722aa13ac8a441b99dba40341c9901083673b74808802120050566827910b02b2055c7979273213d06be7a384eb1e95066616983710875051e0e78e32827b007c1918696823303940528119030203443198321003a0ddc2a5801917664c8208cc1190582031c0c1811918e20b0a08cc0670852060c2a1863b08463a8418887490db636bc74140c7814a031c12183710a11039605281be81bf0d9c1b2816b030209f430540d183020d9a063c13d0187029401d40a99b2a0072052c0a50302122c06181b3014a06040b581b9030602a41b2831100fa019c31d85430e421d1c8b880c6815302940c0816b0cbe042c0dc818304fa019c2a1807d01521df436d87090f8645c408c82b6818f0aec1b882c2814b197c08581b9030618ec052836906ce09f418880670a8603b405484e90ef102a62df8e830789029606192cb014a06bc1b48367051218cc263836d0039029606192cb01520294063836d06d6037a063c17f003a0d642a940c381860604050836906ce0ac431981af06ee039400e40c38146019c03280d1018606e40c185430c762d3406340d180ca030c0dc818300ce175c06883790569034603381b90306150c31d927b0bea122c18a87bf0eee1e3c2258b7e818705ac05180c3047a019415a80670a2613ca063c2b70852108a061c1b9030627f406186e300cd030e28580a302d6019418a880d23b502de1e0910481371704212818106ee06046ca409983020df2041c1a1106901fe011807f010602dc09e80c7004a051c1c881d70135009603f813d018e00441db807f00ce02dc0688011004600941e383c90442306404c40258a12008c2a385df018608a432f80ff07f600920a3c13d00fe00441dc409ba56e3334284809b0585031e03f80110382008c06340b7802201fc19d8023028e18fc48e80b723cd051e03f801110820cea05bc6c90e020ccc05b843b0c220c4418b8066827b020c44b40f786f60a7a068c023256d031e95b8148816f0a3c1994083802201fc17e8307028e031c0688d5b016e020c18040d180fe03441848023256e18fc28391e722da07d433540d18a72031c09e81ed002201fc07b844503e6031c48980d100460fbc09b873c827b01fc008802309c2)))) (q (q (ReplayFast.packedGroup 6 0x11c80681511e9201ec0ef80190f420942023ca6101490076012804714e60dbc538803102ee206c019801d0a721224283819b1766321435d892102d622dc0c0401d804a00c40238a7306de29c40bb80330a66007402980550a26012202ac11d024e14cc000906d02a23d2c0ff8c5104d244a485f90d9073a13b200ec53310362ecc0d18c850d760d9c00a80550c6618c4457801d14fe144c025912880a7403c26685130bba0262018c025008e29cc09b803112ea12740e581db01623f42023c025008e0dc401981450eb206840e5906f00a6141c2998d7f204e25e42448eef0746056c3924053804a051429c906d03ae144c0c38979009306040544047806605140d0803f822641aa019c02524a500c60128137006206848068125093a0dc422f4031818a25ea004c3830bb6021c632400588b201c2000c009000200142ee808a800b001484f80010062002446b8159006614cc02980b706f900ce00080310012235c26e8158806300cc002c00100220024797815b10da3fdc04583f301b62ecc8d04001804a003c00880090cb6000400286b7029a235c5d9831f020900160048f2f00da427a000c01100123cbc20f8001213e056c436840d1fed0006012800f21f6443c0008571222215d486282e10ade196c023801b0d6e0cfc0968cb1006221cc8274001801e009432d8009008e43ec20f910f00363cbc01f855907960b6c3b586b10e321a4400083ad000a03940398f8d01c203a4716909f048e2eec14080b3034a016a000c00f221e196c0048047007e156416d86b10d221db4913841f0796064487d8f2f017e02f4236846700e644348828001086a10f40b8908c808f009400880091e5e07ec09b909f02b63fda01fc009083e00447978031209e10347fb815b0067053484f4031832200240088f2f027e055446b909f03522ecc43c8f8d088e038c01987bd01c9002600780111cda0024018803f209e053c7fb80470cb601e420c8417221e0ed487c89a3190a43ec0c880fb021242340248f8d08c2017c0478263218a15d4031855901020b32047c00f211a0644887865b216609cc2ad80630ade15c488882e10be237b423b80b702fd018e16d876d244e06f4255809a80bf0e5c887826d04ce42cc862855b008615d42b0876b05b501260478009002200fc0a789351fed011e0088009007e053c7fb8047134604dc08480ee807f003c0128011006200fc7fb8009213e043c84681b708e6196c20c8417221e021487c90fb03ca078c06a819d05aa018a01fc107134500c6004909f2216055c0ae80f1209d002600780f50012196c0a68a6100f6077c8278ff7003243e40a9910b006243ec12e83f680630eac8874009804a07ec4ca89b1039a413c8868009035238047fb81530232442a004c025132a073488689b1209e03d47c68009006200fc03d90f90832129c8854009804a3e344d8904f00be26540e6910d0d6e03d452b877f211a06d40fd8191009243141318267221e42cc8748c31078605cc1a782c700120274349911121be17d42af833f0b1625a44cc4049801e463401289b1209e265435b80f514ae1dfc8468101039a44340ff90f9022242cc0248119882e12ac87d4111869613b41ca839717ba43ea036c06d02b621b4078c35d1fed035e0128a9f06de2a32062c02501aa01d41b880c5002229e2062c3390a1a029c0fc40c386e2035203ac0750183003c01284d90f3e13ec0ca40758182030c01280d506e2048c1b78b110cbe2d6c03a810b141901d60968b5704aa01d45a240c3804a004492940c1804a004406a9251004a01a406a81db06e2048c008813701822d641c185db010e12e2060c011026e030401280d51fae0e045ab8a65141a2d6c17485d71f920c3c7ec40c1804a003c32391cb029a02c656d8533099a01fe3ca85dd234200641d4919f01ae0762034c025018a0352012c00f06aa003c01288d50966259403f8339016203c403480250c7e030467989c48183003c03f8339004a18fc46a84b303ba1a5a058c00f0f2e01fc034802511aa12cc058833916ba284c4e440b1801e01fc33680b1018205ec5b940c18162009403f84d28163003c3368069004a04a403f83850c9e0d8c4cd40ab8366404476e82a307463ffa034cbd300d2237c1c74069801e0e3c0f981d7004a18fc46a84b300d21a5c19c4069804a123c007838f03e6009431f88d509660d0c2714065843201a2012c00f0022019401280c305ba007c561850d090602ac53b4065801e004406182dd00ca02c4096811114fe247401d85308163003c05884830c7a004406182dd003e030428686a1063a2a12060c00f0022062c06182dd003e235425983888163003c03280110316030c16e801f11aa12cc56b812d07122b72032c00f0022062c06182dd003e2354259863b00ca14341c48add123a2ef44bd8a7900760dec5474065801e23542598782804b003c46a8025001e02c400882dd00ca419c0608a9906f62a12060c00f00220b7400f8757068e48cc0c540b18162030c08883cb01810446007801105ba007c56b898103ba061c53f40f1a276003a061c00f11aa01fc26e40c1801e47b43118d1c8163419c007801102220b7400f80b115ba261c0ee8187150902c608880b101e2003c18f8011026e0b7400f80c11306166c7fe838703390306007831f002204dc16e801f03ba) (ReplayFast.packedGroup 6 0x3660128ada81ab24ec00740cf804a2072065c0250fdd030e0128994817f009435b40bda58a003a05dc79f001d02de01292c68167255400740b1804a370a055c4d9001d02a68e5800e814b191c007409d804a263204dc0251825023e0128c1c811700945964081804a035203ec02517d901ee0128a9e80c300945f8405d804a2fba027c02512f1011601281fa80870094556403f804a2a9a01ec025182900b60128c288057009460d4029804a2caa013c025140d00760128a7280370094594400d804a289a003c025172d000e80880290006400c003802b082e029c8064007804a000c80180291dba001c1d1801a800f009476e805d0006400c014800d1fe6001c00e877b08ca11ec35b90131fa217dc0dd401d801e001c0068ff31dba000c80180010ca600742098fff17221a2434786d924521abc013802d1fce098403d855b1fc100b60068ff31dba2e44345926d0006400c1d390090022360c126857304ea404c43a802d05322c2c0408f5e804f000c801800d1fe600446c182db021a156c2fa85f71fc2009c8098fe708f621d48488143005a082c7f74007801e00347f98edd0006400c0008d830ade191c01a84131ffe2e44344868f24521abc16d810d0ab617dc7f0901304c216047f38007058a3e941a58256806b19540074003801a3fcc1ef8035000606ca01ac00d1fe60004134826f00563f9c7f082c50aea20b436b86b105b6156c7ff8419007a4032014c00f005200ac26c900d006a400c01ec4a9094a3e940e9900e806b003c014802b0f3e00041348fe704de3f841019011074e308c8048fff0ab60e6402180350da21a9435183af0456111c1ed8299008900d6007802900561e7c00082691fce09bc7f0820320223eb48098875110200fa015c00104d23f9c1378fe1040600347f982c5202238047af80f305421e34809802b18660bbc2b782ab200500ae01e82a10da24a2435186ed04560e0492c4029801e3b7401484d9202206cc1d18fff073e34348c8900f0cd2404a014c02b001d0036007800104e20034014802b837219540274029801e0094000800d04e23b74808801d09b206cc1d185dd1ffe0e7c3ca83d31476037406585c720fd00360078025000209947f3826b1fc200d43449229001a080c1388edd1b0601f4925814b03a606d4014900f00c20b44015846903aa194c00e819f201215bc2ab407d800209947f3826b1fc200d43449229040600fe1298fa4806b0094006800104e23b741358fe1006e4044039820d0366006e7ff879501b61adc925819a801b00940009011003609947f3826b1fc209c476e80e101d23f4401f8a2103f61adc52b877f1f4a07340c88fbf201e221436892270a2606f2001c421003a404420f90031dba0b9407580031fce09d416284030aea0034807846703a640247d283a10f920d2c22a8257006a0a5a001d0112006000c075800104c23f8401b80730d121b6403d80270ade0964086839b0bee402480983a101163fbc16f867500fa10fa045c0cf0505009e0008261004e3f8203dc00104c23f8480882db0ade009e01385791c8608147f7401d825a00747f9855920223b7404590030366000c16d856f0ae201ea001c0eb00021dac35892290d2201cc001803705de3f841308fe68117003c76e812d000200747f980eb2022194c04583a30bba3ffc80482a3117a29942c582610cea404c7f08fef0bee1d92045c12d003a3fcc2ac90111dba104c7ff8b910d1e1abc16d82d90ade17dc03dc5e9202500ae806814d00550076007901100020074323807b011609c476e83a3117a3ffa045c265000101ee00e800100db003c323826504d629947de8dad00f2104c1f68722803b15648088001003a01a476e826504d63f9c7f08037040601b403c9189202615cc05d82da80f30094178406d800209947f3826b1fc2080c01b829905ea08ac36686b105b60be42b99003109e404a034c27100010076000827101550026004801d025a01a200ec01d0041002600e80090043016c5ab4009804a003c024833901aa002432a91cb00ea188c2ed8bbb06e2283417485350bfa141c1254009804a003c02483390002035426c80210012299402a806d21e9002600480748043003c024833909b2021c010807580b62d62010c025001e012419c84d900020354532805500c60084036c2e92575018e007826f0ad10156007826504d613c2010cf2d00420e8c87790ed073e464468690f70cd243ca00ec02500aa012419c801d01aa0dc431f8b5d00a7014c2b68b5a80a7003c1c0859b00a5015600780490672007431f805500b6264402f80ad02622d142598b5b239619543138b5910ae034202fc0250489016e01280c280ab064403a40538f3e2d62024c4c1003a18fc93a4047818a270a020c0c513210076012800f003a004401984cb0c7a0104539850d01b2120c29585d30ea61c7c25684af07be0d24390853f0aee485c55440418022007401984cb0a1a120c295875106b6243424c83b106e200440188033003a14a424e833d14fe0ef40358a76807f009407c8280805705840af8fd0803b004400f800f0066007426c86550056051425d803e8057000454084bb22a2009c86b85750ae644e48a9887508f600ac1ca8bb30ef6052c806826f20d6010485e4031804a2aac3ac401d806606840188177003a41ac29e853503e2)) (q (ReplayFast.packedGroup 6 0x4c0068313090605141c188030439003600b801300322d5c006801b0342007a00dc01700362d5c094843116da02ac31b8022803f005c00c801312ca2d5a00cc0130c7e0064006801f00420824020804d00be01ac5a24021810218fc96c87bb0672043c31b401f801a12cc05386370f7500666918013802604dc00c800306e21272009c001002602b40184013803e0e34000812d006204c416780131591007e00b80210032007c0f280a70a1a0dc4296836114fd008600080bb015602f400786270a6a11f40818030803b4b040cd40198002020401281a10042007400c801f002e00fc01680f1000a0dec0758131009e1cbc6bf402d8a82082400683830aba1b1c2be40258032007c00b803f0002010c06081310061008600c801f002e00fc040804b077a02ac03d830b0001006600b803f010200641de807b00021e9c2e9819c80330204265802f0211005e09680008027120c0d081468003004400080170252020402f8371005a04a40408085014e0062000c0010066009400f82af033900060108a85097e00042b6818a8003005c079803102ee008453c8a85000202ec05e81070c4e00341a680d08003007408d80870702041c53f800500022994009818513e1008600b80f3006205dc019811b004a0dc40178051017a00840788005064a05d2028c0a50c4e03c41b380d1001a05ac24d40438976020200bc017002210e4019402f8022051400e40218ade0034043838320ee0aac83040178042005c0404021802e008495b833900be00b65ad8b5d0c7e00b402080a1065a00bc2e58b452176037c0c086330c4e0ca40e880a90a66113a017c04116ae01ac2e8402d8cbe1dbc0298b568043130400cc1e50c7e1a5a00bc4bb24ed00560e781a1084d003e05580b3001e0852006c0110bbe062c00685df1a462d6a006c00d0bbe02e2006c371002a177c2ed80b1005a042c006401598e2177c1b8808f06e2176c2ef812d00590006031800080270154000400fa3060002005c41f02cd00264b280d6800b0014008813701e6000a002c001001e00d4052856f005e02f4002801320fa218400b8e0101aa09a4138826f233e0ae400c82870c5e00242ee843f032d00260008e010362467c138826f057205ac00a886120fa14cc00581eb039607641bf8289098e1194000826f04e209a470084b30042010c0e780088087017406e804b138d0086895802101ba10b40e190ed1f26433c02890b8804300441c0802106e202040218129000500865c28b5d17a22d3a00bc013006a029401780bd0a66001400581eb0396059c2ee810d02d6068c0d28057043e05f400b83f1233608e402c4017814a02f40b385dd00ae026439c82ff04b60a2407182e2802700d4052802f017a14cc00281cb0026008400b810d0346069402bc45d034e02d200bc001004200bc009800503d600d429980a5017a00440078e0101aa09a4138826f233e117400b801500320a548cb862f03b20dfc06780d302da00c4094805e80a3039c2b14021800200bc0098005014a02f400785dd01ea059c03b827104de033c87290b921da0a6c06540138002001401780a5017a004c2ee816704d2065c2ca835f0191004e0028035005e14cc05280bd0132004c036919f018d004e000802f014200d405280bd0a660014005800f034606940be845d0ba2222c26385e52306181c097826500b210ba005c089011a004c0864005805e029405e800f000a06ac1e980ed015e015c20e4005814a00bc00780bd07a60084005800480430144052802f017a003c11a81ab006a07fc0f591f7004219d414882d701f9008600080a5005e003c05e83d3046a07ac8fb80ff006a025c0ff81cb0a66008413280790282232a010c23500220f4c0d5880112ce0ec425980210132044a010c37f092a01ac0104051814a00bc00780bd0022259c02881350361014603881b100170144005406f89ba00d2036c6a7018d0196691801e805f00d400784b303ae00bc022c011020900be00883470d2d003e0008035014a15340088a65001e02ec62e8241008a02fc0728663016e01944579321005e0724061402f80020904096806d040213d4499802e80cb03340379320801f04b401a854d014a0444299800f01b201fc2c7400f800200d40528111001e172c331806300aa04b40e58a6500221534259806501f2465c07086751b5a03dc09983b1145205e424580951c66294c85d8a5081f3172c5328011014a00645d9932102d6060407c8dad0f26038c84d40f98002153405282610b22038e2e9849a812b282c51c81010129003e07188c7001d0196000811100ca299414a801103e2018c02a81cb0cc6172c08a80f902ce09845028a2902250456000866300ca299414a801100c60154052814301c236b407b8df9022705e4065411180022994008854d025a00d40528045017e0394331803b0272163a087c0ab06710436063837c8213120c2868fe4820f2d640948a80820b110c00f40f3893a0dc40798125010104064fa8129147103ee1b88b5880df045c08a806e81f302947de40c5818a2712032c23100c903d6052813a819f017c02580ce80bb020402581cf00b90096012834081e7009422f40f1804a0eea077c025112903ae01283a4801f27ac00740e5857e003a071c487001d0386198800e81bb00941df40b5804a02d206dc0251349) (q (ReplayFast.packedGroup 4 0xdc45bb40038006001c00280098096007a002c3710081000e0018013008e00244dd92dd0029000e0028f7500050026023808300250016000800d000a0314025800d018a004c1e68804800704dc0014005800a00d4037872b0a7201a409b8009001608d400e40099a1a17745214007803202040068013000e009400980810012249c04540098a86036c05280a90966020400d861306261a0404e4007801200640358007000a008200dc08100360cca010c009003201ac04080130596008493f802680430204189863f054e1bec24186150a8603ba003c00d000e0dec014400980020064011802b010200340098009004201841de802c8043020401a84b301b649da004c023003200ac040800d001217240518021005e0184048809a805f020401a84b320761cb41ad91cf044a01f4371803c8043008c00c802b0102004c1de807d044a0d6c41e400980460064015808100420ef403e84b500760022016c081001a238c04d402b8102003400980bb004b249c01440238032020402580218102007e2888012803300340158081014a00644b280128037019c3784019896602a2006c00d0026006400d805b02520c4c241814510061aa437e873b02ca058c50b84af096203a41f381c70d1a01cc01b803902d2334200dc371008500661c6800d00b6) (ReplayFast.packedGroup 2 0x88001002e001a000c0030092000405d8044800300140088003001202ac00080bd0a6a189c007847d02061fe2004c04900ca01d2002c0110019000e00880170026001400180930069000e00280030002029405484b3000e0024430809f03ed002695e8006800b001400680fb000d0016003800d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33606 : (runProg 6 (evenMask 217) (s33606,get4 s33606 0) p33606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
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
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [57] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h40 h43 h46 h54 h61 h63 h64 h76 h84 h91 h94 h104 h106 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33606 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4210,Z7149,(R u1 Z5 1)⟩,⟨Z811,(R Z5204 u117 117),Z811,Z811⟩,⟨Z1821,(R Z5614 u106 106),Z1821,Z1821⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6348,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4372,Z7300,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R Z5322 u91 91),Z1044,Z1044⟩,⟨Z2083,Z5732,Z2083,Z2083⟩,⟨Z3333,Z6614,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z398 1),(R Z4583 u106 106),(R (R Z7752 u28 28) u116 116),(R u1 Z398 1)⟩,⟨(R u84 Z1221 84),Z5409,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2345 u110 110),Z5898,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3593,Z6782,Z3593,Z3593⟩⟩,⟨⟨Z635,Z4946,Z635,Z635⟩,⟨(R u63 (R u31 Z1572 31) 63),(R Z5500 u91 91),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨Z2651,(R (R Z6150 u40 40) u104 104),Z2651,Z2651⟩,⟨Z3823,Z6940,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4264,Z7191,(R u65 Z27 65)⟩,⟨Z864,Z5236,Z864,Z864⟩,⟨(R (R Z1869 u104 104) u116 116),Z5641,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z2954 121),Z6400,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z270,Z4416,(R Z7449 u28 28),Z270⟩,⟨Z1088,(R Z5342 u106 106),Z1088,Z1088⟩,⟨(R Z2162 u46 46),(R Z5765 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3385,Z6664,Z3385,Z3385⟩⟩,⟨⟨Z450,Z4656,Z7800,Z450⟩,⟨(R u121 Z1268 121),(R Z5432 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5990 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3651,Z6817,Z3651,Z3651⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4971,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5527,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2671,Z6190,Z2671,Z2671⟩,⟨Z3861,(R Z7043 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4303,Z7234,(R u1 Z43 1)⟩,⟨(R u84 Z906 84),Z5263,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1921 u117 117),(R (R Z5668 u106 106) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6456 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4463,Z7561,(R u7 Z317 7)⟩,⟨(R Z1128 u94 94),Z5361,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z5786 u106 106),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3458,Z6706,Z3458,Z3458⟩⟩,⟨⟨(R u43 (R u12 Z497 12) 43),Z4688,(R Z7828 u116 116),(R u43 (R u12 Z497 12) 43)⟩,⟨(R Z1337 u94 94),(R Z5451 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u57 Z2509 57),Z6054,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3722,Z6865,Z3722,Z3722⟩⟩,⟨⟨(R u7 Z720 7),(R Z5014 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1735,Z5564,Z1735,Z1735⟩,⟨(R (R Z2743 u54 54) u61 61),Z6236,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3883,Z7064,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4338 u91 91),(R Z7276 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z998 84),(R Z5294 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1975 u110 110),(R Z5698 u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6532,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z334,Z4547,(R Z7648 u28 28),Z334⟩,⟨(R u71 Z1174 71),Z5390,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z5838,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3527,Z6745,Z3527,Z3527⟩⟩,⟨⟨(R u12 Z564 12),Z4724,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1464,(R Z5481 u91 91),Z1464,Z1464⟩,⟨(R Z2585 u54 54),Z6112,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3782,Z6897,Z3782,Z3782⟩⟩,⟨⟨(R u12 Z775 12),(R Z5043 u117 117),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u43 Z1767 43),Z5592,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u63 Z2839 63),Z6296,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R Z4082 u106 106),(R (R Z7090 u40 40) u104 104),(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4216 u106 106),(R (R Z7158 u40 40) u104 104),(R u1 Z15 1)⟩,⟨(R u1 Z828 1),(R Z5210 u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1828,Z5627,Z1828,Z1828⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6358,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4384 u106 106),Z7332,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,Z5327,Z1051,Z1051⟩,⟨(R u57 Z2093 57),Z5738,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3351,Z6632,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z418 65),Z4624,(R Z7758 u28 28),(R u65 Z418 65)⟩,⟨(R u84 Z1226 84),Z5415,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u43 Z2402 43),Z5930,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3611,Z6789,Z3611,Z3611⟩⟩,⟨⟨Z647,Z4950,Z647,Z647⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5506 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2657,Z6158,Z2657,Z2657⟩,⟨Z3829,Z6978,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4274 u106 106),Z7198,(R u65 Z31 65)⟩,⟨(R Z885 u20 20),Z5244,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1879,(R Z5647 u117 117),Z1879,Z1879⟩,⟨(R u121 Z2958 121),Z6422,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z290,(R Z4430 u106 106),(R (R Z7463 u40 40) u104 104),Z290⟩,⟨(R (R Z1102 u30 30) u54 54),Z5347,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u43 Z2198 43),(R (R Z5770 u106 106) u117 117),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3433,(R (R Z6676 u40 40) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u12 Z456 12),Z4666,(R (R Z7809 u40 40) u104 104),(R u12 Z456 12)⟩,⟨(R u121 Z1280 121),(R Z5437 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2454,(R (R Z6010 u40 40) u104 104),Z2454,Z2454⟩,⟨Z3675,Z6823,Z3675,Z3675⟩⟩,⟨⟨Z689,Z4976,Z689,Z689⟩,⟨(R u65 Z1700 65),Z5534,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2678,Z6202,Z2678,Z2678⟩,⟨Z3866,Z7050,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4308,(R Z7246 u116 116),(R u65 Z64 65)⟩,⟨Z910,(R Z5269 u106 106),Z910,Z910⟩,⟨Z1931,Z5682,Z1931,Z1931⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R Z6476 u40 40) u104 104),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4476 u106 106),(R Z7594 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),Z5367,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2254,Z5820,Z2254,Z2254⟩,⟨Z3489,Z6715,Z3489,Z3489⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4698,(R (R (R Z7835 u40 40) u104 104) u116 116),(R (R Z541 u76 76) u107 107)⟩,⟨(R u31 Z1353 31),(R Z5457 u91 91),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R u57 Z2524 57),(R Z6064 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3738,(R (R Z6874 u40 40) u104 104),Z3738,Z3738⟩⟩,⟨⟨(R u71 Z733 71),(R Z5018 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1744,Z5570,Z1744,Z1744⟩,⟨(R u126 Z2813 126),Z6248,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z3914 u91 91),Z7071,(R Z3914 u91 91),(R Z3914 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4343 u91 91),Z7280,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1004 84),Z5301,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1992 7),(R Z5703 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z6548 u28 28),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4562 u106 106),(R (R (R Z7692 u28 28) u40 40) u104 104),(R u7 Z339 7)⟩,⟨Z1197,Z5394,Z1197,Z1197⟩,⟨Z2308,(R Z5848 u117 117),Z2308,Z2308⟩,⟨Z3545,Z6756,Z3545,Z3545⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4927 u106 106),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5485 u91 91),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R Z2610 u116 116),Z6120,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3789,Z6905,Z3789,Z3789⟩⟩,⟨⟨Z787,Z5048,Z787,Z787⟩,⟨Z1788,(R Z5598 u106 106),Z1788,Z1788⟩,⟨(R (R Z2872 u117 117) u127 127),Z6308,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4092,Z7104,Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4246,(R (R (R Z7165 u40 40) u104 104) u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z5215 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1838,Z5632,Z1838,Z1838⟩,⟨(R u57 Z2946 57),Z6370,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z261,Z4400,(R Z7361 u28 28),Z261⟩,⟨(R Z1072 u117 117),Z5332,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2126 121),Z5744,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3359,Z6644,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z427 65),(R Z4636 u117 117),(R (R (R Z7762 u28 28) u40 40) u104 104),(R u65 Z427 65)⟩,⟨Z1235,(R (R Z5421 u91 91) u106 106),Z1235,Z1235⟩,⟨(R u63 Z2411 63),Z5962,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3620,Z6795,Z3620,Z3620⟩⟩,⟨⟨Z652,(R (R Z4956 u91 91) u106 106),Z652,Z652⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5513,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R Z2661 u116 116),Z6166,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3837,(R Z6998 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z35,Z4286,Z7204,Z35⟩,⟨(R u84 Z894 84),Z5250,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1894,Z5655,Z1894,Z1894⟩,⟨(R u121 Z2962 121),(R (R Z6432 u40 40) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z294,Z4444,Z7518,Z294⟩,⟨Z1112,Z5352,Z1112,Z1112⟩,⟨(R (R u43 Z2213 43) u59 59),(R (R Z5775 u106 106) u117 117),(R (R u43 Z2213 43) u59 59),(R (R u43 Z2213 43) u59 59)⟩,⟨Z3443,(R (R Z6686 u40 40) u104 104),Z3443,Z3443⟩⟩,⟨⟨Z483,Z4675,(R Z7815 u116 116),Z483⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5441 u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6028,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3710,(R Z6844 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4984,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1712,(R Z5545 u106 106),Z1712,Z1712⟩,⟨(R Z2690 u20 20),(R (R Z6214 u40 40) u104 104),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3875,Z7054,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4318 u91 91),(R Z7253 u28 28),(R u65 Z68 65)⟩,⟨Z935,(R (R Z5273 u106 106) u117 117),Z935,Z935⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5688,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z6496 u28 28),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4531,Z7612,(R u71 Z326 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5371,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u12 Z2258 12),Z5825,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3500,Z6724,Z3500,Z3500⟩⟩,⟨⟨(R u12 Z548 12),Z4703,(R (R (R Z7844 u40 40) u104 104) u116 116),(R u12 Z548 12)⟩,⟨Z1433,(R Z5462 u91 91),Z1433,Z1433⟩,⟨(R u121 Z2542 121),(R (R Z6082 u40 40) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3759,Z6884,Z3759,Z3759⟩⟩,⟨⟨(R u71 Z746 71),(R Z5032 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,Z5578,Z1757,Z1757⟩,⟨(R Z2821 u117 117),Z6268,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4056,(R (R Z7077 u40 40) u104 104),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4351 u91 91),Z7287,(R u12 Z159 12)⟩,⟨(R u84 Z1013 84),(R Z5313 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1997 7),(R Z5711 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3319,(R Z6560 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z362 71),(R Z4566 u106 106),(R (R Z7723 u40 40) u104 104),(R u71 Z362 71)⟩,⟨Z1206,(R Z5399 u117 117),Z1206,Z1206⟩,⟨(R (R Z2318 u46 46) u61 61),Z5855,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3563,Z6760,Z3563,Z3563⟩⟩,⟨⟨Z621,(R Z4933 u117 117),Z621,Z621⟩,⟨(R u63 (R u31 Z1560 31) 63),(R (R Z5490 u91 91) u117 117),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2619,Z6128,Z2619,Z2619⟩,⟨Z3799,Z6917,Z3799,Z3799⟩⟩,⟨⟨Z799,(R Z5193 u91 91),Z799,Z799⟩,⟨Z1803,Z5603,Z1803,Z1803⟩,⟨(R Z2876 u127 127),Z6320,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4106 u117 117),Z7114,(R Z4106 u117 117),(R Z4106 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4255 u91 91),(R Z7172 u116 116),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),Z5227,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1859,Z5636,Z1859,Z1859⟩,⟨(R u121 Z2950 121),(R (R Z6384 u40 40) u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z265,(R Z4408 u117 117),(R Z7413 u28 28),Z265⟩,⟨Z1076,Z5337,Z1076,Z1076⟩,⟨(R Z2157 u46 46),(R Z5761 u106 106),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3376,Z6652,Z3376,Z3376⟩⟩,⟨⟨Z436,Z4643,(R Z7767 u28 28),Z436⟩,⟨(R u57 Z1245 57),(R Z5426 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2429,Z5978,Z2429,Z2429⟩,⟨Z3642,(R Z6808 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z663,(R Z4961 u91 91),Z663,Z663⟩,⟨(R u1 Z1666 1),(R Z5517 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,Z6176,Z2665,Z2665⟩,⟨Z3854,Z7039,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4292,Z7223,(R u1 Z39 1)⟩,⟨(R u84 Z902 84),(R Z5258 u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1902,(R Z5664 u106 106),Z1902,Z1902⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6446,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z298,(R Z4453 u117 117),(R (R Z7541 u40 40) u104 104),Z298⟩,⟨(R Z1123 u94 94),Z5357,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u43 Z2245 43),(R Z5780 u106 106),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3451,Z6692,Z3451,Z3451⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4683,(R (R Z7823 u40 40) u104 104),(R (R Z490 u76 76) u106 106)⟩,⟨Z1316,(R Z5447 u91 91),Z1316,Z1316⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6044,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3716,(R (R Z6858 u40 40) u104 104),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z710 7),Z5005,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,Z5559,Z1724,Z1724⟩,⟨Z2735,Z6224,Z2735,Z2735⟩,⟨Z3879,(R Z7058 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z87,(R Z4328 u91 91),(R (R Z7267 u40 40) u104 104),Z87⟩,⟨(R u84 Z947 84),Z5287,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1969,Z5693,Z1969,Z1969⟩,⟨(R Z3120 u128 128),(R (R Z6514 u40 40) u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4539 u117 117),(R (R Z7624 u40 40) u104 104),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R Z5377 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2285,Z5830,Z2285,Z2285⟩,⟨Z3517,Z6737,Z3517,Z3517⟩⟩,⟨⟨(R u12 Z555 12),(R Z4715 u117 117),(R Z7849 u116 116),(R u12 Z555 12)⟩,⟨Z1447,(R (R Z5468 u91 91) u106 106),Z1447,Z1447⟩,⟨Z2560,Z6102,Z2560,Z2560⟩,⟨Z3775,Z6889,Z3775,Z3775⟩⟩,⟨⟨(R u12 Z764 12),Z5037,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R Z1762 u106 106),Z5587,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2829,Z6281,Z2829,Z2829⟩,⟨(R Z4064 u91 91),Z7081,(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4362 u91 91),Z7293,(R u84 Z186 84)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5317 u91 91) u106 106),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2021 71),Z5725,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3325,(R Z6568 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4575 u106 106) u117 117),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u71 Z368 71)⟩,⟨(R u84 Z1215 84),(R Z5404 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2334,(R Z5864 u117 117),Z2334,Z2334⟩,⟨Z3569,Z6772,Z3569,Z3569⟩⟩,⟨⟨Z628,Z4939,Z628,Z628⟩,⟨(R u31 Z1565 31),(R (R Z5495 u91 91) u117 117),(R u31 Z1565 31),(R u31 Z1565 31)⟩,⟨Z2626,Z6140,Z2626,Z2626⟩,⟨Z3805,Z6925,Z3805,Z3805⟩⟩,⟨⟨(R Z806 u76 76),Z5200,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1816 u107 107),(R Z5610 u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R Z6332 u40 40) u104 104),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨Z4116,(R Z7133 u28 28),Z4116,Z4116⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4212,(R (R Z7153 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z5206,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,(R Z5615 u106 106),Z1822,Z1822⟩,⟨(R (R Z2926 u116 116) u128 128),Z6352,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4374,Z7308,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R (R Z5323 u91 91) u117 117),Z1046,Z1046⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z5734 u117 117),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3335,Z6616,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z404 1),(R Z4584 u106 106),(R Z7753 u28 28),(R u1 Z404 1)⟩,⟨Z1223,Z5410,Z1223,Z1223⟩,⟨(R Z2346 u110 110),Z5906,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3594,(R Z6783 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z641,Z4947,Z641,Z641⟩,⟨(R u31 Z1574 31),(R Z5501 u91 91),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2652,(R (R Z6152 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3826,Z6955,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4266,(R Z7192 u28 28),(R u65 Z28 65)⟩,⟨Z869,(R Z5237 u106 106),Z869,Z869⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5643 u117 117),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 Z2955 121),Z6404,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z272,Z4422,(R Z7450 u28 28),Z272⟩,⟨(R (R Z1098 u30 30) u54 54),Z5344,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u43 Z2190 43),(R Z5766 u106 106),(R u43 Z2190 43),(R u43 Z2190 43)⟩,⟨Z3386,Z6669,Z3386,Z3386⟩⟩,⟨⟨(R u12 Z452 12),(R Z4658 u117 117),(R (R Z7803 u40 40) u104 104),(R u12 Z452 12)⟩,⟨(R u121 Z1270 121),(R (R Z5433 u91 91) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2451 u127 127),(R Z5992 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3661,Z6818,Z3661,Z3661⟩⟩,⟨⟨Z679,Z4972,Z679,Z679⟩,⟨(R u65 Z1694 65),(R Z5528 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2672,Z6192,Z2672,Z2672⟩,⟨Z3862,Z7047,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4304,Z7235,(R u1 Z45 1)⟩,⟨Z907,(R Z5264 u117 117),Z907,Z907⟩,⟨(R Z1922 u117 117),(R Z5669 u106 106),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6468,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4464,(R Z7590 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R Z5363 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z5817,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3469,Z6708,Z3469,Z3469⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),(R Z4694 u117 117),Z7829,(R u43 (R u12 Z500 12) 43)⟩,⟨(R Z1339 u94 94),(R Z5452 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u57 Z2512 57),Z6056,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3733,Z6866,Z3733,Z3733⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5015 u106 106),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1736,Z5566,Z1736,Z1736⟩,⟨(R (R Z2744 u54 54) u61 61),Z6240,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3884,Z7067,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4339 u91 91),Z7277,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z999 84),Z5296,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5699,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u126 Z3197 126),(R Z6538 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4548,(R Z7651 u28 28),(R u7 Z335 7)⟩,⟨(R Z1177 u95 95),Z5391,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5839 u117 117),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3528,Z6751,Z3528,Z3528⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4921,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5482 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2596,Z6114,Z2596,Z2596⟩,⟨Z3783,Z6900,Z3783,Z3783⟩⟩,⟨⟨(R u12 Z776 12),Z5044,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u43 Z1773 43),(R Z5594 u117 117),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u63 Z2840 63),Z6298,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨(R Z4083 u106 106),Z7092,(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4239 u117 117),Z7159,(R u1 Z16 1)⟩,⟨(R u1 Z830 1),(R Z5211 u91 91),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1832,(R Z5628 u117 117),Z1832,Z1832⟩,⟨(R u57 Z2935 57),Z6360,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4390,(R Z7333 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,Z5328,Z1054,Z1054⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z5739 u117 117),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3352,(R (R Z6634 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z421 65),Z4628,(R (R (R Z7759 u28 28) u40 40) u104 104),(R u65 Z421 65)⟩,⟨(R u84 Z1227 84),(R Z5418 u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u63 Z2404 63),(R (R Z5934 u40 40) u104 104),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3613,Z6790,Z3613,Z3613⟩⟩,⟨⟨Z649,(R Z4952 u91 91),Z649,Z649⟩,⟨Z1649,Z5509,Z1649,Z1649⟩,⟨Z2658,Z6160,Z2658,Z2658⟩,⟨Z3830,Z6988,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4275 u106 106),Z7199,(R u65 Z32 65)⟩,⟨(R Z887 u20 20),Z5245,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1885,(R Z5648 u117 117),Z1885,Z1885⟩,⟨(R u121 Z2959 121),Z6424,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z291,(R Z4432 u106 106),(R (R Z7469 u40 40) u104 104),Z291⟩,⟨Z1103,(R Z5348 u117 117),Z1103,Z1103⟩,⟨(R u43 Z2207 43),(R Z5771 u106 106),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3437,(R (R Z6680 u40 40) u104 104),Z3437,Z3437⟩⟩,⟨⟨Z459,Z4667,(R (R (R Z7810 u40 40) u104 104) u116 116),Z459⟩,⟨(R Z1282 u91 91),(R Z5438 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z6012 u40 40) u104 104),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3677,Z6832,Z3677,Z3677⟩⟩,⟨⟨(R Z700 u110 110),Z4977,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1701 65),Z5540,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2680,Z6204,Z2680,Z2680⟩,⟨Z3868,(R Z7051 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4314 u91 91),(R Z7249 u28 28),(R u65 Z65 65)⟩,⟨Z915,(R Z5270 u106 106),Z915,Z915⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5683 u117 117),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z3071,Z6484,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z322 71),(R Z4498 u117 117),(R (R Z7595 u28 28) u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),Z5368,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u12 Z2255 12),Z5821,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3491,Z6717,Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4699,Z7837,(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u31 Z1358 31),(R Z5458 u91 91),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u57 Z2525 57),Z6072,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3739,(R (R Z6875 u40 40) u104 104),Z3739,Z3739⟩⟩,⟨⟨(R u71 Z736 71),(R Z5019 u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1750,(R Z5573 u117 117),Z1750,Z1750⟩,⟨(R u126 Z2815 126),Z6252,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3947,(R Z7072 u28 28),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4344 u91 91),(R (R Z7283 u40 40) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1007 84),Z5305,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1993 7),Z5705,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R (R Z6550 u28 28) u40 40) u104 104),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4563 u106 106),(R Z7693 u28 28),(R u7 Z340 7)⟩,⟨Z1198,Z5395,Z1198,Z1198⟩,⟨Z2310,Z5850,Z2310,Z2310⟩,⟨Z3546,Z6757,Z3546,Z3546⟩⟩,⟨⟨Z599,Z4930,Z599,Z599⟩,⟨(R Z1498 u94 94),(R Z5486 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2611,Z6122,Z2611,Z2611⟩,⟨Z3793,Z6906,Z3793,Z3793⟩⟩,⟨⟨Z788,(R Z5051 u117 117),Z788,Z788⟩,⟨Z1792,Z5600,Z1792,Z1792⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6310 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4094,Z7107,Z4094,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4247,(R (R Z7166 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R (R Z5218 u91 91) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1846,Z5633,Z1846,Z1846⟩,⟨(R u57 Z2947 57),Z6376,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z262,Z4404,(R (R Z7372 u40 40) u104 104),Z262⟩,⟨(R Z1073 u117 117),Z5333,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u121 Z2128 121),Z5745,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3372,(R Z6646 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z428 65),Z4640,(R (R Z7764 u28 28) u116 116),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z5423 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u63 (R u43 Z2413 43) 63),Z5964,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3621,Z6799,Z3621,Z3621⟩⟩,⟨⟨Z653,(R Z4958 u91 91),Z653,Z653⟩,⟨(R (R Z1658 u94 94) u128 128),Z5514,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2662 u116 116),Z6168,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3839,(R (R Z7011 u40 40) u104 104),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4288,Z7207,(R u1 Z36 1)⟩,⟨Z897,Z5253,Z897,Z897⟩,⟨Z1897,Z5656,Z1897,Z1897⟩,⟨(R u121 Z2963 121),Z6440,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z295,Z4446,(R (R (R Z7526 u28 28) u40 40) u104 104),Z295⟩,⟨Z1114,(R Z5353 u106 106),Z1114,Z1114⟩,⟨Z2242,(R Z5776 u106 106),Z2242,Z2242⟩,⟨Z3445,(R (R Z6688 u40 40) u104 104),Z3445,Z3445⟩⟩,⟨⟨(R Z487 u76 76),(R Z4679 u117 117),(R (R Z7818 u40 40) u104 104),(R Z487 u76 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5443 u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2487,Z6032,Z2487,Z2487⟩,⟨Z3712,(R Z6845 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4989,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1714,(R (R Z5547 u106 106) u117 117),Z1714,Z1714⟩,⟨(R Z2691 u20 20),(R (R Z6216 u40 40) u104 104),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3876,Z7055,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4319 u91 91),(R Z7254 u28 28),(R u65 Z69 65)⟩,⟨(R Z938 u20 20),(R Z5274 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1956,(R Z5689 u117 117),Z1956,Z1956⟩,⟨Z3107,Z6506,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z327 71),Z4532,(R Z7621 u116 116),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z5374 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2259,Z5826,Z2259,Z2259⟩,⟨Z3501,(R (R Z6726 u40 40) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u12 Z550 12),Z4704,(R (R Z7845 u40 40) u104 104),(R u12 Z550 12)⟩,⟨(R u84 Z1435 84),(R (R Z5465 u91 91) u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2547 121),(R (R Z6084 u40 40) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3760,Z6885,Z3760,Z3760⟩⟩,⟨⟨(R u71 Z749 71),Z5033,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1759 u106 106),(R Z5581 u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2825,Z6270,Z2825,Z2825⟩,⟨Z4058,Z7078,Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4352 u91 91),(R Z7288 u116 116),(R Z164 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5314 u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2016 71),(R (R Z5713 u106 106) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3321,(R (R Z6562 u28 28) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z363 71),(R Z4567 u106 106),(R (R Z7724 u40 40) u104 104),(R u71 Z363 71)⟩,⟨(R Z1207 u20 20),Z5400,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5857 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3564,Z6761,Z3564,Z3564⟩⟩,⟨⟨Z623,Z4935,Z623,Z623⟩,⟨(R u63 (R u31 Z1562 31) 63),(R Z5491 u91 91),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨Z2620,(R Z6130 u28 28),Z2620,Z2620⟩,⟨Z3800,Z6918,Z3800,Z3800⟩⟩,⟨⟨Z800,Z5195,Z800,Z800⟩,⟨(R Z1813 u107 107),(R Z5604 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6324,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4108 u117 117),(R (R Z7123 u40 40) u104 104),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4256 u91 91),Z7173,(R u65 Z24 65)⟩,⟨(R u65 Z854 65),(R Z5231 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5638,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z2951 121),Z6392,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z267,Z4412,Z7420,Z267⟩,⟨Z1077,Z5338,Z1077,Z1077⟩,⟨(R Z2159 u46 46),(R Z5762 u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3378,(R (R Z6654 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z440,Z4644,(R (R Z7768 u28 28) u116 116),Z440⟩,⟨(R u57 Z1248 57),(R (R Z5427 u91 91) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2431,Z5980,Z2431,Z2431⟩,⟨Z3644,Z6811,Z3644,Z3644⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4963 u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z5518,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2667,Z6180,Z2667,Z2667⟩,⟨Z3858,Z7040,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4298 u117 117),Z7224,(R u1 Z40 1)⟩,⟨(R u84 Z903 84),Z5260,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1908,(R Z5665 u106 106),Z1908,Z1908⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6448,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4456 u117 117),Z7543,(R u7 Z305 7)⟩,⟨(R Z1124 u94 94),Z5358,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z5781 u106 106),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3454,(R Z6694 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R Z491 u106 106),Z4684,(R (R Z7824 u40 40) u104 104),(R Z491 u106 106)⟩,⟨Z1317,(R Z5448 u91 91),Z1317,Z1317⟩,⟨(R (R Z2505 u104 104) u128 128),Z6046,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3718,(R Z6861 u116 116),Z3718,Z3718⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z5006,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1726,Z5561,Z1726,Z1726⟩,⟨Z2738,(R Z6226 u116 116),Z2738,Z2738⟩,⟨Z3880,Z7061,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4330 u91 91) u106 106),(R Z7270 u116 116),Z88⟩,⟨(R u84 Z950 84),(R Z5288 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5694 u117 117),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z6516 u40 40) u104 104),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4543,Z7629,(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R (R Z5378 u106 106) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5832 u117 117),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3519,(R Z6738 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u12 Z557 12),(R Z4716 u117 117),Z7850,(R u12 Z557 12)⟩,⟨(R u31 Z1458 31),(R (R (R Z5469 u91 91) u106 106) u117 117),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2576,Z6104,Z2576,Z2576⟩,⟨Z3776,Z6894,Z3776,Z3776⟩⟩,⟨⟨(R u12 Z770 12),(R Z5038 u117 117),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1763 u106 106),(R Z5588 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u63 Z2830 63),Z6284,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4068,Z7083,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4363 u91 91),Z7295,(R Z189 u76 76)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5319 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2022 71),(R Z5728 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3326,Z6602,Z3326,Z3326⟩⟩,⟨⟨Z387,(R (R Z4576 u106 106) u117 117),(R (R (R Z7749 u28 28) u40 40) u104 104),Z387⟩,⟨Z1217,Z5405,Z1217,Z1217⟩,⟨Z2336,Z5866,Z2336,Z2336⟩,⟨Z3570,Z6773,Z3570,Z3570⟩⟩,⟨⟨Z629,(R Z4942 u106 106),Z629,Z629⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5496 u91 91),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2632,Z6142,Z2632,Z2632⟩,⟨Z3806,Z6931,Z3806,Z3806⟩⟩,⟨⟨(R Z807 u76 76),Z5201,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1817 u107 107),(R Z5611 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6340,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨Z4192,(R Z7134 u28 28),Z4192,Z4192⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4214 u106 106),Z7154,(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z5208 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1826,Z5625,Z1826,Z1826⟩,⟨(R (R Z2928 u104 104) u128 128),Z6354,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4376,Z7309,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1047,(R Z5324 u91 91),Z1047,Z1047⟩,⟨(R u57 Z2089 57),Z5735,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3337,Z6620,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z405 1),Z4622,(R (R (R Z7754 u28 28) u40 40) u104 104),(R u1 Z405 1)⟩,⟨Z1224,(R Z5412 u117 117),Z1224,Z1224⟩,⟨Z2347,Z5910,Z2347,Z2347⟩,⟨Z3595,Z6786,Z3595,Z3595⟩⟩,⟨⟨Z644,(R Z4948 u117 117),Z644,Z644⟩,⟨Z1606,(R (R Z5503 u91 91) u117 117),Z1606,Z1606⟩,⟨Z2655,Z6154,Z2655,Z2655⟩,⟨Z3827,Z6971,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4268,Z7195,(R u65 Z29 65)⟩,⟨Z881,Z5239,Z881,Z881⟩,⟨Z1871,Z5644,Z1871,Z1871⟩,⟨(R u121 Z2956 121),Z6408,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z287,Z4424,(R (R Z7451 u28 28) u116 116),Z287⟩,⟨(R (R Z1100 u30 30) u54 54),Z5345,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u43 Z2194 43),(R Z5768 u106 106),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3388,Z6672,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z453 12),Z4664,(R Z7806 u116 116),(R u12 Z453 12)⟩,⟨(R u121 Z1271 121),(R Z5435 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6004,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3663,Z6821,Z3663,Z3663⟩⟩,⟨⟨Z680,Z4973,Z680,Z680⟩,⟨(R u65 Z1695 65),Z5530,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2674,(R Z6194 u28 28),Z2674,Z2674⟩,⟨Z3863,(R (R Z7048 u40 40) u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4306,(R Z7236 u116 116),(R u65 Z62 65)⟩,⟨Z908,Z5265,Z908,Z908⟩,⟨(R Z1923 u117 117),(R Z5670 u106 106),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6472,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4472,(R (R (R Z7592 u28 28) u40 40) u104 104),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),Z5365,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z5818,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3471,(R Z6710 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R Z4695 u117 117),(R Z7832 u116 116),(R u43 (R u12 Z503 12) 43)⟩,⟨(R Z1340 u94 94),(R (R Z5454 u91 91) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u57 Z2516 57),Z6058,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3735,Z6868,Z3735,Z3735⟩⟩,⟨⟨(R u7 Z723 7),(R Z5016 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1739,(R Z5568 u117 117),Z1739,Z1739⟩,⟨(R u126 Z2809 126),Z6244,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3885,Z7069,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4340 u91 91),(R (R Z7278 u40 40) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1001 84),Z5298,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1977,Z5700,Z1977,Z1977⟩,⟨(R u126 Z3204 126),(R Z6542 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4559 u106 106),(R (R Z7662 u40 40) u104 104),(R u7 Z336 7)⟩,⟨Z1182,Z5392,Z1182,Z1182⟩,⟨(R (R Z2294 u76 76) u106 106),Z5841,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3531,Z6753,Z3531,Z3531⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4922 u91 91),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5483 u91 91),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R Z2607 u116 116),Z6116,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3784,Z6901,Z3784,Z3784⟩⟩,⟨⟨(R u12 Z777 12),Z5045,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u43 Z1779 43),Z5595,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2857,Z6300,Z2857,Z2857⟩,⟨(R Z4084 u106 106),Z7095,(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4240 u117 117),(R (R Z7163 u40 40) u104 104),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R (R Z5212 u91 91) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,Z5629,Z1833,Z1833⟩,⟨(R u57 Z2936 57),(R Z6362 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4392,(R (R (R Z7357 u28 28) u40 40) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1060,Z5329,Z1060,Z1060⟩,⟨(R u57 Z2100 57),Z5740,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3353,(R (R Z6636 u40 40) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z422 65),Z4631,(R (R (R Z7760 u28 28) u40 40) u104 104),(R u65 Z422 65)⟩,⟨Z1228,(R Z5419 u91 91),Z1228,Z1228⟩,⟨(R u63 (R u43 Z2407 43) 63),Z5942,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3615,(R Z6791 u116 116),Z3615,Z3615⟩⟩,⟨⟨Z650,(R Z4953 u91 91),Z650,Z650⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z5510,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨Z2659,(R Z6162 u116 116),Z2659,Z2659⟩,⟨Z3833,(R (R (R Z6996 u28 28) u40 40) u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4276 u106 106),(R Z7200 u116 116),(R u65 Z33 65)⟩,⟨(R u84 Z891 84),Z5247,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1888,Z5650,Z1888,Z1888⟩,⟨(R u121 Z2960 121),Z6428,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z292,Z4437,(R (R Z7482 u40 40) u104 104),Z292⟩,⟨Z1105,Z5349,Z1105,Z1105⟩,⟨(R (R u43 Z2210 43) u59 59),(R Z5772 u106 106),(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨Z3439,(R (R (R Z6682 u40 40) u104 104) u116 116),Z3439,Z3439⟩⟩,⟨⟨Z460,Z4668,Z7812,Z460⟩,⟨Z1288,(R (R Z5439 u91 91) u117 117),Z1288,Z1288⟩,⟨(R (R Z2477 u46 46) u64 64),Z6016,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3707,(R (R Z6834 u40 40) u104 104),Z3707,Z3707⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4981 u106 106),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),(R Z5543 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2683,Z6208,Z2683,Z2683⟩,⟨Z3873,Z7052,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4315 u91 91),(R Z7250 u28 28),(R u65 Z66 65)⟩,⟨Z917,(R Z5271 u106 106),Z917,Z917⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5684,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R Z3092 u59 59) u64 64),(R Z6486 u116 116),(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4506,(R Z7596 u28 28),(R u71 Z324 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5369 u117 117),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2256,Z5823,Z2256,Z2256⟩,⟨Z3496,Z6719,Z3496,Z3496⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4700,Z7841,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z5459 u91 91),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R u121 Z2535 121),Z6076,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3756,(R (R (R Z6876 u40 40) u104 104) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z740 71),Z5030,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1751,Z5574,Z1751,Z1751⟩,⟨(R u126 Z2816 126),(R Z6256 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3966,Z7075,Z3966,Z3966⟩⟩⟩,⟨⟨⟨Z141,(R Z4346 u91 91),(R (R Z7284 u40 40) u104 104),Z141⟩,⟨(R u84 Z1008 84),(R Z5308 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1995 7),(R Z5709 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3317,(R (R (R Z6552 u28 28) u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z342 7),(R Z4564 u106 106),(R (R Z7707 u40 40) u104 104),(R u7 Z342 7)⟩,⟨(R Z1203 u20 20),Z5397,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2313,(R Z5853 u117 117),Z2313,Z2313⟩,⟨Z3547,Z6758,Z3547,Z3547⟩⟩,⟨⟨Z609,Z4931,Z609,Z609⟩,⟨(R u31 Z1554 31),(R Z5488 u91 91),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R Z2612 u116 116),Z6124,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3794,(R (R Z6912 u40 40) u104 104),Z3794,Z3794⟩⟩,⟨⟨Z794,(R Z5052 u117 117),Z794,Z794⟩,⟨Z1794,Z5601,Z1794,Z1794⟩,⟨(R Z2874 u117 117),(R Z6312 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4098,(R Z7108 u28 28),Z4098,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4248,Z7167,(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z5220 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1848,(R Z5634 u117 117),Z1848,Z1848⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z6380,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨Z263,(R Z4405 u117 117),(R Z7375 u116 116),Z263⟩,⟨(R Z1074 u117 117),Z5334,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2140,(R Z5748 u117 117),Z2140,Z2140⟩,⟨Z3373,(R Z6648 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z430 65),Z4641,(R Z7765 u28 28),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5424 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u63 (R u43 Z2418 43) 63),Z5968,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨Z3632,(R (R Z6801 u40 40) u104 104),Z3632,Z3632⟩⟩,⟨⟨Z654,(R Z4959 u91 91),Z654,Z654⟩,⟨Z1659,Z5515,Z1659,Z1659⟩,⟨(R Z2663 u116 116),Z6172,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3840,Z7037,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4290,(R Z7213 u116 116),(R u1 Z37 1)⟩,⟨Z899,(R Z5254 u117 117),Z899,Z899⟩,⟨Z1898,(R Z5659 u117 117),Z1898,Z1898⟩,⟨(R u121 Z2964 121),(R Z6442 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z296,Z4450,(R (R Z7529 u28 28) u116 116),Z296⟩,⟨Z1118,Z5355,Z1118,Z1118⟩,⟨(R u43 Z2243 43),(R Z5777 u106 106),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3446,Z6689,Z3446,Z3446⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4680 u117 117),(R Z7821 u116 116),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1312 u28 28),(R (R Z5444 u91 91) u106 106),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6036,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3713,(R (R Z6846 u28 28) u116 116),Z3713,Z3713⟩⟩,⟨⟨Z705,Z4999,Z705,Z705⟩,⟨Z1720,(R Z5548 u106 106),Z1720,Z1720⟩,⟨(R Z2692 u20 20),Z6218,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3877,Z7056,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4320 u91 91),(R (R Z7255 u28 28) u116 116),(R u65 Z70 65)⟩,⟨(R Z940 u20 20),(R Z5275 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1957,Z5690,Z1957,Z1957⟩,⟨(R (R Z3118 u116 116) u128 128),Z6508,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4535,Z7622,(R u71 Z328 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5375 u106 106),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u12 Z2260 12),(R Z5828 u117 117),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3505,Z6731,Z3505,Z3505⟩⟩,⟨⟨(R u12 Z551 12),(R Z4710 u117 117),(R (R (R Z7846 u40 40) u104 104) u116 116),(R u12 Z551 12)⟩,⟨(R u84 Z1438 84),(R (R Z5466 u91 91) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2548 121),Z6092,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3762,Z6886,Z3762,Z3762⟩⟩,⟨⟨(R Z754 u95 95),Z5034,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R Z1760 u106 106),(R Z5582 u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2826,Z6272,Z2826,Z2826⟩,⟨Z4060,Z7079,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4356 u91 91) u117 117),Z7289,(R u84 Z179 84)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5315 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2018 71),(R Z5714 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3322,(R (R Z6564 u28 28) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z365 71),(R Z4571 u106 106),(R (R (R Z7725 u40 40) u104 104) u116 116),(R u71 Z365 71)⟩,⟨(R u84 Z1209 84),Z5401,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5858 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3566,(R Z6762 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z625,(R Z4937 u91 91),Z625,Z625⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z5492 u91 91),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨Z2623,(R Z6132 u28 28),Z2623,Z2623⟩,⟨Z3801,Z6920,Z3801,Z3801⟩⟩,⟨⟨Z804,Z5197,Z804,Z804⟩,⟨Z1814,Z5606,Z1814,Z1814⟩,⟨Z2878,Z6328,Z2878,Z2878⟩,⟨Z4114,(R Z7130 u28 28),Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4260,Z7176,(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z5233,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1866 u104 104),(R Z5639 u117 117),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2952 121),(R Z6394 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z268,Z4413,(R (R Z7439 u40 40) u104 104),Z268⟩,⟨Z1079,Z5340,Z1079,Z1079⟩,⟨Z2160,(R Z5763 u106 106),Z2160,Z2160⟩,⟨Z3382,(R (R Z6656 u40 40) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z444 12),Z4652,(R (R Z7798 u40 40) u104 104),(R u12 Z444 12)⟩,⟨(R u57 Z1253 57),(R Z5429 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2448 u107 107) u127 127),Z5984,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3645,Z6812,Z3645,Z3645⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4964 u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1680,Z5519,Z1680,Z1680⟩,⟨Z2668,Z6184,Z2668,Z2668⟩,⟨Z3859,Z7041,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4299 u117 117),Z7227,(R u1 Z41 1)⟩,⟨(R u84 Z904 84),Z5261,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1919,(R Z5666 u106 106),Z1919,Z1919⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6450,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4458,(R (R Z7557 u40 40) u104 104),(R u7 Z306 7)⟩,⟨(R Z1126 u94 94),(R Z5359 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u43 Z2247 43),(R (R Z5783 u106 106) u117 117),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3455,(R Z6702 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),Z4686,(R (R (R Z7825 u40 40) u104 104) u116 116),(R (R Z492 u76 76) u106 106)⟩,⟨Z1328,(R Z5449 u91 91),Z1328,Z1328⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6048,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3719,Z6863,Z3719,Z3719⟩⟩,⟨⟨(R u7 Z716 7),(R Z5008 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R Z5562 u117 117),Z1729,Z1729⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6228 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3881,Z7062,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4331 u91 91) u106 106),(R (R Z7273 u40 40) u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u91 91),Z5289,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5695,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6524,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4544,Z7639,(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z5379 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z5833 u117 117),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3521,(R (R Z6743 u40 40) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u12 Z559 12),Z4722,(R Z7851 u116 116),(R u12 Z559 12)⟩,⟨(R u31 Z1459 31),(R (R Z5470 u91 91) u106 106),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R Z2581 u54 54),Z6108,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3778,Z6895,Z3778,Z3778⟩⟩,⟨⟨(R u12 Z771 12),Z5039,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1764 u106 106),Z5590,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u63 Z2833 63),(R Z6288 u116 116),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z4072,Z7084,Z4072,Z4072⟩⟩⟩,⟨⟨⟨Z194,(R Z4364 u91 91),Z7296,Z194⟩,⟨Z1023,(R Z5320 u91 91),Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z5729,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3328,(R (R Z6610 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z389 1),(R Z4580 u106 106),(R Z7750 u28 28),(R u1 Z389 1)⟩,⟨(R u84 Z1219 84),Z5406,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2342 u110 110),(R Z5869 u117 117),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3574,(R (R Z6774 u40 40) u104 104),Z3574,Z3574⟩⟩,⟨⟨Z631,Z4944,Z631,Z631⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z5497 u91 91),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R Z2634 u59 59),Z6144,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3808,Z6934,Z3808,Z3808⟩⟩,⟨⟨(R Z809 u76 76),Z5202,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1818,(R Z5612 u106 106),Z1818,Z1818⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z6342 u116 116),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,⟨(R Z4196 u91 91),(R (R Z7135 u28 28) u116 116),(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4215 u106 106),(R Z7156 u116 116),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R Z5209 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1827,Z5626,Z1827,Z1827⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6356,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4380,Z7320,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,(R Z5325 u91 91),Z1049,Z1049⟩,⟨(R u57 Z2091 57),Z5736,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3341,(R Z6622 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z415 65),Z4623,(R Z7755 u28 28),(R u65 Z415 65)⟩,⟨(R u84 Z1225 84),(R Z5413 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2401,Z5926,Z2401,Z2401⟩,⟨Z3596,(R (R Z6788 u40 40) u104 104),Z3596,Z3596⟩⟩,⟨⟨Z646,Z4949,Z646,Z646⟩,⟨(R u31 Z1614 31),(R (R Z5504 u91 91) u117 117),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2656,Z6156,Z2656,Z2656⟩,⟨Z3828,(R Z6972 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4271,(R (R Z7197 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z882,(R Z5243 u117 117),Z882,Z882⟩,⟨Z1874,Z5645,Z1874,Z1874⟩,⟨(R u121 Z2957 121),(R Z6412 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z289,Z4426,(R Z7452 u28 28),Z289⟩,⟨(R (R Z1101 u30 30) u54 54),Z5346,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u43 Z2196 43),(R Z5769 u106 106),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3390,(R (R Z6674 u40 40) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u12 Z455 12),Z4665,(R (R Z7808 u40 40) u104 104),(R u12 Z455 12)⟩,⟨(R u121 Z1279 121),(R Z5436 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6008,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3671,Z6822,Z3671,Z3671⟩⟩,⟨⟨Z683,(R Z4975 u117 117),Z683,Z683⟩,⟨(R u65 Z1698 65),(R Z5532 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2677,(R Z6196 u28 28),Z2677,Z2677⟩,⟨Z3864,Z7049,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4307,Z7244,(R u65 Z63 65)⟩,⟨Z909,Z5266,Z909,Z909⟩,⟨Z1924,Z5680,Z1924,Z1924⟩,⟨(R u121 Z3046 121),(R (R Z6474 u40 40) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4474 u106 106),(R Z7593 u28 28),(R u71 Z320 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5366,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2253,(R Z5819 u117 117),Z2253,Z2253⟩,⟨Z3488,(R Z6712 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4696 u117 117),(R (R Z7834 u40 40) u104 104),(R (R Z540 u76 76) u91 91)⟩,⟨(R u31 Z1352 31),(R Z5456 u91 91),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u57 Z2518 57),Z6060,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3737,(R (R Z6869 u40 40) u104 104),Z3737,Z3737⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R (R Z5017 u106 106) u117 117),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1741,Z5569,Z1741,Z1741⟩,⟨(R u126 Z2812 126),Z6245,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3886,Z7070,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4342 u91 91),Z7279,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1002 84),(R Z5299 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1990 7),(R Z5702 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z6544 u28 28),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4561 u106 106),Z7682,(R u7 Z337 7)⟩,⟨Z1196,(R Z5393 u117 117),Z1196,Z1196⟩,⟨Z2295,Z5845,Z2295,Z2295⟩,⟨Z3534,(R Z6754 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4926,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z5484 u91 91) u117 117),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R Z2608 u116 116),Z6118,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3786,Z6903,Z3786,Z3786⟩⟩,⟨⟨Z782,(R Z5047 u117 117),Z782,Z782⟩,⟨(R u43 Z1782 43),Z5596,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2858,Z6304,Z2858,Z2858⟩,⟨Z4091,(R (R Z7102 u40 40) u104 104),Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4244,(R (R Z7164 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z5214 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1834,Z5630,Z1834,Z1834⟩,⟨(R u57 Z2945 57),(R Z6364 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z247,Z4396,(R Z7359 u28 28),Z247⟩,⟨Z1070,(R Z5330 u106 106),Z1070,Z1070⟩,⟨(R u57 Z2102 57),Z5741,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3357,Z6638,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z424 65),Z4632,(R (R (R (R Z7761 u28 28) u40 40) u104 104) u116 116),(R u65 Z424 65)⟩,⟨Z1232,(R Z5420 u91 91),Z1232,Z1232⟩,⟨(R u63 Z2409 63),Z5958,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3619,Z6794,Z3619,Z3619⟩⟩,⟨⟨Z651,(R Z4954 u91 91),Z651,Z651⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z5511 u106 106),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R Z2660 u116 116),(R Z6164 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3835,(R Z6997 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4283,Z7203,(R u65 Z34 65)⟩,⟨(R u84 Z892 84),(R Z5248 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1893,(R Z5653 u106 106),Z1893,Z1893⟩,⟨(R u121 Z2961 121),(R (R Z6430 u40 40) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z293,Z4442,Z7508,Z293⟩,⟨Z1108,Z5350,Z1108,Z1108⟩,⟨(R (R u43 Z2212 43) u59 59),(R Z5774 u106 106),(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨Z3441,(R (R (R Z6684 u40 40) u104 104) u116 116),Z3441,Z3441⟩⟩,⟨⟨Z472,Z4674,Z7814,Z472⟩,⟨Z1296,(R Z5440 u91 91),Z1296,Z1296⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6020,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3708,(R (R (R Z6843 u28 28) u40 40) u104 104),Z3708,Z3708⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4983,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),(R Z5544 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2689 u20 20),Z6212,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3874,Z7053,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4316 u91 91),(R (R (R Z7252 u28 28) u40 40) u104 104),(R u65 Z67 65)⟩,⟨Z932,(R Z5272 u106 106),Z932,Z932⟩,⟨(R (R Z1949 u46 46) u54 54),Z5685,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),Z6492,(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4526,(R (R Z7607 u40 40) u104 104),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),Z5370,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u12 Z2257 12),(R Z5824 u117 117),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3498,Z6720,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z547 12),Z4702,(R Z7842 u116 116),(R u12 Z547 12)⟩,⟨(R u84 Z1431 84),(R Z5461 u91 91),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2541 121),Z6080,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3758,Z6878,Z3758,Z3758⟩⟩,⟨⟨(R u71 Z742 71),Z5031,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1754,(R Z5577 u117 117),Z1754,Z1754⟩,⟨(R u126 Z2818 126),Z6264,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3967,Z7076,Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4350 u91 91),(R (R (R Z7285 u40 40) u104 104) u116 116),(R u12 Z156 12)⟩,⟨(R u84 Z1010 84),Z5310,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1996 7),(R Z5710 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3318,(R Z6554 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z361 71),(R Z4565 u106 106),(R (R Z7713 u40 40) u104 104),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),Z5398,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5854,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3550,(R (R Z6759 u40 40) u104 104),Z3550,Z3550⟩⟩,⟨⟨Z620,Z4932,Z620,Z620⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5489 u91 91),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2613,Z6126,Z2613,Z2613⟩,⟨Z3795,Z6913,Z3795,Z3795⟩⟩,⟨⟨Z798,Z5054,Z798,Z798⟩,⟨Z1797,Z5602,Z1797,Z1797⟩,⟨(R (R Z2875 u117 117) u127 127),Z6318,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4100,(R (R Z7113 u40 40) u104 104),Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4254 u91 91),Z7169,(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z5222,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1853,Z5635,Z1853,Z1853⟩,⟨(R u121 Z2949 121),(R (R Z6382 u40 40) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z264,(R Z4407 u117 117),(R (R (R Z7390 u40 40) u104 104) u116 116),Z264⟩,⟨(R Z1075 u117 117),(R Z5336 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2151,Z5750,Z2151,Z2151⟩,⟨Z3375,Z6650,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z431 65),Z4642,(R (R Z7766 u28 28) u116 116),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),(R Z5425 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u63 (R u43 Z2420 43) 63),Z5972,(R u63 (R u43 Z2420 43) 63),(R u63 (R u43 Z2420 43) 63)⟩,⟨Z3633,Z6806,Z3633,Z3633⟩⟩,⟨⟨Z657,(R Z4960 u91 91),Z657,Z657⟩,⟨(R u1 Z1663 1),Z5516,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2664 u116 116),Z6174,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3841,Z7038,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4291,(R Z7217 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z901 84),Z5256,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1899,Z5661,Z1899,Z1899⟩,⟨Z2965,(R Z6444 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z297,Z4452,Z7539,Z297⟩,⟨Z1121,Z5356,Z1121,Z1121⟩,⟨(R u43 Z2244 43),(R (R Z5779 u106 106) u117 117),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3447,Z6690,Z3447,Z3447⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z4682,Z7822,(R (R Z489 u76 76) u106 106)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5446 u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6040,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3715,(R Z6847 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z707 7),Z5000,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,(R Z5549 u106 106),Z1723,Z1723⟩,⟨Z2731,Z6221,Z2731,Z2731⟩,⟨Z3878,Z7057,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4322 u91 91),(R Z7256 u28 28),(R u65 Z71 65)⟩,⟨(R Z942 u20 20),Z5286,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1960,Z5691,Z1960,Z1960⟩,⟨(R (R Z3119 u116 116) u128 128),Z6512,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4536,(R (R Z7623 u40 40) u104 104),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R Z5376 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u12 Z2261 12),Z5829,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3506,Z6732,Z3506,Z3506⟩⟩,⟨⟨(R u12 Z553 12),(R Z4712 u117 117),(R (R (R Z7848 u40 40) u104 104) u116 116),(R u12 Z553 12)⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R Z5467 u91 91) u106 106),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R Z2556 u117 117),Z6100,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3763,Z6888,Z3763,Z3763⟩⟩,⟨⟨Z758,Z5036,Z758,Z758⟩,⟨Z1761,Z5584,Z1761,Z1761⟩,⟨(R u63 Z2827 63),(R (R Z6276 u40 40) u104 104),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨(R Z4062 u91 91),(R Z7080 u116 116),(R Z4062 u91 91),(R Z4062 u91 91)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4360 u91 91),(R Z7292 u116 116),(R u84 Z183 84)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5316 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2019 71),(R Z5715 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3323,(R Z6566 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4574 u106 106) u117 117),(R (R Z7726 u40 40) u104 104),(R u71 Z366 71)⟩,⟨(R u84 Z1213 84),Z5403,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2321 u61 61),Z5860,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3568,Z6771,Z3568,Z3568⟩⟩,⟨⟨Z626,Z4938,Z626,Z626⟩,⟨(R u31 Z1564 31),(R Z5494 u91 91),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨Z2625,Z6138,Z2625,Z2625⟩,⟨Z3803,(R Z6922 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R Z805 u76 76),(R Z5198 u106 106),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1815 u107 107),(R Z5609 u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2885,(R (R Z6330 u40 40) u104 104),Z2885,Z2885⟩,⟨Z4115,(R (R (R Z7132 u28 28) u40 40) u104 104),Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4262,Z7189,(R u65 Z26 65)⟩,⟨Z859,Z5235,Z859,Z859⟩,⟨(R (R Z1867 u104 104) u116 116),Z5640,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2953 121),(R Z6396 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z269,Z4415,(R (R (R Z7448 u28 28) u40 40) u104 104),Z269⟩,⟨Z1082,Z5341,Z1082,Z1082⟩,⟨(R Z2161 u46 46),(R (R Z5764 u106 106) u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3384,Z6661,Z3384,Z3384⟩⟩,⟨⟨Z446,Z4654,Z7799,Z446⟩,⟨(R u57 Z1254 57),(R Z5431 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2449 u107 107),Z5988,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3649,Z6815,Z3649,Z3649⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4966,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z5521,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2669,Z6188,Z2669,Z2669⟩,⟨Z3860,Z7042,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4300 u117 117),Z7232,(R u1 Z42 1)⟩,⟨(R u84 Z905 84),Z5262,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1920 u117 117),(R Z5667 u106 106),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6452,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4462,(R (R Z7558 u40 40) u104 104),(R u7 Z315 7)⟩,⟨(R Z1127 u94 94),Z5360,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u43 Z2248 43),(R (R Z5784 u106 106) u117 117),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3456,(R Z6704 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z493,Z4687,Z7827,Z493⟩,⟨(R Z1336 u94 94),(R (R Z5450 u91 91) u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2507,Z6052,Z2507,Z2507⟩,⟨Z3721,(R (R Z6864 u40 40) u104 104),Z3721,Z3721⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z5013 u106 106),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1732,Z5563,Z1732,Z1732⟩,⟨(R (R Z2741 u54 54) u61 61),Z6232,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3882,(R (R Z7063 u40 40) u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4332 u91 91) u106 106),Z7274,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z997 84),Z5290,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5696,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6528 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4546,(R (R (R Z7647 u28 28) u40 40) u104 104),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),(R Z5380 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z5835,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3524,Z6744,Z3524,Z3524⟩⟩,⟨⟨(R u12 Z561 12),Z4723,(R Z7852 u116 116),(R u12 Z561 12)⟩,⟨(R u31 Z1461 31),(R (R Z5471 u91 91) u106 106),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R Z2582 u54 54),Z6110,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3780,(R (R Z6896 u40 40) u104 104),Z3780,Z3780⟩⟩,⟨⟨Z774,Z5040,Z774,Z774⟩,⟨Z1765,Z5591,Z1765,Z1765⟩,⟨(R u63 Z2836 63),Z6292,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4074,Z7088,Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4371,(R Z7297 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,(R Z5321 u91 91),Z1032,Z1032⟩,⟨(R Z2024 u104 104),Z5730,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3331,(R (R Z6612 u40 40) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z392 1),(R Z4582 u106 106),(R Z7751 u28 28),(R u1 Z392 1)⟩,⟨(R u84 Z1220 84),(R Z5408 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2344 u110 110),Z5878,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3589,Z6780,Z3589,Z3589⟩⟩,⟨⟨Z632,Z4945,Z632,Z632⟩,⟨(R u63 (R u31 Z1571 31) 63),(R (R Z5499 u91 91) u117 117),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R Z2635 u59 59),Z6148,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3809,Z6939,Z3809,Z3809⟩⟩,⟨⟨(R Z810 u76 76),Z5203,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1820,(R (R Z5613 u106 106) u117 117),Z1820,Z1820⟩,⟨Z2908,Z6345,Z2908,Z2908⟩,⟨Z4200,(R (R Z7147 u40 40) u104 104),Z4200,Z4200⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33606 ok33606)
