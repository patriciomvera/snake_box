import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s17262 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 137997836697608) (lf 548869) (lf 548869)) (node (lf 1098979476296204436) (lf 972881979425620030) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1728691) (lf 8855337974269622157364)) (node (node (lf 10403094675) (lf 137999044624410) (lf 10403094675) (lf 10403094675)) (lf 12027736542807803314182) (lf 3309863) (lf 125358016593996)) (node (node (lf 53330676293661) (lf 16443179118) (lf 53330676293661) (lf 53330676293661)) (lf 8120967257) (lf 3391859) (lf 8855419045659984740416)) (node (node (lf 90068884532267569981440010) (lf 828750302298767380) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 61029942616103) (lf 1035913683316555804) (lf 119853881704532))) (node (node (node (lf 2483134469) (lf 1130511268005314572) (lf 2483134469) (lf 2483134469)) (lf 1126004372998013082) (lf 1121531563521802424) (lf 8265123228703135580212)) (node (node (lf 1543675913) (lf 134700912672800) (lf 1543675913) (lf 1543675913)) (lf 118760746287240) (lf 3309887) (lf 125359358771296)) (node (node (lf 11476967587) (lf 16442572870) (lf 11476967587) (lf 11476967587)) (lf 15034163400) (lf 3506557) (lf 8486421118188385828936)) (node (node (lf 130303739125901) (lf 107764488110102) (lf 130303739125901) (lf 130303739125901)) (lf 66528037642341) (lf 9150422824656682041388) (lf 1117024657037197396))) (node (node (node (lf 581639) (lf 1130507970007253012) (lf 581639) (lf 581639)) (lf 106115288670369) (lf 3252619) (lf 9150666023434607001652)) (node (node (lf 120409073885339) (lf 137999849930790) (lf 120409073885339) (lf 120409073885339)) (lf 1843405) (lf 3473749) (lf 8043681238323460374586)) (node (node (lf 12148056197) (lf 792708304429301768) (lf 12148056197) (lf 12148056197)) (lf 794719) (lf 16643981319) (lf 8486529204579442917448)) (node (node (lf 7449468967) (lf 7969849211738563002400) (lf 7449468967) (lf 7449468967)) (lf 15906480301) (lf 1026915280154820652) (lf 1035953265735155812))) (node (node (node (lf 112711552966797) (lf 16844898326) (lf 112711552966797) (lf 112711552966797)) (lf 55531042054213) (lf 3293453) (lf 125357211287616)) (node (node (lf 87971467575444) (lf 138000118693930) (lf 87971467575444) (lf 87971467575444)) (lf 14698569875) (lf 3424613) (lf 8043681241621995257920)) (node (node (lf 11879637129) (lf 882780300735184904) (lf 11879637129) (lf 11879637129)) (lf 1876069) (lf 10469670940) (lf 8265123241897275113548)) (node (node (lf 3959840787) (lf 972878686393663536) (lf 3959840787) (lf 3959840787)) (lf 811059) (lf 131953475846196) (lf 134699301388296)))) (node (node (node (node (lf 1204357) (lf 134699302060040) (lf 1204357) (lf 1204357)) (node (lf 16711688377) (lf 104460987383870) (lf 16711688377) (lf 16711688377)) (lf 958549) (lf 8265060178308352278580)) (node (node (lf 29139004465171) (lf 137999044952090) (lf 29139004465171) (lf 29139004465171)) (lf 40136939708425) (lf 3457325) (lf 15033172052)) (node (node (lf 123708011454621) (lf 138001460740158) (lf 123708011454621) (lf 123708011454621)) (lf 991321) (lf 3408249) (lf 9150593972437638709312)) (node (node (lf 102266125508770) (lf 882806691967041556) (lf 102266125508770) (lf 102266125508770)) (lf 16510673122) (lf 8043591158634331406380) (lf 123152416637012))) (node (node (node (lf 10000343173) (lf 134699570495500) (lf 10000343173) (lf 10000343173)) (lf 4362592303) (lf 3113076) (lf 9150566944242804670516)) (node (node (lf 5972877321) (lf 1130507971080994852) (lf 5972877321) (lf 5972877321)) (lf 12175256454401242972170) (lf 3522881) (lf 126459138850916)) (node (node (lf 15235113123) (lf 16845226058) (lf 15235113123) (lf 15235113123)) (lf 136354476007624) (lf 3408255) (lf 1026930672914825288)) (node (node (lf 792728653582860428) (lf 12348932118) (lf 792728653582860428) (lf 792728653582860428)) (lf 61030076801099) (lf 8043681230626878980140) (lf 9150593986731289870426))) (node (node (node (lf 13422895236) (lf 137998642298900) (lf 13422895236) (lf 13422895236)) (lf 106115221553312) (lf 3416479) (lf 12482936890)) (node (node (lf 119859250946194) (lf 137999850209318) (lf 119859250946194) (lf 119859250946194)) (lf 1974497) (lf 3391835) (lf 1008908577555513402)) (node (node (lf 125906229502117) (lf 6493974564656153624584) (lf 125906229502117) (lf 125906229502117)) (lf 1585320401457315872) (lf 112157300195339) (lf 1035937872572366920)) (node (node (lf 62126769446957) (lf 882806693175001126) (lf 62126769446957) (lf 62126769446957)) (lf 7584211047) (lf 1116987273641803820) (lf 1117018059967381604))) (node (node (node (lf 112161730035853) (lf 16845094934) (lf 112161730035853) (lf 112161730035853)) (lf 112713432342723) (lf 3293455) (lf 136352327729216)) (node (node (lf 2214846491) (lf 134701986136112) (lf 2214846491) (lf 2214846491)) (lf 12544308434414017740820) (lf 3424615) (lf 8043699256020504772672)) (node (node (lf 12416491657) (lf 74774173515784) (lf 12416491657) (lf 12416491657)) (lf 13134604255219359170628) (lf 9150422815860589019164) (lf 9150566957436944203852)) (node (node (lf 12550824099) (lf 972885284000301124) (lf 12550824099) (lf 12550824099)) (lf 2056437) (lf 7527136372163099492404) (lf 1130491476527284232)))) (node (node (node (node (lf 1597587) (lf 137998104707084) (lf 1597587) (lf 1597587)) (node (lf 34638576115739) (lf 972885278631592004) (lf 34638576115739) (lf 34638576115739)) (lf 2007221) (lf 9150503893848021368884)) (node (node (lf 46732801187861) (lf 134702523744288) (lf 46732801187861) (lf 46732801187861)) (lf 57730333745221) (lf 3375413) (lf 16107044948)) (node (node (lf 123158188531868) (lf 134703328313412) (lf 123158188531868) (lf 123158188531868)) (lf 66526426865737) (lf 3539321) (lf 8855473088855513284672)) (node (node (lf 26941055131661) (lf 7969849205141493235732) (lf 26941055131661) (lf 26941055131661)) (lf 16510673062) (lf 109962706092076) (lf 125351439925332))) (node (node (node (lf 11074117765) (lf 137998641578004) (lf 11074117765) (lf 11074117765)) (lf 1573055) (lf 7449862207) (lf 9150593965840568942644)) (node (node (lf 1269787) (lf 134701181108260) (lf 1269787) (lf 1269787)) (lf 182524098199620) (lf 3227975) (lf 15435907174)) (node (node (lf 10773348923200854310916) (lf 16442523742) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1558297154224275482) (lf 3539327) (lf 8265123239698251857992)) (node (node (lf 1062946280693858444) (lf 101165405290522) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1630363545429098538) (lf 1026915279752036396) (lf 8855473103149164445786))) (node (node (node (lf 614411) (lf 134701180551190) (lf 614411) (lf 614411)) (lf 5033746499) (lf 3383707) (lf 126456320278586)) (node (node (lf 18143888187405) (lf 138001058709546) (lf 18143888187405) (lf 18143888187405)) (lf 16175079625) (lf 3318163) (lf 8486484160886587736122)) (node (node (lf 1324083581831888902) (lf 855785093397463048) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 15101264032) (lf 8486276978811053899804) (lf 1117002666804592712)) (node (node (lf 16174686381) (lf 101166210596902) (lf 16174686381) (lf 16174686381)) (lf 62129856913457) (lf 109963242962996) (lf 1117024657037197418))) (node (node (node (lf 2214731785) (lf 1130493676758532122) (lf 2214731785) (lf 2214731785)) (lf 125907571875973) (lf 3293467) (lf 125357748158536)) (node (node (lf 4228112411) (lf 138000521347120) (lf 4228112411) (lf 4228112411)) (lf 5973270551) (lf 3457387) (lf 918839884214009920)) (node (node (lf 101166211170440) (lf 828753600296828940) (lf 101166211170440) (lf 101166211170440)) (lf 125909316706469) (lf 1008892084881096732) (lf 8486529206778466173004)) (node (node (lf 1387172460461703204) (lf 118759604731992) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 2056439) (lf 864790091615698996) (lf 1103475376321282056)))) (node (node (node (node (lf 1409359877) (lf 1130496974353940492) (lf 1409359877) (lf 1409359877)) (node (lf 1414164371814563866) (lf 118754235891800) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1693419988130267224) (lf 1035926877187506228)) (node (node (lf 98966516703378) (lf 134700912394272) (lf 98966516703378) (lf 98966516703378)) (lf 14564270277) (lf 3522869) (lf 126458467762266)) (node (node (lf 2886000675) (lf 134704670638150) (lf 2886000675) (lf 2886000675)) (lf 6510288969) (lf 3391869) (lf 9150666030031676768320)) (node (node (lf 1351104630041640972) (lf 101165807435798) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 57731273498697) (lf 125355869110316) (lf 1080990361923141716))) (node (node (node (lf 13221798021) (lf 1130496974890811412) (lf 13221798021) (lf 13221798021)) (lf 175926223028272) (lf 210014103650366) (lf 8855473082258443518004)) (node (node (lf 85232590957989897477251082) (lf 1130500274633703462) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 13758931085) (lf 3490125) (lf 16643981418)) (node (node (lf 125906229436579) (lf 16845226088) (lf 125906229436579) (lf 125906229436579)) (lf 16779010202) (lf 98961684070411) (lf 9150566955237920948296)) (node (node (lf 3154468903) (lf 972878685319921696) (lf 3154468903) (lf 3154468903)) (lf 16175177933) (lf 981879283881033772) (lf 9150612004428334268512))) (node (node (node (lf 81000833945388945089052676) (lf 138000520839190) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1613893) (lf 3293449) (lf 112163071557696)) (node (node (lf 88521223397525) (lf 138000118399018) (lf 88521223397525) (lf 88521223397525)) (lf 6107603027) (lf 3490145) (lf 8855473085556978401338)) (node (node (lf 11879637157) (lf 101164197412872) (lf 11879637157) (lf 11879637157)) (lf 15504023779) (lf 9150395794262824747036) (lf 1035940071327039564)) (node (node (lf 1466419) (lf 7231979454286396899370) (lf 1466419) (lf 1466419)) (lf 16175169712) (lf 123157382692916) (lf 1103458883646619656))) (node (node (node (lf 1812111379) (lf 134702523695130) (lf 1812111379) (lf 1812111379)) (lf 1026930679425286276) (lf 3178789) (lf 136352864600136)) (node (node (lf 1318945) (lf 16443179082) (lf 1318945) (lf 1318945)) (lf 5973385289) (lf 3408241) (lf 105560230494272)) (node (node (lf 32438747504683) (lf 792714901499068436) (lf 32438747504683) (lf 32438747504683)) (lf 1099004218327990436) (lf 1116978477548601372) (lf 1117004865827848268)) (node (node (lf 101716973625493) (lf 882809987951788094) (lf 101716973625493) (lf 101716973625493)) (lf 2056419) (lf 8043681235024925491252) (lf 138001058430984))))) (node (node (node (node (node (lf 286739) (lf 1103500665089097736) (lf 286739) (lf 286739)) (node (lf 12953526453) (lf 972881980096708670) (lf 12953526453) (lf 12953526453)) (lf 9224480056518695862450) (lf 9150485879449511854132)) (node (node (lf 12013707411) (lf 137999044657178) (lf 12013707411) (lf 12013707411)) (lf 1646665) (lf 3162411) (lf 126457528238156)) (node (node (lf 4362346513) (lf 16845832302) (lf 4362346513) (lf 4362346513)) (lf 794713) (lf 3424627) (lf 9150566950839874437184)) (node (node (lf 102815948431523) (lf 7969714097152671875092) (lf 102815948431523) (lf 102815948431523)) (lf 57731273252903) (lf 9150666010240467468316) (lf 1080983764853276756))) (node (node (node (lf 2483200005) (lf 134699570216972) (lf 2483200005) (lf 2483200005)) (lf 1126002723126591642) (lf 136905573990584) (lf 8486484157588052852788)) (node (node (lf 5972877333) (lf 1130496975964553252) (lf 5972877333) (lf 5972877333)) (lf 50032947060803) (lf 3408193) (lf 15033253984)) (node (node (lf 12013838499) (lf 16845226054) (lf 12013838499) (lf 12013838499)) (lf 16644833497) (lf 3539325) (lf 9150503904843137646664)) (node (node (lf 97318390243469) (lf 12348604438) (lf 97318390243469) (lf 97318390243469)) (lf 62129454227529) (lf 8043645201829859950636) (lf 8486511200076538052698))) (node (node (node (lf 1122313) (lf 1103489670777962516) (lf 1122313) (lf 1122313)) (lf 106115624272048) (lf 3260675) (lf 105565599039546)) (node (node (lf 102265051635858) (lf 137999849963558) (lf 102265051635858) (lf 102265051635858)) (lf 1974477) (lf 3490133) (lf 8265042167208377647162)) (node (node (lf 15369412773) (lf 101164196741128) (lf 15369412773) (lf 15369412773)) (lf 778331) (lf 16643981323) (lf 1026930673317609544)) (node (node (lf 7449600047) (lf 7231979450987862016036) (lf 7449600047) (lf 7449600047)) (lf 1080994217999302828) (lf 9150611975841031946284) (lf 8855473108646722584676))) (node (node (node (lf 94568470126724) (lf 16442277910) (lf 94568470126724) (lf 94568470126724)) (lf 55531042086981) (lf 3162383) (lf 126456722931776)) (node (node (lf 87971467575436) (lf 134702523875376) (lf 87971467575436) (lf 87971467575436)) (lf 12544308436063486623812) (lf 3457381) (lf 8265042170506912530496)) (node (node (lf 12416508041) (lf 972852292208869384) (lf 12416508041) (lf 12416508041)) (lf 57731139264581) (lf 125354795368476) (lf 8486484170782192386124)) (node (node (lf 12550840499) (lf 972881985465417790) (lf 12550840499) (lf 12550840499)) (lf 679987) (lf 136351522422836) (lf 137997836271624)))) (node (node (node (node (lf 1335429) (lf 134699302109192) (lf 1335429) (lf 1335429)) (node (lf 136352328261812) (lf 104460987465790) (lf 136352328261812) (lf 136352328261812)) (lf 958517) (lf 8486421107193269551156)) (node (node (lf 3557007381) (lf 1130493677161185312) (lf 3557007381) (lf 3557007381)) (lf 57730333745223) (lf 3522861) (lf 15301640276)) (node (node (lf 12886220956) (lf 138001460822078) (lf 12886220956) (lf 12886220956)) (lf 53332287332425) (lf 3424633) (lf 8486529200181396406336)) (node (node (lf 12483649698) (lf 101165002440724) (lf 12483649698) (lf 12483649698)) (lf 135255434215590) (lf 8264952087519248678956) (lf 1080987063388209236))) (node (node (node (lf 11074084997) (lf 137998105378828) (lf 11074084997) (lf 11074084997)) (lf 11732417495893935505438) (lf 2056429) (lf 8486511179185817124916)) (node (node (lf 2214764553) (lf 1103489671851704356) (lf 2214764553) (lf 2214764553)) (lf 12175328519691862294538) (lf 3547567) (lf 15301689444)) (node (node (lf 1351717) (lf 118755108307032) (lf 1351717) (lf 1351717)) (lf 52232909840411) (lf 3441023) (lf 109958277005384)) (node (node (lf 1062946280693907620) (lf 972881979022753814) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 61030076604459) (lf 9150503889449974857772) (lf 1026940568922259546))) (node (node (node (lf 106507) (lf 134700509380630) (lf 106507) (lf 106507)) (lf 1597507) (lf 3449251) (lf 119859250413626)) (node (node (lf 1286173) (lf 134701315375142) (lf 1286173) (lf 1286173)) (lf 15101173961) (lf 3440987) (lf 1026922976333430842)) (node (node (lf 125905692565637) (lf 828750301493461000) (lf 125905692565637) (lf 125905692565637)) (lf 193520556818464) (lf 1080976068271767563) (lf 8855473093253559795784)) (node (node (lf 11215908654132681342992) (lf 101166210400294) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 7449960551) (lf 9150666019036560490540) (lf 9150666049822886068324))) (node (node (node (lf 9961448981879765155846) (lf 16442523670) (lf 9961448981879765155846) (lf 9961448981879765155846)) (lf 125907571876035) (lf 3162395) (lf 112163608428616)) (node (node (lf 2214846487) (lf 138000521052208) (lf 2214846487) (lf 2214846487)) (lf 12544308436063486509076) (lf 3359083) (lf 8265060184905422045248)) (node (node (lf 12416589961) (lf 666609712141336588) (lf 12416589961) (lf 12416589961)) (lf 13134604255219359170596) (lf 864776895999770652) (lf 1008918473831350348)) (node (node (lf 12550824083) (lf 107764488323140) (lf 12550824083) (lf 12550824083)) (lf 2007267) (lf 864790090139303988) (lf 1103472077786349576)))) (node (node (node (node (lf 1597603) (lf 1130488178260787212) (lf 1597603) (lf 1597603)) (node (lf 34638576050203) (lf 7382581318) (lf 34638576050203) (lf 34638576050203)) (lf 16712130791) (lf 981883680853753908)) (node (node (lf 99516339626131) (lf 138001058627616) (lf 99516339626131) (lf 99516339626131)) (lf 48933166948361) (lf 3391797) (lf 16643981396)) (node (node (lf 1335331) (lf 1103500669115629636) (lf 1335331) (lf 1335331)) (lf 5973385289) (lf 3187075) (lf 9150620994035402981440)) (node (node (lf 24741897609229) (lf 81370840350740) (lf 24741897609229) (lf 24741897609229)) (lf 135255434215590) (lf 11543412780) (lf 1080989262411497556))) (node (node (node (lf 13221601413) (lf 1103469879568367636) (lf 13221601413) (lf 13221601413)) (lf 1564858) (lf 25636487262) (lf 8486529193584326639668)) (node (node (lf 50029725442067) (lf 134701181157412) (lf 50029725442067) (lf 50029725442067)) (lf 182524098199564) (lf 3162443) (lf 131956831289446)) (node (node (lf 12148056227) (lf 16845176926) (lf 12148056227) (lf 12148056227)) (lf 1558297154224209946) (lf 94565113888779) (lf 8486484168583169130568)) (node (node (lf 3288719403) (lf 828753601639006240) (lf 3288719403) (lf 3288719403)) (lf 1630363545428901930) (lf 1116987273641623596) (lf 1080983764853407834))) (node (node (node (lf 1155085) (lf 137999715434518) (lf 1155085) (lf 1155085)) (lf 14161584323) (lf 3178761) (lf 12483117114)) (node (node (lf 1279039888305635348) (lf 855777395541000234) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 131956429390024) (lf 3375457) (lf 981886980462428218)) (node (node (lf 10847144907794593103878) (lf 101164197167112) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6913040483) (lf 98966515908636) (lf 9150666034429723279432)) (node (node (lf 132504104607917) (lf 91264431734822) (lf 132504104607917) (lf 132504104607917)) (lf 202317723713640) (lf 112162266251316) (lf 138001460928574))) (node (node (node (lf 3288473609) (lf 1130494776270176282) (lf 3288473609) (lf 3288473609)) (lf 125907840311429) (lf 3490077) (lf 126457259802696)) (node (node (lf 6375596059) (lf 138001461477438) (lf 6375596059) (lf 6375596059)) (lf 6375923735) (lf 3506539) (lf 9150503900445091135552)) (node (node (lf 101166882275464) (lf 101164465766412) (lf 101166882275464) (lf 101166882275464)) (lf 130307497435301) (lf 1026906483659014172) (lf 9150611993433217990732)) (node (node (lf 1387172460461703188) (lf 12348932200) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 2023651) (lf 9150449850652492824628) (lf 1130496974085505032)))) (node (node (node (node (lf 2483101701) (lf 1130500272888872972) (lf 2483101701) (lf 2483101701)) (node (lf 1414162721943142426) (lf 118754638626904) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 206716307144792) (lf 98963160727604)) (node (node (lf 98966046916740) (lf 137999447310368) (lf 98966046916740) (lf 98966046916740)) (lf 13490495625) (lf 3359035) (lf 14630600794)) (node (node (lf 3422904355) (lf 16845094982) (lf 3422904355) (lf 3422904355)) (lf 8120967257) (lf 3416479) (lf 918844280784126024)) (node (node (lf 1351106279510409228) (lf 972865486348091414) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 66528037642343) (lf 11543593004) (lf 1117019159478976596))) (node (node (node (lf 73735) (lf 1130500273425743892) (lf 73735) (lf 73735)) (lf 175926223028256) (lf 3162371) (lf 9150620987438333214772)) (node (node (lf 85232590957989897410068490) (lf 1130507971215212582) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 15906480269) (lf 3375445) (lf 136355548954736)) (node (node (lf 12148121765) (lf 6493920521460625080328) (lf 12148121765) (lf 12148121765)) (lf 137453652033690) (lf 1026919677798285323) (lf 1008916274808094792)) (node (node (lf 4228243499) (lf 101165807943712) (lf 4228243499) (lf 4228243499)) (lf 16175177901) (lf 9150566939844758159404) (lf 9150621011627589025888))) (node (node (node (lf 81000834017446539126980612) (lf 16443179030) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 55531042021443) (lf 3178765) (lf 12885590080)) (node (node (lf 88521223397517) (lf 138000118562858) (lf 88521223397517) (lf 88521223397517)) (lf 5704933395) (lf 3514795) (lf 9150666026733141884986)) (node (node (lf 12416508069) (lf 101164197462024) (lf 12416508069) (lf 12416508069)) (lf 15369789635) (lf 102265050841116) (lf 112157300260940)) (node (node (lf 3959857203) (lf 855777392386883626) (lf 3959857203) (lf 3959857203)) (lf 958563) (lf 125356405981236) (lf 1130480481410842632))) (node (node (node (lf 1812127763) (lf 138001058578458) (lf 1812127763) (lf 1812127763)) (lf 1026932878448541828) (lf 3227941) (lf 13690896460)) (node (node (lf 4362346527) (lf 16845832266) (lf 4362346527) (lf 4362346527)) (lf 8120901717) (lf 3457393) (lf 1116998268757901376)) (node (node (lf 58827831877675) (lf 101165002047508) (lf 58827831877675) (lf 58827831877675)) (lf 9003074083391570215076) (lf 9150593952646429409308) (lf 9150666036628746534988)) (node (node (lf 1098979476296319140) (lf 104458571268158) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 2056371) (lf 8265042163909842763828) (lf 1130507969201946632))))) (node (node (node (node (node (lf 548883) (lf 1130522262853320712) (lf 548883) (lf 548883)) (node (lf 136902151184565) (lf 972881980499361854) (lf 136902151184565) (lf 136902151184565)) (lf 991349) (lf 918833285667848244)) (node (node (lf 14161191059) (lf 137999044821018) (lf 14161191059) (lf 14161191059)) (lf 48933166964805) (lf 3195179) (lf 136353133035596)) (node (node (lf 6510092321) (lf 138001460543550) (lf 6510092321) (lf 6510092321)) (lf 8120901705) (lf 3506547) (lf 8486511185782886891584)) (node (node (lf 11544125602) (lf 720657311621971988) (lf 11544125602) (lf 11544125602)) (lf 61029808136231) (lf 98967589650476) (lf 1117012562409111636))) (node (node (node (lf 4630814725) (lf 137998105133068) (lf 4630814725) (lf 4630814725)) (lf 1564735) (lf 2056411) (lf 981883681927544884)) (node (node (lf 2214780937) (lf 1130500274499485732) (lf 2214780937) (lf 2214780937)) (lf 58829979623499) (lf 3440961) (lf 131956428636256)) (node (node (lf 11476983971) (lf 7852507210) (lf 11476983971) (lf 11476983971)) (lf 16644776136) (lf 3359103) (lf 981894675970031688)) (node (node (lf 130304007577765) (lf 118759604551702) (lf 130304007577765) (lf 130304007577765)) (lf 66527500738633) (lf 864785693569187884) (lf 1008926170412744794))) (node (node (node (lf 9740205138888510980100) (lf 137998642003988) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 106115624272032) (lf 3293443) (lf 109963645616186)) (node (node (lf 119859250954395) (lf 137999850127398) (lf 119859250954395) (lf 119859250954395)) (lf 1843401) (lf 3539285) (lf 9150503897146556252218)) (node (node (lf 15369281669) (lf 972852292208476168) (lf 15369281669) (lf 15369281669)) (lf 1843297) (lf 1116994970222804999) (lf 8855464086054305038408)) (node (node (lf 1450033) (lf 7969849213937586257956) (lf 1450033) (lf 1450033)) (lf 62129856929895) (lf 9150620983040286703660) (lf 9150621013826612281444))) (node (node (node (lf 112160656171140) (lf 16844931094) (lf 112160656171140) (lf 112160656171140)) (lf 55531042021381) (lf 3211535) (lf 12885770304)) (node (node (lf 86321998758028) (lf 138001058758704) (lf 86321998758028) (lf 86321998758028)) (lf 12544308436063486623764) (lf 3506533) (lf 9150485886046581620800)) (node (node (lf 12416589989) (lf 74773770584072) (lf 12416589989) (lf 12416589989)) (lf 57731139264549) (lf 131951865233436) (lf 981896876067078220)) (node (node (lf 12148170915) (lf 104465953570878) (lf 12148170915) (lf 12148170915)) (lf 1666395640378834994) (lf 7527109350565335220276) (lf 1130488177992351752)))) (node (node (node (node (lf 1597573) (lf 137997836992520) (lf 1597573) (lf 1597573)) (node (lf 1531963) (lf 972885277557702724) (lf 1531963) (lf 1531963)) (lf 2040053) (lf 918833287144243252)) (node (node (lf 5704491029) (lf 1103473178908606496) (lf 5704491029) (lf 5704491029)) (lf 48933166964745) (lf 3178801) (lf 15435874388)) (node (node (lf 15033704604) (lf 104461457276990) (lf 15033704604) (lf 15033704604)) (lf 66526963769429) (lf 3449251) (lf 1026926275271098432)) (node (node (lf 1417261) (lf 972878684514615316) (lf 1417261) (lf 1417261)) (lf 15503999142) (lf 9150395803058917769260) (lf 1117015860944044116))) (node (node (node (lf 13221568645) (lf 137998105427980) (lf 13221568645) (lf 13221568645)) (lf 12886466746) (lf 2007277) (lf 1008905279691817012)) (node (node (lf 5972860937) (lf 134701180829732) (lf 5972860937) (lf 5972860937)) (lf 1679437) (lf 3195205) (lf 131956697071716)) (node (node (lf 55528894341157) (lf 134704670687320) (lf 55528894341157) (lf 55528894341157)) (lf 50033349713947) (lf 3473791) (lf 1080973869248577608)) (node (node (lf 1062946280693907596) (lf 7382827030) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 58830516477995) (lf 981879282807242796) (lf 9150612001129799385178))) (node (node (node (lf 221195) (lf 134700912082966) (lf 221195) (lf 221195)) (lf 4765294659) (lf 3482023) (lf 123157785346106)) (node (node (lf 18143888236565) (lf 137999850258470) (lf 18143888236565) (lf 18143888236565)) (lf 16174915785) (lf 3473755) (lf 1116994970223018042)) (node (node (lf 125906229436549) (lf 7969714090555602108424) (lf 125906229436549) (lf 125906229436549)) (lf 193520556769312) (lf 125351439925259) (lf 9150620998433449492552)) (node (node (lf 11216124826914795126800) (lf 101166210433062) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7449960495) (lf 102266661453876) (lf 1117019159479009382))) (node (node (node (lf 1140957193) (lf 16845176854) (lf 1140957193) (lf 1140957193)) (lf 125907840311491) (lf 3195163) (lf 13422461000)) (node (node (lf 4228128799) (lf 138000521216048) (lf 4228128799) (lf 4228128799)) (lf 6376071239) (lf 3391851) (lf 8412634137495366893632)) (node (node (lf 101166882275492) (lf 666609715362562060) (lf 101166882275492) (lf 101166882275492)) (lf 13134604253569890156580) (lf 9150449837458353291292) (lf 8855446073854818779212)) (node (node (lf 837768498751226002) (lf 118759604600920) (lf 837768498751226002) (lf 837768498751226002)) (lf 2007251) (lf 8043645206227906461748) (lf 1130493675550572552)))) (node (node (node (node (lf 106663500726404) (lf 1130493675819008012) (lf 106663500726404) (lf 106663500726404)) (node (lf 1414164371814629418) (lf 118754235842630) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 16645021926) (lf 1008905279020630068)) (node (node (lf 99516339626117) (lf 1130507970812559392) (lf 99516339626117) (lf 99516339626117)) (lf 57729259970569) (lf 3424565) (lf 123159932829786)) (node (node (lf 2617548835) (lf 134703328591940) (lf 2617548835) (lf 2617548835)) (lf 8120901717) (lf 3219847) (lf 1080969471202246720)) (node (node (lf 26941055082509) (lf 81371243282452) (lf 26941055082509) (lf 26941055082509)) (lf 62129454243941) (lf 119858310889516) (lf 1117018059967332436))) (node (node (node (lf 11074183301) (lf 1130491477332590612) (lf 11074183301) (lf 11074183301)) (lf 1581121) (lf 25636487230) (lf 8855464075059188760628)) (node (node (lf 85231410240267290920763402) (lf 137999716040740) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1495237412451287052) (lf 3195211) (lf 136354877866086)) (node (node (lf 15369281699) (lf 16845226078) (lf 15369281699) (lf 15369281699)) (lf 1558295504352788506) (lf 1116987273641295879) (lf 981894677043822664)) (node (node (lf 3288719399) (lf 855785095008075808) (lf 3288719399) (lf 3288719399)) (lf 1630361895557480490) (lf 8412697176895033917484) (lf 1117012562409242714))) (node (node (node (lf 42334217805837) (lf 137999849668630) (lf 42334217805837) (lf 42334217805837)) (lf 15235326147) (lf 3211529) (lf 136351925076026)) (node (node (lf 1279038238836817932) (lf 1130507971483648042) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1728595) (lf 3408225) (lf 9150566947541339553850)) (node (node (lf 10847144907794593103878) (lf 972878683709308936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 7181475939) (lf 8486313007608072929308) (lf 981896874993287244)) (node (node (lf 16174817457) (lf 91266847686694) (lf 16174817457) (lf 16174817457)) (lf 1657386792662138928) (lf 12080283700) (lf 16845283422))) (node (node (node (lf 3288604689) (lf 1130496975293464602) (lf 3288604689) (lf 3288604689)) (lf 1026932878649893058) (lf 3522845) (lf 13422641224)) (node (node (lf 4228112407) (lf 134703329247300) (lf 4228112407) (lf 4228112407)) (lf 1777753) (lf 3285391) (lf 981890277923520576)) (node (node (lf 101166882259080) (lf 7231979437793722482700) (lf 101166882259080) (lf 101166882259080)) (lf 1099008066820260036) (lf 1035913683047972892) (lf 8855473095452583051340)) (node (node (lf 11363716796102272647188) (lf 7969876249829001691198) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 2023635) (lf 7527172400960118521908) (lf 1130500272620437512)))) (node (node (node (node (lf 4630585349) (lf 134702523580428) (lf 4630585349) (lf 4630585349)) (lf 1126004372998078634) (lf 136905708437720) (lf 1080962874132299828)) (node (node (lf 98966516703364) (lf 1103500666699710496) (lf 98966516703364) (lf 98966516703364)) (lf 119310502109321) (lf 3391803) (lf 131956025983066)) (node (node (lf 6644129827) (lf 16442523718) (lf 6644129827) (lf 6644129827)) (lf 136904298930377) (lf 3441021) (lf 8043699260418551283784)) (node (node (lf 97318390292645) (lf 101166210138134) (lf 97318390292645) (lf 97318390292645)) (lf 62129454243913) (lf 136350985551916) (lf 131948912394324))) (node (node (node (lf 188423) (lf 134702523645972) (lf 188423) (lf 188423)) (lf 175926222913568) (lf 3187075) (lf 1080962874132480052)) (node (node (lf 102814874558611) (lf 1103489671985922086) (lf 102814874558611) (lf 102814874558611)) (lf 129756131000460) (lf 3391829) (lf 864793390150582330)) (node (node (lf 11611185285) (lf 828743704423596040) (lf 11611185285) (lf 11611185285)) (lf 6510338139) (lf 98963160465419) (lf 8855446071655795523656)) (node (node (lf 7449468971) (lf 101165808025632) (lf 7449468971) (lf 7449468971)) (lf 15906676941) (lf 9150593961442522431532) (lf 1117015860944126048))) (node (node (node (lf 81000834017453136196747268) (lf 138001460477974) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 46734412161093) (lf 3195149) (lf 119859653066816)) (node (node (lf 86322065875085) (lf 134701583761450) (lf 86322065875085) (lf 86322065875085)) (lf 745555) (lf 3375461) (lf 7527172407557188288576)) (node (node (lf 11208532105) (lf 882780298453483528) (lf 11208532105) (lf 11208532105)) (lf 15369789603) (lf 105563585773596) (lf 1080976068271833164)) (node (node (lf 3557187619) (lf 7969849217236121141290) (lf 3557187619) (lf 3557187619)) (lf 958547) (lf 126455917625396) (lf 1103463281693196296))) (node (node (node (lf 3422773267) (lf 1130507970409906202) (lf 3422773267) (lf 3422773267)) (lf 1026932878649892996) (lf 3162407) (lf 119860458373196)) (node (node (lf 4362346525) (lf 16845832286) (lf 4362346525) (lf 4362346525)) (lf 729173) (lf 3482023) (lf 8412697187890150195264)) (node (node (lf 90067113590792198824411146) (lf 972858889278242836) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1099008066820014244) (lf 8486529180390187106332) (lf 1008926169741606996)) (node (node (lf 1098979476296319124) (lf 972881979022819390) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1859795) (lf 8486403092794760036404) (lf 1103489669972656136))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 137997836861448) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16711622837) (lf 104460584730686) (lf 16711622837) (lf 16711622837)) (lf 958565) (lf 8043699249423435006004)) (node (node (lf 1220629) (lf 137999044902938) (lf 1220629) (lf 1220629)) (lf 57729259987013) (lf 3309867) (lf 14630469716)) (node (node (lf 87046201075363972919820304) (lf 138001460576318) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 729161) (lf 3252619) (lf 1008911876761583680)) (node (node (lf 12483657899) (lf 828753600833699860) (lf 12483657899) (lf 12483657899)) (lf 13208364209916567371846) (lf 810742496564248620) (lf 1035951066443415636))) (node (node (node (lf 9463472261) (lf 137998105296908) (lf 9463472261) (lf 9463472261)) (lf 4362592315) (lf 2056379) (lf 8855419039062914973748)) (node (node (lf 5972959255) (lf 138001058660388) (lf 5972959255) (lf 5972959255)) (lf 58829979607107) (lf 3506497) (lf 136354475212896)) (node (node (lf 12013887651) (lf 16845094986) (lf 12013887651) (lf 12013887651)) (lf 136354476007624) (lf 3383707) (lf 1008916274136907848)) (node (node (lf 130304007577741) (lf 12348882966) (lf 130304007577741) (lf 130304007577741)) (lf 66528037642313) (lf 900814489111822380) (lf 8855446081551400173658))) (node (node (node (lf 13490004101) (lf 1130522263658627092) (lf 13490004101) (lf 13490004101)) (lf 106115624206496) (lf 3318163) (lf 112162668904506)) (node (node (lf 981886983818403986) (lf 134701315325990) (lf 981886983818403986) (lf 981886983818403986)) (lf 1974473) (lf 3359067) (lf 981886979388637242)) (node (node (lf 99517413499013) (lf 828747002958528520) (lf 99517413499013) (lf 99517413499013)) (lf 193520556818520) (lf 1026932871938015243) (lf 9150611991234194735176)) (node (node (lf 35737416622125) (lf 972867685774458916) (lf 35737416622125) (lf 35737416622125)) (lf 7584211051) (lf 1080958476085968940) (lf 1080989262411546724))) (node (node (node (lf 112161729912964) (lf 134704670638102) (lf 112161729912964) (lf 112161729912964)) (lf 97926681079912863791333380) (lf 3244303) (lf 131954281152576)) (node (node (lf 87971467526284) (lf 1130507971886301232) (lf 87971467526284) (lf 87971467526284)) (lf 102762974708232082422267924) (lf 3408231) (lf 918839882737614912)) (node (node (lf 11879620745) (lf 972852293282758664) (lf 11879620745) (lf 11879620745)) (lf 57731139018789) (lf 136349911810076) (lf 8855419052257054507084)) (node (node (lf 12148170899) (lf 107764488126532) (lf 12148170899) (lf 12148170899)) (lf 2023669) (lf 9150422829054728552500) (lf 1103469878763061256)))) (node (node (node (node (lf 1335443) (lf 134699569823756) (lf 1335443) (lf 1335443)) (node (lf 34638576115755) (lf 107759119417412) (lf 34638576115755) (lf 34638576115755)) (lf 2007269) (lf 8855355988668131672116)) (node (node (lf 5704687637) (lf 1130494776672829472) (lf 5704687637) (lf 5704687637)) (lf 57729259986953) (lf 3211569) (lf 868436)) (node (node (lf 15033958561) (lf 138001460871230) (lf 15033958561) (lf 15033958561)) (lf 6510288981) (lf 3506553) (lf 1035933474525855808)) (node (node (lf 26941055131685) (lf 101165002719252) (lf 26941055131685) (lf 26941055131685)) (lf 135255434215590) (lf 105564659515436) (lf 1035953265466703956))) (node (node (node (lf 10000375941) (lf 134700106694676) (lf 10000375941) (lf 10000375941)) (lf 12886466746) (lf 16779215084) (lf 8855446060660679245876)) (node (node (lf 5972959241) (lf 137999715745828) (lf 5972959241) (lf 5972959241)) (lf 42336231399437) (lf 3162439) (lf 136354743648356)) (node (node (lf 10773132750418740527108) (lf 134704670769240) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1558297154224275530) (lf 3506559) (lf 1117002666804412488)) (node (node (lf 1062944631225090188) (lf 828753601236353050) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1630363545429098570) (lf 1008900880974118956) (lf 1035947768177016922))) (node (node (node (lf 352267) (lf 137999446966294) (lf 352267) (lf 352267)) (lf 5033730115) (lf 3514795) (lf 125356808634426)) (node (node (lf 18143888236557) (lf 1130500274902138922) (lf 18143888236557) (lf 18143888236557)) (lf 16175079629) (lf 3490139) (lf 8412697184591615311930)) (node (node (lf 8412526040113556504708) (lf 828753600028393480) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15101272225) (lf 1080989262411497483) (lf 1080973869248757832)) (node (node (lf 12953460909) (lf 972878685722574886) (lf 12953460909) (lf 12953460909)) (lf 1974385) (lf 105565196386356) (lf 9150666050922397696102))) (node (node (node (lf 3288473613) (lf 16845226006) (lf 3288473613) (lf 3288473613)) (lf 125907840344261) (lf 3277083) (lf 119860189937736)) (node (node (lf 2080595991) (lf 134701986463792) (lf 2080595991) (lf 2080595991)) (lf 6376071191) (lf 3441003) (lf 8486421113790339317824)) (node (node (lf 96768164659336) (lf 666609716973174796) (lf 96768164659336) (lf 96768164659336)) (lf 13134604255219358924836) (lf 9150485866255372320796) (lf 9150593979034708475980)) (node (node (lf 1482805) (lf 118759604682840) (lf 1482805) (lf 1482805)) (lf 2007219) (lf 8265006135112823734324) (lf 1103473177297993736)))) (node (node (node (node (lf 872488965) (lf 1130494775330652172) (lf 872488965) (lf 872488965)) (node (lf 1414164371814629402) (lf 118753564753994) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 2039929) (lf 1026919677798547508)) (node (node (lf 85771907383428) (lf 1103489671583268896) (lf 85771907383428) (lf 85771907383428)) (lf 57730333745161) (lf 3473717) (lf 125358956118106)) (node (node (lf 2885984291) (lf 138001863524420) (lf 2885984291) (lf 2885984291)) (lf 66526963769417) (lf 3375485) (lf 1116998268758081600)) (node (node (lf 1351106279510458404) (lf 792721498568917014) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 66527500755045) (lf 123156845821996) (lf 126450951569492))) (node (node (node (lf 13221666949) (lf 1130493676355878932) (lf 13221666949) (lf 13221666949)) (lf 35738356162593) (lf 25636356158) (lf 9150611980239078457396)) (node (node (lf 85232590831888008332066826) (lf 1130496976098770982) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 15906480325) (lf 3457357) (lf 16107044970)) (node (node (lf 125905692565667) (lf 16442572904) (lf 125905692565667) (lf 125905692565667)) (lf 16779010258) (lf 918833285130780683) (lf 8855419050058031251528)) (node (node (lf 4228259887) (lf 101165807747104) (lf 4228259887) (lf 4228259887)) (lf 16175177957) (lf 8486484153190006341676) (lf 9150666044325327929434))) (node (node (node (lf 80999653353768227677749252) (lf 138000118136854) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 124258908405955) (lf 3260681) (lf 109964048269376)) (node (node (lf 1279039888305586188) (lf 134701583482922) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 696403) (lf 3440993) (lf 1035930175990972474)) (node (node (lf 15436406946) (lf 101164197330952) (lf 15436406946) (lf 15436406946)) (lf 7181492323) (lf 8855247889082935050268) (lf 1008918473160163404)) (node (node (lf 131954281685164) (lf 972878685991010346) (lf 131954281685164) (lf 131954281685164)) (lf 202317723713584) (lf 119858847760436) (lf 16845283438))) (node (node (node (lf 1204243) (lf 1130500273828397082) (lf 1204243) (lf 1204243)) (lf 918844288368394372) (lf 3277089) (lf 131954818023496)) (node (node (lf 6375858207) (lf 16443179078) (lf 6375858207) (lf 6375858207)) (lf 6510288981) (lf 3375473) (lf 1008911876090396736)) (node (node (lf 1400875) (lf 855760899712466956) (lf 1400875) (lf 1400875)) (lf 1099008066820260004) (lf 1080949679992766492) (lf 9150621000632472748108)) (node (node (lf 1387172460461588500) (lf 882809986878046270) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 2023603) (lf 900818887158333492) (lf 134702523547656)))) (node (node (node (node (lf 1409392645) (lf 1130507969470382092) (lf 1409392645) (lf 1409392645)) (lf 1126004372998078618) (lf 136905708437688) (lf 1116991671688134708)) (node (node (lf 2214780949) (lf 137999447474208) (lf 2214780949) (lf 2214780949)) (lf 14564270217) (lf 3522875) (lf 136354072559706)) (node (node (lf 11208532131) (lf 16845176902) (lf 11208532131) (lf 11208532131)) (lf 136354476007624) (lf 3473789) (lf 8265060189303468556360)) (node (node (lf 97318390292621) (lf 104465953177622) (lf 97318390292621) (lf 97318390292621)) (lf 66527500755017) (lf 8043618180232095678508) (lf 136347495776340))) (node (node (node (lf 319495) (lf 138001058529300) (lf 319495) (lf 319495)) (lf 106115691323553) (lf 3195139) (lf 1116991671688314932)) (node (node (lf 120407060603027) (lf 134701315047462) (lf 120407060603027) (lf 120407060603027)) (lf 1679561) (lf 3424597) (lf 900822185693216826)) (node (node (lf 15369347237) (lf 7969660047360073564168) (lf 15369347237) (lf 15369347237)) (lf 6510338139) (lf 1080962874132037643) (lf 9150593976835685220424)) (node (node (lf 4228243495) (lf 101165808074784) (lf 4228243495) (lf 4228243495)) (lf 15906676909) (lf 8486529189186280128556) (lf 9150666047623862812768))) (node (node (node (lf 112710479093893) (lf 134703328296982) (lf 112710479093893) (lf 112710479093893)) (lf 55530505183301) (lf 3244301) (lf 123158187999296)) (node (node (lf 88521223348365) (lf 134701583810602) (lf 88521223348365) (lf 88521223348365)) (lf 14698569923) (lf 3391845) (lf 900825484228100160)) (node (node (lf 12416589991) (lf 7969876220142187741192) (lf 12416589991) (lf 12416589991)) (lf 15504007363) (lf 109961632350236) (lf 1117004865827668044)) (node (node (lf 3557187603) (lf 855785096081817648) (lf 3557187603) (lf 3557187603)) (lf 811091) (lf 12080463924) (lf 1130484879457419272))) (node (node (node (lf 5570256915) (lf 1130511268944838682) (lf 5570256915) (lf 5570256915)) (lf 6912811079) (lf 3227943) (lf 123158993305676)) (node (node (lf 6509830173) (lf 16443179112) (lf 6509830173) (lf 6509830173)) (lf 6510288969) (lf 3359091) (lf 981890278997311552)) (node (node (lf 90068884478223274941366282) (lf 6493974571253223391252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 61029942616135) (lf 1026906484061798428) (lf 1035947767908483156)) (node (node (lf 1098977826827436180) (lf 104459913445438) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1859763) (lf 900818888634728500) (lf 134699301781512))))))
set_option maxRecDepth 524288 in
private def p17262 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x243a43ac43111a9111e22381528a3710c447045018a3614041f24871884a19720cec8e1033a22d20d9c1bb0366239a420c3ab124d12860e188e0890f109421382270c9511c62688486833b04840ce422b81e20134115419f884e067c0c3422b845602d425084d108e115f62be806a8fa709ac51c419d884e06740c4471587f20fc41c5470f85ba1af619e83308b8f013c0be45c194e602040734551844e08e224ec51b0939146626884448a2f21a4218886e8a1710a4284851b0a311326004802701ce031a227c44f098512f629484598a3613220d6c50d0a1505fe28d84bc82f3076c0f940c582f211645408551035a2174062889501d600f44738425084e0324007848311aa243c0d9804f00ea05fa241c427031505fe53c83d1121503160d688e7084a109c06480c51512003c04080cb103e2104025806f003e015c22d85130906062c40f804b11ce23540d9817f0232045c45d88a902b623ca263c8e7084a109c11a824701920314544800f0102032c40f8841009601bc00f805708ba145424781cb0366062c46a41ad884a10ac21385170b36131c12380c91512003c0c581ac8a2f08d421385170ca5131e21384c68aa32a04288c87d111210c444244c78a2e1af222cc1791502116426385110a2f089c33244c7898e07143e9890b14760fe41f4816508560ddc28b815f07e2169438681d10e2a0e541c5870e8a2f073c10481d50b8e17041d085c8898f131c288c1cf0b35131e3328459044e23ca0bcc17908b3109c329421b83b607c620581f0841f0d0421b417982f2083c540818d1506235442e88f308b2063c0c988e7103e05ac10d87fa88b323cc0c68427115205a40b287fb11ce116440f819111aa126e090818888b3217410dcab31569083e0bc8427046621f20bcc1790436126c2938491031a109c107822708b2061c468445987d20fe421586651562102c0f8812b157d083e0bc820e843715440bc821b041f076c107822708b22ac4332445987d210941fd84270bbe07f404080c8841f0634213818710e905e60c68179041e089c263887b157a056c0b287e510e6221c43b803b00e629f40c8848110261344018845900ce0ae443f8295003a0112263c87110f60fa41fc842b06ee1994355812d1561083e1078225084a109c11384c70256145c0b2866515620824123840b0d7207c40628499021212ac3518511146d145e1f4842507e2109c3328245083e031435c8109080a1a8c18d841b883610a2263c3e9084a0fec2138abb03f6177c34d86650816091406281090d460cfc21485170a4e131c560c33105b21a3a55dc3fb157629243324abb87d20fe421585df0cca082435c8abb157f04b41bb86aa9577102c0f8849909561444512455184322aec5408550957b05ac0b48877031e21c22a8c18d10fa1fec42e8abd103e154455980db1082027c44a4abd83260644454816711cd2aee212842715022ae643e885d156f03240408ab581422102559c425084e020406e80c69563080c2ef4aa190ea0eac44148a3810229ca41bc837013e214a40cc8a315422062557c119070a0552551c857154620e2556c07300de1f6a451c1950322228a555c52709352aa654188d8954f0d3c0874aa585e6236a551c0a10fe52a860c78814953f00a40244a9d8d6e0f243584a7994f2073248fc3850702247a517c3e5085228bc27f4a9b944e1372542c3e5150a137254cc4e106d52a5e08482488afb118c289845a8aa3009c03144418aa21554096857c887b109c1e386d6800301ac2318467087a110422984b10002011254ac1130315042e06f810a952729cc007818a8e231c541e58710800300041404a91809a013c43a4a8f951e229a27dc0df09f52a3e0c788d088df13d42374a8d884e2a2e092818a9513036c54344af8a2612ba11fc0b700d611b428a8464845f109c11f822e950f109c21280c4950b149c27f4a83884e061a540c427046529fe1aa83af08a3114427544ed8a5211a628d84ec888f1204035844708d129f608c815094f7072c53cc06b091a144c23144fb805e018a226c44d09f529de292843494eb050c5244a73884e10940644a6394c6126a538ca6d068d143e2068209083d113e227850e94cf03fc1a44a358a4a10da224c4490a3228d2249c51b09250d2e214834b14ce1462292c52508a31144537c517085129b652f84d494d7103420f44d78692102416b84d714ba0b92253c4d9089e129c11d44bf8812112e25f844b0a3b14742144a69868e12f4533c51b09a9299616e833094c7149c2484a4583e612562148a450929298611d84a314bf112428c84288a07140c1f24a5d8a1a12fa52dc4bb14b3149c2634a57881a107252ac50d0929294e1fc83eb085d294620482f905ae0b8a527c009002209da091c1230242088a526c223149704840c24a498822080c0fd4223884e088a523c1e303f5138621484e1148b143428e4a43853e0122211c31d084529062068422900f20041958806947f10440a1837c947b0a6c0244a3b885208e428c851b094528e60a681398272005220dc5190892142420d4a378636106a51ac405085128ce152832f146310a42638a2f8a4e145a516c2a50765137e28d84de94570f042174a29854a0cd2513c5270a49289620283090835288e202841a944304940ab4a1f867a0b741974a1d8392065a20cc4050831) (ReplayFast.packedGroup 6 0xfe41f8842b07b20e2c48583d101e102e611380b882ab0cb45174003894205f402d800302aa10c446283f907e210ac1ec838b12660f441c08711044e0672001c003126905f6250805b048605f4117817d02aa0fe41f8842b07b20e2c218893307a20e04359417d80020fa421283f907e210ac406893502d20cac1ec838b06ee24e434c869d072a1a5a08ec18f0b3d02e621284270ca6192c152864680b702e4000805a817302e408dc90510ba0bcc48440f781ee0f2c54e40f7884a1a6435882a50d0502e625083f107f20e4c21280b9119a230446288c906560dfc34c40b9884a02e434c891f1252248a05cc42706560cb449a87d5123e1ac432883a9042102ce3fd816b11e501f603e81bb037222ea03ec07d11a9016e3f2816b10f5000e19580048003109c11980030002217443e8425084e2ada000c00100b6000c440400180022a3400180c501ee02cc55283ab125102ce08d886e800302cc0e0800100b7109421380b88003000c444888310e6016c1c28051000621dc0398001110d044e0d9887f119d02ce0018425084e02cc55c40f79562249a059c0b3151a03dc21284270192003c0ab83f907e20e2207bc00314f902ce0018425084e02cc05c88808167016c0e08425084e02cc05cc0c9001e02040c580b88167000c0628427111221cc4418aa100a2067c0c58813022601b405940b98006031408e80f7075602e208ec0431545046e1d5885681ef21bc050884881732194050884480fb06fc45b406b895e114a02dc0f501ee21a2001ca81000601cc0de806b00b610941fc83f100fa243c48389050756242c1c4837f0f5d01f602d806b084a109c10986d31082016c03e8427084a0fa41fc83f1085605640af837712720e2420f86cf0da20e5c36a407d80d6016c03e890f120e0eac45d890f084a0fe41f88393120a0e143d7407f895612a411e407d884e109402d806b04261b4c1fc83f107261b441e588cd122e248a035c00300e606f4001806d087a2214001806d087e060402d83f907e20e4c36b838500d610c4147893280d710943d78733078e0b1c0784005890e21c2001ca810236061c258804d0076070c03e811d151a21fc03584650a2a12d402d807f030e12c4026803b038601f408e8a8d10fe01ac2328515096a1214236805b042602ec05c8005000601e4065817d031a06440c7804d0db228e42188063109200d445a41878236047454688d50962013401d81c300fa21fc03584650a2a11b402d80b10a2d047608d84b1009a00ec0e0806b08ce141c23f84650a2a121423684630a26114c0e18187023a084c45d8aaf121d04761f883f90726016c0268425084e1b4c05d80b90da2000c03c80cb079605f4424811d031a064401b80631059061e1f883f90726070425881c300b6013401d8425084e061c45d88d5121e0e143d7844702260f1c0c4818d14f108be21888c4830f12c4026803b038201ac2328515096a070c213818711c221d436c41c3950201f40de4187830e0634026803b00b6121c53d41bd91ce0556478843111d903c621287b307961ec203ec07d01e2070c11784b080fb109c119807d0237248c4828431123501f6213823302aa2a34026803b00fa06f403584650a2a12d40aa8a8d0db101f60aa8a8d00b6013401d81bd00d6119428a84b500fa235403fc90f0556241a03ec04d007601ac232851508da016c21284270236084c36980bb086201fc03e87d7146e0eb4517411b8862046a36cc05b009a24d446d89270557094415544b181e203cc48441559502055448480f302aa22ec026803b120e24140e0890f04a20e1403584670a0e12c4140828f121505560e086d707f20fc41c986d901e2013401d806b08ce141c23f805b084a109c40b83850da2084c21888db152a055240bc0f1009a00ec03584650a2a11b402d8425084e24d43eb811b146e084c36980bb075a01fc03e8a2e8db3231421888cc8daf246c2188922887f22dc0cf8816887b207c0cf88d48387109c074823311290676213843d0db10606470819f105902ce01d80b28237119c283847f11c22a344668225038200ec0ce811502a104660db81bf117102ce1c2844680b70d0c49a83f907e2109c493805b00e201cc036889f11da209c1178909033e236c1d5821312360e24499837f0dad016e1a1892700b62a04484405b868624d4026803b01e2070c03584650a2a121402d8a8d0236236a02dc343126a0134078803b038601ac2328515090a231402d88db0756084c08c818080b70d0c4628935009a03c401d81c300d6016c47680b307a224ca151c3a9145d02ce0e1806b08ce141c23f842714f206340c4811302a1016e2328515087e118c289845b0686013401d8427033e061c0c58827031a044c00b805b00ae0a8c0598006922f0e0c49c490f9502243a08ec03b1246047448b405b802e016a442ca8d110924a6559893489431284494484188622102442c8d50a37146c46d44a18862249a08dc21307560cac19681810faa046a0dec4a111aa06f448745179522221405d807b0a2d2216109888495670bcc4374ab185e6219253ec0c51542222251cc825105a0cac155c3ab055528de2188928842308445174885954a215a250c1bb0941047600e82890089046e08e811b145d0006147803b000121fe0d981b711a9070643f81c1038622ea43fc8cd037e)) (q (ReplayFast.packedGroup 6 0x10240bc448d8812122e225822e891310242258a50890f112c155427d881605e213ac275001a09f2242c3f9085d117e52b83f302311126224850908bd120e0bf84df043a0f7c1104219844e08620a4c149022912060ea83d888ff0c34511447d828602e223dc179036e0ed21d9c3c7076511de084824488eb0894089447389aa0d1a236c0c101e911ae1ae801488cf0cfc199446583aa0922231c35d06b60052230c1ad1449035604880d488bf0bec511445d85f6106a223c1430165111616e83348887103c217443f8386061a20cc50b083110f6203817c8877080c02e442980a2013c1f24423880e05e2210c301080a106a20fc1cf0485107607c824487d306b451143e586aa0ed2128c2d906690196019806480d70944147804100d600ea1d6c01d00e60a5401d4393804e01921bdc3c10579030e04080d90185042e1bd810a86fb0f9c217401b803600ea1bdc24109f6037c01781a301050de6129827686ef0844265832e86eb0fcc535436f86a60a021b6c3b9085d020e04b809d010602ca1b5c1db04290da6206842e867712540f8433989c20a0219bc26f077a0cb652980ec85d70ae403342e983fa08ea129c25504a6100a173c1c1068d0b96014809a808b1034211403b80760112140c40706d902d602680b4816f013405b40bb809a02ea020c04105010aa602882a880b3012c02c41f5881607d20f9c40b03e507de20581f685c7102417342ab88120baa153c40905d108be20482e484431024171421f880e0dba10ec40706d1084e203836a8423143428142018a1a13a208ec513023907fe28984b283fb12ac25441fb8956127a0e6c4ab0931072e255848a838712ac23a41c189b613620dfc4db099d06f626d84c28377136c25c41b989b611ca0dbc4fd09e106d627e84b6836713f427141518a4e05420cfc52709d5067627a84768323145425641878a4610a20bec521085105e628f842882a714141f2415189fe0f92003c445000d04c62218006823b10ec003403d81d200f208dc40b02f104662078376822b10440ff4113884e087a07bc425067103d6212833a81e3109419b40ed881e0dd2075c40f06f903262078378818f103c1bd40c5882207f205cc411040102ce20881fa80fb10342104079884e088203bc427043901d62098a5680bb104452340018002201202bc0010ff500fe1de842e807b013403c80cd0169008e27e8488803f2a0400140058a2611aa001c01f11f6046c00180b1003e03140598243000a03dc544842b007e02e2002c01f11e602cc00f818100a20014546815d0226008c08988e5112603d401e8075046e2a3c53d402380a203c407640058006007c05982430302008c002403f82fa0af2011c0b1018a02e408e83e9084a0fec1fc842b084e2a1c064800f0102039c0fe8061029e0dd41378048803f02cc0018001003e200448388eb10ca058c0b48119007a230c457811502a21204268846100462a2454388250196012c03781950042015a011c0030166007c000880102c6230c0b488af022a241c08c8865007a054423e8513091a23ac05880c5084e091c44d8075046e190c0e5817b031a2aa200fc0b1018a0fa421283fb0856109c02880c702c605a401f807715122a1c06481b1019603640048a8303fe012403e801f0046206402e8235098e014407a8a7b07f20fa4215837700de20ac40a817d0b320d9c410405d87d20fc4087820b063a1072011c07d085606c401f8051084a22e441d881b114a233c0118193022a05442ca8481054a1344230805c803f00fc42a885910da214c408883110320454037801f00ae117c22e85070a2a11ec23f848f0262054c1ca81cc80ef00fc002885d11762254473890b115203ac03a8115036a014422383831209001612380510162031400282a7007e04640768425084e032403b8081030e223c4458835022a008c0a880070a3212020c3c425084e032404080f5023200fc0c38075046e29ec0c68a83013e20dc0c78838830f027c41d40ed909e216442980ed00ea08dc53d818d031e2a0c42b40c780021fec06380f780a22a1c06c80cb151200043fa87e3155a1f6c3ef81b7007a03d400f80f70afa015a07bc001031a064454187f281e3010443040c780021f8c3f488a3013e1f7a059c0010166057c0b087f88167000c00080c70166109421380c9001e120c54480b1018a0fa41fc842b01e206040b3837701ee061c15e80b90941061e0088009053609e207bc0b1018a109421380c9001e120c07881810012075438a804911f60afc07b890281e305ac078418180021fe2078c00110021fcc1d5880c818f0004059800307f60fa4212842701e204740b5816703f606040cf818b001e031c04d80e68303000c078816b0162031447d851b0756240a08ec029084a109c26440b9800a0a9405c8658807f00f401f885481e302c40628001084e200440683ab15261fca02dc00f14e5000e000800300b61f940b1887a80b7000c000805b00062a3421580f1030204740b1815d035623ec1098425084e239447e832b0b3e063c453411d8302084c0788003151a00040c3811d02b61fe208ec0010fea109421584270fda06ac08e41878002201a0c0c003151a00043f9816311a103c600181610002057c3fc405b8ff6058c47940038a22016c00180f1120d05f60168a3c81e32424195890f11ce) (ReplayFast.packedGroup 6 0x11d621b80b108e925be1e5887511c1031e063818492cf184c30a8619067e13b24b2c23100ed1426180850889db23842768934900f1394403474584c22034272c74509c9258e1dc836892c3102452f40c786ba031a4afc2630a25257601c8278927314bc49a462b91ca18aa49ac3cb086524ce16c85129253061403b492787ce0fac1c4492383b2088a48fc3f707fe0e2248dc2f312dd0f960bb83e4919f233c272491784c60a9e20482a6912702442048892921f0d04219446b81d60464139846a921707541214497892e07da483c30b120d24260828854920f05f40e0890586820d1a481c3ff1499232620488c88a27102428948fd825a10240c381cd011e07da47dc105047923ce1128a3491e304b440248ed863a295a475c2f500e9239e1fb850e91cb05e40db88e186ae0f2c1d748db838a0f6246ac49703e92346188841a854f05f424a81f3037a0f8c15348cf837a0aaa069c43f01a5135e1a084d691270b5c44948cd8816232616b848a918b098c41842e985d214c2461c2dd145d23061aa8a2e91770d5454c48b9868628d245bc0ff10a922d61d083a30ea122be20284070c6d22a622c8472914f07440d848778022003404d451794c60daa23dc40b0a2d0cd60de84e4856b0ad41ed83dd076a133419a42b594de11ec52c82b4825304a443b48858c26221430d48a583b2226a451c30d06221cea44fc1b7044a21ca221c4270885226e0588112912b0d0c197489388960a9a447c3c90865221630e80f30c291e76442879c91171034408488986422902443c413071122161e487968e970f1c1e5874a91070f1c1e5879891030b641288a5b044121fe52c84d2824309fc1c340c78242031a43ec7490e9d21ee204817d037a10a243bc121023121d60db88738a5a10d2438c58301221e82437c4050812187a420c3c90869201620480910a9f12540fb454d827e03aa2a5c30b061a1d422a4c26109e1151e1d1880c8a7f0c8452b453d880e14ee1aa847a8a730c2c186860289fb0a6427f445590821152079c3c7100902ee07980ba896b0e5c27e447d872a12d2228c20308f90136026805111050ad61ef83348567030407b427d818203d42008222837706ec15a805100960acc0da827c889f04b40cc44238852113c51242b58816014402782b5076e0ef42a4854b076711441d942b5856a102c2a383b90a9e15342288538856b102c29d82b50782108a29dc04f009604b40cc8537839614ce2058186856b102c15a4429811e191a15ac2b50a65108e15a8548837706ec211853a856b114421441bb80a2012c1de853d0a6e0ad427981bb05650ad615a853f0a73014402783b2856b14f41db853b085213cc0dd805100960ee429b85390569108e29e8423085121b6209850e8a73098c29c486987fe0e3a432c1e30225218613184f08eef0e8c1ce83a70f891d261e483c70e911d363cd82630eed1d061ca83a307421d3227dc74709f61d0242ec223046504960928184823f047c0ab485985fa0c0c184878c90af0b64110485594da0d32429c1c90479213e14a8910909302944d147fb876e1fea422c28b0522257222ac455141a0a5c507445585261152420c289051e0a34508421f825a07dc24b821e850b2594142896090770eec217483992c6257c1438966807f103c01f4455852a28521c8c35902310b9e1738432871b0e441f9838c84cf0edc076419184ce064422a483786a6087241ac3bf085d20c616b8220905b255405389429057027c4a14827904e0294055897a904f26040508998904b12dc269482188b21c3a173c2e70a5d207e11c881b83fa14c240cc49303e51316262811a902f0d641c74815804e012205dc32b017513360db84cc9027067c2484811884e10ba406c261100f0d5410e4805867e20141ef83af09da10ca402c33f098e1fe2400c0e301c200bc03347fb86b203b23fcc33f065d1fd6135827100291fce12181c507a91b5620586d48fdb04ec0d447e9880a0c5c20d47e5811a191a3f1c353080e28ba3efc41314d51f6e20587d794da0d223eaca270869054e0a98745837a088238ac3b7085d1c461528a1e8db329bc52c870e8a13288c2858508892f06cc24b46d7811607ca36ac4950435084e1aa82128da71014368c30d08351b3e187865385b208ba325c08701c9191e16b82fd045d190e15283b48b8f07cc262c1cd0989167e16e8a28889b05e422683d28b3305e40d9821c8afb06dc1d84527802e01aa291c451076114860bc851f889a0f5a28dca3106611466208842e8a2f076c5224515889a05e2289c44b0441144620284188a1b00cc033450b8816297a283c3cb14ed100e0bd8a6f15560852093c1270252100a282c4030252088a281c33d08b213541a444ff869e0c82015c02b009113f61d283a10e9513ee1cd839f072e1d1227ac2d9066113c61aa828089d7072451d44e9897a0cc2271c32b0551136e01a809a89b3045c0c985c680830dfc02044d18762133e11284c982ee01da263c1bf0a5e130e1e38432834f069c03344a594aa129225cc06101cd12de5138432883b089420e44b586a6084a259c2d705ee08ba255c2d7095512c61a084ad841e0d240e0852e89570bdc107822f14ba14aa254c1cf049102761048a40813304ec0594009813a002404c44a1878e10d224fc225041d126626a81050691108e0db8422891f))) (q (q (ReplayFast.packedGroup 6 0x188412e82f90c5a0a9442b8881098212ec05881b7144e29643b6890f0c5d13b627685f50c0e1814306833f061617f4548860e8bfb0cfc30686050eda239c058860b111e1af2276ca2309da06d430d82a5110a239c4b341b5861606d2276c5ff067e0a9407984ed0c02239c2fe4a238c2617e4508c25d0ecb0c2c1a08a6914a11d6e10288888dbf0a9420483b488330acc20c459f8016003c04d40e58136039220cc1ef0b3e1064531868e8d07296435e441983de2a4c2138a2d0831134610484648833102c0f7841914de289c2cf8a63112a1dd220cc1ef15261a0c2cf8a6d09a21d6c3b2833f081628d4537822514b21af40588a110831134653684d1081629bc513886d112a1b7a268ca6d0eda02c426888e7876e104c1c88adb14d513462058a6f033e288c47384d09447102c0be81bf14be14a45704775951e1e0a36fc76714461dd2358ca870e491a0e159859f15261ac456e868308261b7c2058a5f09f22a7434e83c70cba294c2ca4a9d881605f40df8a5f0a522b3c1da833f01620a9420c84c30eb91a0e358859f153a102c537819f14be14a4341869907960d5c21a83b1044a05dc03c80b115b11a0e1da833f054a24d43414ae1876a0cfc35e82a5126a1d6254ec05f15be09b454e83bd00be04a44b24adf80be0ef455d4add9526109c5164adb86b2056c1c74ad9881605f40df8a5f0a522b3c34c834112692b561fb8a6a959f0ed435e8a95854a19ea358c59f15261ac4205817d037e104c3478acf01621a6c20cc40b0a3a297416c833f14ae0bd411784190fad1b7e1ac83bd00be2a54076453f882614fa358c6df0816297c29486b08dbf102c0be86df037e02c4567c68f0d7a1a6a49cc2310225223e0df89388bef002c00785f68d631a6c35b888f0d612ad604788c88edb0edc4738ab48b3f2b3c2cf840b0d46297c0be8a6f0a5206fc0cf82b30dbe2b543b6867f121e1a523b6c6df08161e9c3b682d915af0d0c5194ad58eae1e2c487877c80ff01fc29846df8dbe102c1db8ab502320764095833a92070f241ea4123877a240c139812295a3102c0be81bf15a11e960478a248b3f0304058840b159e05f40df87a510f61df42cf87568f4b102c0be81bf0f121e94568c2d915a12b3e5498427077a0da225bc4b709ed2a4e1598422818f031c1114711810e0382211c42310de1c44314845d0c251c4621187110c3e29b4308863110de0b64549863e8ec70964499471194da108c43787110ec61eec1868acf07fe0cfc499825904ce18f4569c3c714f52b3e536842310de1eec552c17d037a06fc5674a3181621fee51886bc8f772a3c30247638da2186a388c45d0c291426316860902fa29bc0df8a27033e2a9448780b10c5e07a61db8ab5120607a40f587f4884729b4211869f0a121c4417b86a68e231424205817d12660964537819f144e06fc0e087630e221a123b1c76f054a243c3dd87fb0f7d07060be81c10f7a0cfc1a34509881605f40df878d0f3e1c443af44d189a21d8a211c4230a11248e0bb89228a0f0edc1c844d18a0e0f2c1ab84d095a30d0c1984aad876e03aa284c5090d1106d616c825d036a215c152817f155a11ca158c33f11521fe20dac25d04420ac40da84c0959f0b64566c6bd045e02c40438a1500160392565c25d12652b2636f8a4d142a002c00982770191039603380e4958f0b6451440c7818e0614562c00b002609da15ac2a505691af616c86bc958705140754abb81da2a8e1ae835b15452ade3b2825d0e692a561368a9482471b7c1de80ed023209b40918aa2952b2aec08c405f877a017c13982bc8def0c3c55b46df87fe0d7450a46038dbe1bda2fbc09b152914e629c86030c620c2c30f4539958614e418b85f6958717ec18886148dbf0c5c36f4abf85ae144a55ec70f0f0504a60948aa2957704d45514ab9934a2554050898c956f0be439f4ab5942a04a41114ab3880a2a3a544ca89054a177a558c70f067a22a2557c357078a0ec243fc34710fe0cca556c33d0c49192e152864a8c7b183c3138a8f0c792aa61848510954b18843048a290c592a8e54e8015017a2852550c40b14c12a760f481eb00292a5608780e095270cf45194239839208e238ac40f0e292a461e382e6951f0a941da4a8d854a03ca544c33d1152287a543c31912112a0e082834a95030d5c1e584d1086929f61e3834114f714942194a7991360cc2539c1d903e128b61db8368903f207c21a4a0d94de289c0fa490f878e0a9451684a1075e05dc11283df00f202c4514490381da240c07543b3854a0ecc5378177144e01dc11284a088870edc2214895878e243a1daca6f14b205e40db833f08ce1fe405883df076a28d40bb8a0c8c970b741a184c7065d07d61a1843283330b7444a4023881614740bc8a55004607d40cc80530c95106604380f901c10e9e18b83a7083129b620783bd102110fe21f80d694cf04ac0644a638816296e0be81c105ee241226bc2f709ad294e0e483d6948f0d640644a458682299a51ec19503ed223e19f888e8e9f29bc1e48a27121d1d0e3a783a1074e1d0a3a7c7c7074a1d3a51cc3bd01d928de1dd8810887f102c21f4a2588162912511c33f126928560c2822294230fdc0894a0f81622836112807893470ee4408498186ba04d408c413786ba04dc08c48e185ea2422230c40508c214723ddc8e10f75) (ReplayFast.packedGroup 6 0x13b403f81e30cb2122432d44ed85661972270c33f11e601da266c70f141e083a244c30f074d11fe19f840914f50f7619f84c2845f081c03e4139880e061c0e58a1d075604e2079ca5f0946214a03fc42712c6017c24486ad0912017c159822f01620d0423f807f099a03cc1ee8331037e14bc21984d3878e1aaa03fc3410b6a1eac0e48105078e01fc219447f868211fc37e44cd8682133438781bf0a5e10cc1e3859a899b0d042dc810506060f1c41283488913101c11780b10566126424444b785d2083a24cc3411505122621389630cce0d042038a5f0a5211fc26186fe88ff1c3c0df852f08660f1c3324023825a008a1f2c40714bd08be11781e307ee07ac1f243e9902a05ba1f2c3e914ad08be526822f07c9119e43a844586aa0ec2211c4270a0a2852094c0c1025110660bc83550af9105e25281f287d32a9c01743e58bee28521ebc2f7157d094612884cd075d0cee096833a876709842fa43a7854a098c42b8881098202c40db83e504450c661318abe855b10242708860845f081c02e41e9810e0bd411740e58016003c07241c183c6081415640e1811e171a017c0e101c600bc04d405f8566017a094c1e31271048e18c872e81e7072452f84a311f5017e53680f3082e108c02f812902461a5409180f3038211243c441c1824603cc20b842303c610140e0875707661e2a0e0c44901e5048e53680f3082e108c0e081e302461e0418683d714ea1bfa091c1e3080a0cfc0918a7515061be20e0c0f3082e108c02f812901e6105c21181c1074e07a21ebc40512110e9e0f18405078e1b4c2d6813914ea1bd20f4c6d30f05070607984170846048c19f840515a61dd43ae40f381e61a8c53680f303d21e7c20487b505ee07020f4c1e905621e020f4c41903d2183430d830f151103ce20c80f3074e18840f487a8874f03cc02f83a7084616ec3c283d702521eda1ebc40903c60f1c09c8a750e050e9e20c81e90c260ac62048a5a836b135448241ad86820c3c17340f394da03cc02f81ad08461dbc09481e30f1a10241d987be835b017c20c81e90c2a102416c850881e729b40d680f30846078c53a40f3835a10640da842701e628b42f040f381e60a942e941b583c6081405980c51482293406c82f501620914112833f086e14a422c81b5152a119a0d6ca6d00be0ac421181ad0ebe0a9407981290f4106b61588423067e017c0d68129074d06b620482b1067e03cc15282f703590e9e16c840914661dea158c33f083207a415886050f760d1e15289248563102415883f707fe0d1c31e8a5704ce0bd43b14347867e2b4a158c2f708122a920f4c1e3056104a60f1814d15460edc0f4826702520462158c207088d04a605e87d2818f050c064405f80be108c0f18a7514da031a091c33f061a0fa4265852b0d7a10dc058822510c9031e02f842303c604a4091878d0f121df43ab8405054a0ecc537878b14b20edc06380b10889048e094805f0562048c3de876b0e76228c56542b188121cc446887a88247017c21181e30252048c2048ac901620ac4468876e85630a9412e88591101048e204871f02460edc53780c714b202c456342ad949a02ca0dac2d902fe116456641ad89321bca094c05f0846078c56480b1025206d40d6833f0e561e7c202831714e106d63c286f5080a1ac20d6c1ad036a1fa43af41b5867e0a9442c887e835b1c6c559872e8253017c21181e3159202c409483b7035a152c0da8735156e1d920dac2d9036a1a0c25d41b583c605341108259157506b60d6805f081206d418582ad08361da2156c05f035a28440dac4090da21ce20d6c05f0846078c56480b1067e1af42658459035a13540da830b068d06d60da847f0e4506d619f82a505ee0c7c50b41298812078c56480b1025206d43da8735074e1eca0dac54b056104a60f18ac90162134c2048129036a1da41d38766836b10240f18ac90162134c50881298b521b84156873682471cec38f83b30e79017e20c842709da06d402f8a2d15be09b409481230c5a17bc30a858b0c5e1024156412389da06d402f8427145a2b7c13681290832048c2c3861b0c3a184c2f583c703920cfc17fc4b707ad048e27681b500be109c5168adf04da04a420c8409024618942c486270bda0ab61e3813983921482091c4091462048a094c3bd0252078c11180bd027211aa0dac1b508320ab430487570ec2078c20482d9159229bc058834314b20cc2156c1b509da0ab43aa871b0dce0cfc17f8321020a24ac3eb42ad836a102415689070e390ab60da84190ba613b40da82ad03c62b240588488893304143eb448986160ac619f88a90d790ab620486dd067e297c17b8498836b0c840da82ad0f121df4393834305ba0c1c4958a32855b0ab4398825d09110ab620482d9055a097417c8512855b2b5c39d41b5855a10640da81e3159202c421382b10a7e17ec17f8ab08bf71cac15280f3145a1cb229fc2ad083206d40f18ac901620ac4269c4090ff50ac620c84ed036a078c15886f50f021c940828319069a13542698469144e2a0429f877e856313b450882b0829b02540a6811485631024370830f121106d60da85fb0c5a1854310825d054a102449988eb0c5506d62fe82ad036a186c15287bb12ce0f7447582b0836b06d436f85fe8bfb184c2fc8409120d13b620c8a6d0eb613b42fd86090c2a)) (q (ReplayFast.packedGroup 6 0x98c106402f807a00bc0ec80e500be0d5435c405f880e230c34f402f80be008c213836907860acc02f8023025200bc07283f711da065c154402f83c607ac09c80b1005e0fdc5538a568273039415186868253078c02f81290c1a0c6430d41298046017c1fb88ed01ca078c0ec840706aa04a415482d902a6098c1d9412983c60764094405f8272008c1fb88ed0d1e0b5c02f413987de008c4d181e303b204e4072845d02a9065e0cb821282ab055416581cb0b2905561658154842724cc1308590839719bc130808f039505561aa84070c4e17e416b8a850a8d04e61f780231346078c1fb81d901ca164c34385d50272295c18e866d07461a4209cc12d06aa101c10984dd05ba0542094c593080e0cec2ea4121878a0482072c40108d9017e28982610ce900f602f82ad025204e407286b9007a0bfc0588221074e098c2dd81550c5108863b48ad10c2100f6342826305ae088426081b3007a2182072c05f055a04a406080e48273017c156869281cb293450a8a4901c904a609484c302720ea217fc0e5142904a620384c302521e12156c023084e0da41e182ad0567042426842ad9272030409c82a98d0e0b5c4af867c82ab0b5c09681548547101c16e83430a35017e02f8407056604a434f42658392207a12dc81b086907fe20988ec80bf04e402f41c184c20e8c4034139880e04a202fc4270046258c09c82b30a1e104c165805f0e6a1e043d987af04c20e8c13f83530792120c273838680bf070402f87b10e6e0b5c0ff405f80be16dc2d482d7072a1d1202fc3c700be106c1d18209008a1cca0e0c5ad0f06017c436877e8273130c09c84130d36101c52f81790a5206dc54086988273130c34d8023084e258c261826504b607042ca869d025a0f1c09c41c1880e175c0be82d7037a0702132c7010dfe168c1e3841b0746295c18e86e084b7130c343420d84c21c8a0ffc2610732201a02fc395078a106a011c02300be0bfa0e5c12d11aa13c20cbc1d9080e0cea094c34305ba05f445c81bf044a29e203fc0c10225008e03f8309004501fe19e802280df05fc0da405f8842008a01ec12b1491008e011805f007a1ee43ca87c9081201bc20081d908da1eb416c83b5054611fa037c03d0046017c3dc879508121f2452f852900de1eb41da807f08fd01be060843a807b008c353803d0046167201ec459025200f41f781d90802101c19d8023080e18fc1aa846d0c520b6419f8211099614ac19783dd054a19044d18610807b11640948023080e0acc01e87b5067e297c537852914b211d435e403d8046101c065820d093e0ab401e817709c21a7a01ec12d080e05e40d984f104ca096c5378a59030e07340e5853b089e065c037805908b600140ff82a9067e1af41a5803d03ed127e01185e288bb101c16c88c0855b101c54782ad025a18a221dc49f022504a609480230d4d04a622c812903c6117421d8a4d01621af42658a5d0d9e021c256445d804604a422e869e895b080c062445d83c61172094c0230252101c35c84ad0d3d130e060893888bb03045268a4888b3008c349443d837e10f2222c1ff08b5106e2038a5f14de22ec27c819f07aa063c22243cd81621c421d4c3190ed10d1e203845c867b101c20d4331878610ba0aac4e510c1008e0aa802305ff017c35042518faa13da0aac15500461a8a115c2a504a107a618989328273101c09c8a7e8383081c06281e900f90556159802302aa1a54203834682ab008c159833d0382109c4b18695041a032c11a8355080e29bc52c8a2705ba0d0c45c8a2f02aa10cc19881df079a08aa0e0c42712c60acc19e802303c608140e080c50162021c06c8245044a0bfc16e834309d210da17fc2ff0efa14a40bf8646867b008c20382b3067a1a541a3ca6f14b219fc0ccc2a503310cf601182b3084e258c32f85970d4a072434a83c703ea147c29642ff89421e9a0aac4c30c5d008e02f80230d56017c01184590566176c20583410d2e0ed452f8529086601fe1d48154804701fc17f82b3067a1a6c2038a6f14b2297c294870f143e1334058815502ee0f84011859a867b101c1aa833d080e297c294834109860d1c34e42ff80fe0bfc15983410bbe101c52f852909da24d4436862289db101c256c355067b05541da42ff80fe103402f81e3040a070406280c101b2021c12482451022071411282ff067a12ac3c0445980fe017c0f182050382031405880c101b209141128697068210dc4108528868f082426881d501f2090c520822505ea12b217fc07f081a017c0f182050382031405880d910220914112845905fe0d1a22cc33f041e14a422c8ac085ff109c4b18249038a0914112833f05fe083c294845909ea2af217fc33f078e0bfa244c2f711890cf619e834789a20f0a19ec42712c61a741e3834105fd01fe02f82b300fe122434b83410d020cf41a386aa867b017c159807f091213b419e869689db1c3437686fd054a0d044928a8e891301fc244850509da14820aaca6f14b2297c294820f0e1e14240aa4521880e148429f8a8f0b4914fe2038a8f14be061c53785f10a52073452c812d041e1c3c11280b114e6044a290c33f080e1bc41aa82dd146a1b645178509844a2292282c48900fe0acc24c84070bda1ba437f85a3025a05e40d988610de913b6203833d867a2a0a244c4890933101c24c44898cca) (ReplayFast.packedGroup 6 0x27fc1788a00802b0b8416f80148b731c843ac82610ee116de09686d48b6b0bf41848692883717142e583950b8504de18483030e7d03b61df80ed026e1fd2174c2030835052e174884080cb04fc0e88aad00ca06c2076c14b01d911361e3844c8297118c0a580ea8ab7156c113855c898b131432944d189a20234045861e8477089c2e641df8796077a066c0cd0475135e113821687170ffc1fb8a8b071504e61b08138805f0d8401744c38986135a01dc017007505ce14f8a9e823f047c0b94041850e01022d7c5a7004516b61e4844c8b53258427c45a7878220422d2c40f1069168e16b830d88120c32225c08d0896191a2abc4070aad166e2cd87cf07961f422cdc3c707921f3227bc4f712a1165e4df89a9014a256a128c25107a5165618182fd060e1c9a13cc03704f1162e0608a148b13125c23e456b933a02944a744b185ee12c2107c227041d121e045808f0ad509be1378486801f002c00780968b0f003c0098ac508d609e2172c2e50102038a29dc53b011a022c30c44b595aa031202fc4b50eee017c1d2839f0f85017e3bb87cb06c21ddc02f457d802606220a3c095028d15de04a854c84e709cc4c084630fea2b0a2b8c0c907fe04522abc0fd14c115561e081b0828f051c2a644c7898e02340478556898f15dc045861c89070d043d1433386821e9a056cab9066625ec0568942866702a4051893c862b0a94263833283cf120c18a414983ce024c0a444fb80120ed225ac4fb096a1d043a9454d83c604522a5c96d123625aa12dc3bb03a2096a2a3c661044e193a18dc663044e194208fc11f02e90c564dc894b01522662126c3150635010612680408a7f1d343e2427b926e24741c288c6807300e413d43818a7e0e041c189208a7f232c1bf88be8a7715d404785548a730f9426a453381fe1f6a016c02d009114860ea81748a0f050c283451b877607441ec4517880e29fa284c40909d5141610387de89ef26d4052899e832f076c0cb44f5881628ea278c3f710d111ae1de846a89db0eec1b4425b827606aa0efc22704b608ea044c1df011207ca273c4e70c3d13a6206832481cb0394319839b0c69139e131861083e30f840f844e582120d42032c2b900c913861a9859889bb10b41ec44d7881e103426644d18af2023c2ac44cd8f2a1e841ca879a8987103c261839b07421e3a261c40f0f260e5c3cc44ad8406242a08cc13f077e0462090c39d024107760ee81f2804f009c033449f8062019a245c3c707610bfe1df82fe890f0ef4075419185fa1e6a00ec01d049e0abc0c8803b80da00ea1edc873036e0ebc25083db0a49121624289d306fe2752242c3830702284a241c82d015e02944d240b780f602da214c20514810cb6214832d127512060e6853288ff0eec0d54475811e2062232c20702862b54059431b8b660c3c2de431586360c542d74129861204a222cc3c908b11176086846488b705dc1b5445988fa10dc26f822509f21fca227c2fb0ae110de4208a9b08f910c64368209144205b220cc407083104c61278025026110a605580a512f1085e0ed82168843024451241d38776074c1ec437b80c20dea20bc3bf0a9904de1df813686e3102c457423d94be14742518a55147a08f21a5c409090d038621481db01c10c36046848a861700dc527809685ff04fc1c8427788c21ae2139c0ed13021fd20cbc417047504d619f84368247103c1db812302861082091c3b7026a048c030813f114d048e09a82cf026a09cc1db8981024603b41ad8197076e04d40918431065210ec15e881510b209da16cc455107109de105822d13d227bc4f1895513da0a5417f4123826a10ec13983b71302048c1ac837102ae09da0cbc0bf0029048e1db8119025610c421d834b0a720b64091830b032e0884186434b886210ec194820b045a0d2a139c3b704e62b0a21dc3b7090110c609a840f134510862428118883704242324379844e28d2196c0ab013e250213bc20b009205c20a9c30902a504d61db8135065907b608480e6826b04d40a2c3b707b104d65278443081e0de40a2813502ce05640b2827703da0604129838d08290de60ea83b7081e0e4408c83f907fe0fcc1ae837902ae00b4105817087df039c071808109b5026e01b809a87bb0764062421982f608621dac827129620ac49e43b390260ec2109c3b7023102fe05f8212862f10bc2e080e28623078c062430d861a1b0c18886c8861b0c3418b43a98752260c49f80a512f90ea61d489450156266a1d4c09f014225321d3c34306821ea21c3c40b10dd08ee113823a8697278c4f6843113e108860bd8220855b0ab43344305844e191217fc305044e0bfa18bc3170d7d0cf642b8702867704641ff835b06ba0454197c09300290bae0f281e7002900ce01982ea8617072c091430586821b8a159c3410565048e37b81230f190836184820c85ff0d0c36042d985b21b9437d830b0e110b663018311061a1b8a154c227055108de4f189e1046e26e210ac22704290ace1a1877c855b089c32a42a986861b1a151c08f09ad088610d82270a2d084e17080f4841b0bf437d415585fa05520f5c2fd0f41072e17d83050b4d065e17d83050e5504e601782fd02720c1c336415385fa054a0aac3070e55054e183872e82730b2c011412985fa16ca072c397074218e202fc3990f9d00be19e802e807b)))) (q (q (q (ReplayFast.packedGroup 6 0x5c60ab81708383118435a415593ea27740e080cf0b0e050612e82610ee5033e12f82610ebd021616c85b281070d3c27b407d8c22278a031c07d058a020c0a0813b00c6078c2fd406382aa01f404184b50276000411681410222025c2fc80851482018c067829f09ed033e07a855b14820bd408880cf0ab6168c154416d880e0afc1018a3482ab05540f1808302820c442fc813b149905560418001045a044419181e710b2059c11b865b0b46157205cc7a109561efa041c07d0166020c0238001022202e40f340ad83a2096c545816c80fb055403e81e3062201740a08099012e0204526407d85d201f405642e980fa000411682e908ca050c2288aad148e1184156859b02a62812174c54900fa09e452085f500fa025216cc79f08061b3203ec2d9069e01f2154c2a90cb50b66192850508ca000411682e9045a0b621aec2ad0663166c4f2407d800211841ae809907ee078c190807d06610d761ae81e30bf90d76190800108c22904198c859045a0ab44f142d989ee0b642e6431788260c9a174c5ed09ed0b6618d83990a8d0afe2038a988487297c29484a1146a0d043de420589561ee2101c205066506961658330800300c4162800081730fdc5358322800302e409d82030002242c0d2802304650696101845d000302e409d81a50046080c00082330485069600081a4850b098c3d041cb8f0e04d43bf4001817200c40b38143027610440e5809d10b200040f241cb840602e41918a6b07e2050c09d8411085e072c0184205840a0d043504205872a0baa0f2c42f03970afc1e140b98406017430780b8834b080c1c940b98172080c05981e502da247c0ab40b9840602cc05c83f70a4229ac191885908c2144a0d1ca1b0a22166a05cc2030166247c05c41558056116205cc0b302e207940ab409585b2115442282848093072c18985b2806301241018031005602e2024c03102aa0254024403186ba00c41608320806305542148205094e00c423281a280632a5c08480b9006207b20d1c155012a10a42538205152e0424174841108ee068c18b81a5078511de102847700ba08ca253c32106b910a6192835d8852113c0a98001094e0adc28c435b819215c41ae835b065d129e0aa84e505a60ba60aa82e90852055409185c102a609d400084a68b8317040aa82e985d20c822e0c429089f054c2274137860e04da2b7c74b10f914860b084f0895b0fd412b446b939e02a44ce444f85b217d20aac44f02aa080c22cca9f01710556227815504061482227c13b02aa12b42ff823283831e7c12e877882ab07041018155089e0c9422c444f8382080c0aa8a6b0fbe11941fb80b30256113a22cc46b13dd113e35b84590b46113a235c46108d5070623081c08a93004400680968107020c05c44c183c6153450a80370bf10e4e0868248850b1154142435987fe095a0e0c1c105ea10a40a941c1838215bc101839303820c94289835909820e8c35744c18d26159c2a486ae8727070419282030a261e842c1808d131a003c1c985ff0b961b6c0c486008383081426081c10fbe1d244f982050fbe11942d8c673072a19c20e0c4c1040a11942d882d70382168c2b145b18d160e8c1e389f28a9302342a445878d9605ec2d844c1898219da2a4c261119e2032260c5650d221f9426081b3040a119453583f7016604ac2a486ac8b031284294817f0b8915be2b785a30e5d15fe0bd85b286670d0c19944598f2e11643c845138b3627c2235c7510fa217041ce83590f9911462fb80b887bf10240bc81b304c208741ef8512889f15fc22c8580819b135c066811a86f70dec42b433b876e28fa0a6c3b70293053419d40ed829203b2202c46b04db0d6c13642ef880a0bba11ec40b0479002e005858683230c240c8413180a204c2180c301089d0d6610183590286031c22885f7806e020a1c9c5f7039e080c04c813b0c260e4a30ac037054106be0c581ae872705d41c583930fd917f62fe805c86f709641bd46138782184a018c0310347068c0334613840604ec0e785f701320e2c0d542fb86020bec30a43978d5a0e5c3594611933e02a44a84483944206aa175c343090504ce175814102661842175c0b3017202541754611865e0bac062460f8466242a306c23103c6017452580768b8f07942e343e98776096c09d81d114420fa40d84065877601922dcc25d0b71182e0a183da8a9700242a546098212008a136c26d147100c6018803501cd181e0e78a968c0b136c04d80c88c07109c28b4335866a0a02300c17b13ad129615288e48437086c25285508bff078c52482030bfb05042fdca4d062217e604080968bef078c10180988beb118433c45f180c2038a13ec27d0cf117be29484a08bdb0c1432b4127824e06222f5c02d02e117364de8959014a269a2e3c00f0229145e41d802e88930a9428b43478b4e04e213ec27d08920d1c396427d84fa112639484490e8d129e208836c84fb0e8455441af878201840d7403d8e5e00f43a34147828e09f2236c4a7069909f613e846d03060052197c095065d11661ca845882430d5c09045c585fa20c2225c40908951556030855480ff078c03f44bf897e191a1e9c3bb0a310f161e283d28b87166c50545c18e861f2445a87d087b70ef41c840cf937625cc06789b085e30f1c1ed42ef880e10243ca42e185c20bcc17789fc85c3) (ReplayFast.packedGroup 6 0x13bc03f8a5d0679047629582010241045e0a1835a808f00042308011040e1c5c05c871306ae00540a1854d03c6011c37281170b8e055c0074117878e050c2a681e3077e015c13981770102122c44f8112808f00042308011040e1c5c05c871306ae0f1c0f1839d04a2089403b8177008e122a05cc01505fe02ca00ac0010022081c00a84610b3602e408ac22d055a243453b40b98022081c00a805702ee11842cd86af08c2106435c405783c600044b2404788d213e41e24015802a0b1400882070002011c02b813b08c20ab4116832310b2280c4e280b9000226444d5809f021e270205cc85908c20ab40438693040a0d9c097404780ae04ec00a8011040e15340438047028e0b1405c40cf878e1aea05cc461064621641d389c714321abc1b38693055605fc23986a6808f004402b813b0a9a078c103801505de0b1404383230172089408985f9008e185205cc46101721184121409588c219a202bc0010022081c2308015016608b41568095071a058c02b8411034a0c8a04ac0010022081c23080b3055a08b400a838d02c6015c20880950541031623086ae816700040f180830719003e0078a150bf2011c04cc1d702dd020e0928964805f0c240f540158022081c000802f00be118400a859b013215344ca8169010625a2056c41504a5020e05089ac805f0044017816902c6020c04cca9f005d025621782b7078502161188928805f00bc0088207010a0b0413a408584fa0c9404a402f8022081c017832700be04dc0d1402f802200bc0b48163153e020e2788114805f00441038001005e08b42fa8461022d00be008820705a6000420885af005e07e4088832910b20ea2017c011040e0ca416984110b5e1534017844e80fb118415640678096033c1cf85b880c70a740b8401588c208b400a402f8a9209e200ac2ad010900460008411002a004451b860c8023004400a82cf0022005416880010022018c0a1813b0256126c03e802f14d60fdc062808700ce29041168a9f010500be1168461005d01f603181430276126c000822d08c21414017c2ad005d018e008801500021044230822d01660fec1b6871507ee29ac156883b0802049c168802f84ea17d4192815302a9008623085b5005e1aba00ac01503c60004010401580c604cc0008461002201f402282ad045a0054198407d80fa12d403e8465000208b400a8087153e02b404c80b30256019c02b8369078629ac1fa83f3056e095a056cad500fb00540008461045a0d72033c2370a8e17b413081e6802b000400a81e300430264306401580021414230891f0166026400a8021055a08b4033820d025207ac0e489de80cf0b844d540158002247c04c8505018a111c23082ad002a08b4208817300ae0792010c159071900561168325153e01f2008c0630022078c04c80228023018c0998011002a04ec0564015802200540338001028200845208a6b05ea0fd41fb80c5010e08b40098189023a232451a80f10565019e135833a804300041168015002606240a0815d08c20474357802104b209a42868a770d6a0d4c0bc81b3043a0a041bf89fb13b625dc1d581930b9100860008011002a11841168141002606240ae824b001a0b34116811d0d5e019c53b816d0d6a0d4c0bc81b30d0a098c10e89d9050225d4095802082bb247c1c680b302ba0c8c03e4141800211841568a4114d60bd41fb81410189005600880150132096c1c583e8802b000403180111112048c2fa8461055a08b400a825904aa06bc17786af0d6a0d4c1cc8598835f0e3448f838901660c5c0ae807c802b004c0c4800108c208b419d88890bea0ab43578859063e27d400a89dc82db1e7c1e5879a802b098414d4011800200440e5826d002a0964134816d05aa06bc2b782a907460e64359416d8636151c11783990bd90056008826d0396000400a820302da06be26986ac82db00040088063002606bc136822d0afa005408e81cb14be14a413682d905b6281c4fb836706c605b216dc33310820baa101c26d045a282c16c820314110b6616f80f085ab08b44f24015802209b40e58014855315bc12e859507bd0a6e3cf857f0d990976441879c835f04ec0d7422f8a8e101c270831a839700440e5826905c5072e008860b0002118411685050bea045e1568859063e1aec35783a314050056000823705fa0c6c11b82d70a8e045c3f1808707b9004600982d3002a0aa400881cb013204ec1fb8171053a08ba0e5c2d3002a0aa4000829b0395079e11b82fd03cd004600880130fea000412e42a98022004c16980150fea09540008461110e0ab417782430d75005615480b302860b8c16c801505b608ba00ac2a90166000404c82e302860b64062808702560bd408b801506ea095a0e5c1d7023d005611680130312047400682d5002a297c0bc848d0a5206cc0e5868b08fa1a42171c35f095a0e2216dc3f507e6095a16cc00108c2166c156822d055227e4059853f0d761abc0958436855310041ac425d88c2097435741e78a8e08dc18d82d706a60cd41714141810e045a097c34b0d25047620381e6822f232411b40cf873e0e943c7408580be170a025c0cf02821e52010c46100960ab411681ef0166270c0ec83650042064c08b80850a6a04bc23c8a2f05b6047212ec461080e166c1568a76846f196c113864883cf102446985870f21)) (q (ReplayFast.packedGroup 6 0x11840268542809f023c344404d8376013402d84270316014402788d8837700040dd8368807b183c16482c708860b0c1908275013a21644f484610079079e1e481ac83cb20f441f842e83c711842e5406d80da1584047855283c30ffc54041df872a0e6433b41cb8002069206cc00100b2023c06c40df81be0d32001c00307420e5a06cc4610999030e1d086b4806b020406180d90069015e203818700ae07340f841c7811e0a9a0d7c4610b39020e4b084d5010506ae20584f50daa061c0e2812b03f6116c0d5406f85ee01ba097c497025d02de07780b6834b118432040678506019a024c2830091066e04789168233109c1a3803f0ce10196338819b0cee046403281af0cea069432241af876e1184445867882330b2409181af0232008a0d7c6450cea04cc0d2c59103b6102c201843b0bd9066e3368675078e102c52f8529094208943d2840b07c207640ed8523099219120b9c40b0a3a0a9c52a825914ce07da0aec413102d053e16e821081e714dc09681c90336102c24a81f701a203ca076c809123a0a2448a40e5878e057206bc23d01ad01ae035859c81bf142c26a40c7881605f2051c31d013902861e385de813f090409d406b80d61aba04bc40908161752046c4d10a9501b6046808b0ba901760138142802720540a1400d802600340a7405981ca03b201ac009012e00d402e404385f6031a00bc0a3129e11ac02189b3069e043406580431366028406c89af09fa272404f89710146253c00b806d00b22742050c0a30142253a051c0431366028c14f84fe814727444e782ed1395027e02189b302e6037c4c380a3013e253a051c043136605cc06f8987102a0a7c05189ce82e7010c4d98173129e04341a7846a82e7205414f8001139e00244c380a381462672050c987013f02844ce40438086253c4ce80a7013e273c0b9898680b301644e64043808615aa0d1c413064904de1138136824304842f884b9010204fc2024121858204840874119823213b20c4c2a505e102562058a6f14c2061c55580f90129060e205818703f61b5409584f506d607140bb847e812b073404a40cd819a061a0bdc40b0a460f845124115860604520b6c3c703e905a623084d082bb0d041734059849e0abc271844500b1045e203811682b300042e840ed81da18da0aac4610d75053616e834306ed052608282a2828f05ec1d9811a819b07f40e681fb0199012e180804a82870b94073414192a6255c195894682770004105413788160f1c1788a5f14de14a455584390656135a099c5a502330fe408c406b825a01aa097c12d06dd04a6205854e80d700042f14019803201aa093c10f01cd04860e7813f0aa9047626383c90a75045e204840b0c2d0456281870e82070d0442a841d146903fe15e82d281f71e3407f857881db19041ca863a818f18c4187861e817300d40a740b38926127404a40ad80c212e40718081013502661f8837c812b046c1e6821681270d4c09682be810b0424400408386062912025c57b05ee15e2007c1c9001d00f6025803c80af101c19c4029850a1dea008c5b30ebe01542bc400f865a25fc4a480a1132d000e356839b0d5100060008011040e00a400780030286118410983ff076e141c02b80950caa159c35c86b501fa077a02bc1430291000e00080110052000c103807c80070004014822d001e015c1dd800280af0044103802908c2015c000822d001e020c065800307721a142a086550a861abc2ce86b9080e298407d810302f6101c51d8187080614f40e381fb03c20a9411f82188007000c28c408380ae004410384610d5e155c2b3407f820a12da02bc0010022081c04a40298052003c21383d28053078c007802900ae050c0a64057801e00a420884270046004410380c50a2e0b440a94029801e00a40a18aad0b8e1302014c02903c600441038461018a101c0bc8a5f036e14a435a8a810d71011e20384e08053003c2088a3701650056082846c801f004410384610d7600040078011040e0054230859b0229005600a80010022081c230800f055a0bfc04a802904ca16cc01bc40914ed00a61e385c90a121e7a007c4610022081c00a8143008e003c014826f01da00dc2cd81e308c21ad402b82250d721a1403f86930d3e10242524057886a14a4298846903fa08e42e485ab155e25bc0bb82a5044603042dd4037802a03b405940298022081c0078029002a050c2a681e3084e10441ad803700ae02b419740378022081c00a8143001e00a41ad825908c2166c0e08037044a01fc33c869303d21a7a01bc1430a9a024c0f18461040e1014005825102ae162c1ce84850ea21c8c1528738805300540a181e30002182c52382ff158a0212007c037001e00540a1854d03c6004410385c7018e055c1388028801f00540a1854d03c6000417f8083001d00de00a81430a9a078c00882070172026401b80c680af060c02b40c788c217e40898223044a05dc0e088410a5211a455786b8813302e400a81430b8e055c014c015028615340f180010822031c51f83fd07e60efc21185f90052026205cc01502861534305830b148d011e000801103c600540a1854d08c2081c38b83c701721c4c1ab80470aee024c23186fb022e1b9413780c70de609642c08225022601fc058822b0e05045e00082070df6078c189811704b204742508a81044a) (ReplayFast.packedGroup 6 0x118404640fb88c203ea0c9c46110e100a62308028832311842cd418f88c21c620c6c4610d09062e23085aa830b1184379418388c21dea0b7c4610edd05ae230857a82cf11842c1416588c217ca0b1c4610bcd058623085e282b7118430f415988c21a4a09ec4610b6504ee23085bc827311843df412f88c21b12092c4610b41042e23086da820f118432a40ff88c21b32079c4610a8903c6230856c81df11842b440ed88c21632074c4610ab1039e230856681bb11842bc403588c204e4536803481b30e6401840cf88c2033c35c40d78142069205fc0bf0075034609e815881970f04030855503a203fa061c20f0bb102de30380b5858a0424104832506a102be17c8030815703f404580d6806b000401a40a9825a04ba037c06f0075000e0018602814f000c41d40a580060db204fc0031455026e0018a3680f7000c4084073800610ba038c0030b5d01be00184251455019e03586bb0d5e16242f1405f8aa2063c10a4057807e0fc428740538a1e0fc44b1403b800200ea024c06f091100ee01d85d680830e74018403b90f61a1a01cc227030500be0018346803b04b402b401784c200c2005c5a70007002c4938003085a0f6400e840d005e064400b81631202238c1e888fe803b002c00e829f09d10076433801d125900d63ca887b0c6d002e005800309b90076179891880371184273401988c2106a006c3950185002e00c800b00060fac1f3842d0712120c005801b00320f9c1f583890006103c2068461024a106c00688ef1166063c46f40198016006200dc01b081a0fb416280f108c20e9c498401b801613a440488b1125e00c4001840f081a10b4149828d122223a413a82b90362208c0ca80488033000c0b7400b8016056c1f383eb071e103423086b5002f0e0413d400b80161fdc47f88f7002e0dfc480401791ea23dc00188e300e6103c2168411002e00e447c801910ee079200bc00311c601cc00b852711f10036206859a8017000c47187f7120223fc1d68453095e010447b4003801a000c0b0815f0fed000e493800b000600c4207840d0036017c1c081d10d6a0e942df401b803a1184493800d081a03cc35a401791ea0ae440e400d800600c4206800d123a0a3401d400d800600c42068297051e0c9448c400b800600c42078411031a002c006816712ba00d2005c18d0016005c0018031003600cc01ac0ed006a213c3ff4035850e0a3c3fe401b9052208c14787d8802f05840b583e707d60e3c206803511fd002e00b818d0036014c0018031081e0fac1f3840d0016244414a82910ffe24640b0831f071e017c167806680a7006c48e403b864a24ba00dc0030062006c14782890016245200dc01b101200760b588fe8037000c018828b050e014c20783eb07ce1034208800b0ffa22ac4898161063e2a7c1a7838f117a210c073889707060344220400b8006002c0c24017800600c41f583e7081a005c00d828f003a05841c7803588c20e0435a401d8fe2064c3f5401b9162064c46e4017915a064c46b40058daa1932001c40d0822001400b816b000600240b488330fba02940cd4003802e05ac0af801b000a1f9c01a840d0fc2029c40183230fde103c1f583e7081a0b4400187fe8037001400b803502be103c1f583e7081a006c446884d0152227419182d11132000e1c7838300061ad200dc0a5015620bc0028017015e0294038803502ca0a0c206841110ce2144191801b068a115c0ce803b0102037404d880f10be0d9c00e8862807701c4065840d109603a40838235027500d645081a110d5005e20688ff000a00d40c58161002e11840d586b4806b00140c583eb07ce05841c74005924e027c20688ff08c20a0c35a81ab002e05843fb82c7081e1034216841100b2036426181e5021600d4004881d10f2216c06580ef00f600ec0548453000a02d426280b683570e0c47b409f881a027a0c5c18b10b50686052816b1011066e206841102d220ba0c5c7f7014a224209ec3cb027905663e083c70f8504f61e487c681e71fbc3ff8385101500c600085f501e600c4436867281e704f42fa80f31116191209ec18b0cae089c0ac8671027a19dc33685d103b611d429484a10ce904f62e880f3027a04b40cd81d10b21066e07983d8831700c433941598bea104c53580f315b60e4209ec8db0435019611381aa806300c41b08001027900c6338803107ca14a403283cb0ce901962fa80f3086a222c18240318cae019401885d080cb195c2fa810d00ca19dc20581df0b59046617a8ab481e70564032818b0cae068421585f501e619dc4b1866a81e7066c2c881a10bea103409681c901e6086c33586450232157a0d0c19b0b2204b42058179036619d4430866c81cb0bd4072419b878219ac0cd866c831717d40c5886d034219dc0dd83bd0b6106ee0d085f50412011401883c306c204f20c5c18b0cee068608685f483170f3c2fa820910da15bc4f940b3816617ba0a2c3b7028a06840b2845f01d60a641db8145034205940c5845e8353026c1da41a194d60fcc1338a41053229040c5c2c9064104f603285d0821b082401e404d82c60572003c04d000d036e43d868880b7105c01140458952016c02281cf01b610c40d440db813a04f4521404594d60fdc1f8805b083e103440a8045021a10bc06d81a110b9016e3ef81cf023d014628f848e809b))) (q (q (ReplayFast.packedGroup 6 0xaac0ef8715014a006c062401980160044014801880230004004800102d200440aa800b0646216442380a48023002c00881ed064621644c188c901f50046002815503a601a407c800100160e1c0398001000a05540e9800b02d2023442c88cd0021002e0068004800f102416b8150800b001400381cb004a00840028007032611ec005810a804b0014010800702ce072c0f180c7031d001e0ac80270042056401a8059081209dc0c381fb00720f1c2048187039a02440fb8179036e070c01b8227045203cc2108893011207740bd83e1004a0ebc1278131000e11bc23884d901aa02ec53d403984ee03bc26b8137016200ea01ac03502b1004e0488012806b09dc1e38005001600d40d740278042112c0784021800a0554010815904ee01ac1e38027006b0724028402784ee00d40c2864b004d008603e800500b2102c010818f03f229da010c07d020e025402c400580020e1c02b82c9000a176452f8529007200841078162807317641c380e9020201ca002c05700020b240258039000a0e1c5378aab0a16128c0ed86d500ca017c09e40658daa0e1c0be81bd14de2aac28584a303b620c402f824c809700140258021038e03fa025c2c9000a0564449804b157d00e600281c7010a015c01c80fe80af00040b2865b038e0016000800502ca21ec32d4005800201dc010800501fe056c01c813d01fe074403c400580ee001402b80010042058c1c3819b05a2176202bc01702460312002c077004200141dd805700ca098c09980c480af0484166805680cb0194097400580ee298c01080a905920012054ca6304b204ac55680c504c604b40c582cf027501de03b80a90592096400080ab14c60582055c0010bb205ac09d88f1100a03140958aac815301dc0008387027a03740ad8187038602aa03bc001070e02140b0807701fe033406e4077810a00041c381610152147452e80b500ee12ca05ac00100720582054c085000205841dd806505921932010c4270e2a008204dc87b02b1021604d800b80020584005840b0a3a2954537819f14be14a4073827702aa021436b409f818203d2042c3e10365011e0d0804680f316dc062407781de024407f402180160082039c5d900862152035c00b035d00d6005803480cf13d4112811300ee02c406081770569015606081128053008c005c02900ce030416e8067018202c40ca80c500aa01dc0ec800b04ee101c1aa8211099628a40c6405580ce03040588427014e0654062817704ee0d54005805509e606dc0df852d145205b40c14067884e029c0ca80c5080e009c0148079022605dc0ec827706aa027c02a814f09dd00a601480b7046101561d8864303f900a604d8195018a09dc01480c100aa089407a8401044605dc067846680ab00a40608113080203d2014c09b04ee01c403380290272060c1528195018a0d54203805507c607643fc8113037e0894297813480cf01c40148195018a09dc1e38067089205ba033c277032a03141aa8407151a0f3c16e81ab0a5211a42808923091500a6058809b005204e4038816f04ee0d0c18a405583060a940a64029832a031421e8029033209da014c33f013602c403881ab097a2992013c0c10075004e05788c8801b009c009800d005202a4042803f00e6019c112824701f20152033c0730816004c16480cf14ed00fe00980a9010a00040f8801304ee00a40008027007e0704094812b07b601aa01fc1af004e0d5c1e58147020e109c052803f00cd015621f81af00aa0632054c01304021392049c49f07dd021600980e6805300040098161004e021420581d3005229ba042c013000212040b04029833e289c0f9802902aa0f840ec81b104ed01ce009805980020582014c19d03e50036162800d00260004013832509ca00a2006c00d02be0e3202bc017018900a6004832502a6263200cc19d1449003600980010382073c0ea81c5004e09dc0c88357001a00640b0814701fe01440854019827a03b40708124801b004c0e08001001a0e1c00c802902b609dc1ab81b88053070413b8001070e009c0ac8525091e05cc0db81e08033004c0ea8154801b004c0e781d5038a000406281c1004e01cc02b801900b2003405482cb0051015e1b880850a2a015a042c0c5012604f40f183c90b520f52039c1c1018a07d4039801702b6024c09e4073818a20dc26f84f900ae087c48181e280af240c0d240138146082400080270026143c1f9802d0012181402b80810109004e16480a30412000405a8109016e004c0c0807305820f0a08ec849136d02d605182090002009c004802d931e02d44c4898b006200b449e40b583d6262a013c027000205a4104803d004e00040b4886d0a76082405a811d098e01044f941ed800205a205ac001004e028c0b44027803e021c0f68109016e01cc15d8027016a0ed2100c2c5064907f61e3818283f30f1c13b41f58382036406241a3864a068c53541f18896056a018c28f006107ae143803083d30c1c01841e584fe00c207bc3a3006100ee07b803a81eb03d401d40c1818200ea0efc425007507460a28158810b02dc04241bb881228320dcc2d714be123c5178529036e06ce0ec81b18916133c25041ab8306225413b40c7818e06e405541a184be00c20cec1db020d066e1a08378832b0efc03d406788c2019a008c461002101ae230806a811b) (ReplayFast.packedGroup 6 0x71c002401b802a015c038807900362ad40024007800e124200dc2f500f900560078005002a1a2c01280af00350096004800f009a1a2c0a482d10d41006e0078015000a2ad434540158012001420580150036009406c8027006a29dc023808d005e19ea012c071081624241688688803700240f482d10035005643d800580420024002801480430b240044015809e1764082801b06820d2429c85da801f0014004c001001200ac0478691001e0024015808f00e2008400a802501f201c401a80290c9202cc3474025805600240478071001e2a8200ac0250b2a0052010c00f001200ac0478071004201fc0124021801e0024015808f011202140388043029603e41a8400f801200ac0478071011a00dc0478071004a006c0164009801217542f085d9014206b2004c5e1012e002422685de801300cc015806d006217542f0822500120224045804307ee009c0dd80548013013c043804101ee010c2ed800d00120bfc010800f0b0900ce01985850bc2025c275804e806717542ef803309421782019c2fd005614a40bf80330bc2174c32588c503be16942ed40338a5201b40bf837b00dd00ae0158001097e1752015c033005601c2019c02b00761a243488033006f1a3c348840b006e164c0e4803500f600e41de867b0c96019c200809e807300d4345802f078500de21385a5006e1a2a019c08d0c92046c2488a2709421a3a014c69100f600f401c8593039200d40f783bd0cf61a3c033864b07fe00a40198092807b109c2d2803980721a2a01dc303005b041406f402b85fa2332014c0c101c5009e00083cb0bbe0f2c43d868e801300f400440218076002200eca6f144e2ad4013401990f61762006c09b007d002600483f3008900260168029008a0fd451c8001003a00340028021003204ac17a800900b600ac0438605010204a446480f50bc2174c2ef808d031100ae000802d003a003409f8021005228e4004802b01220ed2015c09100b9002600c80010012017c14f83b4805300b4006837300510086010802d001a04fc002804b005600360168021001a01844c080eb02ae17aa030c00d005a007400283bd05a500360168021003a0064000826f00c201141f980c904e20a740ba8171034e02442cf800d09f5018601680210032260403180ea8097019408f40438d1a023c2ee402d803a0004016868b009a1a840a485da805b0074000802d0086036c2ec4043803a00840218001022e238400c40438096014c02181e700e100b6000802d00e2013c47e851b00a100b602283f7003a000401685d90baa041404184b10aa60894018811300aa02c408a402d8002045c00e801905ea242406d40298132011200fc061015a0fbc065401d8002006400e8009010a01b4016401d8032028c00f834f010a00041da81a90b9a020405f801d0281007e04e80a3003e0004052804507e600a404983b50b3e02e40b840939472024c0644029814e16940548019010a00a42cb40a99342279c17989ea814b0d3c00c40a38032021440a8001069e050a04ec019010a068a002c145000900360068126813700345534095801a121a048c00d021d02360068236811723b4002408983fe0012042c31d000901f652b800480f3104c0024077801a157203ac00d0e0901ce006866480e3003432d406b801a1baa034c00d0ddd019600681d680bf00340884059801a1c1a02bc00d0e15014e006866280a300342c7404f801a173a026c00d0cc1012e0068666808b29ac0024043801a197a01fc075000900f60268004807700140af815c8073102c3488037806e11343474037800a03dc1ca81ff0d19002e0058572806b002c2b04031801a08ec2e7402981a2005c12e4027801a17a406185e48017002c01486890682006c299400b80021754002800d00160b4434881ff0cb6102c07e808b032e1a34324814b044a001447683f71136034a005c0270052003432d80fd0116065c32484270016029c2c9400b800a051434582cf001619ea014c0010ba9009e00085d5001a1a4432d80fd0116000400480270d1a07940208992804f001400080090826295c1a7868f078e2612006c00504120014014809d05ea2ad40068689006200dc0138029081600d43a78574806b001400686890052102c04e82f5116d00c601e8691000a0034086803101061a92018c005021a1594013c005008a00c4304802680630014013810901f200a4205809d05ea00c442a8688806300a40708005004e0424014840b013a0bd4081864c804f009c25480311001009e12481cf000a00d405e87df0062000402e83b5004e136c0b8403584660912018c005048a00c40518071046500a600080350052174a01ac005007600d40a28038806b00042f080050002177c01a80a30bb2039404e403b80021754002809d05ea0c62014c005013a00a4000803b0bc2001400080a30bb20cdc08b8a7d0bbd00ee0298004807300042ed403790da001201ac005013a00341904031800a0274014c03f0641009e000859e804b013c2ec40218fbe001200ec0310239006e18182fd0d11006652080048023077c053400b83420072002c0050002003404d800b079e0e1c2ec8a5f068214a406b8432801700140aa81d3001600440148059003204f407f86d5025a10ec062401980b2023c000838702aa002c00c817d037a17640ad80430d9e)) (q (ReplayFast.packedGroup 3 0x2e2b1800b00260012003c01b002a0034029800500e60d5404a807900fa0bd4038800707c60c3403b400d803a0034008400780e2001c0f940118012004400d8071000a007c47e8050803f0b3c166801e803b005402940118012006c015802d00e200540028011003a01a4131802e803b01c401f82f5012a2332008c02b003600b40388015003a0044011802900d2012403a402980e200fc17a8831097605fc52c81b500d6066402c40238056006c0168071000a098c531806a803b00ac00d802d00e20014205802904c601ac17b8023003900be038801507ae01d2016c0150112014a015c01b00e2005c014c071004f) (q (ReplayFast.packedGroup 2 0x140048089007e0bd455a86888017000400180250009002601080090d1a0ac400080190d1900260008014800700040078005001a000c08c803e800700340058005000e1a2c03c807d05ea002400180110a36164a008c12d0c920884347400d801a0054346400d802a0034354400b801600d4006c017004d) (ReplayFast.packedGroup 0 0x1e000c00080070932002a001c0030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17262 : (runProg 6 (evenMask 217) (s17262,get4 s17262 0) p17262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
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
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h27 h28 h30 h43 h46 h54 h61 h63 h64 h76 h84 h91 h94 h103 h104 h106 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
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
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u75 := (R (R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91) u107 107)
  have u20 := (R u84 Z970 84)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s17262 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6008 u101 101),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1340 u94 94),(R Z7791 u111 111),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u121 Z2963 121),Z5360⟩,⟨⟨(R u65 Z418 65),(R Z6268 u99 99),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1788 u39 39),Z3505,(R (R Z5458 u27 27) u91 91)⟩,⟨⟨Z774,(R (R Z6566 u28 28) u119 119),Z774,Z774⟩,(R u43 Z2248 43),Z3835,Z5629⟩,⟨⟨Z1049,(R Z7072 u28 28),Z1049,Z1049⟩,Z2620,(R Z5047 u117 117),(R (R Z5764 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6072,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1497 u94 94),(R Z3120 u128 128),Z5390⟩,⟨⟨(R u12 Z548 12),(R Z6342 u116 116),(R u12 Z548 12),(R u12 Z548 12)⟩,(R (R Z1868 u99 99) u116 116),Z3611,(R (R Z5488 u27 27) u91 91)⟩,⟨⟨(R u65 Z843 65),(R (R Z6650 u99 99) u119 119),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R (R Z2290 u76 76) u106 106) u107 107),Z3878,Z5658⟩,⟨⟨Z1112,(R (R Z7249 u28 28) u75 75),Z1112,Z1112⟩,Z2677,Z5233,(R Z5786 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6136,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1649,Z3322,Z5415⟩,⟨⟨Z635,(R Z6424 u99 99),Z635,Z635⟩,(R u104 (R u103 Z2058 103) 104),Z3712,Z5524⟩,⟨⟨(R u84 Z904 84),(R Z6753 u75 75),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u63 (R u43 Z2407 43) 63),(R (R Z4361 u27 27) u91 91),Z5693⟩,⟨⟨(R u7 Z1148 7),Z7457,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2818 126),(R Z5299 u117 117),(R Z5853 u117 117)⟩⟩,⟨⟨⟨Z293,(R (R Z6208 u75 75) u99 99),Z293,Z293⟩,Z1726,Z3378,(R (R Z5437 u27 27) u91 91)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z6492 u119 119),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u121 Z2128 121),Z3778,Z5590⟩,⟨⟨(R u84 Z1002 84),(R Z6861 u116 116),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2560,(R (R (R Z4956 u27 27) u91 91) u106 106),Z5725⟩,⟨⟨(R u57 Z1254 57),(R Z7693 u28 28),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u57 Z2946 57),(R (R Z5324 u27 27) u91 91),(R Z5962 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6022 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1438 84),(R (R Z7795 u111 111) u119 119),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u62 (R u57 Z2971 57) 62),Z5366⟩,⟨⟨Z446,(R Z6292 u119 119),Z446,Z446⟩,Z1822,Z3531,(R (R (R Z5466 u27 27) u91 91) u106 106)⟩,⟨⟨Z800,(R Z6592 u111 111),Z800,Z800⟩,(R u43 (R u12 Z2252 12) 43),Z3859,Z5636⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z7129 u28 28),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R (R (R Z2660 u99 99) u116 116) u119 119),Z5200,(R (R Z5770 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6094 u116 116),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u63 Z1562 63),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z5395⟩,⟨⟨(R u12 Z555 12),Z6368,(R u12 Z555 12),(R u12 Z555 12)⟩,(R Z1893 u39 39),Z3619,(R (R Z5494 u27 27) u91 91)⟩,⟨⟨(R u65 Z856 65),(R (R Z6672 u101 101) u119 119),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z2294 u76 76) u106 106),Z3882,(R Z5666 u106 106)⟩,⟨⟨(R Z1123 u94 94),(R (R (R Z7256 u28 28) u75 75) u119 119),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2731,Z5250,Z5821⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z6168 u119 119),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,(R (R Z1658 u94 94) u128 128),Z3331,(R (R (R Z5421 u27 27) u91 91) u106 106)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z6444 u116 116),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,(R u104 (R u103 Z2064 103) 104),Z3735,(R Z5544 u106 106)⟩,⟨⟨Z908,Z6782,Z908,Z908⟩,(R (R Z2477 u46 46) u64 64),(R Z4539 u117 117),(R Z5698 u117 117)⟩,⟨⟨Z1197,(R Z7589 u28 28),Z1197,Z1197⟩,(R u63 Z2830 63),(R Z5308 u117 117),(R Z5858 u117 117)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z6224 u75 75) u111 111),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,Z1739,Z3388,(R (R Z5441 u27 27) u91 91)⟩,⟨⟨(R u7 Z707 7),(R Z6506 u99 99),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z2161 u46 46),Z3787,Z5600⟩,⟨⟨(R u84 Z1010 84),(R (R Z6883 u116 116) u119 119),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R Z2581 u54 54),Z4977,Z5730⟩,⟨⟨(R u121 Z1279 121),(R Z7744 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2950 121),Z5341,Z5972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6036 u75 75),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1459,(R Z7813 u116 116),Z1459,Z1459⟩,(R u126 (R u121 Z2998 121) 126),Z5371⟩,⟨⟨Z459,(R Z6310 u28 28),Z459,Z459⟩,Z1832,Z3563,(R (R (R Z5470 u27 27) u91 91) u106 106)⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z6602 u99 99),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,Z2256,Z3864,Z5644⟩,⟨⟨Z1079,Z7141,Z1079,Z1079⟩,(R (R (R Z2664 u99 99) u116 116) u119 119),(R (R Z5210 u27 27) u91 91),(R (R Z5775 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6104 u75 75),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R u63 Z3231 63),Z5401⟩,⟨⟨Z599,(R Z6394 u116 116),Z599,Z599⟩,(R (R (R Z1945 u40 40) u46 46) u54 54),Z3645,(R (R (R Z5499 u27 27) u91 91) u117 117)⟩,⟨⟨(R Z887 u20 20),(R (R Z6702 u111 111) u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,(R (R Z2318 u46 46) u61 61),Z3886,Z5680⟩,⟨⟨(R Z1128 u94 94),(R (R Z7359 u28 28) u111 111),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R Z2741 u54 54) u61 61),(R Z5271 u106 106),Z5829⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6178 u75 75),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u1 Z1672 1),Z3341,(R (R Z5426 u27 27) u91 91)⟩,⟨⟨Z663,(R Z6456 u28 28),Z663,Z663⟩,(R u104 Z2073 104),Z3756,Z5561⟩,⟨⟨(R (R Z938 u20 20) u27 27),(R Z6839 u28 28),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,(R (R (R Z2503 u110 110) u111 111) u128 128),Z4932,(R Z5703 u117 117)⟩,⟨⟨(R u84 Z1221 84),(R (R Z7594 u28 28) u111 111),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2885,(R (R Z5315 u27 27) u91 91),(R Z5869 u117 117)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6240,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1754,Z3447,(R (R Z5448 u27 27) u91 91)⟩,⟨⟨(R u7 Z719 7),(R Z6532 u119 119),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u43 Z2198 43),Z3806,(R Z5604 u117 117)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z6961 u28 28),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z2596,(R Z5014 u106 106),Z5738⟩,⟨⟨(R (R Z1310 u28 28) u30 30),(R (R Z7765 u28 28) u119 119),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u121 Z2954 121),(R Z5348 u117 117),Z5982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6056,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z7849 u111 111) u116 116),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R (R Z3092 u59 59) u64 64),(R Z5377 u106 106)⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z6322 u99 99),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,(R u104 Z1855 104),Z3570,(R (R Z5483 u27 27) u91 91)⟩,⟨⟨(R u1 Z823 1),(R Z6638 u99 99),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u12 Z2260 12),Z3874,Z5650⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z7192 u28 28) u75 75),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2669,(R (R Z5216 u27 27) u91 91),(R Z5780 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6124,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z5409⟩,⟨⟨Z623,Z6408,Z623,Z623⟩,(R u104 Z1963 104),Z3677,(R (R (R Z5504 u27 27) u91 91) u117 117)⟩,⟨⟨Z899,(R (R Z6712 u116 116) u119 119),Z899,Z899⟩,(R (R (R Z2345 u101 101) u110 110) u111 111),(R Z4275 u106 106),Z5685⟩,⟨⟨(R u7 Z1141 7),(R Z7449 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2812 126),(R Z5288 u117 117),Z5841⟩⟩,⟨⟨⟨Z269,(R Z6192 u75 75),Z269,Z269⟩,Z1712,Z3357,(R (R Z5432 u27 27) u91 91)⟩,⟨⟨Z679,(R Z6472 u101 101),Z679,Z679⟩,(R u57 Z2089 57),Z3762,Z5578⟩,⟨⟨(R u84 Z997 84),(R (R Z6846 u28 28) u116 116),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u121 Z2535 121),Z4950,(R Z5712 u106 106)⟩,⟨⟨Z1235,Z7652,Z1235,Z1235⟩,(R (R (R Z2926 u116 116) u119 119) u128 128),(R (R Z5320 u27 27) u91 91),Z5954⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z6254 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1762 u106 106),Z3488,(R (R Z5452 u27 27) u91 91)⟩,⟨⟨Z758,(R (R Z6546 u28 28) u101 101),Z758,Z758⟩,(R u43 Z2244 43),Z3827,(R (R Z5613 u106 106) u117 117)⟩,⟨⟨Z1025,(R Z7042 u75 75),Z1025,Z1025⟩,(R Z2610 u116 116),(R Z5019 u106 106),(R Z5748 u117 117)⟩,⟨⟨Z1328,(R Z7775 u119 119),Z1328,Z1328⟩,(R u121 Z2958 121),Z5355,(R Z5992 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6014,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1431 84),(R Z7792 u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u121 Z2964 121),Z5361⟩,⟨⟨(R u65 Z421 65),(R Z6272 u101 101),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1818,Z3517,(R (R Z5459 u27 27) u91 91)⟩,⟨⟨(R u12 Z775 12),(R (R Z6568 u28 28) u119 119),(R u12 Z775 12),(R u12 Z775 12)⟩,(R u43 (R u12 Z2249 12) 43),Z3837,Z5630⟩,⟨⟨Z1054,Z7078,Z1054,Z1054⟩,Z2623,Z5054,(R Z5765 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6074 u99 99),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1498 u94 94),(R (R Z3123 u116 116) u128 128),Z5392⟩,⟨⟨(R u12 Z550 12),Z6356,(R u12 Z550 12),(R u12 Z550 12)⟩,Z1876,Z3615,(R (R (R Z5490 u27 27) u91 91) u117 117)⟩,⟨⟨(R u65 Z845 65),(R (R Z6652 u99 99) u119 119),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R (R Z2291 u76 76) u106 106) u107 107),Z3879,Z5661⟩,⟨⟨Z1114,(R (R (R Z7250 u28 28) u75 75) u99 99),Z1114,Z1114⟩,Z2678,Z5239,Z5818⟩⟩,⟨⟨⟨Z141,Z6138,Z141,Z141⟩,(R (R Z1654 u94 94) u128 128),Z3323,(R (R Z5418 u27 27) u91 91)⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z6428 u101 101),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,(R u104 (R u103 Z2059 103) 104),Z3713,Z5525⟩,⟨⟨(R u84 Z905 84),(R (R Z6754 u28 28) u75 75),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u63 (R u43 Z2413 43) 63),(R (R Z4363 u27 27) u91 91),(R Z5694 u117 117)⟩,⟨⟨(R u7 Z1149 7),Z7531,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2821 u117 117),Z5301,Z5854⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z6210 u75 75) u101 101),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1729,Z3382,(R (R Z5438 u27 27) u91 91)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z6494 u28 28),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R Z2157 u46 46),Z3780,Z5591⟩,⟨⟨(R u84 Z1004 84),(R Z6865 u99 99),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2563,(R (R Z4960 u27 27) u91 91),Z5727⟩,⟨⟨(R u121 Z1268 121),(R Z7737 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u57 Z2947 57),(R (R Z5325 u27 27) u91 91),(R Z5964 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6026 u119 119),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R Z7796 u116 116) u119 119),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,(R u62 (R u57 Z2972 57) 62),Z5368⟩,⟨⟨(R u12 Z452 12),Z6296,(R u12 Z452 12),(R u12 Z452 12)⟩,Z1826,Z3534,(R (R (R Z5467 u27 27) u91 91) u106 106)⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R Z6596 u116 116),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,Z2253,Z3860,Z5638⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R Z7130 u28 28) u99 99),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,(R (R Z2661 u116 116) u119 119),Z5201,(R Z5771 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6096 u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1574 u27 27),(R u126 Z3197 126),Z5398⟩,⟨⟨(R u12 Z557 12),Z6370,(R u12 Z557 12),(R u12 Z557 12)⟩,(R Z1897 u39 39),Z3620,(R (R (R Z5495 u27 27) u91 91) u117 117)⟩,⟨⟨Z864,(R Z6689 u111 111),Z864,Z864⟩,Z2310,Z3883,(R (R Z5668 u106 106) u117 117)⟩,⟨⟨(R Z1124 u94 94),(R Z7261 u75 75),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2735,Z5266,(R Z5824 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6170 u75 75),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1659,Z3333,(R (R Z5423 u27 27) u91 91)⟩,⟨⟨Z652,(R Z6446 u119 119),Z652,Z652⟩,(R u104 Z2067 104),Z3737,(R Z5545 u106 106)⟩,⟨⟨Z909,(R Z6783 u28 28),Z909,Z909⟩,(R (R (R Z2478 u40 40) u46 46) u64 64),Z4543,Z5699⟩,⟨⟨(R Z1203 u20 20),(R (R Z7590 u28 28) u99 99),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u63 Z2836 63),Z5310,Z5860⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),(R (R Z6226 u75 75) u116 116),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,Z1741,Z3441,(R (R Z5443 u27 27) u91 91)⟩,⟨⟨(R u7 Z710 7),(R Z6512 u101 101),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z2162 u46 46),Z3801,Z5601⟩,⟨⟨(R u84 Z1013 84),(R Z6884 u75 75),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R Z2582 u54 54),(R Z4981 u106 106),(R Z5734 u117 117)⟩,⟨⟨(R u121 Z1280 121),(R (R Z7745 u28 28) u111 111),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2951 121),(R Z5342 u106 106),Z5974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6040,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1461,(R (R (R Z7822 u99 99) u101 101) u119 119),Z1461,Z1461⟩,(R u121 Z3046 121),(R Z5374 u106 106)⟩,⟨⟨Z472,(R Z6312 u28 28),Z472,Z472⟩,Z1833,Z3564,(R (R (R Z5471 u27 27) u91 91) u106 106)⟩,⟨⟨Z811,Z6614,Z811,Z811⟩,(R u12 Z2257 12),Z3866,Z5645⟩,⟨⟨Z1082,(R (R Z7156 u99 99) u116 116),Z1082,Z1082⟩,(R (R Z2665 u99 99) u119 119),(R (R (R Z5212 u27 27) u91 91) u106 106),(R Z5776 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6110,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z5403⟩,⟨⟨Z606,(R Z6398 u119 119),Z606,Z606⟩,(R (R (R Z1948 u40 40) u46 46) u54 54),Z3661,(R (R Z5500 u27 27) u91 91)⟩,⟨⟨(R u84 Z892 84),(R (R Z6704 u111 111) u116 116),(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R Z2319 u46 46) u61 61),(R Z4239 u117 117),Z5682⟩,⟨⟨(R u7 Z1132 7),(R Z7413 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2743 u54 54) u61 61),(R Z5275 u106 106),(R Z5832 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z6180 u75 75),Z247,Z247⟩,(R u65 Z1694 65),Z3351,(R (R (R Z5427 u27 27) u91 91) u117 117)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6457,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u104 (R Z2082 u72 72) 104),Z3758,(R Z5562 u117 117)⟩,⟨⟨(R Z940 u20 20),(R (R Z6842 u28 28) u101 101),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u57 Z2509 57),(R (R Z4937 u27 27) u91 91),Z5705⟩,⟨⟨Z1223,(R (R Z7612 u99 99) u101 101),Z1223,Z1223⟩,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R Z5316 u27 27) u91 91),Z5918⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6244,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1757,Z3456,(R (R Z5449 u27 27) u91 91)⟩,⟨⟨(R u7 Z720 7),(R Z6536 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u43 Z2207 43),Z3808,Z5606⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R (R Z6998 u28 28) u111 111),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z2605,(R Z5015 u106 106),Z5741⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z7768 u28 28) u116 116) u119 119),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u121 Z2955 121),Z5350,Z5984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6060,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z7851 u116 116) u119 119),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R Z5378 u106 106) u117 117)⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z6328 u101 101),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,(R u104 Z1857 104),Z3589,(R (R (R Z5484 u27 27) u91 91) u117 117)⟩,⟨⟨(R u1 Z828 1),(R (R Z6644 u99 99) u111 111),(R u1 Z828 1),(R u1 Z828 1)⟩,(R u12 Z2261 12),Z3875,(R Z5653 u106 106)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z7198 u75 75),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2671,(R (R (R Z5218 u27 27) u91 91) u117 117),(R Z5781 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6128,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3317,Z5410⟩,⟨⟨Z625,Z6416,Z625,Z625⟩,(R u104 Z1966 104),Z3707,(R (R Z5506 u27 27) u91 91)⟩,⟨⟨(R u84 Z901 84),Z6737,(R u84 Z901 84),(R u84 Z901 84)⟩,(R (R Z2346 u101 101) u110 110),Z4291,(R Z5689 u117 117)⟩,⟨⟨(R u7 Z1143 7),(R (R Z7450 u28 28) u111 111),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2813 126),Z5290,Z5845⟩⟩,⟨⟨⟨Z270,(R (R Z6194 u28 28) u75 75),Z270,Z270⟩,Z1720,Z3372,(R (R (R Z5433 u27 27) u91 91) u106 106)⟩,⟨⟨Z680,(R Z6484 u111 111),Z680,Z680⟩,(R u57 Z2093 57),Z3763,Z5584⟩,⟨⟨(R u84 Z998 84),(R (R Z6847 u28 28) u119 119),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u121 Z2541 121),(R (R Z4952 u27 27) u91 91),(R (R Z5713 u106 106) u117 117)⟩,⟨⟨(R u57 Z1242 57),(R Z7653 u99 99),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 Z2935 57),(R (R Z5321 u27 27) u91 91),Z5956⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z6256 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1763 u106 106),Z3491,(R (R (R Z5454 u27 27) u91 91) u106 106)⟩,⟨⟨(R u12 Z764 12),(R (R Z6548 u28 28) u101 101),(R u12 Z764 12),(R u12 Z764 12)⟩,(R u43 Z2245 43),Z3829,(R Z5615 u106 106)⟩,⟨⟨Z1032,(R (R Z7043 u28 28) u75 75),Z1032,Z1032⟩,Z2611,Z5040,Z5750⟩,⟨⟨(R Z1336 u94 94),(R (R Z7776 u99 99) u101 101),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u121 Z2960 121),Z5356,Z5996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6016,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1433,(R Z7793 u119 119),Z1433,Z1433⟩,(R u62 (R u57 Z2966 57) 62),(R Z5363 u106 106)⟩,⟨⟨(R u65 Z422 65),(R Z6284 u111 111),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1820,Z3519,(R (R Z5462 u27 27) u91 91)⟩,⟨⟨(R u12 Z777 12),(R Z6576 u99 99),(R u12 Z777 12),(R u12 Z777 12)⟩,(R u43 Z2250 43),Z3840,Z5633⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z7081 u119 119),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,Z2632,(R (R Z5193 u27 27) u91 91),(R Z5766 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6080 u101 101),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1553,(R u126 (R u121 Z3156 121) 126),(R Z5393 u117 117)⟩,⟨⟨(R u12 Z551 12),Z6360,(R u12 Z551 12),(R u12 Z551 12)⟩,Z1879,Z3616,(R (R Z5491 u27 27) u91 91)⟩,⟨⟨(R u65 Z849 65),(R (R Z6661 u101 101) u111 111),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R (R Z2292 u76 76) u106 106) u107 107),Z3880,(R Z5664 u106 106)⟩,⟨⟨Z1115,(R (R Z7253 u28 28) u75 75),Z1115,Z1115⟩,Z2680,(R Z5243 u117 117),(R Z5819 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z6148 u101 101),(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R Z1655 u94 94) u128 128),Z3325,(R (R Z5419 u27 27) u91 91)⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z6440 u111 111),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,(R u104 (R u103 Z2061 103) 104),Z3715,Z5540⟩,⟨⟨(R u84 Z906 84),(R Z6760 u75 75),(R u84 Z906 84),(R u84 Z906 84)⟩,Z2454,Z4413,Z5695⟩,⟨⟨Z1182,Z7535,Z1182,Z1182⟩,Z2826,Z5305,Z5855⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z6212 u75 75) u101 101),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,Z1732,Z3384,(R (R (R Z5439 u27 27) u91 91) u117 117)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z6496 u28 28),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R Z2159 u46 46),Z3782,Z5596⟩,⟨⟨(R u84 Z1007 84),(R (R Z6867 u99 99) u116 116),(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2564,(R (R Z4963 u27 27) u91 91),(R Z5728 u117 117)⟩,⟨⟨(R u121 Z1270 121),(R (R Z7740 u28 28) u119 119),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R u57 Z2948 57) u59 59) u61 61),Z5329,Z5968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6028 u119 119),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1447,(R Z7799 u99 99),Z1447,Z1447⟩,(R u126 (R u121 Z2992 121) 126),(R Z5369 u117 117)⟩,⟨⟨(R u12 Z453 12),Z6298,(R u12 Z453 12),(R u12 Z453 12)⟩,Z1827,Z3545,(R (R (R Z5468 u27 27) u91 91) u106 106)⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R Z6597 u119 119),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,Z2254,Z3861,(R Z5639 u117 117)⟩,⟨⟨Z1076,(R Z7133 u28 28),Z1076,Z1076⟩,(R (R (R Z2662 u99 99) u116 116) u119 119),Z5206,(R Z5772 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6100 u119 119),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1602 u79 79) u91 91) u127 127),(R u126 Z3204 126),(R Z5399 u117 117)⟩,⟨⟨(R u12 Z561 12),(R Z6374 u99 99),(R u12 Z561 12),(R u12 Z561 12)⟩,Z1924,Z3633,(R (R Z5496 u27 27) u91 91)⟩,⟨⟨Z882,(R Z6690 u111 111),Z882,Z882⟩,Z2313,Z3884,(R Z5669 u106 106)⟩,⟨⟨(R Z1126 u94 94),(R (R (R Z7292 u75 75) u116 116) u119 119),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2738,(R Z5269 u106 106),Z5826⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6174 u75 75),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u1 Z1663 1),Z3335,(R (R Z5424 u27 27) u91 91)⟩,⟨⟨Z653,(R Z6448 u119 119),Z653,Z653⟩,(R u104 Z2068 104),Z3738,(R Z5549 u106 106)⟩,⟨⟨Z910,Z6789,Z910,Z910⟩,(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z4679 u117 117),Z5700⟩,⟨⟨(R Z1205 u20 20),(R (R Z7591 u28 28) u101 101),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u63 Z2840 63),(R (R Z5313 u27 27) u91 91),(R Z5864 u117 117)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z6228 u75 75) u116 116),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1744,Z3443,(R (R (R Z5444 u27 27) u91 91) u106 106)⟩,⟨⟨(R u7 Z713 7),(R Z6524 u111 111),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u43 Z2194 43),Z3803,Z5602⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z6894 u99 99),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R Z2585 u54 54),Z4989,Z5735⟩,⟨⟨(R Z1282 u91 91),(R (R Z7763 u28 28) u111 111),(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R u121 Z2952 121),Z5344,Z5976⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6048,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z7828 u99 99) u116 116),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z5375 u106 106)⟩,⟨⟨Z483,Z6316,Z483,Z483⟩,Z1834,Z3566,(R (R Z5481 u27 27) u91 91)⟩,⟨⟨(R u1 Z814 1),(R Z6622 u116 116),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u12 Z2258 12),Z3868,(R Z5647 u117 117)⟩,⟨⟨Z1088,(R (R Z7172 u116 116) u119 119),Z1088,Z1088⟩,Z2667,(R (R Z5214 u27 27) u91 91),(R Z5777 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6112,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1606,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z5405⟩,⟨⟨Z620,(R Z6400 u119 119),Z620,Z620⟩,(R (R Z1949 u46 46) u54 54),Z3663,(R (R Z5501 u27 27) u91 91)⟩,⟨⟨(R u84 Z894 84),(R (R Z6708 u111 111) u119 119),(R u84 Z894 84),(R u84 Z894 84)⟩,(R (R Z2320 u46 46) u61 61),Z4245,(R Z5683 u117 117)⟩,⟨⟨(R u7 Z1135 7),(R Z7444 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2744 u54 54) u61 61),Z5286,(R Z5833 u117 117)⟩⟩,⟨⟨⟨Z267,(R Z6184 u75 75),Z267,Z267⟩,(R u65 Z1695 65),Z3352,(R (R Z5429 u27 27) u91 91)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6460,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z2083,Z3759,Z5564⟩,⟨⟨(R Z943 u27 27),(R Z6844 u28 28),(R Z943 u27 27),(R Z943 u27 27)⟩,(R u57 Z2512 57),Z4947,(R Z5709 u106 106)⟩,⟨⟨(R u84 Z1226 84),(R (R Z7622 u101 101) u119 119),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R Z2900 u54 54) u64 64),(R (R (R Z5317 u27 27) u91 91) u106 106),(R Z5942 u111 111)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6248,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1759 u106 106),Z3458,(R (R (R Z5450 u27 27) u91 91) u117 117)⟩,⟨⟨(R u7 Z722 7),(R Z6538 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2242,Z3823,(R Z5609 u106 106)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z7001,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R Z2607 u116 116),(R Z5016 u106 106),Z5744⟩,⟨⟨(R Z1312 u28 28),Z7772,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u121 Z2956 121),Z5352,Z5988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6062 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1495 u94 94),(R (R Z3118 u116 116) u128 128),(R Z5379 u106 106)⟩,⟨⟨(R (R Z492 u76 76) u106 106),Z6334,(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,Z1859,Z3591,(R (R Z5485 u27 27) u91 91)⟩,⟨⟨(R u1 Z830 1),(R (R Z6646 u99 99) u116 116),(R u1 Z830 1),(R u1 Z830 1)⟩,Z2285,Z3876,Z5655⟩,⟨⟨Z1103,(R (R Z7217 u28 28) u75 75),Z1103,Z1103⟩,Z2672,(R (R Z5220 u27 27) u91 91),(R (R Z5783 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6130 u28 28),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3318,(R Z5412 u117 117)⟩,⟨⟨Z631,Z6418,Z631,Z631⟩,(R (R Z1975 u101 101) u110 110),Z3708,(R Z5517 u117 117)⟩,⟨⟨(R u84 Z902 84),(R Z6738 u28 28),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u43 Z2402 43),(R Z4299 u117 117),Z5690⟩,⟨⟨(R u7 Z1145 7),(R (R Z7451 u28 28) u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 Z2815 126),Z5296,(R Z5848 u117 117)⟩⟩,⟨⟨⟨Z272,(R Z6200 u75 75),Z272,Z272⟩,Z1723,Z3373,(R (R Z5435 u27 27) u91 91)⟩,⟨⟨Z683,(R Z6486 u116 116),Z683,Z683⟩,(R u57 (R u43 Z2095 43) 57),Z3775,Z5587⟩,⟨⟨(R u84 Z999 84),(R Z6856 u99 99),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u121 Z2542 121),(R (R Z4953 u27 27) u91 91),(R Z5714 u106 106)⟩,⟨⟨(R u57 Z1244 57),Z7656,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u57 Z2936 57),(R (R Z5322 u27 27) u91 91),Z5958⟩⟩,⟨⟨⟨(R u1 Z404 1),Z6260,(R u1 Z404 1),(R u1 Z404 1)⟩,(R Z1764 u106 106),Z3498,(R (R Z5456 u27 27) u91 91)⟩,⟨⟨(R u12 Z770 12),(R (R Z6560 u28 28) u111 111),(R u12 Z770 12),(R u12 Z770 12)⟩,(R u43 (R u12 Z2246 12) 43),Z3830,Z5626⟩,⟨⟨Z1044,(R Z7049 u75 75),Z1044,Z1044⟩,(R Z2612 u116 116),Z5042,(R Z5761 u106 106)⟩,⟨⟨(R Z1337 u94 94),(R Z7778 u99 99),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u121 Z2961 121),Z5358,Z5998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6020 u111 111),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1435 84),(R (R Z7794 u111 111) u116 116),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u62 (R u57 Z2970 57) 62),Z5365⟩,⟨⟨Z440,(R Z6288 u116 116),Z440,Z440⟩,Z1821,Z3524,(R (R (R Z5465 u27 27) u91 91) u106 106)⟩,⟨⟨Z782,(R Z6580 u101 101),Z782,Z782⟩,(R u43 (R u12 Z2251 12) 43),Z3854,(R Z5634 u117 117)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z7097 u28 28),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,(R Z2634 u59 59),(R Z5198 u106 106),(R Z5769 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6092 u111 111),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u63 Z1557 63),(R u126 (R u121 Z3157 121) 126),Z5394⟩,⟨⟨(R u12 Z553 12),(R Z6364 u28 28),(R u12 Z553 12),(R u12 Z553 12)⟩,Z1888,Z3618,(R (R Z5492 u27 27) u91 91)⟩,⟨⟨(R u65 Z854 65),(R (R Z6664 u101 101) u111 111),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z2293 u76 76) u107 107),Z3881,(R Z5665 u106 106)⟩,⟨⟨Z1118,(R (R (R Z7255 u28 28) u75 75) u116 116),Z1118,Z1118⟩,Z2683,(R Z5248 u106 106),Z5820⟩⟩,⟨⟨⟨(R u84 Z183 84),Z6156,(R u84 Z183 84),(R u84 Z183 84)⟩,(R (R Z1656 u94 94) u128 128),Z3326,(R (R Z5420 u27 27) u91 91)⟩,⟨⟨(R Z650 u69 69),(R Z6442 u116 116),(R Z650 u69 69),(R Z650 u69 69)⟩,(R u104 (R u103 Z2062 103) 104),Z3733,(R Z5543 u106 106)⟩,⟨⟨Z907,(R Z6769 u28 28),Z907,Z907⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),Z4531,Z5696⟩,⟨⟨Z1184,(R Z7561 u111 111),Z1184,Z1184⟩,(R u63 Z2827 63),(R Z5307 u117 117),(R Z5857 u117 117)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z6218 u75 75),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,Z1735,Z3385,(R (R Z5440 u27 27) u91 91)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6500,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z2160,Z3786,(R Z5598 u106 106)⟩,⟨⟨(R u84 Z1008 84),(R Z6879 u116 116),(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2576,(R (R Z4964 u27 27) u91 91),Z5729⟩,⟨⟨(R u121 Z1271 121),(R (R Z7741 u28 28) u99 99),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2949 121),Z5338,Z5970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6034 u75 75),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1458,(R (R Z7801 u99 99) u116 116),Z1458,Z1458⟩,(R u126 (R u121 Z2996 121) 126),Z5370⟩,⟨⟨(R u12 Z456 12),Z6300,(R u12 Z456 12),(R u12 Z456 12)⟩,Z1828,Z3546,(R (R (R (R Z5469 u27 27) u91 91) u106 106) u117 117)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R Z6600 u119 119),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,(R u12 Z2255 12),Z3863,(R Z5643 u117 117)⟩,⟨⟨Z1077,(R (R Z7135 u28 28) u116 116),Z1077,Z1077⟩,(R (R Z2663 u99 99) u116 116),(R (R Z5209 u27 27) u91 91),(R Z5774 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6102 u75 75),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z5400⟩,⟨⟨(R u12 Z564 12),(R Z6380 u101 101),(R u12 Z564 12),(R u12 Z564 12)⟩,Z1931,Z3642,(R (R Z5497 u27 27) u91 91)⟩,⟨⟨(R Z885 u20 20),(R Z6694 u116 116),(R Z885 u20 20),(R Z885 u20 20)⟩,(R (R Z2316 u46 46) u61 61),Z3885,(R Z5670 u106 106)⟩,⟨⟨(R Z1127 u94 94),(R Z7322 u28 28),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R Z2740 u54 54) u61 61),(R Z5270 u106 106),(R Z5828 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6176 u75 75),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u1 Z1666 1),Z3337,(R (R Z5425 u27 27) u91 91)⟩,⟨⟨Z654,Z6452,Z654,Z654⟩,(R u104 Z2070 104),Z3739,Z5560⟩,⟨⟨Z915,(R Z6808 u28 28),Z915,Z915⟩,(R u104 Z2498 104),Z4683,(R Z5702 u117 117)⟩,⟨⟨(R u84 Z1219 84),(R Z7593 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2878,(R (R Z5314 u27 27) u91 91),Z5866⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z6232 u75 75) u119 119),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1750,Z3446,(R (R Z5446 u27 27) u91 91)⟩,⟨⟨(R u7 Z716 7),(R Z6530 u119 119),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u43 Z2196 43),Z3805,Z5603⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z6898 u111 111),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R Z2586 u54 54),Z5000,Z5736⟩,⟨⟨Z1288,(R (R Z7764 u28 28) u116 116),Z1288,Z1288⟩,(R u121 Z2953 121),Z5345,Z5978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6052,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z7837 u101 101) u111 111),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z3071,(R Z5376 u106 106)⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z6318,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,Z1838,Z3568,(R (R Z5482 u27 27) u91 91)⟩,⟨⟨(R u1 Z817 1),(R Z6628 u119 119),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2259,Z3873,(R Z5648 u117 117)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z7191 u75 75),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2668,(R (R Z5215 u27 27) u91 91),(R (R Z5779 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6116,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1614,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z5406⟩,⟨⟨Z621,Z6404,Z621,Z621⟩,(R u104 Z1962 104),Z3675,(R (R (R Z5503 u27 27) u91 91) u117 117)⟩,⟨⟨Z897,(R (R Z6710 u116 116) u119 119),Z897,Z897⟩,(R (R (R Z2342 u101 101) u110 110) u111 111),Z4271,Z5684⟩,⟨⟨(R u7 Z1137 7),(R (R Z7446 u28 28) u99 99),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u126 Z2809 126),Z5287,Z5835⟩⟩,⟨⟨⟨Z268,(R Z6188 u75 75),Z268,Z268⟩,(R (R Z1706 u99 99) u101 101),Z3355,(R (R Z5431 u27 27) u91 91)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z6466 u99 99),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u57 (R u43 Z2086 43) 57),Z3760,(R Z5577 u117 117)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R (R Z6845 u28 28) u111 111),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,(R u57 Z2518 57),Z4949,(R Z5710 u106 106)⟩,⟨⟨(R (R Z1232 u72 72) u87 87),(R Z7648 u28 28),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R Z5319 u27 27) u91 91),(R Z5950 u119 119)⟩⟩,⟨⟨⟨Z387,Z6252,Z387,Z387⟩,(R Z1760 u106 106),Z3472,(R (R Z5451 u27 27) u91 91)⟩,⟨⟨(R u7 Z725 7),(R (R Z6542 u28 28) u99 99),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u43 Z2243 43),Z3826,(R Z5610 u106 106)⟩,⟨⟨Z1023,(R Z7002 u99 99),Z1023,Z1023⟩,(R Z2608 u116 116),(R Z5018 u106 106),Z5745⟩,⟨⟨(R (R Z1314 u28 28) u30 30),(R Z7773 u111 111),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u121 Z2957 121),(R Z5353 u106 106),(R Z5990 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6068,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1496 u94 94),(R (R Z3119 u116 116) u128 128),(R Z5380 u106 106)⟩,⟨⟨(R u12 Z547 12),(R Z6340 u111 111),(R u12 Z547 12),(R u12 Z547 12)⟩,(R u104 Z1862 104),Z3596,(R (R Z5486 u27 27) u91 91)⟩,⟨⟨(R u65 Z840 65),(R (R Z6648 u99 99) u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z2289 u106 106) u107 107),Z3877,Z5656⟩,⟨⟨Z1105,(R (R Z7248 u28 28) u75 75),Z1105,Z1105⟩,Z2674,Z5227,(R (R Z5784 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6132 u28 28),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1640,Z3319,(R Z5413 u117 117)⟩,⟨⟨Z632,(R Z6422 u99 99),Z632,Z632⟩,(R u104 (R u103 Z2057 103) 104),Z3710,(R Z5522 u106 106)⟩,⟨⟨(R u84 Z903 84),Z6744,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u63 Z2404 63),Z4303,Z5691⟩,⟨⟨(R u7 Z1146 7),(R (R Z7452 u28 28) u119 119),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2816 126),Z5298,Z5850⟩⟩,⟨⟨⟨Z291,(R Z6202 u75 75),Z291,Z291⟩,Z1724,Z3375,(R (R Z5436 u27 27) u91 91)⟩,⟨⟨Z689,(R Z6490 u119 119),Z689,Z689⟩,(R u121 Z2126 121),Z3776,(R Z5588 u106 106)⟩,⟨⟨(R u84 Z1001 84),Z6859,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u121 Z2547 121),(R (R Z4954 u27 27) u91 91),(R Z5715 u106 106)⟩,⟨⟨(R u57 Z1245 57),(R Z7688 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u57 Z2945 57),(R (R (R Z5323 u27 27) u91 91) u117 117),Z5960⟩⟩,⟨⟨⟨(R u1 Z405 1),Z6264,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u43 Z1773 43),Z3501,(R (R Z5457 u27 27) u91 91)⟩,⟨⟨(R u12 Z771 12),(R (R Z6562 u28 28) u116 116),(R u12 Z771 12),(R u12 Z771 12)⟩,(R u43 Z2247 43),Z3833,(R Z5628 u117 117)⟩,⟨⟨Z1046,Z7071,Z1046,Z1046⟩,Z2619,(R Z5043 u117 117),(R Z5763 u106 106)⟩,⟨⟨(R Z1339 u94 94),(R (R Z7779 u99 99) u111 111),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u121 Z2962 121),(R Z5359 u117 117),(R Z6002 u99 99)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17262 ok17262)
