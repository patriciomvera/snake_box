import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s38724 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13422878792) (lf 792721498568917012) (lf 57349)) (node (lf 1368227) (lf 1026915279751790636) (lf 1368227) (lf 1368227)) (node (lf 1035941177416278150) (lf 8486457142587358347328) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7584211047) (lf 1103469879702585366) (lf 7584211047) (lf 7584211047))) (node (node (lf 1155085) (lf 85769020735512) (lf 747685506053357600) (lf 1155085)) (node (lf 11611185293) (lf 102266661453876) (lf 11611185293) (lf 11611185293)) (node (lf 647243) (lf 9150666034429723279432) (lf 647243) (lf 647243)) (node (lf 16712130791) (lf 1103490771497566246) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 14227767320) (lf 1071964475802632260) (lf 10403111059)) (node (lf 837768498751226002) (lf 8855473082258443518004) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 103972048137830297449857048) (lf 126458870415456) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3277083) (lf 138004682096744) (lf 3277083) (lf 3277083))) (node (node (lf 17594132414476) (lf 7084387479601361141788) (lf 17594132414476) (lf 17594132414476)) (node (lf 106115624272032) (lf 1035951066443415606) (lf 106115624272032) (lf 106115624272032)) (node (lf 1876069) (lf 138001058430984) (lf 1876069) (lf 1876069)) (node (lf 1105931) (lf 8191246156226359771144) (lf 1105931) (lf 1105931)))) (node (node (node (lf 1597573) (lf 1026937269984591883) (lf 111063023042580) (lf 1597573)) (node (lf 11611185285) (lf 8486403088396713525292) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745221) (lf 8855446067257749012544) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080995317645164718) (lf 1130500273828397082) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 918828891648401540) (lf 918833285130780696) (lf 999887085186564128) (lf 918828891648401540)) (node (lf 11879702695) (lf 7527172400960118521908) (lf 11879702695) (lf 11879702695)) (node (lf 1071978770998051014) (lf 8486484170782192386124) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007277) (lf 1103492971191943216) (lf 2007277) (lf 2007277))) (node (node (lf 1237015) (lf 1026940568519524376) (lf 8191246185913173721150) (lf 1237015)) (node (lf 531458844581576742) (lf 918839882200645686) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 50033282596890) (lf 1008926170412744794) (lf 50033282596890) (lf 50033282596890)) (node (lf 3178801) (lf 74773770174472) (lf 3178801) (lf 3178801))) (node (node (lf 6375596059) (lf 8265042150715703230492) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 105565599039546) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 1130534357481406472) (lf 57731273252903) (lf 57731273252903)) (node (lf 85770967105564) (lf 882782497342128140) (lf 85770967105564) (lf 85770967105564)))) (node (node (node (lf 2483200005) (lf 16643981319) (lf 7969714098252183502870) (lf 2483200005)) (node (lf 15503581351) (lf 11543593004) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 9150503904843137646664) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 1103486373048336416) (lf 974899) (lf 974899))) (node (node (lf 1695889) (lf 123151745204248) (lf 909828290939273254) (lf 1695889)) (node (lf 11216124826914795126800) (lf 8855355988668131672116) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698586323) (lf 9150666036628746534988) (lf 14698586323) (lf 14698586323)) (node (lf 3178761) (lf 134705074077790) (lf 3178761) (lf 3178761))) (node (node (lf 18143619751945) (lf 774704901438930972) (lf 999907975907491910) (lf 18143619751945)) (node (lf 12819325083) (lf 1117002666804314166) (lf 12819325083) (lf 12819325083)) (node (lf 123710025195679) (lf 1035951066711900256) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293511) (lf 7231844327605877866504) (lf 3293511) (lf 3293511))) (node (node (lf 35736342749209) (lf 126454307012636) (lf 35736342749209) (lf 35736342749209)) (node (lf 125907571876035) (lf 9150539925943575281722) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108012517094375590) (lf 1103490769752735756) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 900818890580885556) (lf 7305631306099873546252) (lf 900818890580885556) (lf 900818890580885556)))) (node (node (node (lf 1237127) (lf 1117018059967332363) (lf 882787997316579350) (lf 1237127)) (node (lf 101166882259080) (lf 1116987273641803820) (lf 101166882259080) (lf 101166882259080)) (node (lf 119860593516738) (lf 981894677043822664) (lf 119860593516738) (lf 119860593516738)) (node (lf 2056371) (lf 1103490771363348516) (lf 2056371) (lf 2056371))) (node (node (lf 3288604689) (lf 1116998268757737496) (lf 855780693203468336) (lf 3288604689)) (node (lf 16174686353) (lf 136351522422836) (lf 16174686353) (lf 16174686353)) (node (lf 134154915848402) (lf 9150593983432754987092) (lf 134154915848402) (lf 134154915848402)) (node (lf 3293455) (lf 1130534361507938372) (lf 3293455) (lf 3293455))) (node (node (lf 102814874558611) (lf 8412526031313100505116) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144299262110) (lf 1080980466318344246) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101313184) (lf 1103458883646619656) (lf 15101313184) (lf 15101313184)) (node (lf 3211615) (lf 972878683709308936) (lf 3211615) (lf 3211615))) (node (node (lf 123708011454621) (lf 1116978477548781596) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412634141899923931268) (lf 1080966172667363386) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076801099) (lf 138000520839188) (lf 61030076801099) (lf 61030076801099)) (node (lf 125351036895239) (lf 882782499758440460) (lf 125351036895239) (lf 125351036895239))))) (node (node (node (node (lf 548869) (lf 13690830859) (lf 891800691847462932) (lf 548869)) (node (lf 29140078338083) (lf 102266124582956) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166964805) (lf 125357211287616) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960551) (lf 1103478675795738646) (lf 7449960551) (lf 7449960551))) (node (node (lf 81000834017446539126980612) (lf 94561624227864) (lf 891813892027105312) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 837768493851426868) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302214727) (lf 8486457149184428113996) (lf 5302214727) (lf 5302214727)) (node (lf 66528373178456) (lf 1130525563401519142) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 14161240211) (lf 1035944469373550616) (lf 1071965575314260038) (lf 14161240211)) (node (lf 3557179412) (lf 864793387331960886) (lf 3557179412) (lf 3557179412)) (node (lf 136904298930377) (lf 126459138850916) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244321) (lf 7231754255613330292744) (lf 3244321) (lf 3244321))) (node (node (lf 87971467575436) (lf 8412553052910864777244) (lf 87971467575436) (lf 87971467575436)) (node (lf 1597507) (lf 1035953265466703926) (lf 1597507) (lf 1597507)) (node (lf 57181383442468) (lf 1130511267736879112) (lf 57181383442468) (lf 57181383442468)) (node (lf 85770966892568) (lf 972852293282758664) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 1335443) (lf 1117009263874179083) (lf 130854232637460) (lf 1335443)) (node (lf 15369281669) (lf 918828889097732140) (lf 15369281669) (lf 15369281669)) (node (lf 5973286921) (lf 9150611986836148224064) (lf 5973286921) (lf 5973286921)) (node (lf 62129856913457) (lf 1130512368456482842) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 253969) (lf 1008905279020367896) (lf 972878685588357156) (lf 253969)) (node (lf 1564847) (lf 8265042163909842763828) (lf 1564847) (lf 1564847)) (node (lf 6510190665) (lf 8412724216084984234060) (lf 6510190665) (lf 6510190665)) (node (lf 7919747166) (lf 1130525564072607792) (lf 7919747166) (lf 7919747166))) (node (node (lf 10256632915856673923078) (lf 123152416636952) (lf 972881980096708670) (lf 10256632915856673923078)) (node (lf 136902151184565) (lf 1008911876090232886) (lf 136902151184565) (lf 136902151184565)) (node (lf 1126021967331868874) (lf 1026940568922259546) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3309873) (lf 7231799291609604079624) (lf 3309873) (lf 3309873))) (node (node (lf 10805829787) (lf 8412634117704157593628) (lf 10805829787) (lf 10805829787)) (node (lf 46734412161093) (lf 8486367067296275890234) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 1130485979237498892) (lf 61029808136231) (lf 61029808136231)) (node (lf 1008892087498440732) (lf 999876089398591500) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 11074084997) (lf 1080983764853276683) (lf 8191102048734865047574) (lf 11074084997)) (node (lf 11208532105) (lf 8486484153190006341676) (lf 11208532105) (lf 11208532105)) (node (lf 58829174300739) (lf 8486457146985404858440) (lf 58829174300739) (lf 58829174300739)) (node (lf 64877763379250) (lf 1103500666699710496) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1433759) (lf 136347495350296) (lf 1071957877524906022) (lf 1433759)) (node (lf 11879702701) (lf 8265096207105371308084) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 126458065109076) (lf 14698569875) (lf 14698569875)) (node (lf 3293449) (lf 138004682702958) (lf 3293449) (lf 3293449))) (node (node (lf 396334361072533512) (lf 8264916049926136627228) (lf 8781650096957661364312) (lf 396334361072533512)) (node (lf 35738356244535) (lf 1008918473160097846) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008928926708908190) (lf 1117015860944126048) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244363) (lf 720650714149552136) (lf 3244363) (lf 3244363))) (node (node (lf 35736342700049) (lf 981870487788011548) (lf 35736342700049) (lf 35736342700049)) (node (lf 117111747322053) (lf 136351925076026) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500755045) (lf 1130525561656688652) (lf 66527500755045) (lf 66527500755045)) (node (lf 12080021515) (lf 828753600296828940) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 40133852209157) (lf 136347495776267) (lf 7231844337501482516506) (lf 40133852209157)) (node (lf 11678351522) (lf 900818886352879668) (lf 11678351522) (lf 11678351522)) (node (lf 42336231399437) (lf 1008916274808094792) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224480056518695862450) (lf 1130525563267301412) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715085) (lf 1026930672914726936) (lf 972874283515314224) (lf 10805715085)) (node (lf 3691421747) (lf 981883681927544884) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332425) (lf 9150611997831264501844) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227925) (lf 134703462809670) (lf 3227925) (lf 3227925))) (node (node (lf 120409073868947) (lf 9150395794262824747036) (lf 120409073868947) (lf 120409073868947)) (node (lf 105565935485086) (lf 15301640246) (lf 105565935485086) (lf 105565935485086)) (node (lf 6913040483) (lf 1103464381204840456) (lf 6913040483) (lf 6913040483)) (node (lf 3342687) (lf 7231979435594699227144) (lf 3342687) (lf 3342687))) (node (node (lf 1008911880453079196) (lf 7822230229749414133804) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1630279) (lf 109964048269376) (lf 1630279) (lf 1630279)) (node (lf 7181451338) (lf 138001460477972) (lf 7181451338) (lf 7181451338)) (node (lf 136347495350279) (lf 8191264172823892541452) (lf 136347495350279) (lf 136347495350279))))) (node (node (node (node (lf 548875) (lf 1080976068271767563) (lf 101166210138132) (lf 548875)) (node (lf 10773348923200854310916) (lf 7822284272944942678060) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047028807) (lf 136352327729216) (lf 7047028807) (lf 7047028807)) (node (lf 7449927727) (lf 1130512368188047382) (lf 7449927727) (lf 7449927727))) (node (node (lf 112710479126669) (lf 1008900880973791256) (lf 7231979448788838760480) (lf 112710479126669)) (node (lf 1433647) (lf 7822284277342989189172) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 119860458373196) (lf 7449731143) (lf 7449731143)) (node (lf 136905775325369) (lf 1130534359494672422) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 46732801122323) (lf 14630469656) (lf 130854232637544) (lf 46732801122323)) (node (lf 1098979476296319140) (lf 12482723894) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136354476007624) (lf 15435907174) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195173) (lf 675614712372822024) (lf 3195173) (lf 3195173))) (node (node (lf 10738704524) (lf 7379562406379015110684) (lf 10738704524) (lf 10738704524)) (node (lf 13356277955) (lf 126450951569462) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260036) (lf 1130514566271811592) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 116553869885451) (lf 675616911396077580) (lf 116553869885451) (lf 116553869885451)))) (node (node (node (lf 1089541) (lf 15033171979) (lf 107759119400980) (lf 1089541)) (node (lf 1368103) (lf 8265096202707324796972) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 1080969471202246720) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192107185) (lf 137999044902938) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 647179) (lf 1080962874132037656) (lf 8191246171619522560036) (lf 647179)) (node (lf 16040583343) (lf 8855337974269622157364) (lf 16040583343) (lf 16040583343)) (node (lf 12396644405983100600336) (lf 8486529206778466173004) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 3187075) (lf 1130534360165761072) (lf 3187075) (lf 3187075))) (node (node (lf 10134634630) (lf 1080989262411497496) (lf 909834883848290372) (lf 10134634630)) (node (lf 1531963) (lf 1116998268757737526) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 8855473103149164445786) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195205) (lf 5903651732698609958920) (lf 3195205) (lf 3195205))) (node (node (lf 10671579287) (lf 8412670146501176623132) (lf 10671579287) (lf 10671579287)) (node (lf 55530505150469) (lf 8043699252721969889338) (lf 55530505150469) (lf 55530505150469)) (node (lf 127008828350631) (lf 1130493675819008012) (lf 127008828350631) (lf 127008828350631)) (node (lf 85769020735499) (lf 7453160222693544607756) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 13221798021) (lf 1080987064931844192) (lf 909828289865531414) (lf 13221798021)) (node (lf 12416589989) (lf 1008900881645305900) (lf 12416589989) (lf 12416589989)) (node (lf 99740291179273090748661770) (lf 119860189937736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007251) (lf 137999447556128) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 1116994970222805016) (lf 8781505954281794551846) (lf 1187857)) (node (lf 132504104607919) (lf 8855392017465150701620) (lf 132504104607919) (lf 132504104607919)) (node (lf 46734814781461) (lf 8265123246295321624660) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244301) (lf 1103503967247908926) (lf 3244301) (lf 3244301))) (node (node (lf 50031738740763) (lf 810733698457960476) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592311) (lf 1080976068271767606) (lf 4362592311) (lf 4362592311)) (node (lf 6510338137) (lf 9150621013826612281444) (lf 6510338137) (lf 6510338137)) (node (lf 3260753) (lf 7305658325498614562824) (lf 3260753) (lf 3260753))) (node (node (lf 87046200935750735069642768) (lf 8855446047466539712540) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111478853765) (lf 8855419042361449857082) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500755017) (lf 137998775795732) (lf 66527500755017) (lf 66527500755017)) (node (lf 98963160465419) (lf 882806691430170636) (lf 98963160465419) (lf 98963160465419)))) (node (node (node (lf 9740205143286557491204) (lf 85765531074584) (lf 891813891624452122) (lf 9740205143286557491204)) (node (lf 1417261) (lf 981883680853508148) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1026930673317609544) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007221) (lf 1130534359360454692) (lf 2007221) (lf 2007221))) (node (node (lf 11879587985) (lf 954875276826345496) (lf 891817192172601406) (lf 11879587985)) (node (lf 3959873587) (lf 8486511179185817124916) (lf 3959873587) (lf 3959873587)) (node (lf 48933972287513) (lf 9150666041026793046100) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211543) (lf 1130525565817438282) (lf 3211543) (lf 3211543))) (node (node (lf 981886983818403986) (lf 954848888547098652) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362584112) (lf 16643981366) (lf 4362584112) (lf 4362584112)) (node (lf 7181492323) (lf 1130491476527284232) (lf 7181492323) (lf 7181492323)) (node (lf 3309929) (lf 855758702970912776) (lf 3309929) (lf 3309929))) (node (node (lf 1335331) (lf 9150395803058917769260) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 112163071557696) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676941) (lf 138002265882644) (lf 15906676941) (lf 15906676941)) (node (lf 102263641948218) (lf 720658405899026452) (lf 102263641948218) (lf 102263641948218))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008922873824018516) (lf 96764002959380) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 8412580083304722071596) (lf 15369281699) (lf 15369281699)) (node (lf 57729259986953) (lf 981890278997311552) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957436235982) (lf 1130534358420930582) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 112711552835717) (lf 1080958476085461016) (lf 882793494874718240) (lf 112711552835717)) (node (lf 4228243495) (lf 8412580087702768582708) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 13691076684) (lf 16040714443) (lf 16040714443)) (node (lf 136905573990584) (lf 1130507971886301232) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 29139004465157) (lf 868376) (lf 882809987549134910) (lf 29139004465157)) (node (lf 34638307680295) (lf 1035930175722176566) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033349713947) (lf 16643981418) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227943) (lf 101164196724744) (lf 3227943) (lf 3227943))) (node (node (lf 4228128799) (lf 8412580074508629049372) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 136347495776310) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820014244) (lf 1130525561388253192) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 125351036649483) (lf 747674506507747340) (lf 125351036649483) (lf 125351036649483)))) (node (node (node (lf 4630585349) (lf 1106026) (lf 130849266532372) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 9150539918246993887276) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 110514207752328) (lf 112163608428616) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175186096) (lf 1130494776672829472) (lf 16175186096) (lf 16175186096))) (node (node (lf 81605370723245044590002182) (lf 112155286749208) (lf 828759099599880230) (lf 81605370723245044590002182)) (node (lf 35737416605713) (lf 8043699249423435006004) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396716473472743178256) (lf 1035940071595622476) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 3260675) (lf 138001998348358) (lf 3260675) (lf 3260675))) (node (node (lf 48929945346069) (lf 131948912394264) (lf 909835983359918150) (lf 48929945346069)) (node (lf 4161232922) (lf 1026930672914726966) (lf 4161232922) (lf 4161232922)) (node (lf 6510338079) (lf 8486529217773582450784) (lf 6510338079) (lf 6510338079)) (node (lf 3162439) (lf 693629116385280008) (lf 3162439) (lf 3162439))) (node (node (lf 14966579351) (lf 9150539909450900865052) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115941660810297348) (lf 116560715481146) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805189808295) (lf 1130500272888872972) (lf 135805189808295) (lf 135805189808295)) (node (lf 11543085067) (lf 7453178237092054122508) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 188423) (lf 1117015860944044043) (lf 7231979443291280621590) (lf 188423)) (node (lf 101166882275492) (lf 1026915280154820652) (lf 101166882275492) (lf 101166882275492)) (node (lf 981897982156300482) (lf 13422641224) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2023635) (lf 1130500274499485732) (lf 2023635) (lf 2023635))) (node (node (lf 139277) (lf 1008911876090232856) (lf 101166881767472) (lf 139277)) (node (lf 132504104607917) (lf 125356405981236) (lf 132504104607917) (lf 132504104607917)) (node (lf 46734747664404) (lf 9150566961834990714964) (lf 46734747664404) (lf 46734747664404)) (node (lf 3162383) (lf 1103490773510832196) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897410068490) (lf 7822230220953321111580) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341815) (lf 1008922871206674486) (lf 4228341815) (lf 4228341815)) (node (lf 53332622901280) (lf 1080990361923174502) (lf 53332622901280) (lf 53332622901280)) (node (lf 3211609) (lf 855785093397463048) (lf 3211609) (lf 3211609))) (node (node (lf 123705863954589) (lf 8855464061865049227292) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907840311429) (lf 8855464078357723643962) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642313) (lf 134701180551188) (lf 66528037642313) (lf 66528037642313)) (node (lf 109960223064118) (lf 7231979437793722482700) (lf 109960223064118) (lf 109960223064118)))) (node (node (node (lf 900799099506311300) (lf 954848888546885656) (lf 7305649331493499338784) (lf 900799099506311300)) (node (lf 3020193804) (lf 98963160481844) (lf 3020193804) (lf 3020193804)) (node (lf 112713499443340) (lf 8855473093253559795784) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121147447) (lf 138001058676774) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 1035940071326973976) (lf 891820490707484740) (lf 1812111379)) (node (lf 12148170915) (lf 8486529193584326639668) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769369) (lf 14630600794) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326231) (lf 134704670769240) (lf 3326231) (lf 3326231))) (node (node (lf 18143888236557) (lf 1035913683047727132) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389089) (lf 119853881704502) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789635) (lf 1130494775062216712) (lf 15369789635) (lf 15369789635)) (node (lf 3252619) (lf 8191237149027105013768) (lf 3252619) (lf 3252619))) (node (node (lf 11208532131) (lf 954857684640120876) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 8486421113790339317824) (lf 127007486173379) (lf 127007486173379)) (node (lf 1957999) (lf 16845176852) (lf 1957999) (lf 1957999)) (node (lf 12886007872) (lf 82470351585300) (lf 12886007872) (lf 12886007872)))))) (node (node (node (node (node (lf 90117) (lf 1035937874518523976) (lf 101165807435796) (lf 90117)) (node (lf 1466531) (lf 94565113970732) (lf 1466531) (lf 1466531)) (node (lf 1035941177349128326) (lf 954868681233039424) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856897103) (lf 1130491477466808342) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 42334217805837) (lf 1080949679992307736) (lf 7305703374689027883040) (lf 42334217805837)) (node (lf 15906218149) (lf 8043618184630142189620) (lf 15906218149) (lf 15906218149)) (node (lf 647239) (lf 116561923440716) (lf 647239) (lf 647239)) (node (lf 16645021926) (lf 1130512369261789222) (lf 16645021926) (lf 16645021926))) (node (node (lf 12013723795) (lf 981901273039798296) (lf 909835988728627270) (lf 12013723795)) (node (lf 1482805) (lf 1080962874132480052) (lf 1482805) (lf 1482805)) (node (lf 123709622493385) (lf 15033253984) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326235) (lf 630578715964833800) (lf 3326235) (lf 3326235))) (node (node (lf 15944663597068) (lf 7527109337371195686940) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115624206496) (lf 123152416636982) (lf 106115624206496) (lf 106115624206496)) (node (lf 57731139264549) (lf 1103486371437723656) (lf 57731139264549) (lf 57731139264549)) (node (lf 123154362793995) (lf 891787499989942280) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1204359) (lf 116557293109332) (lf 118759604551700) (lf 1204359)) (node (lf 15369347237) (lf 900814490588217388) (lf 15369347237) (lf 15369347237)) (node (lf 48933166948361) (lf 9150593972437638709312) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407076245678) (lf 138001058578458) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 918828892453732493) (lf 954862082686615576) (lf 1071944679627227168) (lf 918828892453732493)) (node (lf 12819243183) (lf 7822320306140008218676) (lf 12819243183) (lf 12819243183)) (node (lf 6510207049) (lf 981896876067078220) (lf 6510207049) (lf 6510207049)) (node (lf 16779215084) (lf 1130514568956166192) (lf 16779215084) (lf 16779215084))) (node (node (lf 30238650343447) (lf 119853881704472) (lf 891817186803892286) (lf 30238650343447)) (node (lf 531458844581576726) (lf 954868679756480566) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 122610245066955) (lf 8855446081551400173658) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211569) (lf 5903633718300100444168) (lf 3211569) (lf 3211569))) (node (node (lf 4228112407) (lf 9150485866255372320796) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 8043645209526441345082) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808365607) (lf 134699569807372) (lf 61029808365607) (lf 61029808365607)) (node (lf 837755296490422283) (lf 891789696731086860) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 4630683653) (lf 16644104312) (lf 8191075027137100775446) (lf 4630683653)) (node (lf 1035923583015338118) (lf 131952938975276) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033081294923) (lf 116561655005256) (lf 50033081294923) (lf 50033081294923)) (node (lf 811091) (lf 1130507970812559392) (lf 811091) (lf 811091))) (node (node (lf 1302663) (lf 125351036895256) (lf 972878685722574886) (lf 1302663)) (node (lf 91882494649641645491191824) (lf 9150503893848021368884) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14295916739) (lf 119860995244116) (lf 14295916739) (lf 14295916739)) (node (lf 3211529) (lf 138003608961118) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233365) (lf 7084324429206577840156) (lf 8781650087062056714310) (lf 48930482233365)) (node (lf 12550824091) (lf 954875276826345526) (lf 12550824091) (lf 12550824091)) (node (lf 123160269373646) (lf 8855473106447699329120) (lf 123160269373646) (lf 123160269373646)) (node (lf 3342663) (lf 7305631303900850290696) (lf 3342663) (lf 3342663))) (node (node (lf 35736342732825) (lf 10469851164) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111747289283) (lf 123157785346106) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720617126) (lf 1130512367516958732) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 954862086109429812) (lf 7453205258689818394636) (lf 954862086109429812) (lf 954862086109429812)))) (node (node (node (lf 1368199) (lf 126452897759334) (lf 891795196571336726) (lf 1368199)) (node (lf 12550791341) (lf 9150666019036560490540) (lf 12550791341) (lf 12550791341)) (node (lf 1679437) (lf 8855419050058031251528) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 1130512369127571492) (lf 1859795) (lf 1859795))) (node (node (lf 270353) (lf 918844280247222296) (lf 882802290967740464) (lf 270353)) (node (lf 132504104607889) (lf 8265123228703135580212) (lf 132504104607889) (lf 132504104607889)) (node (lf 134154714497220) (lf 8486529211176512684116) (lf 134154714497220) (lf 134154714497220)) (node (lf 3326223) (lf 1130514570432561222) (lf 3326223) (lf 3326223))) (node (node (lf 120407060603027) (lf 8486313007608072929308) (lf 120407060603027) (lf 120407060603027)) (node (lf 105565935583406) (lf 1117009263874179126) (lf 105565935583406) (lf 105565935583406)) (node (lf 123709958062240) (lf 1130480481410842632) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244383) (lf 999900281473581064) (lf 3244383) (lf 3244383))) (node (node (lf 123708011454609) (lf 9150666010240467468316) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670170696942895236) (lf 1116994970223198266) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 60480320979018) (lf 16443179028) (lf 60480320979018) (lf 60480320979018)) (node (lf 125351036895243) (lf 7453376395475658784780) (lf 125351036895243) (lf 125351036895243))))) (node (node (node (node (lf 155655) (lf 1008918475777507404) (lf 972865486348091412) (lf 155655)) (node (lf 29140078338053) (lf 837764095804915756) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259987013) (lf 126456722931776) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960527) (lf 1130500273559961622) (lf 7449960527) (lf 7449960527))) (node (node (lf 81000834017453136398098442) (lf 864785690750451736) (lf 972878685319921696) (lf 81000834017453136398098442)) (node (lf 130304007577741) (lf 9150422829054728552500) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989323) (lf 954875278302806092) (lf 6375989323) (lf 6375989323)) (node (lf 8121139304) (lf 134701315325990) (lf 8121139304) (lf 8121139304))) (node (node (lf 945853788618670227) (lf 116555346771992) (lf 999917876880851032) (lf 945853788618670227)) (node (lf 29140413874196) (lf 900822184887795766) (lf 29140413874196) (lf 29140413874196)) (node (lf 123159866671304) (lf 15301689444) (lf 123159866671304) (lf 123159866671304)) (node (lf 3277089) (lf 7305541231908302716936) (lf 3277089) (lf 3277089))) (node (node (lf 10738704538) (lf 837755299711893532) (lf 10738704538) (lf 10738704538)) (node (lf 4765294659) (lf 125351439925302) (lf 4765294659) (lf 4765294659)) (node (lf 55531914428452) (lf 1103490769484300296) (lf 55531914428452) (lf 55531914428452)) (node (lf 98965106622488) (lf 999873891047030792) (lf 98965106622488) (lf 98965106622488)))) (node (node (node (lf 1597587) (lf 14630838362) (lf 972881979022753812) (lf 1597587)) (node (lf 125905692565637) (lf 9150503889449974857772) (lf 125905692565637) (lf 125905692565637)) (node (lf 7047028745) (lf 1035933474525855808) (lf 7047028745) (lf 7047028745)) (node (lf 7584210993) (lf 1103492969715548186) (lf 7584210993) (lf 7584210993))) (node (node (lf 647185) (lf 1026919677798285336) (lf 7231979450987862016036) (lf 647185)) (node (lf 1958063) (lf 8412616116499787612212) (lf 1958063) (lf 1958063)) (node (lf 7583932489) (lf 1008918473831350348) (lf 7583932489) (lf 7583932489)) (node (lf 7919747134) (lf 134701986414640) (lf 7919747134) (lf 7919747134))) (node (node (lf 10256632915856606773254) (lf 1080987063388209176) (lf 999903577860980798) (lf 10256632915856606773254)) (node (lf 16711622837) (lf 1026926274868150326) (lf 16711622837) (lf 16711622837)) (node (lf 1126021967331868826) (lf 8855464095949909688410) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326257) (lf 7305586267904576503816) (lf 3326257) (lf 3326257))) (node (node (lf 10805829783) (lf 8855355975473992138780) (lf 10805829783) (lf 10805829783)) (node (lf 55530505183301) (lf 864793390150582330) (lf 55530505183301) (lf 55530505183301)) (node (lf 4353927054535982596134) (lf 1130488178260787212) (lf 4353927054535982596134) (lf 4353927054535982596134)) (node (lf 1026906486007955484) (lf 76972793430028) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 13221568645) (lf 1117012563415990362) (lf 747680008495218710) (lf 13221568645)) (node (lf 12416589991) (lf 981879283881033772) (lf 12416589991) (lf 12416589991)) (node (lf 58829979639883) (lf 954873079279550536) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023669) (lf 1103503965234642976) (lf 2023669) (lf 2023669))) (node (node (lf 1695903) (lf 864793387331960856) (lf 7305766428382346068006) (lf 1695903)) (node (lf 132503030849709) (lf 8412670159695316156468) (lf 132503030849709) (lf 132503030849709)) (node (lf 981901281160872082) (lf 14227947604) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326217) (lf 1130511271360757822) (lf 3326217) (lf 3326217))) (node (node (lf 1269787) (lf 8412490002516081475612) (lf 1071975465952804952) (lf 1269787)) (node (lf 35738356244527) (lf 1026932871938015286) (lf 35738356244527) (lf 35738356244527)) (node (lf 123160269275294) (lf 9150666047623862812768) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178833) (lf 8191093033839028895752) (lf 3178833) (lf 3178833))) (node (node (lf 53330676293657) (lf 8412724189696705167388) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907840344261) (lf 8265123232001670463546) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273498697) (lf 134699570495500) (lf 57731273498697) (lf 57731273498697)) (node (lf 1008905281637974068) (lf 7453232280287582666764) (lf 1008905281637974068) (lf 1008905281637974068)))) (node (node (node (lf 9739988966106397196292) (lf 1117024657037197323) (lf 7305631313796454940698) (lf 9739988966106397196292)) (node (lf 12483674284) (lf 918833285130797108) (lf 12483674284) (lf 12483674284)) (node (lf 5167947789) (lf 8855446071655795523656) (lf 5167947789) (lf 5167947789)) (node (lf 2040053) (lf 134701181108260) (lf 2040053) (lf 2040053))) (node (node (lf 11879456909) (lf 1035937872303685656) (lf 8781623053369664536624) (lf 11879456909)) (node (lf 3959857203) (lf 8855419039062914973748) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 1035944469642133588) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277077) (lf 138001997692998) (lf 3277077) (lf 3277077))) (node (node (lf 837756402579759250) (lf 837755296490635292) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015844126878) (lf 15435874358) (lf 105015844126878) (lf 105015844126878)) (node (lf 7181475939) (lf 1130485978969063432) (lf 7181475939) (lf 7181475939)) (node (lf 3178857) (lf 7305766411889671651336) (lf 3178857) (lf 3178857))) (node (node (lf 8265006124671624773776) (lf 98967589650476) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12027628456416746422278) (lf 8043681241621995257920) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16175177957) (lf 134703328296980) (lf 16175177957) (lf 16175177957)) (node (lf 136347495350283) (lf 909804097522712588) (lf 136347495350283) (lf 136347495350283))))) (node (node (node (node (lf 286739) (lf 1117004865827602443) (lf 972868784883023892) (lf 286739)) (node (lf 10773348927598900822020) (lf 105564659515436) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4899528713) (lf 8265123235300205346880) (lf 4899528713) (lf 4899528713)) (node (lf 110620845065368920025317422) (lf 1130514567211335702) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112711552868493) (lf 1026915279751708696) (lf 7969849211738563002400) (lf 112711552868493)) (node (lf 3288719399) (lf 105565196386356) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 123158993305676) (lf 7449862223) (lf 7449862223)) (node (lf 136905708437720) (lf 134702523875376) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 29139004497941) (lf 15033171992) (lf 7305793463174249873470) (lf 29139004497941)) (node (lf 134152768102578) (lf 981886979388424246) (lf 134152768102578) (lf 134152768102578)) (node (lf 1117015867454554312) (lf 131956831289446) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227941) (lf 693629111150739464) (lf 3227941) (lf 3227941))) (node (node (lf 1302559) (lf 7822284264148849655836) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 1080990361923141686) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260004) (lf 1103500665089097736) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 196615) (lf 693631310173995020) (lf 196615) (lf 196615)))) (node (node (node (lf 872488965) (lf 15301927012) (lf 108858631045140) (lf 872488965)) (node (lf 56628540203047) (lf 8412670155297269645356) (lf 56628540203047) (lf 56628540203047)) (node (lf 119310502125705) (lf 1116998268758081600) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175186156) (lf 1130534358689366042) (lf 16175186156) (lf 16175186156))) (node (node (lf 385055) (lf 1116991671687872536) (lf 891802893152731172) (lf 385055)) (node (lf 1450033) (lf 9150485879449511854132) (lf 1450033) (lf 1450033)) (node (lf 12396716463577138528272) (lf 1026932872340865100) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 3195139) (lf 138001461477438) (lf 3195139) (lf 3195139))) (node (node (lf 10604437638) (lf 1117018059967332376) (lf 972885278631592004) (lf 10604437638)) (node (lf 34638576115739) (lf 13422362678) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 1080983764853407834) (lf 1826911) (lf 1826911)) (node (lf 3227973) (lf 828747002958528520) (lf 3227973) (lf 3227973))) (node (node (lf 12819095707) (lf 8486457122796149047324) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021381) (lf 8486421110491804434490) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805726941383) (lf 1103473177566429196) (lf 135805726941383) (lf 135805726941383)) (node (lf 1116978477548142603) (lf 6125012663782550487052) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 882795696314450053) (lf 1080987063388209163) (lf 972878684648833046) (lf 882795696314450053)) (node (lf 11879620745) (lf 8855446056262632734764) (lf 11879620745) (lf 11879620745)) (node (lf 113813212455107) (lf 123158724870216) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007219) (lf 1130534359092019232) (lf 2007219) (lf 2007219))) (node (node (lf 1140957193) (lf 918839882200645656) (lf 7305793449980110340134) (lf 1140957193)) (node (lf 12953460909) (lf 9150539922645040398388) (lf 12953460909) (lf 12953460909)) (node (lf 48933972254741) (lf 8486484175180238897236) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260685) (lf 1130525565012131902) (lf 3260685) (lf 3260685))) (node (node (lf 85231410240267290920763402) (lf 6862999529118679597084) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592303) (lf 1117004865827602486) (lf 4362592303) (lf 4362592303)) (node (lf 53332690018337) (lf 1080989262411546724) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293521) (lf 8191102041038283653128) (lf 3293521) (lf 3293521))) (node (node (lf 87046201075363972919820304) (lf 9150593952646429409308) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907571875973) (lf 8412724206189379584058) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642341) (lf 137999044263956) (lf 66528037642341) (lf 66528037642341)) (node (lf 1080962874132037643) (lf 891813890684928012) (lf 1080962874132037643) (lf 1080962874132037643)))) (node (node (node (lf 9740205143287027277830) (lf 864776894657298456) (lf 882790196339834906) (lf 9740205143287027277830)) (node (lf 26941055082509) (lf 1008905279020384308) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 8855464086054305038408) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023543) (lf 1103478676869480486) (lf 2023543) (lf 2023543))) (node (node (lf 792721505079361672) (lf 13690830872) (lf 909831590682116158) (lf 792721505079361672)) (node (lf 3959840803) (lf 1008905279691817012) (lf 3959840803) (lf 3959840803)) (node (lf 66526426865689) (lf 123159932829786) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227927) (lf 134703731245130) (lf 3227927) (lf 3227927))) (node (node (lf 981886983952621714) (lf 10469425180) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362584096) (lf 1008926169741606966) (lf 4362584096) (lf 4362584096)) (node (lf 7181459523) (lf 1103472077786349576) (lf 7181459523) (lf 7181459523)) (node (lf 3342697) (lf 7305793433487435923464) (lf 3342697) (lf 3342697))) (node (node (lf 2617548835) (lf 837764092583657516) (lf 2617548835) (lf 2617548835)) (node (lf 113812943986883) (lf 8043699256020504772672) (lf 113812943986883) (lf 113812943986883)) (node (lf 15906676909) (lf 134704670638100) (lf 15906676909) (lf 15906676909)) (node (lf 1080966172666970119) (lf 792716001010696212) (lf 1080966172666970119) (lf 1080966172666970119))))) (node (node (node (node (lf 1106053) (lf 1008922871206674443) (lf 104465953177620) (lf 1106053)) (node (lf 125905692565667) (lf 864785693569187884) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286981) (lf 8855419045659984740416) (lf 5973286981) (lf 5973286981)) (node (lf 131957436235950) (lf 1130491477735243802) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 112711552966797) (lf 1116987273641295896) (lf 7453376406470775062560) (lf 112711552966797)) (node (lf 7449468967) (lf 8486367063997741006900) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 131955086458956) (lf 14966972615) (lf 14966972615)) (node (lf 2056411) (lf 1103489672657010736) (lf 2056411) (lf 2056411))) (node (node (lf 46732801187861) (lf 16107044888) (lf 8781532989073698357310) (lf 46732801187861)) (node (lf 34638307680279) (lf 102261695397942) (lf 34638307680279) (lf 34638307680279)) (node (lf 51683154083914) (lf 136355548954736) (lf 51683154083914) (lf 51683154083914)) (node (lf 3260711) (lf 882780298318872584) (lf 3260711) (lf 3260711))) (node (node (lf 6375612447) (lf 8486367050803601473564) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 1117024657037197366) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 134699302060040) (lf 1892455) (lf 1892455)) (node (lf 126452897726488) (lf 792710503452540940) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 1409392645) (lf 868363) (lf 6493974572352735019030) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 119858310889516) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 972888033719779464) (lf 8265060189303468556360) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175169712) (lf 1130500274231050272) (lf 16175169712) (lf 16175169712))) (node (node (lf 1187975) (lf 116553870131224) (lf 855785095410728998) (lf 1187975)) (node (lf 62126769446957) (lf 8265060178308352278580) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 8855473095452583051340) (lf 1728595) (lf 1728595)) (node (lf 3293443) (lf 134703731900490) (lf 3293443) (lf 3293443))) (node (node (lf 18143619768329) (lf 136347495776280) (lf 8191327255104513048646) (lf 18143619768329)) (node (lf 3959832602) (lf 1035937872303685686) (lf 3959832602) (lf 3959832602)) (node (lf 6376087631) (lf 1026943867457142880) (lf 6376087631) (lf 6376087631)) (node (lf 3211591) (lf 6493974564656153624584) (lf 3211591) (lf 3211591))) (node (node (lf 14966841503) (lf 119857237147676) (lf 14966841503) (lf 14966841503)) (node (lf 97926681115943860034904068) (lf 8265096210403906191418) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1108016365720846534) (lf 1103486371706159116) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 94565113888779) (lf 693631315408535564) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 319495) (lf 125351439925259) (lf 8191210135125922136086) (lf 319495)) (node (lf 96768164659336) (lf 9150611975841031946284) (lf 96768164659336) (lf 96768164659336)) (node (lf 113263389532354) (lf 131954818023496) (lf 113263389532354) (lf 113263389532354)) (node (lf 2023603) (lf 134702523777060) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 1026926274868150296) (lf 1071957878195994672) (lf 2214731785)) (node (lf 132503030833297) (lf 126455917625396) (lf 132503030833297) (lf 132503030833297)) (node (lf 48384216432660) (lf 8412724220483030745172) (lf 48384216432660) (lf 48384216432660)) (node (lf 3211535) (lf 1103500669115629636) (lf 3211535) (lf 3211535))) (node (node (lf 87421711769747) (lf 98966515908636) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341791) (lf 1026937269984591926) (lf 4228341791) (lf 4228341791)) (node (lf 123710025179297) (lf 1117019159479009382) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227993) (lf 882806691161735176) (lf 3227993) (lf 3227993))) (node (node (lf 123708011454623) (lf 9150611967044938924060) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377182341) (lf 9150611983537613340730) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282160193960349040712) (lf 134701314785300) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 112155286749191) (lf 7453340366678639755276) (lf 112155286749191) (lf 112155286749191)))) (node (node (node (lf 106507) (lf 10469212184) (lf 738678306798600224) (lf 106507)) (node (lf 26391299260428) (lf 1080962874132054068) (lf 26391299260428) (lf 26391299260428)) (node (lf 129756131049612) (lf 9150620998433449492552) (lf 129756131049612) (lf 129756131049612)) (node (lf 974951) (lf 1103486373450989606) (lf 974951) (lf 974951))) (node (node (lf 5570207763) (lf 112157300195352) (lf 909834889216999492) (lf 5570207763)) (node (lf 12148170899) (lf 1026919678201331764) (lf 12148170899) (lf 12148170899)) (node (lf 66526426767385) (lf 131956025983066) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162395) (lf 138003608305758) (lf 3162395) (lf 3162395))) (node (node (lf 15944730714125) (lf 85769020948508) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691323553) (lf 1080983764853276726) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789603) (lf 1103478674856214536) (lf 15369789603) (lf 15369789603)) (node (lf 3187075) (lf 882780300735184904) (lf 3187075) (lf 3187075))) (node (node (lf 1351843) (lf 11543167020) (lf 1351843) (lf 1351843)) (node (lf 927851487757353094) (lf 116561118134336) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129856929895) (lf 134706147213332) (lf 62129856929895) (lf 62129856929895)) (node (lf 1026926274868150283) (lf 882790193923571732) (lf 1026926274868150283) (lf 1026926274868150283)))))) (node (node (node (node (node (lf 155653) (lf 1117002667811340360) (lf 855771894291628052) (lf 155653)) (node (lf 1859747) (lf 1080958476085542956) (lf 1859747) (lf 1859747)) (node (lf 1646665) (lf 119859653066816) (lf 1646665) (lf 1646665)) (node (lf 62129856897071) (lf 1130493676490096662) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 80999653353768227677749252) (lf 1116978477548142616) (lf 792721502327144480) (lf 80999653353768227677749252)) (node (lf 15906218125) (lf 8264979113515059462196) (lf 15906218125) (lf 15906218125)) (node (lf 778319) (lf 8043735291414593568844) (lf 778319) (lf 778319)) (node (lf 2039929) (lf 1130514568285077542) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 1008922871206674456) (lf 999907981276201030) (lf 14161207443)) (node (lf 29140480991253) (lf 1116991671688314932) (lf 29140480991253) (lf 29140480991253)) (node (lf 136904298930389) (lf 131956428636256) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178785) (lf 5682227753418909384712) (lf 3178785) (lf 3178785))) (node (node (lf 17594132365324) (lf 102265050841116) (lf 17594132365324) (lf 17594132365324)) (node (lf 869299194036617376) (lf 1080987063388209206) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57731139018789) (lf 1130507969201946632) (lf 57731139018789) (lf 57731139018789)) (node (lf 125353386082315) (lf 909801898499457032) (lf 125353386082315) (lf 125353386082315)))) (node (node (node (lf 1335431) (lf 116555346771979) (lf 122058139484180) (lf 1335431)) (node (lf 12148056197) (lf 8855337969871575646252) (lf 12148056197) (lf 12148056197)) (node (lf 57729259970569) (lf 1026926275271098432) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974385) (lf 1130507970409906202) (lf 1974385) (lf 1974385))) (node (node (lf 918828892453707908) (lf 12080021528) (lf 828753601907441700) (lf 918828892453707908)) (node (lf 16040468655) (lf 109963242962996) (lf 16040468655) (lf 16040468655)) (node (lf 7583948873) (lf 8855419052257054507084) (lf 7583948873) (lf 7583948873)) (node (lf 7986864191) (lf 1103500667773452336) (lf 7986864191) (lf 7986864191))) (node (node (lf 84022336846697872777953286) (lf 1026943867054456856) (lf 8781541996272953114686) (lf 84022336846697872777953286)) (node (lf 531454995955236886) (lf 12885426230) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 122610245066907) (lf 9150593986731289870426) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244337) (lf 6493929528659879837704) (lf 3244337) (lf 3244337))) (node (node (lf 6375596055) (lf 7822338307344378200092) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 8265006138411358617658) (lf 1613893) (lf 1613893)) (node (lf 65428391780423) (lf 137998104690700) (lf 65428391780423) (lf 65428391780423)) (node (lf 954848891969896476) (lf 909804095509004300) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 4630814725) (lf 16643981323) (lf 720658410730946582) (lf 4630814725)) (node (lf 11879637157) (lf 136350985551916) (lf 11879637157) (lf 11879637157)) (node (lf 50032947060803) (lf 8043735289215570313288) (lf 50032947060803) (lf 50032947060803)) (node (lf 811059) (lf 1130512368859136032) (lf 811059) (lf 811059))) (node (node (lf 1433735) (lf 126450682740760) (lf 999900283486847014) (lf 1433735)) (node (lf 11216124835161333678096) (lf 116560312827956) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14295916691) (lf 123159530176596) (lf 14295916691) (lf 14295916691)) (node (lf 3227913) (lf 16443179112) (lf 3227913) (lf 3227913))) (node (node (lf 48929945329673) (lf 7822194192156302082076) (lf 8781623067663315697738) (lf 48929945329673)) (node (lf 1126004372998078618) (lf 13690830902) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008928926708908190) (lf 9150621011627589025888) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162443) (lf 7969714090555602108424) (lf 3162443) (lf 3162443))) (node (node (lf 53328528777241) (lf 131951865233436) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311491) (lf 125356808634426) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 1130514566540247052) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 954862082686615563) (lf 720652913172807692) (lf 954862082686615563) (lf 954862082686615563)))) (node (node (node (lf 1630343) (lf 131950455947370) (lf 8781650060673777647638) (lf 1630343)) (node (lf 12550774947) (lf 837768490630168628) (lf 12550774947) (lf 12550774947)) (node (lf 5167996997) (lf 9150566955237920948296) (lf 5167996997) (lf 5167996997)) (node (lf 1859763) (lf 1130514568150859812) (lf 1859763) (lf 1859763))) (node (node (lf 401425) (lf 13422362648) (lf 8191246178216592326704) (lf 401425)) (node (lf 8855301943827497320592) (lf 8412697181293080428596) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 134154915848388) (lf 1026937270387376212) (lf 134154915848388) (lf 134154915848388)) (node (lf 3178773) (lf 1103500669249847366) (lf 3178773) (lf 3178773))) (node (node (lf 120409073885339) (lf 810733701947621404) (lf 120409073885339) (lf 120409073885339)) (node (lf 105565935583390) (lf 14630469686) (lf 105565935583390) (lf 105565935583390)) (node (lf 15101264032) (lf 134699301371912) (lf 15101264032) (lf 15101264032)) (node (lf 3277151) (lf 101164197412872) (lf 3277151) (lf 3277151))) (node (node (lf 864779649745649808) (lf 810742494550982700) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8412670172895966150788) (lf 9150666026733141884986) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7382851682) (lf 16845832212) (lf 7382851682) (lf 7382851682)) (node (lf 7113981963) (lf 8191246158425383026700) (lf 7113981963) (lf 7113981963))))) (node (node (node (node (lf 155659) (lf 1026932871938015243) (lf 87967909806100) (lf 155659)) (node (lf 55528894341157) (lf 9150422824656682041388) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 12885770304) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960495) (lf 138001058545686) (lf 7449960495) (lf 7449960495))) (node (node (lf 81000834017453136196747268) (lf 954857684640038936) (lf 999900283084193824) (lf 81000834017453136196747268)) (node (lf 130303739076749) (lf 7379562419573154644020) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 8855392030659290234956) (lf 7449731147) (lf 7449731147)) (node (lf 8121139288) (lf 137999850209318) (lf 8121139288) (lf 8121139288))) (node (node (lf 29138736029715) (lf 1080980466318344216) (lf 118759604682840) (lf 29138736029715)) (node (lf 3557064724) (lf 918836583665713206) (lf 3557064724) (lf 3557064724)) (node (lf 136354476007636) (lf 131956697071716) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326241) (lf 7453115184498247565320) (lf 3326241) (lf 3326241))) (node (node (lf 87971467575436) (lf 8855274910680699322396) (lf 87971467575436) (lf 87971467575436)) (node (lf 5033730115) (lf 1080989262411497526) (lf 5033730115) (lf 5033730115)) (node (lf 57181383196708) (lf 1130512367248523272) (lf 57181383196708) (lf 57181383196708)) (node (lf 109960223064088) (lf 8781650052977196253192) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 1597603) (lf 14630469643) (lf 104460584468500) (lf 1597603)) (node (lf 125906229436549) (lf 116559775957036) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745161) (lf 8855473088855513284672) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584161841) (lf 1130514567479771162) (lf 7584161841) (lf 7584161841))) (node (node (lf 253963) (lf 1035926877187244056) (lf 855774096133701668) (lf 253963)) (node (lf 12819226791) (lf 8486403092794760036404) (lf 12819226791) (lf 12819226791)) (node (lf 7584096333) (lf 8855446073854818779212) (lf 7584096333) (lf 7584096333)) (node (lf 7919616062) (lf 138000521297968) (lf 7919616062) (lf 7919616062))) (node (node (lf 86871553228934) (lf 1035953265466703896) (lf 1071961172301643838) (lf 86871553228934)) (node (lf 16711688377) (lf 1035933474257109046) (lf 16711688377) (lf 16711688377)) (node (lf 1126021967331803290) (lf 9150612001129799385178) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3350935) (lf 7969669054559328321544) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 116558702215196) (lf 12819112095) (lf 12819112095)) (node (lf 55531042054213) (lf 9150449853951027707962) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 1103469879031496716) (lf 131407143526599) (lf 131407143526599)) (node (lf 1026906483658555403) (lf 1071933684510261260) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 11074117765) (lf 123154362876000) (lf 855785094336987158) (lf 11074117765)) (node (lf 11879637129) (lf 8855419034664868462636) (lf 11879637129) (lf 11879637129)) (node (lf 58829979607107) (lf 8855392028460266979400) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056437) (lf 1130525562998865952) (lf 2056437) (lf 2056437))) (node (node (lf 1695919) (lf 12482723864) (lf 7969849215037097885734) (lf 1695919)) (node (lf 12953460911) (lf 8486457135990288580660) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 131955623329876) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 1130512370872401982) (lf 3178765) (lf 3178765))) (node (node (lf 50029725442067) (lf 774704904928591900) (lf 1071978764487688286) (lf 50029725442067)) (node (lf 4362592315) (lf 1035940071326974006) (lf 4362592315) (lf 4362592315)) (node (lf 122610177917086) (lf 1035953265735155812) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211601) (lf 738665112659066888) (lf 3211601) (lf 3211601))) (node (node (lf 53330676293649) (lf 8486511165991677591580) (lf 53330676293649) (lf 53330676293649)) (node (lf 112713432342661) (lf 8486484160886587736122) (lf 112713432342661) (lf 112713432342661)) (node (lf 66528037642343) (lf 1130534357749841932) (lf 66528037642343) (lf 66528037642343)) (node (lf 1026919680147488820) (lf 7453277316283856453644) (lf 1026919680147488820) (lf 1026919680147488820)))) (node (node (node (lf 79791760533807327459983364) (lf 774704900767711256) (lf 720660609754202138) (lf 79791760533807327459983364)) (node (lf 12483657890) (lf 954862082686631988) (lf 12483657890) (lf 12483657890)) (node (lf 42336164282380) (lf 9150593976835685220424) (lf 42336164282380) (lf 42336164282380)) (node (lf 2007269) (lf 137999715991588) (lf 2007269) (lf 2007269))) (node (node (lf 10805715081) (lf 1080973869248479256) (lf 999895881279586352) (lf 10805715081)) (node (lf 3557187619) (lf 9150566944242804670516) (lf 3557187619) (lf 3557187619)) (node (lf 53332287332377) (lf 1080980466318524500) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326229) (lf 1103512763877933126) (lf 3326229) (lf 3326229))) (node (node (lf 981871590655615122) (lf 864776894657511452) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1581121) (lf 868406) (lf 1581121) (lf 1581121)) (node (lf 6778806339) (lf 1130488177992351752) (lf 6778806339) (lf 6778806339)) (node (lf 3211625) (lf 7969849198544423469064) (lf 3211625) (lf 3211625))) (node (node (lf 1008911880453079184) (lf 8412526040109193527340) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217785703672605851654) (lf 9150485886046581620800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177933) (lf 134703462531092) (lf 16175177933) (lf 16175177933)) (node (lf 864793387331960843) (lf 8781559983183671934988) (lf 864793387331960843) (lf 864793387331960843))))) (node (node (node (node (lf 548883) (lf 14228185172) (lf 999890383049900052) (lf 548883)) (node (lf 11611185315) (lf 8043645201829859950636) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745223) (lf 8412697187890150195264) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507192058063) (lf 1130525562327777302) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 95118293049477) (lf 1035922479140667416) (lf 8191210140623480274976) (lf 95118293049477)) (node (lf 4228259887) (lf 8043645206227906461748) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 125358016593996) (lf 13893198023) (lf 13893198023)) (node (lf 136905708437688) (lf 138001058758704) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 46731190542357) (lf 15301640216) (lf 7969876249829001691198) (lf 46731190542357)) (node (lf 134152566751396) (lf 1008908577555300406) (lf 134152566751396) (lf 134152566751396)) (node (lf 1794139) (lf 136354877866086) (lf 1794139) (lf 1794139)) (node (lf 3162407) (lf 720650709317615624) (lf 3162407) (lf 3162407))) (node (node (lf 2214846491) (lf 105563585773596) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 1117019159478976566) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 1130522262853320712) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 1105944) (lf 720652908340871180) (lf 1105944) (lf 1105944)))) (node (node (node (lf 1409359877) (lf 15436144742) (lf 122052770775060) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 954857686116761644) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119310502109321) (lf 9150666030031676768320) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507124990128) (lf 1130493677161185312) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 647199) (lf 102258474139672) (lf 8191264186018032074788) (lf 647199)) (node (lf 35737416622125) (lf 7822338320538517733428) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396716473472877428752) (lf 8855464088253328293964) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 3227907) (lf 134703329247300) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768341) (lf 1080990361923141656) (lf 999906876395864132) (lf 18143619768341)) (node (lf 4161232946) (lf 981894675969933366) (lf 4161232946) (lf 4161232946)) (node (lf 6510338139) (lf 1117012562409242714) (lf 6510338139) (lf 6510338139)) (node (lf 3260741) (lf 7231817306008113594376) (lf 3260741) (lf 3260741))) (node (node (lf 14966579355) (lf 954848890023739420) (lf 14966579355) (lf 14966579355)) (node (lf 97926090784102505085681668) (lf 918836585679126586) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941351) (lf 1130494775330652172) (lf 135805726941351) (lf 135805726941351)) (node (lf 864785690750451723) (lf 7231817308207136849932) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 1105927) (lf 1117015860944044039) (lf 999900282413105174) (lf 1105927)) (node (lf 12416491657) (lf 9150593961442522431532) (lf 12416491657) (lf 12416491657)) (node (lf 120410416455883) (lf 125357748158536) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056439) (lf 1130494776941264932) (lf 2056439) (lf 2056439))) (node (node (lf 2214731789) (lf 954868679756480536) (lf 882796793409601574) (lf 2214731789)) (node (lf 11879686289) (lf 119858847760436) (lf 11879686289) (lf 11879686289)) (node (lf 48384216547396) (lf 981901274113589332) (lf 48384216547396) (lf 48384216547396)) (node (lf 3293453) (lf 138001460822078) (lf 3293453) (lf 3293453))) (node (node (lf 85232590831888008332066826) (lf 7084360458003596869660) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592287) (lf 14227767350) (lf 4362592287) (lf 4362592287)) (node (lf 6510338081) (lf 1117018059967381604) (lf 6510338081) (lf 6510338081)) (node (lf 3342673) (lf 7305703361494888349704) (lf 3342673) (lf 3342673))) (node (node (lf 87046201075363972919787536) (lf 8486529180390187106332) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125908377247941) (lf 1008908578226700346) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454227529) (lf 134700912082964) (lf 62129454227529) (lf 62129454227529)) (node (lf 1116991671687872523) (lf 909828289194442764) (lf 1116991671687872523) (lf 1116991671687872523)))) (node (node (node (lf 13490004101) (lf 900805692213133336) (lf 891797395594592282) (lf 13490004101)) (node (lf 3221594148) (lf 1026919677798301748) (lf 3221594148) (lf 3221594148)) (node (lf 130305886822541) (lf 9150611991234194735176) (lf 130305886822541) (lf 130305886822541)) (node (lf 991351) (lf 1130500274633703462) (lf 991351) (lf 991351))) (node (node (lf 1204243) (lf 1008918473160097816) (lf 972881985465417790) (lf 1204243)) (node (lf 3959840787) (lf 8855446060660679245876) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769417) (lf 125358956118106) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277079) (lf 1130534361910591562) (lf 3277079) (lf 3277079))) (node (node (lf 1286173) (lf 1008892084880850972) (lf 1286173) (lf 1286173)) (node (lf 4362469408) (lf 1026940568519524406) (lf 4362469408) (lf 4362469408)) (node (lf 7181459491) (lf 1130493675550572552) (lf 7181459491) (lf 7181459491)) (node (lf 3285391) (lf 7453367386077380771848) (lf 3285391) (lf 3285391))) (node (node (lf 3422871587) (lf 864785690750533676) (lf 3422871587) (lf 3422871587)) (node (lf 127007083520195) (lf 8265060184905422045248) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906480301) (lf 134705073340436) (lf 15906480301) (lf 15906480301)) (node (lf 1116994970222805003) (lf 101165136265236) (lf 1116994970222805003) (lf 1116994970222805003))))) (node (node (node (node (lf 1204357) (lf 1026937269984591879) (lf 107764488110100) (lf 1204357)) (node (lf 125906229436579) (lf 9150449846254446313516) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028805) (lf 8412724209487914467392) (lf 7047028805) (lf 7047028805)) (node (lf 1080995317645164718) (lf 1130493676758532122) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 774704907479523460) (lf 98959670804504) (lf 891800694129475616) (lf 774704907479523460)) (node (lf 7449600047) (lf 8855301945472603127860) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 136353133035596) (lf 16040714439) (lf 16040714439)) (node (lf 2056379) (lf 1103490772168654896) (lf 2056379) (lf 2056379))) (node (node (lf 46732801122309) (lf 16643981336) (lf 7453376422963449479230) (lf 46732801122309)) (node (lf 34638307581975) (lf 1080966172666970166) (lf 34638307581975) (lf 34638307581975)) (node (lf 51683154083866) (lf 8412724223781565628506) (lf 51683154083866) (lf 51683154083866)) (node (lf 3309863) (lf 891787497707831304) (lf 3309863) (lf 3309863))) (node (node (lf 2080595991) (lf 8855301932278463594524) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 7527136375461634375738) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 137997836943368) (lf 61029942616135) (lf 61029942616135)) (node (lf 136347495104523) (lf 101164465160204) (lf 136347495104523) (lf 136347495104523)))) (node (node (node (lf 2483134469) (lf 16107233392) (lf 828750302432985110) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 123156845821996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118760746303624) (lf 918844282260521032) (lf 118760746303624) (lf 118760746303624)) (node (lf 974947) (lf 134702523744288) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 442392) (lf 882806693175001126) (lf 1302673)) (node (lf 62126769446929) (lf 8412634130898297126964) (lf 62126769446929) (lf 62126769446929)) (node (lf 6107603027) (lf 9150621000632472748108) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 138002266783818) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233367) (lf 1117024657037197336) (lf 972886378143219782) (lf 48930482233367)) (node (lf 12819325107) (lf 109958276907062) (lf 12819325107) (lf 12819325107)) (node (lf 12913153249393756454942) (lf 8855464099248444571744) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227975) (lf 828750301493461000) (lf 3227975) (lf 3227975))) (node (node (lf 8191210140627843104918) (lf 123155772080156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112713432342723) (lf 954865382698156090) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108016365720846502) (lf 1130507969470382092) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1080958476085461003) (lf 8781343810401557757964) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 581639) (lf 1080989263955099748) (lf 855766399552307222) (lf 581639)) (node (lf 101166211170440) (lf 9150620983040286703660) (lf 101166211170440) (lf 101166211170440)) (node (lf 119860593524939) (lf 136352864600136) (lf 119860593524939) (lf 119860593524939)) (node (lf 2056419) (lf 138001058660388) (lf 2056419) (lf 2056419))) (node (node (lf 3288473609) (lf 1035933474257109016) (lf 7231979457584931782704) (lf 3288473609)) (node (lf 12953460881) (lf 12080463924) (lf 12953460881) (lf 12953460881)) (node (lf 119311307530437) (lf 1008922871877861460) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244303) (lf 1130525565414785092) (lf 3244303) (lf 3244303))) (node (node (lf 102815008792731) (lf 8043591149838238384156) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405487) (lf 1035944469373550646) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101313240) (lf 9150666050922397696102) (lf 15101313240) (lf 15101313240)) (node (lf 3277145) (lf 891813890416492552) (lf 3277145) (lf 3277145))) (node (node (lf 106113677893777) (lf 1035913683316555804) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670172896167502018) (lf 1035930175990972474) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282196226605860044872) (lf 137999849668628) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 112155286749195) (lf 855760901994168332) (lf 112155286749195) (lf 112155286749195)))) (node (node (node (lf 221195) (lf 1026906483658555416) (lf 828753601639006240) (lf 221195)) (node (lf 11879686309) (lf 1116991671687888948) (lf 11879686309) (lf 11879686309)) (node (lf 129756131000460) (lf 1080973869248757832) (lf 129756131000460) (lf 129756131000460)) (node (lf 974903) (lf 1130507971215212582) (lf 974903) (lf 974903))) (node (node (lf 1812127763) (lf 1080976068271767576) (lf 999906881764573252) (lf 1812127763)) (node (lf 12550824099) (lf 8855464075059188760628) (lf 12550824099) (lf 12550824099)) (node (lf 12691792317210304249880) (lf 136354072559706) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195163) (lf 1130534363252768862) (lf 3195163) (lf 3195163))) (node (node (lf 18143888187405) (lf 1080949679992520732) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288670369) (lf 1117012562409111606) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007363) (lf 1130500272620437512) (lf 15504007363) (lf 15504007363)) (node (lf 3219847) (lf 7453376393276635529224) (lf 3219847) (lf 3219847))) (node (node (lf 12013838499) (lf 981879282806997036) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 8043735284817523802176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211051) (lf 138004682096660) (lf 7584211051) (lf 7584211051)) (node (lf 1116998268757737483) (lf 891797393312530452) (lf 1116998268757737483) (lf 1116998268757737483)))))) (node (node (node (node (node (lf 286725) (lf 13691314252) (lf 882793492458504212) (lf 286725)) (node (lf 1351717) (lf 1116987273641377836) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 123158187999296) (lf 4899528773) (lf 4899528773)) (node (lf 7584210991) (lf 1130494776001740822) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000833945388945089052676) (lf 810742494416699416) (lf 855785095008075808) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 8412553066105004310580) (lf 97318390243469) (lf 97318390243469)) (node (lf 909391) (lf 8265096220299510841420) (lf 909391) (lf 909391)) (node (lf 66528440295513) (lf 1103503965637296166) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12013756563) (lf 1026937269984591896) (lf 108864000032838) (lf 12013756563)) (node (lf 3557179428) (lf 9150666023434607001652) (lf 3557179428) (lf 3557179428)) (node (lf 136903762026697) (lf 136354475212896) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211553) (lf 5903588682303826657288) (lf 3211553) (lf 3211553))) (node (node (lf 88521223397517) (lf 8264979100320919928860) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115221553312) (lf 1117015860944044086) (lf 106115221553312) (lf 106115221553312)) (node (lf 57181383442500) (lf 1103489669972656136) (lf 57181383442500) (lf 57181383442500)) (node (lf 9060565003) (lf 8191327221019652587528) (lf 9060565003) (lf 9060565003)))) (node (node (node (lf 1597575) (lf 1117009264881107028) (lf 12348882964) (lf 1597575)) (node (lf 15369412773) (lf 112161729380396) (lf 15369412773) (lf 15369412773)) (node (lf 7047159881) (lf 8855464081656258527296) (lf 7047159881) (lf 7047159881)) (node (lf 7584211049) (lf 1130511268944838682) (lf 7584211049) (lf 7584211049))) (node (node (lf 139275) (lf 981883680853491736) (lf 8191147092427720228900) (lf 139275)) (node (lf 1433767) (lf 8043681235024925491252) (lf 1433767) (lf 1433767)) (node (lf 7584096335) (lf 9150566957436944203852) (lf 7584096335) (lf 7584096335)) (node (lf 7449862207) (lf 1103503966308384816) (lf 7449862207) (lf 7449862207))) (node (node (lf 10256524826167014998022) (lf 1035951066443415576) (lf 8191327250706466537534) (lf 10256524826167014998022)) (node (lf 12953526453) (lf 981890277923356726) (lf 12953526453) (lf 12953526453)) (node (lf 122610245001371) (lf 8486529214475047567450) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260721) (lf 828744803935240200) (lf 3260721) (lf 3260721))) (node (node (lf 6375858207) (lf 8265060165114212745244) (lf 6375858207) (lf 6375858207)) (node (lf 55530505150531) (lf 8412580091001303466042) (lf 55530505150531) (lf 55530505150531)) (node (lf 65428391780391) (lf 1103464381473275916) (lf 65428391780391) (lf 65428391780391)) (node (lf 954848888546885643) (lf 972854491231715340) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 9463472261) (lf 1008926172358901850) (lf 828753600967917590) (lf 9463472261)) (node (lf 12416508069) (lf 8265123224305089069100) (lf 12416508069) (lf 12416508069)) (node (lf 58829979623499) (lf 8265096218100487585864) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 1130514567882424352) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 131948911968280) (lf 101166210678822) (lf 1695879)) (node (lf 11216124835161333661712) (lf 8043735278220454035508) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14698569923) (lf 125358553464916) (lf 14698569923) (lf 14698569923)) (node (lf 3260681) (lf 134706147819630) (lf 3260681) (lf 3260681))) (node (node (lf 48930482233353) (lf 94568469331996) (lf 999917871512141912) (lf 48930482233353)) (node (lf 1564735) (lf 981896874993221686) (lf 1564735) (lf 1564735)) (node (lf 123160269373598) (lf 1080987063388291168) (lf 123160269373598) (lf 123160269373598)) (node (lf 3195211) (lf 8191075019440519381000) (lf 3195211) (lf 3195211))) (node (node (lf 53330676293661) (lf 136349911810076) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182403) (lf 12483117114) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243941) (lf 1103503963892465676) (lf 62129454243941) (lf 62129454243941)) (node (lf 12080701492) (lf 7453223273088327909388) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 1122313) (lf 131948912394251) (lf 1071939182069088278) (lf 1122313)) (node (lf 102266259734690) (lf 864790088797044788) (lf 102266259734690) (lf 102266259734690)) (node (lf 5167996941) (lf 8486511190180933402696) (lf 5167996941) (lf 5167996941)) (node (lf 1728691) (lf 1103500666968145956) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 1008916274136809496) (lf 891809490222497840) (lf 9731940489)) (node (lf 1466419) (lf 8486484157588052852788) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 8855464092651374805076) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 1130525565549002822) (lf 3195157) (lf 3195157))) (node (node (lf 120409073901723) (lf 8855247889082935050268) (lf 120409073901723) (lf 120409073901723)) (node (lf 864796144299262110) (lf 15033172022) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1859683) (lf 137997836255240) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 1071957875511640072) (lf 3318163) (lf 3318163))) (node (node (lf 1008894837821505680) (lf 7084360466799689891884) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172896167501956) (lf 7822320312737077985344) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7382851658) (lf 134702925594644) (lf 7382851658) (lf 7382851658)) (node (lf 131948911968267) (lf 891789699013197836) (lf 131948911968267) (lf 131948911968267))))) (node (node (node (node (lf 286731) (lf 112157300195339) (lf 90166933094420) (lf 286731)) (node (lf 10773132750418740527108) (lf 7379562415175108132908) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5973286983) (lf 131954281152576) (lf 5973286983) (lf 5973286983)) (node (lf 7449927759) (lf 1130507970141470742) (lf 7449927759) (lf 7449927759))) (node (node (lf 95118293082253) (lf 11543085080) (lf 101165808025632) (lf 95118293082253)) (node (lf 1062946280693858444) (lf 7527136372163099492404) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989319) (lf 9150539935839179931724) (lf 6375989319) (lf 6375989319)) (node (lf 8121024600) (lf 1103512761730449446) (lf 8121024600) (lf 8121024600))) (node (node (lf 29139004465171) (lf 1117009263874179096) (lf 122058139566174) (lf 29139004465171)) (node (lf 101716973740197) (lf 954865381221548086) (lf 101716973740197) (lf 101716973740197)) (node (lf 136354006204616) (lf 136354743648356) (lf 136354006204616) (lf 136354006204616)) (node (lf 3178789) (lf 630578721601978376) (lf 3178789) (lf 3178789))) (node (node (lf 10537353356) (lf 9150422815860589019164) (lf 10537353356) (lf 10537353356)) (node (lf 5033746499) (lf 1117018059967332406) (lf 5033746499) (lf 5033746499)) (node (lf 130307497435301) (lf 1103492968507588616) (lf 130307497435301) (lf 130307497435301)) (node (lf 116557292929048) (lf 1071931485487693832) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 873787397950718084) (lf 15033491552) (lf 909834881834975252) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 8043735273822407524396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502125765) (lf 9150620994035402981440) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129789796400) (lf 1130525562596212762) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 385035) (lf 98963160465432) (lf 882795693897973796) (lf 385035)) (node (lf 16040452263) (lf 900818888634728500) (lf 16040452263) (lf 16040452263)) (node (lf 7584096329) (lf 9150593979034708475980) (lf 7584096329) (lf 7584096329)) (node (lf 3162371) (lf 1103512762401538096) (lf 3162371) (lf 3162371))) (node (node (lf 86871553228934) (lf 125351439925272) (lf 891820485338775620) (lf 86871553228934)) (node (lf 136352328261812) (lf 105560230330422) (lf 136352328261812) (lf 136352328261812)) (node (lf 1126020317460381850) (lf 1035947768177016922) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178821) (lf 675614717875765256) (lf 3178821) (lf 3178821))) (node (node (lf 14966595743) (lf 8043735265026314502172) (lf 14966595743) (lf 14966595743)) (node (lf 55531042086981) (lf 109963645616186) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 1130491476795719692) (lf 131407143526567) (lf 131407143526567)) (node (lf 85770967531548) (lf 7231799293808627335180) (lf 85770967531548) (lf 85770967531548)))) (node (node (node (lf 13221601413) (lf 123152416636939) (lf 891813891356016662) (lf 13221601413)) (node (lf 12416508041) (lf 9150566939844758159404) (lf 12416508041) (lf 12416508041)) (node (lf 99739700883462732043010058) (lf 9150539933640156676168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007267) (lf 134700912672800) (lf 2007267) (lf 2007267))) (node (node (lf 927837191354318982) (lf 102261695397912) (lf 855775195645329446) (lf 927837191354318982)) (node (lf 16174686383) (lf 954862084163272756) (lf 16174686383) (lf 16174686383)) (node (lf 48933972369429) (lf 136353669906516) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195149) (lf 1130514569895690302) (lf 3195149) (lf 3195149))) (node (node (lf 50031738724379) (lf 9150359765465805717532) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356211759) (lf 112157300195382) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 8855473108646722584676) (lf 1843297) (lf 1843297)) (node (lf 3244369) (lf 828753600028393480) (lf 3244369) (lf 3244369))) (node (node (lf 87045020344130017658339344) (lf 1008892085552283676) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125908377215173) (lf 981886980462428218) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129454243913) (lf 134700240912404) (lf 62129454243913) (lf 62129454243913)) (node (lf 1026919677798285323) (lf 855785093665898508) (lf 1026919677798285323) (lf 1026919677798285323)))) (node (node (node (lf 9740205138888510980100) (lf 810733698323546136) (lf 828753601236353050) (lf 9740205138888510980100)) (node (lf 12483674274) (lf 12080037940) (lf 12483674274) (lf 12483674274)) (node (lf 130305886871749) (lf 8486529204579442917448) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007253) (lf 1103512761596231716) (lf 2007253) (lf 2007253))) (node (node (lf 11879456905) (lf 1117002666804314136) (lf 882809992917844030) (lf 11879456905)) (node (lf 3557187603) (lf 8412724202890844700724) (lf 3557187603) (lf 3557187603)) (node (lf 66526426865737) (lf 1117009263874359380) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162391) (lf 1130534361642156102) (lf 3162391) (lf 3162391))) (node (node (lf 981886983952629915) (lf 918820090991263772) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738356162593) (lf 16107044918) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778806307) (lf 1103469878763061256) (lf 6778806307) (lf 6778806307)) (node (lf 3228009) (lf 8191210127429340741640) (lf 3228009) (lf 3228009))) (node (node (lf 1008911880453062800) (lf 810742498040643628) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12027736546106405347334) (lf 7822338327135587500096) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16175177901) (lf 138001997414420) (lf 16175177901) (lf 16175177901)) (node (lf 12483354682) (lf 999876090070286348) (lf 12483354682) (lf 12483354682))))) (node (node (node (node (lf 548899) (lf 1008922871206674439) (lf 91266444738580) (lf 548899)) (node (lf 12148056227) (lf 8265006130714777223212) (lf 12148056227) (lf 12148056227)) (node (lf 48933166964745) (lf 8486484164185122619456) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192058031) (lf 137998776467478) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112710479093893) (lf 94565113888792) (lf 855771897110446112) (lf 112710479093893)) (node (lf 7449485359) (lf 8265006135112823734324) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 126457528238156) (lf 14966972619) (lf 14966972619)) (node (lf 1121531563521802424) (lf 1103486374122078256) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 46732801155093) (lf 15435874328) (lf 8191237178713918963774) (lf 46732801155093)) (node (lf 134152768102564) (lf 1026922976333217846) (lf 134152768102564) (lf 134152768102564)) (node (lf 52232909840411) (lf 16107044970) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 792708304429285384) (lf 3211559) (lf 3211559))) (node (node (lf 2214846487) (lf 8265006121918684200988) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 131948912394294) (lf 15235326147) (lf 15235326147)) (node (lf 9003074083391570215076) (lf 1103503963624030216) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 119852807421963) (lf 738667307118788620) (lf 119852807421963) (lf 119852807421963)))) (node (node (node (lf 2483101701) (lf 15435874315) (lf 1071978764487606292) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 8855392013067104190508) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118760746303684) (lf 7822338331533634011208) (lf 118760746303684) (lf 118760746303684)) (node (lf 132507124990128) (lf 1103473178908606496) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 647215) (lf 105557411676184) (lf 999889284209819684) (lf 647215)) (node (lf 62126769446959) (lf 112162266251316) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716473472877395984) (lf 9150611993433217990732) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 3252619) (lf 134703463465030) (lf 3252619) (lf 3252619))) (node (node (lf 13745439023113) (lf 1117019159478976536) (lf 1071964470836527172) (lf 13745439023113)) (node (lf 34088820293658) (lf 1008916274136809526) (lf 34088820293658) (lf 34088820293658)) (node (lf 6510338127) (lf 9150666044325327929434) (lf 6510338127) (lf 6510338127)) (node (lf 3342661) (lf 7305604282303086018568) (lf 3342661) (lf 3342661))) (node (node (lf 12819095703) (lf 8855392004271011168284) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 9150503897146556252218) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 1103478675124649996) (lf 131407143297191) (lf 131407143297191)) (node (lf 954857684640038923) (lf 7305604284502109274124) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 73735) (lf 1117015861950873696) (lf 101165136936982) (lf 73735)) (node (lf 12416589961) (lf 8486529189186280128556) (lf 12416589961) (lf 12416589961)) (node (lf 120410282221763) (lf 126457259802696) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023651) (lf 1103478676735262756) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 12885426200) (lf 891803992664358950) (lf 3288473613)) (node (lf 16174686381) (lf 123157382692916) (lf 16174686381) (lf 16174686381)) (node (lf 48384216547348) (lf 8855419056655101018196) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326221) (lf 1130534361105285182) (lf 3326221) (lf 3326221))) (node (node (lf 85232590957989897477251082) (lf 7527082315773431414812) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576148527) (lf 981901273039798326) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510288929) (lf 9150666049822886068324) (lf 6510288929) (lf 6510288929)) (node (lf 3178841) (lf 792708308187611144) (lf 3178841) (lf 3178841))) (node (node (lf 106113677910173) (lf 1026906484061798428) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111747289221) (lf 1026922976736215098) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500738633) (lf 137999446966292) (lf 66527500738633) (lf 66527500738633)) (node (lf 105557411676171) (lf 101164465848332) (lf 105557411676171) (lf 105557411676171)))) (node (node (node (lf 13490069641) (lf 918820090991050776) (lf 999883786651680794) (lf 13490069641)) (node (lf 3221594124) (lf 1035926877187260468) (lf 3221594124) (lf 3221594124)) (node (lf 129756131049668) (lf 1035937872572366920) (lf 129756131049668) (lf 129756131049668)) (node (lf 8121147495) (lf 134702523793446) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 1026932871938015256) (lf 104465953521726) (lf 1543675923)) (node (lf 12550840499) (lf 9150593965840568942644) (lf 12550840499) (lf 12550840499)) (node (lf 53332287234073) (lf 126458467762266) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293463) (lf 1103503968992739416) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236565) (lf 1026906483658768412) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 1035947767908483126) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 1103473177297993736) (lf 15504023779) (lf 15504023779)) (node (lf 3309935) (lf 7969876220142187741192) (lf 3309935) (lf 3309935))) (node (node (lf 441380253823434787) (lf 918828887084285996) (lf 441380253823434787) (lf 441380253823434787)) (node (lf 127007486189767) (lf 8412634137495366893632) (lf 127007486189767) (lf 127007486189767)) (node (lf 1080994217999302828) (lf 16442523668) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 900825483422728203) (lf 972859988789870612) (lf 900825483422728203) (lf 900825483422728203))))) (node (node (node (node (lf 1335429) (lf 1026937272333533268) (lf 108863999754260) (lf 1335429)) (node (lf 12148121765) (lf 109962706092076) (lf 12148121765) (lf 12148121765)) (node (lf 4899512329) (lf 8486511185782886891584) (lf 4899512329) (lf 4899512329)) (node (lf 131957436039342) (lf 1130494776270176282) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 918820095555379332) (lf 864790088797028376) (lf 8781541979780278698016) (lf 918820095555379332)) (node (lf 1450159) (lf 9150449850652492824628) (lf 1450159) (lf 1450159)) (node (lf 16040845519) (lf 8265123241897275113548) (lf 16040845519) (lf 16040845519)) (node (lf 2056429) (lf 1130512369932877872) (lf 2056429) (lf 2056429))) (node (node (lf 83418980732527781374738436) (lf 1008926169741606936) (lf 7969885257028256448574) (lf 83418980732527781374738436)) (node (lf 65425170161687) (lf 1116994970222805046) (lf 65425170161687) (lf 65425170161687)) (node (lf 51683154018330) (lf 8486511200076538052698) (lf 51683154018330) (lf 51683154018330)) (node (lf 3326247) (lf 972852292208459784) (lf 3326247) (lf 3326247))) (node (node (lf 4228112411) (lf 9150449837458353291292) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 7822284280641524072506) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 1103512759717183496) (lf 61029942616103) (lf 61029942616103)) (node (lf 810733703893778460) (lf 855760899175251980) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 4630618117) (lf 16107044875) (lf 7231844335302459260950) (lf 4630618117)) (node (lf 15503515811) (lf 126455380754476) (lf 15503515811) (lf 15503515811)) (node (lf 118760746287240) (lf 8855355999663247949896) (lf 118760746287240) (lf 118760746287240)) (node (lf 974931) (lf 138001058627616) (lf 974931) (lf 974931))) (node (node (lf 1433745) (lf 119852807667736) (lf 891813892429758502) (lf 1433745)) (node (lf 11215908654132681342992) (lf 918833287144243252) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107586627) (lf 1117004865827848268) (lf 6107586627) (lf 6107586627)) (node (lf 3350935) (lf 134704671424600) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346057) (lf 6641602571436743295004) (lf 8781623065464292442182) (lf 48929945346057)) (node (lf 105015911276699) (lf 1080973869248479286) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195727) (lf 9150612004428334268512) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260743) (lf 7010483398720960593928) (lf 3260743) (lf 3260743))) (node (node (lf 1318945) (lf 125354795368476) (lf 1318945) (lf 1318945)) (node (lf 117111478853827) (lf 8855392020763685584954) (lf 117111478853827) (lf 117111478853827)) (node (lf 1071983720075411622) (lf 1103489670241091596) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 1116987273641295883) (lf 7231844329804901122060) (lf 1116987273641295883) (lf 1116987273641295883)))) (node (node (node (lf 1122439) (lf 1080989262411497483) (lf 7453367393773962166294) (lf 1122439)) (node (lf 101166882275464) (lf 1080958476085968940) (lf 101166882275464) (lf 101166882275464)) (node (lf 119860459299010) (lf 8265123239698251857992) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056403) (lf 1130507971080994852) (lf 2056403) (lf 2056403))) (node (node (lf 139273) (lf 1080969471201902616) (lf 7305766433879904206896) (lf 139273)) (node (lf 16174817457) (lf 131953475846196) (lf 16174817457) (lf 16174817457)) (node (lf 1098997070630109380) (lf 8855446078252865290324) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3260687) (lf 134703328591940) (lf 3260687) (lf 3260687))) (node (node (lf 120407194837147) (lf 8264952078723155656732) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691405471) (lf 116555346772022) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709958062240) (lf 1117024657037197418) (lf 123709958062240) (lf 123709958062240)) (node (lf 3342681) (lf 909828288926007304) (lf 3342681) (lf 3342681))) (node (node (lf 123705863938193) (lf 8855473069064303984668) (lf 123705863938193) (lf 123705863938193)) (node (lf 7822338331541218279556) (lf 8855473085556978401338) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282196226605860028488) (lf 134701985955860) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 1105974) (lf 7453367388276404027404) (lf 1105974) (lf 1105974)))) (node (node (node (lf 614411) (lf 1035913683047514136) (lf 7305658338692754096160) (lf 614411)) (node (lf 11879686285) (lf 7084387492795500675124) (lf 11879686285) (lf 11879686285)) (node (lf 1695823) (lf 1117002666804592712) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 1130511269750145062) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570224147) (lf 1117004865827602456) (lf 107764488405060) (lf 5570224147)) (node (lf 12550824083) (lf 9150611980239078457396) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449987383320) (lf 125359358771296) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3244315) (lf 134706147213416) (lf 3244315) (lf 3244315))) (node (node (lf 17594132414484) (lf 1116978477548355612) (lf 17594132414484) (lf 17594132414484)) (node (lf 106115624272048) (lf 1026943867054456886) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007331) (lf 134702523547656) (lf 15504007331) (lf 15504007331)) (node (lf 9059893259) (lf 7969885227341442498568) (lf 9059893259) (lf 9059893259))) (node (node (lf 15235063971) (lf 1008900880973873196) (lf 15235063971) (lf 15235063971)) (node (lf 1035937878814244998) (lf 8412670166292385923136) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129856929839) (lf 1130488178931875862) (lf 62129856929839) (lf 62129856929839)) (node (lf 954873081225707592) (lf 84669374873620) (lf 954873081225707592) (lf 954873081225707592)))))))
set_option maxRecDepth 524288 in
private def p38724 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4afe1b682c4a57b1de438c52bb826e049295cc0dd01ae358a95bc709256b1de436252a580b64a92959c13b039d4ac674291a31d05496602c80b924b204aa957c0e501714aae1758306a46f09c48fd49df93be49fc34e869b246e4aac709523793be49dc92492430d3a1a6c91b92ab85524aaa956c0cb06d54aae1b592a381964906230802d04dd48de34e8e85055209ac137926704e200a4723921501c2065c716836b00fa06ec92084931de1394607080dd1ae1356661586011859277e8fd923704e24aac9519243091a01fc93b92490d3e1a7434d865d0caa0aa4137926700524854956924101c2386c31a85bd1ca218a42cf8d3113be3564223809b19754ab60cb819d1c354aae9519243091a01fc93f92770d3a0aa4135826f24ce09c40148e03242a03846ff819524814aa6314859f1ab14a9e5cb860117214a9601a806aa547490c924927724fe381c02c848d00fe0a5c34e82a904d609bc1388029242a387c0ce92671c7203848fa86291d19499e34e9266a5433a142d48ee2a53f1df436751f5a3ea0b0294ece830b3a3a32775c5a90b3e3baa94dc69b1c3e38b42d491a31c514a66026809ca4af495c38c529783c20e1a94ac49b24d14a4e36c877b0d994a4606b827305814a3e023809ca51b1a742fe8bdc93bf1a7434d8d3117be053c4ef4739808e063a358c0330d7a01bc11b86c1002e1ac439c83eca49b12342488ee28d7f1d0c05c86bf0dc51af638a871d0d621af4360874124994a2e36e80b88d6f02e436c86dd0d621adc360873d249b493403752898ef21cf2943c1b724094a16140826aa5071c743b38740a503016c02e8e82a4ff06dc93ec061026549de8f39277035a49ee0718e3aa4f30e3c1f85277a48649b49248e750536016c34e91e70192064c0d98e2100fa02e436e86b70e323ab42cf9275846e49ce0f8826ea3cf1a748f35271805209ba937d23d1c7549b634d848d092249ae75191a31d3d49a634d854ca4cf06b41b55265a3463b9a931c06b000a0492929c0e5090e494a928d2510171498604282bf24bf1b3c3be8722a4ab495405c525d8ef21bca616cc310c1230b292dc69f0c69496637992578ef21b7292ac6df231e0492929c0b90c56494637082c3249f1af4394524d80120fb2925c77b0ddd4926156921ea437016490d524780b200dc06d813b248b01ac8f8c0b923e21b02380c7750e01487e34e921ea4871a7476482ad243f080413752098d3a487a764c69d1d92064c8f3c2a906d53b267648eb10d3a48241b14ec99d2247ec138869d055209bc01492151c6601f48f3924101c2394c90e8ec8a3cf1a74154826f004a479c23f91ed019e06ec77e52418526016c34e91f706da0d8a906d20d0e2948fe0ce8124a47b061c911523b8ef61c5291cc77d0df948de34f869d051e0aa491ac1fb04dd48be34d91a308e23bbc770838b080e48bc77e9233892e1532918c77b0e7148be241805d034202e436e86b70e7a0faa916c15501721bf4915c77d0db548a60d6869d05460dec1b352278e0a0742912d1f10e09488e34e869b02dd48861b582a3070d487e1bb8362a43b1a740d6837906cd486e07e921981721b7490bc6b70de6049a90ac1b323b5484e11a86f50eea1c6a908c12500d6483e377920d8ef61b02905c7070dcf1df4373520986ee3b228fdc69d23f5481e066854ca40b1a741b552038d7a1c72900c56b0bc547fe38e80b90d7a1b828fec69d06c547e634e869b23f147ee154826aa3f304040b951f7857e47d605c91f38e4247c63bd86d8a3df1a6c07282bf0e421ac436c80b90902120c8f551ed8d36123c24591eb9dde468c77a51e98d3a030c062836aa3cf1a748f2c0bd23c702fc1b551e18cea1aaa8efc67b0d55477611391a0a3b71a7434d8172a3b3126c2a651d78cea1a2a8eac49b0ab90d9632e86550b790d8e1b280c906c5474e33783c909bd1a56335832d0d29474633585070d25473e0e28558a39b0e9423e51cb8cea1ab28e4c66b0d29471e33e86aca38b072c1b951c3838e0dca8e0c109020e19a28dfc66b0d2546f60f0856485c71a741a282fd04d10b4617182d1019d46ee04881df031946e610291b7855609a28dac65d0c9e1a8a8d9c2a904cd46c61538268a35f17c41ea8476a35b0ed400c872f0ef61aba8d5c67d06a20c828d4c34503f6469e1548268a34b126c8bf516d873245b28d1c495073211828d0c671064e0c4265ed1a12346171c2e98cbca34733042e48cbaa34332dc65a85cd1961467e8ca84111efd4676160919b8e2a1dec3905199817a03042a251978182032c0f35195884e103c7c1519380ca0fea8c8c05f01da01e28c7c7750de94636063802e83ff07f40ff8668a317019424a83faa313125c230518780ca1a4c3408402a30b03b40d581e4a30718cc31d82a52303127c067517f835e15128bec481096945ee07681ab03cd45e6076805f086a01e20f7c0bb018607aa0f4c1ef017a07a234cc5090d3145de3358698a2eb03c417251738e7245c63bd874aa2df0a94310516d892a11622a3cd910a2e36622a1c5470196150a8b5c22d043a00ba8b4c67922cf13e43465165888e146a8b1c2ab04d545862fa86a2a2bf111c290515d821205b28adcd0509d633328acc6790d19455e26184c5005d45563468641060d454e17883490669454610082a70485453e25584af195d) (ReplayFast.packedGroup 6 0x1bdc93153338352032406d80d3262e36ba912c12905321fb40c980cb0192015c91287750dbe1c6c11a823b001e166c05c86232663124c8f65225a662489292bd25704754cc63f681a9036a14d42b08b66a44b1c2c37a81290fda06a406580c90d364ca43538b27244a0b7c30f8e5282531fb40d981a90326015c96f8e4301b604ec03586c10ef61bbc09453298d361a741a68b129c8b391c8d18e44a64f1bd40c98057027604a2912c19300ae1a6c34e813b024a073c07a93288fdb4c9c3f64dd1817248940ea47ed835206cc8fc80570d3a380c70780db053237441c1932506de39b41ac87ec9cdb47e40d48e030366383c1b781b51c2a4cac0c980c901721b643bd8721058a18947364dd1a3f206d470a932b0366383c14c81a91c06036c0c9805701924cbc05c86d90ef61b046e88035028201aa997c07b265b4c5c6d4532b8d36122c2478e1323463842993c1a90366015c18e92df1c86036c09d806b0d821dec3779326a65305d40b85327836606a4721813b0326015c6f480f7024d4c9674c831d1c154c8e92e86fea457006405c922b0d654c8634e92351cb14c7e152861ea63b0a94311530d83f64c3298dc061037204ba399c7790e654c663968742a62f1a7413f826aa62b4a4c05c53138db602e28b8c0b9096e45c436c52e181b6034c71c92e11b694c4607c80f71c3e47e4703530f878245aa986c69d04fa09b2971c13725c54c2e95b81cea6130d645c9530780ae034c042806d260b4ad4368530381fa0492980cd27088e32c297ec34d06e14bee14f826ea5eb1a7491b52f380ae036c0cb81cf024a4bbe92e8708a5c7050470152998eaa4a1e39686d6a4a703ac1439298a46f0804153826e910322044578acf022a2592440c8810226045c4da48819216046c440521f8ece1aea736d1f9019606d430f8e150d4e38625ebc01d008e06440b84a59897a13cc26b4a1b8dc202e2505ce2523f2383a467c13506111f9617583088e471a6c34e8e6d119e286c3f291f914163a6470780590e46390c070819717ae032406581b51da609bc90f802d1cfa11841498ecf00fe122c8fa86250c3e29625ebca0b0e46390c74c869b0d3a05cc0b7802917ae06425eec69f25952f5e8fc8e0f032e038402c869b0d3a4b9c137809b019a0a44155845d1dae3b3c03f848d14bf18ac8fa472394163a6434d869d035205cc0b7923d005205d46de8de900f6035c01d80850d9e1df4391826f05220aac1608a598c563b5a505c69b0cba195434f869d0fe2282c5d5837f07060cb40d4817302de48f401481e1051e09bc1238223019a0aac2de85490c6a296434d835916f22e645c18b8b17224a9c29a85c92299296634d869d179e2f8c5ea8bd717ba14d42e48efa8fe30db434e87f08fcb286c34e8e250fca0db43f8ca5925f51f964678a1b1c4a1fc47108e6d054e0aac70f8e3300b6297c14a835906b61f949294bab8d3a2eaa52fce331c421a7c34e86370c562f823f8ca1b1c4a233c90f8e1f246e1fc4943838294171a7452f8a0a8fe348dc1b687f0a50f1a6c0d581af03b637fc717831d16f214d45c147f1919e388450d8e25052a39b43f891a10e2a1dec39080e5057d1fc63f88a1b06b238923f8ca1b1c4a1a743f88b1b063a37fc938812ca46f286c712869d25fa286c52c8e24a343016c618c69d185749cc11a4bab94b22eaa50dc8cf24ee4b3c71048cf9cda233c93b8e6d119e1a741b183771c45233e4678a1b14b20b4c52fc359140529661ac834d165d286e91b82b31daa0dc432e864d04a21a7c2c98a590496195450d8c2505ae0b2461885c7234230aa52cc2d3065a0b7c52f8a590ba6298291bc8cf246e0b4c9438a02a46f233c91b8b2f250f0d647595237919e0d3475948cf8d3a282c16b82d305922eac46792f50d3a2f84326865d0caa1a7c12582510b262c6c5eb83511daa171c5ee91a18b7a170424e861e919f1a741b381b3119d39b673692771cda48dc97188cf9c4648a470d92db0d3a095c94392ef119d39b691b92e30c9a198432e869f0d3a39b47128e2304a238742c98bd7041a2a248d092fc9cdb1a747368b1b26024bcc5d553018d3a1fc434d8bcf0d3e0e0416682df05ba06a45f0816f247a033c0f08bd50a6a3b0c24b847b095a2ed2736c2b30c9a197434f869d04a2164c58d8bd725fe2eac196832705be2f8c5448e6d17c14bfe1a88370a46f4be491b52fd97564bee1a88b1aa5f309c497352f596364bce1a88eb2a46f388497192371c4a1a74138869b25e602fc06480cd25ea38741398dab04da0aac00f8e33013a1a9c717854924b62f8415d8bab25ef07841c152f58d3a09c497552f38d3a4bc6138826aa5df37fc09d8d6ca5db3b3c2468ed6a5cf1a7497352eb83f609b2974c1b306d54b9e136826b005203248ed52e583e209b2971c33906b22db2736c20d0ba639b2970c1a9247947e60d891f8a5bf00d46f452dd824a1bd43ba86df25b3121405c5277a5b61a740d992d924ee0d9a96dc2b10546277a93bc1b30d3a49dc166836aa4ef06cc93b82b124094b660d9869d0566277c96bc2b106d54b561788359066d4b4e25e86488a8f151c6b652d18b82188a967c2b30d3e277c1589205259b032c965c63b0c3d4ac6247848b25614b26073928ea58f01840db812ca58b186c311862508fe4942961c2b313bd4b061bc80ed03c9)) (q (ReplayFast.packedGroup 6 0x47da72ec29301960324311861f0b36189411b919b058938fe06480730fda180c065926723fa38fc149829b1c76394c8fd82d90c3d38fe06580c900ae1a7471f83771c76037472e8e530c46187c2cd8625058a1c943bc871924e939762fc89de8fdb01cc09480c90fda4bcc72e8e2524ce386a979c1af0376390a72ec0c9024201cc3f68ba306da180c065869d23fa482497982930536397499252f3a68603f403e81930196032406180570d36037c24280b90db21b6c36e877b0efa1de436086b30dfa1d1c38c82370b36188c76b85a91d9a468c767851702aa05d4979838900124c0e1fe840500dd4bce05e80570032113c018803308c6027c6de52178b3e3b52904d34301fa064c02b92091ba608d2904c0cb01921a74149829b1d32397676b826b05ae187a6e9c71d0ece1bdc0954ba39da6499c72647ed8fda180a593ce2f035e386a3f6c31d069a1a74588460380e604a406580c90d361a7470f8e3924ce06bc73e8e890c061bbc28b92411d091bd61a88b108ddf0d44994460380e638e40d78e89256203249338e7d0252387c03e81930196015c34d869d0c063a4430f862504de09ac016827108c23a1428b86c505b239d406e829524a11b1634d869d164e0d645d1460380e638e40d78e890192499c0dec6a71cf901ce03981bd0c061b149048e788d8b06f406580c90d3e4b2c4ef46038276036c02b86030e121de436286f300d604ec0c98057000a049a301c7ed037604ec06d819300ae07540e781751ba61bbc37a877b0eea1b0439086df0e3601ac0188003000e00cc30185551d51180e0c980cb017a032414982bf058a02e411b82710c4a180c04e861f1b99374e0c9813b0252015c72e812701ee374a72ec19301fa049a3f6c13b01b604a40c980572412388c07e930d1cba0fec360877b0dde049a1fdc057264d06f6039813b01b604a40c98057037a0fec99b87ed1c4a3a6407e930325e61bbc0ba81790ef64d046de86c100da494c01b8e5e8fdb064c0de83fb0276036c14c921087f706f409480730276387c07e921725e506f60df8121025206f403983fb1c3e39f43f6921782ee377273fd2b50e491fb673f8db50252387c039813b01b6064c064869d039e1fb438583570eea1c9c135931704e20afc73a4e7f8252387c03e80730276036c0c980c90d3a05e40e7870b0eea1b4c1358271006602123f6c0fd00fa4ccc0a943fb825204ec06d819300ae0c7471280fd07f605d490b81ce87f704a418e8e2500fa4d0c06d8121032602f402b934107f600c40198037007236f472f8ecb013a027c929827108e24c947678293090247da039c13b01b604840948193017a015c34e836d0fda0d8c73f831d1c4a01f499e934126860fec0188033006e00e46de8e5f1d96027c9298471264a3b3c149848123e201ca1fdc1291c4a03f403e81bf024206f409d80db0196030c02b869b00da1b043bd86af00320e2423085431d9e15941c6838f1d963b3421783faa687032434e9272a67b04a434e8363063a389407e813b01b6064c02b8175267a074490bd2170e114d0620280cb0186104c20f8ecd1d964cfe1c883faa67b06fc094869d06c604840de869b24c54cee06d933980ae01ca999c69b0dfa1df438381d124c7153c2a14e7f86da1a743f6836306a239f23f6c13b01b604a40c980570fda39fc70f93030dde1dec36092631caa4c9e01b806aa4c7036c05e805700d600c40198db50502027273fc12903264cdc73f8e2124c64c3470e52638276036c09481930196032402b81f32422498c14d87671c661c749934e7f83264cdc73f813b01b6015c98186ef0ef61b049998db9006601aa99bc13b01b60a4c908533380ae04ec0c993030dea1dd438d86ef0ef61b0406d80cb01924844035829b000e00dc970932784724c462cd8622a5c34c3473847ed8fda06fc094818d1cff015c09d81931cfe4c0c377877b0d8204ec06d81930192015c908806b052600dc98b93209cff04ec06d8129032603249088293262e38823f6c1bf025206340ba813b01b6064c06580570d36387c03e80fd26061bbc37a86f30ef61dd43bc86c10dbe1bfc0a981550fda3a148d1845d08e23a0c73f8413007201b23f6c07d0326145c74481bb1cfa1fc41a5844b017104a606580c90d361a740d981a902521fb499992f525c239f471c932f25ce09bc1388029005a05c423081751d0a01fc988836f1cea4c9c98b87751b6a1b4c042531182764bcc9888ddca66704a40da933325ea3a2299ac5b70c454cce3f68129035206cc0c980cb0192015c34d869d25ea4b8473e8e3902764ac499792e704de09c4014802d02e211840ba8e8500fe4ccc3be86cf010a36d498b8e7506de0a548fb53338db61c1c05c834f039d4cbe01a8ddca5c7015c01c842500d94ac634d92b0a44b0dbc1624e6d8d3e18ea3f6c12923f24bd470347d78aaa12da094c1a9036a06cc8fc81930192015c3f681291c06383c70a80db05324cac3eb932f01721b743bc871918611f5e8fc81b30252383c14c81a91c06036c3f680570706382c1b787d71cd904a60d48067244a04a406d8e511c7504a63f681a923f2064c094829924224b8c09d8dd698630324618521180ae498c3b3871d046a004c0039210a44b1fb40d481b50326032402b869d02520a6499992251c9a04ec93187670e3a30aa931c0570d92) (q (ReplayFast.packedGroup 6 0x479a2d1d2f513ba3a2476e8efd091a01f40cf8057053a02e428c91e91d520c6618c86291df50c6614e80b90dba1de438c869d23ea09c413681f10c0608d42d385a3063147a636d877d0d661b643bd86cd13ba01f402b869d053e4c5c135826f1b9209c40f880331d974d340428445029b053400c4eb99d9a0d9c1bb8eb893bb4bd476e922f1dae47a499881a100fa1a6c4ee80cd05220aa414f846123fa39f474c83930b5203749798eca93bb3b749178ed723d201cc34e80df13ba1fb414b829b06ce39d41bb8e7893bb1a6c34e826f005a117c231826b04e219548d1865d0b8a4cc40d0807d00ae02e436c877b0d9a1d2c9a69333013614d425a85fd0c024a340a789dc9daf490c76b522fa45e033414880df1dba1a6c8f491a308c20e4c99881a100fa015c05c86d90ef61b0435391a180ae3bbc8d08ee0a45f037c97a8edd068e1fb48f49331034201f402b80b90db21dec36686a7245d4d360198088a66736d46e1841325b716a418f522f80fa01cc34d869d04d609bc138802d03f6117c7388463245e00dc0448dcca3d33b7428b933323d24b6c76753418b4e168c32453338a2e3b7477a80730d3a1a9c99951e98a2e45ce3538ef49dbb1a6c8f493412346126422e84611dce118c1c483931dba00e4206807d00ae037c241917305220ac4769819f23f545ce24180df0c3e188c312859b096645cc9a5534581ba122435b534185564d049a253498902015c1c79348a697015c9a4c41307d94d1630f80730d3e1a74135826f004a033c16d863aa68347a47789341268a3b4a9a3c3771d854d160399204a68347a424e8ee70826120406f807d033e4cf602b869d25ea09bc74481fb053247cc7344db981ba034c6dc532d8e9612ca979c40d063d47a615580730d361a7c99e932d267a187c979851700e61a7476783671cda47a4168533da5e6145c039869d09324cca996c45d08c2009c0678393265a11f2979c517034201f4981869d090a4bd4137926703e24bca999c36b1d9d4cb60758bdca6570094062826ea65303ac31d53038d3a0aac137802d0d36126423052f380ae3b8c742849d01be121414c86232563166c301526780ae1a7497a82ab01be09bc2098e8503f60a6473291f3817200dc8f952658dc602e2926c6a71de1482670a85171c2547fe77e851723d51ad63bc86b4a3d71a6c8f551fd8d363b3476991a30a2e3b3a8fdc0b923e71b643bd86c100dd47be09b8126a3db015c09d812680e74bd403951a1807210340374e178aaa45c26e9d2b50e9d1ade20c831f80ae1ada18dc6bf07dd06f618f831b0c9104a69268eef09123bd2090c6d9017101ce03981ab1c2e38e406d81291c3e01f46e9819300ae048474492b101721b643bd874b019603240de861f0c4a3a342aa842b096d385e6e980cb019206f4311859b00e606ac090812900ae385c7178e4d00fa036c8d080cb0192188c34d865d0caa17048d184811de146860c980c90d3a391693986029c2f374c06580c9037a188c2cd8073035604a40c980570d361a7470b8e1b01b61214137802d03e21184301807f1c59385e6e980cb019206f4311859b00e606ac0c980570d3601f470b934301be180c245848f1c89385e03e8dd3019603240de86230b36064c02b869d01b649cc70b4e5d81720dbc8f982c49c2f12143014dd3819603240de861f00e606dc34e8dd305320a4c9338e989ba7032c06481bd0c3e01cc0db869d1cfa0a549338e74837b01cc0db81bd0fdb1fb414d829d1cf91fb674882991dad06f606f81210252064c06480570d3a06f47488e331dfa47b403e80b90db21dec360870f04de09ac0f881fb04e239c401b860300de08442e58f00837b037c09081bd0fda3a22615d2651de11fb60948e2f00fa064c06580c90186015c34d869d04de00b40f881fb08c239a47788037091a180c05c859b0b521b64773877b0fd906f606f8073036e30ac0de93430926064c02b807d036e180c2d486a70b36032c06480c30d3a3b34137802d080530ae03981b702521a9c71247ed8d824c0a18cc3190c9101ce09080730252064c06480570d3a37fc7038e1500fa4d0c995826f005a1fb470c829b1856180c06e80d3265a382a615c0cb0186166c2d484031c211fb603981291bfe048470a80cb0d3a0324703826b26564d0c03e819300ae188c30f859b01be180c14982d71c15180e8ff8236824301cc0dc8e07268604a46ff807d0376383c14c81af1c06036c32a81930196032402b869b0cba048470c86230b3608dc2e0871d23461d9c70986e1090202e2090d343025237fc03e829901b6064c02b81210e3a1d9c37084870171048614c82370b3e385a039c0730c06048418e87ed01fa0c7414c80c900ae1a7461581931ba538fe34d848d092239125d1d2f123dd1fb614c812901922c9c8d0871d0ece1b8436481290326015c71880df090a10ac05c800300dd04860948e3f1c4a01cc72186032686048406492f317461fb402b92091d6647ec8fe8ed7264e4c9406e8e5ca64f032c064861f0d3a499e16b826aa3fb04a4712807d268604840c980c900ae0a6c24991fd264a485c11b871d0ece1b8405c80d3262e36f28fec29b00ae037405c86d90dba1dec3bc87210e320b1411b86250bf6166c6ac51fb8252389403e93430326032402b869d06fa4c9406e82931cba3b5c249919ba5e2) (ReplayFast.packedGroup 6 0x11fc241848709024d3c8f54eb9863601cc34d8eb90a993b2e14f80ce8e87015c20987429d73067c18d807d00ae126c24f84970fda02e436c877b0e963ae47418e8524ce3b2a75cc07d033e015c05c86db0efa1d1c36c877b0d9a125c24d80cd029a1a7475c841325963b8a75cc07d033e015c05c86db0efa1d1c36c877b0d82127c24d8497029a3ae477192872682113a75cc07d033e015c05c92db268d0c6e0a6807d00ae1a6c18d933d26ba4d6c7698e7d1d9a068403291a31d9e4d8c3f680b90db21b6c3bd877d0d821d1c75c8389002e4d0420292b0a6c701cc1529361a6c6187a9aec69b090a1204615535ba67a0c6c9b487ed26b64d7c34d91a300fa067c02b80b926ba4d84202806500fa067c02b8389002e4ac695883fca6bb4d7434d91a326c31b6c3be8747029a01f49b09346a6d301cc90382a526cf187c0329362a6cb015c05c86d90ef61b0403780070c054d8e34e826b26b30b6c067533d8636053403e80570d36033423f933d1da63b340d091a3093a3b3c3f680b90db21b6c3bd877d0d9a1d1c75c80090d3a47a41358dbd04e2119c044533d88fe0c6c0a6807d00ae1a6c0cf93590fda02e436d877d0e8e4d6c8d19347267a4d863538ef1089e47a42338dc8a67b0c6c02b814d26b211fc03e819f0fda02e49ad935f267a101436e87790e32031c1c4801707fe166c11b535f9d121a9c748533da68e1a9c0cf847f019a01f499e535d8db21dec3609340a6b73b9c3538eeea6b3067c23f80cd00fa1a7424c849d1dc63a0c14c80b90db21b6c3bd877d0d9a1d1c965d287089e00248f4826b1b8609c4044528788ce47a46e1431b80fa015c1f4848308260c6c90387ed25963b4c0d09286a5970fa418d92070fda104c241807d00ae067c943c0b90dba1de439e8742a4cf119c6dad1e91b691d0e1f483eb07de0e241c785a325423bd218dc413090601f402b87431da639f40d092671dae1fb42d4831aa4cf120c0a6807d09323b3c1c792292692168476a52298e761df43a38eb9889e119c722d1e91b791d0e24183e900fa015c0cf87430fda128405c86dd0ef21cf436d877d0dfa1b643bd874b0d82067c06084130906053403e807300ae1a6c1f583ef0712002400a845f00da0554231817509624d1c2a781c50b52079c71c47438932067c0668413090601f402b869d1c8a02e414c9267071e47a413583eb1b6a09c43a18467250e4d32722c0570dba1de439e83eb0e1f067c03e838f24cd053606f814c863f0ac4965414d863e1a6c039814d0a99168e34d8460829b1c3c18f849b093e053476689df00e6033434e870f063e126c75c814da5ea0c7c24f869f029a18dc3878ed7092e126c23f80cd0cba195434e85c504d609c46d7815117be16a42d18e7497bf1a749468bde9b5f2ed403e80571c8a297c7514bb5852e0a6c73a414da5ea1c3c18f849f1dae125c24d80cd00e6197432a85c526b22ed45d991e90e1e36f40a69229032a36ba5d9c69f0102119c23d8bb2976b1a749508ecf04d64a341b382d917bd2ece34e8bb50c122eca9acc31f08fe01f40a8814f26b64d648f4814d8e1e0c7c24f8ed7092e11fc0a68db4a6b71c3c18f849f1dae125c23f8e85029b0a6c0a653598066119c04386cf0efa1d34765470f81be1c3a9abc0630542033a9aad1e91b99481e32e8655240d4d4620f84b0a66b0abc99a534f8cba19541528623252a17025f0c19f00fa2f829a0c057001201ba968c6a50c91498e15792caa40f0a949684ecb8d36104c93184b08e1f0c7c765870e93230dbc4c84ecb8d3601cc919470f863e01cc76e935125ea1c3a731c07324d11c3e9a7831f00e61a6c765870f23b23b8a387c31f033e01f473185190e1d398e039869b23b23a0a387c29d00ae02e4039869b240e01cc34d869d04d609bc13881f103f6476436e87790e321b643bd870f053a015c7318037041e08dc11a82e926813b2e14e807d033e015c05c86dd0ef21c64039869d07d2391474292a1046e08ec0f8831d04de384c06281329c8b01f402b80b900e61a6c1c78e45240e1b6c3be86b300fa015c34e826f03e207ec72a8037003203e46ee4e4580ae01cc34d869d0b5215340668e449b6307c4301414d80fa015c05c831f00e61a7414f930d23d209ac137827103e2053494a8ee30db61df435986d90ef61b3403e80571cc6370c01b8eca829b01f402b80b90db61df435986d90ef61b346d8803726a63a146da838f02994d4e02b89dc9b631b6c3be86b30db21dec366807d00ae39946d8838f006605360a68084a69f0c7c76e8073269e4d4694a8128a69f4bd41a387ed033e01f403980570d3602e436c877b0d824a148ec8eeea50b104c03980570d361a740378033006e15346e68e71019a4a129a3c6dd0ef21c6497a8e91068e1fb403980570d3a4b8414f81f304de08d40128029063a04b470c5333863a4842998c48309023b8a98bc295053239d2979c69f24eb0aac965524380ae1a7474182ab24e93b7634d80731db948be34d8edd893e15325f0c0fd063a49624eec5a90c05168e34f869d0c5618dc3048be0863f3b744ee8efd0d36168c8d18ee7092201f497a8e89053616a406f85a71da6067c917869b23460c7c773522f8d36468c2098ee68b47037c2d151e9853e4c5a2d1c9dd1de2168c7698edd13ba277c039869d05464d1c1b345a780e6)))) (q (q (ReplayFast.packedGroup 6 0x3d46dc83e9025247ac973827123dd484632a83e90cba171403f8ef5254220da8f7c3e90caa19742e28057248647dc8fa85a9251a0d2491451eb9d464c94705807f24b13b8634e80cd04dd3b761f486550cba1714094814d0d3e38cc7168e1f0b523b7431b835b86b62f7a76ec5a900fe053471080dd0d6e38c235fc6b10d7e4bca6f7ce111dba37ba6f8ce851c2637c476ec31d026e4842764c14d00e61a6c2a68e149b7301cc06d80dd24de36e2731ce0723de377235fc6b100e61a6c34e80cd1dba053424f8e1501be127423f80c1019a01cc02b8e211c5a38bc714829500fe398c35f84130172118c23284670b361b647138dab0c361dec02780a10c4a1d2c13884b70fae4b142a78e1b06da07b2358c6b1053e4682358d2f51d921ac403991eb029a01cc34e8e2900ca0a7c13582d5019d3b2635880730d36153476486b1029a01cc34d926b08c200ac8ed8ee0a4871a6c34e807302e603d48fc814d1c2a3864748831d24b2036c0699242a4d73b240a68e150fda1ac4039926b23d70a7c8f5526b81be0fa4094814d1c66387c71685a90d7d47ae34d869d24d51ac697a86b08e7b1a9c39e46b1829a1ac48f58e151d921fb494251eb819a01cc94a91eaa50b0334039869b0d3a3b749424dfd80ae38646fe92491d214a1606f847f019a053402b869b0d3a38a48d18e2d261a47a4135807f1c3a36ac13880b9006e119c94980888d633b24358926d8d3a033434d80731db9492618e92baa487394c91e8dcc8d634bd40a68e33053a104c06f847f1c3e16a43585205892e4812358c14d00ae47a43588daaa40b0534770ce330d4e38ba764c14d00e61a6c34e82a501be3b24712922302e6008c924814d141637a409b92df00ae11fc24c849d1d9e3b341c792049d933b8476482a52486187a764c2a51dc2187c7648073240e019416886c4a48701cc17093569dc33b8424e82a523d53b8697a8499054a3b8415280730d361a7476e814d093e385423f80df1c3e0a6435f85a11c613b2606f82a5029a01cc34d869d1d9238949118173004649240a68a0b1bd204dc96f872300ae11fc24c849d1d9e490c766526ba44605cc0119249a492033a931c13700d53b2697a8ec8a49303ac0788190a4871134902c41300da0fac8f9d2310d8146860a680730d361a7476e8e249d930a940398ec926ce481a764c0df054a053424c849f093a46848f58ee11c2a0a6423f82a51d9147ae0a680730d361a7476e8e28a3430534039869b0d3a3b7470f4ee1829a01cc34d869d1c5a3b7693881729d93053439184471cc538560d181a71c2a47e47174e6380fe104c02b86bf0172166c36c861b0ef6189499646bf80ae01fc35f9348829b037c0a64dafa4721cea615c5c117992f462a68ed28d8b1bbc362474786de1b1239ec69b18551bf69368eb0894311fc979431f84da09c48fa414d829a120c243848126ba3b748f5431b8d3649aa0a6c31b0942277c97a8ec900e61a6c94384a10fda1cf418d869f0c6e053403e80570d3a0c7c76b8e7d0c561c3c2cd91f50c0609c4972431f89421fb403e805701721b643bd87210e7a0c6c34f8637029a1a6c34e831f0c562f441a682c4863f12843f6807d00ae02e436c877b0d82053418f831b0d3e18dc39e8daf00ca3b248f586fd00de101420f933f1dc11bf603e805701721b6c3be87470dfa05340188009000a00cc22781551cc63734231817504e20292764d2f50e7a0c6c34f84a10c6e0c7c0a68daf0936495c250873d0fda033403e80570d3a3b2476b862b25e247d2764c0cd0d3a09ac1388e6380fa015c0a686ef23ed36be32e86551dde1714387473d8636128418f8e991d3e3ac46d78e630e7936be18d849b0e7b1a9c75444a180e61a7496b92f506361a7c31d831f09421cf43a1c2ab0c3d1cf60a6807d00ae033424f849d24ae3a0c766829901721b6436e877b0ef21c8438c92430b36186c31286ef0589128618d8e9f093a4bca18fc31b029a1a6c32e86550d3e0fa418f86370942492476485c50e1e2ed473a85a90bfa34ba250d2f506361a7c18f863709420fa40a6807d00ae197432a87ed0b8a1cf405c819f1dae1c3c74c473d8dba1de439e87428e1f18ac5da431f89420c6c34f831f063612846d780730d364a1c3874daf8d3e498a387c31b1b5e1c3c98b82931cf91c3e250807d00ae02e498182ab26221c3a6d7c31b1d324c0c15592da89434bd41f4831b029a197432a869f23e618dc2e284a1033e3b5c5da862b240a3a625dac69b1a66182469844a1863647cc25087ed176a3b22250c69f0636033434e91f304d609bc0fd828f04e200b41f4807d00ae02e436c877b0d821d2c97791a1094236bc94251a188260fa434d845f08c611c4259862b23414bbe73a93211d6207cc9a951f3819a01cc34e849f23e60dac92b51f3819a01cc34e836b23e5481603980cd240947ce24c80cd08260c6c03e80570d3a09bc0fd92db1cfa3a6472f829323e54b6e18d807d00ae1a7c98b80b90e1e4b2e2cd92b18c76186a943c54d24ad499e97781d486374bd418d5257833e0684769470f8dba1de439e934926961c3c7675229a4ae02e218dc31b00e60a8c9024eb985b209aa18dc31b1d7211fc7314eb99d7239f418d80730d3615340a6807d0936127c24b8ecd1dae3b3c2d4838f24524d22771c77d0e8d3ae618d80731d72) (q (ReplayFast.packedGroup 6 0x25e61b791f68fdb1a6c34e8e3b1d52145c2b0855518260d345e546f381ca4b62377c6df01711a4e24092ae86cb120405c80e524f50c6e1b785170aaa304a094c69d063603240c981291c4a38b470f807f00b60a641b28e33261a47a4135848d1c3a36ac138803d08ce389c06a86a7164d0d9670f829900b638b403f81930196032434e86230b3612048f4826f1b5607c4349412982520d92349c0d90c0504a609480731b22095c75e41298d3a0c6c064826f005a09ac1388979035e47a40c6930d0caa1bcc3f6812900fa064c06580c30c9a197434f8d7508f618cc2de859307fa10cc34989831d860d64377831d176636d24c1c69f0c6637347808467197925e637987ed025247a41f4865d0caa16f45d846f3863606e40d587ed1bfe095c1c086f28fdb4c9c18d473d80b60c7491446ef8d3a380c6d4817908ce260a35ac69b0d3a2c6c5898447161904a6094836580e62602094c6550636032c903865d0b8a032434e81291d0a3bd495083650196481c77a81b9249904a618d80cb240e1fb432a865d0b8a04a4940807d0326032434e86ef0e7a06bc5e8930d23d209ac137818d04e207c44bc8dc31d06381c71c8db51caa0e3c07e8179007a035400c86b50109370e18e8e111c0636a42d480d50c0525e64bc929d1dd625e634d869d16322ddc0a7897897a3195432e85c50d361a747488e191dde0c7478085a116322ddc0a791e9031a25e239ec6ef0636032c90380c90d3a39a413546ef8636032c90381ab037237fc12b83810dde1b121b2ce13063a2c645c8834d0bfa2cb475c8b9286370c6c0398bd086370c6c34f873d1dae370c1f4929506ca47f43198ed50c4e2ed26e1c73d1c8a4c3472f803d1cfa016c18d92ed1dae3b3c03e869d053e09bc0f88ecd071e16a47028e0f01fa0064359877d0e7649e239ec31b23d2370c1f492951c0a0d945d8873d1de92ec634f863308f62ec47318ec31bfa0c745da86271d193b0e7708609254d398e748831d0d364d548ff8467168d35d60398da1091a35e402d8d749b870c6c3f691e9025238146e18e851c26371406c8be09b871a7c8f4847b261a0a7c34e826b04e209bc03e819f1cc6195432e85c5250207c47618dc31dce095c73c4ee7863a36a41ac8bb29b8747a47708dc31dce36d2770c69b1dc22dda6e1c5a91b863b9e2338609169d3b865c8844716993b0e03e8e1926aa4b8477780fd1d8539a67708dfd1cd13b8632a865d0b8a1a6c7708e911d063a2474685170b3a2dda770c69b16ca1a7428b85191dfa3bac5c88b190bc23b7619992d09cc704a494080731aea3642702c69d053e398c1374dff80e636846e4c6a71b310c6e34e829f04de47a434f847b063638947168e1f1b56398c2338dff063a2d1218dcdc9093a127c34f91e908f61a6c18d8ecf1c8a3b4c23385171921372634e829f04de00949b0431b80fa381414f869d04de47a49988e6306363a147098dc505320c7407e80d924b10c6e18d928100fa47a434e829f04de07c41358271261a2ec407e8dc90a2e39a616986c49b933b9c7348dc91d870e3c01e846701b2022400c86b58d6a1b425d8c69f08f61a6c34e92091b52119c5d88359168d398e0148025025935d60398d791aea358c14c803d08ce0364713d315011138167138e251c0a3852713d2571c0b4a5418d4dfd8a2e482418e8e88930337f46c2496b92d60d444c04dfd84ae3aca6f8c2cd019d37be16780ce9bbb45cc7784dbd8b82186a6dcc07301c635c25e8cd6d04ae388a379c0730d8a151c12b8ebd0ddf145c76146eb8a2e1b12358c0cd06d5169e3ba86ea8637127c90340738b4e01ca0a6c2a306d501ce0a680730d361a7418d8e2502e600ac3588ecf08c203348d046b186361ac497a8e7c8d6301fc0a6831b141638940398de9026e488c0ba86b11b724b7c95286c30efa1b3c37781971c8648f46de8467010d1bbe358831b1d3205345058e250d3601cc6f481371b724a94360877b0db20a4c03f8057017211fc2458bd086374bd418d46bf8c5612ca18fcea90d4e3ac218dc69b063e0534039831b2466385218dc6b1262e1a6c18f91a30882053435f831b1c523a0c06e91f91bdd1afe358831f0d3601cc34e86bf02e600ac93684608d7f4c5c9818441029a015c7198e211c3e4a6c24880dd240a168c1c98e27081a4d9435e800f046d0c7e97a8e630d7e1ac40a680730d361fb418f91f90dde068c70a91d91c211bbe35886bf1cc61fb418f8db923f237c435f87ed0d62398c18f848125ce01fc34d869d00e605cc07a8db923f2015c05c86d90dba1dec3bc86c10de637f476e86ef265e381c9318ddc8ddf01fc02b80b90dba1de438c86d90ef61c843668271029a1c8c16091f70bf61bbc301823b088e001c0f9831d011238141408da89dbb015c7058de1249239d218fc14d00e638cc7108e2d1c52387c03f848d063e4a5470a431f81ba053439180570d3a02e436c86dd0ef61de439087191dba37fc18e9229046a17ec0f8831e9dbb037434e8edd005209b4138862b05813b760398065025d398e97a8e629d930dbc0e74e638d7e1ac43f68edd1cc649b47644e638d621afc3f68edd0d361a74039817300523b842a686bf0fda1ac476e91f91b721a6c34e807302e603d41f4812900ae484405c86dd0ef21bcc73186bf0d621fb476e91f924221a6c34e807302e6) (ReplayFast.packedGroup 6 0x35c46b5829903320c740fa8da1053e09bc01491db036a37220fac07f00b61a741528db9090202e436e87790e3207d4939823c83eb0a94039859b0c4612746ce85a11b1904b60d5812c837b06ac0674129a5ea04a20a8c49d266904a634f812902a238947168e21262e01fc0fa81bd0902039428c86371c4638cc70f805b00e635b432e865504aa38742de8e3103e6167c1ad8602837b07d40a88e2d00fe04a47128e2f037a1a9c71941bd9c5e12147128e151c3e016c98b8e2100e635b434f80e50de61b643bd874b037a388c12a8e1d0c7638c40f9862d0c060d9418cc59b0192186a0dece251c2a388402d8e2f0de61b643bd872101ca0db40de82c483eb054470f805b1c5a01fc0948e25262e3884391869d0706386c0cc836f01c207d418c8e33091a02e436c877b0e4247dc91282710bf636c413643199c4a387c391831908961d1a18cc07f063e03840cc805b1cb907d609481511c4a0e0c70f93171c42386c0708e2d00fe066402d8e2f090a02e436c877b0e960dbc7178e1b01c238b4391869b0ac21554609844722fa06f63168e3082a304a434f807d037a3b3c73e8e9903ea0c6476b92ed0d4a06bc31b80e502a21b8475941519dae39f432e8655252a1714766870f0b5205445ef46e180e6361412a8e5f03e60a4c02d92170c051a963528319863214660d7922e863707cc07284810526016c301859b06650c6673e807d24ae3b4c2458eb31d3201cc6c282551cbe07cc149805b0d3e0394301859b05564ac20fac1bd02523b3c721831925da3b5c74c80e1032a39f4149805b00fa197432a869f0c6a16f476a831b0b3e4aa428c8603245217840fa867d0c911a96769851706373b5c74c865d0caa1a7c31a85bd1daa18a45da43199d663a6472180e11cfa0a4c02d80731b0a1a7418c849f04aa397c0f9831b0c4a49a406486230b3608dc38a877b0e424bc416043338556188a18dc49f0d360c6a18fc49f0d36189418dc61f0192153218cce43032a01f474c80e100b60a4c769848b01721b7c3ba87650a2e155429e41bd80fa04a4039819f262e0c6c0de831f035e0c646c88e851d463bd402d848701ca18ac05c86d90ef61c843a5833306cb03b402f81e503da1ce42a786a486674afc751431982520c6c0de831f035e0c643708333091a1a7c31b9317033e01f4039869d06ca1bac6bc80e500be03b431581e503da1ce42a78079080a12dc3aa872d0dc61a4c1a687f28dd704a418d81bd063e1a7c31b8319035e1b8419983650cba19542de92951dd61fc21b2c65d0caa16f41b2433386663a5235ac34d0d691b8698b819f00fa3ac4748805b0902039405c86d90ef61d2c07280731b4203b402f81e503da3c0439c854f0c5a1a9603c8405096d0c660d79317033e01f41b6837f06320ccc31580e5058a1ca43b386e117461a4a199c69f0c6e01cc326865d0caa35f473a82551cb216f42c98ead0b3e189c5ef8d4f176a0ccc352858309431464324431986da1a6c0d780731b423ac474880ed04aa12040728319164e3734138928f03c21bf42a4431f86363774250831b02521bac18f86a71d12197432a869f0c6a16f477d86290b3e30b43f8c34d17bd1bae3758efc89430c6c6ee812906fe06f418d84a11306128418f865d0caa1a7c31a85bd0d4e3bec314859f26122f7a250c0730c9a1a6c32e86550d3e36847488efd04aa145c31a85bd0b263c043f8831d1c3206ac25047f196ee2dec2e38b74894301cc6d0805f02650c6673880d704e62c9a0dec31b02524c5c0cf807d0d3a0e0c25080c9037a3a147518ef51c8e016c1b780e11756182c2fe92f124a106f625080c902520e0c18d869f0d3a0c640dc826b037a38e47298e03063a297c3f8834d0c6a17f458e41bd84e21b1428c9317033e01f4584836f01c22eac2258b270bc22c6c70381bd14bd2c9e7488b1b80b647da584c69d1cea3ac49928a5f0fe20d342fe8e6d1639297e36285190d3a2c245d5431982520c6c18c831e894304a418d9317033e01f434d84a11d0a3a8c723836f01c245cc778854d08fe2c6a4eec55503a51286094838306364c5c0cf807d0d36128418c89dd1c72394c2a6805b1c7e1a74066826b04e2039452f4b098bc23b7458449dda62e1a6c1b789dd164e15325d1d29525012c9e748865d0caa1a7c24d86370b8a0d924eec0e106de067c03e869b13ba12342a68b1b80b61a74066919a93bb0dbc0cf807d0d36153437ec05b0d3a03345d1431982520c6c37e831926bd260e3538e888dfb394c3538e4c86330e0c34d836f0dfa0c6460c85fd24b6306a18cc0e10d4e1464246805b033e01f418c46fd9dfa145c3a344a1a62e067c03e869b1cea1bf475886a71d5212842a647ed80b608da250c05b1c761a74066849b04de3a7c0f880e313b90d963158c2c863704a434f869d055609ac137802503f60a3c18d80e906ca1a7c09482ab25990d96067849d0cba195434f863b1b790c6e34e82ab04d609c40949317033e01f418d8e851d46391c02d836f01c212848fb431b82520aac18d80cb17b90c6e34f82ab0d3a09ac13781fb051e07c40128271262e067c03e807309420c6c24f80cf01ce260c6be431b87064c5c0cf807d0d361fb44c180e7019e12742b0928106ca38e418d8e8886cb01f40cf931706ca1b743bc87190d3e4b2c11b498380e635e46b88e5100b6))) (q (ReplayFast.packedGroup 6 0x4a609490f29c471b04710c48502413876019841f08d601b470dd305010d386616992c8837b01840de4e1581920792709c5ed0d4538460d681e49c1f0d7c0674e0d837637a2705c5570961381e1c583ea9c0b04bc01591929c0707440438dffa53e1c1a349c03302f21a4a6fec7ed002e0fb26f4c2b12301378624d84009bbb4ce46e984b09baf4adc0e84dcd8722372624d91929b870bac19a4dbd88d6021a6dcc5a11fd536d62f8847a9b63155c0e84dab8a5e15326d4c3912325368601683e09b3b00241f54d998cd61a8a6cac2930b3e18a48ce87ec9b2304849134d8d82424cb26c4c2b10c413616269811e9b030e441b24d7d8ab646fa6bcc59b06c935d619881529ae307fc1174d6da56a01ba6b5c6710cd60cba6b3c38b07d9358e0ce80fd024d30c624e80ce985b0f2423b4be185620da25efc3cb0be246d42c84bdda56a4ce25ebd2b500d52f461c883e2872f0e5c1ca866897970684090474780d6483c3a34bb58d82492c0934bb3851a1a8a5d8c4bd0752135238dc71b231e04aa5d5c13b0e8d2e8e2028510964f4a0c1f64b1b80f64982584c07b1c4d180e02d860294bf016c9144a0b80fe4d1235ec05d0d79260e0cb92469303037c9a847d7890a1f5a3f9c29524491fc614c8be08efb122c93c477b80f64c1a3bcc66b230d1dde34e91a88eeb065c8f64773832e4cda3b8c4832695151e03d934c80e701cc2a3476f8852465234cc66b0d3101be02b806e80d7015c035407180ae01c2036c05700d9054e03e8152846b016c11a408980f60222046c07b0119055603e815482b301f40ac43ed80ba0fb2042c07b0109114603f845087d701741f543f180ba0fc21f7c05d07dd055e03e81568473016c11c423d80b608f211dc05b047504ae02c812a824f0164093412580b20492227c07f089d021e03d8086811701ec04547698ef21dba3adc7790eb51c4e3bc87128dd31de437441218ef60482357c77b0d5d1d163bd87448e5b1cb43b947678e5a1da23afc72d0ebd1d5639687548e6f1cb439b47658ece1dda3aec7670ee11cc63ba875c8e171dd438546b38efa1aca388c77d0e611aee3be871080331aec00c46b98d720062359c6b300311abe35780188d27036c02b86928e8f03f402c923e8c9b06543264729835a4b0238ec68123a1164e3368592862b19c418a424380c6090a1a2c69d0689138633784e08a571a6c295452d8d3614b2297c69b0a5d14a634d852887fb01941fe407980be01e2097c061025d164633685908b3319b42cc45958cda16522cbc66d0b2d139633784e489bf19bc26f44e38cde138a189c67106250c5e3388316862319c418846978cd61a5a298c69b0a610ffe03283fe8803019420047198d0246fa38ac39923151c3e02591788dfb018c8a846fb80e63682379c0731b311bae0398d948dc701cc6c846e180e6363236fc0731b111b760398d7c8db701cc6c246cf80e6367235ac5f10d451a960a381d08d274c2c035464d80fa03e40bb815282630184098451981ba4a92226c09f22c20272096c0610259112e14a80e106de0afa099c061035604ca224c5f508ed100e0d7855b03cd0d96032840286b706bc2a6431f8ab60c6e0d7854a83eb465c2a54129a1820c7482840b98ef61bea020c0411d7a02e40208eb281734bd4094814b23f2010439181f506fe02e40d4923d0d3e0d9423d85188173010475992f5025201040fa837f0d4a1a7422580b9019248d205cd1f902961c8c1ad86b500be193434d86610cba1a7c34e922302e600a40c8831301ce026c1178591079601e2020c1f5025247e403980411b223b3c7518e13049e095498b80591d0a399418e81f3046a1c743b386d5017206a491e92231b8a05d411bc07b01ae09cc01e8084817304a40fa804100e636441278e8504aa39940f98ecf262e47e47098059063a08d438a877b0e423a8c72380e106de4be415f40418d3e02e41278255008206a491e828f25cd01068fc831f00fe052c2258a0b1cfa390c74c8ed51cbe065c14980e103e601048ed80c9019606d476984850c06166c2cf86231dad01060f9829300fe052c39180f51bd2010418d8603046e112436d431b80fe167c2d08ed71d9a127418d444b870647e418f807f02961c8c98b86c50896113436786df0d2638e471a831d268630c438e87670d76375c07b86dc8dbf47e418f93170d9e1a6c34e817301ea1a4c71c8e351bae0c740f98041046a1b6e00c921f0e391a4e0d1931723f20c7c349831f1cea378472c932503e6484c37046cfa3f2380c70581990d2703841b792f923ed02e60398d851afa1a4c14a80b88d2701fc0d4922302ea48f48fc80731afa35ac95c8d631ace0a5402c81a300764be404286cf0efa1b6c34940b980fe47e40398d7d1ca235ac6b8805903460dbc6b380f7026a02e40da8d990916486205cc07323f235ac02c807f0d36488c0ba81cf0e161dd436f80b908fe122c2a68d988dc303dc09a812483eb01cc0fa824b049a360236ec041003107d6094869b0d3a07d40d4817300521b6634e92fa8a331464362436586ca3832352c0731b0107d603989810252052c8fc872303ea095c1c091e90d3e11ec352435b86b61b1235ac69b0d3a2f5a352c6c51d7a0d6e2238e0d06ca0d6a28cc44706b50d9618e8e7886b71ad4590431f80b2016c70341f5a3f201cc34e8d791b22) (q (ReplayFast.packedGroup 6 0x7cc9ae4ba38f362e8a7c3c027003617b42f583e09747017c2088413081e2e8c7c44f31818e009c7c34f13871e113a783c19d24353c167828f151e0605e47894f059e0a3c1c0bd8f309e0b05f40bb8f048b1b08342c65043818602ec0f690489f0f17b422d4f4780ca017c7ae84111ec91e6e7a387950f3604ec7c384e70ab220ba3cdc0c30f3602ec3ca81ed26ce031c06180610a96410a732c017000e39927a3c79b0f2a1fe441793731e8d443e032806100be3cbc2088f2a9ea7019402f8f4908223d0a3cdc32d1ea6472434093730f364db4031910f21894e162f58590a70700e403683b727031c44361504980c2017c8245375837e1562736ce6d010d3d4e19691c90d024dcc9b693751ea54de62f986a2a277045c26d4f87a6f24e049b9806500be3e1c209913aa7034df4400537f87f61b041198120a6f34de49bec06500be10f29bdce7f05814de63ca882f09ee20027a3c0c30176017c0e581ed1e8d4dde33d86010d514dd641a910f8b42443a9b9c0c70186152a9b8cf61027a3c9a824d02520923c64030805f26df04d4793504980c2409402f8f3ca04b409409d81411fe94096801813720791c6e38d823ca02b3d8c82a813720493d4e031806100be3d4c824813720294db60329104a6d70d448e3536982ca062a9b3c82f03961fe23c4c79f0f114d8e032806326c315dc2e0535f8d8e1cfc20983eb001201b29aec2930c051af635e87eca6b70e2c20483eaa6b307cc9abc29b0fd94d562588d6d9ada1d3a9a9c04701ce01e23a4c48108ca113c1da87330e914d4624e83fca69f032c06081eca69b030405f8622a69711c49a3c39308b114962928172a68b145c0ac534380b2069450d534181d2061c04e533f874219a299ec52722d94cde150827f266b08041345331820a04ba997c1e30ac14cb67418e70a64f19e45b747a5888214b23c7c4410bc51e2e3c5878f10fa045c4d8478f8226046c483478b9156258408a8aca8f131e243c7811b0f151e7e993879f022e1e92993c11502261f0a992c889010621c2991c8c50b92230a990c69d0d45474e28391d2a62f19141855315875a4c462b58586a61b18f4345530b835a48ba984d2ef0c86178a983c6750d11134632184d10b154c162bb8590a5f7172c97cc5690b0d4bce17d8314a5df14d428d52ed87820f4c01752e586a20dca971c04f01494b860198b08a5bf087c18b52db9c4a01ba96cc4f50d1919fe33f85710c914b5e2f6847aa5a30bc4966c35906693ebe23384651f5d1a4e0ca8692a5971a048e452c58bd61a8a960c2df0c754afe08b8308a577140c26f52b98ba64ac633c868aa55f0ba4915c1130611111617483088887110c222922aa55315ac2c452a789d63baa952c4470bd14a8608b84d69cd31224734529d8ce21a8a94dc5350a394a56019806d260a151a1a4c34906e54a4e25e84d6a51f4b8c9078124a51b013c05052878c12477a942c203040a19a2941c5a907dd4a0603f848b024149ee14c81a7251549e6075827f014149ce0d9834102d549be078926d835a033a935c46f0d4549a60789263835e033a930c49d0801496e14f827d03f6099a92bc04900f131e62eb85d318f131ce2e685d10b9231ca928c4bd0a3949362b5858aa493119c2328fa0a48f0aec1b84e599cb20faa921cfa7027e3e42731c4830826398c1f7523f8066119c043523d8b6e090a91ac19d01fa054a909c03d242548ce6e984b297af2f5c3684d8580863612917c2a9019d48a607b80fd1f25489e0838172a433016490c5225833a054c9918126a4470144017521f818202fc30f5217892216741f6521388ce09cc0449211a4be0b02906c62b058948260d88101025d468624a91a0a40f06cc1a082a906c148161a091b2a3ff03ac050453b8a76182c35451fd813606428fcc5690b1147be1698386a3db0cac18951eb865a45da8f4c5fd0d5547363318590a36b13048e951a985520da28d0c39907f90f9e2f5863a87bb0f7401083e6a33b1974351519b85d20c1a8cac4c109c1462e26084e286730d3419c5187813646160b2818ea3070b7c31a4ecd8cea3b328c0c227062d45e6078855d035e460a8b9c2e906a20c8a8a8c219005d43ce273855ca0a317f42f34f0183c20e0277ec1650a553bee2bd802e8a3f14d428f4ef580fa01fc7464ef18cea1a32777c2df070d3bae26b8ee78c7e1a32770c57b0af200ba76ed1cd09a93b56260852885970b2c9ac4ed38ac23b3e0ef81d9019d3b36273868c9d87046c0c14ebd844e0c4275cc3cf09bd3ac6175833a9d5b07ec1344ea980fe3a42751c327062d3a7e339868c9d330b4c1bf4e95838e0602748c56b0bd13a3625e85209d130aa41a092e89d0b016c3a0928924064a2c00787ec891b01fc24681209d0703a40674e7d872210bc8c94e75809e027a738c45d08c20e4c23e4e6da53e1cea734c38f083239961f68e63a3e601ba723c49b0352391c29281df0a89397e92586cc9cbb00e406e842500dd39668f9806c9cab3fb42d48fe29ca7011c04f4e51820204b2726c1b1020205aa723c52522b9184e313859d0c2537fe0428dff03a107fe33481ff005e15e41174e4583460c740924e4381b200fc23580889c7f192c3514e3b835a07b271cce19230938d601b806e9c6314542a24e2f8b5a16cc3344e278cde1a8a1cec39d073619a2712d20d0fd9) (ReplayFast.packedGroup 6 0x18e47e1c49f0ff70aac06747b580fe01ec7ed8fcd1f860e0c1b787fb0f693ef686f880d08c6028400f8047009a09a414f825a9f671f249e3880d2792118c24b845b08ba00b401083a10732149c7d94fb78ae217a27d9c07d00f6437c1368269017e0aa415580a1068a3ef47db8fb30cb64f362d485c5106d1ef640693c908c6159e3de85f700fe01ec13c846d0bd2081c1d285670b294f2e24d8e7ca79317cc2f7885f9d52217a41fc5ef107d1eee43385ef0f754f1e9e1883a8ff708343fd53c18a061572408c1e10ac1203e0b2912e901b01fc40685eb0be2203c8288810901b4f0440685ed10be216c9e1c07f20a14f069e393c30bea4f029e3c07b278b083413c53c39d521eea9e0cea9101d4ece3408694a74b141c26f8659237d4e8e33285c0a74304ec9c6539f81ba1af29ced20f00d94e5e17b83449ccb1264155861c8d7b399435e53918ba617346a65357875e49328d8c5d50b9e17646a8519f88262e8a8b8c6010bfa31da89cd139233d44f613e87768edf44e43b78f88a273104c89e4c7b8b8e17542e98c7a98e731d46398c6e8a4b04242924de980be039c6f44e5381ce394a897c4c10a5544763348397221f15fc01750e7871a119422750df840246c2022c045083a16141db50d7892e149c2a4507582024b1a30dc1f90485186630c80cd0c353f9e14a80e51f9718b48b84f87809e02727bfc81509d620ba7bec2e90c91201e2d493568807201c201910e9e171b4438982108807104c2014807a7223c2c40393b69eab061c04f4f53897a13527a3c52b08c1201e9c88807026a1e52787c03b2781201e40384030822104c20293991e8e017c7a993a31eaa14647874f559e8e1014201841108264e6402f802700360f8478793a30176006c9bc80a0900f100c7aa8f7d0822104c02f8f8508ce201a7bec081018a009423d85f504d13d4e2098f529eab10147aa8027018e168c9cc86a29eab031c013846f08b53d46293816c9e6f065c07092189e6301ec03f8fca9e1704dc3ca4e23863a1f7a3c1c1970eff03dc093444d834a049a201c40300ca4e5c226939f080512968ca83de889b4e4420184a50899146623a86a2894b1e0c25281370efe3c2c1bc938b0ab610ac09b806500c6015486b90e722820a4c06f8519034a388a785c4a500ca018c21590d721ce448c14980df2739129603280610949214615d83748f0721443c193a490a30df4202806510a22e8e20f912e90a3031405d802700363e1c17285f50be60f823c1c40500ca4e649d04781884a3b62226c403089a0194215909c894b10ac831444d8f02100c21584a52722036c01a844d0f051e062a787808f0701940309062894b100c03280610856418c201842b00ca018c86b939102ea100c21584a502fa01947f38403272202ec00d809d04fe065c01180c302d610ac0a080db00ca21447858ba30f06120489c4f0b8176006c04f809d0bea019402f86e108e24e843514ba380fe0d04999911c90a301940118293053249cc86f4783832e050406d803500aa4912252c17700ca41d2226c1972765100e032805f27223d742018f43094a153c02f806500c23cac0cb80f7026a049c92e87091b161b8405d801b01c607440ba817d089a3c2a252c05f00ca018479593911eba100c7a1819701ee04d4093925d0e12038c3c081d102ea05f42528f0a8f0315545d144a581c6017c03280611e56065c07b8135024e1bdc927918f00c63d4405d8055003602743c0827f095e12947aa878305261bba3c0c0bb00360274138806300ca017c7a8827f1eaa0a4c07082c0894705f406a80868807019402f93c51efe018479580f70f024e2c02f806500c23cac1bc8f6b0346018c7a8837d1eaa0a4c18e840301ca128c92c87f100f63cdc0c38f0a8947017c0328d8b0dc2128c24084a51efa214479886a28f03017c03280611e5603dc9e28f7f080610140f0855b1f024f0c3c08843276e4f1c7aa8f830bae17442ec8833106a20f412885771f0e164a9e3c05f00ca018479581a5090a018c7a880c501860a4c0729259063a0da47b5440380c6019402f8f5100c23cac06180bb080607947c0837d06f206947aa8f6b0526039418e84850f0249629e2c05f00ca018479581390f294f0e02f80651b161b842028505276e4e5435153c182fa380a9dfd1bf277b196427053bb8cc6138a9dcd1cd09c54ede032805f276e3dcc20e8f82a76f017c20384111ef54ed629980c70186017c01380230d36168c8ed807310551dce18e8772a76704ec6eb806aa76309cc04453af8bd64c129c8d39100be104c2088f20a723019402f9390a75b07cc11a53ab8c024ea61a891de9e8f4ea42098f46a753017c03293971eb94e9e06e829302424864360800500d54e96032805f0dc21a8a9d1c0c7018a009c2d1921d00814e8620f8ed8a73f019489e539d83464cca9cdc5ef0d454e66013801b0cde19b41f153978856441a897c42b225d4e56013801b07c617c41ef53938c820c2289ec429085644f29c8cf1d085640ca9c7c5770b2507360e68602a71b0a6499945c38b86195c2df538b81864e2605d81eca6cf00441f8506ba6ce41ac0bd8fc0a6cf05f40bb8fb697474d9c2158429174610143cd80650a2244f29c3c6750d514d9e3cd936709ea210a9b3c0651746017c7bf840526cd4db62fa809b08f94d9e3cd8510a437))))) (q (q (q (ReplayFast.packedGroup 6 0x261c0f54bbf89d22a925ddc1cb10dd29ee1558634930f007c00e826f019205aa4c2c0bf017a09bc014816a83d71a6c0f589798cda1a8a3d4c1c718691e8627484eb18b907ae22a81eb08fa015422b869b08c60e940a584410d461ea43d08bbf12a70b5c31d47a187c61014726827112a60a7c1378025019e06a43cf87a10076045c08d81110ef60234368925d130a39224a9d22507c610147268271051e18ec0fd874304de03140648291054e00bc07a8953023a045c08d89790ef60234368925d130a079c7244985886a365c2268d6892f336ec6e38db71b4e439c6d949539bea379c6d18dfb1bbe373c24280d9034e18ac02c8d8c8f531a8c1388953053e0a3c3d48207159649345674953a44a393413780250402033c0c981a90f421e7c01d897902fa254c4a883590aaa3b424bcce4b1c82380471b80d9090a016414c8b088f53110431d874314f501560f5845508ae1a6c13881690682099435180551dee00bc23e805105aa0a3a3d0cdf50aaa37523cfcdc70aaa36b202ac06500c6018402f80550cd6118c23e9399080a1f1c3d489790f3e1e8408d88271efe3bc23d0c06300c2017c3bd87a11b0635dc18e8d6892f337d46f38ddb1aca121406c81a705324b823d4cdbb1ac2368c6e08dc71b4e36cc0d3813701be123c07b8299243107ae22a8457010209fc2388099012626140a5869b088209c4351866d0f523bdc8c081eb1d622eea0f5c14b0f523fac0f5811b1d62261a0f5d225247a032414882ab054e07ac6fd8ddb1bea379c6ef8dd50926016c0d380e512f148f6912826f019e08040c981a91bb637546fa8de71bbe016c14c80e3090a25e27f5d2251fd546065778e9115e53bde1318167019d1ea63e587a91d8620624c2c27f0502020477b91810b3211044c2920c977f2ef44c6ceb120a22efa4c2d225029611044c2923d0c7626347588e95173d392672485510aae392a91ec9b51d2a300a912c2a924e606cc01180ce930b052c1c181bf030226125deceb1177948365658e91159d4606220816904ca00bc4118e910b32207a77bc2810b323bda53cca8925aa29e277bc08123023bda8fcc4d70c8e0c224c2ceb11309263675890511319262e758898aa303052c22091811d863ac44c58e91131146060a5844104c6059c06791811d863a443d551819d861eba7f5cfeb07053bde34d8ef6867717a4322856b06762a1a53dc6a30c6e19ac53d50e780b603940d3831d25b93bde13f91810d4618dc335844114f747e48739159260e29d42e98a7a9c9339242aa8ef6a3f313ac873518184fe49d28b1c4e909d62aca873cb0720a22c127f6c4eb09da22ca7f5c1a903cd3fa606f93549bff03546ff4b1b81ae2c6a787c0d51e1d3f8e06f935e8e930e343a44fdf87564bea7edc0e524193f3602d927a8d4b036c3524e6381be398a309c4910c253f1e01e93b09f7317f49844f5183424d12095c1a502553cc6248928298f3172463c4dbd81b236f272ac2a324dd38ce07e92249c5b17b431d4e1d81b238723ebc0e30fad1fce07087f28efb01743be477b80661dea714c48121cd38960da90d69c3f06d47a844a38076128a5f0c5c723f1217e157923c907f06ec5f0483b864e46022a3c0d30a8d203603e869b00fe38b48d18e2925ea387c9818e330cba19549e641718d361a740b8802b02de032c23081b300811eee061805f0d36031c9da854d0de514960da85248f6f1eec03d82790f6d1eee3db820d104116fe2f785ed0acf1eec7ef40ad809a08ba053d3c70f922034231883b014e159c2f9885e814f389403e807b00fe20fc7dc85bf1fd217bc86f8f31014e033413583411fb602b43538fec815b01fc03d8615093a3fac41b85a11fc5029e712883f0b7e029c03d8e2500fe20fc2f790df0bd601f47dc87c9017e09a413581fb06823f1c1708fcc814f01fc03d8fe900f601fc0538fe30bde1f240568fc703f636e613487b585560a7c31c40ad80ca01ec03f807d1f721ed47f686391d9606cc3538fda814f01ec03f85ef21be3cc42f587c9014e004405880ad015e0fa46dc8fc703f609a411782ab009239547868e850ee136e61f48f3100fe01ec6dc8f0d00be1ed472a85c3106d1ed62f585ef00fa01ec03f8fb90c62458c1558341019e06a43da4db9814e02c4057807f00f6104c6dc86bca7a7117422d84c1279f0e4c27153c984ae18e241fc7c9278e20fc86f883b101a118c9e780cd0556116c1cc93c8a79f437c406846304d200b422d8499092a4f2603f85c31f6e20da7dec5a90d7938963e493c71076203423193cf2792159c7de80eb10764f2405f90df04d209ac0fd8e248a43190c2904fbd90764f247de53d182ca14b29e7c7c9278e20ec4068463279e4f243dd53cf901a118c41f8fdf8142007c010845b1f67033413447bd80fa3ac23ddc0bf018209a4016845a8b7f4f1c3e4807b0b7e219c3dd85eb278a216a2dfcfb30f924f1c3de93c921be16fc05f826904d607ec1708e258bd601f403f807b1c4a3ee47e383411f9b1ed4076825a9c4b039c12d45bf8f924f1c9e490df1f661ef42f5800f015e01fc03d8fbd1e6216fc7e693cf03f608bc1348feb009201441558f0d1fbe3fb472e859f1c4916fe03e807b00fe3ee40da90df1e6218c414f8feb1fda09a42cf8025040a20dc765849b0b7d4f3e03d807f00fa3ee40da825b00be) (q (ReplayFast.packedGroup 6 0xebc4c6c08308d926164f78abf010606024bcc04d013d219e9da8eea90b7046c427c3090c8e1362412c5f90c65208630492008fa71c643e8c4e723f11f3e22d87b1893218ca3d6c207060d1e8e26481690a551e7e1a88b8e8f0f13ac77847238732125422d468999fa0b6e8ac8b6485b3456453841eb85b218ea02ac2db00aa2c0c544405585b607ac02a84410d121e1c39188211d2220923c3c68905b62b940f5468985b62ba40f542db9bf607ae16d805503d61104344807d150e1e7c3c3878513191e7e82887d28f0f01f475887a28f0b01f403d8ec285b70154344807d00f6110416d8e9110423b0c3d6468980fa01ec3e887b11d86209216dce910f9d07ae581869d1b32015422086890f0a07ac16d80c724f648f40498e708d131a746cc805508821a243c2c98510ce216c5e988688d1307ac16d80c704c6158493d81a926590b6e16d8afc83d72c0c4a9932b03d6110434441eb8d3a25e457e816908aa115c132869d00aa11043c2802f1dee026423e8051051e03c4351807b0f3e213c0f591808f0b1e147488786a547071c0e189249dbb455c2704d978cde4c823d7c7af133134ae06583689393144427049898ba6175463f43d787ae138a42ec1e50ac1201634d8e268677100c402405580aa0cec04d8989177a2f540b9818e8e47217439184411512026c4e44bd5805200ac13780cd08c11c8e391892314b224e454493e2977b03249514723977a1c8c5f18e4b18651c8e04d8d99031e052c3914bbda7ce2ef491b91a30882365c04d8d2b17aa4f949e38d4897ab12f476e8bd51a76350417585690cf6192276ec4bd01363b7427689189a572f3c6958eb090bb2b74544885ca7cf07848fe485d888221729f2cd990d0219742e253e189d633fa572c69d12f22b9404d8441139327246958520a7b30ba41854ae58d3a4f6457293e112f233929f0cced0ba61a2c33c8b5e95cb1a744bc8ae49247248c33a93df89e61a32572cae527b24f7c9f08a5927c72f4c49753e194b224e29efd3d91a522f4c6994d978136365a063c027018d4f76159837494b3045c52c53db9b32343a9ecc69d25c3366468c4ae995d24b829ebc647060d4ec658393b115ed4f5633e924186a21aaa572c69d12f22b92906c67509de1a32063c0c708c12b96220920d08822b9404d8e8d1a57052c0c74bc7874a4db2574c49908c20e4c9b64ae595d23a44572433b80aa2624220924106762f1c5448e9120a2339c4ec93d517b12f1e2208a8913933a448288d2a8677262419d89c913862f1c0a78eb0939301544c4833b179e272466a811b0fc949063198bbd89320aac92045218a4217a219dc05513120cec544c20504de0334230898b8742262a543c20504de29ee14f8a7a840b08145de433b888248345448e9106762a1c572814f12c12a265448ae912ca4f560a78e8ca65f2b1c9978acea79b13ac2778c68a76b13ac6814dbb86a22e624c4cb03131136de1e593049b4f06c4080816c96071a744bc498b872616424c4d32b12a611044c28988903f126430f468996061a246d38dbb20a23a449418d2a8d131a24676898b19dd1a266db93b5103e278434489d6903f046c9e384eb2526207c69453c7a50634d29dad2831a652c0e42e8b02a7633ee45764b03960a2bec5818af3159e1a2633a84eb0ba61a229ccd3930d1536b61e58daca6bf052c1a25355838e06129a2c5690b8e161a6cbc2d31b2d4cbe5688fb915914cae3359320a613142c8bb53038d0216ea97dc53519854bd62fe860916014b8616b8636a5bb13d46215283897a4bba5dfcbbf15ad49ee24c913985ae18e23b7d1390edd49d608d811710e548f634e85610d464c2c91e526f81ca363291ec6530689489624c863680ab37ec02a518785523b4a6fdc09b031e461c22a845702c6057c04d8dfb051e4cac16a8eca9bf707ec1108dfaa1cf03240f64feb8bfa4e1a7bfc1fb0b2d2176748885c80ab015457e4e4b869a370a6fdc26f018a00ba6fac5090ab9371e08d92a6977b07ec2c94afd8a56194453cc69b0d45262e5e98ce4931334646858bd31a2d261674890511a19219608d844490c7046c26b485d8bce17f457e405585b6015240fc5d3260d1eae1e5843885b729e416d869b0882052c22a8e4b130a48943a186a30cda207c74889890f56046c4c6481f93161eac08d8bbc8f5737d46f386a71bf50b6e53c845508ae1a6c22086a305b61d0c3d5826502d2371a16dc81f04ca05a422b856110ba02ec04982db005d21760b381e4903f1a6c3518a7908aa11049978ef71efe1d0c3d5c66d103e018c327864b00ca1714336885d0f562194431811b0c0237ea7bfc2d91c593b4630091de9c9726142b081a902d600a4011826f1d9629ea724c1a9019d29e6220869b0d463924336814b067629e2724c45508ae05a413287c71b8f3bdc01780930ac211f40788dc69c830f6423e42db85b611f46e3c051051d36ee74890511a7936de69d8d491a8e2f4e2e991d683d73a442f48cdb139619146db405583d61a6c02a897917a536de08d830897a711040a5918117a63ac45ea4bd39d223ac45e94db382360c323e0c4030f8136b611185989b4f3a448288ce690bb3a44828885c9b2f088c14749899d6226223d7c1c511b51eae3d58e910f5d1ffe20187fe903f208c748881e9b07175498a49878e86170a0f5c055130a) (ReplayFast.packedGroup 6 0x16fc69f85ed26560152182d187146901561828a1119ca01545678cef03fe28d410691a30cea0c1c32293f50b15015602a8d3f83fe117c69f898b8bd6262a69fc305142234fc51a93fb159d461e106919b16bd460634e8d2ca2a30cb416f82589fbf17ac3194bff97fe09a277dcfb7159928460ff85bf14223bea7bfc6390b86093421e4cd199a23bc427c89029df70c1466340558bde0152688c6771a21280e8ac820d14053ac62f686329a7f07fc51945bf8bd616fa696c5ed1b310c160ff83050bde17b422e845f019a00b41344ca9875e3d4a553cab915ce3f7c5534b7d8ad63df44ff4305a6560c12491c3af075a30f2182c1ff060a2df449184bd28062c142ae84e7254224ea491c9231a692df618281ff16f92ffe2bd8f7e96fb11045be92831a052df669a87871a412a661d784d4860b4cac54c830503fe15843d880c708c239c401080e926424d0404e8653230e0d1257fc05107c50c160ff85bf06092be67db8af095d319dc3464a4f8c12275e33d86a8899f0ea42748f52860b2a640ff844115d2133c1828e9113ad0c1625e8675149e15ac32083051de1293e9f08ef0899f11042678a4f13ae08348cd8b7c899f19d457c856b0c823bc426783058c92134c182924c95f31e1c68e4ae995d24a0c7488aee95d32b8c3c38aec95cb0da41714a9983fe0154519d27b08b927be08b8eea93db05ec23649d79a7e4a0c69649c3841a4aa243bc0e901392096325864f0b75179e32d86650b7516fe4c587b108c107fe2df81ff0bda17ac2f78dfb0bce209464589b5146a020c9e28ce4904b179c0ff85ef0bda37ec2df85eb14221f4e3e98b5a8bcf07fc2f785ed1bf616fc4f48ab512b2020c2f58acb159e17b455a8723088248042fc860908da2b341d283ab27d916fe0ff85ed0bde11046fd85bf138617b42f585ef1a16179c4f745bf88823a440ff85eb0bde17b46fd85bf13ae25dc3e9c2e90f160c222dfc82513ae1f4c0ff85ef0bda16fc053887692971d743a048778106046c2208ec302960614295819501c60e7c86f845b1f6e09dc13c847f24363e62412c7d313ae07fc2f785ed1bf620942f585ed13520834186811710ed20964eb87d303fe17b42f59401023611047db932d0cea32a2185c64706151f4e50881ff0bde17b46fd89d713da17ac4a5811b104a1f4c52d49ed888227b4508c4411d2127b62f585ef1f6e295a4ebc1ff0bde17b46fd87230bd611044eb89ed14223a4455e8961010628cc54c93b315fd2a6633e846d074a0ea49f98aaa94672a649ea85f921be170a508ce910bd63edc57c49ed83fe17ac2208e9114e9275e0ff85ef088217ac74889ec929b25344eb93e912f5179e08d923d0236111450141ff83fe179c57d89ac903b092c8e447b78bf218e20ffc7b70bce254c57287a303fe115c3ff87cd02ea18ec929915108f91f362cc859307b23bea3e1c67525b11ede2f3869d0f6e36642ae84e708824f6c7788eb119d11ede34e8d990882254c57285e70f6e1f0c22087cd0882207466549cf85be0dfa40ec81d041a480492685f9074a2ba431c481da1e62ffa3e6ca33146a460450847c38882254c57285e70f6e11543e18acf15961f3454847b7958a332c98e8a2d09ce05d43db881d19d20834954924d074a10844e78c4e903b19d4345881d25ba336c2eb8c46903b19d43458fb70c4a1014a02837306ea0d4c1aa82b3057218e42fc9201270e207466d85db0a6e1da494554058386071c482531da63a4f6e7788ceea63b3bc47488ce88b2f18cc98e863a812311540b2852b0cc6199c3bb83450b2e0aa42388269031a0244012930a83ff1a741e581ff0b2216640b292e18cca1dda2f3cb030bcd1eae2778c5283ff0f2c23e8591259219943d5806503fd45461ec9150939f11f4964843e83ff19b41e5847d0b2216643318657009a07fa3e6d3210ca2480429585f90f99179e2f3869d139e4b82574c47d0566020413d49cf8bce3bdc34e93da8bcf179c572845512a62ba4a0189cea1e70b7c71649cfa1e61e1c4e74ae98bce2b944a98ae928073b342ae4ae988aa11047488ae921e705942958667068a0aa4134802501224c2c0c5486785c218e2048c091031d179e57289530bce43cc08d886728065014106932b27b22e62a02c69d1b322982a01c69d1b323552a00c20d1b6543ce57285e7088243cc758811b088211145c78fb70fa62e22879cae50bce046c8798641861a0c24323864109b2161434550f395ca179c412c11b21e6371c67f45e795ba3bdc2f347cd82ce0b4431b45e78882209422a87cd15324c84328852b02ce0b4431a85f90bcd20967588a75104a4f526f7c2e11bdd4ffe27988aaa7fb071c0e188a8a7f72d7c9f48ce4a7f3133c18448678236219c879d0f31dd54fde28491bea7eb0e9434693f523ae108462553f58cea4fce34684e7086d4fc602680a4a303460490053ef85d246aa9f6caa30c72170c1268438a7d7139c38c53e9841a466a9f2d23d1de2134c92653e38cb61a5299fc39f267d4ed6103938ea65b32dc3e98cb099534614654523d841a0c32654c11b1b8e0c341068ca8a30b43cc34647cf93161f3a8c0c5f923053bde2208eb1904a48026fdc56723092bee0b293210ca214aa574c787139528a65148b4f041a4f62572c9530f62116c0168a8994f609a2543c08304f127be4f78afb157e))) (q (ReplayFast.packedGroup 6 0x39062f880971c8126164c28cec86430ba433c8320a85719942bd93f4a7130d1417e8852a2c7349425e8ce089b313646704c9b99362acc57b84e915a5326e64d916309ea2a8a64dcaa909de2b223d5cb5909de2cda3c6c4030f19132e01484cb19351e863d587a12866333a3d5ccc50f56341a102c20510a75114a184323843250c2063c0c708ed087642983d5078e0f6ca25832305ee0c4c18a8329043a1ddca15943102ba4e22191c85307aa0f3c34e944b28160c8ca2acad728aa2b7aa2bc4031001515625684af1541514e10293f4a897512ca28c2f7289f089c18a544b8646512c5708323289b50dc346544ba8862b82a1bc67914dd214ea0e8852a74b125c2a5538b8b8216ec120861e90a7214c44b93a505ee0c4c27183150652130c262822d22d602ec9c59436a74b214c9d2885306461a74a058ad715be12bc55254498a6a2b52a23c4ad156d51160628268a8872b5ca20c4f911494ec69fa818b031e007c0ee80a092cb2b8c55d915f15e5214e272851109c61314261866312ca214c1918595276245aca1fc05f00ca10e29d8cecd276150f6a118345287706b40c554398bb22ab29d8cb0515da2b0c22393b0a86f02840c85435a84e0d12a19c4f909ea2392a18d427005e50be0b093f4a85b244c27d8c52a85706440c5928d02c202ec01754298aa2155c84a5127a1261554893542785fa0bfc0175425a83e1a32a11c18b031e03a40f65421853e09a2a0fc67916cd46e68dc8668a58b19b4962432386465076260880f02ca506e29784972302152aa0cc5fd0cfa1aa2a0bc39308b550562239150993719b434e82fd0af619a2631c4471f71152612391c88647152419194151606326ca0b83cf095a12a4631541787aa324264dc53522a2111ca0883d5193550562a4832316060f3ca0a84ad095231f2a0ac3d519314d7e0e5893a987b15c430485e48a9315241918b0312ca33ec2568c908a934d7c19185491879504e28391ea987b2c0c29a91af187a45442238c9b282317f465cc6a90c7b18f42f24c3d9a2e14d49bb84af095a30f465f871d19714d7e191935f281f3bc427c8910a6bf14d48e5834709c6503c333935f0a39503e25d84e2a81717ac6cc4323864633ca9e7c65909ba46fa191d40f07aa340c9e78b0328160f5465683231a96111c7db93b31a85503e6818b0312ca3414a05d3e119252fd65fa93d516914fb63d68594a5c316449708598a79f2c0c9e783d5079e4fb49f08c3b0bb2475a9f6d23d18d54f862239050a79f3bc49dcc4e709c92c0e2f58b02a7274f545b953038b8216f4977c49d232548f677891cd884e475a429c5eb2771152642984971c4a15248c0c0c903760b8a6dbc5f11b6d45469778d538c8617a244bc8fb0cc6502a429c80f112d0c8e4298d2318422e14174867d06a20c8c9ea853b06e20c241b980f7119e183479b4d458be20f549824d398bfa178c31e86aa8acf063c0c5856708aa3a0a13cc20d04f202040c74d29841a466c5b64ceb8cda17c49904cb3840e1652658c207170715dc2ca4aa786ea29260df818a812337ec2f88090930b33544c28cea94531a7401782fd22392706139830c88bf0e4c22f49858a6a4dda4b2c4e30be247324a6c94d0ba61764638494d9aa6175c63e4929949634a49f48b7891f70f54457c5f10b21225e9f685f11b2d20769f48b988f6314d4356417fa7d22e0a02ad39327c201540bf881d149105fe02a84c10a56052c40787b10cde1a742208a491962276c6cc85eb02fe22bc4b28af3038a26120bfc94d1252130447d8d45154e225c0e2817e91f732cc47d8113145124a66558a51138224a2658d18114912a9e0898896949301543d89393098219bc99085ef101e110491e8cbf13c2351453049db8bde4c82410c6230c711ec602a89db0f622076282855c8f63207402a89db2542117422f8021073e0e4c26f8507005a12647ef87b10bde08bc06683a123464c0c121915108ba033422f839f019611041b482e3029632c44108af90a3e2a9a410c56b1a72208469f851f041a292269cc8211a0132c669c8fb70a3e349a44ac53519e9207602a89db09824f3c9c9872308b6126444a86810b86207431c489580aa13049c993cf08b612647ef87b10bde110444a49c181064f6a44ac4c1101e32c444a882115b5225640788951042270244ac89524020ba43048b6a912b15ac2609201061234fc3048113041a2252658cfb719622752a06c20d249934e67db8d38a8170f5427154098ae23542a03c535149d501629a936aa8074fa45c353fb8a6a341a9fad1a706894fce32d834493b7276c9c993e0a7db117c1c9839f09c54f8622f8393073e138c02a539380aa4a86337927b8bda4c828c3c0cb230d276e02a866f0882130440793210bde17b493d89db12d22b0c6a289f093b749ec02a84c10cde4c842f585ef101e4a844a7939313b54a8693d8055254219bc99085ef14894a8602a927b25421304295866f264217b42f585ef0296296c65b808312664f6e0898182a72715ac996c20d1a7f34fc2c5532b94221a32658ccb11a8a295a98ed3930d191f3e2f587cea5bb15ec10d8592a5b308348cd897ea54308342608d3f249949ee02a923d89823b342705187818221726a2c08308da34fe1d284e299cb3edc6a24a3581c2486a508c4e709c116fe0e392e483ff0144271405583fe) (q (ReplayFast.packedGroup 6 0x29249f089f716ad2166a2e869509971a0461e8cf6840b087418182fd039a1f6c675820519162d3c651867d078314d435683472536052c9f98858840b33ac1e093b3040a052c26549f7a5f65062265c9f70bfa324429a88590ce61aa21e0cceb131617ac0a58161040a4c149c7860d0d0201441e09363099600ba306c5eb0d024ebc16cd38f0c1a4722102c20505b12926a0a8cd693ef3294a038cba93df27bc0b289f6930b045c8fc484985d20c2446b811717f51f76a15946105ce0c1c103859528be013c0c743d989ce332c25e84d7022e24620e6c2fd039a0594048853323021e6c1ec8ab30f5b199c29784970647116c010945e839b1f6c17e821d0f5a2614524859b0d020c8c3ee81cd0bfa21242568bf290934f542568b46839b2dec526884918360ba40e6919a8fbb1f740a58858949326143d687db018e292461e8aa6966f15c42f24aa79a622ddc60b8a598bfa4f52524d1510a6a111c5278bf926d62d32102d1510a6a4a6c2238a4f1911031e06383c50be2390410240c79c8217c40639430930b0bf434e940a8c1b01442bb83df0722091c2e041cda7aa4dac8d592e5041218343058539039920e632d91c88fbb454494d8535088e2fbc9b58b428f5b1f6c17e821d0f5a20e43408b3702961f7442cc535237e139c42c432385fa1a042bb85f11c820c8c2c848398f5a087441c8985169229240a587dd9a6630643ee8a4a949314d452c4839843a17c47208a49029620e45534a498be24b841ec83c514912d2694d8ca3095a34ca41cc3cb0b2220e42bd4aa7930a4a6c6998d2f1832318452585cf154d1eb610e87ad02962cde59b929b19f12cde66a8c03280a2d7a57ac34528762ace8d48344954f0aec31784af22e129a615d862e94b3296433e936b1ab21aa252ccb9726ee2e421e9c3d30b2927de333943c93df059477e918128451f6e17e89f70fb6262c5348a590bfa27bc9f08cf3012214cc65c49ef843a0bf44fb87db19d6262c5348a59190e2d24a0c85330122327c4f7851720a1296617e87db19d627dc4c58a6927662962534cd470d2a196c34083451a820d1c7684a5994b2350ca258090931717ac9f194528fb71f6c4fb8d030f5a262c0488533282214cc610936b1709262e53485fd17ea4f844c54a698f5a341252ccd23195a350c2238fb68f5b50ac2f594530b260b9c3d64a49818603141b4938887b317c497083d9288927de0b2814b043a1f6c6818cc519e627be25e915f1925262e9c98c128fb70bf434e85f11b311716060854a85fb33ac10e811105fa024429987db13160594a158d190b8a50642568b528b8b2e6c8e38a4f0cfa0d1c6ae86a9068a17e486f86670cb61714391852e931735246a58965a8322e1a42ac5fd0d511f6e10e8111012214cc67582fd10aa059410e87db09d6216652485588fb72164256915b0fb521666458feb19192156088821d19d60bf468280910a663fac68142fd82ca17ac17e8091102e199c297898b1037125c22d4817868a0aa45ff47dd85762a9a3edd15916c10bf6a1585eb270a514c1e983c10cce0bf417f918d08b614ba048c165012214b23e5c5fd0d7104460888ae102222b5c10e8ac509d651323e1d415156915d657987cb157625949f0814b15ea054e2f5945325c20bf417f92ec822333ac088815285b74fe433f415399fa054c25e82db1a32341c64e855122c9128611f85c088db4a0c64e42db82a63d4c1d282db08da4a6c94184a088db32bc22393e119ca4ebc6a542db9ea6352465f8465278d054e10e8cce82230444679815309d60b6a16ccc3d1941082e0fd942082a70874668411d89e627ba088cceb05b211b40a984eb097a10148ac8f53074a135c088811d041615d40a5942b28ca0b9c9f6457589d612f48af868d22aa32c4688420b874a13ac2c089f70416052ca158cb322a9082e3ed87dd09d63a341c683b70e5e1abc104915482a7340c649941f147a12f48af807d02ea0cc452c8e3316ce0ba4324830706120c942ba820b00b6054a3d5c5eb271d1ae629993868bc317ac2cc446d8bc211b410e94151995178610e8c828ae7072c1ba446d843a05d4198881b102e28c466e8c87088e2d64174867906120c1c10582091aa6054e8b2864922be06842b980f902a50b66675846d043a326c16c8ac315662b4c5d88aec85b311b4675821d1936178416c86b91762456453446b9a2b229aa2f0c46d043a326c8ac8a6c88db33ac23644d99dce1352236c21d0f8611b43c384d918ca12a465344d9a5361284267928318fd128665f8b5322a219f429a82e909421784354446d843a1f0c0ba83310f562e1c6578c6d10b221548b18d251a92518c17483a90cfa4594324844708da13640d085750ae600ec088815382a61c0435c47ab966e13bc9e687ab1876317c22393e105d23edc635830718ce17ac9da4b37a2b22d2459b8bb116e51f0e62384f589ea31143e18cd889eb13d46779415191d311e6708b59188e19e48e6868ca8cb4fd400f945ea8c732bc8b18d2522be3522a30d42b0eee4fd400f802d07be1652a2fc18b031e03a4050545d897a457a5ffcbff04d2516e00f802d07bd5166025825a89eb3bc427a8c37188a50546255283888e4a0aa25c533149d4a6e25e929aa86316442bdc57b0af250c2191c3c506455116a1585f10b22164c1e281fb28610c8e9b183230b25) (ReplayFast.packedGroup 6 0xb8c5704c1782ca09e45704c13a82a4d5c1068aec9807199c40b4bef8bda11f255ccab917de2ffe17b832706252fbe1718bb117de0bdc5fe877702964a6c67e4bfd85ee0c525f7c2f702ca4e5c5598347230214b42208e9117dd2fe60488bf585c6343a5f9d2990961288e511935697df30cc9af837297d7089418a4be781ca18ac14b91f4977f3bdc23b4bb185c6333a5c8d15914e52e1e8aa820d16bf45644fd4b49a49a134c1864b47841a291257cc14b03152b9e5708ac196e24fa45224abf958a2afc1068a2c957f466c5aa4abb89e6244a55cc2e31a0d2abe27c8900955317dc3514a958baa4aa23eec3af075a30fa171c7dd05c62a3e0488cfe8ae715cc90047dd85c628f417187dd15ae2a36106919b16cd2856014942e909b139c8df44e988e6063a171c09109d2342c04884e905c6213444a8cf50d3a505435485fd192a34b468644e989d20b8c50a8d291481285634e89f71316505450a8d2d144e29269f48b44942b290c9f48b6e93ef28ec9f48b6485c70b8c0b288170cb2199c1a2821d2391159e1068be089d30b8c34e84e90ace51244fb8d2d15ba285452793b315cd2856a0a8ab693ef211c3548add0bfa2b7a2b3c2e309d2211c40b866702ca4fd4012834506ba0d7c1a3856727a227be29986ac89d313a4171460d8cfa1aaa171c09113de0b8c30689f719ea2a3464a49f7984a2fdca0a8c148c1b0b8c30689f7151a29244fbcbf1282a3032306c7dd05c627bc4fb8a9517e6306450a820d104615ac5279357182e2ff4254871d0c192a3629a936b282a2db2524c53526d62d12511c2070629283e0e592e493ef27dc9b58b6493ef209c0e592e516c9262e2b588f18bfa179242ac4ed1309212e08b830c8ae7110415d827b010249341d2847885c727bc1718a1310964dac4fd42e385c6052c4f7869d1a5a21542b9863f26d62dba31fc53519f515ce478936b0ae6147431f86a90bfa2db22b9c2bb0ae62442478c2bb0ae6209a42ac69d1a5a303c4118c050a3a303431f885490b30d445c5484d8cfa2da2425c5351475211e33e8a6e904f14d448848238a6a3012171d423031603240d682e2903305946fd852c902f0594a0d8efc90170cb41c047dd85ee47b23edc56b0bc91f0e0328c308f5b111c9004689841a0c1a306cbeb17ce2a3450784c1265915ee59e8a2327d22aba2bac3ad1ea5151608b8444899f0eb455044cb841a4d5a17ed3e916a9073608b8ab6818f1a748dc4091839a031c0b2809123020bf45598667274a14ba17ec09105fa05948c0854b019a125c171818b0a5e0de41e0c65923910736063816505ee073210ec16506f2062a0e6c7770629054e24f85448223041409840c799d60f040e6868502220bdc063821d099e17ac0a994531032202c42384cb1099133e1e081cd0d0a044417b84cf1a42348c2ba91dd182515d62fe9392899f0f0468183c1043a133c64393e119bd133e1e0821d039a133c33a868d09e64f8447a44cf8cea456c34643c199d607343428111018e08741e084cf02a61e1c41144cf8f0e322c2568cec87830734342811105ee133c06383c102a60094236c02710a50f0610e81cd078211b43c384ad190911b63c38cd6878308740e687870a6a3fac5248c8c839b11b468c81cd07822b72236c1cd08da15d457183c11a4915d6675846d018e15d40888ca7109612b40a98d368aeb07341e08ad488db33ac23680c70aea0444657885702a64f846a54575843a031c0e683c1159212f42ba44e985ee0ca4189446d99d6031c10e84e9022211b46478827088e3ee40a98cf088db11b4274c1cd043a0f043e184bd0a6a459455b43c185ee13a20a9c2f7099e15ec2f58153270a0f042c944f5892e1172274c32b1d790f060b0930e840b089c2ca40c799d608741e08cc50782031c27482051a9232ac63493cd176113a662f920d1a49081610e80c702220bdc1e0820528c2052ca2e920d195d081661d82050bd6205c265c14b28b90f66373873a8783087406384f5018e0f041ec84e90d110f663c38c648783087406383d9022108166348c3b27c231aa063c0c70782324c10e83c1040a18346428c3717de14d43ee84cb11e118361e08c91078208140e6860d151e14d49b58a6a8c1b08741ecc2f707b25182265c1cb0ab10f060e6821d0782183466287db18be34841d487ad09951f6e25e8c53075213543d6c4f11225183610e869d0c1a1eb425487da8fbb13dc48047db9896111c7dc940b18991eb610e8463039a0f0417b946102964a6c306c4a918a1133e116831489970bdc336869d09aa12ec18a822d080615ec265866887830f045548af315922b8c1d484471ea64fac57c43c195aa118c1e087c3159d0f062679415155d08160e6821d19d608141e08aa915762b2457183a9177e3d4a1e0c3c114d62ae455f85350c1a5064560460d956a262c1ecc14b25350f0656a83c1099e2b3c223932f0c1a3bea1e0caaf088e3ee47db8ab10c1a2ab2102c3292611073618181cd19d608140b28091276205943d64205843a0c0c17e87db040a332c67c83d9237e19cc1e04205840a087418182fd039a1f6c3ee885928561a5419691eb0cb61ddc9fa8595040210d412e48598296216466184470a3d21660a588588fbb087467587dd06060bf434e940b13ed2a9e1968eee93ef052c10e830305fa073410287db10b2)))) (q (q (ReplayFast.packedGroup 6 0x24433782f7062a1ddc0b2815d06260cac1238853004e130c271839707221a0c2e186150c2e1534769446d88da0b9a3d2c44719391a2617b89f7062911b6337869d0d4617dc17b8315142a2fac236802710a511b610b846d15d915ee0f08575864e3bba173cef105cd14865768310899f4c9c3464323875e2062173c52106460bdc1738ae1199e0c1c184820d022e226a191c57501221a746cc85f7144e133c048865b0d3a36642ba85f727ee0c8c2bd868919f2248c7a946898aea024434e8d990bee133c2bd83230cb64fdc17b8689144515ee66587a50296062c04881d90af51e96048865b27ee0c8c3d282f7159d133e17b8add012215d432d93f706460bdc55f8a23097a13541d784ce8af71ed457243238cce02440b28efd0a5e14fc19145758aea024417b865b27ee0c144058af50af624a2405c2f715b915ee25e857a8aeb02442ba81e1151e0cfc40545758ca6024493d82f70cb62afc5798a5127ee15d4344c68915f5294656a8a5115ee28ea57dcf53075a287a2bac57515492bde106919b166a0eb4a064abf85ee2afa57ac09115e71a746cc865b0cce059477e852f08e635f40c64a4994c60834583457b89aa0eb42bd45738a661572290c5730a422bd4579857314912bd62b98521199d2bce67e8ca9193929260b294648a43024434e8d990bee1484513c1e1154d148657a81650a4233e46658ca91931148657a8165029614845118acf1952289c5248ab6959f320c5168ac5041a4f5c8af4a23998628ec64884cb15a9148657a8165029602445118acf0a4232a42ba8c388a43320c2238520959f0cac34c4a239986288c64845738ae62b3a571c15d23012b3e68c8acf151a33f41d98ccf0bda13541d28bbe951b17b40488165151a00949fa4acf9316346a55cc67d16e12a360b28afb068a46ec29f8541245d294652886090bfa292c6984a519bea291c0d7854d0936127c24b847f0a121014231854f14a2451489f80e5071e12c42278ee30e9929462848df5148e06bc0ef854d019a127c17290ea94971a049fb4573812215cc52581e1148e2a345288cca951b024452581e1148e1a746968a8c951f02440f0818a951b284434a8681151a316c1d693110b96344a546cd8302fe315a525c573149602446658a8d14a315d462c4a4b8d3a024469685731496262c5288a8d897a37d45238533035e2acc539c14b0a3929462ba8c5a94971a746968a11931633322b9c69d1a5a15cc5088cf9131633ea523c5090ac928be060854c942305941a2835d06be28422b9c69d140634b4517857314962de46998a3186a2491a2b9c69d1a5a280c5178a310ae64fa49ea85fd149915ce4fe8b7b041a17f42b94a3196ca1a746968a2f0d3a34b48f68a5915d528be60d898b18312846048816527ea46ec01280cf08aa14fc9e84a038122059455981d9031520661d68c408f4b33545178c85188a08341d5924c8aff0eb42e59310876712f4667417f8bf61f6a048c17f01222a3a171c4f912290876508915881230874048817f16d245a448a421d81222fd40bfc2e3043a0bdc1d98af302fe29421d9c21d0cce0ecc508857f076615ac171821d0cce4cb451e457f843a0bdc1718b9115190ece50187a507660b8c40c857f146227fc5238679097a2df22bfc8170afd280e1d9856b05c6087417b82e714e62b2433c881925a62b8a3d2c3b3284a0b8e10e86671572284410e87a5159e0b8c1738a03060d0b8e56787a505c6298455c821d0cce2fe2567c7a5043a0bdc1718ef116092ae63d2821d05ee0ecc55c84eb060b0c145674ab99de20eca40ccc0304391a2617386888f4b2ae440c8a8d0ad60874333932d0f4a2d7a55cca8d043a0bdca20944c90332ae4546821d05ce1a2440c8b5e95732a3410e82f705c6304c7784a8d85c6291454683b30ad60874333932c951b087417b8c3084f3198c2619302843b087451e8279043a2a32502c57d221d215e2f68c2c902f08345a4457fa7d22d62250c57f094109e642b82792886205a42bc27910ae19d418a868d09ce27de27084c310a5215e13c821d102e2aec66248179de209e2236d15705fb0f0c2714279843a0b8c57b821d05c60ecc18a8857142a2ec210ecab905fa09e410e853508da1e9627c888e88db19d410686ad068e0d14183814b0c8e147217ec279170e2ae213ccab904f211b4a204279957211b4a26421d95720874a0e940e843b205c55c821d13ee3bc210ecab908da05943bb83450f4a087427582fd1031087613c9159260e174c10e8a048f4b05943d24c139fda2b124fbc4eb198520662758a2c84f3059413c47a5868e472c2998add0f4a3a4240bc819102e27da40cc46d15aa205e34e8165102e0d145598651230206b42968819031a11cc3514bf9841a0c1c3228d3e95830e942724ab985c611b45608c3088db11b41d987871571214e10b822510a511b618a8225042e0b8c50a846d1763089410b8aed22ae138c27083bf0a212bb610b8225005d2ae61d98aaf1de1087686f82df043a09621d9cbf905c60ecc52a8ab928062bda1d9c3b305c629121d9cbb115720ecc17386670d120b8c5828a7d0ad619f440b92d315d90ece5d88ab905c6305c1d98d350a6a4a6c0a5834517320d1c8e343b385c605d46188c13041a49341d983ad0ad617949e282750bfa182c06b8c37810e1b5c3aa84b29863) (q (ReplayFast.packedGroup 6 0x123c9ad4ca589064d6a64fc489071e0faa593c0f9032a0552571c1011c3d20ae1c584090fdf134c1da47c7828204ec7f947bba1860c7487a479b81ba01ba3c4c3cf0be64c120f7c733076d009e103825c8037009c76687951086006c8e4882f10860cb43fc8b272389009e00d882f004e07bc34b884283df018402f879509f2314a013c1ef1de2009c0f7c1ef105e210c3cd882b232a2054276879483df018402f87c710861e6c4159195102a1e5408b8ff7168e030c05d80630f2a07b408b83792056388c809401b8f761e6c415865926e6006c295814b1dfa1f7c96a87ee80371eec06280c300360da43cd882b15c620bc2a984e703de46543c48b2720092b8e00d8ae30ff20314061806500c6210c34083690fbe20d41a88c9f223e43342d09128993f006c06180bb0d2207b48248794964f1fe41a887de95c71a143ddc01b065e410c3ca446f892207cc5934027804e20ba00dc82f08de006a07fc0ff01ee135a237c0271d3d0cde1758336804f13e43ca401b994a006c421402581b6073c95b806c803719643dd80c30176009c00d80250f364dcc8f586911056327c3ca904903ce14a46cc943f08de2b8a64fc64b00ca200464f9395233e4eda415c82f0a6a20aa652c4031086504c4004ca380c6017c16f825e99430f3c9c24c9f8f761a8a64dc137026a3d2264cc2eb0c91322e2f58c89879e4c12643c2971fb51e0e09a8782990b06ec6f44c8381ae3f1a635c5f325b92bee34e8afa98d3016c9bf444380fe110a633c05924a92c9e2d48b27100d1dd620f803900d9001609d8fe30826463c3ba8015000a39624e0c9c106e93196111938e98c309042de4c5f854a49a2629d0231ec204dc8294c518a6a471a625c0c90196187a167c2cf188f185c31c4c458bd64b02581c5eb0cda2c0c111919d0b2530fe07380a0987707847774c39828204d47924c3189ce1592616c50f0ac9306e91c86c2960717ac581863a8b6b16d43344c1983c2064260bc5330abd2c0e5818b86916b0d3445a4a2787b6289a609c0bf21cd300e0d48172945b00bc0b09434845b08b45164bf5a04a3cf49b78f1897d74b3c36e4bd3957201025dfc3c70986138a5d8c5eb0b252e7e87790fd0d4e44025c8c1bb068924660b18918970f0a7c1354b7d807e36f25bcc2f706252d7e0d981728f4b33f43d28d1896930e4c0174b47968e402c78f813b1fed2d1e59a8f2d0282410259ac135026e3d12582c2a904dd2bee01680290d3605cc90a80cb0b47168c0204af7873e1162579d3fb19f9289635691c7144928be05e8a2e82b7056c0c581ab02152bae33e917295cf0d341b94ae58992058c571881b0a5d2b8e294852b08b6058c8c643b3876633f255cd22508b92a5601b8e62945b29341894a11942228b2546c391149929fea19942c820b04143344367817e02f41b34a73882210ac7ae4a678b26199418a4a4d85f20bec0174a27878e289a520c05b274d28de157824293fb27f4a114a2d975a0d645984a27a5e60c5417c802e902f205c60846f5869a1bd2512c67b172928761a68bb8904f209c4894a15973e0d645914a1186a20d3458f4a038cea2ae24fec1af031527de1a68ed09387023c0c64929811e064248cc4c90a552266533835914fd21361ae8e0e902f2fec27988d6860b0b9c2738af306091a2624d843c88db289c6654453999e24742788c5c860b0b9c2738091060a17b493d85650aba194c0ec8a8d1566061c23d8e7108a64622182c2e709ce0c142368abf0d1219d4512868a8d130b9c273830508da1a242738abf109911b618282e708da205c2798bd31131205e5e98a3688db11b4182881705cd13a627784e8909b213462c84fb1231213642685d709f6270c452484d96664fa4552481d945a13cc4474817902e333495c8b54902f13cc48c891b114a174c4e144e989f62402182c2e708da0c1440e84e9143a298c52c8a0689d3207427384e9157e2a5450a44e989ce02442ae853315c613a42a68cfd019a0ecc5398ae489d31a740b28ab30cce194c52884e90d450c1617384e7060a4ef44264305860a0b9c5208929102e02449fb8df50cb614cc4fb814b14064944526941913f9280e51b941913f124a60488a030cb64fdc40bcae714590c1617384e7277e11b41738305102e289c04893f71bea196c29989f71406052c56e92511251205e1828a11102e2a9427888a4942302449fb8a471bea196c0ec853313ee280c0a581870a9a125c23c83a5281a4944575941914e10c165088304944f289c48c446d85ce139c2364af582ba1532573c88f09e2287a513c4f118b111b6048856505ee02440ec8ab3062a059475680cd0a9a1572173cef1144e0244173846d15ce07842b280910a06141468c8c5d148a083492683ab19392b9e0488af30a0a34642828a450cde49ec2818505152b31741068a951a3511b65138af301220b9c2368ae695e746f40484ae78a0a2b82513cae7170e289a573ca2708da5132567c1bf0ac92afe1e484e4944b175c2e98a2494a305942974a2785ce289c2368a5115c22d1c19784e5215201440fd822e951f04dc48e4a5185ce4efc513c2e7012214142368ae6944702fc05e8368942b262c583481d94c2207458249f781222acc8c0892383b21582429c66709c12066271880b87220ffa3dac25f24ae0962341c5cb1ab911b6173846d0d3a) (ReplayFast.packedGroup 6 0xe7a89ec33d22794dbe9038f92a6c7039414d84131f794d7e29391a2a5e318a42cf91a700fa003c7c98d9506820aa497851a78526016c30191f503e209c48d353078b3e4b6c983508b84aa3e723b9c59b05264b6c03382b31b4a368c9b28483090e12147d18fad1f5201949358f9501e638347cf87731f2206e484552db8006003c96d526b8b3606bc24d80650b6e3e647d582930556033c0768f0308564d6c7d2926b0e294d6e03f848126c949ae076849b063e49ac21f535989024cce38a8fa4a663118c391526b8722206c6d28da324d5422e0979331020638ba754cf9124864cca3b2c12f1f21184e8458c870b3a104414b862b01ca120c02e935b07da1d04944875d0eca1d3c2ed85dd0c2612dc754935925154d6e315829701ca1674208848300ba00441f7874125121d743a7928b0bba12dc9acc3550a72472a845c59d0822120c392928907dd2a5654a8cdb848e3e7254acfab0b3a2a547cb4ba7a4123e4a596c4f309f2336a58bcb1716560d645d34b1786a20d3458b4b19965a0d441a68b189e7b422c79e813f20794cbe59492b386b22e927f8c13f028a051c7f849e981b64aca49fd3231191223644689e9128a045c49f49e9822604544f4488d911a21b408d8886a65b11ac2328fa49adb037c6b68cf8a63b0e2c90b530f8906155c20784b6a61b3bfc77485a91d154a560699294a21f013c336866f0726443a67cc46519f14c1e14d9364a5f7037c21484b71ddb374c0364e819d02167c2d08eec9d033a3c2ce8e80a0d3013c83452f3a2e610442158d8aa5c300541f5496390fe26cc08b8962916b22d445b52dd897a146a58ac34d06a22c52969c10702d54b3e33d867d16754b0631d80ef2573012c03c529b8826101c7bd5283803e00b41f15267879e2e0a92ac2270f5549462818564a44b044c98e520d89f23bc28fdc50309c141ae843813b2099406e09b901a974710645d14fdba0d63f6a8fbc207255547b612785c0a3bb196c9d151cd9f2e16147d04daf82f207423bec77d1b5e3d423e6c5f10f990c06016802b060146ee2f78d989cb300ac263852f1cb214a28dcc265005e05a4a1a42ef85de043c1845173a2e6366a8d4c27f259145468a88ad2a04b19ac3378671160e4094678519d81da495a893c413083e449a44ec89d1176046c4385183958a460608a895aa2f31a8431d5127a24e3ba28b9c4131dd145461d78ac2a28b149c8bf50138c8a0c1a557d013155e134c8a2811722a219b448a9163a61a161a8a8c66b12394516335867115c219c489fc4f31149404e809866b0cde44fc27c8ccea27f19bc48050138cde3314337890120262abc335867102863b1472781e1065d42a60f0855ea02719bc3389013215213cc4d681131589449e76f805120d1447e14987eca21f11c41f24e6d81b2327c2338e6ca203068c3bf50fd81be1dd2854c66b0ce242a287ac1fb197143362338fe8a1532b84335866f199e046c4e3506d80962f42834c66d0cde2f42821c4eb09e6249a820c9b9022e25a2557c66b0cde19c45578ae12082333a557caaf09e619b482189150ba6246a821caaf09e613ac27389130f2a410a557c4e70cda19bc66388150ba633348218aaf1989410e3509042a093317c31950438c7645e42b25041822e2472815c4f31229409608b893ca02719bc338900b914a21ec08d89009057010c4155009a18e415c18e90f6a00b0c9c4e74fff865a3a621cfc39f0a4611826d0c01f1b413ff611185938be6164a62fc49f18bd2e460da8b909ff719b435184750be64a3273fce7f07f53fe629a9386987f011c61f4f618b460e4c0204c6585e20cd22b6c5f318c90e9e24f8f60842309cc00b80090e2e4a7c35d8c83042215b41d385868b3317c42cc4d47a1e2168485d4ba98b42351a596cba906b22cb27dec4911f793fde069806e9fe7066407192649fdb0aac1374fbf8a0a46fa7dacfb502f605dc7df4fb59f6a05f48344fdb9fb63e8a7f1cffb02f2401a7edd00902f23ff27e3d00d1f5605e47ff4fb982fa05ec8364f0b807a09cc7858c829ec30ac430f47278e161c9a7a2d371028e04ec8294f2d855a096a792c0fd02a93c7e94282669e2f125c29393469dfb125c9a34efb832e04ec0124ef782763fe275ec51502d939fe73f82be9ba30a546e84e9f865245da746c38f09120fb2738c03300d9398e3468679166538ce00e8e329cb306d40b54c39837249f23e3c7c718723c5a720d24f0fe538ce01583e09c4700b40158301072d383e0cb92670249382e09a8f9c939b012c03c84350ac91cde39b86d69337273443f81cb133536c60718db09bf750a48934de9a84606ac0c54dbd81da07b26bed27d026202f400e80789ab312541cc83649aa7167c9ac871f0e5a176a6a3ce8507da350e0088d41802e180a69fcd3f0396071c43d4d3f91ae07144ca4d37881e382a697c393103534a62f59182864b016402d83249a4b49743bf4d1181ba4dec0374cf9890212ca676c051045d3396195822719c320e41884cdf892e11623b0c53d02aa48e43b049658bfa4e1c4b24cdd8b9a475a66cc1ad19a303b40f34cbfa7660cb437e82589977039424291f6997301445a44cb38b52167c8834cb185264e7a35fc0e50d7d32b602b91fa8e57039416084b30eaa1caa60dc03501f205dc06d8155183601b2655c465008932a60d2877e994f))) (q (ReplayFast.packedGroup 6 0x3e7ca0293390d8e1c2c1b881d480270c64119844b1f32064c00981a9035a3c0c7c98f9f00fa0a649b2431981be038c73f42338b3600147d182331e061c6c7ca8319086210cc7d58fa11f4e155c51a80051f4635642258f9900b6064c0648fa5265a0e34258874f0e961ccc0908cab05263e5c7cd81fb04fa09a218cc0051f46032c20042338b3600147d18193019608cc6be83fd23420e447d28fa100fe0c62119c44b1f320a641198f9f280a501c5d54d7d8b3635f47d393e31f56500c00193ea9afb00147d18193085e3e8401c8cad146b01fc9f04319807232b2002c44b1f3200147c881b71f3e0a640d58f9501c628d4781841309061af42d48fad000a3e440d58f9501c606c47c9807d0326112c7cc805b036e3e7c14c81b91f5228d478184131c2e189418c4a35800a3e4451a8d7c9e63101c7034a35890600147c881b11f2601f40c9844b1f32016c0d58f9501c606dc7cf829925164a240dc8fa9019603242028e170c4a0fbc798859b0c423eb2390c721146a3eb2002d40b1f2a038c241844b1f32016c0c9940d1f3e06cc7c9807d281e00149459289274e0fba002c44b1f320a4c7cd940b1f2a120c07180052709503e225939f1f315036a058f950906038c2258f9905324e7c11e540b8906112c7cc8013035206b47818f931f3e037c3f85385a70a3c0aa03d20f267150160d681b71f2a04ec7c8540388963e649d08fa9085a4ce436092b524963f34a038f9ea7d74f8c2258f9900b6064c922807d1f2606c40d993eaa60f0a6c98353f3a50a09ba9d0c44b1f32064c0dc81bb035e3e449d08f9ea7d73aa47cf53a1a7423e529f0cd591f49112e0c9844b1f2a1c6c0d481af035a3c0c7c98fa91f3e01f47ce824b048e3eac7cd8f9701ba0a5401b842b27e5112e9f0844b032604ec7c88f9d036e06c40dc824b1f3e3e4c7d48fab1f3601f49f58057085612147f353eb889604ec7c881b90aaa3ea2225c44b277d4cd607080dd1cff3e5438d8f02889703247ce824f1e06500c364924f28163e7c73f8f9103563e5499a844a9cff3e74127940b27d63ea4a02924b1cfe3e540d492290899502ea02924b280f064c0db81b31f2248a409354058d82500c9f053a5852e4e92a01cfab277e032c06e8e5d26723e84216841927f33e9c73e8fa2975706b40db81b31f2a2eac7c853f3890a32b29f6c6f926320fba9f5c1bb035e39fc7ca47219f4e4f8c78181930196032438d8f95027a3e447ce81b1049e095c12a8f931f323e6c7cb807d00b60a640f980e1276a180c390859b0fe6189430e4a3583563e547ce81471e0606c47c9807d03723ea40c984931f56093c12b82551f323e6c7cb859f14694f8e7d39243028e06ac7ca53e184723c0a9dfd3b11f3539fe9d88e7e97572eac7c94e7f81923e6c7818f9f06de0a5406d8cdb1f2e39fc99ac27126694ec61258f9ca74b18a4162537b9f4e39f47d051cd80ca48ba29cc29b08fe126c24a8fa91f4a10ac06f935b0a7212da6a9c5b7093a0d921a7c4ad03aa0d3c1b8494b81e206f2228c481071a11423fdc24d26f63e6a38dc0130473093c7ce40139f32252c6a987fb1f4e4ec47d4870f1f42252c7cc8fab01da1684205838b091e0fb4944874f0556004c7c881bd09323e949c28f9b01ca04ae3168cf880273e647d585a10ff63e9c3878fa108160e2c9d88fa9091e0fb43a092030e7e463c4a58013063a3e747cf825504ae06b47cb871b1f35004e11c801302551fee4a58f991f561fec6a9d3a51f45252e4a5870f1f4e012c7d580ed00f210c43fd8fa292973eac7cc8fad1f4247344a58fa70842422c6a9494b9f5a47347d08fab1f32252c20e8d5292973eac07692570866252c7d151cd9f5618a49c34d539f2e47346a953ad871a32aa9d2c49d01da017c98582ab1f3e033c0de8299035e06a47c88fa9063a48a409586f724064eb49df471b855603b402f93a5019d08f60d18059063a1c6c9459259257a004c11e471b801a003c38d526f8c5649ba082c12f020604129ebc377107d4f4691881510dfa3e8c2cd83ef08323eaa70bc4851c2d4f360a39338a78f3e741238f96a77f422c7cb53b780be03bc06753b583320a54090526b815602d42418481090a121c7d18fa51f523eb46ac8c5f24d63e6a911c0ab016a03c42418481090a121c7cd8fa31f4a3ea47d6926b1ab10e5e1cb9222a763017c07681af0ab636f49d88fa31f563f0c4a553b1886637849d98510a74f10447d553a583e60a4c24180e5093e12647d48fa500fe4e947ca819b273e4d729d2c07f090601749b993a525124a2c0d281a11f2239447c953a5871e4e8e1f6939f8b423eaa5d3c1a503422e9c7c8539781da3c0c9b99395806e4e229c9c4871f594e2606f806e92971fec7d3870f1f420e2c7d686130c4e3e6c129894a8ff703b49b9805f090601749c48011071e3e949c987fb09324e542d08f99055e033c0c981af035a3ea47cf85511fce4e1a9cad37309060fba9c4d38927273eb43099386a7134dcc24183eb0ff703b49b9805f09064a243a79389270a3e6c3fd937ea7134a243a793730906127c7d4855126fe4e1e7cd938584ae3e729bfc0e50c5a12da3fdc5511f5206bc3fd537b8c263eaa9b9c413081e101c7818fa70e1e3e829b8c2ab0932399422d802d04de276c134494b8b3a3e848e6840b242e252c2ed439f892e) (q (ReplayFast.packedGroup 6 0x3c0a009d1e11f2201643be8da51b4608ec3908013047a3e642db8fad1f560d847c9807d033a0c6450d924f04823e7c9d88f9b06a24e92120d1e11f2201640098da31b4a1c8411e8f9906c23e4c0ce877d00fa0c649899239048203d4015801d004600141b58331284e16e42648159270a468c2a68f5086c3041c08485b8847b08ec8f08f91063a08f47cf8f9d032e06747ca8f9306f2481a11ed1e11f2208ec18e8f9f0efa1c842cd8013055200147ce823d1f360ddc1b08319240e3e4c03e860303e644f47cb423d847a3c0c00987210b361df401593350b5a12748c9840525b64d922d6d335002647847c8823b063a3e7c9408fac847b08ec8f08f91175608e4390801323c23e4438d8f95032e0c642cd8da51b463e7412b82551f363e5c7d5921b25e201f47d68f930b6616b48e0401390be3c0c11d91e11f2208f40098bab9f3e0c7411cc2391f31004e42f8f0308fe008c0028013019e0ac49c9401380ee004c225c4851f5108f642f8f030e363e54390859b23c23e4411e813d1c163e9c12b824f04aa121c7cd8f991f2e112c7d6485f88fe08ec8f08f91004600a40028bab0276121c7ca8fad10be3e6418e8f9f0562488c0674bab975602ac23f802b26652eae07a80b523c22ed47c8472180561c841b2473d80720c646b684b31f4a118c99e4721a3c23e443be80f5005600a4066847f0936125424e82431f523e947d68f99034a01fc18c921907fe3e44202823d260e3c0a11dd1e11f221df407a823b08fe126c24a8fa91f4a069403f831924b108ee015823b23251bde38d8013027a3e5211dd1e1080a08ec8c786c70e423c0c37b8f990e7a3e6c5d59243085e39747d04baba66a4ce239ecc67090e354a37bc7211e0608ec8c786c70dee480c202877d1caa391c7cd80ab18cd1c8611d86f90eaa101438d843108663e547d08fa70aae1cf45d58f9b18ce1c849c94e47880a1df4723806e9cab1e6c723c007046908ee20291e11f224f8c7cf8e55015202d40d2819d1f523e4c08381091c8e3e646338f9b0efa00ac0028da51b460d942cd8e2f04763eb438f862b0eaa12dc2a7854a9c8f0ab47234e55a7c63e7c20291e11f221df407a802b0046049411e83651e06166c921813b1cfa3e547d08fab1caa00e418c926b27c14f8e20291e11f221df407a802b0046068c09283650b3608f47819243027639f47ca8fa11f5649ac01c831918ce4f869f08f9b1f3218b42db8cad0c721f9a9f0d2db14bd08f638d8433047a3e52633c29f23c23e443be80f50046001406793b701a203c47818f950276065c0928c67231e000c363806d273b10ac7d54e478046001406791e11f2200ac6d28da3034a065c0ce8fa91f2a3e4c723810727394e8e9d88f989aa7354c7d653a1819a090a9cec5b906c94e1624d84951f52145c7d24e5d9cba3eaa9bdc31d04694c1e9838faaa6674ce42029192a5034bc47d552719f4a166c6ac4fbda6e63ef47814d419a820fc2914c59f1f554786002927c9c8b0d1413745b98b6216e43344d538056354a3bece450efa3eb414b93be9ea33ea47a88fa48efb3914148802904861df424e8fa309323e941c7849f1f52391405b80f5005600740118da51b46166c7d5841107da1cec91c91e10662509c7a885af02123e4a8f0c29124e11df6148802904de0a440118e45005600740148da51b46509c3be85b5848616be2d785b48efb00ac1988e45052203d40148005099204242308f931f4a090c2cd85b71f461df42a68fa89c8b0a440118029000a3e6414d82931f5a3e6c72282690596187a722cf9905323e7c148800506d60a6c7d684991f4a12747d1838f093e3ea414c8f9f016e03d419883411f263d4437f9289274e4e8a707c19b1c2d14e62cf829b0fda1c7c3aa85389957166c2db87711f452eae98c8fa1146a32947d14a35880a155c18c8fab0c5a4cc425c473d86323e94996848109611c8624e8005054a4eda1fec2930e363e54070849d032e016c219844b0b360ff48d08de107120e447d28fa91f424a04924872f008a3eaa225c29301c207cc3f6871724061c442258fa9090a4d0c03f93328897127438a93cb23263e947d0838919563eaa119c0db015f051c03640139f5637241cc83911f4211e4996841d11c500160578f03002610140028e451f4502be00980051f46032c214841f26f5004e18c8013090a3ea405793a11e0502be00984811f4a00147d180af1f4e06de2198714815f112c7cc8013090a3ea40dd8f9f03723e4418e81af1f2a06d491483190aae04f45d58e0e80270c642258f99032608cc0098f95146a3c0c05787211f3e06dc0d981bb1f2248a47d485550e7a4e147d39219024e0a6c37c875f23c213fa9c2ca351e0600147d184331c8b032c05e8e448e7b02bc18c80051f46112c7cc8193017a04f47058fa70866495c12b8f9724363e6a390c319046628d478180af00263e540028fa308963e6402d8193019602f414c86ef0e161cf47c881b91f5215545d581d50e4239fe2198e45a32635f6010807897570dbc9c347218e423e9a39ec44b1f320c64057819305321cf211ec13d1f4d02be18c844b1f3201f40578f93036206cc7c8823d1f3d28d60098f950632112c7cc8a3500fa000c0068f93036206cc7c88f9f02764e747224a3580263e5418c823308963e640c993a126ca3ea414c82930aaa) (ReplayFast.packedGroup 6 0x14068800f02421b0418c400f9f3e47847c880050176004c03f800f1f4a00447cb81fb19723e8415086c124764dec66d8f98854302c42258f0280230acc058820704b600147cf80b11e06004400182b323c23e4406886fd0b360a8409f8fab0c5a10ac03786c10d9248c43ae8cab0bba18e48ac87e6854302c47818011001a47847c881a3000a03441fd82a10d821b24918924f19563eb41a88c868c07156c198431981623c0c153c00501a24e7403742a1824a483c1fd424188524f3211dc00501a2090211cc4eb17f500163018fa30472001424d8ba71f5100163018fa3047247847c881a31f3e00148e642398542180c7d18319054e3e6414980b11e064cd411c8fa10072107c65692db00fe49c211cc2a10c063e8c0328319054e3e6414980b11e064cd402b8005072208e4945807f1f4a125406782ab1f5a08ec2cd92db0c27101438a423b854e3e6491488368473180c7d1823b232608ec15086031f460c641538f99266a127424a8fad1f4a18ac03f83ff0b3608e48d38f9e847702c47818319256a112c7d086031f461014217823a889700e420f938886c3065c7ca423985420c641538f9905264cd400980050472297a150c4851f520c641538f9905264cd40588f0323c20d841508f9f0c063e8c03284871c1a3eb21b0c44b0c063e8c9e58fa101623c0c05a86031f460c641538f990902107c7d283611ab1048e009800502461d92301c319054e3e6414980b11e064cd42098483273e1af2153c2a700c6001406786b701623c0c7d58319266a004c00286131f4616dc24d84951f5a3ea47d2823f025e1f0c30146138b3611fc0588f0308560c643169335000a184c7d6849f09323ea47d293490e824a24927874f26fe1f5c2a78f9503da0db4163827121bd1f0e0d28f908ee700e420f8d6c86330c647cd475388264e2218ccfab27460c64002859f0b423eb47d18539854a1f0a18cc0b11e0614e4031806506323e647d184191f3a09447cb81f3006e01bc360923124761fb405b83ee8a734e8c3a98fad000a3b2c14d80b11e0611fc18c87731f46126c24a8fa91f4a189c215935b0a7206840d38f931f3e0d0492d81f31f2d1dce20c86bc8ea702c47818005054a033c18c847f093a126424f8fa31f4a3ea49a4807f251239a401b8f97048a3e647e68f9f24b60d0489e471b87220e647d08fa5083a33e237bc297251502c6058938684730c743b240b18472004c00280b10ec90ff61498483082216849bf874f25124af46fe40b185264cd47d5871b1f2a065c0588fa3090610445d440b18ee61c6c7ca81970526016c7d5862d266a02c437b8fa708664d6450d924f0fe63e7c7ce92f104aa3eb41fe8f968def02c438d8f95032e0a4c02d8fab0c5a4cd402f84271c2e3ea437b80770fe2121c2408fad1f4a383451a8f9f1c821d4a3f8c29300b63f2a058c2931f5601fc058800f1f4a0e6424a87f11f4e109c9bf874f257a35e43f647f180fe06dc7d247738e363e54002854f0aaa3ea43b9807f00fa3e9486b8f928ee71c6c7ca819721161c6c7ca85571f4e15547d4854f266a3eac7cb81f30ee63e8c9e5849b0866464c285877d8736138a3b9c4830b424d72390c483080e359a35bc2010485180e215805700fe0a5c23f926f195a49240188391231916b69d8849b1f360d941c88fa100720e647d285ad1f4e10a46b685b58c5a3eaa2d6d3cb273a3e846ac80391f4a3eac9d88f9b0c5a35b211dd3350026001495a823b26710d8699a877285433e440d18ea8847b49cc7c9423b825e490a011d38d1f31004e0098fa309060c6411d8f9900263e8c8f08f910efa008c7ca81970481008e0098fa304763e649b98023047a3eb41508fa918be3e6c38d8f03273e32c211ec0131f4608ec7cc85a9063247847c8877d047a065c7ca871b1f7908ee153823b1f26042408380291b4a368c2d683611e06004c54a8fa28b5b16d47d6436180261fec7d14331892e4512150c2a11f3247847c881a500263e8c3be93b11f363e7499a824f048e0cc47818f97006e01bc36586fd195a4c642cd93668663093c7d584191e050a8618c91e11f2206940098fa30efa09069cf823d9d0a350c1f8423b80263e8c8f08f9100b21df403e819d04763e6411e8f9b06c24cd42cd82411f52123c93293191a8109060098fa309060a847cf823d1f3609040118005266a16b406791e11f22067403e80590efa03d4989923906d60cc40ac8515145d0a8611e82a11f3508f611e8fad23c23e4403e80131f461df40118005054a0c642d680cf276e03c47818f950276120c78345ad847a3eb48f08f91033a01f40098fa300b21df423f849924ca3e9498c860286c308f47d691e11f22067403e80131f4601643be8f9b266a16b4932931906c212647d28603871e4e9c1f54361800a08f47d6824100460d822d6c241047a3eb4011800508fe0d869a680ce85434cd411d8f9923c23e443f8801309063e8a120c23d05563eb211ec31900263e8c248823b1f3216a48f08f91033a01f402c877d143649949019319100e005c1f8423b805208ec11e93351f360a84121423d847608f48f08f91033a01f40098fa30efa09047d68f9d049e3eac781859d0d6d090611d8029146d08f60098fa30052124451b8fac84773eac0098fa309060c642cd91e11f22067403e80131f461df47ce824f0d6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28968e58a24974f121c5f34b3581ae484a572c01d15c92c1e06e8e6895a304e459a445389d2114a3bec3910ef92b3638a847a958f03a473a4abb81d23d52555c0d51b5d2a8e027839308e20f82550c2ab1d592a5606b921101092a36205931c94bf172463b4a418bde389a51bc9af012128d68e9865923a1286e16e81dd070d282e340938f048e4d824dbc43f1b0210f20fac1af03e915263408577271e152498149af8bea4c824c9c66d26f1260e28291ea8d6f086435b471787aa4eba35dc3dd07c6013c23d4237846e35743048d5e846f17f43008d5a842341ac7ac420f83e6016c139803d00f61c5c108929f0d761acc11b82ef041d09ee041827a89d313a447284f31885258e824863a92bb03c40f6439d86020e72482d07d208e04ec7a74697855a090a188c3290622196c34b48cba756281a45ac48309651cde01f83b50e6e021a42fd0130b1120fe16883828fbb1f7462683ab191920e616e8386906f06340dd82b1093e20162a6816506d51fee0cb81d08fe3050c6c247ed8282306a3f3c113022e264a2ccc3cb0b311f360328a8c8f87119c7ba47759f5e417a3b2c39d23251d4e05f8e148e8f00a4016945b0f9a0f8a3a0caab0e7b2a841d78aa2816b258c05a8115023622b205ac90902262b32055c4fd0eae1d6c918870907d602d405581d087731614038938107711c7e0a18db12416361238dc5ef10091bde41c83128d7b0e741ff46838dea2c92007c00f23621a0c2eb85d11a9d1a0e8d88d570b0246c434146b79dc216520f5c5ef03d50f4e2bb83d28b6b070c1b945ad81d6097a276c5f5051d0fee1fd8115022e259a1fdc9b702262b421b0c361135e044c5634361822a045c4ae42a1854213cc27c8cc4869f410c6644319892e498a153c9e302262c1a150cd0709da333a14dc6270c5643b2141c5351a0909060d48cd0847708ec48e423d98a608f47fa81451e4d08f609f81391e3108ee11d8abb120908ee2758900846b41947c68137206d07e67a28f3c83071ba408f41238376152a058c485034e0482034c2b124d9008e07086f6802722d41a88359119500460718e20801f31cc63c8c7b1901001e0278b48800b00147cc93b10162003c00840059f3a001c14c8f9f05363eb400282931f3647847c880b11e06003c7ca813b016e02cc068837700263e5c01b83fb0d8e1b2c38587551f5610ac9eb92071f523e4c2aa87d70e8e0d3c7f44013800e0a4c1288f9a801f001c00280f11f360a5c7d682931f3202dc0588f03001e4f44360400f800a03c47cd800f1f46001c1498f99272e4f1a007c007052e3eb414981511f31001e00280bb000e49ac058800f002303cc002400f800e02d48f08f91000a03440588f0301e2121c7ca8fad090a003c09d8fa91f323e749eb938d1f3d003e2418fa301623c0c24284871f523eb42db85ac800f003c8f08f91000a02c4781800702763e747ca83791445001e8f08f91000e0d84002800723c23e440ce8f93001e004c93981dd240d001e00780071f32008c0088f9b000a03440588f0300ae49140188039006e07e47d0402380fa3e4c1a09236800f003c8f08f9101623c0c00980071f2e01a4363870b1f3a008c1b683791f2a065c4f4898302ea01f411e402381623c0c0038f9703e60014068800f00d21b0491d823502461fb48f08f910046481c634819d1f25048e8f08f91000e3e5c0f980690d8248ec11a8f9d001e001406880b11e06015c09d81231f2a04841bc802280d3001c7cb80b11e0600dc1534007800a02ec0588f03002601a40c186c108963e84003871f24064c6411d807f21ea3e9211dc0b11e0600148f08f9108963e8492180d126863ea49e58fa3082636743a94007800a47847c880b11e0601a409d8f9503061b042258fa100a2001c3a580f11f36003c92180d10fda08d42cd812304763eac7d192f10c5a1c6c21793511f59001e0588f0308963e8400280bb002607c4003802f0ea60e447d14183801e02c478191e11f2201a47ce813b1f2a0de400280d100ae36946d1923b00460484091819d046a3e4c0f8920505061a8a034c00f23c23e4400280d101623c0c02b806906da090436086c705421c2c7ca819713d2048403e81828483001406880b11e0601ac18c800304810a861bc8f9c80d301a47cd800f23c23e440588f03004609040d28fa906321b04365923b0eaa0a847d19363107e3eb2150c00523c23e440d28fa9033a3e4c06080bb01623c0c00982a10d6e3e842da873c8d6f01441c8802f03e21fb42cd8d80854347847c881a51f5202c4781841f08520a847d04319800a47847c881971f2a06947d480d101623c0c3ba93391f424dcc2148fa305434f2c7d3424180d23e6c8f08f91016229047814069801e3e741bb8011004701f49b74011a3c23e4400280f11f2a065c06880c101623c0c02b8121248a1b0401c933904823e8420993f8801f47847c8800501a202c47818f9f0346003c7cd80f11f2a04ec01193bf001f001406880b11e06015c8f08f911f3e068c007928b257a048436080c105423e840088f99063a4e3452f8e550b3601a43a98d811f4500468f08f911f3e068c0588f0300ae0014068800f02421b041508fa1002200c401b81f99f2e07e400280bf017602c478180130486166c0178b4907223e947d18a0b1f5500468f08f911f3e068c0588f0300ae) (ReplayFast.packedGroup 6 0x13cc48b45718ae20bac33b8ae90c92139c7ab4a999dce2a623c7c5f90f1d35369808d4c920f37bc12d4895924a13ac48341d799fe2254356415f83ae057c0c5488d8f1608344464c478aba38542b2853f03c6033c1688c468b8b02f42e24faf809e06427d6c6150b753eae1e884e4982b30747fc8c149f5317b46b34fa787224bba7d2c5ed0d762f9a7d1cacf06e5258e2f6855d12c615927d0c05128b1239647285d712293e7e62085649f3b139c8aa4f9b88823b527ccc49f054a033a7cbcd5908713e5668284f912353e4e1df92ba915748344554f9185764bf241cc1e3107131461ac8c509f1b40142ba8f83835a478c0f34baf96664b445d7455f86e606fc2af4c17982e472a618c1e118623bc22afc9ef0abd3c268eb8f0918a92ab66ad84e092a717bc4a94a21955a4fa45104a41948202427abc4bb09c106164e081849eab2a949f48a1e9ea30e949dc42d585920b540674f4581be39a279ed19509c213140b74f0d9e1a119c2328fd09e1b43ec2358fd480bf017c232846b1e1905be0b7818e9e63388c1f04f27908608fc9814f1f84ba096478cc0ef00f137a69048de89e270c043b24f11a6a60642145d3530516096a6f8c2dd1be13c262e98c5a985b078461642a181d6028a00dc01b05413c1e00d8fc29c93006c72444c9803613226adc01b1ab5085600d821492c7006c4b14def803637ba18cc01b06311d1e00d87469da7006c7694a058036281241fc01b107d001e00d8006872f006c1cb4cb9803632e2034c01b00d13b7600d91b89be3006c6f84c5f8036317a516c01b14592d2600d8b48845b006c116484d80362132767c01b1db9293600d8a4c944f006c5134aed80362bb2766c01b284d28a600d8a289d97006c88e4e8380364bb2706c01b2615338600d8eca9947006c9344c6d803648ba165c01b0595313e00d8e829883006c7674c0380363832168c01b05a1217e00d916a819f006c067402f803600ba421c01b22ad20f67318c5c906b4e6c1734833990231042568c6c905f26bc18248018ce2384a3efc20d10bd1f0e33591608d6f0c9c96f4521a26a44c428b907288070ebc97c4323989e0c8c63a4311803614820fcc01b0d6d05be6018190818b0d040b7405f8f863c2200dc40300be1f7c06281f900360c442848800818b1f7c02f91eb0fbe0314a2b401b8fbe017c00d832919c207e602f87df065a515c3ef820703f2031402f87df259620d46518ce5107a2f8441948158a1a10f2237c38b08dd200e2f68e268fff214c18a47f9827604d46b247d99f7e14149de45f381fa17ca3e0c48307d51eee3a78795a512327a3c6c51508b117ce28a81548677087c5fe40658be6389a02fc1f900be1e543dd833b06561f0403287ff08061f642a2878c8f77017c3dd801b06561f7e3ca88428f771e540fc850910851e5676681f889db44b486885a1224907e69be94568187026c27640a9815201b202fc05f0f2902ee0cd81d080c7139c8ac40618f76414a02fc0631086017c3ef915909e6205202fd457018602ec030805f03f207b4281823c83f3018c421806100be3b340fc421189c6199c18940c58a12006a032c5050035018e3fc80c5018602ec031806100be0da40328699105e1f7c3ca81ed03962414108831d2079019606280c306d21fe4032806308061f641a88f0723921a046a388029e0f018c0309008938707744e14f0389824572770c66906863c7a646c23722590aa61548c8c98d3467c6348f8287970f2c4574eb98cb2141c75c4ea988ce151a6afc6270c5a43aa4c4ce5308931124964494d929a35544c48d5e8e831d0456583a915793a16a248ad69ce3020c0024e5d872210c406091929cb3039472c4af78a46125c57b4e5981c6420a72ad3ed024d391e24883ee9c83120423384b125320222150d15709c508ee150823a89931a6c33484c9098e00ba3bacfaf0eea11ac7d84e21890e18ac25b4e17a14642742d490809c2b15940d7855c9c1713ec48d4dfd8c4e18ac7ab4dafa0363d626d6c49908b5042e0b484c9021504ae072841d02552f2e03e8bca9b4b06cc19f92d281bb037402b8297092249126d1c0551da9367602c805b2095360610692aa9af3012c1f248b1a22232cc863488387f6220c08d88b09adb2d5445e84f316e101ae01a80db028201aa6b3c63b08f603ac6a74d5b8cce130c2628aed062913de53f891d18ba13dc6834d538cb619942de4d4f88f63e1c23b4d438182032c0f24d4189324d1a66dc50309c932c608b9292995b320c92f929092d73ee47e281771f75243e0a792d491670b5c1f348a7827a3c42393c8a712d5085610a8221005d0afe07082bf0e4e0752453c34d06b225b21b0c3611206046c4534885910a410408a811315a522164878885023622ca532c351069a2992153c2a7127932ae17592be984f403464d904497b3309c63b8bd8995324ac46f81c711051ea66a587a913c5323632d86530cc2199c9f94c7b82064b1a63cc6650cb619843339285246e3fb42de4aab832a2aaa63bc1cb15cd1fb60ca87ec98e7038c9874c6988224a6a22bc4571cb127a60cb89e88d7f121c35f4ae580522b92182c58106090b9e2c082e698cf140c55f4c5389123c4a228c46508a131362159394988717d46d64c1b89063cc25f3c5ed08ed2ed60698e70975700cc7fb4ba9827232a2593c177164d)) (q (ReplayFast.packedGroup 6 0x20c33c868d09ce157c051836104960c848e386ab0a6617e42e187231daa208c603436186c607a419091c71f9e421c2a9817925aa2e92190c01322d24aca13bc2770cf208e4346427796521e1c5914083965627d4597856b0bd209dc220808310ae2c820f1c1e30031082617c831483c715d480281ad059e043e5ff836a803313a400c8db70f56081c0f18209021e0c844aa915925ca398c1a884e7037e305c4af43218f5634a430b8eac821f13a400c8db70f56081c0f182090bd6043c31d82b30ba24bfc4f3420994d6254454389e483c700643d5820703c6466c4b941e389d200643d582071b6e322c2f5919b040e18ec1598db313f209ec5a1410f988a006627483610032043c53786790d1a139c19281e3152e4b449b58a850a66015476a8e8483c719e43468e631525043e00c84e906c2043c5374119a8861a32087c6790d1a078ca214019803226fc00c810f27d2251a087c97300330dd41b0843f097e0ba42cd862509d2101429d85db0eba456418484e70226043c08c8307232a0c9400c81f304120c841a88a18864b465492893c11c2a47ec1ad91d90cb2198c7d6401985d219e41928018897f13a41b081e306ea0ba433c843f0b361894202853b0bb61a343ae830909ce044c0878119064a0c1c8ca80190412224a00cc8f7125e24943cc89210a6a006425f91648a770ba433c83070b06132e574864886eb132c1b0843f0b36189427484050c7a176c5a58a0117161f8c3f08b2b0eda1cb433a82ef010648e43e9837515ce0dcc0c082b505720d540ac853b24c91f4e0df81c724a22dfa31ec9fb06c208348aa830709ce1914560858a89970d8421f84cb16d1078e16f850324a23854167863903c6289a265c9fb041a132c5438b4e8997083416f830d22aa044c273919511721edc9008447117d0d861b084cb15962b74536863d15223bc41a884e71f46239231ec56b05be18f233bc7b70d5518f631c85f90bc9132e1b084cb12e226c49f4894489970d843e983610996466c18681131175132e106863d13f10d862658361087e25844ab8a9909e621ba1b0c4cb14de0d849ff915886c30d8421f84cb0cee13cc56e9357114119de265944c86c3132c5378ef109d613cc56c84e715ba10fc274858506c22b5c273889f0c830d447d143619eae228444388a9131a020c623844706c20012265c641087e132c8cd843f0c8218f4265c96f12ee25ec26589408c832194320430b82360c2c4314641823619045b4443f89d210fc2f683c910ae11f496484392316468a21fd0f3087e19dc33c868d09ce258c44688e59522398c564488d887e19dc8cd843f0cee18f6174863c8cef3bc433a84e712c62d648b388ba887f10fc1d2867709b2139c2758963137918f64468308887f18f42748bef2592018c21f46778c7a19e443293df0d1a139c2758963115118f633b863d12a225dc4bd93e5128119de33b8a0113ca25042c2885a8cef18f44a8820d12ed18f62748677074a18f496486750d1a139c21f467790b62b7453a856b0f1d18f61d28bee8ba32adc31d82b304f5157e1e48857236a3f2a274c55f0b9a17442748c5a8abf157c62b85d18bb213a42e8855f1726288449a44e98abe13a431e88e5044e2ec433188eb0cee4cac3428fbc91d72cec475915909e6139c2708c4891cb18f42af8a5f187a315a31ec4e911ca15c62f5822714cd13ee346867916d513a62748a7f09f6157c4848ab118ae173433f8c7c89f713ec53f8aa489f729fc31e8a7f09d213ec33785eb2642157c59f8b3d167615c458544fb89d229fc2af8a5f09f6172459c4a5f8abe297c6384b3f843a198c8cd820717612ce659c867f85d219fc574c4bb043929fe2138ef0944319e4822463d8bde2ebc99082d722f113ee59d8a2118dd13a627484fb0c79242659d85cd167d13ee2af85d11de213bc27d89088c7b45642af8ae91675157e2af856d0c79289e30a80ce8c7b40dc31e855f1e1217bc6cb8bae8abf18f481b855f1e1229fc1138a271705217e5df87ff09c2131442f4a7f9ee6389c31e820714fd389e31e90370abe3c242bb8b8307b60f1c793821c8abf2c0c2af4a7fa3362a922afca7f1c4e139c3438f550c7a2ccc2af8be89eab3d5431e8bff175d3d5631e8c550c7a3d547b9c63d1665398e9b583510aa60dca53fca7f1c4f18f47314e0b8bea389a31ec63d0bb2382c2ec863d099d3c9e32c8f2697472e8c208841d1ee518f64729255084e17ac31985f90c7a1eaa2afc3510abd4126595897723862dfa472d04909f62392824d1590bae2da2822c4fb0d19410e625836aa07b4554103903d1705410626d811b14dd40f61d284d8a06f13a47784cb5875232d2815ca050b79406e61f8190a01303041724ff9854a097a457c3c5115d18f6103863c9fef01340c8463da2aa2b7431e868c9f9b15dc9b0839126052c061e785031f852ac655885cd28712ac655885d116013f0e7e18fcd09bd3fd61038fc29f9b130c2628fcc9fab0b4c94b4fd1822e4a9a7e6c229043200ba7e5d1a3086d3f0e2ca866309bd165e33a8597093e461242ec0cb093e21727dec4530d19266e413910a847308e460349279336070c0e389269acf206c02a478f9d6217b43c78d669f77172460548358d3a20d27dcd2510a0638546a18def24a218e43a986229f6340ac6634f57a5c630fc21f4ee79992) (q (ReplayFast.packedGroup 6 0x86400d4119814a14ec27440a58032174c5b480638cf21a3400c80630bd213a408c80630a0619e400c85d3047202946858feb23d214cc1a890a9181108e627482db0233018c8ac83250031018e08c806309d1046608c863c80c70f3c0318fc2823313a408c80a50472006433c8b010d1a139c2b68685103a46f440b8acf10a108e62748b01003217347739158823313a411c944e8033006408c801916de0f4c274801905f20b6c9938d171a1a2b7c2b58ae91ef90be62748b0107a50b6e2818aac850f0c9c0f092971e020c8416982dd005600842fb80a1253a48540c642398cca0be417d8e830409087614391fe82333e5426740a589d2046410e80a5160250dc3208ac4843b029435c8787014b0b6c11c85d30b9a029408c84e900321a145808cdb272227545c483a50792111410e8cbd097613046938d4d13da457a16dc2390ba6029408c84e90a063eac3428b0119b62da410e919b0b2e210c1038431047e097412d832f06fa159211cc019023213a405293271602132c34340a5814a08e42e682db16ba02d422242db8b9a0474462886510fd08e600c823916c224341fd84448473006499380a505b61a342798935047224e216dc019264e4f7c463423985d20b6c34640a589d602944d684f310f50296275830b0ada13a46db8375014a08e42af844507a613ac273811911021f2c2ae455f91762d0c4fc81131ce108e608d84f3000a111411c44eb861615b42748db706ea02942759159207a25c2275d22509d6456411c800489d7489408d867687a7006417184ce86eb08a41e9430b8c36174c3c5830b0c360c962e98fb086173bac00c91590abd0b8e66684f312350466171943702310b8e18585d10b9a13a419282e30cfe0f3c324432585c613a418583cf0aee16541038f9d1f850b8e2e885d3137e3bc42e885d305c619d45bf430b86160c94a26430b8c7a0c2c1b4c36909d62d52185c97306ea17442e6879906162d623ccd2251b8e22ea33fc3cf1b6e17c48d7847d1ab210e462192c88ba3006456f85d10cfd1e1e00c8ade8c9319245c0876d895a2d3235cc5d315b114ee273853a8d0f00645b7467f803219fc00c922522b2231a33fd15912f919de8ac88ba8c93456417484e71fea0c1a320d13f0d1918f6342823b22b10c2e18584eb16cd0c2e820830b074a081c5c18b6a8c3700645b78adf088a0fec4e288651219132e26592af1389132e1748939126215ac26545e98ba617a22e8c0191f290dd600c83750c36174c8ac85d08c3700641ba84ce8bd7344c2e48d0c8bd30b8c67f45d196fe2d6c53a8dc712ed133e00c84ce8b2f196425088428b070ba458e457591860d4446d455f96c2174c5ad4375a2b6174c2ba401992a600620b3c16706ea14b43338b9086eb059c2974361a46e096a094c0550a59006600c81290bd6165c274812906c232841e793ba86d323042798b58869f33dc29a8d0082530dd41a7801909d21a142af8c672782140c9288fab1c2a46f42998aad065e17a42c18165241213d41ad91d9019a127c21e83690c72093432081290ba230246a683511a8d17469b58fba8abf0dd41a7801909d2024477884e70abe186c2e8434f86ea00641a78c311de2139c31e45e98d0a17a4512434f80320d3c778464196d617245b445e9962e172458c437580320dd42f485eb0b2f165c31945e986ea13a400c85e91f723bc4273801906ea17a431ec63d0b9230247d18351187a2e2a31ec4e70c92190431e464996ba13cc991463d980213cc46e45e986ea3bc427382df0c7217e435c855c86eb13a41b08ef109ce0dd429dc3cf1f850dd6778801906c20dd431e853b0b9217a47db8a4f0c12110429993d51daa305229dc53b11ba13e460f453b86a2249c1b9437580323bc4274863d06ea0d8429d85c90c92272c5778675a55e2492324c4f9115619fc497453b8c7a34241ba864909f214ec57846498a7622b231ed32309f22e042e48b7e8c374d34433434f869e17242ba45e98bd22164612410b85fe042a2f4d0491a76398c6124575965a22521bac575064e40140d6836b00ee079a1b5c2df03af098412f861b055a0dfa00cc4e900320dd40eb850306d5160e55986671f263b320ebc3751de2139c55684e906ea3bc400c8c8b0bd202442738687288618f4955919509c212ec64c8583162e075a31ecbc516224fa450445e989d20dd477884e70abe006404881dd0ba313949468f3c897f0844189843f87a20efc5264321862e0894190437580320d842748ef109ce0dae1678f9f0c2a0fdc7bf43619de20c96342823a86432934189427785be273c1c381ad059e0daa0eec0bf017a03040ee836b107d078e1de80a387ea10e2041ca050b81006600c925509d2020c0f186851de2139c19084e90d0a028c40b408384ee020c1b08975241a21c213bc1e3010625b44cb916910e5020e041827709d21a1477884e706433e8c1a880a31ad909de04181e309d21a1405188171de1028e281832481071a1400c84e901060bdc0518ef109ce08ec2af836106420d1c1a2814b16ce13e474a8239a64a22e2051c1e30106028c33c868d09ce08e400c8bfd042e08947674083810609dc1b0d2ff05661edc9ea42778106078c778827706430dcc8e181c3118109de00984f91629020e0f184e90106028c33c83210ced028e594920d116d020e13b82b305c2) (ReplayFast.packedGroup 6 0x9da11ec6650cb60fd42dd91dd107e09141bf42278c021aaa0afd2012812178a0a6cf01252e07840a681bb0ac101861938b7900c20b7c77789cf10ce3e32030c11d064e0c4c32d91c905f63a8c10f8225149a1994330866716f219c426580610f561ac41138d89047a12fc286823b02be0b341cc87cb0a5220f42fd8019228d0b3616688590a510b365af945f02de1a8c1de83a2847b01841938b79023a3a8c1898225149a089c35884cb0cb647243338f831b4a08f41cc8531102e094c929837b17ea00644138d1b26ee24da11ec32716f2205c193811d1d460c4c32d91c904a6205421f8438844f1eac332865b07ea4e2a030c32709960474189865b23923a8c1128a4d044e12fc286843b00c20fcc349415f859a0b7412980cf047a057c42b469386fe094c4db40618a1a0dfc122806088770fd48ee824908790186129843b047a0efc11d8061127e44321bdc36d04a60dec2a1885f104e3fbc7c590a10d2641da433c1dd0f5601a431c43a388e60e8a42fcf65211e04ec82b4859872610da42bc543133520f65f292d1173518fe31f8210900336bc82646f7996a339a375ca5b0baa298a23ec69b0d3e01047b0847c84ef09dc5cc46dd8d3a4bdc36e883f258518fe42b83e28aff107c88a457b8a2e3e12236cc2705b7050477b421185b6109c10843c58d362f4a194c3dd06510c2e9969249205d0b6e108841b08523dea143c02b07c50476193846d023908b60dd8922823b18fc1438e9f0af60c2c193811d078a08b208ec327099608f42bd8ea300a20c2c19382db07c60e4408e876f10c90c2e2bd857f10be114c193830b10b220f22bfcaad07b915ee2728453042220f2194c2111e1220ca108c57f083a107c7c4411d823a18fc143411d9d3e047458182110ffe1bdc27042119606047422983dd0dd6200208ec867023a0a1c19482110af6142a143c11d0a1e0a1c2884867823a0c9c0f591bd01221f8c5d7411d864e0472401cc9b1e5d1bde32f84c300a2200c1f046b791da238c25688e6823b0474236c6f705ba03b41c343c790ce24ac25588f4823b047418b427793c22f8c4878d34823b11b41e3900505be04745f5827704bd190e3218f4e8b5f04dc827427785be401410b86710d2e09dc17b86970b5e18e21e3c6b708da21cc02883130cc2293416d929d078e17da439c21108d921be49e85d51265219e25484af11f904fe861813f208d219678488ee90c7218c2cf85a12211218e85f859d2191190e20990be88db11b4751457fa26610ac7bb446d88da15fc12a919d1ddd15fe193857f08da0b7c5ff825f0c72190c3b78bae8c8716dc930457f88da143c19492cb06d511b62bf832708da18fc2878643221911f623e845c8aff15fc34284530a1e0064193910c90b30f7c42bc3910edd210e05f80c903cd09f611b86192295082e13e820a907f0ac48214823806a00cc002481d974631a240bc3871f060dfa3f3cdfd1f1d1f8e3f1842b083a3d6a3f1cf65083e43fa37bd257062d0f0e53986f685b70f0c16d47e183e6083c88f47cb9abe452c31590e88def3d9420991068c7f0ca437b45fb8c7e34122bfc57f09ce3a7c229457f8afe31742fd857f10761f2c2ea8d0e8f97333c98a8d0e8bf715fc287832719e224f44f18115204515fe194857f0bf64b2c30c917122220ca49658ce518aa171c62b45fb8afe0ca49d98ce50c321f2c2fd85d50b9e34222fdd1111b0617ec68447d38b9e24b23e5c619198e17542fe91108aff316c66693b319ca344c2bf8d0c8f5f12a466047ab819a4ab2358c1bb0d62048a3ccd10921921684888464390762532190ca730641161e1d685870c8613523c3c3591da11db606089b685b70b6c1894761838a285a3a3c1c30c811b668c480548d7349d43f388d48d1b18243ed4687852a32ea1fdc88307f6243233fce1503c919e63a98c4e8cef49f461c81ab0ac119d66ad84e2899f4ff4267415b826249f4081815a8c9337842b04641933a072c4e844d989b24a8c3d78c1c85b7199c16d463d8d3a290230dc0e51c4114ee3298c7889d7101429d44e981c613aa0d9c0e309d103160d980c48bd300ac57245798af222ba154c33d05510bf626182fc8ba31a7c36c828e877300dc1dc459983421d822cbc01f0e8d157e07093b48023066c008453b8856449a27dcee71a2913e60748ffa89d7120c69b44e983362772116c22d062d13664cc887d0396272a267cbbb12bd0c8687f8407220d0a1e41d8327064215ec14344cb82620bec18942c9851e0b2413743d39fda170a190cd5b05fa0c821b4c09700a50c965c38258862348f4784430b844a0c5a17cc66705fa0b6e1eb8a4c8473139c2b2823a840b47b421c411d864e199c26284c30621046600c91d6814b1a2c33c941f09f222f2031c84323f5006627480190b9a029403181191602081411c8b5d14ee04744624239847213a40528119040a018c58082da847304642748063014a2c0411c420580c604642748019014a1734580820516ba231427984fa840b13a403180a502322c0410282398d0a35b208cc0190b9a018c08c823905f22d745c08a771fa2231217cc063023208e4052836905b71a34a1b903d16a908e603184e90032173405282391702089c2cc876c8473046403180a506d208162bb8205074a13645aa41198032173408c84fb014a13a41e78b8306ea)))) (q (q (ReplayFast.packedGroup 6 0x464508410f80be254c18b832b04120464087806106c6017c14d82b102ea0b8c2f682f716a61fa458f87eb171e281c5cc8373038207241b887db066a3a4415a860b05ea111c916833885ef4b4418b820906560bc608c8bc885c74a7436d82570c750ac614d810f062e0cac08c82b10b6a25fa158c3170656082408c806118ca0b8a14dc317065604641048061056108d658a932e84130cec1044225893e1572104c225046a0ccc0668fb31d5a082211ac31700be087c18b805f2792089410486fd1f66018c483422580be254c02f82250c2e3ab45fe422580be0c5c5fe821f84a218e2031c0c904d1017e18b832b0232346c030821f062e0cac2c3805f00c20c5c1958119043e28442b68063044a491c3068a06844b17f49238a60843f514402f410f80c20c5c19586f480bf018418b832b00be046411b810f1422087c8ef8d5c843f017c0308119062e0cac11b810f06c6284430c8225043e15fa112c1190cfd087e2e3912c821f018418b832b00be0cec08c8237021e357461a93a91735043e0878119046e046410f85c7044a29a4465422582fe30ca10fcc2f1aba2e545188a5c842f17342f5415f8232343a02fc061062e0cac08c805f02bd042e91b83d280bf0cec02f406382322cc49688bac80bf018418b832b0232057c18b82f7061e091c1288255044a085c103821f065601843bb8fb324123ab406482ab0b860fd4576810b021215340b085c3234602fc08c8753013a018c2178479193a017c1858a8f0ee9018e08781190652137c03183a5046a4934188423582322bcc60882f1046a0a6c18a42f182320bc421d43298232158c0f4823b15e62d1c1789148862b1ea41b942f797fa018418b832b0232057e508815e821f04640878b8f27aa30a2171c98f11a216d45d642cd8616017c09b8774847b0b8c68d421f862e0cac030823d001e046430c8531046e0bdc5fe903904aa087c3bb843f059a3e3a189c46d05f348240c542cda41204dc833427d9ee2107c88c423d862e08f412a827c847b08f410f827d97fa0c4a11ec317065601841668119047a0d8c50892eb0db619c418a82f9155108f611e8119062e0cac1668aad09ce135413e82e709ee31d2166c23d00c20c5c19582cd023228441b18baf0a1e114c19444d5862e046433a832b07463172166c06102320c5c195845305ce296c1668512862714ec18a42cd8f3e30a211ec06104fa08f4166821f06261ffc18a865b0cca18fc2f3938b243e2172188cdbb18650b3613e823d06220c5c1958061059a0c4c27b92eb047a0c4c18b827d00c20cac18882cd09ee0d8c50886db09aa18fc91b825b0b86487c42e931e8c7f4f2c8c38e7c89ef0c5c34e8bfd09aa085c1238fb31cfa261a189c061062e0cac18882cd04fa08f440e877d0626464a166cc8117da2d0452c8c7e859308fc12d423d847a0f7427b8317059a087c2fa8597062a0d84164824b009e1f348ee42cd89ee0c5c19583110a1e018418b832b059a18fc2ecc01f04d908f603084f706c60c5c1958311047a0b32289cd57248e30a227bc31706560c445fe822500c20b34287863e89df04ec7b444d58ce213843b786590cce47543b2423d89de143c229823c8747143c10843138936461a087c10f1aad0bc649d85fd12790b36189886484fb0c5c19582cd0a22003c27b811904f90b3618b8061059a095412782f126a60c546a98191189636f2178c061062e0cac166825517fa0bc418a851110a50bc60f48baf06c61e8428984ef212644a426c82f107450b3618b832b104e0b32236c46d10063c82178c2f10bb2175c5ec8d3c85b73dc416d9096874717543d443299eda10ac89442cd862e0cac03082cd06c62ebc08c84d5142220f42ea883a859b0c5c19587a10a260ca4030867105ee28dc5fe821f040e07a428987a102321ddc90483a3168e0bc416689328747219478489a317da2d041d192e4904f144455647dda4c218ca393ced5104d14c630c811906c614c2277c72705f61f74277483f907e0d641a88b9c907f2c341a68b209077144c3d091288a63284429847dd822a004a18bcb79062d10fe21f88c906a2238237bc7dd0ded20ce0668d2a863f4d3c18f459d8b3e167486548179fba11ac88c44d597b64b445c744d189b6134426a4815806e3d123e5c0bf0182188218bd2df062d1bd608c8c10862f0c5c10b826c85cb0a9417244c9804200b4264845c8d071a0c1ac86f517411ac65c8854a8d273dc420991228a63003c64644ef962e0bec27783ad09b5132e265853119d119fe5ed8d57185227dc6a84587823208dc50891df0afd13be50884ef05f515fe08c8237185e4f545ca453187520eb465b44cb87560eb464744bfa29e20ca22bc67f0ac910fe49e8ed1126d057e08c815f1a3510ee50186aa877b1ab48e383bc87e719f41dec67b16d50e8e0e281c318450dee2e3893c85e30bc44374327968a0d445f8431393460c4c2da8bec86273c245f6835116810bee50e8a1485e317642eb893085bb046448e42cd8b0e4aa448542b191a22324178811900260cd44684277819a402211ec57f1ed9057e501814da3d23462087c5fd1aa901861938061139e3bbc0d682df0c720ac40874061864e018441c811d0ce220ec96f831706262de411286610cb629340a691c9013a08f455483bd08ae11e42208399086e139c778823702be) (q (ReplayFast.packedGroup 6 0x186c7a780ef011702cc85c406b8c0e1214443886f1e9e03bc85c829521761d9c3a7874d25124a7c0358c9f218101ae06880bf10e6320c85281fb1d5a3fb4138834100d6022a439c46308d636b41c990bc90df066c242888701a2030430d874f0ec612c4231846708d6430485e8893268d186e443886e8c0f432430d90b901de3d3c078907d00ba221c43986070fae1d3c437d2b510dd21ce83e807b110e004436088728c3701ec02e8485110e034414b861b0e9604845e5832b834a2202059c62d218d000e07580e704bd000686284850002000c860839901663f2407380eb1e9e42e414b876721921d3c6d692b508e20caa059d0c5090a221c05986d10dae4ad43aa8767217203c4077887281674314000800321820e640598f4f01de03b485c907d052e43246d6846310cd02ce0598485110e034445390b901e241f4808814102fa375c5da48a7910e1d9c3a780c5a56a2eaa035c17920dd000e24280030e9e1d3495a8ee3253e01ac85c80eb01e23f2483e846710cd01ae4438295217601ac7e480c5217a2eac72e8f4e818b38a45be85150a2e05d4062906e80d7039c0748f4f20fa01ac808432b889642f2001c88701a212c42338fc901d60cac85c4001a18a121444380011f92039c07580e921720cac7a7805720fa121444380d10e96000c5e58905113f4824837400380ae1d3c3a592b50022000c0364767910e0caa000d0c5090a221c068807b0002411c02c81a5024249943a587670962118c23390c122da224e28a853c80034314242888701a2030405f800120fa03b44a58f4f217200cc03786cb0eaa0cae9bf90c6815f3d3c0198485110e4332000c07b218a121444380bf015e004402b80011e9e03bc85c889321820cac44ac27104e63ab4852489380ae3d3c03b8714815f221c06880c10d821d2c258846b08ce42f48608e7d0e2a430c2188f4f006602ba443c0c1080a221c861841b081e42f46d490be911b016482348878182221c863841d1cfa42f2443d0bf0822431a441d313032a065c440d06f10ff482482348739e9e41f4437c85f1769219e251901090cb41f47a7885f8282404242ecdf91bee1a8a42cc351044d215e30c911086534ecc0f58fff0c320ca2429c07500a51d0e2de85c1093a1d0a426c6810a1d19063208ca8907b1a745de91da899706fc26540c3a5fa0acc8fb80c2907704644424685918222e425688c68923149c66f445982f600ec07c807d00ba124414b86ef26261c0494f8155010e14542318458865f13741f140a58d0a02941974823990a20da403c6270965200e5cd80a517191ffe28a85428463200c4038be90ffe3154622823118ae316c3008b3718b1201e3ff8c550462315c40385f90c023f7c62d47ff90461ffa413c6fd0f69208e4118be918b2046462e8fff068e08c462b8609259e1aaa411cc590462315c30492cf24822cca401c05f154908c640182310bf24ecc5f48807a7aa2cca118c2311007046462e423198b24ecc5f4823118b6296459942318462315402f8aa522721ffe50f820d0ffd08c69d98be90d02017c55285770b7a2ccc11893ee8fff466c59942af88261faa0b7c65902de46fa115d0b721623d2c85a8b07214d05be32c8fbf269e130c33386630cbe19bc28393030eca16ec15786591f7e4d3c0f484c50982063c0b78e490c7a487a10dc22b043600ba3f5c82300d91d1e02e807f09124a2a320c641038a1d1c61047e99ebe3d8c28b8f328fb7017c19747d383f6017c11747cd932619747fe47af841a1eba3e5c36300811f1e78991928d6b19b435a47af80be29f23d4c48108ca26023d0c40711691e7e07291f51b1a09c42318c3e867f0cfc913448fa49648c424792e108991dde5a5835117ed1dd69a787cb21ce188235bcb471fe21adc56881431e451ade7f888a71e291a3e69f891284fb09f4215841d1ed1182e30587648d1310ac2088f6a850f0074143467f88020ffc0608d7c864b4bac192467580520074117463fa17e123c862460d87f6180405a460b89361582187c9a1061e27422fdc69b0f8517ae6ac880b08ed0a8696482a127e209822e6d1cf13c516d63e988e88b57070c4de4589969211ea2c3c20d10950cde4a781131135053e0a7833687a30f442714583875a2ad22bfce2d07ba207225fc4bf1a961ebc640457184ca00ba289c20d0a25153697a8adc8a773e5c23b40d581aa380a052c019014914c628191bc8a274c5c2c444f7a4420e0226ac6551c7d0296347832309ce46f405244cb95f20cda21dd07503150f1e89185a9219d0c8e00c805f08760f1c26592b106462d52265d2b112e221c4279868e888f0bac2c1443f8d8601c221dc68f1ea2458a1e9c05f14dd0f1ea1b868a83f3007c0fc428d9d724742145c28d05150ee602f8d7086ff4b9c770433b81c6383a19cc42507710cd6744818c86030c0499f42d185a221341bf433389323102195c0d91c810ca616989de8647046c9cc42bf852a0dbc15f420f83e6083c403421d869e18042fd404d809a087218bd2c104b50c5634489b68623132c191430f895e12ac4d342f79f6a3f8c00242f58b0a343a171cd1b1a1e171c68a42b58f8e400479d813720750ac609a8f2885370f1c35b42099bde38b2030c1cb00c107262b485aa83831804534410f8ba617aa030c1c31291017e02f857100c20c5c104810f0656) (ReplayFast.packedGroup 6 0x4314443870d0eaa1f5c3538625243e4322012c003218a121400080d101ce03ac0748f4f217241f402b802518f642ec1b7829503661c145e5889e804b000c86280e920fa155407380d1208e24143fd8709256a0cea001c001110e034409f907d0b5a021485e813d1e9e186c87e80390d821b0c36380b9253e1c2c082906f00062df401281d11f92153c0759199217214541b78155217603f42af4003815e000a082c085217a04f430d8f4f21fa1b043a28105000202f4083816d1c3e1162057c13f015e41f209ec13f20fa039c7e480af010a42f40738fc9020a000409f907d0b5a2df436680b9027a31ec6d28a2f208e17cc837413d81de42e4082813f20fa42ec1c2836f1329041609f8105027a039c0c6413d820a41bc0ba8085217a000409f907d0b5a221c0688f4f0c3643f401c8e1d0d821b1c0128fc901721c2c07581d12172153c1b791992176145463d815501fa411a082c175010a42f40828f4f0c363874001410582ea021485e8001027e41f42d686650cb6221c06880bd1cee39e407780e721723f2401f846b16fa12e436986d50dae1c2c92787550d7e432441190bb06de0a540e982c3094e04144468b08810b000409f907d0b5a221c06881571e9e03bc07390b91f9201ec09e90c3279610d485f805d090602bc0a29011031200ec25c80850d9a0e7c09090bb052e20dc8644145827e41f40ab8f4f01ce3f2409e90c3015e10d40778001110e07f463d9047028a21d20fed0b920fa42ec1c28990827b055c7a780e71f9204fc83e80af02ae3d3c154813d027e41f400085ad1b621c1c94f855702ae3d3c0738fc901de42e40688dff010e07f42338393218116b60cc81972176157e63d90468553039c7e4803b202104f609f907d0002199432d80bd1cee39e409e8105208d055e09f907d00ce186c3779047032e055c861855706761b1c38586a5015e16b47e44157827e41f40338001279642fc0ab8203055201fc03e90c120de041c00342a98002157c15490ba8abf019c09f907d279642fc0ab80eb2172120c30d80570abe1b0419d46ef8002040c98d461b827e0004332865b017a39dc73c8105120904fe00086650cb602f473b8e7901da3d3c30d813f217a030405f80bd189e3f240768f4f0dde118c2338d2f218107f600080bf04e209cc85281fd00a23b3413346ef910e2ed4361929f0066034494a808709721c04837413f818202fc05e8c4f1f9203b47a7813f20de1bbc70e870182f64042377c0bd01da3d3c00086650cb639dc73c861b820a022c823413f817a02fc0608c4f1f9211ac0768f4f110e12e42a392950d9a04fc3a2855b2332389422cc51508b104fe904813e89730004332865b0cce02fc73b827106fd116671490c086773d3c443933a828b02cc076806b20f902ce7a7808b826e4042035c1352021000600181450182000405f80b320fa328c85c808b1e9e221c03588952529073e24090c0828b0004231861a80d7022c7a7806b2186051480841799cee39e435140b381163d3c019806b2186000444385570466051c36186c7253e1c2c555906f016642f4433846308ce073a059c08b1e9e01ac8618033110e08cc361929f08d6219a045c0e701da3f2483e808b015f05f4808408b81ce3f2404590bd08d601ac86180ed20fa155c07790b9110e03445be86d70eaa02cc25c408b8116397485f408b81ce3f2403d80ed20fa03bc85c806b21860004068808b217a02bc231846721820e4c77e84910a2a41bc0bc81950676055407a80fd2636411a19dc48300ba155c381870101721d54377870518e60adc0e940af81da41f403590c309d21d3494f80e71f9203b4433907c811703b483e80e71f9211ac274874f25123292035c0d1015e42fc0458fc900d603bc07690b920fa116485e846b218e18b419d87a088b301ac076907d01de42e40458fc9015e42fc00080d101821d9c231846721820e4c248906f032a404422c887321911d9e035808b1f9202bc85f800101da41f4241888701a217142a7833b096101ae0458fc9015e42fc2418001018202fc7a7815720fa328c85c806b08c600040458fc90c37119c860846b1a5e42f20abcfc91e9e120c44380d1037e186c07988650da21bfc384874f05662ed43608767217a055c2588aab08c6119c1a5d06f039f3c5c860415780f6120c02e80d10a9e466428a886708ce4304293906f02f206540e7815702420d2c1b84767976a148e3608123a462306a045c88701ce03a47a7907d10ca4cec00080af217e03a483e80eb2172120c44380d101821b24365924f0eaa022c25b854f0fe6048c85d408b81d6022a1cfc34706de157c1c287f6815f02bc001c0031f9102be0608001218e4f2c85e888701a211ac05790b901e2148c30390c9073e35648608cf90c4a45ba303c487100d0e7e85e846b0002221c0688e771cf238bc1cf90c1090212c42d9c54f0b89148e83e833b8e9a4a7c43340af80024f2c85e846b010239e473b80c1218e221c159862d015e10cc7a780f300d6156c8bf8773090e43048648d590a4638ba057cde10eca316c2d9863880d7221c06890c7175618b49194001800243142aa907d01da03c412f4001a18a000485f80031f9201ac83e80ed067602bc860433b81da3d3c0198485110e3fa4060846308d6505c85e406b80f60174242888701a2066c035833b2516))) (q (ReplayFast.packedGroup 6 0x4dfc231846b217201347e442418196000473f402583ee42f42a780250ab6431424281fd1e9e10cc28792cb0cfd07f600b90fd03f61b2c860875526622602012c1f7217a404400b907d004a3d3c87e86c1249649f43c19046804b10cc38a8241208e07f4904849b0049090685e90c108ca120403f80e30a9e404400b800100b2065c7878fc9131205d43fd8d910e0e1c341488ee30eaa033c22884b5093a17fc8644213a6a63f220fec4331c0907ee87e8dd30f5107de80890bd2186134c00b890083df430c0edc421218d00e601c823283a7125c66f934b08c63f2406c84b082d7005c20284311e9e037c0b541cf88c611c40e784b0817710ac863403381a6005c5da80330d8e431438580ba824f065c3fd81270e0906f6218807883672ed40698e1a83130a4406740719e9e005c0384127a462492c1f58015024d05ae2318471218212046ee403381c6005c0198bb50d861b1c94f870b010e48fc55584630695055e0008023052a432460190ba828b3d3c00b8bdc8287109c8634139889211e2082c8f711fe172447c40c58aae154483e91a5218902ce1c5873b25121c443a78045214a094c85c80e50c5a1e82035c5c906f50136026825c802f0004082806b20fa031400b813903c9005e082801701664d4c729869918ce017c41d9010816701ac059907c82730314082801700d641f473b8e7903b604e47a7814310ee404400e8137025e411a0a1ce791cee005c09ec2850d4504e672991612591031608280c5217e017400b806b20fa00040f381e9032606a40d781ad06da41bc86290bb00fa04e49648e1904e21a1c85c413980d641f4000810503ce02ce0d580b2820b01ac83e9011027a031485f805d0002005c035907d2022041482381392186000c85e838b008e061c837807d26a6101407c80d10086431c0ba8c1b0e7648e438886b3246a01141db856f05e607da09fc0190bb9031600b806b20fa03149a984332186404409c8122827b3d3c09b81238266411a062c105016702cc8234017820a411c00b80c52185005e00b90bd020a411c00080030165041603580fd826641f2073c2a5093206f2062c139202102168ad91771a35012606c8c36802f005c013c41d218d005e7e4801700920acc7a7846b08961b0c94f8547004e09d2024c0171e9e42e47e480c508d61b443a7854719061afc13890a51542432200bcfc908d600fc0428049214a4044863858501fa039c85c8c831e161b4400b81ee81cf11ac01f806b20fa048c0738105217e1ccc21983bb09a6430a07ed0c70b0a11ac01f806b20fa00043da8123020a1c4c399804501fa0eea082c46b01b201ac83e86d10e9e2df4258817502f6153c120906e81cf11ac01f838b01ce0eda044c12d208d021600080791f9211ac01f80d9218e021412990a50b0a022486486270c0e1d3c94487330ed22a341dd85df217e13cc21990c2811301ac83e90c7000201e404281231f92094c852808920de1614033846b007e317c862810508d60364368874f16fa12c40bd85510291048e24384852192317c862408980d641f400081a9011211fc24382d51bde37c417290c88113431c2c2846b007e03640448b7d0da204163898733008a0eec80880fd802e045c109408980d641f40d4800102ea079c2a784b10e9e4044399811507750216863805f1f9211ac01f83a501b201ac83e800121720964316808520de06a407e84b30e9a4a7c5be808902ea09c40f38cdb0fa60f9c1fd901081fb120c2408485217e4304077d35f21890216316846b01b201ac83e8001010a04ac35f84b32182432424290c505560c62042c74d253e1c045be406b810a01ac82340e782461cba068c00108c6028493c828104b102be03e90c721720964316879f09660a543a690bb247207ec1408d752365022e2358736810b482442f8f4f2022050c8618c39004b0004098801d00f210cc85f805d0906038c8638405005600a400190bd20de40440bb8195218a15540578fc9004a49fc85d402580fa0d1c7f390b9053e09fc8d48a2d04cd000e21a804b1e3e094c3da4001810a022c7e480e710ca022c7e480e71e9e015c07590b900064314042907d0336155401284850002221c06880bd01de09c499d82bf0d821b1c36590bb0e161d5419f81d50fae41bc15b8bca81df022c7e480e71e9e015c07590b900064314042907d0336155424280010cca196c33380d1017e39dc101826706fe0cf483790bb00fa0dbc6e8408ba022000c862808520fa1554242888701a200ec0be80af217a022c5f9808681170094060846308ce4d1c86040858006431400080c1017a02fc6278fc92022021437f808b04e212e483781a10406099c0bd80f91ae9022e04286d1017a02fc0608c4f1f9203b47a78033004a03447218ea9011242f48608463268d021680880bd017e03046278fc901da3d3c0008887256a2ed409b80fd208d009600180010cce1454295802502ea000405e8107068605aa012c001110e00947e4808520fa03b47a780ef01fa411c0828f25011641ba082c0c50dfd022e0768f4f110e12e4045877a81fb040c09640ef800643140d0832a810b000c8628485000215540cd8085217631ec823853d0ec64974074c783202102be2358bf316f9021600190c5033615540df800101a202f404281d103660dbc85c80ef120a040c09740858006) (q (ReplayFast.packedGroup 6 0x5d46c286e5017202ac83e845d0bd214540aa819d011102ae80890c3001a41bc07c81950e3d0046415872f24623292006c00d218a00440ba82ae8023430c0698fc9001a431424b8527269642f480880170022411c07b8d850dca48c4652935f217d004600690c502024c6a006c0d31f92430c2209011002e154413a82a9030e41f40cd80ab01c6074438487050e1a49743ad87551752411c0d8800d217a11c40c187d70176116a006c0e30aa2005c0cd81d10e1a1d54384875b0dd21c1422090110002106c3f887d70016003405d818900210aa613a80d31f9201248619011002e394c23890bd09ca134c43c427581a63f2402490c30aa21214808801702ea394c2318471217a010c269841b04ea12c43a787330eb60eec191850084eb034c7e4817500924b24133c0e5028709fc85c40499e9e037c02440ab8aa6404400b838907260e6485e90bf09a6102405540d3a022034c0d9907c81a7404406980efa0de05ec00a40d381de050c86285271e9e430c13390bf082e125c069801502ea2b8c8bf82b3208d099e0778143218a3d3c133935f20dd099e1cc901102f6184c16a40ef85520bcc85e849520220054235817502f641bc133904701de036424282748553430c85f840f217e430c8088017002a03640ba817b20de099c82382b3066243142a882a88567404400b854f05524314157c5271c3e00ac8c442a981ee120c0d2848f1caa1d2c3ab84b719ba13fa133cae30aba45ea0e9d011036705f400a41439e9e034c02440bba46215448608017092a126485f90c90c4e391c2d2868b09fd012686185511e9e10a400b9011006a01b43638731023213fa019c273052e18a454a4015a022022c00a90110076005c01990c302860e4c0c180491e9e06cc5da84630d861b9c08f84cd01760974028843d07bd02ee808803b002e00cc8618143030601247a793310365012600a814305e60122042c393094a45b2024c0150066430c0a18183202200ec00b804908c6021408f86ed0ebe34bc862855109f9021605d8033028600541c9804908c6021486381d30c4e36b486441d3a17e120c01990c30286060c06c8017096e1d3c3ad801909fd021626690c30a9e12b40424049a17e120c01990c30286060c06c90110076000404380490da21b5c9448755096213a42a8907d218a0fbc18c90c70c5a218c15290b88307103c30990be828700cc86180d9202200ec00b90c108ce021c36886e9023e050c00a8017202200ec86190c108ce060c7a7804b099a020473690bf072210c41f18db507bd060e21481b280670364808803b002e060c7a7803321822f5c91f403383063d3c273801501b2404401d8081002e0aac85f8643055e06cc36086c30d96492c05c86e70eaa047c019907d0552074c862844d0245074e00b80d901020aac85f82af0d961d5424183930ab6074c71282668553118c15590bf072612b4159881b218900ce8088015074a0aa401990c50a9e38947a98b2720dd060e15f8015a17a009c85e80171c3a3d3c808818321860054266832b217e10cc012850a86572df436882e5a512306a161d011011703dc07c8880802b2df436886e901b200ec0458015023d060e5be86d10dd203642698d85002a022a05dc0d9202200ec00b80bb21860b0c85e841b09a62df404586d1002a060a161c0bb21861894808803b05864304233848102860122161c2c3072202ec8618625202200ec00b861305ca43142a8848500924bec2318f4f22da012c21884a485cb0b0c30980bb21860b9483e855700663d3c179c4310e290b9616186130722000418c82d51e9e10c416791a085ab404401d8017176a06cc231916d0922099e28a826720dd0b0e05d90c30c4a0364808803b0102005c85f840f09060124231846721820e4c161907d05aa124457b8efd20de138428a82e51e9e099c15742e587261f3c6bc42d5a17e120c861840f0c4a005c8628551096e1d2c24781228587120c808803b081e012423390c108c6036400b855718e61d4438581d11556066c8378491218902ee05d862501b2404401d8081058642fc21987152182119c24080870dae1d5425a82d50e1e4f2c83e855521890b562198715002e11e447942c38c4a404401d8483058642f4235840700910b0e05d82bf8002000a05dc62501b2404401d80171e9e387485e80bb176a06cc36086cb08c6119c05c875521820aac85f8483096e153c15990c51c4a3bf48378515164e099c83e42b3802e1f5c247812320f90aae2178714817702ec7a742a9a02205f42aa803284eb01ec8088017000203dc0d292190efe0a443788e49253e128c83e4267a02205ec07c86c10172055400081a1033e431485d84971c190966247887e8483038476441f7994e0f646c241ab88ea0f72012c001004a06ac0dec04b037906ae01283910a9e404400b8f4f006a037c0d59193019611fc863842b1dda07da0d5cf4f01be404401a854f002e0004202842f00da431c36086c70d96492c3858755035607dc23f8487019e3fe486441f7800212dc9bf8627217214e486441aba186153c808804d218a158c5d481ab208d01368088017037206bc0da904720fa41bc0bb87fa804b153c8088017217a07dc012819304823d3c87e80df0d8e1c2c0268485218a156c0da907d20de05dc0e8404da18e005c7a790fd0d961d542a7841f1302) (ReplayFast.packedGroup 6 0x41bc0bb80f90372411c0cc80032186005c2ab871f024e42f401c90be8017002c0e98fc88017000c8628015008a42ec14e81990006430c00390c100fe40440058f4f00ae00d406d91f10465002e00590bd008a42ec14e80032186431401c90bf00ba066400390c100fe005c00080e30aae3fcc6c88755008f05d40e78e74807310c46e6400b8006430c00390c12022134c01c80590016411c0238465000e43041c690110086005c1da872f0e6a1d142d3844f023e14540ba81771b4e41ba023c00303dd00e600190c303b6000c86180452176038c00390c100fe066414e80391e9e0e3480884d30086005c945848d0e661c141da846308d23f240238e5302ea090493c90b88073015c21180db23e200e2024c0f920dd011600190c30002431460190c9002a011485f800721820e3c8638627242e4a243a78c72808b00040dd849b18d9005686184050836003620790bd1b9a42fa001c015218a003485f8003009242f2001d0c50002005400690bf0006104c7a74015802e404486280451e9e00d406d806d0d961d5436080b924964ad400a80072182003485f848900ba01fc0e98fc9009e01a482380f7032e04940908065036a06ec83790bb06ae1932034d0c5002a074c7e4804f001a42fc00b9011008a3d3c01a80db00da1b043658755256a06e40328195113d019600390c109120e3c91883ed00ba01fc00081210522055c06790b9093e43243028069096501160008003002b001c860800d217e12241c790bd002a01143a6806507da017403f80e319f2220c312859b05221814864849f0c39005685e8015000e430400690bf0912404400b854f01c611940fd84b11e9e1d3494f84a30425019600390c1001a42fc244873b25121d3c022854f01c611942584045800e430477187ff1c51005602280152022011485e8043080a001c860800d217e0e3c24480170a9e1424071846509621d3c9448733218e1c841db859b0b0201ac5f38104808b101400390c1001a42fc1c784892022005c00084351e9e431c071803500da051436086ff2462492c1f68863180642ec0cc8f07036a06e4837904701f205dc3268efb22a6049200ac00d217a001c860846501c6101485f90c70872005483781b5004a1e843a7874d25123b8c3908e2910c614540a94025800218b431390b91f32432200ac00721821194071901100860e3c02e807f01f205dc00a8fc90f7604ac30380252172432485282a5275a1cbc35781f104fe09a2012c007218204ac12990b8801b001c8608017279642f41c680e308ca003420284331e9e431c87e8011a7061b2c2c28755214a04ac10590b8801b4f2c24d9193073600342718024801b37849658510800f4044008907d000e06cc7e4400781760194008907d001a40440228007217e45b438a933d0a2a10cc83787ed1e9d001e0328011000e3d3c729818b0a4e13d2003c007217a005c29190fc80cb004483e80e3000e42f48088017218a12140cd855500ca07440ba81771ca641bc7a7841f21fa1b040388259217d01c600381fd2179019600390bd001a005c38492b521fa3d3c03281b7217d019600390bd05ca1c22022c007217a10142038715217d004600390bd002e00040088f4f00ae037c87e86c10172011403290bf092a0e648638133208e01c406783191c92064c0d690c520de4a3c85d848517960d5c0ac80858a2a1182038c01100ca42fc24a80c90002338412f406580ca048a034c46324f10196241800d008a005c00390bd00223d3c87e86c124964ad406f805700021134862855b1c4a0c64837829100fa06749454045a02203d407b8088802300447e48007217a0034000804700f2101421990bf218e01741c5848300ca02cc16183ed10c6126403480452176492c03890b901ca18b414a872b04e24d04964906f02ea067c0574071802e00040738c5f208e1134862404587164044021872f0e9601141db90a50b8e094c3d080e5217101960088fc9008e0342008d011002203ba024c40b218d00460068e51208e180c86281a5202203dc02c807b000e42f40218017000203640088485217e125438a8e49080a10cc14891f100e100462038483089a1be498c8e06800f00348088017000e3f2415590bf002a03640be817b20fa41bc3878f4f0c861fac3608e51208e123c30190c4800f0e4c8088017000211c4027809f02ea00447a780350092101406f806d0d861b9c00383e5099a022c08f4007800211c49468c6b000e0194027800108e2027c24b891908bd019623894168093013c0008471251a0e4c73c83df00ca2a8a008c001000600360698fc90092011c008800d217a11c42188084801b04040ba800d20de02ac86281a1202203e486180171b0a1b949258ba9208e1c7c07e410181a63f24024804701564314006906f2186404400b8001013e11c485e841b0aa2134c27e8551090a106c0238001013e118c80880f9002e1d643ab875b0dce492c3a78d85175212c40bb904701ca41f471c90b88023034c7e48049008e430c8088001217e040404f846308e2004485e41018156431486190bf0c7e4044006906f01f2034c7e4801702ea07dc85e84710aa2166428a90c71a82218c2e18916809302ac02490c4815702ac0698fc9017711cc0bc40ab8156008440d40ab9a5e42f424b9011001a41bc07c80d31f92430c00b8001013e))))) (q (q (q (ReplayFast.packedGroup 6 0xb7c31c8839139e0d7c1b5861505a105660f5815882b7046468a4159a1be0c92026c3cb0099055e2f6863682ab1a743e5415384ca02420a2cde31bca1a8a0a1c33713e1009e44e802712e2045c4a8412b8ede202c108412787fe100401693a0824b1df48c9412380f2012c2714121878608c208fd251278247ec281822509820d6a082c10505c5043e2e38d0e820b043c10b8d088207174c68a406180c221b444581c711210186030876112850406215841d05623c6a07ed03f1e8204dc80340f980a20ee207bd0130b1503d608b884e815302a40c38d42818b15dc06240ef86a24bfc1b982bd01a502a60d480a880ab01546b340e98d3620f2073c395065d0396081813081c715dc2c940d9805207e206bc0770ed9034e17493d526d6466c8d584930336486a068c2d3044632fa062c6811f9a165205dc6a90a663e6c2f140b9883e40c2059cd9b1dd2103476f40af864208c2055c89b13e2045c51c40a9830e19e204fc6b912a902764e0935480bb0174503405580aa1b6204cc6811f7d024e28491ea811b3d0c09a8f2a8117228c8cd88ba811322848cd88b8810f44ec038c3a9046101b620c8230802f0d8c1188683002d01ae1be87da80d3032c05e80c9035e39247a3406590c622c202ec7af171d01562f6806500ba1a6c29386a30ce2015202ec5ed00ca115457e805d0a82082202ec05d00ca17b457e8a8908aa080c35840658bda29e42f6847b0ca2294402e85ed2652353a02ec5ed00ba01940b382d700d20a3c0498f070c6d01a603285ed050211ea032c05d0bda1a6c293845500d21a8c32982d717220d14636809300c901a602e845505fe2e441658e2c80bb01743d18529098e4b5c04c857080cb17b41478bef04ca32e202ec05f00a90166088815a809b4724984865711f501264428004808b107478d4027822a044c53640258376201200bc6890d2500462bb85911cfa282a006c02d004208ba005c68105b24c12003c50d04763be2001c00d19661e62000c00320fa00442318001217a002c01380072182119c7e48ac71cf20e440278017001a3d3c2029011006a037c03686c30dce05d455d906f01f2047c26684f907c9004600b800d1e9e009c2029011006a037c03686cb0eaa001c8608481218e0044861800320fa12c42598551218a06bc0124001804e1014808800d1e9e00d400b843f2022004486184d3002e00347a7800721820e340138035080a431c19c90a5000641f400087110dce0ed423184691f9225e40ba818700923612008c027080a00347a7800b000e430400b842f218e42f406f90fd08ca0e340084039883e08c2013d0c7001a3d3c00ac42b046100360058001037a0034861800b000e43048088017217a010c1c6841b08ca134c1da87490e6a145439890c7003214042a780c4801b002c001907d000e005c219870f26a642f47868479004e238a005c00320fa04cc00a800b2022411c07b8007218242fc1c7805d000641f403f8039193e01143788ee3253e314c28a800d218a145c837804d02ea061c7e4803b010e035c04686b3217209c40f89420809b000c83e81a9080a05b400e9190801b000c83e8001035e3c1c85f800721820e3c2449047007200341f8404786822c12022c007218242fc8238039071e12241f8901101ee005c000844d2202431485d8c03001900e680880170e7e463c6b1910120de3a2485d4015a08e42fc00390c12022005c7a780350c86005464f400b8016411a00ac73f2632463c36580a90efd002e23180072182000c83e800108ce11947e490bd009e2b1c9468abb02ea41bc133819d202203dc85f800320fa001c860800b0de2497491c874702aa0a4428b90c5035e313c24f90c9052e050a005c19d2022005c3bf4003802e0004001819b03a6038c2aa8fc9007242f400a84631cea05d40e88709009a074c7e48039217a000400a8463009e0284005839107c215b4405401583a63f24005804500ae0052022c0030aaa038c00390c10916066c03f9011002e01149458d9124ba05d40bb906f009a00e485e8391008e03a482340478002074c7e48039217a013c04e8da71c9a0d0476e4045807242f40058047009a3e9c8648297008a42e2026c00b03a63f2485f804d26a6190a026c0070f2a4302023c1d31f9200e485e804f00061554071819b000e430400b80010e121d3c0e881d522fa05d415b8143013901160e98fc9007242f40278e771cf2146493c403983a63f240018555000e4304245819b002e11940fd8f4f004e0e9407184b10ea21c2c0e881751311002e001855501c6001c860848b2022005c2028045217e002c85e8043071a11940fd84b11e9e1d3c21987330fde430a005c045217e10140e98fc9000615540cd9011000210bc21890c31e9e002c0b58038808b10140e98fc900061554071819b000e430400b8001071e013485e804521861f0439f92890e161d3c0238db0809b001c860838f00061554071848b08ca12c43a792890f81011620281d31f92000c2aa80e30336005c0008435028a1c243a7804703a100e60ba8e74802b4d4c7a7400d90c6431a005c03504664adc3524003800e430424080032186002c20290c5001a000c86181db0017002c8648003218643148088001002a3d3c01a80db04661b1c3858f070aae013200ad011218a002c8648001008a42ec0718f07036a) (q (ReplayFast.packedGroup 6 0x3c74082d71a2a175c52b41b3839202ce05980810032366a059c1d3010201ac33586a11a2a02cc2f581b283a7193c32585bd03a62092059c08100d619b4335866f0165074e350806b010219b4335866f049a366c00c9337159a02ce1ee83111b0d0206040806b0d421c5405981db159902ce336866f00d60f740ea408180d608c4335866f01023ba420b81d2810319bc03582310cd610b420c850f1dc9003603582310cda193c325866f0ce209c4040800d04a62bfc122930307fe02ca0f3c4210a1e364a0eac06b046219ac33784530a1e3b6c2128ef8816702cc0ea87811b15075620584191b0d020604081d504e201ac11881d725e601ac118866b0cde41a41d141d780d61a8461f81d70e2a076e834847683af095c75b825700d608c42088ec483ab01ac118866d0cde1a840ea8dbf07ba2b3423d8dc10726104c1f1804b1ac107560358231083a372a040c08100d608c4336866f0d4206e40ea810f159a0f740eb841d0856361a0ebc66d0cde01ac3508081037207540878acd07ba08c412b841d1d69043e118866d0cde1a8420e842b1db2043c6c541d58372020403582310cda19ac33786a11dd22b341ee8edf0836074e2878ef8837301ac11883e90372019c20c9172837306e40e8cd9b0393095c76241b980d6051e2088230821f0f74143859700961622035c66b0cde19c4035810f04ae05140e4883b1baa359409d8147037237cc2868c390ac10726035810f04ae05140e48d6f03a248243fc8d6883a301ac0c541c980d605140e48dd5031604dc9048e00839301ac0a2813b0282062c9048dce836f0db43ed41458cd60b72087c06b0cd6043c762864f0c96093400081451d6e16842e0804c828b19ac337843304723afa087c2dd1c7a1a846bf8141028901ae327864b01e201ac76281b719c2043c2cd83f71d6e17044128245049a126472d8d7f102a3aea087c0f100d619ac0db8ec50032338423f84051a2a07240008245049a396c6bf81cf05be07b42a78c4d01be374c08741cf8cda19ac08241c98b42167c75b849d1d8d06de32881af03523b0429581b703b20722035c66b00d5043e3358d150cda043c25b40078cd619bc00341c98cd606f608c8af2836f19ac33786a10ce206da0dcc66b0cde19c441d8dce836f20ec0a241b39aee362c2d48d9e81f719ec2b48f7d27aa11141a88aeb06e64bfc07d86110c1e04d40c441998c0219ec35586a9034e07243178299033106c6089830c83434eac02040ad815a00120cdcdf10705064e8cd92ab1619038602681a109d9034e9ea936b09260d44174837106e6466c8d580e10336064a026c04d18162dac1a8805f15b60dc41b980e101a5013602f81b31a12056c1968695034a195c68981b1009a34042568c96836706cc02f815b23d606e46648507036d06e648b805f02b62b6c19680030b0e28fa0dbc2310baa069468941b3836234040ad81b31a121a5432a86b5192e12b49628d128367017c56d81b30fbe28fa0d9c1b102b60cb40f591ef1a2606fc680815b23d6139c2568559192e17ec1a741b182b6017c8f589170a0a332456d81170612017c56d82e916d50696196811e834316741e3419f849e0312077c36708f9010602080ee81a70104069419d808246b206ec04101b9008e0208022816301040584199808232ea0cac041174d064e020921a8313010479b418397ea24720abc5611806055a0c0c73d0756160a0bdc4f1227505e61068a3a82ef08342684171812a214a0b6c113123904f608c8cfc81d3054c516403f884a08c2001d1ef01d20b4c65f82d323d603b401f92cb03d6495c12484330c32000c68981298c4e18b486d403f81d247bc8e4865523d64b2c1b6870f21fe3a64169813d1fae00fc094413d8cd604f2094d0d904e23f5c094812b84021a5a094c0ed00021ed41498699163605d466c40e9a5960b4c0eb40a78b9608c2043d2ab119901f6095823080f711d40c84041823201ec02080a7025101ee04387fd00821ecc03e807b0302070c3ce40418082211203fc117198901060b6812900fe01ec34e869b101a01040748dc48083203457d869b0d3a026c023826f0082033422e416d82da04a602f8176810f04a442291eb0a12047404381e11e2201fc0bb869d0d36203437180e997aa03a2043c129108a47ac284811d02f61f24053817923d6142408e84e70f721f0c0438808814f05c440640878cd6029c53c80871dea1e5a0bdc129108a47ac2828509023a01f403d87c50f224f6c3d34179a3d6142408e827102da05de0538d9882db4b9c406416b822a2292094c129106220b403f807d0a3d04a6094805f0cd6029c53c412980be1f5409487bd0fe904a6434805f02d61ecc03e807f0122059413189c3278621ac4ed81290ca638ac5c88497019d05ae0b5805f0fa905ae03e807b02da1efc761882902d6462a0b6c785105201fc38d886b20a221a20b5c3a500fe01ec9e28861131a0f54409415980be2a4a08fc2df02b23bbc4e7835f023e31140f586390122079c668934d04be098411f85b719da0c840b3c4390461047e08f883905be4b2c34c8826823f056441c8c3b139e0d7c77782df03d638b431c82a1023e20ec81382d10032185424c822506d64084387924916a61114561411f85be18e408f82df0c7220e44e7835f06ba1ed40b3807905a2007c30a824282cf) (ReplayFast.packedGroup 6 0x17c56a8b6513764abc4884005800e0024002800d0cd619bc3508637008608f4273823b0aba385403b800f0cda10dc24d80cf006a041477f862b1d55003e0038009000a10c4412800d0d4218d4021866b0cde08f427d8081049e04a47624009806e0014003864f0c96003c004824f0b79003e002800d0d4218dc11880430cda19ac412800f081e3ba201bc231008600dc75b84151d8900de1188043006e3ad42108ec48087001400686a10c6a0014003866d0c9e192c335804300923be475f824f0b7a0412024c00700ae09540244057800a001c21988250cda19ac0828ec48093001c2198435080a001402b80491dfd015e0028007086620940e74049800e3ba476f8e6b049e11bc74540438cd619bc2878005000e19b4327864b0cd63be400785bd049e3afa01ac0050c9e192c6304009806e08c4002800d0d4218dc336866b0cde003c8d08eff1d563b7c23b862b0ded0016003800904aa00140038049001a1a8431d84350866002401a81190cda193c325866b0cde19c410281051d5639ac02180ab1cca09cc23b8c3f1b95010e002800700920034350863b006a19b433580090c9e10d43258433040a04141278e8b1dd23b7c1c58043023239ac3378671110a10149b68e65016211947794049806a2abc77c804900120034336864f0c9619ac350863b00ae17040824057849e001a024c035000a04640038431009201ac00686a10c7619ac33784d300ae33c43168e5680d70034350863b02323a6c316902480af19b4335866f09a616146744049801a1a8431d866d0cd63a947338edb0c5a16146ab40358cd6046433680351bd6012417a8dd880931a8442e40358d4221740038009049e001408c864f0c9619ac21885c100d63452002c035046204640048007001a19b4335866f0d4219c412a93531e220a3c44280491bb2377c139824f000a217418b86ea806b0024003800d0d4203b412a807926a6007c14791b6800b1a84006828f0cda19ac42e8dd91bbe37ac002858504e6296a004c66b0cde00242868ebf0cd619bc11d40198f06397c2514009800e19b4337800904623b1420e84111d6a41b475b40099d8a003474980090a9e001c336866b0c5a00d421984351d6e3ad41fe80010492396c2c280191aad00d600385651c2a15740768f06800f001c004c00d22f1001e00480ad00ae001c01a866b0c5a393c0a082dc806b002402b86a10c5a2172003c0b30012015c350862d000e2174335866f0ce21f6c0f0883a80130034004825f021a19ac3388adf015a037c0528057001219b405b82931ad60db416288030e4a4ad471a806f006a4f6205bc0df1ad638dc006836d070604fc03786c90d96493c3aa82c5190e1f5c05b8e8f1d0e12dc2d98c02821b02b406f80a500ae0024336866b016604341b683791006043c138812d1cf60a541628725256a01bc09fc0351bb504b6336867105260b1439292b51c6a01bc01a8dd91bce19d418e812d1b9d043e06f82c70e4a4ad403780351bb6379c18e81331b9d043633587db01670034004825e815b35940568119204902b60568056816307cc02d866d0cd619bc33880b1157a04648a840b18cd60b7408b810d033902b63168d9a814b0024006825b080a19b433780a5015a361c57f83911b1610446cd40ad814a10746cd40a589d6002405940378cde19b41ee86a1006d015e0068d7b01be00247398145014a1b0402b800d1bbe04dc704927f1d2e0a640588c391d4d029600680a500de00d46ef40a5801a112c74d866d0cde1a84202841307ba3a7401bd0691599002637e80091b36003486f80a50012166c35080371dfe16dc7749173021e3b1412380ac806f193c32585f90b7600dc73582471d8900de31582970cda19bc01b8405083e3b7c1ee906908c632b46e54037806e19ac338862b15be0a5c3368d11041a04646ab410fa2e6059a056c28f1cd6443c01b879b1de647cc9a440a5801200347554009814a003400482471d250296056800d001235ec215859b1cae313436482610eba0292056c00d001235ec215823101be166c35086271d5e16dc74e8439015a091c72b80371cd23a84887828f21bd02b60068e93001318b4087859b002a10140568297027e091c05280df0b361dac39692310d9601bc71a80091cde1dc42db8e60827f02b414b859b021e0054202813f1d8e1dac39685b724621b2c75b938900121dc2056c59b021e0054202823f0ce2003406f866d0366098409f87690e5a1c9436582c127122eac1388035015904fe202859b027d06ce20280df0cd606cc052c5dd0bb619c405241b38ed21c940db82c4821f19b4337862d021e08c420e84111b0e362c1ee906917a216dc2318d6100a2367c6b982971959043e316859b036604646c984050c5a0034336866b0d4219c42ee8d570ed648c46bf82471ae6043c524842f051e362c8878e8d1b1d06ce335866f0479040e2e38102821f35cc2c28d868167003412d40819d024c32035cded0b42376a006c06b0cd619bc040810f046206cc059800d093a36a40f38d86821f003403580b325de008478c40b3816606cc040806b0cda193c325866b0b82003c16b81b91b16094c0eb810e8167020405941b381020742006c081001a02ce126824b1afd00360e9806b0cda19ac35080b304ae00343ee800f1d8900360e9800d00d608c4336866b0366))) (q (ReplayFast.packedGroup 6 0x96608c8b7084a70464683424d82322b82124c11916a5091608c8a2a84830464561423d8232327211cc119198108ce08c8cae845f04644e9422d8232278a112c119153d088e08c8a8a843b046453e421782322b4a109c11916c5084608c8a3884170464531420982322952101c1191a95080608c8bb683ff046450641fd82322c7a0fdc119178107e608c8a0683ef04645cd41f18232267a0f7c119148907b608c89f083cf04644b441db8232271a0ebc11912fd075608c89b883a704641828ceb1a1d00d608c80348377098c06741859232000a0bdc4c1000505362fb80fe8207466c95589f281df030434e80ee81f7462c00140798a52000a03bd12f000501168f582310d3e07840038f11008901ce3e680770a6201cc16992f70f56043c7ea832d0232280c1a3814d1a3501ce0f0892900ee0b4c97b81e127ce3c4403c816d0e3617bc55c927723ce000c0dd807280f3078416992f71e221b74007822d019e0ab41458c1880ef3f541968c2d023207844a982d300ee1b7407d92f7066a023c40881bb00f214fc79680ce80f33f5419688110a664f9c00183b300f233bc8b28c8e80f3000c3d292dc80ef20447ea824f04aa254c0f082d325ee10ec19683a703c201dc4e691bd080a078421985c3023224746878d15046e01e40818d1a80f301e470b813520cd04060e18113030902ee9b48002808b1584282840501761f8c40e805f0d221c546e4849b0736011408088a503a606dc0d9817b004e075413e8351065a1ae20eac1bb1b4a36aa0e9c6cf083a1b7a05dc405263600ac05d417b94a22bd40c5410188da0404215841d1e81039e7d0825b01ce05ea0e8c49d0365073e79a85171ee903ee07d819080a30f7402882870bea162205cc81d0461011605c842b008902e605c8f2082b3142411880210177372440e40098012303c05d8b25039e302402f93e9152502ee4a98a12801305641188009095e301a004c8d70dea0564118805f1526073c60480bb009a02640048bfa8177017c54980bb17e2073c6048567142600dc3418ed082b3017c54980bb17e2073c60486f502b2292c9fb804d0caa159c0968a1282b3301c05d8bf1015a2fec02f8a9310aa235a05dc6f50176301c0e78c0902b2292c284804d0b8e46fc32c934508060e9495d8bfa82b308c40e78c090baa0eac9888c0c817705640e78c09181a15ac2fe8c6300062c9446b867d0a8a02ea0e7c6f500be2a4c0e7899503a215b43408b2505d24b345d080911f7e21220e8cb03181e30342fe8b37009902ee05d8bfa839f017c5498b25255e235a0e4ca4b00990016002830081f3001407c41c1800a3cc20dcc005073906de002860a836700143e3419d800a13220c4c0050d7905ee00283b882f3001441a416d800a4e6a0b3c0050ec905160028e12828700142dc413f800a0e5a09ec00526e104ee0028e22825b00148b040c7800a031a094c00524f5043e00289da821b00145144105800a3b2a07fc005264103ee0028bb281bf001433440ad946a02b202ec91d00ba050c08992d880bb017418640ad98ce02b406f80030232341c5b88c51179103de0028a36815b00140568c67146d02b663381191b2e17b406f8af3123a02b42738abe815b02b407b91cf138d03de4b28d4881bf0f248c540b782323462059d05b212a04ec7b7405d888a0172056c5cd1a9501ee5708113138d01e681890172066403c2379038801f0014351400d800a07fc1dc4007800a1a8c0f0807a800700340038cf3001e000c024c4a90461001e4888007027a0cb40f0800300b23c445fa400f801e3244002813d000e01244178ceb19e901260f0832d1e0208b427b400f827a003c8f580030a15003e0028007001e28dc648400f827a001c648889727660cb450d804900f21f0c67a800f1a6630f4698400f8006047400780ad26ee2ddc5e682e9259902b61a7817917c101e6001865f07ae150c30c80790de6087437d40498d2a1954696400f809229c2001c05f15aa04f4001828d001d000e02f8ad5027a00348f5850719ea2444661858714760cb4001400d980a017c0068ad480934b44541400d8092244400681cb0a9e02b42c3820d23364aac5ab80b310a22dea059c0070c7a2c4a024c911001a072c9728911001a072c0568851009102c62e78230801b02b409e80b3001a02c45ba8b73051a14141188719016d02c600680b3027a02c43ec8d1d1a3e2c0c9d58d228163003405980b11a3a2c0c6918a591a4102c604c813c801b02cc0068b0319e9003609e80b1001a292c11880f701be2d5a07bc9110a8a335c52c8cd4801b003466b8cd327562d5a058c0b116e500360068b6481bf244408b84f123f102de0248b770b9e0702059c0b3122202b410680b727d20c3408b8b56816f1f6409e40b3815a08348cd8b72815b28ec0598005000e0c0c1b68cf5016e17d48b0882f0186135432e86c502aa0d8c056844123461b6c7598fb7049e30aa05bc13d06da02dc8dd8a3302a902de5b281a119f502ce3e68a3a81630ba41a880b1141e240c57591ab06e20dcc9b582930a6e154c07f8188816333142a2891e815b001c5e780c315b90296002882e8103083407b406f874a0eac66d823080d712ac1184057875a08c2024cb7516062dea021c0fb01a500de00289ae806b05b4222400f96ca330c006c545122100261d6817a800f) (q (ReplayFast.packedGroup 6 0x17c12682dd03b6044c03d405d813a05ec4e4401b816e006c0ad825f013a280c2fe86a90a6609bc160807702d2038c220920102be2efc10d401b80be006c047824d00ba057a00dc15902b602746a2801b191209f200dc09d037a0864114858f003506f60ac809d1a8a056c933827c82b706f40ac809d25421c5c0af815b00be075e147824c837b027402f82df03ae06f450187b70d51075e0f5805f188a057c0ad823d049a08340fd8a8703ad07ee96882f083d7027402f8c4502be056c126820d0519056e0f581ee82b3056c622815882b7056c05b868d02bd056600380b702b6056404e826f0a660b042208fb682b308dc4eb815a813b01cc04e826102b2076c08d823a813b027400381fb03fe4b4410941ff849207ee04782f082b3001c04e40eb869a132c573409d813a097c05b800914b2096204ec15900be03ac10b809d042200d472581fa813b03ac02f82171606057c04e808081d7017c075824c82b3017c1128bfb01d7056404ec00900be027413a80eb03f6392c10b40eb80e6027413a80eb178e07fc1d788b302bd07fe725820081d7027410480eb1606057c2c382dc81d703ac95581fe84130e9410385e102be075610681ee813b0a140ea822f074a07bc02f8209049a02740ed422f83aa2c0c0af83af050a017c16e883b045e2c0c0af91f9061a139c4b18244845f09040f38e2d03864f72104c05f15ae08bc10494011b66057c10385e083ab0a1402f821103aa0a5c10b4285806a0bc402f8e4b049909d634e92c5023d027608d809c847708ec8fc424999560b72047c08f012108e615e85af203d08ce3f482bd220a41c428b91028443051c15e8f6483ef199432d85bd093a47720a7c2a51036000a071c0e3006a07ac12f40e3816e053c071898b02bd053e01a81eb029d00d6087805f049a023c0fb80b7006a06d491582dc83ef06ec11641dd82ca000a0e9c303049209148cd41bb83ae06840f841b58c8a23c2031c0631d79066e14a92f8831b06a475e41839b02057a0a7c14f02b500d6116803503ed056607a82dc82af01c47a9414f816e08dc59b411f84b2057c07593e900e503ae04781ee812b0a140c6408f811e059434e816d01d6057c05b856b006e0252047c69d02da03ac0af808f016e15ac09680958bca4a9411c408f831e047c04a808f029e0a7414c81ba829f061400182210ae1047e07b810f029e280c0ab8347023e27bc055411f829e059413180b708821c8c40f8fb702b6047c32c86630b75055e05b814f02ca0d1433382a5023e11047db815a829f043c12f80f701d6057c05b85fd029e1eb4119414f816e318c11e411f84c60a940018723103e125c2f386b081fb126415440eb8d3a264a055c165054d01160eb814f03f9001e022805f000e0964222824c80f70a2c184407380be0932022c09327660cb40038025a04e0adc80e880b028e407a003c07b000e017c41d832d023e001c02f807b10764ecc05a832d004a18341fd80b110ad009602f800700f6024c41d400783c215840f0818b00e6306403d81b5004a3c041c1819b065a095c07591bd0936143c9738439000e4a32012c1e1031649dc007804505ba48240398c19015630fc35b80fd00f6143c61f818b02ae0d7401280c109364a3421c4157987e479497480a1055a3fdc12d40ab801e011416e805f00e601ec05586b503a6057c10e820d022e4aac0fd40fd83c2062c93b800f008a48240da8073183237c41bb87ab0306074c61f404580e6306419691eb0126286c022935301424a340ac407b85e607842b0807b05e6260c581815f03c215942738179031630640f5852509c60b7c97b81dd02ae4a3203dc2f500f60bcc4c18c1903c24d4c0c59209030501ee07e898300be01ea07ec0fd0ac108e62fe8238836f3e2c2bd8f3881fb30e407e414182820af40a38f4882833d0c00a909c81fb260c16e82f505fe138c32c865f0cce06dc13a814101fa00e41188f428283050409a8f2904623caa13ac2f505fe138c32f86670cb206dc331898305ba017c12a9353183209d42ca830102be04d415590610462418a180c59502be0aac84c823121390bfe17a82ff26a6306417942ff85ea37344c182dd011b11b400a814701190bd628191bd05e501ee16e81e100f50bce4c1805f00f60b72175d0190c5640e2172c1470dc101b67b7806d22410b8e26c82ab0c810b6610c82c8851b18f414642d580be010c45242d1865a0daa165c17b09c10b1e02f8a9a858b143c42691c8858706bc71842c182f601e215fc405267108c62038230857b104c11842b7883a08c2159c40b04610ac62788230855f12bc11842ab8baa08c2154c51508b905ce28a8172800714ac00142a78a5a000a152c52f00050a7629f800285331504001416982d2000a0b2c16500050886263800282e31a6c001403d844205c2019c03d0065069602f81a4823f017c08f42238afe08c20cec3a10339087611192d104390a5e08082dc852b0eac118405580aa4b5a09fce33027d0a46271850a851f0834146c30705170bac17481fc85031f9408982dc848b09041068244837b14cc6d181bc82c7058c001427f901e000a08cc1c305b902760e3809c80bb046402e407b823201ea0c1c119030502ae08c80aa84fb046425f427582320a9a11bc119046d09be08c93fa84cf046442042618232333a12fc1191a35) (ReplayFast.packedGroup 6 0xc00b400b8016006a0b7c01b000605ba122c0030ee909060018776847b000c193423b800615d211bc00312b908d60018de88467000c419422f800608d2116c0030d0508a6001883e844f000c35c42258006136210ec0031a85086e0019174842f282c00d421380061d4a009c003002508467df801a8417000c6de4209800634fa101c00314450806001934e83ff291c00d41fd80060bea0fdc00313f907e69fb801a83eb292c00d41f1800650f20f7d3cf003507b60018ab283d737d400d41e98e3a006a0f3c509003507968df801a83c31a4400d41db8d02006a0ebc507003507560018bfa83a7000c4aa41cf80060d8a0e4c00303c9071e00181e8838b000c46941c38006237a0dec00311b106ee0018a9c836f472400d41b180062ca20d6c505003506960e4801a833f14d467f41998e32006a0c6c01b0d02092c128856d26c22e0c0c1842f07ea1de20c1c00304ed060600d8255033d05fe00d824b04a203120b4c0071361058e003897082b7000c18f412186a229ba08ec0031c7504660018a651131036e00389588133000c34740959b9a046203ec17b02ca09fc152849706360252004c01b00fa036c28289630036000c06d809900122b7c02693ab14dd036e0018ad70012071c068d2e514dd01f608e80d101b6000c00d85050aca115c076807c81b7034406d411d8036034404c80db95ae012455b40d780060022068c00300120f4c2df805f15ae4dac29993c0815b1f6400d409d8036142452580d6810336a438a919300420e6c8c8812100f1001e5aa890100be4abc562400380360cb400d80ad23d6139c00389850102001c0ad8003015a0db4026887b0f26046c04e89150b8e144c0cc409d803602b4003811d000621ec08d86950cae03441e5888f054239c44794007813a240404e8003135a0274001800702c63314040815b015a044c0e290272006465c42186210c4e40a2049c2f71fb60acc4b58fc68007027404981e1015a000c6628b670a8a244a001c01b01b6024c8f584e726ea14cc29a81650782000a040c09d02c633340b1891b003602b408b808081b7006c8e492cb02c602b402680db02d222f46558b1082d3151446687871235036e339809d199a2d545dc8359044d03662cb80d8812704740c5838705a6006c0bf81652412024c0b4817506da406c5fa87ff00ba3d8c846905501b60afc95b89e882ff0e041c382a325d105a600d8381070e0a8c08e809301ee4ba40c54163834a006a056c01b034a006c02f80ad156e04740498ad7095a2b7a0afc1810e8102b600d809d23d602b48798bdf00be2b7456c8adf003605fc9d9804c82b74ecc00d411d803602748f580ad800e142a03fc07f15ad027600d832d003647ac28380ad029e202c04e8983023a056c70589931c6647bc74c91970e1e07d40d693d305823af4119415b8652006a0a7d2cb0035047608e814f00360694521414f823a006c8f5850713060abc51e411d80364ecc8f580ad013a141c08e8983029e06940ad83d5004a058ca2a811302bd058e56f81131389056e0a7801b034a47ac283811d276602744c1802502b6057c08982af15ad057e15789bc82b7056c4ec897d27d2259a0adc11315bd053e0a790f3003602b40a783d523d6141c08e88a527660e940ac858d122905660ac8931014e24d20acc2ab0b69053e00d91eb0a0e02b44c1814f0e1e0a6c00d93b305a1053e00d8983154e246c48984ad11e502b600d80ad0d29052685782312165048638a9193016e00ac0c640c78cc6031a04ec01b065a027208fc6cf056e1b7a080c2e50d9d02de05b80e3002a0adc0e740e3802a0adc7bc40b7836e00e4290409d803602748e480ad8cb2138a04ec01b065a006c8f585072596286c95c808f90160482040c7d123d501ee08b814880e7202c01c90ee80df0af4831406380c64fd202ec535122501160d089fe806b45dc00dc05f0036002401a824d04be068412c40359606017c01a8045023e057c0eb81ee808b040402e835306aa00d40af808f00f60274133823d03de076c02f824d041a0bbc040827b060e0ec403782b90c8e0bb413784430a3500d6039810102be02b4021801b006a011404740ad803600d402f80ac811f023c4a981ef02be02740bd8bf900e5023e080814f016e023c105805f03da06840fc40b7829e07bc16e80e3016e05647c8810082b3040463b8202829f053c12980b7813a02dc0bd91fa829f006c01a82f102020d3416e91c50201030e0b8816c816f02dc00d868300be030c12641198e2a0b02061cdc305e202de02f824d02be02dc00d803500f6074c14a8080816f006c01a810102be010c0fc408f811e0402056c2f1049a03ac080407b80e6030c056807a808b1a0c02240ad803600d40af80ad020101ee02f81ef00360b74061815f00f607c4112820d036101ee0af80b70ad60b7406181db0f1e01ea061c07301c6030c0c181ee8187047c17880c30203006c00440e3823e0bc2056c1db0502010c0fe408f80be006c047822d0376079a047c2dd00f7070c428810115bd017600d800903b604641b9401b800e017400d825318a2096200dc01b05e1017600d805f013a05ec02e807b016e087427183a5079e057c0ea924c80f7027402e817b09c60efc1d2807b059610d405681590f12057c1e880b7029e058c017924d040e0b4c164407b8036)))) (q (q (ReplayFast.packedGroup 6 0x4f2431c821f0496014c81540058006076c0fc82110016001494183dd025a026c02885d0800b00140ed8003042207e400582872506066438781d923b6437c134829f01cd00160ed80030422002c0fc80050356063a002c00f031e2a8c0aa400380060664100850b000a056c01a816f09c500160cc8003000a142c100800b1b42505c73e84dd003606bc71882a502ca042a00dc1990402000c002850b09ba505c00d817500f200040cc820104921c3c0438e7d001638cca0b8da10266076c2cd811d0c3e4e2c2f385c3140a04fc1258031009e00bc02e819f05060aac037402f845600bc033914d22563e2c81a90ed2282068c09b80dc805f051c7f290e50066450a00dc1990006142c100863d0636006c0cc850b040200d40b78290800b000c0cc80f70a1608040ed811d063600bc01a800501f500d60549353006a02e2002c05f08fa11e40028084805f0664100800301ee006e3878e7d002d004639c80b68007004400d811d000617bc0b682d70789000e0cc820106360474008801b03ae09242cd861f005e10bc1fa800300be019456b8045178600f40744045995603ac0de402f8002075c27381db0b3616ec2e186630afa093c22d843900f20e940018f5300c9006e022812c8023004400d80450289006e000819903ae03dc100831b0116092427381db037e086c30f801b0ab2023c039938b0b7a10bc2198247047e0da4017407380be281404b83cd00ea10e423c85b10882096c103807f01420264223884b00e6040a04cc05f0131028602f830701332b7408c8d3915bd023e29a818481170004022805f03b615f409d83f50409011600082010492076c32e8155243a168c1cc85c1049e078a008c001040209240ed80110cc2055490e819d0b450046005800f0022007c6dc85f68037017c02280648007017c00140118332003c02f81330016075c0ed945f0352061c11b820b002218e4048801b08720544391825b040e01fc02f82cd03262ada00dc05f02760f92008c5f7001700040cc81db0aee15b400581f507960dd40e3820100221a7c00d945f011606a4105408b80020dd4581818d05b23a0c051802e8037037ca2f400b960606642bb81db011e156c005821d01024e2a005c19903b6023c108800b0cee15b42bb84e703be026400d90df2605006e2f8856d00420284a2f81650036022686f80c4803700042f8818100be15dc0ed8207048e163c12c85bd0e2a17e400d808902ae022a00dc2cd003607549ea8b428037017c25e81cd09ad002e00585790035026604781db042203642b6826c811f00042b6805f0aee2c0c0cc81db038e0804008869f012206cc9c540878002047c90e8f6080ff021c452407390a20752022cad7008a06f42a281b0808b2b5c039807f008a294a03fc8510a8a24aa039cb8510a227fa037c2eb00ce04dc3f3406780de3cba032c1e703ae3312015c0d7013208242d54001800249f4065814f026200ac1b280290192090c026862300c900d638a8e7d005b02dc1534025a25600547b7400181ae053c0268025160600045b793d50c12345a000c02d055e009458180011a0a2d9c30080b106a243dc1309110805b00945818001005a34149d58b66805b009401a81d7160600b45aa93ab199900b60128b0300ce00b448d406780ce4eac42a88bc80cf017c012867b16062b7c42c83d2804b00ec06b806700be0004012807315ae01fc2224073941e019e02f8a6f004a00045b3804190aa2d5201dc8bd122a0b5406b4025804a035c45e8001004a00ec01a81d7029e05641a8936b21ee013402e82331b1205ec084812b00c900ee0128915036e195432c802500be22940b68bf9111d00960a78001004a047401a81d7040210040ad8249047200ec12280410e1e09d45cf4041a02a20043538f66807700d40eb8401036e208432c82e109c60e9495c822104bd00960a7803503ae2fd433f803b006a075c0a39057211e04d4012403ba09e422409a901e805b283c5b74003800612b401681c5114a0104342402d895a2adc0168855168500b602080d680072b7c5b780d301ad000613b8003006a079c000867f080208cc0398f58800300d40d6805f005a023c0018001201600b45fa880104060932000c035035a017c016808f004e000c37e8001015e00b401a81ad03ce153c827935300ce43c47e982030076093412f9089026a05f40cb887900e20352057c0b50b524f5406b408f806a079c012400380be00d40d6802d03ce00940138351044e000c0b581d4805b09bc0478277006a079c137802d015e079c324402d84de00d40ef81d90ab609dc0f381b70172196438a83ff0802049c084802d005603343da825d016e05cc07f828904d109be01a81e726a609bc387819084df00d40f382770cfe4d4c0c881df04ea09ba13bc035035a079c162427584620adc883426f80ce00d40f3825f028e43fa047c035035a079c162808e84cf029c02b92f884c308cc6c4425fa1f24ae47ae411d84060472084c7151bc201e2083c0cb1d79037e084810701bd09660ed936081c308b40704049861e012415789aa83a700240e94219800e26ca06cc21901b1027e0ed84a08007000c04f425380060b8a128c003058d03be00180ee849b000c70842498006304a0aac00302a9006e2a4801a818b031400d40a9800602a2030c00300c10046008801a802f) (q (ReplayFast.packedGroup 6 0x2c0c00484e31c6604bc108803d0c7618cc00e8615024a152ca0b806f0e4e0062027c05f002e0bf402a40458056002400b8045006e138c2f693291f0d0116015801700d6043c971402d805600440ed805f042200b2015c03d031600440ed8211002e016c11a81e9008a00f40048161005607dc01087ff09c60644027810d07f2014a02dc03d03160024271801103b607940f4801702c200ac3329209042201143ff803d1cfa1704010805380de017400c402b8022076c00b803d00121a742718faf0209004601e805300d20074036802b00ea01a402d801126a601cc200803d028e3f0483c90831cb209cc316802120fe0a4c0f98cad166a3654231909b027a427a03ac06900b600449a98073080200f484e908520f63f1411890992572008405f90811042083c30e90a280e7016c03480090182048a036c069002e01b4025807303ae054c767407380d200f4788406d8012137c0eb829080d7002427140698012016c40c805b00d200f400b87ff00320174037927f01ca48241a2406980d60b046ac806903ae10f2034c06b05823564034406b808a01ac0eb831480d737840334069808a019e01e8024808b005c6cb807d012100f6004801700d201140d6803d03ba05940fd403d80d2005c02281d7035a019c001820108020b0c00c80f70c7a00f2034c00909c206b40e3406780b603b401cc1230013005c34e86590cce07bc10881e503ae002400181c7031207c40ae820b001500b626781d2801300e4004817b0cb208443ff81e503ae13140f78667002e1a74005871502ce041c0164039801205ec32c82110ffe07940eb81ef002e03dc31e8235053600e401ec535007a01ac68240098cb207940eb93530322002432c81e503ae019c01082790192032c00e8821042201a4024400980ce032c32c81e503ae07bc0bd84c300d21e3410880170d3a199c0b3935300be12ec00480930296147401e805d02260c2a034c4c302f607bc042813880cf19640f281d726a60644781866703da005a012c02b0281006600c8147002a3e0200ccf8b057a450200bc1cf00ce153c00c8003045a080418d805b080201a4012853500ee06a4105801680d3000c1f987b105950096036912122561c3c15991168033006401281e90a6608b41de40258032075c03381cf045a37ea00cc04500ce153c00c87ff0b8a05ec01292b905210096022801f0032019c2a787ff02e2005c02f81b91b910066022801f039e009432f86630cce137408884c3045a006201cc0e308d9006600d935300424c0c0c480331fba205c84b905d003240b2012c069004a08b401c406f811a001201cc59b00be011400f8067039e01bc00e93530022008400080390b8600cc9a9804b257202fc06080ef038238b430f406f80de0502012c045003e017c033854f039e1c540aa82c103660304065927d045a0a4495c854f00e60174012407385b602cc00a85551e7d01a6022801f00be01a46ac83ff02aa06e2034c067039e138c0348141045a01be2aa806d80da44aa034c1cf003a4ae401080bf0182208430f80e080cf019c056822e80cf02b40338b0300be035c5b38ad7008633fa033cb670cfa34148f48d0280b7075c0224053835a1592028c0071369011e03882b1227500be0f381eb005e0c52011c0230c122db2011c0230c12017c56e402381ae0d441b8860f27de016c57582e9088a0d441b98197119e3494011404589c219640f2403d8a6a324a000c181000100d60bf80008063085c000402fa7920002010c24f0001007e0f08000803b095c000401384960002008c2550001003e0038944801710e405c4005800a051c00a8f1c800b003c79040038332000c10981c703b608440fc800b000a0a1c387821d0ab6020404f801304464e2c008804f140900461ee805f0022014467640138002076c0cc8003038e084400581f9000a0f7410e855b0102084c12580f10b8617040e4861f0cc615f40348fa4802309a401b8360801f0af481940058002076c0cc8003038e07e410e855b0102027c10980b9049e1ca407691dd1c923912001c001001606640ed859b000608440fc8005001e4db44a98013049e464401087430cc6004438a8dad0b8500460009353031e464400f825704aa011c0a5801d049e254c9b682710ab6076433b817509ce01e40b98263188200c424e803d005e052401a80111fc21f84871403d807200ce15b8147222500c6000825504ae093c9a984e7006200e415b8fd92156446c01990dc8073433c7ee90ad0fc24382018c031006b08f40388295198d00c60179135226e438c6ce81a7032900be0178031048201ac686403180be0aac018835103aa32c40dd4031972e2d84a2e8b50805f08ec15588c706a2070a009c00f0332076c00181f90ab6001433b80b90e2a00b40c3801304ca058401783f9231a0854029402f83b607e405c87150026098c7694013839e004c00dc031056e00e47b8400f83b6000c0fc800500be003c00d8155005e02e40d980cd04d500c67b480152231004e23c8013059a08a2017c003001e076c0fc85d92321006e001800f03b607e438a809f02150046869814721a9003e00080050006076c0fc800f0e2a02e412785c30b824774063400f800a0664001855b03b607e4055800f0022464405b400f8002000c07f81db000a002c0c3816108f217dc1678c410c2a) (ReplayFast.packedGroup 5 0x1043548cc500ca15ca00bc59b04ce006400d83a5002d006e0008e2d003a17b429d4019968a0ebc00bc01301ea22f200ac02327a9004e00c8009114a00045818015002e006c06d801f0026460400484db01b5007e004801b0042000400a80d71d6238b47d485f9003a1c5400293d5004d006e00488a500022c0c00a80250bda3ac44b18e2d025229ec00f801d0232073c36d801b0276074435d8333001500964528015002e0004581802502f22b62012c00900022c0c00a801307ba04640e79119004a006c33f8032804b002400081cf02322c0c00a801307ba008445280032122016480d84ef20b100864a98000802b005400cc0d7114a2b5c0e580d0802b000404e81f503ce00bc2ae8e151e0d002e004800b0ac20a1c98d806e80232c0c000c0110002035c02f88a5118e0d4449c928701a5004602f8001114a035c0d088bc8003017c00480010022045c66680090002004408b81d5001a29640048cca800329bc000835101ad0006000801515be3b440d24015802a000c56b824501ae0064011804c80332b7c76b924713d604b4a234015801229bc008801515ae460c06b81cb0cfa1ab429a80bb06922a0200ac1ff0003002400a801115be2b1408a895b00320be402680d700420aac56c80010ada00d415a82bb13d50086788846c803302c47888312802f00241588ac4802b29bc0018adf0a9a000c76893d504a1004602f801115ba005442391e915bd005609080d6802700240af4011802211145b681b5061100462228b6e801b2d54004c01103d200240658125001a00ac00881db042207a4033400d801202f400881e90071002600881db03d2002400684e300264ae405f8017006e0f5c17e810d005209a2009c01500120034271801103b6351400b869d006e03e4009802b042207a401e8141044a00b41298061041a42cc15e8f4c802b002400684e30022076c6a280170d3a00dc1eb81e503d20bf40098da90182060c76692b90286039a006c01103d2076c00480170d3a138c0068391002a3f341ed8ecd0285005600881e90012138c0068da901824ae40158e75012a004c719812f1d7a00ac00881db042207a401e829b009211b400a8f04801b0024271802b0022076c0f48211007a005c34e800d132638cc00c8024801b0034010801103d20222006c00909c600440ed80170d3a00342c780308043004c0a68016803300440ed8009002e1a740258105002200848ee4013808a013c581801103b607a401e8009002e138c0878e331b42006400986390c2a185c09280cf01e6012c0108082802700440f4802b002e18c400985c31aa6018c04a40198022076c022804f03d2))) (q (ReplayFast.packedGroup 4 0x1c400980f51229006e00080050186005c001913923fa03f40aa816c801f00044a980d7002e0664273800700ae004c0bb913b002600540698888800f005c002800103b60794273801301ae005400d895305ce003c069820d2556001a007c013002a034c007401b81ae004c00a80d30035005e00b80150042035c00980430045005e0098015002e24b42a28b88802f004c00a8057002e03d4462400980123312011c00916b900860048ce2803700245ad400f801227e2003c009161d0016004801b00260014003805710b50016000801b000a035c009800f0042010c438402180ae03d4009400f801226940288163052a4f5492685f9041a44e4007401b801200140098169003626a4023887c8037002401140058012009400d8005002a2754001801302d200843c5887d044a01ec806803f09b500160048001002a006c01289d50332000c2b08e2d003e00743c58004804b002400d802382d2004c08d801523f2008627382b1033224b200dc0010012005400d821900ae002400a8219002602d4427401b8006066400d8e2d0ac2007400f81010289007e9e5871517cd006e004850b0331005e009804301ad005600b801501ad005e00b801980222da200bc013002e19ec01180190012029c011867b02c61aac0cd81fd014a2d0a00cc0091176) (q (ReplayFast.packedGroup 2 0x261400340058016017c06b801310aa0012005c003000e035c0058a0f0031002e000801103ea33fa003c0110075001602188bc8007013402f80148003017c008801301ae001400b80070332139c00d80010122261472588cc8003003c00b80010332000c0108e2d0ac2007400f800b12290086003800f192a) (ReplayFast.packedGroup 1 0x100be035c00980030b36034c0064001800a000402f8013000607d40cc84e70012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38724 : (runProg 6 (evenMask 217) (s38724,get4 s38724 0) p38724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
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
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h43 h46 h54 h58 h61 h63 h64 h74 h76 h84 h85 h91 h94 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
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
  have u21 := (R u85 Z1023 85)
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
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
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
  have good : Claims4 f s38724 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4478 u43 43) u107 107),(R Z7071 u74 74),(R u1 Z3 1)⟩,⟨(R u85 (R u65 Z849 65) 85),(R Z5216 u91 91),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R Z1816 u107 107),Z5612,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u63 Z2830 63),Z6174,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z247,(R (R Z4747 u76 76) u117 117),(R Z7421 u116 116),Z247⟩,⟨(R u85 Z1108 85),(R (R Z5331 u43 43) u107 107),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5705,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u121 Z3046 121),Z6422,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4859 u43 43) u76 76) u107 107),(R Z7747 u28 28),(R u65 Z424 65)⟩,⟨(R Z1282 u91 91),Z5409,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2268,(R (R Z5797 u43 43) u107 107),Z2268,Z2268⟩,⟨Z3446,(R Z6712 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4966,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5489 u91 91),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2560,(R Z5992 u28 28),Z2560,Z2560⟩,⟨(R (R Z3939 u43 43) u107 107),Z6866,(R (R Z3939 u43 43) u107 107),(R (R Z3939 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4567,(R (R Z7131 u28 28) u74 74),(R u65 Z23 65)⟩,⟨(R u84 Z902 84),Z5253,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1832,Z5635,Z1832,Z1832⟩,⟨(R Z2876 u127 127),Z6252,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4788 u76 76),(R Z7486 u116 116),(R Z296 u69 69)⟩,⟨(R u71 Z1161 71),Z5352,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2024 u104 104),Z5727,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3204 126),Z6510,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z493,(R Z4877 u76 76),Z7779,Z493⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5432 u91 91),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z5819 u117 117),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3545,(R (R Z6746 u74 74) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z720 7),Z4995,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R (R Z5512 u43 43) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,Z6028,Z2623,Z2623⟩,⟨(R Z4062 u91 91),(R Z6893 u74 74),(R Z4062 u91 91),(R Z4062 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4613 u43 43) u107 107),Z7198,(R u1 Z43 1)⟩,⟨(R u84 Z950 84),(R (R (R Z5281 u43 43) u107 107) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1871,Z5661,Z1871,Z1871⟩,⟨(R u57 Z2941 57),Z6314,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4806 u76 76) u91 91),(R Z7591 u28 28),(R u71 Z322 71)⟩,⟨(R Z1205 u20 20),Z5370,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2115 121),Z5750,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3351,(R Z6558 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z557,(R Z4922 u91 91),(R Z7830 u116 116),Z557⟩,⟨(R u85 Z1487 85),(R Z5452 u91 91),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2431,(R Z5843 u117 117),Z2431,Z2431⟩,⟨Z3649,Z6785,Z3649,Z3649⟩⟩,⟨⟨Z764,(R (R Z5024 u43 43) u107 107),Z764,Z764⟩,⟨Z1741,Z5549,Z1741,Z1741⟩,⟨(R Z2663 u116 116),Z6074,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4266,Z6939,Z4266,Z4266⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4687,(R Z7270 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5308 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5683 u117 117),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2960 121),Z6374,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4836 u76 76),(R Z7703 u116 116),(R u7 Z342 7)⟩,⟨(R u84 Z1227 84),(R (R Z5388 u43 43) u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2185 u74 74) u110 110),Z5772,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3388,Z6628,Z3388,Z3388⟩⟩,⟨⟨Z631,Z4946,Z631,Z631⟩,⟨(R Z1600 u91 91),(R Z5470 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z5954,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3752,(R Z6844 u28 28),Z3752,Z3752⟩⟩,⟨⟨Z800,(R Z5052 u117 117),Z800,Z800⟩,⟨Z1761,(R Z5581 u117 117),Z1761,Z1761⟩,⟨Z2731,(R Z6128 u74 74),Z2731,Z2731⟩,⟨(R Z4345 u91 91),(R Z7014 u116 116),(R Z4345 u91 91),(R Z4345 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4519 u43 43) u107 107),(R Z7075 u74 74),(R u1 Z7 1)⟩,⟨Z869,(R (R Z5226 u43 43) u107 107),Z869,Z869⟩,⟨Z1820,(R (R Z5619 u43 43) u107 107),Z1820,Z1820⟩,⟨(R u63 Z2836 63),Z6190,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z270,(R (R Z4769 u76 76) u91 91),(R Z7446 u28 28),Z270⟩,⟨Z1115,(R Z5336 u117 117),Z1115,Z1115⟩,⟨(R u7 Z1990 7),Z5712,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6440,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4863 u76 76),(R Z7753 u28 28),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5418 u91 91),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2285,(R (R Z5802 u43 43) u107 107),Z2285,Z2285⟩,⟨Z3471,Z6723,Z3471,Z3471⟩⟩,⟨⟨(R (R Z700 u74 74) u110 110),Z4973,(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨Z1659,(R Z5494 u91 91),Z1659,Z1659⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6000,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R Z3974 u76 76),(R Z6879 u116 116),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4583,(R (R Z7136 u28 28) u74 74),(R u65 Z31 65)⟩,⟨(R u84 Z906 84),(R Z5264 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u40 Z1836 40),Z5641,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2885,Z6268,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z304 7),(R Z4792 u76 76),(R Z7527 u28 28),(R u7 Z304 7)⟩,⟨(R u85 (R u71 Z1169 71) 85),Z5356,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u40 Z2041 40),Z5732,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z6524,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4885 u76 76) u117 117),(R Z7792 u116 116),(R Z518 u43 43)⟩,⟨Z1433,(R Z5436 u91 91),Z1433,Z1433⟩,⟨(R Z2342 u110 110),(R Z5824 u117 117),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3550,Z6756,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z733 71),Z5006,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1723,Z5516,Z1723,Z1723⟩,⟨Z2632,Z6036,Z2632,Z2632⟩,⟨Z4094,(R Z6898 u74 74),Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4639,Z7224,(R u65 Z64 65)⟩,⟨(R u84 Z999 84),Z5287,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1883,Z5667,Z1883,Z1883⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6334,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4811 u76 76) u91 91),(R Z7596 u28 28),(R u71 Z330 71)⟩,⟨(R u84 Z1209 84),Z5375,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2128 121),(R (R Z5756 u43 43) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3357,(R Z6568 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4930,Z7850,(R (R Z572 u28 28) u140 140)⟩,⟨Z1554,(R Z5457 u91 91),Z1554,Z1554⟩,⟨(R Z2451 u127 127),(R Z5848 u117 117),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3665,(R Z6791 u116 116),Z3665,Z3665⟩⟩,⟨⟨Z775,(R Z5032 u117 117),Z775,Z775⟩,⟨Z1749,(R (R Z5557 u43 43) u107 107),Z1749,Z1749⟩,⟨Z2668,Z6092,Z2668,Z2668⟩,⟨(R (R Z4279 u43 43) u107 107),(R Z6961 u28 28),(R (R Z4279 u43 43) u107 107),(R (R Z4279 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨Z156,(R Z4715 u117 117),Z7299,Z156⟩,⟨(R (R u85 (R Z1072 u69 69) 85) u117 117),(R Z5315 u91 91),(R (R u85 (R Z1072 u69 69) 85) u117 117),(R (R u85 (R Z1072 u69 69) 85) u117 117)⟩,⟨Z1931,(R Z5689 u117 117),Z1931,Z1931⟩,⟨(R u121 Z2964 121),Z6392,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4843 u76 76),(R Z7728 u116 116),(R u71 Z362 71)⟩,⟨(R u57 Z1239 57),(R Z5393 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2253,Z5777,Z2253,Z2253⟩,⟨Z3415,(R Z6646 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z644,Z4950,Z644,Z644⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R Z5475 u43 43) u91 91) u107 107),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u57 Z2509 57),Z5962,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3757,Z6848,Z3757,Z3757⟩⟩,⟨⟨(R Z807 u76 76),Z5198,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1765,(R (R Z5589 u43 43) u107 107),Z1765,Z1765⟩,⟨(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),(R Z6136 u74 74),(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181)⟩,⟨(R Z4361 u91 91),Z7024,(R Z4361 u91 91),(R Z4361 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4543,(R (R Z7097 u28 28) u74 74),(R u1 Z14 1)⟩,⟨(R Z887 u20 20),Z5237,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 Z1824 40),(R (R Z5623 u43 43) u107 107),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u63 Z2843 63),Z6208,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z288,(R Z4777 u76 76),Z7453,Z288⟩,⟨Z1129,Z5342,Z1129,Z1129⟩,⟨(R u7 Z1996 7),(R (R Z5717 u43 43) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3107,Z6448,Z3107,Z3107⟩⟩,⟨⟨Z450,(R (R (R Z4868 u43 43) u76 76) u107 107),(R (R Z7768 u28 28) u116 116),Z450⟩,⟨(R Z1336 u94 94),(R (R (R Z5422 u43 43) u91 91) u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R (R Z5807 u43 43) u107 107) u117 117),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3489,(R Z6731 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z4979,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R u65 Z1689 65),(R (R Z5499 u91 91) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u116 116),Z6008,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R Z4011 u76 76),(R Z6884 u74 74),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4595 u43 43) u107 107),(R (R Z7150 u74 74) u116 116),Z35⟩,⟨Z917,Z5270,Z917,Z917⟩,⟨Z1848,(R Z5647 u117 117),Z1848,Z1848⟩,⟨Z2908,(R Z6288 u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z310 7),(R Z4796 u76 76),Z7549,(R u7 Z310 7)⟩,⟨(R u71 Z1175 71),Z5360,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u40 Z2052 40),Z5738,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3318,Z6532,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4891 u76 76),(R Z7806 u116 116),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1447,(R Z5441 u91 91),Z1447,Z1447⟩,⟨Z2347,Z5829,Z2347,Z2347⟩,⟨Z3633,Z6764,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z742 71),Z5015,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1731,Z5534,Z1731,Z1731⟩,⟨Z2655,Z6048,Z2655,Z2655⟩,⟨(R Z4107 u117 117),Z6911,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4662,(R Z7251 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z1007 84),(R Z5294 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1894,(R (R Z5672 u43 43) u107 107),Z1894,Z1894⟩,⟨(R u121 Z2952 121),(R Z6344 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z334,(R Z4824 u76 76),Z7604,Z334⟩,⟨Z1217,Z5379,Z1217,Z1217⟩,⟨Z2145,Z5761,Z2145,Z2145⟩,⟨Z3375,Z6590,Z3375,Z3375⟩⟩,⟨⟨Z615,(R Z4937 u91 91),Z615,Z615⟩,⟨(R u63 Z1560 63),(R Z5461 u91 91),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u40 Z2459 40),Z5855,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3692,Z6811,Z3692,Z3692⟩⟩,⟨⟨Z780,Z5039,Z780,Z780⟩,⟨Z1753,Z5563,Z1753,Z1753⟩,⟨Z2674,(R Z6104 u74 74),Z2674,Z2674⟩,⟨(R Z4299 u117 117),(R Z6993 u28 28),(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4736 u76 76) u91 91),(R Z7355 u28 28),(R Z165 u20 20)⟩,⟨Z1076,(R Z5319 u91 91),Z1076,Z1076⟩,⟨Z1957,(R Z5694 u117 117),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6400,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4849 u76 76),(R Z7734 u28 28),(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),Z5398,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2257,Z5786,Z2257,Z2257⟩,⟨Z3424,Z6664,Z3424,Z3424⟩⟩,⟨⟨(R Z650 u69 69),(R Z4956 u91 91),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z5479 u43 43) u91 91) u107 107),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2518 57),Z5972,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3799,(R Z6854 u116 116),Z3799,Z3799⟩⟩,⟨⟨Z811,Z5206,Z811,Z811⟩,⟨(R Z1791 u43 43),(R (R Z5599 u43 43) u107 107),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 Z2815 126),(R Z6148 u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4406 u117 117),(R Z7038 u74 74),(R Z4406 u117 117),(R Z4406 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4562,(R (R Z7126 u74 74) u116 116),(R u1 Z18 1)⟩,⟨(R u84 Z894 84),Z5241,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1828,(R Z5628 u117 117),Z1828,Z1828⟩,⟨(R (R Z2872 u117 117) u127 127),Z6232,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z292,(R Z4781 u76 76),(R Z7466 u116 116),Z292⟩,⟨(R u7 Z1146 7),Z5346,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R (R (R Z5721 u43 43) u107 107) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6500,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z457,(R (R (R (R Z4872 u43 43) u76 76) u107 107) u117 117),(R Z7774 u116 116),Z457⟩,⟨Z1352,(R Z5426 u91 91),Z1352,Z1352⟩,⟨Z2313,(R (R (R Z5812 u43 43) u107 107) u117 117),Z2313,Z2313⟩,⟨Z3501,(R (R Z6738 u28 28) u74 74),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z713 7),Z4985,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R (R Z5504 u91 91) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2612 u116 116),Z6020,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R Z4027 u76 76),(R Z6888 u74 74),(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4606 u43 43) u107 107) u117 117),(R (R Z7172 u74 74) u116 116),(R u1 Z39 1)⟩,⟨(R Z941 u20 20),Z5275,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5654 u43 43) u107 107),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6300,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4802 u76 76) u91 91),(R Z7578 u28 28),(R u7 Z317 7)⟩,⟨Z1196,Z5365,Z1196,Z1196⟩,⟨(R u40 Z2056 40),(R Z5743 u117 117),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z3323,(R Z6544 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z550,(R (R Z4898 u76 76) u117 117),(R Z7821 u116 116),Z550⟩,⟨(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),(R Z5448 u91 91),(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2411 63),Z5838,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3642,(R Z6777 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z749 71),Z5019,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1736,(R (R Z5542 u43 43) u107 107),Z1736,Z1736⟩,⟨Z2659,Z6060,Z2659,Z2659⟩,⟨(R (R Z4219 u43 43) u107 107),Z6926,(R (R Z4219 u43 43) u107 107),(R (R Z4219 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4667,Z7257,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5299 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1919 u69 69),(R (R (R Z5676 u43 43) u107 107) u117 117),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2956 121),Z6360,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4831 u76 76),(R (R Z7695 u28 28) u116 116),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1223,(R (R Z5384 u43 43) u107 107),Z1223,Z1223⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z5766,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3382,Z6602,Z3382,Z3382⟩⟩,⟨⟨Z625,Z4942,Z625,Z625⟩,⟨(R u63 Z1566 63),(R Z5466 u91 91),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z5863 u117 117),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3726,(R Z6839 u28 28),Z3726,Z3726⟩⟩,⟨⟨Z788,Z5044,Z788,Z788⟩,⟨Z1757,Z5574,Z1757,Z1757⟩,⟨Z2683,(R Z6114 u74 74),Z2683,Z2683⟩,⟨(R Z4322 u91 91),Z7001,(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4741 u76 76),Z7404,(R Z189 u76 76)⟩,⟨(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R Z5323 u91 91) u117 117),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5699,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z3022 57),(R Z6412 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4854 u76 76),(R Z7741 u28 28),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z5403,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2261,(R (R (R Z5792 u43 43) u107 107) u117 117),Z2261,Z2261⟩,⟨Z3430,(R Z6694 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z654,(R Z4961 u91 91),Z654,Z654⟩,⟨Z1638,(R (R Z5484 u91 91) u117 117),Z1638,Z1638⟩,⟨(R u121 Z2541 121),Z5980,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3854,Z6860,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z840 65),(R Z5212 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,Z5603,Z1803,Z1803⟩,⟨Z2825,(R (R Z6164 u74 74) u116 116),Z2825,Z2825⟩,⟨(R (R Z4434 u43 43) u107 107),(R (R Z7051 u74 74) u116 116),(R (R Z4434 u43 43) u107 107),(R (R Z4434 u43 43) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4494,(R (R Z7072 u28 28) u74 74),(R u1 Z4 1)⟩,⟨(R u85 (R u65 Z854 65) 85),(R (R Z5218 u91 91) u117 117),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R Z1817 u107 107),(R Z5613 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2831,Z6176,Z2831,Z2831⟩⟩,⟨⟨Z267,(R Z4748 u76 76),Z7437,Z267⟩,⟨(R u85 Z1109 85),Z5332,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R Z5708 u43 43) u107 107),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6424,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4860 u76 76),(R Z7748 u28 28),(R u65 Z427 65)⟩,⟨Z1288,(R Z5412 u117 117),Z1288,Z1288⟩,⟨Z2279,(R (R (R Z5798 u43 43) u107 107) u117 117),Z2279,Z2279⟩,⟨Z3449,(R Z6713 u74 74),Z3449,Z3449⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4968,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5490 u91 91) u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2564,Z5994,Z2564,Z2564⟩,⟨Z3947,(R Z6867 u116 116),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4574 u117 117),(R (R Z7133 u28 28) u74 74),(R u65 Z25 65)⟩,⟨(R u84 Z903 84),(R Z5254 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1833,Z5636,Z1833,Z1833⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6256 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4789 u76 76),(R Z7488 u116 116),(R Z297 u69 69)⟩,⟨(R u71 Z1163 71),Z5353,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u40 Z2035 40),(R Z5728 u117 117),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6512,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z499,(R (R Z4879 u76 76) u117 117),(R Z7780 u116 116),Z499⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5433 u91 91),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2332,Z5820,Z2332,Z2332⟩,⟨Z3546,Z6749,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z722 7),Z5000,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z5513,Z1706,Z1706⟩,⟨Z2626,(R Z6030 u74 74),Z2626,Z2626⟩,⟨Z4067,(R Z6894 u74 74),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4614 u43 43) u107 107),Z7199,(R u1 Z44 1)⟩,⟨(R Z969 u91 91),(R (R Z5282 u43 43) u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1873,(R (R Z5663 u43 43) u107 107),Z1873,Z1873⟩,⟨(R u57 Z2945 57),Z6316,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4807 u76 76) u91 91),(R Z7593 u28 28),(R u71 Z327 71)⟩,⟨Z1206,Z5371,Z1206,Z1206⟩,⟨(R u121 Z2117 121),(R (R Z5753 u43 43) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3352,(R Z6560 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z559,Z4924,Z7831,Z559⟩,⟨(R u85 Z1490 85),(R Z5454 u91 91),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R (R Z2448 u107 107) u127 127),Z5844,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3651,Z6786,Z3651,Z3651⟩⟩,⟨⟨Z770,(R (R (R Z5025 u43 43) u107 107) u117 117),Z770,Z770⟩,⟨Z1743,(R (R Z5552 u43 43) u107 107),Z1743,Z1743⟩,⟨(R Z2664 u116 116),Z6076,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4274,Z6940,Z4274,Z4274⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4694 u117 117),(R Z7276 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 Z1051 85),Z5310,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1924,Z5684,Z1924,Z1924⟩,⟨(R u121 Z2961 121),Z6376,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4838 u76 76),(R Z7710 u116 116),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1228,Z5390,Z1228,Z1228⟩,⟨(R (R Z2187 u74 74) u110 110),Z5774,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3390,Z6632,Z3390,Z3390⟩⟩,⟨⟨Z632,Z4947,Z632,Z632⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5471 u91 91),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R Z2505 u104 104) u128 128),Z5956,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3753,(R Z6845 u28 28),Z3753,Z3753⟩⟩,⟨⟨Z804,Z5054,Z804,Z804⟩,⟨Z1762,(R Z5582 u117 117),Z1762,Z1762⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z6130 u28 28) u74 74),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R Z4347 u91 91),Z7016,(R Z4347 u91 91),(R Z4347 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4526,(R Z7078 u74 74),(R u1 Z9 1)⟩,⟨Z881,(R Z5231 u117 117),Z881,Z881⟩,⟨Z1821,(R (R Z5620 u43 43) u107 107),Z1821,Z1821⟩,⟨(R u63 Z2839 63),Z6192,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z271,(R Z4771 u76 76),(R Z7449 u28 28),Z271⟩,⟨Z1118,Z5338,Z1118,Z1118⟩,⟨(R u7 Z1992 7),(R Z5713 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z6442 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4864 u76 76) u117 117),(R Z7763 u28 28),(R Z436 u74 74)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5419 u91 91),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R (R Z5803 u43 43) u107 107) u117 117),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3472,Z6724,Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z4975 u117 117),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u1 Z1663 1),(R (R Z5495 u91 91) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6002,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z3986 u76 76),(R Z6881 u116 116),(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4590 u43 43) u107 107),(R Z7141 u74 74),(R u65 Z32 65)⟩,⟨Z909,Z5266,Z909,Z909⟩,⟨(R u40 Z1837 40),(R Z5643 u117 117),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u40 Z2888 40),Z6270,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4793 u76 76),Z7531,(R u7 Z306 7)⟩,⟨(R u85 (R u71 Z1171 71) 85),Z5357,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u40 Z2042 40),(R Z5734 u117 117),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z6526 u116 116),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4886 u76 76),(R Z7794 u116 116),(R Z519 u43 43)⟩,⟨(R u84 Z1435 84),(R Z5437 u91 91),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2344 u110 110),Z5825,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3551,Z6757,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z736 71),Z5009,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1724,(R Z5517 u117 117),Z1724,Z1724⟩,⟨(R Z2635 u179 179),Z6040,(R Z2635 u179 179),(R Z2635 u179 179)⟩,⟨Z4098,(R (R Z6899 u74 74) u116 116),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4642,(R Z7225 u116 116),(R u65 Z65 65)⟩,⟨(R u84 Z1001 84),(R Z5288 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1885,(R Z5668 u117 117),Z1885,Z1885⟩,⟨(R u121 Z2949 121),Z6338,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4813 u76 76),Z7598,(R u71 Z331 71)⟩,⟨Z1212,Z5376,Z1212,Z1212⟩,⟨(R Z2131 u107 107),(R (R (R Z5757 u43 43) u107 107) u117 117),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3359,Z6572,Z3359,Z3359⟩⟩,⟨⟨Z599,Z4931,(R Z7851 u116 116),Z599⟩,⟨Z1555,(R Z5458 u91 91),Z1555,Z1555⟩,⟨(R (R Z2452 u107 107) u127 127),Z5850,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3689,Z6803,Z3689,Z3689⟩⟩,⟨⟨Z777,Z5036,Z777,Z777⟩,⟨Z1750,Z5559,Z1750,Z1750⟩,⟨Z2669,(R Z6094 u116 116),Z2669,Z2669⟩,⟨Z4286,Z6965,Z4286,Z4286⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4723,Z7300,(R Z162 u20 20)⟩,⟨(R (R u85 (R Z1073 u69 69) 85) u117 117),(R Z5316 u91 91),(R (R u85 (R Z1073 u69 69) 85) u117 117),(R (R u85 (R Z1073 u69 69) 85) u117 117)⟩,⟨(R u40 Z1937 40),Z5690,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6394 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4844 u76 76),Z7729,(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),Z5394,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,(R Z5779 u117 117),Z2254,Z2254⟩,⟨Z3417,(R Z6648 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R Z646 u69 69),(R Z4952 u91 91),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5476 u43 43) u91 91) u107 107),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u57 Z2512 57),Z5964,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3793,Z6849,Z3793,Z3793⟩⟩,⟨⟨Z808,(R (R Z5199 u43 43) u107 107),Z808,Z808⟩,⟨(R Z1787 u43 43),Z5590,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u126 Z2809 126),(R Z6138 u74 74),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4363 u91 91),(R Z7025 u116 116),(R Z4363 u91 91),(R Z4363 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4547,(R Z7103 u74 74),(R u1 Z15 1)⟩,⟨(R Z888 u20 20),(R (R Z5238 u43 43) u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 Z1825 40),Z5625,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2848,Z6212,Z2848,Z2848⟩⟩,⟨⟨Z289,(R Z4778 u76 76),Z7457,Z289⟩,⟨(R u7 Z1135 7),(R (R Z5343 u43 43) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R (R Z5718 u43 43) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6494 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z452,(R (R (R Z4869 u43 43) u76 76) u107 107),Z7769,Z452⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5423 u91 91),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R Z2294 u76 76),(R (R Z5808 u43 43) u107 107),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3491,(R Z6732 u74 74),Z3491,Z3491⟩⟩,⟨⟨Z705,Z4981,Z705,Z705⟩,⟨(R u65 Z1692 65),(R Z5500 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u116 116),Z6014,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R (R (R Z4013 u43 43) u76 76) u107 107),(R Z6885 u74 74),(R (R (R Z4013 u43 43) u76 76) u107 107),(R (R (R Z4013 u43 43) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4598 u43 43) u107 107),(R (R Z7156 u74 74) u116 116),(R u1 Z36 1)⟩,⟨Z935,Z5271,Z935,Z935⟩,⟨Z1853,(R Z5648 u117 117),Z1853,Z1853⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6292,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4797 u76 76),(R Z7550 u116 116),(R u7 Z314 7)⟩,⟨Z1182,Z5361,Z1182,Z1182⟩,⟨(R u40 Z2053 40),(R Z5739 u117 117),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3319,(R Z6536 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4892 u76 76),(R Z7813 u116 116),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1459,(R (R (R Z5445 u43 43) u91 91) u107 107),Z1459,Z1459⟩,⟨Z2401,(R Z5832 u117 117),Z2401,Z2401⟩,⟨Z3635,(R Z6769 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z745 71),Z5016,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1732,Z5537,Z1732,Z1732⟩,⟨Z2656,Z6050,Z2656,Z2656⟩,⟨Z4115,Z6919,Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4663,(R Z7253 u28 28),(R Z87 u74 74)⟩,⟨(R u84 Z1008 84),Z5295,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1898,(R (R Z5673 u43 43) u107 107),Z1898,Z1898⟩,⟨(R u121 Z2953 121),Z6348,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4827 u76 76),Z7605,(R u7 Z335 7)⟩,⟨(R u84 Z1219 84),Z5380,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2151,Z5763,Z2151,Z2151⟩,⟨Z3376,Z6592,Z3376,Z3376⟩⟩,⟨⟨Z620,Z4938,Z620,Z620⟩,⟨(R u63 Z1562 63),(R Z5462 u91 91),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2461,(R Z5857 u117 117),Z2461,Z2461⟩,⟨Z3694,Z6815,Z3694,Z3694⟩⟩,⟨⟨Z782,Z5040,Z782,Z782⟩,⟨Z1754,Z5566,Z1754,Z1754⟩,⟨Z2677,(R Z6108 u74 74),Z2677,Z2677⟩,⟨Z4303,(R Z6994 u28 28),Z4303,Z4303⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4738 u76 76),(R Z7375 u116 116),(R Z166 u20 20)⟩,⟨Z1088,(R Z5320 u91 91),Z1088,Z1088⟩,⟨Z1960,Z5695,Z1960,Z1960⟩,⟨Z3018,Z6406,Z3018,Z3018⟩⟩,⟨⟨(R Z386 u104 104),(R (R (R Z4850 u43 43) u76 76) u107 107),(R Z7735 u28 28),(R Z386 u104 104)⟩,⟨(R u57 Z1253 57),(R Z5399 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2258,(R (R Z5789 u43 43) u107 107),Z2258,Z2258⟩,⟨Z3425,(R Z6666 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R Z651 u69 69),(R (R (R Z4957 u43 43) u91 91) u107 107),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5481 u91 91),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2524 57),Z5974,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3800,Z6856,Z3800,Z3800⟩⟩,⟨⟨(R u1 Z814 1),(R Z5208 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1792,Z5600,Z1792,Z1792⟩,⟨(R u126 Z2816 126),(R Z6154 u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4409,(R Z7042 u74 74),Z4409,Z4409⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4563,(R (R Z7128 u28 28) u74 74),(R u65 Z19 65)⟩,⟨Z897,(R Z5243 u117 117),Z897,Z897⟩,⟨(R u40 Z1829 40),Z5629,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6236,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z293,(R Z4782 u76 76),Z7468,Z293⟩,⟨(R u7 Z1148 7),Z5347,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),(R (R Z5722 u43 43) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6502,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z459,(R (R (R Z4873 u43 43) u76 76) u107 107),Z7775,Z459⟩,⟨Z1353,(R (R Z5427 u91 91) u117 117),Z1353,Z1353⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z5814 u43 43) u107 107),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3503,(R Z6740 u74 74),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z714 7),Z4986,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R Z5506 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z6022 u116 116),Z2613,Z2613⟩,⟨(R Z4030 u76 76),(R Z6890 u74 74),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4607 u43 43) u107 107) u117 117),Z7191,(R u1 Z40 1)⟩,⟨(R Z942 u20 20),(R (R Z5277 u43 43) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1868 u116 116),Z5656,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6308,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4803 u76 76) u91 91),(R Z7588 u28 28),(R u71 Z319 71)⟩,⟨Z1197,Z5366,Z1197,Z1197⟩,⟨Z2083,Z5744,Z2083,Z2083⟩,⟨Z3325,(R Z6546 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z551,(R (R Z4899 u76 76) u117 117),Z7827,Z551⟩,⟨(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R Z5449 u91 91),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2415 63),(R Z5839 u117 117),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3644,Z6782,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5021 u43 43) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1738,Z5544,Z1738,Z1738⟩,⟨(R Z2660 u116 116),Z6066,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4239 u117 117),(R Z6930 u116 116),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4679 u117 117),Z7262,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5301,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z5677 u43 43) u107 107),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u121 Z2957 121),(R Z6362 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4832 u76 76),(R Z7696 u28 28),(R u7 Z339 7)⟩,⟨Z1224,(R (R Z5385 u43 43) u107 107),Z1224,Z1224⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z5768,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3384,Z6614,Z3384,Z3384⟩⟩,⟨⟨Z626,(R (R Z4943 u43 43) u107 107),Z626,Z626⟩,⟨(R u63 Z1569 63),(R Z5467 u91 91),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2487,(R Z5864 u117 117),Z2487,Z2487⟩,⟨Z3727,(R Z6840 u28 28),Z3727,Z3727⟩⟩,⟨⟨Z794,Z5045,Z794,Z794⟩,⟨Z1758,Z5575,Z1758,Z1758⟩,⟨(R Z2689 u20 20),(R Z6118 u74 74),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨(R Z4325 u91 91),Z7003,(R Z4325 u91 91),(R Z4325 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4742 u43 43) u76 76) u107 107),(R Z7409 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5324 u91 91),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5700,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6414,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4855 u76 76) u117 117),(R Z7742 u28 28),(R u1 Z396 1)⟩,⟨(R u121 Z1271 121),(R Z5404 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2262,(R (R Z5793 u43 43) u107 107),Z2262,Z2262⟩,⟨Z3441,(R Z6704 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z657,(R (R Z4962 u91 91) u117 117),Z657,Z657⟩,⟨Z1640,(R Z5485 u91 91),Z1640,Z1640⟩,⟨(R u121 Z2542 121),Z5986,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3866,(R Z6861 u116 116),Z3866,Z3866⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R (R (R Z5213 u43 43) u91 91) u107 107),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R Z1813 u107 107),(R (R Z5608 u43 43) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2826,(R Z6166 u74 74),Z2826,Z2826⟩,⟨Z4447,(R Z7060 u74 74),Z4447,Z4447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4506,(R Z7073 u74 74),(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z856 65) 85),(R Z5219 u91 91),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1818,(R (R Z5617 u43 43) u107 107),Z1818,Z1818⟩,⟨Z2832,Z6180,Z2832,Z2832⟩⟩,⟨⟨Z268,(R Z4749 u76 76),(R Z7442 u116 116),Z268⟩,⟨(R u85 Z1112 85),Z5333,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5709,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z3071,Z6428,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),(R Z4861 u76 76),(R Z7751 u28 28),(R u65 Z428 65)⟩,⟨Z1296,(R Z5413 u117 117),Z1296,Z1296⟩,⟨Z2280,(R (R Z5799 u43 43) u107 107),Z2280,Z2280⟩,⟨Z3469,Z6715,Z3469,Z3469⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z4970 u43 43) u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1657 u128 128),(R Z5491 u91 91),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2576,Z5996,Z2576,Z2576⟩,⟨Z3951,(R Z6872 u116 116),Z3951,Z3951⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4575 u117 117),(R (R Z7134 u28 28) u74 74),(R u65 Z26 65)⟩,⟨(R u84 Z904 84),Z5255,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1834,(R Z5639 u117 117),Z1834,Z1834⟩,⟨Z2878,Z6260,Z2878,Z2878⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4790 u43 43) u76 76) u107 107),(R Z7491 u28 28),(R Z298 u69 69)⟩,⟨(R u71 Z1165 71),(R (R Z5354 u43 43) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u40 Z2036 40),Z5729,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u63 Z3229 63),Z6518,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z514,(R Z4883 u76 76),Z7781,Z514⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R (R Z5434 u43 43) u91 91) u107 107),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2334,Z5821,Z2334,Z2334⟩,⟨Z3547,Z6753,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z723 7),Z5002,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z5514,Z1712,Z1712⟩,⟨Z2630,(R Z6032 u74 74),Z2630,Z2630⟩,⟨Z4082,(R Z6895 u74 74),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4615 u43 43) u107 107),(R Z7200 u116 116),(R u1 Z45 1)⟩,⟨(R u84 Z997 84),(R (R Z5283 u43 43) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1876,Z5664,Z1876,Z1876⟩,⟨(R u57 Z2946 57),Z6324,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4808 u76 76) u91 91),(R Z7594 u28 28),(R u71 Z328 71)⟩,⟨(R Z1207 u20 20),(R (R Z5373 u43 43) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2119 121),(R (R Z5754 u43 43) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3353,(R (R Z6562 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z561,Z4927,Z7839,Z561⟩,⟨(R Z1496 u94 94),(R (R (R Z5455 u43 43) u91 91) u107 107),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2449 u107 107),Z5845,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3661,Z6789,Z3661,Z3661⟩⟩,⟨⟨Z771,(R (R Z5026 u43 43) u107 107),Z771,Z771⟩,⟨Z1744,(R (R Z5553 u43 43) u107 107),Z1744,Z1744⟩,⟨Z2665,Z6080,Z2665,Z2665⟩,⟨Z4275,(R Z6944 u116 116),Z4275,Z4275⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4710 u117 117),Z7291,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 Z1054 85),(R Z5313 u91 91),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u40 Z1925 40),Z5685,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2962 121),Z6380,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R (R Z4840 u43 43) u76 76) u107 107),Z7715,(R u40 (R u7 Z344 7) 40)⟩,⟨Z1232,Z5391,Z1232,Z1232⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z5775 u117 117),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3412,Z6638,Z3412,Z3412⟩⟩,⟨⟨Z635,(R Z4948 u117 117),Z635,Z635⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R (R Z5473 u43 43) u91 91) u107 107),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z5958 u74 74),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3754,(R (R Z6846 u28 28) u116 116),Z3754,Z3754⟩⟩,⟨⟨(R Z805 u76 76),(R Z5193 u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1763,Z5584,Z1763,Z1763⟩,⟨(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R (R Z6132 u28 28) u74 74),(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181)⟩,⟨(R (R Z4355 u91 91) u117 117),Z7019,(R (R Z4355 u91 91) u117 117),(R (R Z4355 u91 91) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4531,(R (R Z7080 u74 74) u116 116),(R u1 Z12 1)⟩,⟨Z882,Z5233,Z882,Z882⟩,⟨Z1822,(R (R (R Z5621 u43 43) u107 107) u117 117),Z1822,Z1822⟩,⟨(R u63 Z2840 63),(R Z6196 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z272,(R Z4774 u76 76),(R Z7450 u28 28),Z272⟩,⟨Z1121,Z5340,Z1121,Z1121⟩,⟨(R u7 Z1993 7),Z5714,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6444 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z443,(R Z4865 u76 76),(R (R Z7764 u28 28) u116 116),Z443⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5420 u91 91),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5804 u43 43) u107 107),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3475,Z6725,Z3475,Z3475⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4976,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u1 Z1666 1),(R Z5496 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6004,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R Z4002 u76 76),Z6882,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4591 u43 43) u107 107),(R (R Z7143 u74 74) u116 116),(R u65 Z33 65)⟩,⟨Z910,(R (R Z5268 u43 43) u107 107),Z910,Z910⟩,⟨Z1838,Z5644,Z1838,Z1838⟩,⟨(R u40 Z2897 40),Z6272,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4794 u76 76),(R Z7537 u116 116),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),Z5358,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u40 Z2044 40),Z5735,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z6528 u116 116),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4889 u76 76),(R Z7796 u116 116),(R (R Z540 u76 76) u91 91)⟩,⟨(R u84 Z1438 84),(R Z5438 u91 91),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2345 u110 110),Z5826,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3613,Z6760,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5012 u43 43) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1726,Z5519,Z1726,Z1726⟩,⟨Z2651,Z6042,Z2651,Z2651⟩,⟨Z4099,(R Z6900 u74 74),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4658 u117 117),(R Z7248 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),Z5289,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1888,Z5669,Z1888,Z1888⟩,⟨(R u121 Z2950 121),Z6340,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4817 u43 43) u76 76) u107 107),Z7601,(R u71 Z332 71)⟩,⟨(R u84 Z1213 84),Z5377,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2136,(R (R Z5758 u43 43) u107 107),Z2136,Z2136⟩,⟨Z3372,Z6576,Z3372,Z3372⟩⟩,⟨⟨Z606,(R Z4933 u117 117),(R Z7852 u116 116),Z606⟩,⟨(R u63 Z1557 63),(R Z5459 u91 91),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5853 u117 117),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3690,(R Z6804 u116 116),Z3690,Z3690⟩⟩,⟨⟨Z778,Z5037,Z778,Z778⟩,⟨Z1751,Z5561,Z1751,Z1751⟩,⟨Z2671,Z6100,Z2671,Z2671⟩,⟨Z4290,Z6986,Z4290,Z4290⟩⟩⟩,⟨⟨⟨Z163,(R Z4734 u76 76),(R Z7305 u116 116),Z163⟩,⟨(R (R u85 (R Z1074 u69 69) 85) u117 117),(R Z5317 u91 91),(R (R u85 (R Z1074 u69 69) 85) u117 117),(R (R u85 (R Z1074 u69 69) 85) u117 117)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5691,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6396 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4846 u76 76),(R Z7730 u116 116),(R u71 Z365 71)⟩,⟨(R u57 Z1244 57),Z5395,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2255,(R Z5783 u117 117),Z2255,Z2255⟩,⟨Z3420,Z6650,Z3420,Z3420⟩⟩,⟨⟨(R Z647 u69 69),(R Z4953 u91 91),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1606,(R (R (R (R Z5477 u43 43) u91 91) u107 107) u117 117),Z1606,Z1606⟩,⟨(R u57 Z2515 57),Z5968,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3794,Z6852,Z3794,Z3794⟩⟩,⟨⟨(R Z809 u76 76),Z5202,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1788,Z5596,Z1788,Z1788⟩,⟨(R u126 Z2812 126),(R Z6142 u74 74),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4371,Z7026,Z4371,Z4371⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4554 u43 43) u107 107),(R Z7104 u74 74),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),Z5239,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1826,Z5626,Z1826,Z1826⟩,⟨Z2857,Z6224,Z2857,Z2857⟩⟩,⟨⟨Z290,(R Z4779 u76 76),Z7458,Z290⟩,⟨(R u7 Z1137 7),Z5344,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R (R Z5719 u43 43) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6496 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z453,(R (R (R Z4870 u43 43) u76 76) u107 107),Z7772,Z453⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5424 u91 91),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2295,(R (R Z5809 u43 43) u107 107),Z2295,Z2295⟩,⟨Z3498,(R Z6733 u74 74),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4982 u43 43) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R Z5501 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2610 u116 116),Z6016,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨(R (R (R Z4014 u43 43) u76 76) u107 107),(R Z6886 u74 74),(R (R (R Z4014 u43 43) u76 76) u107 107),(R (R (R Z4014 u43 43) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4602 u43 43) u107 107),(R (R Z7170 u74 74) u116 116),(R u1 Z37 1)⟩,⟨(R Z938 u20 20),(R Z5273 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1859,Z5650,Z1859,Z1859⟩,⟨(R (R Z2926 u116 116) u128 128),Z6296,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4799 u76 76) u91 91),Z7554,(R u7 Z315 7)⟩,⟨Z1184,Z5363,Z1184,Z1184⟩,⟨(R u40 Z2054 40),Z5740,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z3321,(R Z6538 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z547,(R Z4895 u76 76),(R Z7815 u116 116),Z547⟩,⟨(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R Z5446 u91 91),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2404 63),(R Z5833 u117 117),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3637,Z6771,Z3637,Z3637⟩⟩,⟨⟨(R u71 Z746 71),(R Z5017 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1734,(R Z5538 u117 117),Z1734,Z1734⟩,⟨Z2657,Z6052,Z2657,Z2657⟩,⟨Z4203,Z6924,Z4203,Z4203⟩⟩⟩,⟨⟨⟨Z88,Z4665,(R Z7254 u28 28),Z88⟩,⟨(R u84 Z1010 84),Z5296,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1899,(R (R Z5674 u43 43) u107 107),Z1899,Z1899⟩,⟨(R u121 Z2954 121),Z6352,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4828 u76 76),(R Z7610 u116 116),(R u7 Z336 7)⟩,⟨(R u84 Z1220 84),(R (R Z5382 u43 43) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z5764 u117 117),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3378,(R Z6596 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z621,Z4939,Z621,Z621⟩,⟨(R u63 Z1563 63),(R (R (R Z5464 u43 43) u91 91) u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u40 Z2463 40),(R Z5858 u117 117),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3696,Z6832,Z3696,Z3696⟩⟩,⟨⟨Z783,Z5042,Z783,Z783⟩,⟨Z1755,(R Z5568 u117 117),Z1755,Z1755⟩,⟨Z2678,(R Z6110 u74 74),Z2678,Z2678⟩,⟨Z4307,(R Z6995 u28 28),Z4307,Z4307⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4739 u76 76),(R Z7381 u116 116),(R u84 Z183 84)⟩,⟨(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R Z5321 u91 91),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150)⟩,⟨Z1969,Z5696,Z1969,Z1969⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6408,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z387,(R Z4852 u76 76),(R Z7737 u28 28),Z387⟩,⟨(R u57 Z1254 57),Z5400,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2259,(R (R Z5790 u43 43) u107 107),Z2259,Z2259⟩,⟨Z3427,Z6672,Z3427,Z3427⟩⟩,⟨⟨Z652,(R Z4959 u91 91),Z652,Z652⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5482 u91 91),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2525 57),Z5976,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3823,Z6857,Z3823,Z3823⟩⟩,⟨⟨(R u1 Z825 1),(R Z5209 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1794,Z5601,Z1794,Z1794⟩,⟨(R u126 Z2818 126),(R Z6158 u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4415,(R (R Z7043 u28 28) u74 74),Z4415,Z4415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4565,(R (R Z7129 u28 28) u74 74),(R u65 Z21 65)⟩,⟨Z899,Z5245,Z899,Z899⟩,⟨(R u40 Z1830 40),Z5632,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2874 u117 117),Z6240,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4784 u76 76) u91 91),(R Z7472 u116 116),(R Z294 u69 69)⟩,⟨(R u7 Z1149 7),Z5349,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),(R (R Z5723 u43 43) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6506,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z460,(R (R (R Z4874 u43 43) u76 76) u107 107),Z7776,Z460⟩,⟨Z1358,(R Z5428 u91 91),Z1358,Z1358⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z5817,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3505,(R Z6741 u74 74),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z716 7),Z4988,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z5510,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,(R Z6024 u116 116),Z2619,Z2619⟩,⟨(R Z4043 u76 76),(R (R Z6891 u28 28) u74 74),(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4610 u43 43) u107 107),(R Z7192 u28 28),(R u1 Z41 1)⟩,⟨Z943,(R (R Z5278 u43 43) u107 107),Z943,Z943⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5659 u117 117),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u57 Z2939 57),(R Z6310 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z4804 u43 43) u76 76) u91 91) u107 107),(R Z7589 u28 28),(R u71 Z320 71)⟩,⟨Z1202,Z5367,Z1202,Z1202⟩,⟨(R u57 Z2089 57),Z5745,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,(R Z6548 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z553,(R Z4901 u76 76),(R Z7828 u116 116),Z553⟩,⟨(R u85 Z1484 85),(R (R Z5450 u91 91) u117 117),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R Z2423 u43 43),Z5840,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3645,(R Z6783 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z754,(R (R Z5022 u43 43) u107 107),Z754,Z754⟩,⟨Z1739,(R Z5547 u117 117),Z1739,Z1739⟩,⟨(R Z2661 u116 116),Z6068,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4243,Z6931,Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4682,(R Z7263 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5305,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1921 u69 69) u117 117),(R (R Z5678 u43 43) u107 107),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z2958 121),(R Z6364 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4833 u76 76),Z7697,(R u7 Z340 7)⟩,⟨(R u84 Z1225 84),(R (R (R Z5386 u43 43) u107 107) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2164,(R Z5770 u117 117),Z2164,Z2164⟩,⟨Z3385,Z6620,Z3385,Z3385⟩⟩,⟨⟨Z628,Z4944,Z628,Z628⟩,⟨Z1581,(R Z5468 u91 91),Z1581,Z1581⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z5866,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3729,(R Z6841 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z798,(R Z5047 u117 117),Z798,Z798⟩,⟨Z1759,(R Z5577 u117 117),Z1759,Z1759⟩,⟨(R Z2691 u20 20),(R Z6120 u74 74),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨(R Z4327 u91 91),(R Z7007 u116 116),(R Z4327 u91 91),(R Z4327 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4745 u76 76),(R Z7413 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u85 Z1103 85),(R Z5325 u91 91),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5702 u117 117),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6416,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4856 u76 76),(R Z7745 u28 28),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z5405,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2264 u43 43),(R (R Z5794 u43 43) u107 107),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3443,Z6708,Z3443,Z3443⟩⟩,⟨⟨Z663,(R Z4963 u91 91),Z663,Z663⟩,⟨Z1649,(R Z5486 u91 91),Z1649,Z1649⟩,⟨(R u121 Z2547 121),Z5988,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3868,Z6863,Z3868,Z3868⟩⟩,⟨⟨(R u65 Z845 65),(R Z5214 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,Z5609,Z1814,Z1814⟩,⟨(R u63 Z2827 63),(R Z6168 u74 74),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z4463,(R Z7061 u74 74),Z4463,Z4463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4518 u43 43) u107 107),(R Z7074 u74 74),(R u1 Z6 1)⟩,⟨Z864,(R Z5220 u91 91),Z864,Z864⟩,⟨(R u40 Z1819 40),(R (R Z5618 u43 43) u107 107),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u63 Z2834 63),Z6184,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z269,(R Z4768 u76 76),(R Z7444 u28 28),Z269⟩,⟨Z1114,Z5334,Z1114,Z1114⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5710,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z3079,Z6438,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z430 65),(R Z4862 u76 76),(R (R Z7752 u28 28) u116 116),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5415,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2282,(R (R Z5800 u43 43) u107 107),Z2282,Z2282⟩,⟨Z3470,Z6716,Z3470,Z3470⟩⟩,⟨⟨Z680,Z4972,Z680,Z680⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5492 u91 91),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z5998,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R Z3959 u117 117),Z6878,(R Z3959 u117 117),(R Z3959 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4582,(R (R (R Z7135 u28 28) u74 74) u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z905 84),(R (R Z5259 u43 43) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u40 Z1835 40),Z5640,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u40 Z2884 40),Z6264,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4791 u76 76),Z7519,(R u7 Z302 7)⟩,⟨(R u85 (R u71 Z1167 71) 85),Z5355,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u40 Z2038 40),Z5730,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u63 Z3231 63),Z6522,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4884 u76 76),Z7791,(R Z515 u43 43)⟩,⟨(R u84 Z1431 84),(R Z5435 u91 91),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2336,Z5823,Z2336,Z2336⟩,⟨Z3548,(R Z6754 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z725 7),Z5005,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1718,Z5515,Z1718,Z1718⟩,⟨Z2631,Z6034,Z2631,Z2631⟩,⟨Z4083,(R Z6897 u74 74),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4622,(R Z7217 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z998 84),Z5285,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1879,Z5665,Z1879,Z1879⟩,⟨(R u57 Z2947 57),Z6328,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4810 u76 76) u91 91),(R (R Z7595 u28 28) u116 116),(R u71 Z329 71)⟩,⟨(R Z1208 u20 20),Z5374,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u121 Z2126 121),(R (R Z5755 u43 43) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3355,(R Z6566 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z564,(R (R Z4928 u43 43) u107 107),(R Z7849 u116 116),Z564⟩,⟨Z1553,(R Z5456 u91 91),Z1553,Z1553⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5847 u117 117),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3663,Z6790,Z3663,Z3663⟩⟩,⟨⟨Z774,(R (R Z5027 u43 43) u107 107),Z774,Z774⟩,⟨Z1746,(R (R (R Z5555 u43 43) u107 107) u117 117),Z1746,Z1746⟩,⟨Z2667,Z6090,Z2667,Z2667⟩,⟨(R (R Z4278 u43 43) u107 107),Z6953,(R (R Z4278 u43 43) u107 107),(R (R Z4278 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨Z141,(R Z4711 u117 117),(R Z7292 u116 116),Z141⟩,⟨(R u85 (R Z1070 u69 69) 85),(R Z5314 u91 91),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u40 Z1928 40),Z5688,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2963 121),Z6386,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4842 u76 76),(R Z7716 u116 116),(R u71 Z361 71)⟩,⟨Z1235,Z5392,Z1235,Z1235⟩,⟨Z2242,Z5776,Z2242,Z2242⟩,⟨Z3413,Z6644,Z3413,Z3413⟩⟩,⟨⟨Z641,Z4949,Z641,Z641⟩,⟨(R Z1603 u127 127),(R (R (R Z5474 u43 43) u91 91) u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2507,(R Z5960 u74 74),Z2507,Z2507⟩,⟨Z3756,(R Z6847 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R Z806 u76 76),Z5195,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1764,Z5588,Z1764,Z1764⟩,⟨(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),(R Z6134 u74 74),(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181)⟩,⟨(R Z4359 u91 91),(R Z7020 u116 116),(R Z4359 u91 91),(R Z4359 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4539 u117 117),(R (R Z7093 u74 74) u116 116),(R u1 Z13 1)⟩,⟨(R Z885 u20 20),Z5235,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u40 Z1823 40),(R (R Z5622 u43 43) u107 107),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u63 Z2842 63),Z6200,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z287,(R (R (R Z4775 u43 43) u76 76) u107 107),(R (R Z7451 u28 28) u116 116),Z287⟩,⟨(R Z1128 u94 94),Z5341,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1995 7),Z5715,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6446,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z446,(R Z4866 u76 76),(R (R Z7766 u28 28) u116 116),Z446⟩,⟨Z1316,(R Z5421 u91 91),Z1316,Z1316⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z5805 u43 43) u107 107),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3488,(R Z6729 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4977,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R u1 Z1672 1),(R Z5497 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2605,Z6006,Z2605,Z2605⟩,⟨(R Z4010 u76 76),(R Z6883 u116 116),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4594 u43 43) u107 107),(R Z7146 u74 74),(R (R u65 Z34 65) u69 69)⟩,⟨Z915,Z5269,Z915,Z915⟩,⟨Z1846,Z5645,Z1846,Z1846⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6284,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4795 u76 76) u117 117),(R Z7544 u116 116),(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),(R Z5359 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u40 Z2047 40),Z5736,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z3317,Z6530,Z3317,Z3317⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4890 u76 76) u117 117),(R Z7801 u116 116),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R Z5439 u91 91) u117 117),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R Z2346 u110 110),(R Z5828 u117 117),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3632,(R Z6762 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z740 71),Z5013,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1729,(R (R Z5523 u43 43) u107 107),Z1729,Z1729⟩,⟨Z2652,Z6044,Z2652,Z2652⟩,⟨(R Z4106 u117 117),Z6909,(R Z4106 u117 117),(R Z4106 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4659 u117 117),(R Z7250 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z1004 84),Z5290,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1893,Z5670,Z1893,Z1893⟩,⟨(R u121 Z2951 121),(R Z6342 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4822 u76 76) u117 117),(R Z7603 u116 116),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1215 84),(R Z5378 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2140,(R (R Z5759 u43 43) u107 107),Z2140,Z2140⟩,⟨Z3373,Z6580,Z3373,Z3373⟩⟩,⟨⟨Z609,Z4935,Z609,Z609⟩,⟨Z1558,(R (R Z5460 u91 91) u117 117),Z1558,Z1558⟩,⟨Z2454,Z5854,Z2454,Z2454⟩,⟨Z3691,(R Z6808 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z779,(R Z5038 u117 117),Z779,Z779⟩,⟨Z1752,(R Z5562 u117 117),Z1752,Z1752⟩,⟨Z2672,(R Z6102 u74 74),Z2672,Z2672⟩,⟨Z4291,(R Z6992 u28 28),Z4291,Z4291⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4735 u76 76),(R Z7322 u28 28),(R Z164 u20 20)⟩,⟨(R (R u85 (R Z1075 u69 69) 85) u117 117),(R (R (R Z5318 u43 43) u91 91) u107 107),(R (R u85 (R Z1075 u69 69) 85) u117 117),(R (R u85 (R Z1075 u69 69) 85) u117 117)⟩,⟨Z1956,Z5693,Z1956,Z1956⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6398,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4847 u76 76),(R Z7733 u28 28),(R u71 Z366 71)⟩,⟨(R u57 Z1245 57),Z5397,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2256,(R Z5784 u117 117),Z2256,Z2256⟩,⟨Z3422,Z6652,Z3422,Z3422⟩⟩,⟨⟨(R Z649 u69 69),(R Z4955 u91 91),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1614,(R (R (R Z5478 u43 43) u91 91) u107 107),Z1614,Z1614⟩,⟨(R u57 Z2516 57),Z5970,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3795,Z6853,Z3795,Z3795⟩⟩,⟨⟨(R Z810 u76 76),(R Z5204 u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1790 u43 43),Z5598,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 Z2813 126),(R Z6144 u74 74),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R Z4386 u43 43) u107 107),(R Z7034 u116 116),(R (R Z4386 u43 43) u107 107),(R (R Z4386 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4561,(R (R Z7105 u74 74) u116 116),(R u1 Z17 1)⟩,⟨(R u84 Z892 84),Z5240,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1827,Z5627,Z1827,Z1827⟩,⟨Z2858,(R Z6228 u116 116),Z2858,Z2858⟩⟩,⟨⟨Z291,(R (R Z4780 u76 76) u117 117),(R Z7459 u116 116),Z291⟩,⟨(R u7 Z1139 7),Z5345,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R (R Z5720 u43 43) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3120 u128 128),Z6498,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z456,(R (R (R Z4871 u43 43) u76 76) u107 107),Z7773,Z456⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5425 u91 91),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2310,(R (R (R Z5811 u43 43) u107 107) u117 117),Z2310,Z2310⟩,⟨Z3500,(R Z6737 u74 74),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z710 7),Z4984,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R (R Z5503 u91 91) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2611,Z6018,Z2611,Z2611⟩,⟨(R Z4019 u76 76),(R Z6887 u74 74),(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4603 u43 43) u107 107),(R Z7171 u74 74),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),Z5274,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5653,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6298,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4800 u76 76) u91 91),(R Z7564 u116 116),(R u7 Z316 7)⟩,⟨Z1191,(R (R Z5364 u43 43) u107 107),Z1191,Z1191⟩,⟨(R u40 Z2055 40),Z5741,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z3322,(R Z6542 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z548,(R Z4896 u76 76),(R Z7817 u116 116),Z548⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5447 u91 91),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2409 63),Z5835,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3641,Z6772,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z748 71),Z5018,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1735,Z5540,Z1735,Z1735⟩,⟨Z2658,Z6058,Z2658,Z2658⟩,⟨Z4215,Z6925,Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4666,(R (R Z7255 u28 28) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1013 84),Z5298,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1902,(R (R Z5675 u43 43) u107 107),Z1902,Z1902⟩,⟨(R u121 Z2955 121),Z6358,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4829 u43 43) u76 76) u107 107),(R Z7616 u116 116),(R u7 Z337 7)⟩,⟨(R u84 Z1221 84),(R (R Z5383 u43 43) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z5765,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3380,Z6600,Z3380,Z3380⟩⟩,⟨⟨Z623,Z4941,Z623,Z623⟩,⟨Z1564,(R Z5465 u91 91),Z1564,Z1564⟩,⟨(R u40 Z2472 40),Z5860,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3725,(R Z6837 u116 116),Z3725,Z3725⟩⟩,⟨⟨Z787,(R Z5043 u117 117),Z787,Z787⟩,⟨Z1756,(R Z5573 u117 117),Z1756,Z1756⟩,⟨Z2680,(R Z6112 u74 74),Z2680,Z2680⟩,⟨(R Z4319 u91 91),(R (R Z6999 u28 28) u116 116),(R Z4319 u91 91),(R Z4319 u91 91)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4740 u76 76),(R Z7395 u116 116),(R u84 Z186 84)⟩,⟨(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R Z5322 u91 91),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5698 u117 117),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z3020 57),(R Z6410 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4853 u76 76),(R (R Z7739 u28 28) u116 116),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),Z5401,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2260,(R (R Z5791 u43 43) u107 107),Z2260,Z2260⟩,⟨Z3428,Z6690,Z3428,Z3428⟩⟩,⟨⟨Z653,(R Z4960 u91 91),Z653,Z653⟩,⟨Z1637,(R Z5483 u91 91),Z1637,Z1637⟩,⟨(R u121 Z2535 121),Z5978,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3824,Z6859,Z3824,Z3824⟩⟩,⟨⟨(R (R Z833 u21 21) u145 145),(R Z5211 u91 91),(R (R Z833 u21 21) u145 145),(R (R Z833 u21 21) u145 145)⟩,⟨Z1797,Z5602,Z1797,Z1797⟩,⟨(R Z2821 u117 117),(R (R Z6162 u74 74) u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4423,(R Z7049 u74 74),Z4423,Z4423⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4566,(R (R Z7130 u28 28) u74 74),(R u65 Z22 65)⟩,⟨(R u84 Z901 84),(R (R Z5249 u43 43) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u40 Z1831 40),Z5633,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6244,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4786 u76 76),Z7473,(R Z295 u69 69)⟩,⟨(R u85 (R u71 Z1158 71) 85),Z5350,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u71 Z2023 71),Z5725,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3197 126),Z6508,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z462,(R Z4876 u76 76),Z7778,Z462⟩,⟨Z1360,(R Z5429 u91 91),Z1360,Z1360⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z5818,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3506,(R Z6744 u74 74),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z719 7),Z4989,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z5511,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,Z6026,Z2620,Z2620⟩,⟨Z4058,(R Z6892 u74 74),Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4611 u43 43) u107 107),Z7194,(R u1 Z42 1)⟩,⟨(R u84 Z947 84),(R (R Z5280 u43 43) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5660,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z2940 57),(R Z6312 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4805 u76 76) u91 91),(R Z7590 u28 28),(R u71 Z321 71)⟩,⟨(R Z1203 u20 20),(R Z5369 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2100 57),(R Z5748 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3328,(R Z6554 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z555,Z4921,Z7829,Z555⟩,⟨Z1485,(R Z5451 u91 91),Z1485,Z1485⟩,⟨Z2429,Z5841,Z2429,Z2429⟩,⟨Z3647,Z6784,Z3647,Z3647⟩⟩,⟨⟨Z758,(R (R Z5023 u43 43) u107 107),Z758,Z758⟩,⟨Z1740,Z5548,Z1740,Z1740⟩,⟨(R Z2662 u116 116),Z6070,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4247,Z6938,Z4247,Z4247⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4683,Z7266,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5307 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5680,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2959 121),Z6368,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4835 u76 76),Z7698,(R u40 (R u7 Z341 7) 40)⟩,⟨(R u84 Z1226 84),(R (R Z5387 u43 43) u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2183 u110 110),Z5771,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3386,(R Z6622 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z629,Z4945,Z629,Z629⟩,⟨Z1582,(R (R Z5469 u91 91) u117 117),Z1582,Z1582⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5869 u117 117),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3732,(R Z6842 u28 28),Z3732,Z3732⟩⟩,⟨⟨Z799,Z5048,Z799,Z799⟩,⟨Z1760,Z5578,Z1760,Z1760⟩,⟨(R Z2692 u20 20),(R Z6126 u74 74),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨(R (R (R Z4334 u43 43) u91 91) u107 107),Z7010,(R (R (R Z4334 u43 43) u91 91) u107 107),(R (R (R Z4334 u43 43) u91 91) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4746 u76 76),Z7416,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u85 Z1105 85),Z5327,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1977,(R Z5703 u117 117),Z1977,Z1977⟩,⟨(R u57 Z3033 57),Z6420,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4857 u76 76),(R (R Z7746 u28 28) u116 116),(R u1 Z402 1)⟩,⟨(R u121 Z1280 121),Z5406,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2267 u43 43),(R (R Z5796 u43 43) u107 107),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3445,(R Z6710 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4964 u91 91),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5488 u91 91),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),(R Z5990 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z3895 u76 76),Z6865,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5215 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1815 u107 107),Z5611,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2829,Z6172,Z2829,Z2829⟩,⟨Z4474,(R (R Z7066 u74 74) u116 116),Z4474,Z4474⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38724 ok38724)
