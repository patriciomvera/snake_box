import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s36481 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131949449314315) (lf 90117) (lf 90117)) (node (lf 53330676293663) (lf 1080966172667363386) (lf 53330676293663) (lf 53330676293663)) (node (lf 5033746499) (lf 1130507971080994852) (lf 5033746499) (lf 5033746499)) (node (lf 13282196226605860044900) (lf 8781532965983954173972) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 614411) (lf 8412490002516081475612) (lf 614411) (lf 614411)) (node (lf 1368103) (lf 126451891093576) (lf 1368103) (lf 1368103)) (node (lf 113813212455107) (lf 134706147819630) (lf 113813212455107) (lf 113813212455107)) (node (lf 9224480056518695862450) (lf 828755800930730020) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10134659219) (lf 837764093523214380) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 8855473108646722584676) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 675614717875765256) (lf 14698569875) (lf 14698569875)) (node (lf 3211559) (lf 111063023288394) (lf 3211559) (lf 3211559))) (node (node (lf 88520954929289) (lf 98964100153396) (lf 88520954929289) (lf 88520954929289)) (node (lf 1098979476296319140) (lf 1130534357749841932) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1826911) (lf 7305577262904345001996) (lf 1826911) (lf 1826911)) (lf 85770967531548))) (node (node (node (lf 1204359) (lf 810731502253277208) (lf 1204359) (lf 1204359)) (node (lf 106113677893777) (lf 954868682172563520) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042054213) (lf 1103489671985922086) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856929895) (lf 7305658333195195957270) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 774704907479523460) (lf 8412553052910864777244) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 828759099600830600) (lf 1026932873280389196) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13758980237) (lf 1103512763743715396) (lf 13758980237) (lf 13758980237)) (node (lf 140754267570412) (lf 1071957877524906022) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 46732801122309) (lf 918828889097732140) (lf 46732801122309) (lf 46732801122309)) (node (lf 1450033) (lf 1130491476527284232) (lf 1450033) (lf 1450033)) (node (lf 1098995421161226388) (lf 738665112659066888) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227973) (lf 7969885260326791331908) (lf 3227973) (lf 3227973))) (node (node (lf 7969714099905612644488) (lf 981883681927544884) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638576115755) (lf 1103500665894404116) (lf 34638576115755) (lf 34638576115755)) (node (lf 7181475939) (lf 828753600296828940) (lf 7181475939) (lf 7181475939)) (lf 102263641948218))) (node (node (node (lf 4630683653) (lf 981868287690866712) (lf 4630683653) (lf 4630683653)) (node (lf 15235063971) (lf 105561170198592) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 1130512369530224682) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1974385) (lf 8781532967083465801750) (lf 1974385) (lf 1974385))) (node (node (lf 1302673) (lf 8412634117704157593628) (lf 1302673) (lf 1302673)) (node (lf 96218878664867) (lf 1026937270387376212) (lf 96218878664867) (lf 96218878664867)) (node (lf 1695947) (lf 1103512765085892696) (lf 1695947) (lf 1695947)) (node (lf 3326211) (lf 999900283755282474) (lf 3326211) (lf 3326211))) (node (node (lf 117110136316053) (lf 1026915280154820652) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686381) (lf 1103492968507588616) (lf 16174686381) (lf 16174686381)) (node (lf 16577519767) (lf 882806691161735176) (lf 16577519767) (lf 16577519767)) (node (lf 3318163) (lf 1071978764487688286) (lf 3318163) (lf 3318163))) (node (node (lf 119859250954386) (lf 864793387868880954) (lf 119859250954386) (lf 119859250954386)) (node (lf 106115691405487) (lf 1130512368188047382) (lf 106115691405487) (lf 106115691405487)) (node (lf 1099008066820260004) (lf 1071933684510949388) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 119855827861576))) (node (node (node (lf 581639) (lf 981868289704280088) (lf 581639) (lf 581639)) (node (lf 11611185315) (lf 1026940568519524424) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745223) (lf 1130525564072607792) (lf 57730333745223) (lf 57730333745223)) (node (lf 6577340466) (lf 792721502327144480) (lf 6577340466) (lf 6577340466))) (node (node (lf 3288604689) (lf 8486529180390187106332) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292621) (lf 1026940569861783642) (lf 97318390292621) (lf 97318390292621)) (node (lf 16107815056) (lf 630578721601978376) (lf 16107815056) (lf 16107815056)) (node (lf 3178773) (lf 7969903263730184568880) (lf 3178773) (lf 3178773))) (node (node (lf 10671546515) (lf 7822284277342989189172) (lf 10671546515) (lf 10671546515)) (node (lf 417811) (lf 1130493675819008012) (lf 417811) (lf 417811)) (node (lf 66526963769369) (lf 891787499989942280) (lf 66526963769369) (lf 66526963769369)) (lf 83571943997464)) (node (node (lf 6375612447) (lf 954865382027067450) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744825) (lf 1103490771094913056) (lf 141300197744825) (lf 141300197744825)) (node (lf 1108016365720846534) (lf 7305658332095684329492) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 119854821228555)))) (node (node (node (node (lf 286727) (lf 8855139800492854706200) (lf 286727) (lf 286727)) (node (lf 53330676293661) (lf 105559559307328) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 1130514568150859812) (lf 15235326147) (lf 15235326147)) (node (lf 60480320979018) (lf 7969903248337021779988) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 42334217805837) (lf 7527082315773431414812) (lf 42334217805837) (lf 42334217805837)) (node (lf 15503581351) (lf 954875277631717452) (lf 15503581351) (lf 15503581351)) (node (lf 113263389532354) (lf 1130514569895690302) (lf 113263389532354) (lf 113263389532354)) (node (lf 2023655) (lf 101166076461092) (lf 2023655) (lf 2023655))) (node (node (lf 1237139) (lf 7822284272944942678060) (lf 1237139) (lf 1237139)) (node (lf 7449600047) (lf 1080989262948466788) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 6493974564656153624584) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326247) (lf 1071978769453793374) (lf 3326247) (lf 3326247))) (node (node (lf 119307280507017) (lf 8486421107193269551156) (lf 119307280507017) (lf 119307280507017)) (node (lf 1098979476296204436) (lf 1130493676355878932) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6376087631) (lf 666609717644263436) (lf 6376087631) (lf 6376087631)) (lf 94566053412875))) (node (node (node (lf 1597587) (lf 7084387477402337886232) (lf 1597587) (lf 1597587)) (node (lf 864779649745649816) (lf 981890278997311552) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 97926681115941660810297348) (lf 1103500667102363686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449960527) (lf 7010528442413815775254) (lf 7449960527) (lf 7449960527))) (node (node (lf 918828892453707908) (lf 7822284264148849655836) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101166882275464) (lf 1080976068808933452) (lf 101166882275464) (lf 101166882275464)) (node (lf 15906480325) (lf 1103503967784779846) (lf 15906480325) (lf 15906480325)) (node (lf 770110) (lf 7305793449980110340134) (lf 770110) (lf 770110))) (node (node (lf 83418980840616371656237060) (lf 8412670155297269645356) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 62126769446929) (lf 1130494775062216712) (lf 62126769446929) (lf 62126769446929)) (node (lf 14564352151) (lf 7305658325498614562824) (lf 14564352151) (lf 14564352151)) (node (lf 3227975) (lf 909834883848290372) (lf 3227975) (lf 3227975))) (node (node (lf 7969822190145161560200) (lf 98963160825908) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819325107) (lf 1130534358286712852) (lf 12819325107) (lf 12819325107)) (node (lf 15369789603) (lf 7305703363693911605260) (lf 15369789603) (lf 15369789603)) (lf 102262634921995))) (node (node (node (lf 11074084997) (lf 83569997840408) (lf 11074084997) (lf 11074084997)) (node (lf 12013887651) (lf 1026932871938015304) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 138000118644778) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584202800) (lf 972859989864153110) (lf 7584202800) (lf 7584202800))) (node (node (lf 1433735) (lf 8486457122796149047324) (lf 1433735) (lf 1433735)) (node (lf 95669055742114) (lf 8855473099850629562452) (lf 95669055742114) (lf 95669055742114)) (node (lf 13893198023) (lf 134706147213416) (lf 13893198023) (lf 13893198023)) (node (lf 3260681) (lf 855777394668585002) (lf 3260681) (lf 3260681))) (node (node (lf 117110136283269) (lf 8855473077860397006892) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953460881) (lf 1103503963624030216) (lf 12953460881) (lf 12953460881)) (node (lf 1108004269683425430) (lf 1071957875511640072) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3342697)) (node (node (lf 2147721236) (lf 8486367067296275890234) (lf 2147721236) (lf 2147721236)) (node (lf 105565935583390) (lf 1130525562327777302) (lf 105565935583390) (lf 105565935583390)) (node (lf 1892455) (lf 7305586274501646270484) (lf 1892455) (lf 1892455)) (lf 126450682888203))) (node (node (node (lf 1630343) (lf 83570937561112) (lf 1630343) (lf 1630343)) (node (lf 125906229436579) (lf 119854821228616) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166948361) (lf 134702926594110) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007251) (lf 909828290536620064) (lf 2007251) (lf 2007251))) (node (node (lf 1187981) (lf 8855473069064303984668) (lf 1187981) (lf 1187981)) (node (lf 130303739076749) (lf 119854821359706) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933443) (lf 7231790284410349322248) (lf 5704933443) (lf 5704933443)) (node (lf 3211543) (lf 972881985465417790) (lf 3211543) (lf 3211543))) (node (node (lf 13745439023113) (lf 8486367063997741006900) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550824099) (lf 1103478675124649996) (lf 12550824099) (lf 12550824099)) (node (lf 14564368537) (lf 8191327221019652587528) (lf 14564368537) (lf 14564368537)) (lf 1026904286984699928)) (node (node (lf 1319071) (lf 8412697184591615311930) (lf 1319071) (lf 1319071)) (node (lf 106115288670369) (lf 1103500666699710496) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365720617126) (lf 7453250299084138692628) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 9060565088)))) (node (node (node (node (lf 286739) (lf 8043555118842196099096) (lf 286739) (lf 286739)) (node (lf 87045020344130017658339344) (lf 1080969471201968192) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161633475) (lf 134701181108260) (lf 14161633475) (lf 14161633475)) (node (lf 16175177957) (lf 6493974572352735019030) (lf 16175177957) (lf 16175177957))) (node (node (lf 81000834017453136196747268) (lf 8412526031313100505116) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11208532105) (lf 954875279242330188) (lf 11208532105) (lf 11208532105)) (node (lf 1679437) (lf 138001460822078) (lf 1679437) (lf 1679437)) (node (lf 8121024600) (lf 8781442903887011250214) (lf 8121024600) (lf 8121024600))) (node (node (lf 1220629) (lf 954857684640268332) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 131949449314410) (lf 16040468655) (lf 16040468655)) (node (lf 48384216432660) (lf 7305631303900850290696) (lf 48384216432660) (lf 48384216432660)) (node (lf 3309867) (lf 8781532989073698357310) (lf 3309867) (lf 3309867))) (node (node (lf 101715094446217) (lf 954862083492184116) (lf 101715094446217) (lf 101715094446217)) (node (lf 3355754518) (lf 1103478675661520916) (lf 3355754518) (lf 3355754518)) (node (lf 122610177917086) (lf 6493929530858903093260) (lf 122610177917086) (lf 122610177917086)) (lf 98965106982964))) (node (node (node (lf 872488965) (lf 864774696171208728) (lf 872488965) (lf 872488965)) (node (lf 1335331) (lf 105561170116672) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 1103512761730449446) (lf 125908377247941) (lf 125908377247941)) (node (lf 110620845065368920025317422) (lf 8781442895090918227990) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385035) (lf 864776898415689756) (lf 385035) (lf 385035)) (node (lf 58827026571307) (lf 981901274113589332) (lf 58827026571307) (lf 58827026571307)) (node (lf 1062962225558880396) (lf 1103512763877933126) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3162371) (lf 8781541983078813581350) (lf 3162371) (lf 3162371))) (node (node (lf 99516339626131) (lf 954857687056285740) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124835161333678096) (lf 1130500272620437512) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16577667271) (lf 6494019600652427411464) (lf 16577667271) (lf 16577667271)) (node (lf 3162443) (lf 909835983359918150) (lf 3162443) (lf 3162443))) (node (node (lf 12550643859) (lf 1026919678201331764) (lf 12550643859) (lf 12550643859)) (node (lf 1564735) (lf 1130496975025029142) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 972878683977744396) (lf 57731139018789) (lf 57731139018789)) (lf 1035933476472012864))) (node (node (node (lf 13221601413) (lf 918817894920978456) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338083) (lf 981901273039798344) (lf 29140078338083) (lf 29140078338083)) (node (lf 12027736546106405347334) (lf 1130507971886301232) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 141303419363505) (lf 738678306798600224) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1695919) (lf 8412697168098940895260) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 1080980466855444564) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 5903588682303826657288) (lf 16040714439) (lf 16040714439)) (node (lf 3195149) (lf 891813893100847152) (lf 3195149) (lf 3195149))) (node (node (lf 7822230218758660702340) (lf 1080958476622889004) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8855301943827497320592) (lf 1103512759717183496) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287332425) (lf 855758702970912776) (lf 53332287332425) (lf 53332287332425)) (lf 3252619)) (node (node (lf 10805813397) (lf 981886979388538938) (lf 10805813397) (lf 10805813397)) (node (lf 1581121) (lf 1130493677161185312) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 828750302298767380) (lf 61029808136231) (lf 61029808136231)) (lf 112158239719435))) (node (node (node (lf 9740205138888510980100) (lf 8855473066865280729112) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148056197) (lf 131948912312392) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 138001998348358) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 7969849211738563002400) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 810742495758942252) (lf 11879587985) (lf 11879587985)) (node (lf 1062944631225090188) (lf 1080989262411497568) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1745107) (lf 666607518621007880) (lf 1745107) (lf 1745107)) (node (lf 3326231) (lf 972885284000301124) (lf 3326231) (lf 3326231))) (node (node (lf 48929945346057) (lf 918833285130944564) (lf 48929945346057) (lf 48929945346057)) (node (lf 29140480991253) (lf 1130507969470382092) (lf 29140480991253) (lf 29140480991253)) (node (lf 51683154083914) (lf 5903624713299868942348) (lf 51683154083914) (lf 51683154083914)) (lf 83570936971271)) (node (node (lf 1302679) (lf 102261695709242) (lf 1302679) (lf 1302679)) (node (lf 869299194036617376) (lf 137999447556128) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57731273498697) (lf 792714905257377812) (lf 57731273498697) (lf 57731273498697)) (lf 125353386246244)))) (node (node (node (node (lf 1106053) (lf 774702706844860440) (lf 1106053) (lf 1106053)) (node (lf 106113677910173) (lf 954868680561950784) (lf 106113677910173) (lf 106113677910173)) (node (lf 42336097181763) (lf 1130500274633703462) (lf 42336097181763) (lf 42336097181763)) (node (lf 15906676909) (lf 720658410730946582) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293049477) (lf 810733702887145500) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416589989) (lf 1080976068271931468) (lf 12416589989) (lf 12416589989)) (node (lf 42336164282380) (lf 1103500669115629636) (lf 42336164282380) (lf 42336164282380)) (node (lf 2056429) (lf 909828290939273254) (lf 2056429) (lf 2056429))) (node (node (lf 46731190542357) (lf 1080958476085690412) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226791) (lf 1130484879457419272) (lf 12819226791) (lf 12819226791)) (node (lf 119311307415701) (lf 6272631650169745866760) (lf 119311307415701) (lf 119311307415701)) (node (lf 3309873) (lf 909831585313407038) (lf 3309873) (lf 3309873))) (node (node (lf 119307817394313) (lf 8855392017465150701620) (lf 119307817394313) (lf 119307817394313)) (node (lf 12416622745) (lf 1130507970007253012) (lf 12416622745) (lf 12416622745)) (node (lf 6510329888) (lf 828750301761896460) (lf 6510329888) (lf 6510329888)) (lf 98964099989515))) (node (node (node (lf 1409392645) (lf 8412580072309605793816) (lf 1409392645) (lf 1409392645)) (node (lf 2886000675) (lf 1035933474525855808) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839618) (lf 134702523826218) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131957436235950) (lf 101165136936982) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 647199) (lf 1035913683047874588) (lf 647199) (lf 647199)) (node (lf 90067113590792198824411146) (lf 116555346870356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 138002266128458) (lf 7449731147) (lf 7449731147)) (node (lf 3252619) (lf 828759099868315690) (lf 3252619) (lf 3252619))) (node (node (lf 99516339658901) (lf 981879284820557868) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686383) (lf 1130507969201946632) (lf 16174686383) (lf 16174686383)) (node (lf 14161600663) (lf 7231916385199915925512) (lf 14161600663) (lf 14161600663)) (node (lf 3342675) (lf 972888577166475338) (lf 3342675) (lf 3342675))) (node (node (lf 14698373267) (lf 1035926878395613236) (lf 14698373267) (lf 14698373267)) (node (lf 532543) (lf 1130507970141470742) (lf 532543) (lf 532543)) (node (lf 57181383196708) (lf 7453376395475658784780) (lf 57181383196708) (lf 57181383196708)) (lf 105561169854475))) (node (node (node (lf 1105927) (lf 8486457120597125791768) (lf 1105927) (lf 1105927)) (node (lf 55528894275589) (lf 116555346772040) (lf 55528894275589) (lf 55528894275589)) (node (lf 1035941177349128326) (lf 1130512369932877872) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1153054011731837104) (lf 7305676353091263610912) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2214731789) (lf 1035913683048071196) (lf 2214731789) (lf 2214731789)) (node (lf 26941055082509) (lf 1080983764853325914) (lf 26941055082509) (lf 26941055082509)) (node (lf 16107815116) (lf 6493884492663606050824) (lf 16107815116) (lf 16107815116)) (node (lf 3211535) (lf 855780693203468336) (lf 3211535) (lf 3211535))) (node (node (lf 2080579607) (lf 837768493851426868) (lf 2080579607) (lf 2080579607)) (node (lf 3557187619) (lf 1103464381473275916) (lf 3557187619) (lf 3557187619)) (node (lf 48933972287513) (lf 882780300735184904) (lf 48933972287513) (lf 48933972287513)) (lf 126452897726475)) (node (node (lf 87971467526284) (lf 102261695512634) (lf 87971467526284) (lf 87971467526284)) (node (lf 35738289045536) (lf 134702523744288) (lf 35738289045536) (lf 35738289045536)) (node (lf 135805726941383) (lf 6272631656766815633428) (lf 135805726941383) (lf 135805726941383)) (lf 116557293224020))) (node (node (node (lf 10268844169) (lf 6641602571436743295004) (lf 10268844169) (lf 10268844169)) (node (lf 125906229502117) (lf 1080989262411497544) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979639883) (lf 134705074077790) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056371) (lf 882793494874718240) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 8412526040109193527340) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 131948912394336) (lf 3288719399) (lf 3288719399)) (node (lf 1794259) (lf 828744803935240200) (lf 1794259) (lf 1794259)) (node (lf 3277089) (lf 108864000032838) (lf 3277089) (lf 3277089))) (node (node (lf 88520954929301) (lf 1026919677798449204) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557064724) (lf 1103500665357533196) (lf 3557064724) (lf 3557064724)) (node (lf 14967070931) (lf 6493920523659648335884) (lf 14967070931) (lf 14967070931)) (lf 1026906486007955484)) (node (node (lf 14966579351) (lf 1026922977675739194) (lf 14966579351) (lf 14966579351)) (node (lf 1153027619828400288) (lf 1103478676735262756) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 66528037642341) (lf 7231979442191768993812) (lf 66528037642341) (lf 66528037642341)) (lf 126451891093515))))) (node (node (node (node (node (lf 155653) (lf 702645109585575960) (lf 155653) (lf 155653)) (node (lf 35736342732825) (lf 102262635315258) (lf 35736342732825) (lf 35736342732825)) (node (lf 13356277955) (lf 1130511269615927332) (lf 13356277955) (lf 13356277955)) (node (lf 13282160193960349040712) (lf 7453376399873705295892) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1155085) (lf 774704904928591900) (lf 1155085) (lf 1155085)) (node (lf 10847144907794593103878) (lf 131948912394312) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416455883) (lf 138004682702958) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007269) (lf 765702103586127908) (lf 2007269) (lf 2007269))) (node (node (lf 1220755) (lf 837764095804915756) (lf 1220755) (lf 1220755)) (node (lf 7449468971) (lf 1035953266674679908) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 8781325793804024987656) (lf 1744981) (lf 1744981)) (node (lf 3227943) (lf 999917876880851032) (lf 3227943) (lf 3227943))) (node (node (lf 101715631349911) (lf 7822338320538517733428) (lf 101715631349911) (lf 101715631349911)) (node (lf 1098979476296319124) (lf 1130485979774369812) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510338139) (lf 7453151215494289850380) (lf 6510338139) (lf 6510338139)) (lf 85770967646236))) (node (node (node (lf 1335431) (lf 8486313005409049673752) (lf 1335431) (lf 1335431)) (node (lf 106113677861009) (lf 981890278326222912) (lf 106113677861009) (lf 106113677861009)) (node (lf 55531042086981) (lf 1103490771497566246) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584211051) (lf 747680008495218710) (lf 7584211051) (lf 7584211051))) (node (node (lf 918820095555379332) (lf 837755299711893532) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101166882275492) (lf 8855473095452583051340) (lf 101166882275492) (lf 101166882275492)) (node (lf 130305886871749) (lf 1130534361507938372) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449862207) (lf 7305766428382346068006) (lf 7449862207) (lf 7449862207))) (node (node (lf 83417800140907063963435012) (lf 918828890037256236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416622125) (lf 1103472077786349576) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098997070629994644) (lf 828753600028393480) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3342661) (lf 8191246189211708604484) (lf 3342661) (lf 3342661))) (node (node (lf 7969822190145161576596) (lf 981883682867068980) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34088820293674) (lf 1130522263658627092) (lf 34088820293674) (lf 34088820293674)) (node (lf 7181492323) (lf 7305658327697637818380) (lf 7181492323) (lf 7181492323)) (lf 102261695397899))) (node (node (node (lf 4630814725) (lf 83569326751768) (lf 4630814725) (lf 4630814725)) (node (lf 11476983971) (lf 1080969471739166784) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839556) (lf 1130514568553513002) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129856913457) (lf 7969885235038023893014) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1433745) (lf 918820093004709916) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 8855464092651374805076) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695943) (lf 134705073422430) (lf 1695943) (lf 1695943)) (node (lf 3178761) (lf 101166479114282) (lf 3178761) (lf 3178761))) (node (node (lf 99516339626117) (lf 8855464070661142249516) (lf 99516339626117) (lf 99516339626117)) (node (lf 106114751766673) (lf 1130514566271811592) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568621060294) (lf 891813890416492552) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3178857)) (node (node (lf 119859250970770) (lf 7822284280641524072506) (lf 119859250970770) (lf 119859250970770)) (node (lf 106115691405471) (lf 1130514567211335702) (lf 106115691405471) (lf 106115691405471)) (node (lf 1099004218327990436) (lf 6124994653782087483412) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 9060483144))) (node (node (node (lf 1122439) (lf 1026904284635856920) (lf 1122439) (lf 1122439)) (node (lf 12148056227) (lf 1035947767908483144) (lf 12148056227) (lf 12148056227)) (node (lf 48933166964745) (lf 134701986414640) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023669) (lf 855785095008075808) (lf 2023669) (lf 2023669))) (node (node (lf 9731940489) (lf 1026906484061798428) (lf 9731940489) (lf 9731940489)) (node (lf 95119232770189) (lf 8855473103149164445786) (lf 95119232770189) (lf 95119232770189)) (node (lf 16107798672) (lf 6124985639985762959368) (lf 16107798672) (lf 16107798672)) (node (lf 3195157) (lf 8781623053369664536624) (lf 3195157) (lf 3195157))) (node (node (lf 711652314142883974) (lf 8043645206227906461748) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12550840499) (lf 1130494775330652172) (lf 12550840499) (lf 12550840499)) (node (lf 66526426767385) (lf 8781541966586139164680) (lf 66526426767385) (lf 66526426767385)) (lf 954846692946640920)) (node (node (lf 4228112407) (lf 8412670162993851039802) (lf 4228112407) (lf 4228112407)) (node (lf 106115691323553) (lf 1130512368859136032) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720846502) (lf 747678908983590932) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 125353386082400)))) (node (node (node (node (lf 155659) (lf 702645112806801432) (lf 155659) (lf 155659)) (node (lf 53328528744465) (lf 1026926274868215872) (lf 53328528744465) (lf 53328528744465)) (node (lf 13624729795) (lf 1103500666968145956) (lf 13624729795) (lf 13624729795)) (node (lf 60480320978986) (lf 909808495569223700) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 80999653353768227677749252) (lf 7822230220953321111580) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1035923583015338118) (lf 8412670172889455689804) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119860593524939) (lf 1103500668712976446) (lf 119860593524939) (lf 119860593524939)) (node (lf 8121024600) (lf 828755801064947750) (lf 8121024600) (lf 8121024600))) (node (node (lf 12013723795) (lf 8043645201829859950636) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 1080990361923174502) (lf 11879702699) (lf 11879702699)) (node (lf 48384216547396) (lf 828750301493461000) (lf 48384216547396) (lf 48384216547396)) (node (lf 3162411) (lf 130854232637544) (lf 3162411) (lf 3162411))) (node (node (lf 119309428007063) (lf 918833287144243252) (lf 119309428007063) (lf 119309428007063)) (node (lf 4228177943) (lf 1130494775867523092) (lf 4228177943) (lf 4228177943)) (node (lf 6376087583) (lf 8781316788803793485836) (lf 6376087583) (lf 6376087583)) (lf 864790093561856052))) (node (node (node (lf 1597603) (lf 837753098406936600) (lf 1597603) (lf 1597603)) (node (lf 864779649745649808) (lf 981890279936835648) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 117111747289283) (lf 1130525563401519142) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449960495) (lf 828759098526138390) (lf 7449960495) (lf 7449960495))) (node (node (lf 253969) (lf 864776896805077020) (lf 253969) (lf 253969)) (node (lf 101166882259080) (lf 981901273442500692) (lf 101166882259080) (lf 101166882259080)) (node (lf 13758931085) (lf 1130525565549002822) (lf 13758931085) (lf 13758931085)) (node (lf 7382745150) (lf 882796793409601574) (lf 7382745150) (lf 7382745150))) (node (node (lf 86321931657363) (lf 8486457131592242069548) (lf 86321931657363) (lf 86321931657363)) (node (lf 11215908654132681342992) (lf 1103475376321282056) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14967054535) (lf 7453232278088559411208) (lf 14967054535) (lf 14967054535)) (node (lf 3260743) (lf 972885278631592004) (lf 3260743) (lf 3260743))) (node (node (lf 10671595667) (lf 1080962874132398132) (lf 10671595667) (lf 10671595667)) (node (lf 12819325099) (lf 1130491477466808342) (lf 12819325099) (lf 12819325099)) (node (lf 15504007363) (lf 792710507210866700) (lf 15504007363) (lf 15504007363)) (lf 105562176553024))) (node (node (node (lf 13221568645) (lf 1080947480969412632) (lf 13221568645) (lf 13221568645)) (node (lf 15235113123) (lf 1035940071326974024) (lf 15235113123) (lf 15235113123)) (node (lf 12027628456416746422278) (lf 1130534359763107882) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7584153648) (lf 1071939182069088278) (lf 7584153648) (lf 7584153648))) (node (node (lf 1695879) (lf 954848890023739420) (lf 1695879) (lf 1695879)) (node (lf 102266259734699) (lf 1035944470581657684) (lf 102266259734699) (lf 102266259734699)) (node (lf 14966972619) (lf 138004682096744) (lf 14966972619) (lf 14966972619)) (node (lf 3293449) (lf 8781505956480817807402) (lf 3293449) (lf 3293449))) (node (node (lf 6641530511650192507012) (lf 1035922480349102124) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16174817457) (lf 1130525561388253192) (lf 16174817457) (lf 16174817457)) (node (lf 1108007568620961942) (lf 7231979435594699227144) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3285391)) (node (node (lf 2147721228) (lf 864793390150582330) (lf 2147721228) (lf 2147721228)) (node (lf 864796144299262110) (lf 134700241584150) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029942616135) (lf 7969669061156398088212) (lf 61029942616135) (lf 61029942616135)) (lf 9060565064))) (node (node (node (lf 1122313) (lf 1026904285038542872) (lf 1122313) (lf 1122313)) (node (lf 12148121765) (lf 125351037239368) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 138001461477438) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007219) (lf 972878685319921696) (lf 2007219) (lf 2007219))) (node (node (lf 10805715081) (lf 1035913684256079900) (lf 10805715081) (lf 10805715081)) (node (lf 792728653582860428) (lf 1080983765390327898) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933395) (lf 7305577260705321746440) (lf 5704933395) (lf 5704933395)) (node (lf 3227927) (lf 104465953521726) (lf 3227927) (lf 3227927))) (node (node (lf 48929945346069) (lf 864790091615698996) (lf 48929945346069) (lf 48929945346069)) (node (lf 12550824083) (lf 1130500272888872972) (lf 12550824083) (lf 12550824083)) (node (lf 14564360344) (lf 972852293282758664) (lf 14564360344) (lf 14564360344)) (lf 1035911486239457304)) (node (node (lf 10805829783) (lf 981886980462428218) (lf 10805829783) (lf 10805829783)) (node (lf 141300197695665) (lf 1103503965234642976) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870067985174806694) (lf 765693307493105684) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9060679776)))) (node (node (node (node (lf 548883) (lf 774702705234247704) (lf 548883) (lf 548883)) (node (lf 87046200935750735069642768) (lf 105561169920064) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235375299) (lf 137999715991588) (lf 15235375299) (lf 15235375299)) (node (lf 16175177933) (lf 828750302432985110) (lf 16175177933) (lf 16175177933))) (node (node (lf 95118293082253) (lf 8486313007608072929308) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416589991) (lf 981896877006602316) (lf 12416589991) (lf 12416589991)) (node (lf 42336231399437) (lf 1130534361105285182) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056411) (lf 855785095410728998) (lf 2056411) (lf 2056411))) (node (node (lf 29139004465171) (lf 94564443029548) (lf 29139004465171) (lf 29139004465171)) (node (lf 11745452199) (lf 1103458883646619656) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530437) (lf 7453205256490795139080) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178801) (lf 7969885257028256448574) (lf 3178801) (lf 3178801))) (node (node (lf 119307280490633) (lf 8412670159695316156468) (lf 119307280490633) (lf 119307280490633)) (node (lf 4161060886) (lf 134702523645972) (lf 4161060886) (lf 4161060886)) (node (lf 53332690018337) (lf 7305586270103599759372) (lf 53332690018337) (lf 53332690018337)) (lf 1026919680147488820))) (node (node (node (lf 1409359877) (lf 7822284261949826400280) (lf 1409359877) (lf 1409359877)) (node (lf 2617548835) (lf 1026926275271098432) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 1130534359494672422) (lf 117111747289221) (lf 117111747289221)) (node (lf 132507192058063) (lf 855785094336987158) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 647179) (lf 954848888547246108) (lf 647179) (lf 647179)) (node (lf 58826892337187) (lf 981901275053113428) (lf 58826892337187) (lf 58826892337187)) (node (lf 1695823) (lf 1130534361642156102) (lf 1695823) (lf 1695823)) (node (lf 3187075) (lf 972868785957175334) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670547) (lf 981879283209945132) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702701) (lf 134702523547656) (lf 11879702701) (lf 11879702701)) (node (lf 14564253847) (lf 7010528434717234380808) (lf 14564253847) (lf 14564253847)) (node (lf 3195211) (lf 8191327255104513048646) (lf 3195211) (lf 3195211))) (node (node (lf 14698127507) (lf 8855464075059188760628) (lf 14698127507) (lf 14698127507)) (node (lf 4362592315) (lf 1130500273559961622) (lf 4362592315) (lf 4362592315)) (node (lf 57181383442500) (lf 101164465848332) (lf 57181383442500) (lf 57181383442500)) (lf 105560230330375))) (node (node (node (lf 11074183301) (lf 8043735262827291246616) (lf 11074183301) (lf 11074183301)) (node (lf 55528357404707) (lf 116554675683400) (lf 55528357404707) (lf 55528357404707)) (node (lf 12027736546106338197510) (lf 1103489672657010736) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194289) (lf 828753601639006240) (lf 16175194289) (lf 16175194289))) (node (node (lf 927837191354318982) (lf 981870487788011548) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 26941055131685) (lf 1026940568519573594) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 6051162634893771505672) (lf 16040845519) (lf 16040845519)) (node (lf 3244301) (lf 972878686393663536) (lf 3244301) (lf 3244301))) (node (node (lf 7822230220957683957892) (lf 837768491569725492) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466419) (lf 1130534357481406472) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 7305793433487435923464) (lf 66526963769429) (lf 66526963769429)) (lf 3187075)) (node (node (lf 10805813389) (lf 102261024423994) (lf 10805813389) (lf 10805813389)) (node (lf 35738356162593) (lf 1130494776672829472) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526599) (lf 7305631310497920057364) (lf 131407143526599) (lf 131407143526599)) (lf 116557293027412))) (node (node (node (lf 9740205143286557491204) (lf 1035911485232824344) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15369412773) (lf 8053850184) (lf 15369412773) (lf 15369412773)) (node (lf 58829040083011) (lf 134703731900490) (lf 58829040083011) (lf 58829040083011)) (node (lf 2023603) (lf 8191210140623480274976) (lf 2023603) (lf 2023603))) (node (node (lf 1319057) (lf 7527082324569524437036) (lf 1319057) (lf 1319057)) (node (lf 1062946280693858444) (lf 125352379449440) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698586323) (lf 5903633718300100444168) (lf 14698586323) (lf 14698586323)) (node (lf 3178785) (lf 107764488405060) (lf 3178785) (lf 3178785))) (node (node (lf 18143619751945) (lf 954862082686779444) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557179428) (lf 1103490769752735756) (lf 3557179428) (lf 3557179428)) (node (lf 6308978770) (lf 6051198665889813790732) (lf 6308978770) (lf 6308978770)) (lf 83571944390680)) (node (node (lf 1564831) (lf 102262635233338) (lf 1564831) (lf 1564831)) (node (lf 1153027620231119024) (lf 1130534359092019232) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66528037642343) (lf 855785094202769428) (lf 66528037642343) (lf 66528037642343)) (lf 125352379449355)))) (node (node (node (node (lf 1204357) (lf 810731500642664472) (lf 1204357) (lf 1204357)) (node (lf 106113677910169) (lf 8412670166292385923136) (lf 106113677910169) (lf 106113677910169)) (node (lf 46734412128323) (lf 134702523793446) (lf 46734412128323) (lf 46734412128323)) (node (lf 15906480301) (lf 6272631657866327261206) (lf 15906480301) (lf 15906480301))) (node (node (lf 112710479093893) (lf 7084387479601361141788) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879620745) (lf 112158239883340) (lf 11879620745) (lf 11879620745)) (node (lf 5167939596) (lf 1103503967650562116) (lf 5167939596) (lf 5167939596)) (node (lf 2105589) (lf 972878685722574886) (lf 2105589) (lf 2105589))) (node (node (lf 46732801155093) (lf 94566053642284) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452263) (lf 1103464381204840456) (lf 16040452263) (lf 16040452263)) (node (lf 1098997070630109380) (lf 6493992579054663139336) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3350935) (lf 972881980096708670) (lf 3350935) (lf 3350935))) (node (node (lf 119309428072601) (lf 954862085102796852) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953526425) (lf 1103489670777962516) (lf 12953526425) (lf 12953526425)) (node (lf 6510280736) (lf 7305631306099873546252) (lf 6510280736) (lf 6510280736)) (lf 864793387331960843))) (node (node (node (lf 2483134469) (lf 864774699392434200) (lf 2483134469) (lf 2483134469)) (node (lf 11208532131) (lf 8855473088855513284672) (lf 11208532131) (lf 11208532131)) (node (lf 954875284410613892) (lf 138001058709546) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1080995317645164718) (lf 1071957876451164182) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 647215) (lf 85769021095964) (lf 647215) (lf 647215)) (node (lf 90068884478223274941366282) (lf 1080980466318442580) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 1130534361910591562) (lf 6375989319) (lf 6375989319)) (node (lf 3260675) (lf 792726999885283370) (lf 3260675) (lf 3260675))) (node (node (lf 117108525703317) (lf 94565114314796) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607919) (lf 1103489669972656136) (lf 132504104607919) (lf 132504104607919)) (node (lf 16577716423) (lf 7305703361494888349704) (lf 16577716423) (lf 16577716423)) (node (lf 3178841) (lf 1071967769371410506) (lf 3178841) (lf 3178841))) (node (node (lf 102265185861778) (lf 1080962874132480052) (lf 102265185861778) (lf 102265185861778)) (node (lf 4362592303) (lf 1103489670912180246) (lf 4362592303) (lf 4362592303)) (node (lf 125909316706469) (lf 7969885229540465754124) (lf 125909316706469) (lf 125909316706469)) (lf 116553870278663))) (node (node (node (lf 73735) (lf 954846691000483864) (lf 73735) (lf 73735)) (node (lf 10773132750418740527108) (lf 1080980466318344264) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166964805) (lf 1130514568956166192) (lf 48933166964805) (lf 48933166964805)) (node (lf 811091) (lf 765699904562872352) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 85769021292572) (lf 3288473613) (lf 3288473613)) (node (lf 26391299309604) (lf 119854821277786) (lf 26391299309604) (lf 26391299309604)) (node (lf 13826097296) (lf 7231754255613330292744) (lf 13826097296) (lf 13826097296)) (node (lf 3244303) (lf 882802290967740464) (lf 3244303) (lf 3244303))) (node (node (lf 10256524826167014998022) (lf 837768494790950964) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557187603) (lf 1130485979237498892) (lf 3557187603) (lf 3557187603)) (node (lf 66526426865689) (lf 8781532959386884407304) (lf 66526426865689) (lf 66526426865689)) (lf 702645113813434392)) (node (node (lf 1302559) (lf 1080966172667084858) (lf 1302559) (lf 1302559)) (node (lf 4362469408) (lf 138001058627616) (lf 4362469408) (lf 4362469408)) (node (lf 135805726941351) (lf 6493992585651732906004) (lf 135805726941351) (lf 135805726941351)) (lf 116556286296075))) (node (node (node (lf 684626317392527492) (lf 7527046286976412385308) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125905692565637) (lf 125352379449416) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 138003608961118) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859795) (lf 891800694129475616) (lf 1859795) (lf 1859795))) (node (node (lf 3422724115) (lf 810742498040643628) (lf 3422724115) (lf 3422724115)) (node (lf 4228259887) (lf 8053932128) (lf 4228259887) (lf 4228259887)) (node (lf 1728707) (lf 7231799291609604079624) (lf 1728707) (lf 1728707)) (node (lf 3195173) (lf 1071965575314260038) (lf 3195173) (lf 3195173))) (node (node (lf 84122774184073) (lf 1035926877187407924) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973740181) (lf 1103503963892465676) (lf 101716973740181) (lf 101716973740181)) (node (lf 14967070923) (lf 828743704692031500) (lf 14967070923) (lf 14967070923)) (lf 1026906483658555403)) (node (node (lf 14966841503) (lf 1035930175990972474) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 1130500274499485732) (lf 1597507) (lf 1597507)) (node (lf 62129454227529) (lf 7305793440084505690132) (lf 62129454227529) (lf 62129454227529)) (lf 8053932039))))) (node (node (node (node (node (lf 286725) (lf 8412417942723020161048) (lf 286725) (lf 286725)) (node (lf 53328528777241) (lf 1080966173204283450) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 1103490771363348516) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 7969885233938512265236) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 42334217707533) (lf 774704905868115996) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745419427) (lf 8053932104) (lf 11745419427) (lf 11745419427)) (node (lf 120410282221763) (lf 1103489673596534846) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007253) (lf 792723701350400036) (lf 2007253) (lf 2007253))) (node (node (lf 12013707411) (lf 837764096744439852) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 1080989262411546724) (lf 4228243495) (lf 4228243495)) (node (lf 48933972369429) (lf 6125039683181291503624) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260711) (lf 118759604682840) (lf 3260711) (lf 3260711))) (node (node (lf 119307817394327) (lf 918833286473154612) (lf 119307817394327) (lf 119307817394327)) (node (lf 9002839869819446395028) (lf 1103469879568367636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510338127) (lf 7969660049559096819724) (lf 6510338127) (lf 6510338127)) (lf 85769960259595))) (node (node (node (lf 1597575) (lf 8855247886883911794712) (lf 1597575) (lf 1597575)) (node (lf 7084274890716363292816) (lf 8412697187890150195264) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 97926090784102505085681668) (lf 1130512369261789222) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584211047) (lf 8781397859094644441110) (lf 7584211047) (lf 7584211047))) (node (node (lf 918828891648401540) (lf 837755300651417628) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 96768164659336) (lf 1035940072535146572) (lf 96768164659336) (lf 96768164659336)) (node (lf 112713566560397) (lf 1130514570432561222) (lf 112713566560397) (lf 112713566560397)) (node (lf 901214) (lf 855775195645329446) (lf 901214) (lf 901214))) (node (node (lf 83418980732527781374738436) (lf 8043735273822407524396) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416605713) (lf 1130493675550572552) (lf 35737416605713) (lf 35737416605713)) (node (lf 14967054547) (lf 7010510420318724866056) (lf 14967054547) (lf 14967054547)) (node (lf 3162439) (lf 891820485338775620) (lf 3162439) (lf 3162439))) (node (node (lf 7969822186296669536392) (lf 1026919677798645812) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4161232946) (lf 134700107366420) (lf 4161232946) (lf 4161232946)) (node (lf 15504023779) (lf 828755799320117260) (lf 15504023779) (lf 15504023779)) (lf 102262634921991))) (node (node (node (lf 9463472261) (lf 1026904284635660312) (lf 9463472261) (lf 9463472261)) (node (lf 12013854883) (lf 954875276826345544) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1103500667370799146) (lf 1630279) (lf 1630279)) (node (lf 7584202856) (lf 891795196571336726) (lf 7584202856) (lf 7584202856))) (node (node (lf 1695889) (lf 918820093944234012) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 1026937271326900308) (lf 102815948431523) (lf 102815948431523)) (node (lf 1827023) (lf 138003608305758) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 1071957877793341482) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670533) (lf 1026915281094344748) (lf 117108525670533) (lf 117108525670533)) (node (lf 132504104607917) (lf 1103500665089097736) (lf 132504104607917) (lf 132504104607917)) (node (lf 999917878626533526) (lf 972878683709308936) (lf 999917878626533526) (lf 999917878626533526)) (lf 3228009)) (node (node (lf 1286173) (lf 8043645209526441345082) (lf 1286173) (lf 1286173)) (node (lf 864796144299262110) (lf 1103500666028621846) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9003074083391570215076) (lf 6493929535256949604372) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 125353386082376))) (node (node (node (lf 1237127) (lf 83569998037016) (lf 1237127) (lf 1237127)) (node (lf 15369281699) (lf 119853881704520) (lf 15369281699) (lf 15369281699)) (node (lf 57729259986953) (lf 138000521297968) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056437) (lf 882806692772347936) (lf 2056437) (lf 2056437))) (node (node (lf 10805715085) (lf 1026906485001322524) (lf 10805715085) (lf 10805715085)) (node (lf 97318390243469) (lf 1035947769116541018) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 6493920521460625080328) (lf 1728595) (lf 1728595)) (node (lf 3227925) (lf 882809992917844030) (lf 3227925) (lf 3227925))) (node (node (lf 1253401) (lf 864790090944610356) (lf 1253401) (lf 1253401)) (node (lf 12148170915) (lf 1103475376589717516) (lf 12148170915) (lf 12148170915)) (node (lf 12691792317210304249880) (lf 7969903241739952013320) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 981868290710913048)) (node (node (lf 6375596055) (lf 954865382698156090) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744817) (lf 1103492970118201376) (lf 141300197744817) (lf 141300197744817)) (node (lf 1071983720075411622) (lf 6494019607249497178132) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 126452897726560)))) (node (node (node (node (lf 286731) (lf 774702703623634968) (lf 286731) (lf 286731)) (node (lf 53330676293657) (lf 1035933474257174592) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161600707) (lf 1103503965503078436) (lf 14161600707) (lf 14161600707)) (node (lf 60480320782378) (lf 999880488116797460) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 81000833945388945089052676) (lf 8043591149838238384156) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879637157) (lf 8486457149184428113996) (lf 11879637157) (lf 11879637157)) (node (lf 119860459299010) (lf 1130525565012131902) (lf 119860459299010) (lf 119860459299010)) (node (lf 991336) (lf 7010528451209908797478) (lf 991336) (lf 991336))) (node (node (lf 1466515) (lf 864785693569187884) (lf 1466515) (lf 1466515)) (node (lf 11879702695) (lf 126451891126374) (lf 11879702695) (lf 11879702695)) (node (lf 48384216547348) (lf 7010483398720960593928) (lf 48384216547348) (lf 48384216547348)) (node (lf 3195179) (lf 7305793463174249873470) (lf 3195179) (lf 3195179))) (node (node (lf 88520954912905) (lf 918833288083767348) (lf 88520954912905) (lf 88520954912905)) (node (lf 4161159206) (lf 1103475377126588436) (lf 4161159206) (lf 4161159206)) (node (lf 14967070927) (lf 6051207673089068548108) (lf 14967070927) (lf 14967070927)) (lf 98965106786356))) (node (node (node (lf 873787397950718084) (lf 837753100688637976) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 864779649745617040) (lf 1026926274868412480) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 125907840311491) (lf 134701315325990) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449927759) (lf 7305703369191469744150) (lf 7449927759) (lf 7449927759))) (node (node (lf 385041) (lf 8412580074508629049372) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 8412697198885266473044) (lf 1400875) (lf 1400875)) (node (lf 15906480269) (lf 134703462809670) (lf 15906480269) (lf 15906480269)) (node (lf 17248952513) (lf 7969885243834116915238) (lf 17248952513) (lf 17248952513))) (node (node (lf 99516071190675) (lf 954857686116761644) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124826914795126800) (lf 1130496974085505032) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16577716441) (lf 7969741112153366380552) (lf 16577716441) (lf 16577716441)) (node (lf 3293511) (lf 999906876395864132) (lf 3293511) (lf 3293511))) (node (node (lf 12550660253) (lf 98964100350004) (lf 12550660253) (lf 12550660253)) (node (lf 12550824107) (lf 1130493676490096662) (lf 12550824107) (lf 12550824107)) (node (lf 15504007331) (lf 855785093665898508) (lf 15504007331) (lf 15504007331)) (lf 954868683179196480))) (node (node (node (lf 10000375941) (lf 83570937364504) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 1080976068271767624) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 134702523875376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194349) (lf 828752502127362080) (lf 16175194349) (lf 16175194349))) (node (node (lf 1433759) (lf 8855392004271011168284) (lf 1433759) (lf 1433759)) (node (lf 102266125508770) (lf 1080980466318524500) (lf 102266125508770) (lf 102266125508770)) (node (lf 16040714443) (lf 5460866824533992112136) (lf 16040714443) (lf 16040714443)) (node (lf 3326217) (lf 882798992432857130) (lf 3326217) (lf 3326217))) (node (node (lf 7822122132367603810436) (lf 1080958476085968940) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16174686353) (lf 134699302060040) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568218308758) (lf 7305766411889671651336) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3309935)) (node (node (lf 1946320908) (lf 864793391090106426) (lf 1946320908) (lf 1946320908)) (node (lf 105565935485086) (lf 137998776467478) (lf 105565935485086) (lf 105565935485086)) (node (lf 61029942616103) (lf 675621314945531924) (lf 61029942616103) (lf 61029942616103)) (lf 131950455947336))) (node (node (node (lf 9739988966106397196292) (lf 8855464059666025971736) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11611185285) (lf 126450683084872) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745161) (lf 134703329247300) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056439) (lf 101165808025632) (lf 2056439) (lf 2056439))) (node (node (lf 11879456905) (lf 85769960898588) (lf 11879456905) (lf 11879456905)) (node (lf 1062946280693907620) (lf 1035953265466703968) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107586627) (lf 7453151213295266594824) (lf 6107586627) (lf 6107586627)) (node (lf 3277079) (lf 1071961177267748926) (lf 3277079) (lf 3277079))) (node (node (lf 18143619768329) (lf 8855301945472603127860) (lf 18143619768329) (lf 18143619768329)) (node (lf 837768498751226002) (lf 134702523580428) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1794139) (lf 1071931485487693832) (lf 1794139) (lf 1794139)) (lf 1035911484024225803)) (node (node (lf 12819112095) (lf 981886981401952314) (lf 12819112095) (lf 12819112095)) (node (lf 141300197695649) (lf 1130525562998865952) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129454243941) (lf 7305703368091958116372) (lf 62129454243941) (lf 62129454243941)) (lf 8053850123)))) (node (node (node (node (lf 548899) (lf 8486276976612030644248) (lf 548899) (lf 548899)) (node (lf 87046201075363972919787536) (lf 918839884214009920) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8338874188302428700867) (lf 1130534359360454692) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177901) (lf 7305631311597431685142) (lf 16175177901) (lf 16175177901))) (node (node (lf 112710479126669) (lf 810733701947621404) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879637129) (lf 1035940071327137868) (lf 11879637129) (lf 11879637129)) (node (lf 5167988804) (lf 1103490773510832196) (lf 5167988804) (lf 5167988804)) (node (lf 2056379) (lf 882806693175001126) (lf 2056379) (lf 2056379))) (node (node (lf 46732801122323) (lf 1026915279751938092) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 1130480481410842632) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530389) (lf 7969714090555602108424) (lf 119311307530389) (lf 119311307530389)) (node (lf 3211569) (lf 891817186803892286) (lf 3211569) (lf 3211569))) (node (node (lf 119309428007061) (lf 8486457135990288580660) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953526453) (lf 138001058529300) (lf 12953526453) (lf 12953526453)) (node (lf 6510329944) (lf 675616916899020812) (lf 6510329944) (lf 6510329944)) (lf 98964099989511))) (node (node (node (lf 2483101701) (lf 8043645190834743672856) (lf 2483101701) (lf 2483101701)) (node (lf 2885984291) (lf 8855464081656258527296) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 1103478677137915946) (lf 125907840311429) (lf 125907840311429)) (node (lf 132507192058031) (lf 891813891356016662) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 385031) (lf 85768350007324) (lf 385031) (lf 385031)) (node (lf 58827831877675) (lf 1026937269984690260) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 1130525565817438282) (lf 5302214727) (lf 5302214727)) (node (lf 3195139) (lf 8781623047872106397734) (lf 3195139) (lf 3195139))) (node (node (lf 117110136283283) (lf 8486484153190006341676) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849709) (lf 138001058430984) (lf 132503030849709) (lf 132503030849709)) (node (lf 16577667223) (lf 7305676339897124077576) (lf 16577667223) (lf 16577667223)) (node (lf 3293515) (lf 972886378143219782) (lf 3293515) (lf 3293515))) (node (node (lf 14698373277) (lf 1026919679140855860) (lf 14698373277) (lf 14698373277)) (node (lf 4362592315) (lf 134702523662358) (lf 4362592315) (lf 4362592315)) (node (lf 57181383442468) (lf 855760901994168332) (lf 57181383442468) (lf 57181383442468)) (lf 105562176831552))) (node (node (node (lf 13221666949) (lf 954846690329395224) (lf 13221666949) (lf 13221666949)) (node (lf 29140078338053) (lf 1026937269984591944) (lf 29140078338053) (lf 29140078338053)) (node (lf 15503777987) (lf 1130511270421233712) (lf 15503777987) (lf 15503777987)) (node (lf 16175177905) (lf 7305658338692754096160) (lf 16175177905) (lf 16175177905))) (node (node (lf 1187857) (lf 981870488727535644) (lf 1187857) (lf 1187857)) (node (lf 26941055131661) (lf 1035947767908532314) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174932173) (lf 6124949611188743929864) (lf 16174932173) (lf 16174932173)) (node (lf 3260685) (lf 101166881767472) (lf 3260685) (lf 3260685))) (node (node (lf 7822230220957885309060) (lf 837768493180338228) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 434227) (lf 1103463281961631756) (lf 434227) (lf 434227)) (node (lf 53332287332377) (lf 7453367386077380771848) (lf 53332287332377) (lf 53332287332377)) (lf 3219847)) (node (node (lf 10537312397) (lf 1026922976333332538) (lf 10537312397) (lf 10537312397)) (node (lf 4362584112) (lf 1130496975696117792) (lf 4362584112) (lf 4362584112)) (node (lf 131407143526567) (lf 7969714097152671875092) (lf 131407143526567) (lf 131407143526567)) (lf 1035944469373550603))) (node (node (node (lf 9740205143287027277830) (lf 83570937643032) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15369281669) (lf 1035953265466703944) (lf 15369281669) (lf 15369281669)) (node (lf 58829979623499) (lf 138002266783818) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056419) (lf 855771897110446112) (lf 2056419) (lf 2056419))) (node (node (lf 1450129) (lf 7822230229749414133804) (lf 1450129) (lf 1450129)) (node (lf 1433647) (lf 1080990361923141728) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 6124994647185017716744) (lf 14295916739) (lf 14295916739)) (node (lf 3211553) (lf 909835988728627270) (lf 3211553) (lf 3211553))) (node (node (lf 48929945329673) (lf 981883680853655604) (lf 48929945329673) (lf 48929945329673)) (node (lf 3557179412) (lf 1130512367516958732) (lf 3557179412) (lf 3557179412)) (node (lf 6308978762) (lf 6124985642184786214924) (lf 6308978762) (lf 6308978762)) (lf 954848891969896476)) (node (node (lf 1826975) (lf 1026922976736215098) (lf 1826975) (lf 1826975)) (node (lf 1153027620231119008) (lf 1103475378200330276) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129454243913) (lf 972878684514615316) (lf 62129454243913) (lf 62129454243913)) (lf 1080990361923141643)))) (node (node (node (node (lf 1335429) (lf 7822230218754297856024) (lf 1335429) (lf 1335429)) (node (lf 88521223381137) (lf 8486457142587358347328) (lf 88521223381137) (lf 88521223381137)) (node (lf 46734412161093) (lf 138001058676774) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080994217999302828) (lf 6493992586751244533782) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 112711552835717) (lf 837755297430192156) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416491657) (lf 8486529206778466173004) (lf 12416491657) (lf 12416491657)) (node (lf 13758980293) (lf 1130525565414785092) (lf 13758980293) (lf 13758980293)) (node (lf 2105581) (lf 999900283486847014) (lf 2105581) (lf 2105581))) (node (node (lf 29139004465157) (lf 7822338316140471222316) (lf 29139004465157) (lf 29139004465157)) (node (lf 16040583343) (lf 1130485978969063432) (lf 16040583343) (lf 16040583343)) (node (lf 1098997070630109332) (lf 7231862342004387381256) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3178821) (lf 1071961172301643838) (lf 3178821) (lf 3178821))) (node (node (lf 119309428007049) (lf 981883681256456244) (lf 119309428007049) (lf 119309428007049)) (node (lf 105565532881048) (lf 1103490770289606676) (lf 105565532881048) (lf 105565532881048)) (node (lf 1859683) (lf 720652913172807692) (lf 1859683) (lf 1859683)) (lf 102263641669690))) (node (node (node (lf 4630618117) (lf 918817891968155672) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 1035933475465379904) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878448541828) (lf 1130507971483648042) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131957436039342) (lf 7305793441184017317910) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 81605370723245044590002182) (lf 1080949679992668188) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884532267570048622602) (lf 116556286394452) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731143) (lf 1103503968992739416) (lf 7449731143) (lf 7449731143)) (node (lf 3293443) (lf 891813892698193962) (lf 3293443) (lf 3293443))) (node (node (lf 99516071190661) (lf 1080958476085887020) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460909) (lf 1103490769484300296) (lf 12953460909) (lf 12953460909)) (node (lf 14966907031) (lf 792708308187611144) (lf 14966907031) (lf 14966907031)) (node (lf 3227993) (lf 999917871512141912) (lf 3227993) (lf 3227993))) (node (node (lf 119857371906194) (lf 98964100431924) (lf 119857371906194) (lf 119857371906194)) (node (lf 516155) (lf 1130511268676403222) (lf 516155) (lf 516155)) (node (lf 130307497435301) (lf 891789699013197836) (lf 130307497435301) (lf 130307497435301)) (lf 116557292929096))) (node (node (node (lf 188423) (lf 8855392002071987912728) (lf 188423) (lf 188423)) (node (lf 10773348923200854310916) (lf 116556286296136) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259987013) (lf 1103500667773452336) (lf 57729259987013) (lf 57729259987013)) (node (lf 811059) (lf 828759099197227040) (lf 811059) (lf 811059))) (node (node (lf 2214731785) (lf 1080949679992864796) (lf 2214731785) (lf 2214731785)) (node (lf 24741830492172) (lf 1026940568922259546) (lf 24741830492172) (lf 24741830492172)) (node (lf 131955221430416) (lf 7305541231908302716936) (lf 131955221430416) (lf 131955221430416)) (node (lf 3260687) (lf 7969885249331675054128) (lf 3260687) (lf 3260687))) (node (node (lf 10268893331) (lf 864790089333997620) (lf 10268893331) (lf 10268893331)) (node (lf 483379) (lf 1103469879031496716) (lf 483379) (lf 483379)) (node (lf 66526963769417) (lf 7453376393276635529224) (lf 66526963769417) (lf 66526963769417)) (lf 774702707851493400)) (node (node (lf 2214846487) (lf 102262635036730) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389105) (lf 1130507970812559392) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143297191) (lf 7453223277486374420500) (lf 131407143297191) (lf 131407143297191)) (lf 119854821228551))) (node (node (node (lf 106507) (lf 7822194192156302082076) (lf 106507) (lf 106507)) (node (lf 125906229436549) (lf 126450951569480) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291179273090748661770) (lf 16443179112) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859763) (lf 1071944679627227168) (lf 1859763) (lf 1859763))) (node (node (lf 5570207763) (lf 810742498980167724) (lf 5570207763) (lf 5570207763)) (node (lf 7449485359) (lf 131949449314400) (lf 7449485359) (lf 7449485359)) (node (lf 1728659) (lf 7305586267904576503816) (lf 1728659) (lf 1728659)) (node (lf 3227941) (lf 972888582535184458) (lf 3227941) (lf 3227941))) (node (node (lf 101715094462613) (lf 98963160629300) (lf 101715094462613) (lf 101715094462613)) (node (lf 99517816152213) (lf 134699570495500) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569931) (lf 7010429357724455305228) (lf 14698569931) (lf 14698569931)) (lf 1035913685262712860)) (node (node (lf 1318945) (lf 8855473085556978401338) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 134702523777060) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738633) (lf 8191237155624174780436) (lf 66527500738633) (lf 66527500738633)) (lf 8053932043))))) (node (node (node (node (node (lf 548869) (lf 8486204919017992585240) (lf 548869) (lf 548869)) (node (lf 53328528777233) (lf 954868679756546112) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161584323) (lf 1130512369127571492) (lf 14161584323) (lf 14161584323)) (node (lf 58830516477995) (lf 891794097059708948) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 42333143932933) (lf 810733699665920028) (lf 42333143932933) (lf 42333143932933)) (node (lf 15503515811) (lf 131949449314376) (lf 15503515811) (lf 15503515811)) (node (lf 981897982156300482) (lf 1130512370872401982) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2007221) (lf 855785095276511268) (lf 2007221) (lf 2007221))) (node (node (lf 14161191059) (lf 864785691287486508) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 125352379498596) (lf 7449468967) (lf 7449468967)) (node (lf 46734814781461) (lf 6272613635771236352008) (lf 46734814781461) (lf 46734814781461)) (node (lf 3309863) (lf 1071975470918910040) (lf 3309863) (lf 3309863))) (node (node (lf 101715094462601) (lf 8412634130898297126964) (lf 101715094462601) (lf 101715094462601)) (node (lf 1098977826827436180) (lf 1103472078591655956) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510338079) (lf 8191020978444014092300) (lf 6510338079) (lf 6510338079)) (lf 94567060668460))) (node (node (node (lf 1335443) (lf 810731503863889944) (lf 1335443) (lf 1335443)) (node (lf 725166411895472272) (lf 8486484164185122619456) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 97926681079912863791333380) (lf 1130514568285077542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449960551) (lf 6494019608349008805910) (lf 7449960551) (lf 7449960551))) (node (node (lf 918828892453732493) (lf 864776895194464284) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 101166211170440) (lf 112158239965260) (lf 101166211170440) (lf 101166211170440)) (node (lf 130305886871693) (lf 1103500669249847366) (lf 130305886871693) (lf 130305886871693)) (node (lf 901182) (lf 8781505954281794551846) (lf 901182) (lf 901182))) (node (node (lf 83418980840614172431630340) (lf 954857685445673004) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 62126769446957) (lf 1103473177297993736) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564352199) (lf 7231871349203642138632) (lf 14564352199) (lf 14564352199)) (node (lf 3211591) (lf 8781541999571487998020) (lf 3211591) (lf 3211591))) (node (node (lf 7969822190145161576584) (lf 1035926877187604532) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959832618) (lf 137998642249748) (lf 3959832618) (lf 3959832618)) (node (lf 15369789635) (lf 765688909446594572) (lf 15369789635) (lf 15369789635)) (lf 102263642062906))) (node (node (node (lf 10000343173) (lf 1035911484024619032) (lf 10000343173) (lf 10000343173)) (node (lf 15235080355) (lf 112156629106760) (lf 15235080355) (lf 15235080355)) (node (lf 56629748359235) (lf 1130525563669954602) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129789796400) (lf 8781541974282720559126) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1302663) (lf 8412670146501176623132) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 1035944469642133588) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1958095) (lf 1130534363252768862) (lf 1958095) (lf 1958095)) (node (lf 3227913) (lf 7231979454286396899370) (lf 3227913) (lf 3227913))) (node (node (lf 117110136348821) (lf 1035922479409578028) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030833297) (lf 1130522262853320712) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568621060246) (lf 101164197412872) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3309929)) (node (node (lf 18143888187405) (lf 8412580091001303466042) (lf 18143888187405) (lf 18143888187405)) (node (lf 105565935583406) (lf 1103503964563554326) (lf 105565935583406) (lf 105565935583406)) (node (lf 1099008066820014244) (lf 828744804740546580) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 126452897726536))) (node (node (node (lf 1368199) (lf 1080947480969609240) (lf 1368199) (lf 1368199)) (node (lf 125905692565667) (lf 1080983764853276744) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745221) (lf 1130534360165761072) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007267) (lf 891813892027105312) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 1035913683316555804) (lf 11879456909) (lf 11879456909)) (node (lf 130304007577741) (lf 1080983764853407834) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 828743704423596040) (lf 6107603027) (lf 6107603027)) (node (lf 3162391) (lf 909831590682116158) (lf 3162391) (lf 3162391))) (node (node (lf 18143619768341) (lf 8412580087702768582708) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148170899) (lf 1130496974353940492) (lf 12148170899) (lf 12148170899)) (node (lf 12691900403601361141784) (lf 909801898499457032) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 83571944194072)) (node (node (lf 6375858207) (lf 954865383637680186) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744801) (lf 1130514567882424352) (lf 141300197744801) (lf 141300197744801)) (node (lf 1108012517094375590) (lf 7010528441314304147476) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 126450683084811)))) (node (node (node (node (lf 548875) (lf 7822194189957278826520) (lf 548875) (lf 548875)) (node (lf 53330676293649) (lf 105560230395968) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235342531) (lf 1130525563267301412) (lf 15235342531) (lf 15235342531)) (node (lf 58830449360938) (lf 1071938082557460500) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 81000834017446539126980612) (lf 810733701276532764) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416508069) (lf 954875278302806092) (lf 12416508069) (lf 12416508069)) (node (lf 119860593516738) (lf 134702925938750) (lf 119860593516738) (lf 119860593516738)) (node (lf 991320) (lf 828759099599880230) (lf 991320) (lf 991320))) (node (node (lf 1728659) (lf 864785694508711980) (lf 1728659) (lf 1728659)) (node (lf 12819243183) (lf 1080990362460094566) (lf 12819243183) (lf 12819243183)) (node (lf 46734747664404) (lf 7231844327605877866504) (lf 46734747664404) (lf 46734747664404)) (node (lf 3244331) (lf 882809987549134910) (lf 3244331) (lf 3244331))) (node (node (lf 119307817394325) (lf 8043735278220454035508) (lf 119307817394325) (lf 119307817394325)) (node (lf 4161159190) (lf 1130496974890811412) (lf 4161159190) (lf 4161159190)) (node (lf 14967070879) (lf 6272568601973985820684) (lf 14967070879) (lf 14967070879)) (lf 954862086109429812))) (node (node (node (lf 1089541) (lf 837753101628162072) (lf 1089541) (lf 1089541)) (node (lf 864779649611399312) (lf 105560230592576) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 125908377182403) (lf 137999850209318) (lf 125908377182403) (lf 125908377182403)) (node (lf 7449927727) (lf 7453277321781414592534) (lf 7449927727) (lf 7449927727))) (node (node (lf 647185) (lf 864776897476165660) (lf 647185) (lf 647185)) (node (lf 25841543503907) (lf 8486484175180238897236) (lf 25841543503907) (lf 25841543503907)) (node (lf 130305886822541) (lf 138001997692998) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248944320) (lf 891803992664358950) (lf 17248944320) (lf 17248944320))) (node (node (lf 117108257235091) (lf 8855392013067104190508) (lf 117108257235091) (lf 117108257235091)) (node (lf 91882494649641645491191824) (lf 1103478674856214536) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14967054487) (lf 747672311913824264) (lf 14967054487) (lf 14967054487)) (node (lf 3342663) (lf 1071964470836527172) (lf 3342663) (lf 3342663))) (node (node (lf 14698143901) (lf 8486529193584326639668) (lf 14698143901) (lf 14698143901)) (node (lf 1126004372998078634) (lf 1130494776001740822) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876069) (lf 891813890684928012) (lf 1876069) (lf 1876069)) (lf 1026926277217255488))) (node (node (node (lf 11074117765) (lf 918817893310365720) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 112158239719496) (lf 1351717) (lf 1351717)) (node (lf 12027736542807803314182) (lf 138001058758704) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 17248952559) (lf 7305649331493499338784) (lf 17248952559) (lf 17248952559))) (node (node (lf 1695903) (lf 954848890963263516) (lf 1695903) (lf 1695903)) (node (lf 102266259726498) (lf 116556286476372) (lf 102266259726498) (lf 102266259726498)) (node (lf 14966972615) (lf 5534653800828964536328) (lf 14966972615) (lf 14966972615)) (node (lf 3178765) (lf 855785096081817648) (lf 3178765) (lf 3178765))) (node (node (lf 7822230220957885309074) (lf 94566053920812) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132504104607889) (lf 137997836943368) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777753) (lf 7969849198544423469064) (lf 1777753) (lf 1777753)) (lf 3342703)) (node (node (lf 17594132365324) (lf 954865381221662778) (lf 17594132365324) (lf 17594132365324)) (node (lf 105015844126878) (lf 1130534358420930582) (lf 105015844126878) (lf 105015844126878)) (node (lf 57731273252903) (lf 6493974571253223391252) (lf 57731273252903) (lf 57731273252903)) (lf 9060679752))) (node (node (node (lf 79791760533807327459983364) (lf 1026904285978066968) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15369347237) (lf 7114326088) (lf 15369347237) (lf 15369347237)) (node (lf 468414498119122952) (lf 134703463465030) (lf 468414498119122952) (lf 468414498119122952)) (node (lf 2023651) (lf 7305766425083811184672) (lf 2023651) (lf 2023651))) (node (node (lf 1187977) (lf 1080949680529866780) (lf 1187977) (lf 1187977)) (node (lf 1062946280693907596) (lf 125351439925344) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12470404363979179180050) (lf 7969660047360073564168) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3293463) (lf 891820490707484740) (lf 3293463) (lf 3293463))) (node (node (lf 48930482233367) (lf 864790092555223092) (lf 48930482233367) (lf 48930482233367)) (node (lf 1482805) (lf 138001058463756) (lf 1482805) (lf 1482805)) (node (lf 52232909905995) (lf 5534689831825006821388) (lf 52232909905995) (lf 52232909905995)) (lf 1080947482513244184)) (node (node (lf 14966595743) (lf 1026922976333529146) (lf 14966595743) (lf 14966595743)) (node (lf 141300197630113) (lf 134700912672800) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500755045) (lf 7453277320681902964756) (lf 66527500755045) (lf 66527500755045)) (lf 1035953267681312868)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774702705905336344) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357631641) (lf 918839885153534016) (lf 88521357631641) (lf 88521357631641)) (node (lf 1613893) (lf 1130496976098770982) (lf 1613893) (lf 1613893)) (node (lf 15906676941) (lf 7969714098252183502870) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552868493) (lf 8855247889082935050268) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416508041) (lf 112157300359244) (lf 12416508041) (lf 12416508041)) (node (lf 5167988748) (lf 1130512371275055172) (lf 5167988748) (lf 5167988748)) (node (lf 2105595) (lf 891813892429758502) (lf 2105595) (lf 2105595))) (node (node (lf 29139004497941) (lf 1035922479140896812) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452267) (lf 1103463281693196296) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 720650714149552136) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244337) (lf 8781541996272953114686) (lf 3244337) (lf 3244337))) (node (node (lf 101715631349897) (lf 954862084163272756) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115288703129) (lf 1103486372243030036) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332622901280) (lf 6493974566855176880140) (lf 53332622901280) (lf 53332622901280)) (lf 98965107179572))) (node (node (node (lf 4630585349) (lf 864774697781821464) (lf 4630585349) (lf 4630585349)) (node (lf 3422855203) (lf 1026926276210622528) (lf 3422855203) (lf 3422855203)) (node (lf 125908377182341) (lf 1130500274902138922) (lf 125908377182341) (lf 125908377182341)) (node (lf 131957436235982) (lf 972878684648833046) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 385055) (lf 1026906483658915868) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 1035944469373648980) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989323) (lf 134703731245130) (lf 6375989323) (lf 6375989323)) (node (lf 3227907) (lf 1071947978162110502) (lf 3227907) (lf 3227907))) (node (node (lf 86321931657349) (lf 981879283881033772) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953460911) (lf 1103486371437723656) (lf 12953460911) (lf 12953460911)) (node (lf 14967005383) (lf 765686710423339016) (lf 14967005383) (lf 14967005383)) (node (lf 3342667) (lf 1071965570348154950) (lf 3342667) (lf 3342667))) (node (node (lf 14698373279) (lf 8855473082258443518004) (lf 14698373279) (lf 14698373279)) (node (lf 4362592303) (lf 138001058545686) (lf 4362592303) (lf 4362592303)) (node (lf 55531914428452) (lf 7305793435686459179020) (lf 55531914428452) (lf 55531914428452)) (lf 105562176946240))) (node (node (node (lf 13221798021) (lf 8412670144302153367576) (lf 13221798021) (lf 13221798021)) (node (lf 55528894341157) (lf 1035944469373550664) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503843527) (lf 1103490772168654896) (lf 15503843527) (lf 15503843527)) (node (lf 17248952497) (lf 747685506053357600) (lf 17248952497) (lf 17248952497))) (node (node (lf 1140957193) (lf 1026906483659112476) (lf 1140957193) (lf 1140957193)) (node (lf 24741897609229) (lf 119853881753690) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174915729) (lf 6272523563778688778248) (lf 16174915729) (lf 16174915729)) (node (lf 3162383) (lf 1071957878195994672) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 8412553066105004310580) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 1130484879725854732) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865737) (lf 7969876220142187741192) (lf 66526426865737) (lf 66526426865737)) (lf 83571943604235)) (node (node (lf 88521223348365) (lf 1035930175722291258) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362584096) (lf 1130500274231050272) (lf 4362584096) (lf 4362584096)) (node (lf 127008828350631) (lf 720657311219318804) (lf 127008828350631) (lf 127008828350631)) (lf 1080980467862077524))) (node (node (node (lf 10268778629) (lf 1080947481506611224) (lf 10268778629) (lf 10268778629)) (node (lf 99517413499013) (lf 125351439925320) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829174300739) (lf 134704671424600) (lf 58829174300739) (lf 58829174300739)) (node (lf 2056403) (lf 7305793446681575456800) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 810742497369554988) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 126451891093600) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 6493929528659879837704) (lf 14295916691) (lf 14295916691)) (node (lf 3244321) (lf 972886383511928902) (lf 3244321) (lf 3244321))) (node (node (lf 48930482233353) (lf 98962489540660) (lf 48930482233353) (lf 48930482233353)) (node (lf 29140413874196) (lf 1103492968776024076) (lf 29140413874196) (lf 29140413874196)) (node (lf 6107578442) (lf 6272559594774731063308) (lf 6107578442) (lf 6107578442)) (lf 85770967449628)) (node (node (lf 12819095703) (lf 8855464078357723643962) (lf 12819095703) (lf 12819095703)) (node (lf 1153027620231053472) (lf 1130496975964553252) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 66527500755017) (lf 101165002719252) (lf 66527500755017) (lf 66527500755017)) (lf 126452897874022)))) (node (node (node (node (lf 1597573) (lf 8043591147639215128600) (lf 1597573) (lf 1597573)) (node (lf 106113677893785) (lf 954868681233039424) (lf 106113677893785) (lf 106113677893785)) (node (lf 55530505183301) (lf 1130507971215212582) (lf 55530505183301) (lf 55530505183301)) (node (lf 1957999) (lf 828753600967917590) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 837755299040804892) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416589961) (lf 1026932872340865100) (lf 12416589961) (lf 12416589961)) (node (lf 15906480331) (lf 134703328591940) (lf 15906480331) (lf 15906480331)) (node (lf 2007277) (lf 101166210678822) (lf 2007277) (lf 2007277))) (node (node (lf 46732801187861) (lf 8412634126500250615852) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 1103469878763061256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9002984002601856041108) (lf 7305649318299359805448) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195205) (lf 7453376426261984362564) (lf 3195205) (lf 3195205))) (node (node (lf 6789122479188201341064) (lf 8412697181293080428596) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1531963) (lf 1130514567077117972) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 738667311682322444) (lf 6913040483) (lf 6913040483)) (lf 102261695397895))) (node (node (node (lf 2483200005) (lf 954846689523990552) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 1080969471202246720) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276495052932) (lf 1130511270018580522) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407076245678) (lf 882787997316579350) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187975) (lf 85769960620060) (lf 1187975) (lf 1187975)) (node (lf 90068884532267569981440010) (lf 8486529211176512684116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 134704670769240) (lf 7449862223) (lf 7449862223)) (node (lf 3318163) (lf 972878685991010346) (lf 3318163) (lf 3318163))) (node (node (lf 117108257235077) (lf 94566053838892) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879686289) (lf 1130512367248523272) (lf 11879686289) (lf 11879686289)) (node (lf 16577716375) (lf 855785093397463048) (lf 16577716375) (lf 16577716375)) (node (lf 3277145) (lf 1071975465952804952) (lf 3277145) (lf 3277145))) (node (node (lf 119859250970780) (lf 1080962874669400116) (lf 119859250970780) (lf 119859250970780)) (node (lf 516143) (lf 1103490770423824406) (lf 516143) (lf 516143)) (node (lf 1099008066820260036) (lf 8781541968785162420236) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 116553870278667))) (node (node (node (lf 319495) (lf 954846691940007960) (lf 319495) (lf 319495)) (node (lf 10773348927598900822020) (lf 119853210615880) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 40136939708425) (lf 1103503966308384816) (lf 40136939708425) (lf 40136939708425)) (node (lf 679987) (lf 7305703374689027883040) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 85769960816668) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292645) (lf 8855464095949909688410) (lf 97318390292645) (lf 97318390292645)) (node (lf 131955221430416) (lf 7453115184498247565320) (lf 131955221430416) (lf 131955221430416)) (node (lf 3293455) (lf 891809490222497840) (lf 3293455) (lf 3293455))) (node (node (lf 10671562903) (lf 7527136372163099492404) (lf 10671562903) (lf 10671562903)) (node (lf 417827) (lf 1103472078054785036) (lf 417827) (lf 417827)) (node (lf 53332287234073) (lf 7969885227341442498568) (lf 53332287234073) (lf 53332287234073)) (lf 864774700399067160)) (node (node (lf 4228128799) (lf 918836586618650682) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389089) (lf 1103489671583268896) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805189808295) (lf 828753600833699860) (lf 135805189808295) (lf 135805189808295)) (lf 119855828107354))) (node (node (node (lf 352267) (lf 774704904257503260) (lf 352267) (lf 352267)) (node (lf 8412526040113556504708) (lf 1080990361923141704) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385788735498) (lf 16845832296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1728691) (lf 828753601907441700) (lf 1728691) (lf 1728691))) (node (node (lf 5570224147) (lf 7084387488397454164012) (lf 5570224147) (lf 5570224147)) (node (lf 3154468903) (lf 1035953265735155812) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 7969669054559328321544) (lf 14698569923) (lf 14698569923)) (node (lf 3162407) (lf 999910180299456586) (lf 3162407) (lf 3162407))) (node (node (lf 119307280507029) (lf 1080962874132201524) (lf 119307280507029) (lf 119307280507029)) (node (lf 101716973625493) (lf 137998105378828) (lf 101716973625493) (lf 101716973625493)) (node (lf 1126021967331868874) (lf 7231790286609372577804) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1035913683047514123)) (node (node (lf 53328528793629) (lf 1035930176930496570) (lf 53328528793629) (lf 53328528793629)) (node (lf 5033730115) (lf 138001058660388) (lf 5033730115) (lf 5033730115)) (node (lf 66528037642313) (lf 882786897804951572) (lf 66528037642313) (lf 66528037642313)) (lf 131950456012912))))))
set_option maxRecDepth 524288 in
private def p36481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c050505f80fe017c11c8c6505761c0482ec7550e19416e022807aa0b3017c63250578d2a40e45855055984e2d0c63280df1f21251e4a386232051414e05e808d20a31b5c3a986cea09f03a4255904d80a20292825c0d109b5412606d82d90659411e02280a0a08b1a5431189faa08700c435f807105061b0c00a86b30e4a1132630c4c118c1410625c84bd19491afe37f87070d661afc361872d202d40fe36d80bca07b02f436b86db0d661ae43618729202f405c038503b817a113436d90318ea21ca2817c7070e821cb2632c239050531863498fd8970340c45c08b3101ba40bc5eb4c5583ae08925c0d015089231840f98b81206203546278045183230dc34c86750cda199414e85e318ca2fec2e082ed0b9a31540525039856a27f262ac4ab0942315462d85b10c0a2bfa80dc6970d2a406a819c40108a540c60f98c61202a30642249039206240ca5c0c695170140e634a807f186e0f2418a9037804e0b3a819d02b060e017c34a80bd0db61ae438183cf062a30dc11c9032a06b0c54167502f8d2a40bc1e35031a06e40b67eb8bd698c31124815901518320c1c02f86950d2640045b58fdb00fa30dc8189035205a02f41e780d11fba2ecc0f2859118c140de0ee8fdd176540d611c830700be1b6c35c870320670a0c2e68c64a0631a541e38b6b01b22f5c817c3df189d40b603e81db03da02f406c8bd6a0571a4c25c84bd18b63e5462c50299292189c4a6502783da0f3a812c07f05aa036c004432f865e02f2811c08b06564086368901f8eaa1c5280ec4c101a5406e1fc83c6a0331d443754a3b947e189c51d432f8dbe0cbc38cc6bf0e31405e003844c80130bf4349832b1f9a1c4c004805d00c21acc5d88bc10e163e5415d86051785405618c8feca02707cc1e74bffa0262ffa7e2c1d71f89404e1698c3aa0231d4c373500f80ba00d406e816d1f9301b4601c0bd1f921b0a592cc03164a117c60350078d2a090c1674fef8b92114a5c0c315079d11262248c670d2a3fbc1e3444988922e0434c869506420bb4802c3152009112622481db200e2e041718c4b00fe0b9463382f703f6331c7e181f7179e01740f68bf301c202f436b86b30e260b441958695201b0f441e3500b86320f3a224c449038a3fea7f8cff10dfd3f5e0e98ffa88933f5c224900b16a511268038b8105c6312c7f58319186608e406482e518ce0bdc03f8695078e0f44224500b853a320a804c7530dfd401e0f98b8120020c3c34a8fef0795401616780271f8d400634c869505de0bcc18a9000a0070bcc800c23d059d3ffe3a987249ffb1d5436c4b819702320a7fdc6950d2606fa5c0cfbf17013fe635986c300d93fde34a81ed07be0f2a5c0cb811fd93fd605e86db1fa31ae4375815a9f8f07cc1e44b819f8e3f6c625807f0d2a030c06682f506320c3c6198c6704720b4c16a8c151702013c05081c5078e0f441ef8bf308920a745a94449889205940b9816d17522f3c651c10102c511260708fd100be084437986f70d661ae436b86ff0d8e02f4141807500da1724224803719663d9c6514ff38dda1d2c3824ff18ea61b0a371c7550dc53fbe1ee8c829f8f3f1c7f2c1f31fb93f66250848a9f8f3f7c7f28cc7179e01740f98fd90d260f447f680d105ea0c3c18a8c67189601fc7e38f6317e53fb60f98feb8d2a0f3a7f2cbcf00ba07cc34a8fc31fca02047ef83d1079e1a4c34a81bf1fb2034417a830f18ce3f1c7e68bf301b6074c5c04fe98d7e1c1a7f2c5810d2619dc3368fe49fcf16843044fe599763f8e7ca854c9fc31c1c05e86bf0dbd3f7e34a83c69fbb1a543498fce9fb71a5418a82ca9fb33f447ebcbf319063f5634a8fd387be0f1a7e8c1db0d2a1a4c0ee8bcf1f9f04240e14fcd86563f2e05e87131f931d4c36b4fc78d26038419587130d661b5c05e8fc30b22331a7e2c04d01413f0e34984bb096e3f066598f9519753efe34a80c701920f3a7dec0c11f77030c1e74fb984e63e4a1e4c6950d26070a1e3c3c9019a0f1a123c55d0bfe1a2a122c245048e1a027dbc22306920fe27dac65f0ae53ece2fb868a9f6303cc1154faf848200b27d6c4e70ae53eae10683d69f531a142788569027614727d3c20907ad3e961cc834f8d0a0d8c0a0838286770d3c19d80d29f47092c7d0c31705913e7e33a86670d41138e18982c889b3136406284e29f3b1a0c28d4f9b87720e327ccc01b005210ea7cbc31505913e56264840b091d3e4e343839507013e461968f8f8dfe1d4c3894f8d818a033c1134f8b80d21a2422c4f8980c603ac0c6807a9f0f1cac7c2c74b0dd93e0e1b183809f0307bc2c84f7f819600b2120c23f04821a022a2c6890a8a01a426484589efb132c2474f7b833615aa7bcc4d301a53dde337867b0a8d3dd607581eb0302089a7b9c0eb00c6066403d4f71831e15aa117c0bf018e08aa114c22f018208a27b7c4c509c13db6066822a8a97152c33885449ed71a1c13985c69ed3151c2a286891ecd121e20284869ecf130c034840308b13d9626184e09ec707bc7b0c4c50b213d7e03184c308b13d7603180ef00f5121e24e84c1090d3d6e27d84fd0cfe19a41c08f5984fa09a40164f578ac21a3a7aac4750ae13d4e18b82ca9ea3186c3504f4f88ea15da7a6c5dd1e853d2e08781bc9e9313d427b802c9e8f0d747a2c3b307453d0e12183130515) (ReplayFast.packedGroup 6 0x17043d182930cda24345198341066628fc2f6879f14711e8e19e834b129a25042fc894e8f430fd41de8c6a87eb1a544818341067a0ccc4e583f520e61a5450086650cea19b434c8293053217044fa83b9192217b44fd879f8bc6179c268863c87eb1a540f983ca857f3fb415f90450d2a1e7c83c86950f421a4c4f5869707ea0cdc1a481e901a627c42c184c518f51e7e19086650cea1a6434a82990b8227d436389cb072a0d2c501895918262802363c3b907a90afe82286951fda0afc62886c70772272a363c2d120d630dc7ee8bb318a241f434b83f703d2419c1c5828f18310afe83e8695057e272c1cd8a03105a3d5c4f842bfa0fa0ee4192832305a241ac7ee86950f461e7c5dc8c3d20e20b4c16a8c1f18022dc411c829d20ae0afc59c8b990e1e416c0b487510d8e01b283ec6970d2a0fcc83cc9cb20e70ee46355071851e0a4c60082d318a141ae34a906aa0df08f4166506b859a0b2c01380cd079141a608181c29827095c2fc8c12a0cf0ab41f48fd714762dac16b8bfaa0cb07a47eb50638bde1a321d2c35d07493f760f88fdca0af1a4c34a9056a0b71a4c34a803100662dc45cc9057820607540e04fed9fda415618e830f001141161ae83bd07493f160728fc4a0870d5c1d2502989ce1982813c6750cda179c31f5025898e034a806c2f705f2305a800c32105513f9681383f898ab017480082f71f9631546558b4b1fca3312800c05d165a31246208fe582da119403a4c55897612dc59f8c5519491ace25d84b70d653f7e07190469fb7040c7e34b899712059c5d64cb996ce0c747f64c6180ca07dc0b14b67864200225b0c7530e1528ee51d8b6116cd31563498f9516ea2f040188c2f82da01b2612c69318863e546204b818d26122c5ba849100620232381c7510e052dfe06f80db162928ee16c82d517ed251e37b87f58ea21b1a37fc05f20e51ae60b682108d67309c7ca8c2480131a541e386b3202a28ec613844917023f943fa86ff182e01fc3498f95184a12f433686750bd641ac5d786b90d321a5c34a83d107be2f4c0ee80090cb230bc15a86430b9627f23fac6931f2a309425e8baf0d2a406c1e381ed20e20f44068831520ca305c81290688d671a4c359901b20e203445bf86b3147631d2359c05f0d7228ec7f2844917020bf480a86990d2e19d433690630d660a7432c85e30fea2f0c5a18cb90c861734438816d17ce3fdc18a8c4320ae41523fac29d0d263e5483387f5128e31848004c3f86ae0dca3fac6931f2a419c37f8fdf05fa1fd43219045056a31223fad06300be1fd443890570c522cb46208bb11892420c0b4846517aa2e3c82181ed1fee0f7c5b380c318a91ace35c8a3b1702405422486990d2e19d433686590bc61acc6048c130dfe190c2e682ed17ee415c4a346b38cea199434c85c1054a418c82d86b30dfe0bb461f86430c4231241698946987f40a416982d918822d9c62485d101c6011458080a50b62129461f46ff8d2a1a4c80646b38466017c17e869920de32e47ed8283128e190c37f82ed0d660c543899071065a03845f3505b80c61a4c7ca8cb91fb6190c814900101c6416a7edc2d105a63f6c621507781e608b27efc0df01b6318458a46b98d2a1ae41e34c65819e123a35cc6b914763f947ef8c64a01b0c54167802b091e401606783ce9fbf1a4c7ef80d116fd3f7e3498f950d2a19dc3368fd5879e3f4e0fd854c98cb1a548028c428d7328ec35c8c750d72406c83880d10d262dfe24780291f8d1ae603f8a3b1fca2e0480a84490d321a5c34986750cda0f7c32c85e316fe41e483b8c6503ba32e407086b91f2a12f46574b758d263e5424584a116e92dfe3498c27185e3e543218c250b962c2a5b7c0e101be2c8251dcb81202a11247e98b6f1faa181451d80e11fbe0f7c6324a3b88923f54302907d16de3f4c25c808117020bf480a86b903b6077480682d518ca0f7c34c86970cea19b432c85e314760c9c58585cd1fae2dfa51dca390c4a28ea806c2390d2a0aec38586b30e26403419550638d2a0e6c1e34c658d321a5c33a866d0cb2178c83b8bf08d73017c17e8695017a1b5c36d86b30d721c4c381906318c93f5683e8b6f1fa6017c22484b901022e0417e907f1fb642047ea8bd503ba02f436d86b90e06420c596829d18922fdc2e682330505420e02f81dd017a1b6c35c87030dae1acc361816d00da001462485cd05053f567ea8b6ea1033f6c06a80e101be036c5ea8b2d16ce018c0cb905aa0ff41f45b78fd300be112425c808117020bf434c82d1200241fc176829d18922cb432180df1f96076c0ee8fd717a941fe34a9004a0fb3f4c2248fe51702405434a907d200a2ec283ec60520f141ee386901fa03e0cb283cc6990d2e19d433686590bc62f3483bc6430b9a2c2a5b7cfe5176e406c83880d103da2dbc0f286930b2231ea5b7cfe5203641c418a8695078e0f440f6844909722e0461d90251fae2dba83acf730a8d2d861698b609f13011c7c44fd3a02a3f4c60e5073806601b2832c69303ca16446154fd3a02a1a548328fd317a54196224901517023f945d7805d0972020417e869501c2077405e86d70d661c4c617864320c941c634a9026a0df309c2e88ca4a0db1d543684fcb9f960cb2835c0db20d331845b150678ba217346575065a01a0cc2831c3c707a21894198506181d2)) (q (ReplayFast.packedGroup 6 0x2c448182b10f3607a45e9816d03e6307c83281db00b601fc1808fc8920700c40198b6320ae2e2a359c05b006e11ac03742b18d261aca059c79b03d2033c06686930d2a272c15880b3096e12fc25d8fc3184a18fc31e85dd194a32bc5f1848b091e2dd40b6849d0ca600a40188c9718b2070423582d5038a401a158c79b03d207cc02d89030e4a1d4c36182b1006a25645b88bdc92b30ac401a89030e4a1d4c36189cb0f3607a402d895917aa2dc606e8c2e96b70c24625495992061ca43a886db03d2076c02d806b00fe0c045de80bd01ba2dbc1498bd68563240c39487510db607a40f981db00b60ac41478b7118022f4403f830117710ac648187290ea21b6c4e581e903e6076c61d82b100fe2ef460042b183e61e6c4e58c3b12061cac3a586ed0e521d4436d87250ea61b0c36782bf03d207d47ee81db019e0334063806b04760a2c146895918ea02043028b5b0c7a17743208bbd17ba2e0462880dd056231525dec05b06022f6c5dcc0dd01792c961e9833092b307d47ee86930cda19dc7f14903819e0334063805b0d26240c4ac8b2504760a3c1458c750b923e542478c7f18e20fec232844c964b033c02d806b0d2630247ca848f180e0fec2028b2508952dc64e58c3b051e2fda4acc05b03e6240c5dc89cb019e1a4c5b88c43184a123c4ac8c489773033c06680c70d2632247ca848f190e00ac1fd8fef05152dc603f89030f3607a40ed80cf00b61a4c180900f17ce3e542478bf117c625661fd84650895240e4e5879b057e07a40f981db0102240c3028c3d17aa0c2461d828f201e2fda481c05b120625642e4903316b61774603828f18e12d6e60a828f1905256606780cd018e0a2c31f823b1829240e04089cb0f3607a40f981db019e03344ac863f0102272c02d85c9206617746438be3120631024accc9317e6312c481c301201d1e6e05882bf03d207d40f98fdd03b6016c5d78bab17722f244e580dd16e22ec403f8301017a1b5c36d87530ea21b0c3948903178618143cd8bce9207033c06680c700b61a4c7ca848f178200ac1fd840505162ef42e4845f08991e6e06780cd00b618fc2ee85c917822f342329016816302c40f481f31fba016c34b869517562ee406e830512b20fdc84083d312060ef43cd49039fba07a45d581f317720f4c0fa8bc916e2076c06680bd0dae1d4c38983310c82240a4accfdd03ea2f245b881f317720c140f48bab01ba0afc0ed80cf019a016c3498695210602f436b87530d9e42145ad8031210e25645c1810303820714046808b09220b44245906b17862ec4302879f179d421e7ee908516b600c40fa8bc916e207cc5dc830503d22eac06e81db00b603348418fc89ff33fe436b50859fba07d45e48b7103e62ee418281e9175603740ed805b019a420c05e86d70ea61b0c82b8b83006605cc036508380fe01f45d8907116b52dc634984b709762f0c7ca8bc0816307a40f980cd00b61a4c34a838b20b62f7406e816d00da1b0c36287530eaa1b5c37386d1170202c417c82ff18a230f48359071059e0b445b88027011607140e04b8183e607a45ee816d03b6016c5c08b9901f2056a5c0c1f303d22f7406e81f5191a076c067805b0d261a5482b810316e2070403e81c5017a12dc25d8b8119114206628838b176541fe34a830f20253ff600b80bd1ffa1ad2388c7410e2141f606884e08e431d443905079847a0bba839c10118c11cbe38d872ea0e31a5417082caa0a3414405e50678db202f2832c0dd01ae2f4c8328b6292b305a44ac501f928e0842803c05b01ae022c0378cc58fea1b4a15cc07f0571304e31986750cda280251fc3c90206076251cc1e903b1280626185e093f70ed41ea49cb8d2a25324acc173175525361218313059d25063a086bc92073f7406781f50c7a2f243518bce8f4315340c285428f3f194c31e470d89ce156c28646df8dbe02f2385cfdd17710fd61ab8374857f1a4c34a82bf07ea3fb47ee879f18a22ee402e870b17ba03840ee870d019a033c0fa8c8d120630f416790070056307c24782f91912020425b8fcb0c8218f43d08c929207038403f82f71206324c31e863f0c8217247e5905f0976307c2ee8c86920712fc481470d9fba1e7c5dc870b17ba077402e8c510d261a540e181bf004e0084014810303b2253461e870d1282324c48184b30972123c644490385ee01fc0708902928319b433b894109a613442a6494181d2034a386cc51187a0bdc03f80e10d2603442478c8912820c6c60f905f0472172415d86370e1a190480f494198a230f417b807f01c22504649494d9fba2ee40ee80e100ba1a4c34a906b059e027c06882f5062e122c6498c890102250625c89039f961e863218c908e171e7c7ee8bb900ba3144349869503d2070c0df8fd7004e00a408181c516e22e6403e80db0072022c36886cf0eaa1d4c36c870b0f420b3c06882f5062e123c6498c89097202f47b181e519191e865b8807d18a230f417b82bb047208d460f8c01051e31aa3cfc6930cea19b434b86990d2a0ee43d0879f07e60fdc0f481c31fae009c17782f3059e0a3c13780d1062e178c2c883bd0d261a544f58a0313e227d44fd85830bde3312416c357074d1e7e34a879e8f471a5448183b512191e8634a83bd12051e7e1de89ca87eb0afc7f683f5077a1e841908c9107aa19d433282990d32) (q (ReplayFast.packedGroup 6 0x7940ee8caf19191b6e25984b512b2321a158c0b30e160ac40f281dd19763232158cc3b01661c2c34986950162070c0818b9902d22f5437f86c30ea61b9c07b805b02b502ce05986931f2a02c433686950cee3f740e18029091e132c2a640b3857e0ac437689cb1fba421c15886ed13961a4c34a80b10386040c61d8bd51fba0afc5ad86db00b620d46078bc3173e310c019816900fe02cc31480bc906b0ac437689cb0d261a5405881c3020630ec5ea8fdd057e2e0c5ad805b00d61a5c0408bc9120602f45f184b7097211e45d48cc702d23d8c29583f717e606841e9883492070afc4e58bc900b61b5c3a986c3120618148418b8e92071b5c3a986c300b6420c5d446ed8d263f743768fdd211a0ac45e68c3b057e240c5c58ff9096e12e423c902a971741ac5ea8fdd1716020402d82d11fc12e2e5d9838b1831240e7ee8ca518651b6e1588c3b057e240c4e58fdd17aa421c5ad86da8dd70f4c10846db8d261a5405881c3020603dc7ee844517c60afc02d8b8b010202f436d87510dd62f245e78605180e2ea25e7c05b180e2e3a5e4d085179d2e2e02d8c4317862e7c03f81691fe92e0e62d8c370c0a319a481c2b10d261a5405881c3004e3f745f8869501a24242158c0b10d261a5426382b100ce0c6c7fd81c301a6040c62442b18d263f7415886ed83c6077c8208f6317550ac661d84c71fba02c47fd8bd50d261a540e18021020632d418b80f718f6016c1588b83182e2ebc5c58c2700fe05a40ad86ed0e961b7448180bc9707131c34980b117063f7434a81c3004200a45e4845920592f26263869301620ac461d8fdd1ff62f5434a81c30042040c65a831718f631c403f8239184a422c481cc3b057e1a4c34b847920790ac661d84c71fba02c47fd8bd50d261a540e18021020632d418b8c7b00b62f2460b8903175e2e2c615807f02d20ac47e44bc99876131c5c18fdd01623fec5ea86930d2a070c0108103196a0c5c0148c7b18e240b422c908b047201fc61284b707162f2265ac0b1196940b61c58bc08adf15bc3304b83898e02c434986951ff6070c010810317060c6c65ac0d3189303cc620c0e903b12e0e2638fdd188230ec5ea8cb5062e2e0c8464c4181621a4c2c8904097ab02c406e80df205a31225c1c401096a020463d86930d2a02c40e1810301ee3f7402d80bd0dae1b6436d87530eaa1d4436186b50dd62f545c18baf180e2e2a5c1c6930d2a02c40e1810301ee3f7402d8239002e00cc1c58b8297ab1a4c34a80b10386040c7ee8b8f1762310460b47258e4a2f5461b4c4182d21bfa61dc2bf01621a4c34a879f187611240e1802918821814659cc591911310661d9037061630f261dc0b1187632cc1868c40996730ec05886930d2a32cc2478029038532ce3cf8c3b057e02c47ee8c410616423a652cfdd057e18148444bf18b222fc2620c6930d2a41c261dc2bf0162034484989cb188230ec6594c4181a2032c3cf86930d2a02c40e18027051619d433684450bc130ee62086051876130c652509381a202c461d879f01a202c434986951fba070c0139091859e0afc847d08918661814846cc2721170e2c5e14c33979e0e2c619508998e2305a843c1e3179e2f0c842c60517612fc67ee8bf0a0e33fec0e18021020641c40695083806605a4036507181ce03c40ec50659ffe1b0a3cfc4c70f3d40de05886930d2a30f481b81c2a083078c0f38fdd1791327618e84c7193940f67b183f7138b0ee44e2502b8d261a5c2248cc71ec60fdc5f9901787a627127fcd02b18cd3fbe07480a69fc703a40504fe187723f32659c4c7098632ca620c4c318813f4607a8fc09f871c9c399c7550e653f0618580d29f7f016c05e86d70ea61b0c038800517790d1e1a380d29f1f01440514729817a1b5c36d87530ea21b0c394806f000e112a65dc693195d32d62229026995f3d8c5ee4cab8d26123a64ecfbf01a5325e033830d01a5324e265859092b30c6c4ac4c2580b63092641c0f501a531ee17d8305183131c61c58bb08f3f0c443cf4c3b8d26130407a8c3b091d11262248c9298b313042474c558062023a625c7f50e1d2f9e06f84b517cd312606f80d716d5311e06f84bb0b9e2f9a61dc02501a530be26b80d2984b17245de4c15862e0b3a607c6931f81302605e86d70ea61b0c0384c0782d2056a5fbc05b02da056a5adc30116b52fc62228bed8cda19dc2a64be788ca016c81e4be3a08232cc25a8cba97af1b5c05e4bd58e4a0bec61e4bd18d2612dc25d8c891f2a321a5e6cbcd060e0c2460f4bcd98660c146494bbd9fc20a0a5dcc2d105952e0617c80cf019a18fc31e85c90c820a0c7c78330938b1a4c34a83bd13892d8e02d8b6296eb1fd438b4b71838a08447e886f680eb016c03a4b63806a01b23cdc05b1f911c9618082f718a102ce02d8ff881631e6c05881e903ea07cc0ed80cf019a031c02d8693016630ac6468bed139603740b68c4718f601fc180828f181e00d4807806d0d861d4c3928b63196a3e542478cab00560fec202828b193a172422f844e96c7033c06684b5097232ac66389598bba18fa059c79b016207a40f981db019e033402d86930d2a02cc8328c1f17a605b4158890312b2305c83582cf05a2009c01581c1091e0714613808116e21d54368808b16c641c460c83d305f63f325b8c6d90dea02f41db821092b3) (ReplayFast.packedGroup 6 0x23483686f498872eac21f4c3d85f21734321863098770c747bc4c378dca1b4a619c15b1f0a1aea615c4c309b5309e1ab83a2983f1b0c36b42e985d21a8260bc02b0879301e17c85cd0c863e445e74c018262098c0164bff8a1204925fdc39b07992fde120827e97e71a1c1ce4bf1987e048a5f3c049171512b625680a497bb04040b14bd7863a1b6a5e9c2f720f60aea5e8cf8502b52f261cf83d107892f0e3fa806c9783100c21e4bbd880610fa5dbc06d17671b0c808874c9763312c0364bada032056a5d5c409080e1a025d4c31d07992e66361901102b51bf612d86fd0e1d2e3e07984da971309fc5c1c5a700592e06273841d0a152dfe817844c96e301f481146ed80fa1bb25b5c05f17792d4e02f8b80969f011c5c54b4b81022f9a5a3c2f9188d1afe03086be9687077480745458a8a151a592c2fb16491d560f68c9c8ea712dc819475180fa401a3a7c06917051d360ee8bf68e9701f462a474985fe417a038c05b00e101b602d806c80e7016c039406f80b601ba047c07d011d024603e8090857701fc15d444f80c2113a226c0610899022e03e808a88fb020423e444b80c2112a229c06108a51146030845082b701740ad447b810211ea046c07d011911fe040847e857b01fc15e46b78ea21ada3a2c7510e891cf63a8873c8dfb1d4437e46e58ea21b92398c75317ad1ac63a986b08e371d4c39844ef8e3613ba3a3c71b0e9d1d0638d87488e471c6c391473f8e821d3239cc7410e8d1c7e3a5873e8df31d2c37c46b58eaa1ad237dc7550e3d1b063aa86fa89df1ce427740178d82005a35ec6bd002d1aee35d80168d6f1adc00b46b58d6a005a358c6b1002d1b6606e805b0db12cfe0778f64967303cc7b745c18d0617021c2c68707090e1e3438386966b019c7a6428b80ce0a2a28ec6850a3915fe349857e88b301a422c416380ca058a2dfc6830b7d171e34185c68b871a0c2e145c58d061712291c6850a45147e342851e8a371a1428d45218d0a14821c1c68707050e26343838887031a1c1c043af8d2a0eba1d0c47107412cc63438f82965b012c7b94b2980ce3d0a590c0b116a52c760588b4a963302c45a34b1581622d0a51dc0b1167d27160588b30928302c4596490b81622ca247fc0b116411ece0588b1c8f4702c458c473781622ce2392c0b1169d1c2e18e90248dff05dc10946e780ca07ac0c181628db3407c036417983d601940bc8ca28daf037c37f46d180ca07ac0c081628c0f186c176447985f603841e9832a80f7011403180e300f511de0f78226889303cc27043a1a0fe02f215fc71b0e6d02f605e8c75057e02f463542bf8cda3f7437382bf0da21a4c34a81e90386006c33b8c16857f02f463586e7017a20d404082bf0d2e0fcc4e284790742272c148872508921c946278bdb03c6017407083d317fe3f32224c0811fba2eac5d986d907a6181a1d0cfdd176e02f63738fdd016202f45a18c8917860a5c1c58c26850701f406d82d90076022a05ec6930d2a0e840318297053a02f40f480eb032e070c00d807a817b3f745d783a1010202f43858c1f17ba31446488c0103ba0be4070823305060f2406680cf03ea32345e88bbd0b92173431f8448850708cc17c8081057e00a407b8103173200fc36b8bbd050611dc38346d78b92173c7af8c86817b1a5c1fb8fdd175e0e8404082bf18f6271423c84750db21ecc06680c111fe078c63d8fdd175e242c82b8ba901c20f4c05e8fcd0dae0b443a9906b208e1bcc0e287a29217301c5e6890b07a628ec7e6490b96d62fec61b82d700761bb23d9cfdd175e31ec36c87b311ff0e2c5e94707802e250438347b38d261a540e181031ff607140f18c7b1fba2ebc5d480e107a602f47e686d705a21d4c83586f30f4708440b38b8905a62e3a36ccfdd17562ecc5d681df01c20f4c7e682d105a641ac5d843a181020afc7ee80b10d2e2ce45988b1d0da20bec02e81e307ee2dbc59083a107a641ac1688bf11f991b4604081e91ff607440e28fd71fba02c43498b31163a2dfc58a8b1905f601740f180390f46022c36887550db202f425b8f6316951e8e05882d105aa41ac5964607939601843d98bc117e62f221d0c0811fba02c45988b6f163a2c8402e81e307a60e8458c80f902ce181c0fa8b4b096e3fd2303c0b11fba2c7402e8b711ff50e860588b2d16621a4c34c869520ae040c58a82ef07920b543d1890b03ea23fc30383a116951b9e05886e705260a5459a4c1983ea240a60bcf6320e92ede60b8bb6906b02c459a46e781621b9c34a883501da3064835830b059e0d0401383c9184b033c2704c19906a0a7c3cf8c751fba0afc5e48c17871630725d7c05d00be2eba41ac2bf01621a545a1879f16a61814596830b059e009c1e481f51069303e0f580d2980f038406c8b6a97e713444ac4bf188f2405a5f1c04b1eb92f5618b863e979f017c1414bcd8d321a5480182ca9753420460c4b9f81d62e2e031807a8dbb1b7405e4b8381ea2d6e26180d2920703d444dc4c501a520d63518b4a8ddb414404746e78dce2ce22b7c3b911350e861d0856e8dcf0a7c63546db89a2034a158c33701a502ce19c80d2816302cc82a869501620f3c059c0b10d261a5405981c3005232cc059870b0d261a5405881c302062e640b48c3b17aa416c15f80810562307c4e58c3d0e4a181422486db0f36)))) (q (q (ReplayFast.packedGroup 6 0x3af416a8ed0986f071c61b51c780d2019470a81691ba5471601980f9176d426e278909aa3871a248c751c18af616428dfc233231546f601280190c26184421e51bb832a14642b551b9833608b28dbcfc308f546d61da86a8a367100423d51b189ce142a3f8c0cb018e018c349859116391e1e3c3879704ae1fc28d7c2570b7130de0468c3702493fe600a80051ff146b630885bea33b0194031919ca3571b0c7ff844aa35318643504f8387fa3e0a8d3cb750659468606580c700d201948d08590a34b01a403284f10a91468e31286a4a34313e42a44cf99a8a05bc67c519d9b8e4674673806500c6467e0b38cf8a33b01946e380631a15371e8ce816d02e6371a8cecdd102d2384a8cdc6a12333032c05f84e1232f184c26d519587721aa28c9c3210549370e034806700ca05b40b98dc31b92173c6e650a5a14a0e028c8c6190b8d463e03480670b4a179a8c6c44b000e01ba8c5c2f916d51afe35f8bcea31319ec33f824ca30f0ff422d844aa30b08cc8c1c307179d460628d8150a2ff3dfc22c517d89a211628bdc0c5018618fa39ac47d0c621cfc39a517989f6104c3405177890616328bac1fd07ad41a683481d8a2e713342098488a2e31a54350516f884245b62d085b2a2d713e42bf90b50a9945a620f85fd0b65459e0f690dca2cb15c432d86088a0f196c28385b6a2c716942df51618be2457e2cf85b2a15317042df8057215145761b38135070d15c62c18570a2b718842d18608a2b3186c04f82eea2af0ee41eb515580a202a28a9cd231d2a117c74b51519d163a643028ea0a29f04441bb514d84d60baa8a5c26b071132966528070a2933b0c6d982d51da9451e2d18660a28b0d748a1c3bd2231369616c8da4a283108c285513f8c221a8289ec11b06e944ee08f8374a2730d5489bc11706e944d61aa8374a26716842da51318aaa43ba897c4e70aaa046c286512d80623fee25a8ffaa25716943405129856a182a893c35d2231449614d83f8a2471a1c35051218b0615ca88fc03100de33143a5511d8bf21a2a88dc6270d4d446615a83a284930924125868088ff12d420084531f8611fa26fc0f509bd445e02f82330d61445625c84010ba2114a889c5d108a1444604084b70e61443e18281e7207d443606d80e119a1442e1cb9109827a0e22883c0e705c20292882c1f3075606ea881c0f121b50b7e18582df220308f416350ff9b6600e46fb50fd8bfa1a3287dc5fd0bf229fa87cc5f30bee17bc53c50f78c4a2a1a87ac5570d1d439e03290e6a04713c481150f38ac61a3a878c5a10b6d43be273850ca1db0c9c1ea50eb9ef2112a874cd8502e235ba15fc2bf002d439e034854aa1cb3fc422850e380a60542870c5dd051538961498e24a1bf33140454c6781ae00c47d884db038a319a5ffc04117fd437618a80d2a1b707b40694ff580ba3fd286cc2d504720ae286bc23505ae0ae286ac2f7046a0b4c15d50d3897a172c22650d1a0420cb285ac4c921690f2e0f983ab0795433e044849aa19b182c865c3b1055a0eba864c2e7218f039c05250c5856a188c76545898b1218a435250c3813e0762860c59f0b6942fe09c8382a17b09ac1c050bb82820e5c1c14155820606ea0a7c1550036053a85cc6230d4d42de33d85be8ff313cc28d476d8eda1fe285ac40b08b142ce34986a0a163154428850af84ae0b72221c65d0b6d10e621c801f0885192e2fd864aa15b03a405250ab80a21294854c4050875429e1aa8372a14b19f42e250a38b06165a850c4f30a39427e2798520a13b09e41c3507b813e41ea84dc4310a4142662ae868ea12f1ab41a58658a12b09cc1c450938ab61a3a3e4c35507720e3a3b6c7c90eda1a3a3eac67b0b8216fc02b840708751db63b6854f0aae1f54848c4f10a39423e2c086a88fcf10c42e2476d8eda1f9a846c5f90d19422e311860c8edb1db43ea877f8aa61a3a3b6c11100fa1db40e6877e8edb04ec7ab876ca11316a40165087810215d62c18574a10b1ab41a583f887970c541e550838d5a1a82840c20d0b3541fe0a28520970716a45c1507b83b207f42cd507589e615fa1a3c335068d41c633186a0a0bf153c347505b828e0e1a82bc13b0a39415608f81cca0a31a143505047847a0b22820c08100fa125a81ec395166140de19e83f2a06701f4816c209039540ae2d0860ea047051c28e501f89ce15da809c3150756404a80bc05f0e5a40c47f4903f001a2f3a807c08109721cc2803d06d0e4d3fee20084651ff311347f8d06500e13f860f780f311353f5e80886ce9f8b071c0454f91806e037c23580709f0700dc22f844d1ef341940374f5d808a028a2c6c58d1e9b13e42bf4f4b83e204240dd4f438c3612c22bcc5791e95331e06280c30c7932ee086836303752e263408241171132d61e981df0db12f4e169823517a5312e62581d7045132ce2e985d90d01312e1f48fc503ae013417382e518961a141f74caf881e10343404ca59fe22f3a651cbab08750fbe1f786a0993b130c22c4c9189e2146a256c2e70959323603281f701a53226662808c990f014c080837f02fa052a63dc1f902c531d61ee83c4981f01946074c7182f62e2a633c4910119316e32b86550d41315606b803100d931461e180d2989f0c3c0fd8902987707ec61d4c4b829a0554082838098930ff4225470b83ee01943854c478426) (ReplayFast.packedGroup 6 0x4664270806700ca018c1fe845d19e234040ca91db03ca345c69791d700d2019c03185e51ab6016418385d10fca1dac3ac84532062082c81f4beda3da15aa3f8c7570eca01a40318d411a851e8e16a82d71a760a6468f476980d2019c34485e68ecf1604034806517d91d7e031802100321a1c3428b17032a05423adccfb08ba34023abd1990ed211ac3ab80b123ca032c05f806909c21d6c3d18cad23b639ea3add1990ed211ac3ab876523ca01a48e780691c0e032c05f84e1016201a40328e4502da06543b387f10ad6420c3af82090eb6051c1ce47a38eca1e8a6b5c6c300d91dbe16c808e8ed301a43b287571dde47946fd80651c7a325405880cb017e13848cc876902da476c73b476980d23c940ca87730bee17fc2fe876b0ede1da4676c61122c51d5e3ab816508ca117c058876523ca01943d18dff19da05b471f4ced8fe2032c05f84e12332476c73c47a380d2473a3abc76500d2473c8f2876508be11943ab81951bfd1d5e2f4876508be11943d181e50976338c3ab806900ce016475591d51db6194c2f28d6b1e5d338e06587b7817e13823d1c0651c7d1d968f591f523ca1edc2f4876523ea479467184650f450fae1f586a08f47338c03187a3092212ec6b280cb017e019c0328de31b9a383424e84ab09c207947058d890102100401880d719da114c88a8e0f0ca637c417c8dc323b6375a676c0d70102019c6f180c900b2008c393903120da40fc3a582ff05a20b246f54ce380c61e8c24884bb1aca032c06380bf00ce01640108ce31c1a127425584e119da100467885cf0ea61c9c399847b0ada06f48ed81d88f6f17a42c080250042006428c87b7032a10fc0a8837f1c0737842e04ded856a3d1a6f0c06900ca19ec337854c9ba718946e4c3b90d4d1d96706806923ea35948f285e90b02032c05f806509c2136c24e91bb1b92380c0f284b71bc2144c2bf856900d201946e4806319d628ec8ed8dd302da1d942c187669bc3018c0348a3b019602fc26d91bb0956360403e8e0d1aca1a8403480651b92019c6f0806319d6032c05f84e100b2195c2b58ded02ca47528facd65019602fc0338063106a47ce8e484e0a3e319cc2a651e58bd2477e2c090e6a3ab037c17c91d18e623fd4361800300d93fde23084671aa53cd606580c9004a32ac7fb80bc9e433cd4790846d1e493cd62348f349e57117c23284631e55472e11c8b6aa37b095c1bc51b79aca326282cc5cd23093ce617f90589c1b032c05f84a9237a13726b5c5d10ed535a66b0845b1ab1355e6ab8d5e9acb009400c86850d0610fa3dbc5190f6d1fc601080190d0e1a140a843a187422c523dbc025003210fc30b843a8bd31edc3f58d650a9e17a47d987e48bd335943f887b71c1a17a406580bf00d2019c03185e51ad235040ca856b23ca13826a0cd4708ba35026b4c7eb00c646ec8ea8d468bd301a401280190bd2473c28c91c3087d35966b287b70fd63ce43f285f723e135963f887b70fd6018c3e98557239635946abcd5708ba35aa6b2c7b70fd61f4c2ab8063239635a43f88025003210ec2488063093a359403380631a5a35ac8db85cf0fc9472e3db87eb0fa6155c3f88f3388ca1a423f8c7b70fd6383403480631e661fc43e985572396357c7908f3588d63cd28e5c56b032a472a3f8cf330f6e1fac706806923e647d43f885f7239e17a43f247f1a3ea38348f986850f6e15a48e880cb017e13843b387f100d20194722816d23be39ea8fac7b70fd601a403191d51ac147ce6488f338f6e1fac70691f30fa6155c79991bb23953cce3f580691e6a3ccc2fb87e4a3e71edc3f591eb08621f8c2fe91f18f6e1a343f551eb819602fc26d4e0d9c1a1edc8f551ed89e214828f5c0691c0e1fac8eac5f723d5383603187a30f6e032c05f806723da117c23291d51bfe378c70684e109b64664248849d1c1646dc3f285d123ae383a8f7cbb316c547b6031806719c61edc3f58cf10b9e47ae2fe87e523861f8a3dbc7b70b2947a639590311f0a40fc005815a8f6308343d847b78196031c03480650a9e15742a887d90a961644850806500c616542a7855d0aa2157c2cc87d90ee607f409d81a707361eda8f3c61f00d2019c2e585e50ed6083484b87b0a3cb1fc48cc91e09ab735b422e8d5aa3c31a148eb51d98d1e1dca8d0c5a50b811fbe2fb85fd0fdd463e33d866f0a911ede3c182090f6d3cf680786c29e731a248d24f23819602fc22f84631e563cf426d8491093a46dc79c45e98bd21fc406580bf00ca153c8dd81950ad61a148c7845f23b213848cc91db1e4639e28c7c56b0d0a01a43f880cb017e019472284e12332476c73d8f2382da1a343b945e980ce01a42f2806508da11ac23291e11e6646ec0ca8f231c7a14b40b6918f0bd13cce0348f330d1246828f0c7f1019602fc03491e1194e13848cc91d6a3c7420c11651e18fe2032c05f80692376325473b84e123bf46648ed51dd8d5a45c28edd0832371476672491bb1c7d370e02c8dc303ba3f228dbc401096a032c06385c90b2215b48db8452a3af193c35045e98ee617f43b445e58bd219bc2f251b9818e02fc8dc51d5804a00643428683087e2e6a8e9c0311f913be62318ef8a3a301a42b58519239f473c235845f1df1473e77784651de547360078452a3971fc406580bf09c201a40338c6f00c6472662d82a89d7b)) (q (ReplayFast.packedGroup 6 0x3e436b8465033605946ce84470532394236bc7650162023c0cd822f04161b5c06b80df1b2d1b5e0cd8165019602fc5db86d719fb19042704bb788ca398236bc4650dae0be43658719065a3674168838b08ca008c16a8e751f2e396a3b2c20b02ca1d92223c23300fa035c5b186c32022402488b815b088e02dc5e7476581f22eda058d1df045e33f43b2846308be46dc23280b1019602fc033919909c21a847598f230c9e1fdc2e88f3e99fb08bc3b284631e651d9e03280690a96032c06390a10b211d961058cfd022242443b387649a3f03847fa4cfd80c62d1458c80cb017e138467e86ad233533f603180671a5a0324063838b079a353a047c20b0222023c8ce816500c620d40328d1f176a33f268fc063011e082c0b4883502ca04448ce8b3319fb032c06380bf2332478c270408f80c6023c0338b33106a032c05f91f299f707743d88ceb975a1b4a633c0cb017e2f0a047c22f019602fc0348465011e035c8e78db3178712ac26d408f841600cc036822f08ca082c01980cb019202fc034806700ca016401186c520da473c74f8e3901f2136c248849d09563c046d98401011e1fc416882c91d8528ee7848eff0c0a3b023d1c1dd0dc303e40ad441983ca056a117c0690dc21e8c8e786e10416019403487a31c6a05a463784190066032c06380bf0042383426d84e1092212ac6d780d700da1b14836808d038a08bc356917103751e8e370806919d61e8c51d8edd08da3b7a51dc7a30832082c3708a3b00d2032c05f8bc309b528ee51d81690196031c05f806900ce33f467d846d1d5e1b5c362906d07163c541ef8c6699f705a406580c7017e01a40338ead19f61b5c1ef86c520da319a688c49d090e428421d4cfd9b7a11b46dd4a3b80d20194721846d1c891e8e51d8d65083201a403187a2977f0b640454a3b88321b84034806314762efc3b58f2099f701a403380651c863ab41c58f1299d72efc03480631476337606580bf18b613825e1c4ab1e412efe0348d6519b92ec62358c9488331b841058069177e399c6758e5f083247ac0348cfb1cf5106603480651c2a03e40338e550222471c0198059004a00646cd807d01ae2ec45e186d3011a124414c8e4f16c608cc36286b50dc610640928e770a0610ea5e1c0691b36035c08891c717852ec60348d9b00ca38540338e550222471c01981c517620e2c7374bb18042031c0dd839f00d2441472c8bb105ae0a647274bb180ce01a472a823905fe035c5d882b899d7082c0348065177e38540338e5502221b848e380c700421b5c17c86c316c20e2c7378ceb038a33f46cd9105037639641cf90d899fb082c3708bbf00d233ac0e280651c2a04448e380671caa1b5c1c586cb0e320be406f80bf0032028416883d7065533ee23584ab1ced33ae03480651c2a03e408891c700ce395436b86c50dc641b406f8033024a140c6758e7708d639ea675c069004a006421d8491095602346cd4ce98a06049260fc0f902e62ede06e8033176d2ece07c8bb2977f2efc0ee86e104160194034817301ba00cc06580bf09b61244722846b1c7a01b425586c51b2641b43d84bbf8dc2082c0b980dd0066032c05f84db233213842488ce9183e2efc6754bc380662f0a675c49102e60374019806900c628ec02c86a118b6193c675846b00da1b0c362906d0f6236a46df8db705f212748078db899d705cc0198dbd1dbe1ec466286d6977f044403480650d0635945df8c9516e6076407c81c7186e10843bc4c1f819602fc270919909b601a425584a1183e337664a846b1959307e0b980dd006601a40318a3b00b21a8462d864f19ba0c1c60f846b1e3e3cf40364c1f860e05cc06e806900b23cc476f900f183d33a606580bf09b61b84034820b00ce33a46d184ab1d5211ac7574ce980ca01a40338e2101f2032c05f84db092200cc3d886d320321d3266ecf2708d63cda370c06300d2019467e820b1a861b8468881dd01f2059c0ad86ef0e321ba403180691a22032c05f84db09c219046748ceb0072010466e84ab1aa533ae248906d00c601a40328cfd01f2019c69480590f6233742558d53094233ac6ae8d3507fe1fc2675c0bf00320284168806700d2018c69482e11a760be4070832c8f63071c3d84ce9892241b4031806900ca33f468880f900ce34a408880c900b2008c0e290c30fca337425584a11aa6357402083ff0fe20b2469a47f180fe08e435a47e580721ec606c808c8dc301a403186e11abe2cf43d1ca3b0ed746e41f6919a8dc31b843b3c5570aa21faa370c06300d2019467e816b0a9e044406380210ece1b8466e81bd03a6068484887628dc300e4031806900ca33f407c80671a52031c01081bd0386071409286e10dca4044369838b02b6353405583ab01161e8c69a47678a9e42843b2c7d30aba1f623afc03901b230da3abc5bf0bd319ec290420b819602fc03480630bd247943b2875709c246643f8875f041633ac03180691476476c6888d61032a019c69487670f62193c6b185cd0ed51ec6031806914761a823b5c06900ce179432c87e50ed61ab43d8476780d2018c51d86570d41082e3af9199019602fc270806900ce019403184bb0ece082c6748d2719f635640ca91db03ca173c6878d1f1a72194c2f28d5b23ce1f9268fc5cf05f2038480b8453001e00548c5420b8ece12ec3af80cb017e) (q (ReplayFast.packedGroup 6 0x47c6fc8e010d4637f24b5cd4312d640ac6a0889092d726c44be896b0bfa26f270ac6571bc51e3602c878c9c1f0b140dc8d65005a03d413d82f28ef31de424e8e0d84de171a6cbd02b21162b0a3bcc2c50372120c242877909c202fc6cb4e0b917e17e445e4e078aa2154c53d4dff8aa2154c5424dfb9176350450747af8aa644723bcc57d0906121415684710d5a135c6b280650a8a1de46a087ae9be31084878496b912a25ac4d8897d0412108473c4deb84de17026f1c26f05e520e610288389b8720b45014781823e14423bcc77920561e023dec0590f7936fe2fd916e8f6b08240e447af8f5e40ac3da4dbb905a270a6accd590906128434990711b7536f62fb868c9b7736a42708f4b0d261a84333894d22d636ec32985e29b770bcc11e8dba8a8b153c2a24dbb9b720b3a6a1c95d12ce25bc2fe8d429b730c5c32c4db7803a006c16780cd037536a606180c1059e009c0dd4da38206054a6cec2091485366e0f4822a9ab312842be8483090a1a4c0dc82c50d4235646b28d97805a03d413682f29b2b0cfc1794d598cc6356244fc82d113d364e4d2902b1351359616181b701a5358e18a910503e600840694d61932640ac4cb4d5f87620fda6aec50d1ab7197c1ba4d5980ca01a42a64d55862e18f24abc60f0cba16841d389569aa715442a989809a9f26fc84589bc9a871a2c4b74d418412166a39ac4b90e6930061388c0096e3036c5b8470781c21c1a69ec41f22c134ee02f910e8dff037437f4d3981de2d3a3b7c03b0edd34d67958f209a5f188c8b24d2d897a444a695c5ef21f534a618791029a4f00e47e24b2581c22c923aac0f30ea91d4e03087528ea300c43a8475983ea1d623d8c0390f6134960fb900a9a4317b48604d1f863643825d4c1fb175134761ca9094895b03a4256474b81ae1d2a0dfc6930d2a070401481bf019e123c0f980bc9a271a5406480c7004a1a4c065848f079e02f2687c363075d15e60fa85789a1b10142904d078ba21afa2bbc65b0aed3416260848899f701fc4164cf589a60c5c0694cf38b46183a675c673075d1ca63948001001e43aa671c101003600a4848843e99c3037c35f4cdf87fa113a66ec2d308f11afe7fc86be99b73c0478586051d85335621190f099a3108c8674ccf8bf617d42ff8b0298cf18943118a7c98c321342f98846986f25e452a811f116d2efe2f685fb0bf22a025dbca7b21f229d23adc0310eb51fde0c4807a8fe3038c7ae47ef90f62204211887c8fcb07d40aa477d8d022eac3b5c5ad0059138e12184e28eb7035c86f806c8eb3132c8e046d78212318231cc6890bc118de11d828a845f18dc068863884170d54330408f8ba2460a02cc065045e0164047820b08c61194724420b80ca018c67f84611a01023e032806300b21ecc047822f04161b5c58d876b19e51b5e22f86d708ca019403187b30ed63862105c059045e082c08881fd0eb2117c23286d70eb6076403280630f66032c05f806900ce466427086a10c9e36547118e4b0bca071c2e8877c8eb7117c232806518ce38fa3acc20b00b201940318759199e071c0fe822f0222032c05f81d923321384031806500ce33d458d87b300d21a843278d010bca173c3be475980b208bc031806518ce1d6a383c1c7177d1b5e0328d651775111e342856a87db074c05140b183a606f202cc3ed00b202c4105856b022247b21f6cd6500b202c4047822f0416032c05f806700c60fb422381690e0e1b5c2b587590fca34142e787f70fde10c426d47e59aca1daa3acc06900ce17943f28e0d0eb11f9606580bf0c9e13823acc7071aca1a82383c0631e6a23fa36bc0630ed6345a223c0590162153c8ec43ed80b202c42a7820b02ce47621f0c3ed23710166117820b011e02c422383e10dae1d645db8d65082e066c0b291eb0922337401c854f01f2019c03180591a0a34ac06c87b1096a100461b86cf0e3646c423d40598072020c07c80630fca3424689910d096a100438381e31a1a016439384530b9e345a02cc06300b2008483687f119a11c1e02c87e5007203e403180210e0e0e2c83687f11a1a33460468d07038a44123f2c03901f233ea3accbb70336059407c806700c6319c66f8cd119aa020425a87e50eb233623f2cd6519b91e1e07c87588daf1b5c1f0475985f21d9236bc49d23d50f8622380b1011e066c0b2820b01f208bc06580bf00c60f8436b81dd09b61244250875919b6071c67587e48eb3032c05f84db094212440ee80f900c6010422e870720da1ec467046558cd2198c2a643e1845e02c422387590caa023c0cd81650416019c03183e10f0e12d46718d270716352a671c06308ba345c22e80631a7a117407c806700c6338c69282fb0ec9338e031838b1aa11e1e03187868ecb077468f43e1845e023c5db84472332032406380630eca1a841f083cc976f03240638feb01791d663ac808100c647ac25087879aaa11746b3475980fa018c66d845d19c11c1e374815a8cab111c047822f0416018c67186531ab6019c03485e50caa018c07c806700b20d0414c83990b8e1e1c6978d591a4217441fe804104661d6438391848f0f018c22e87ef0f0e34723b2cb4d08ba2cea36bc0631a1e117468b44478162023c0cd822f08be11943b2844718ce39e2223c765045e1194058808f0336019c72b8765045e082c01980b1011e) (ReplayFast.packedGroup 6 0x1643e747ab80b21eaa3e2c89f205601643e24acd83720b142798d65005a025c219852101ea38f24f5c0cf02c51ebe0af854a8a8b15143d787cb038627960138029059e034424747cb819a033c3e5496382220fd23e6c029003e05423d7c7af0a8a0ab423889630f9a27ac3e682ad13ca11c456f49eb93ca365a4f4c35506ed1f363e689e913d6279456049eba11a2b324f4c9e50f9a11c44f48a1f1b762bba4f4c7cd15ba423457349e5858a2792012c0251b291f363e689e913d62b3a558c4fb005927a65588ad713d241ec0888d5c93d3154453249638a8a1ebc16282c3055a11c44f289631e263c7c4f48f25156a1a3c793c55d14a93c96156902a93d327a47ca847119e6287c815868f15da153c3448f238a8619ec31c4f1f88e23c7c8158ac49e3f11c48158471143e2bca789c2c513ca0ab42388f131e3e40ac5564f1f855a11c48158ad38efe2b4a789c47120562b824b1c54508e23c4c4b18f1f1e433aa43474f1f89ce11c42b88afa9e272ac476fcae90efe2b5a757c34105e539564df8eaf135937e610b80d293d31334247802511a11f3616287cd13cb27a421689e51b2b032c24749e9898216fc209848e93cb10b421a89e3836200b24d0c4170a151f3615684711ac21f344d0902b143e26924d0c471055a1f344cfca1f1351234626b81ad01a51f364d0902b133d1ebe2a287af11a21f32469c6890a85234615684711b2a234c81588d1105a278a468cd9511a611c4156902b13d62ab44688db913d1234e15688d3105a2792469c8d313d711c480f48d393d6234c5588db9823e0fd22bbc5770c1d1f362a287af0f9a36563ff82cf01a2123c6a7c4131bf122361858db88fff092c11e85c08f9b0ab42388d6112ae39523e5c2cf0056123a3d7c2c3111a15143d782ad08e21f2c3e687ff21162964457c5ff0d191ffe8458ace8f9b26cc7ca82ad08e22b346798edf15911f2e6a7888d0a8a1ebc16282ad08e21ffc3e6908b1e2616946ca868f1f2a153c2ab855b14ca22ec42487cb115d3c4e347855714fa3c262f9868c9d53154c2ab8a6e8f9b3e542388ea91e1216946ca868f0a9e155c2ad88bd14ce1f3442588af823e139c4574f098d1e155c6798a7e9e03154c2ab8a709d533aa457c47ff858a0ab423887ff21163bfe6c988ec9dbf169431c4edb87621a9a3ffcf9508e22c4457588ef09ce047c6798b0f0a1a153c3ff85a51b2a2a1c2ac8877115f152c0ae8689115e00b26a7c88d055a11c46a78997211626626a7c471055a22346a78edb21161a3c2ab897e9db711c41568d4f1d831a3c2ab897c9d6707c4756c109037937ee32f850c915f10444574df9880a16fa3d7c88d0a8a0ab423887ae9367133431e48af915e14323d7c9b30f5e365c56fcdfb211640ac56f47af8f5e2b34567908d15811ebe6fc8ea91d5a23b43d788e29d5b047c756855321de447456e4ead943e2ba24d9c9b31d593abe69789a29d5b26f44d889bb13521ebc4cb4eab8412073a754ca1f15cd39e6273850e9bc70cf46f14adf943e2b7a739ce73159939de10485989ceb2ca41514e738c4a2b1a737c6230c4e29fa730c6230c4e2b2272fc1630a99223626a888c9cb700b41b58e5989fa1a02728c54d0a8605742b54dfd9bfa2bea727cacf158243f452c4dfd8b062ba2517c2090aa6166a514c583232928961048596943f139c2b848af8a9e150a446c3410a8a38fc25082f3111a09bc1568471115e40ac50f8ab50aea2ab250fca1f203e2b4a50fce071a823942457c2ad08e222bc8158a1a915f40ac80f8a24911b22341798e3f04de123c014801f02a6101423888af1562258e2ba8ab8915f22bc4b1901f15ad258e6ff8d411c9d22be4578a2f1466287c5148a0f023e160c2108dfc911b123c01481bd03d20eac20284131c7e0ab42388e590b7e258c72d888d111e226444888870b0617f479684211115396e815899f134a160c10483b91ce5258e4b189609cb311c44cb8e55a03e2682728d01f11a1393e80f88d292c7407c4b14e4989ce448271fc6ad068a13542478029075606f40f483f68a8b38fc2a24e45a05627e271fc1b5090612140d981af013e38fc1798e43067e3f02721c02301920b3a71fc23d1c7d0d0e1a182f29c7f09b470a4e3d80a60bca71ac0cd0459388e31186a4936740ac4d94e21867a0bca633cc671505385616780c90059383e815908b161136a608f850c9367183431189b29b2b10d44aac27b0b89227e02c87ca8fd319741ba47e391de047c56847d38c4a1a9a3bbc1e901a515161568471094215143bb87d31b52227c416860f0fd227823e9c471055a25544d4860f0cba0e9a3bbc483090a1f8c70787910eee1f4c6c9c11f22691f8e24182ad08e2364c3f18d6509ae37ec55c88db023e3654700c24f06f137ee815908b15e137e65778afb1b77423457c4d93855a11c46c947e98cba44ea3f1c7e920561f8a6d4c82d13e135662fb8aec8ef320b44f745458942120c6ac87791b52151470a84e09ac716743074d43823e0de24b5c26f0b8915163bc8db71b46120c6d48d631e9612742be8485055a11c427086ad0c9e195c6cd82f3049e15146b08dbb12d640ac4f188a3118d25ae4f288cb11470824450c3b507ad1516238854512d6228c8158d43187e22826a1cd41105a271a451cdfb114635046a184211465228e61f88a29a87))))) (q (q (q (ReplayFast.packedGroup 6 0x26147f3492b88e224c484a8a908fdf1fbc49590fba12a3ecc545492b931224a44958fe70c3e179487d9097121143ee140888986aa3e6a3f7c983132616848b489728a1f06d4798857d0a1e22243f788c311063fe487588e29ff3095c21188ed0b7217bc2db88e70cb63fe428547efa1d61fba54fc98911d51fbe2be81b50a1e22247988471153e1fbc23888c5149223923f7c47110f61fbc24a4a9f836a2a7c87cc8c1149226243478ff911c123064608257237a1a3c28490f0953f06d443d8aed1101222643c90eb08e2225444488911493108c815849905ae3352287c57d0a1e364c524492192422a7a524c47121d63bfa287d0eb0a1d1bf612791a08a1f1bf42be850f1492047c2389095237a2a82524c47112462bb44a2450f8a1e247c0449054923f047c34783790aae095c524450f823e247c34783750aae197c28784231229247e48f8feb8d1a0de41ba85b11fd51bf637e90eb9a9e3412517c689225526262d186270c1123de3bf88f692bf259c7d389a48dfb1bf423889b515da2632043c08720551bf6798857d073e11c487c86fd0d5a45c487586670cc6021c4af49858c3e425a4afc9891fce187c2f046fd88e243e41cf90fb12be021e2118fe70606126466a8089010e08d437e90d692bf257c5178984a1f711c487550f9a05643ae4c388f9212b022424b4fb384ae429a792c77f11ad24868de8920911b22341644eff91f626c44c584231b77022424c4d63a12a3ecc1e649af86aa41ea2becdbb036a3bfc4d78fb3212a15f47988d631e4a233a6b1cdbb036a3bfc4d78fb321d643e45108d63157943e60da90950afa3cc4792cf250d1d358e104907107b60d4c1908d6306e543ae4b090e19322437e1049156a1b30c8417650b38bde1a2a792c54f19d53bfe6dd81b5135e3ecc77f4ceb9e4a150c1e68cea9dff423477f50958186034419a848905de007c0514fb3868a3eca846c3411e5525a63138968a0e308241d783b1205a0f64041832105dd3bfe4d78dbb1e6206d423890711dfe2bbc46d8a97135241fe2118fc49fd7197c2874eff9fd62bcc77f8a9a9fd741fc46b868f0a9e418c7f588d8a0ff41fc08f8379049e0bc40419054a0ff269477f8984a0e336ec23890710efe2c1c5768aa6a0e326bc6dd81b508e21dfc83888e51dfe2312838d071146e3bfc50b5071a0e2047c3da5071936a263477fc42309323bfc8784fb385da0bbc1368f2181d2028a77fc24f1d83020c1784deb8682358e12782ec9313261c4c486271fcd2b1e6b185c4935f36ec16289af1bd60ab40dc90711d822b3c55c8ac714b215747d94ec188e23b046798aca9d8311c46798ab72132295a6f5c1b51bd63b0477f8deb1e4141ee12783729d833b044de50718b4a17042df827b080a3dfc2444deb935e0ab4238860f0b3a37aa7fcc54f1fd713e44694f3581060bca576c423092926be1568dbb1e6211c427c89af15da40ac5478a59186f107c24a4aed958233cc55f86890a86153c3478ac4935f26bc1568dbb036a11c4576902b186e3cd42118fc511da154c46d4fc5823e3d766ad850e9e6b2a9c2a98a96986f40ac61b84230a22047c34788ec986f1a3c5534aed89f20ab46dd8f31036a11c461b854f0a861a245768b070aa62bba576ccf316061dfc5764c379e6a30dc79ec68f160d30de307865b0a16143420e8c369e6b1a3c5504f338bfa1a2a4d7c4711b760ab47968d611e623b04306860f2056187c2ce85a30c7226ba798c40b09921222796c9b5205626f2795c26f05d93c960f98f249c8b36ec722854503e6033c24784111f2a3c961d7867303e21532722c5451b760ba40de802906d6123c1d780d107990ba634a86ad068a0bb417784d505d2123c3358029075e07cc0de4e4380b21f0a707c6951c8536ee2a281b71b76383c0648e451e3f0f341d74f1386820bba722c06900ca15f48f84e438942316c1774e0f8a8a120c0db81b9090a0d1c17682ef013a09840164dbb868a12841774ce380fa41524b5c4c109c1092e125896b190627946dd802509e215a4671814b047a47b42528eae9b87082410188629a430cf415182a507362e2a641c4f113e125ae1258dbb004a0b146418dc30982123c209896b0496320c0128dbb058a027c72184c1091e1a1434a854f055a11c446884e101ea0bcc1d6824f22f21a24690868f1c1d34863478b07162234845864e439e92146c28e84051c7b04cc01648d1804a0b0c26088d09b8710144f14c83858a092c64180251b763d242188dc30a3538562fc85fd12fd320e162824b004a36ec7a48f951906370e2b48ce3005231626ddc01f18b136de102859a9b2f160c3544ce3805a052c6864c838a36152c219840519c600b241cc839115931962ae8561108927d606783cc93e3127428d49d98d1e2bca4abc56902951f1663281bc858317e42fd8a84849713cc24284830f8a390c125809f036606bc3bc8e15047a0b0464182f28ef310cc83f424b89e6092c081849d0a41092e3e28db7090a0ab42388e15049608f43f3895713b240ac3bc902b13e242644fa49f1905a39124eccdc313b220b44f8495788e2255c5664d958d0a42ca4fac82d13a927c64fa89f11acb17f46b24acd959a26f24ecc82d13b12b364d4909912f91f162418485055a11c43e28acc9acb157434547c589e61f14218851b15bf153c56bc68f0f9f) (ReplayFast.packedGroup 6 0xdd408890a0918344d434781110a9e1472445cf310c2a06d4238888b1e5a25bc4da89ad11320ab47f390710c3e143c47b488b836a06dc44589671e6218542388fe72056187c4b482ad1ac6143c1d7488b8c2a3cc40db8471111626941dc90631fce40ac4d3861f055a23046b188c6911706dc4458f310c2a11c47f3902b0c3e189c1568d63075e19cc33e85e121be224a445d0df1121220e27987ef80ae0ba60298520810f021c44082e88a0b3ecc49642e98a0a0ba472745778c22353a174c8830fde021c30986ad05d200942bb84cd091e00ac44584d7119619ac8ee488b87820c5c1d785eb8cd645c22bbc0870c260ba428280251f2a11c426084d7091e477401584130cd6198c46583c1075e0ab427185eb0aee222a465c0d305920f0c1d742e98c26232c71f82e891970d1446548c1871a0a042f2488b93122aba441c087110214140438471111616844418a2113122874304861f010e3e544c1488391062304238899e943f03440678481005a0f341b583ae933f15d488b868c93071a24347854f1e452306555868f0aba2942445c0870a0a2ab450d8a2915692226190888891072acc5148abc9103184444045058a0a021c309857c8e7f1cfc3964545843e0762282c505010e1514460847111063b7c4cf8a1f15f624ec44582570d1e1424221c44306e524de442887911c924ae02b843e8a0b021c46085049253189c352491f883a15448d8487b89ce082a282c545010e11c448f901f08e2141449c8fb310f5141656985a11fd61a3c282866106e314241b890f0923f407c4ce877f134524762a98a5e919723448ac48c786a60eba461c55714d51516043857d1c8a15141a091589183353c24784d50919222e8de8937143e24ea441cadd143e2bba440cd4f18b121f616483ae90f72bcc50f8ae090f3095c89947ef810e15f23c9c6630cce1782306c68323b915f6260848a8a1f19cc33e85e0810f021c28786130c2a11c40da857d151e232c84a892c8afb15f428781b5010e183430888c70c2a3ecc43e460d8c1a15f428786150c26021c30884710f263ecc30a89308f2724a484a8a8a8c1b15f4043850f0c261844306847121f5183630a86110c2618342d0891d22d22442306c47121f624a22bec50f0c2a184c0da808711ea260c44580890c22264c309898308e2126420f8972810f143c3098f310c22185423881b5010e15f4471889511063fe4461457d8c26184430a8d931dfd021e238857d0c1a292428786110c2606d43c980870afa23942388f3121f11e4e30687930af91ce639c872c8f2702243bac471092d18362be80870a1e06d430686110c262304462460d810e15f428786130c2237ec48f8aa08afb15f4306847115d9183628786150c2606d40438d9310f515f62878615036a021c3088d931101021e2878613036a184423880870afa2924309898d0f2625c22bec9870fde2242043c1b50a1e1854238839f0c22184c43c88f9010e23ca287c50f037215f434a860d125643840da87750d06121484450e18c1a24ac0da88c7119e1a342fe88b292571834287892b0afa06e434a8683090a1ef4844cd61093a16fc33d867d0cde09d45c44d618b8e170421a9088925715f4287860d21c23584241847121fa444c88e892b159d44767d98f271569444e8898ac1159e1a2c2fe8a58a227120c238868f12572b143ec892b144144361a583f2a1fb24a449690fd12113586238857d0a1e183487084830f1e25848ee8d610cd60ab41d781b7078230ba870d0e1221a437c55c510da21a444c88e8ac504ae44cc878846714b9447634690df222f2ad42fe8a52a22724c4493855d122144363478d411579432e2ae89728ef708241ed460da19618340da877b221a1a3c2ab910f8aa622d2886c47111da26244759103935e4682865c60d0ef6143c0da889508e22624449849d22c522a612785c08ef7364c3bd860d0d0647744b7877b135a354c6a0477b8afa11c43bd877f0d1e155c75488a9122521fe33e85be8ef71dfc881460d90fe1834287877b219606d4886848308e21e0c458892b8d5a3f9c30f892aa21b06d4472477b90fe18343bd90cb836a23b23bdc87f0c1a15f43bd81b5219544167d9893ea19722647d988848ef706d43bd4f2587621aa23bdc89111ae1dec1aa83b922ae37241c7837507aa0834315862901f21d9243fd0cb0c1a15f479281b50d1e154c7d9887e9e4b06d479250cb8c1a06d43bf888e9bf7095c6a149659bf60dda454c11f06f20dd432e860f05ae4152306c57d0a1e364c30689b1137a1e4c4be488983fa0f6a3c9c5571e651836238888911521e4c306495f862e0eba3c9c48308e21e4c7f3861f12de1e5c495c1b7067619623c9c68f0aa624aa306c4711152120c3c9896723ba19ac0db833b0cb2187c30690cb0d4d22a64548fe70c3e196419086c691ef189c4dc48a987a20ee44af48898d5a22244b2877f12dd02ce1a680b2911311c4444902b11ee23f44d683b9115123de1dc88f71152440e347855712ed24ae49585fd12ed24ae8b789769153082481682d507b122264da877f13491fbe0448499083a25e2287c1b50a1e1fbc445888921d6231a444c471119626244648f311fce187c2f28281212e222445447efa1d615f428787ef125a2a3c04484711582126420f8a588fdf43ac287857d08e23cc43f7892aa1fb)) (q (ReplayFast.packedGroup 6 0x356c2b9499f88622a9a4c5c7c5086210444c5899f0d1e15842ae8fa9108126c62d18627219a1a9a4cfc57508ea1a3c41ec5610aba3ea441e498b8d1e232e2b0855d1f5221223e2c7c511961f7c2788521022205144328e010b851f1620885830ae6139432f87c490ff11d44c4441190fe104456c8a5f115e2b6a432c67b0b5212662d38e3d0a411046208843110ca126443f898a91b716a42d2917e8823219424c887f0822236c4c5cafd153623de31184750c12196c7a748db8c2e37ac258449990fe236c20b8431133e23dc23a898b21161a341a985ff06e6126416b8912933f2a6423a8494931711d48458983855a0ebc1d890b891ef22bc523486590fe2bec57c8a6f0bfe219434548db8d1e267c2a7867b0a46170c0888e0090ff184443f8adb14be36f48818ad490ff104443f89830c22236c23a8a9b148e36f48818a9491b7184446d90a70dfa23da46dc6111316105c4d891a1049e236c34749b19312125454a498b8c22262a43fc36f1c8621fa4c1cafb0d1e29bc432c5631f52219243fc611086221fc4c1498ba16e267a4c1c6110d061a5421884b1013616fc2e3867b0cde06c45c444138d06185c8b84411836a0d5420883550c2e10c4209907b0b8910461ba848d0222104468649218cba0dca486cfb312751dee193877a91f716942e148f9880a1232468c8d10bf217fc53b48d1960a17f454144138826316244ac4310eea19ec4cf47758862120e30b85be8497009412587751379092e241824b010e1234202841112191f1647c83748eeb092c2418a8a8497009444a824b137a26a44d88d6512f9092e04384830c2623ec46887c504961dd4486c9370a41234647d848311a123ee44a8025010e320c473c4f11181236e1bc854f0222424244ac8810907021c27981b5004a1a14238848311b6477430a88e7112a262c54788fa91cf13cc34291dd0c2a06d423888e7154e23b4547894e91cf13cc34291dd0c221854238868f0a9e428428d8111082e125449048e38c2a45c246dc025010e06d424188db11c623b45208afb0f6a04444c190a091c73cc427981b90d1e153c850851b00aa101424480d11efe0b1467548db810e00940da84f3090611c446d88e3154e23b45208d4f129d238e2388087004a13cc0da84831116236c798868f0a9e428408888e711a6238a473c7b5039a2854044890c91b72a5c46d8a8f1275238e473906311c538fe344877c99072c1c7d9894e8907021c01281b5037213cc24e852115a6227c24181b709ae034c64185690296220c023839d06720aaa707c5a90b7d072e12b90f0804b072c012857c91e70a542f2457184ae231a012c8f3004a26b40e5808715a625bc51489a2804b00942b881cb11a3021c309868511a115c604388f3039613c42b84a1f877228aa2b8cad308e2220470785a112ae44142b888c704ae261e514890e92af3ecc49c4025810e072c71f87c508e22b4c81582ad004a255c2198405091e03440678987143d255e28d85210982255c2474e3f810e2b4c47981cb1102383e5708af3145228da6f5c1d5213523464688e0e95df2e2c15549578052007c4ab4ad38d0a2a7e30991dc91e7072c4798a8a8ae3197c2b84a8b891a1014208899f010d292632f88c68eaf04ec3ab498786d23c7a479c08715de1a3a3e2c4f509ee1f12465c68f1123153c64847758c26129478941cb810e1a1423884f3036a072c8ee86150c2622443ba8899131a2a3c47e47759122021c27981cb0d0a47743088615036a1dd444288e504ae29223bac891010e072c3ba88cb0d0a477430a8613124611c461b891a9197021c0e588911c7e1dd2463c377143a16da3bac68523ba184c3088615128a2a8404487751541224604381cb0d0a47743098611036a231c465889115a6261c44348cb918e072c04384f30d0a477430986110c2a11c446585a1151623cc8b488f0951711c404384f30d0a477430a86110c26232c5478ad312e2261e2a78f329197232c5458986926f044489a41cb8396222c0438937039610c467681b508e239146f58a9e9c8b10c46768989147937ae21884f30a42044423887b519da23da4f8c5a904ca170249bc1cb010e24dc21884f3133f417c28d49378396222e30890ea90f316a413385c08397021c0da888b09e627c40e58deb10f2237c4588885117e095c49b90f1082e119c28d859b041a15a4405487989e6267c518890f1426095c43c90f1082e119c28d859b040a15a441d499f89e6267c49f8e3f84ae13cc5244deb810e06d444584f313e2072c51b81b511ca13cc57987b50222045c4b4851c839711c447e8899136a25bc4d68f2d041207240e5811105ae358e290841721e1353e044902c95bb1a2434049f1810e27c456e4aef8a9e320a4f8c4f30d1e153c4f84add810e417c569c4f30a3642842028aaf80aa10f2556c54f0b352a3e0448a8b8932073450ec41711f3044429048cb930e022447c488b9116185404381b5049618543428e0e9117185404384f3036a11c444588cb143a28dc2d0860f055a37ac524d0f1082e14841aa914e943b13cc2388a1d133e23943c291950b0e0d541dc8f9b0b4240ac2c2866106ea0e3c1eb82ff01fa059c1078ff4943b2bcc81590a707720ab412790d907a9267e3da81110a3a260e2a78d4092d315a443748f793122bda465c88b118f021c34783550a9e) (q (ReplayFast.packedGroup 6 0x2aac0da85871c922ba22c3caab1c922aac2c381b506c6261c1b1903d049e1a1c34a8cd515262a7c57587df0d0e188c84085ed18022b9480fc4fb0b562b724c3c3950705161e0da8587130e24e22c3caab06c6161c3eeca41077241c22c3c1b5038a438468782ad21d60ee481586a9203e392404085870b0a093c3ee8dc905ba0b6c8788cd50c56414a875ce491455414e06d803d20a543860da83b1203e093c72490f1084229a280fc363070e044409c901f07ae1aa410690d98b06218280fc83b226228aa555c931203e436455e81b51566160c3438acf1c462b4454f8aaaa1b32af451081b514522aca866c38d07aa0a048c9487b9266168443d50cb8bf2420285bc9571345422612790f0a10344cc32382d3152d41c652083d7041a1fac43a48338fd620ca429c68f0ac21fac429501f9f66266a5c0c61f17013fe6878850906f13d3e7d9899c9e673ecc4934f259e4a0eba727c5831c9d3cb62c18e229dbf046c1bc4e4f8aaa16525c0c2ad152d2b9e20b85b695c7188c54b4ab78bf6191254bc5a10c151b6e03486da94df095c1b9492d9f5224b2532c11b2269297e2a38549099e1642523c04d02a102160da80849433157c52e48a9819e136a386c1110e191fae1cc90be8ed30d8c7dc4411872e42fa134c4cb0915091e13985c2810b02141b18fb9010a09a412388a90ed2091c04287eb082243d43e147eb8fd610423b4c769048e021413488a98f7a10423b4c085048e39243b4805908230d8c30b81b1151a28642df85c1085a3d62123c08506c62a341348695048e22a455c89b1156e06c420848a9848e291c4548afb152e29bc7548b80948f297c87a8ada9153091c4548deb21ea2a6a454cdeb148d091e134808506c62a340d882471c9e22a42c18a59159e15742ca48a986c61a544548a6521322a42532c58308ea26242ca855d08222b2a454c99f1489091e134808506c606c454682470c2222a46ff8a650d1e2ba2532c4e706c62a3428584170b7e227c50c48a9810a09a472487690aa20d8c54681b10d2a1044042836313621a3c57247698efe29a2123c7691c922ba4532824715cd1da61b18695115210462d286830d121da434084fb08763d642e140c9805a104406483cd1a1d2a360a1827d070d24d63118dc891532a3445489b115c63b7c49a4a8d8aea160c724847512522a32791c32506461b72789c58123293bfe34e83f89dbf0c9c31186489cab132c2444d5b8b02388a544c5810b29289e14385e6915326c451344278d621c7421346fd8c22468235bc6110b8d021e1cd81a8810b021c042826919061adc4c6898113362e044d146b7810a09a4641868e810b021c04241218c2222a2042c26915121bf43bf8e4914d22ba43ee87e112722a4c2a8841d06aa142c288849b0b2a125432d84e909d6048404284b70b0e0dcc12882d70d6e182c315903e91ef160c2ca46fd84d22a24701868f0aae3aa45238a5f08ea23dc1aa898914e20dcc53686110df92a265448d5b1c9f294484c8ab29ab7356c5678aab933e2a42544ca89157a294c5558ab908ea1a3c34684670929380e54d8d0d15b63d3c57d4deb89ce3d3a6f0c01d005610ea6b2c04b0549356e347855d148a29444cf8a589aa709d42e34a198b52169c4f147c18f8225f24ddc5530aae1ede2ad88428827157455b40878d06185c04391dd036a06c404d84130b8216fc21682651efe1edc4f1409b8c2e007c04d843515a91f062aa855914e5104e0d881ad036a16a42d38f7f1aca278a1f0c9bb1431021e20986af010e10d4216841704d206d40d681b107c2354c13289e321ce01643de854f23621f026a9c6171c0635821f0c6170b22032c1f08f7e9a1b2b6c2738abc9907320c4c089ad0aa2266a641cc591aa6432a62cc9770aae26424ddc55d140d25f6434884d0aa2217a043c269036a06b47b081b10c2e1a0c34a80870962026c2df85c70cf619f43378de1171125d602c876090cb2be41d744119a1a278a1f0c2651ac109a64328437085e10c4341869508220d8c0a38383070e16f413486a118b2278c1f09090882306d4208483d8ac2157440d441188222194218897d19063ea46ad89bb107a15744ba4d5b904237aa4bec41110ca10dc217843109e23ea44be8e4f1ab620f44ba855d0abe209a41ec83d1319393e30886830d2a46848e186890482278a6adcd5b0d1e26f44d1887f1371356e347898c92fb26b46ad88219042158c4bb497592fa267c4ba4e458b4618843054865836a219271ec5e70bc20a2431e4deb935a26ac3454865882213c47d4851b0a42153c0a38deb10ca320c4ddc68b137626ac71e85ff12e21f144ba4e3d9eae2092432c61710ca16fa6f5d1ad10cb13c42908145026616a42d388651efe36f60638d658b2237826adc68f1359343606482c899d717fc4bd49bb937617fc4be49ab92ee17fc4d54c83937a268c4c684751ca931660ec904d036202fc0164af986d20dac0164ad9843a076407181a093d73e5424589eb0a992b5662c84b0952b03a42704a8f86160b22208c1b508212a2e2188a15880a12224cfc4750ae9262e341869506d216a434047c588ea34ba208c7c5086210444c5899f09b21a0c30891dd142a29a45158a8b1f522182545c55f210128562c1857508ea465450b499f93161f142088ae9082e160c4cf849b0b32020c0fe81d90222) (ReplayFast.packedGroup 6 0x26724bec3bd13991f063e0897d14322af24ced04b059d265e8ae838706ca00b24c8ca030c4e27fa4c7c147071126267a4802d0266147247ac8f51461085e0ec8217038525864f389df083a277249dc9f31c9227b2499c13907110f861f08a131442154451843e187c2155c2a98a08925f3b4c1e98e6a8e530184394492d877a270a492ca2b0b0628c2082c105020e1a02486c0c5019e08b2484c21d1bf123d650b8a2b1442247c50947d3876a1f4a465c1fb0799230e4cd8e49135921ee1e08c50901f203c2ab855b1019203e4888563101d21ae34485e290a7100c419c54918f6150a410c1790a91207606180c1079920564b78257121d15c62b889be8ebb0aa45f382a28b1317c45874505872a42121b8c5870701032621180c8864b254412b89be83970ee487640c98842293a042c325019202140e58af306e21d741c9c8e713490dc619280c9010a072c57988c315690c96064808513b2072e064808503962c1c19285530ac22b047d4886a864b02140648f3d0397072c0648085064a3ea4632868f03950d7e2d1860a864b072c06480850d1e154c79341cb839603240428325036a2b842c1899f15422b4c7118b0883970324042835e81930dc40648363039624344d441cb86e2032433f8505072616242a7851d0a3604ec20b88150396204c2b18912902b1414064867f0b12153c28e813b07260dc41b188208b131a3c1c9c37101920d8c4d6867f0a0a24fc1a983928a0b14141b881b51f6621ec49345058b420dc4064836306a626440da902913390dc6064867f06e214142c4854f0a3a04ec46588750abe2a122c4c68f0b120dc44a78505019219fc573458986e203241b1868f137914161b880c906c60c942c485530a0a265a1b8c0c90cfe0dc440e88151f521a3c2a7855d0ac2146c20b81cb1019205640e81b510660dc448485610aa63ecc4078925043e160c40a481d86e203241b1881d10a6242240ec83306e203241b189090ac2154c47a881d1a1a087c6b149098d1e0dc2134c26913d520ce1b880c90cfe20cc7d4890915ce1a3c2ae8561101924261b188530d1d231e2fe895c90a73ea441e4833836a0dc441988c710a6160c34785531211231e41980c906a629ba419c0c9036a0d8c1b8898f0d1e154c51489609023087c1b04371902206d41b8832501920d4c33f8393180224e2408c0c906c606d44d1879706e20c942d0867f1022263423a89891372182430f88330a42105c24a483386d60da433e8673028a00b440bc4550bc120465698f2d137d15c62fd8980872716842b84371864a3ea406483530cfe0dc41c98257121e2064106837502222ab484843938b42231a1b8c0c9064a06d47d483631556268a064c37101920e4c4088833127520461b884f1102203241c9881706aa244c2fe916d143a0dd240bc37109e22b9c064481181920e4c49f883306e11fae34486810ed716ac3b5437181920e4c1b8890c8f6f095c7fc43718726032419281b50b1216843db87eb09ce19841b88fea8fd70dbc7a789328f6f0e4c79980c88f2316b451345898d1e0c92064c39301921e443db86850b1206c434a88170a9e13c4848851b028a38fc40840c98f6e051c1c183950b121edc0a38387035a06c406447b787261edc2c48c59102d1ede3f585890726205c34685fd0f6e294a40bc68f0b11204683189a68ebb153c81145ed885614822c4c393135a0e4c1928afb028e17b41c343938b1220441c98a490ac2154c3ae85831c0624b440b475d8b1229242a985610aba153c1c988110b06380c792875d1f52087c40ace23125d1d760d886950eba203c34284f12122146c0a290631c7e2052792c583101a3ea4484d1951211380e12b8fb506e524be1b0892e9ac70d844cc4d0d8c46432a1c9c589149215842ae83931a1a3ea440d4d0d94920e4c6414a498d1e16224c7c77f131d207e356910c9023162440f81b510a63ea440848539f661dfc492481f8b120e4c0da877f131e3ea440f481190663d5c408483389e22b9a40fcf57103d16261c983250b122924278858310a6343412b88330ae534364a78c018b06388c4a88ad3133e248a429c58310a60ab479248538b06214a573c257130d2aae2c1896f104e08342cb855f1301292619284f10b120e4c2c18a49130e095c8ca890e949346544b7498786f20dcc088865d15ce1482429c9bd0b42183c7118475137e2b4c4c648338cb629222c4c3930b111f7e3138a968b1306d485b43938b120c943bf839281931f7c131827101911f7e27a87dda0be14722c4c5890faf051c2c5868e8bdb093c2788d628b17153c8484589828e0e0c1ca8147070e06b412781b104c609c406484f50a42105c87887dc8b0f098c138802c87270c941c984110b0e3d5c42d458787260c942c38f93049e44ca2c3c6870d2a17bc2fc8f93072a098c138838303a242143eb8ac9203e278a1c9c1b5064a1a3c2b088330772365c429435f86be28da192c085064a2b1457981b51c922b821afc1b514522b82192c35f127e0c947d989ac86c30e6c842435f95560c940da8e49216d0c963438aab0b0e0c940da835f15fa2a7c701435f95f636fc53943258b0e2bec2d0893f06c62aac51881b515b634344d887ed077246546e486610b120f541eb858b0c560d7c1b0832523160e4c7fa816702de14322c3caab036a161c72489388b0f)))) (q (q (ReplayFast.packedGroup 6 0x9bc7574059842e10d430889f100b210c43e385c70b7e093c33d85210266438401640598256085c04287ff086a15ac39a802100c6019405f80c702a208b43de87cf00b226ec3b047358256085c21a861113e21cd467685bf0b4e32742b5918f113f042401648819a6a355a39ac12b042e02143ff84350c2227c439a85a50b760e7444080c306722bba440c39d051635141a682a28e6b1cd410b861113e210d421690528fab46541f047358c221704127812b010a1cd464187c10eaf30fc4e74735810a18444f882cd042e10d43ff812b085a00b42488641021e04240d5856b14be1a241ce83c71e663afc77483010eae394451387348eaf152c8be8e3e8257085c308812b08621d5a095c12b0f9e1f0e3e1868e8257085c21a861113e204ac2df85a720a6184409585bf0b4e27c410b8435005a18442df84350356169c67684d5193a1f52095c217086a18444f8842d20a6184410b812b0b7610b46b085a5086a13547b381ab0fab16446de463988ae18cc31c412b842e10d430889f1085a00b40d98217086a18444f8842d0b8202143ff8683110200b40ae84fd049e0b341e380bd0d4204ac26a864f035616447b4854f0d1e380c3ea893a82570f1c05e86a10256093c14c828f053a227c0e9815d025606842a7868f1c0624ec7938c3f1185227e0ec84d50c9e0c7c48444358c2210d46a947ff8c221a0c35690971f3e1a842df84ab093a32ac3aa80bc842f18444f8821704de0d0484685c70b820bcc2d3805101263c0c01089e30ffd222e07180a48f8f169c21785be8933171c2e085a70875085e30884992342093c10b8ced085e19444f887c721c226223e3c4990f8e33b23cec17302ce33da24cc61113e202143418611042e126451f879d1e9e1a5c3288f491116171c2df85210cfa19bc0998b88911702143418611042e126451f879d0ca210bc3e389888f3b01643ce47c78932085c3418611147e194428c8fa90f8d1f5661f89bc8f8f42b43d5d07103b1194630884371aa51266308849923420a6c14c8835051a169434186a10ca221aa3cec7ab113e1e7460087c68933372c1328275049e085c30890e10faa16fc33d84988fab372c127834b21c20a64146829b04ca09d40428fb506720d3410b842f11ea1f542a789888fab438405287d5026614648bf89e111151f5687080a5147224343ea4dcb86720d341a582170c22171c2e084370b520a2c47a8d45873a2e2c15348f59f52085e0428611042e383c6a98ced0b8e16fc2d38d451b62093c47a4db18d5a3d3a51cce171471351630882171aa6171c1a585bf0b4e093c0428e0f11eb42dc870905311e9328e2ed868095b306540c982a89473339c3478dca91173c1477b8ebf1b62351477e8e9b096a11942e780d705fe1afa3eaca3901a5085e10b8ca3049e42dc3088217010a328c2dd90a90faa1a0c51f83c7017a3e64132836d0d0209d421d8403059a093c20b864111ea222c296853f15b23b4c77e8ef71d7e3ba471b808100c212d418081e3138603547e580e91fd52b6629f852d049e0e744e18ad902221a3c2888e0299471a0c3088a3f2342170433a867d0cde16a465180510096015415582a503b20e74145821d209528fe35689d9018208840748a3e842f18443ea808506960d3419c8217049e16ec85b90a921c223d487dc57f0b1a43e60fa80d2842f02141a6904d06960ce47cc86110faa1a0c8d085c10cea19f433785a919460a2c0258055054e085c4e1857f21d7130426d4217842e0e7247ac68f11e94386853878ca19703bc15450b7a14e320a4cec437133938d60618e34a10307a40e15071921a2e3a82fc05502a1414e0d9802ca07b030c8254ff989f610526b1c75b1a7d09f613e8d629e6742d43ac854a8f871ef402c85530f85371e7448db305ae3b0a673cdc71a16467c6734cb99972271272cc42f09ea14824b0c6891cb123d647a89611e4e3ccc1da8d969d0318442e04da59d7236947404feb9d7e3b4c16a8db0911718443ea888b0afd36f62d48dbc9f8f271465c80bc9f6b0c2c1654a3f947e1a827bfc0c111513d3e4ec917b0cb125864f38961236227b279ec3630705385e0f8810902c537560f981c29b9720bc43a88271032344e15a882c8ec333bc3b04cff86c61042655cd1303b232ac0818fdb00aa02f44f0c4050059273e4e789d30aae27824e7c553139d33be67f8dd519de05b46e54d15868a0bca67fcd1519fe05cc70b4d1582ce05a468a42bb8c0a0aea799c9ad187e27ca655c02b004e1a4c0e18fc7019e28ee65580bc937b268c4d68a3b13793c9e4d18c3f13d93c9618e863e9ca3133c22c4dbd8cde19ec7288dbc98b331644874f039efe136a6decf7f1b7a00b271fcf030d463c1a4ecc9d90cb1380e4f38c3f1335358e7ac8a1d1ac525f61dc897c9bf30c342f14d6382620e0a39acf071e0a3afc77b8efd0802172c30287349a1b100c50e4c59939a45145204c51876a0d5c88c49cf8aba273a600c3b522351496292852d048128ee2c18a3a9583170433e8380955b170433e85a70b520e1c555c1310059292648985531221289e26981f50366164250ec36506ce00b24cec42f1339286648d893f0aa224c24f5c9eb033e057c0e149eb82ba067a4ecc4c709b5270e26284da935326a441f856114a526a62ad85531085267e02f91d4933b051c4cb47ff8ffe) (ReplayFast.packedGroup 6 0x47628e1c69f09b612c433186692386102c781c5491e06150a8e1c69f15a947060af918323360a7c0d14c418d061a142ab85fd156b157455a4909843a1a144d486830d0a155c8e1421d864e1a1410e846108da119c3e08909188143e60258bbc9883153c8bf81110cc61a6c34f8669188201dc87c919f23aa47042a381a317760a5c14f8c210cb20e2c61d8c84a3ab065c63651c1830e31b28cfc6830d0a2ef287cc54f0cc619a42a4818718dd31068bf869b0d3e460c59d8b3d09863d9c069863506721962484c6830d0a01e459d84d70871087608886850d0e29744c08509023e046c45f884d1212087462049098a9e198c334890915af131456b49098d0a153c8bf866b0d361a7c48490f90672270c32c8317063a2a141d7915913ba451450c49098a9e45fc331866b0d361a7c33485430a8e057c06983390cb218d418b831d1ece0ebc64283bd13b90c9e2a7917f02221a0c33186870cd2467c8e091b90a124754543898114f62efc08f88bf064e476c2c0854308ae1382193c54f0d061a1406180c1018a01e410e8909010e07641f08093012a286421c832718a5476e2a7917f0d06198c342866923b6150c2a38c9b08aa115c0af843f01a601dc0288057051207640c182a6a3b7153c8bf86670cc6476c87c845709a617828edc6670cd60a244358317063a0ebc4ee91d9877a1aa28ead1c123721a0c2a88af3238f17ec57e51b98d061a148dc51c18d061a148e391c10bfa17fc56151c78d06155c2a98a6b0bf229c28cfc683233e471c2ab91cf8ab6212c2fc8844a38f1a0c34291c12387158c2fe8856a3831a0c34291b794aa17e452d519f8d061a148cf91b723732b1456885fb14b946de08d919ca33f1a0c43788770bf621328cec687104e15644c0519b8cc619a40f781eb0a8d4666413825710dd464e467811b113143361aa83b9214e093c8664087843e021a8c1c6630cd2057c2a381ef034145fe331866900ca01a42a449099212034c07381d8a2d718d439a51698c6a19628b2c3bd0d4d458e74f8e3907163baa8a7c395103d44c604982f297130c845c447e58fca15fa60bc01d182d44ae12b8c3ea243186413c91a0a23b1864179511784de444e30c85c0a21b10c428d510586b20dd2748c30305fe0bdc74840238056008c00e886496eb2dd45b1488b808a222a51dca3b080a02f2881c0550a350e8e1de835d074543f6311860a8fff18643ff50e78c2e171a870c3170e6940be8178cde98e303bc0248c7093930ef44e44d07897a341a4dec239097a26f271bc31d0c7933e667c817702da38da85bc027029542a60fd83cea0a70c641524c7b82fa31ea163c249058d0cae16a82f706552dd65ba832aa0970c143984feb880212d42264f9f806201ba50ac4c114293d86044881899cb006c7b0479d83ea06ea3b1c7630f3a33927b0c02908793d3e015802906da2eaa799c1671af53c9e17b83309e2712ac3f84f098c3216fa781c1f91ec1054602381509da703ac11647418b9a461438487410c053afe80b844d0e7f003c00a8b6a8c631cfc3184ea98c22425a71fc69d05d9383e30a82ec9c070e6c40f4dcb81be469c0384dc580ae09fa1c2c399070936f614480d29aaf2874016812d0705354e2d584550bcd0e16308827313e23dac2e0838508120154096802c9a8b0e341c881e302b5236633f86730a8d1556498893f0aaa2062447c88f11be23643088d4511ad236646e88df115e22d2455c2ad184d223e455888f1aa6237446f868d1e1217e446c91a111ad354e4478d530c7f0d2c35686fd0cb2171c263863f22f60c6c15182a50736012c5c5488f849e355c46c88df20c6235c13990a7111d355e46f868d1aae23742ff88b49aaf390c356834b0cb2187c31a86a707620fdc0f487349aa7235c46f8d458d1a17f445a4b898b422e242da4d27868a345e35683f699ef1a4c8914ce180ae2782604c61523b9227e032889e98030be46704adf9fc22b5e26185428fb307a4079901c8f5b016c60447a783ca1b823cbc4bb230d049e37486e3024d1e3e18980d28f1b12d4200844a8f17164c0f086fe8f07028c00f848887cf0f9c350477381de270a3b1c17302da3712338c0df00e1006656b854f0032390c3e785530ce21e2c3d689370ecd19c656b854f1e26439a065c4bd046626f200cc7cf00321e3433888c08033390c00c87970efe1e3a00ccadf1c86032c3b9806500c600643c181a70ec500660328063004200643b1821f02a61e0c0d247638efe1d8a3c1c77f07361d8a3b9ce431eae032e06580c715be439c2c88e43017e019403187d918021e0c3b9811b0aaa33bc3d381b5044d1e0e1aa806500c6068410f913b0f0530060328063004200640a98151043e0e6c0d347a787ea1e9a5d6c16902ce345a5c4ca97049e0ab41764b7f8c2a1ab41a286588e0f00e438347a382ce1e8a577c09f1e851f9e30b87e68edf036c3b74ab981b2349a43cc61910f128fe0b58bac947301748f44a279fe2112a4dec5d116fe023a49dc7050d9201b40028bce91eb01247d748db868209ac15548c380aa3e640a647ff84de46823dec05508751d861b383828e6b03cc81243d9864e0f621a1cea914b2157455c421781260d0a095c0cd019e18f202cc61100b23dac1398ac10b820e6433d867d0cde169c5468387237604c446d883280b3184410b8059013e)) (q (ReplayFast.packedGroup 6 0x5940b681631add0ae617b82d316ea2f2415c521f88ca362290ec0f31ae131d663a8d7aa43335ec1478d72a30b0c1c07792191b02130c12d91850b9a362212dc0630e021c1482e86c11f0a056c1c580031af635f414e81f321ba35cc0698d77061e096c6bc5185a30a486e8fd8d729fe7004c00a815b1fe62f3a90cc0ef060e174439691151cd6360c6bf84c1242f127426d472d8e561cb47c28fe902b648560088bcea427077c17d8730a42301fc180903ea41f060c6bd4fd185f20bfc6bc8fd11aed48360cc8b2d17d947fe0ee91fea417173c6c443e987d235ea904c1971af5481e6bc9205853e35ea39cc2d30659180e2e58d7f1a32117486987390c05480e0c48be2a39701fc8e55201879635da8ffc52f1add3e5e6bf8a15893a2852652c06301de30ea5dcc57b1f29003632185cd194a01fc0068d77180e0eac18a8bb8994b0be402f8b6b1f9608c411c82d11f2e35da618c5cd194a30c28fec4c900d2173486e8d7704723ce4603900905a61b0c6b98f31093a35fc7c88ccd23f70a746bd518d9ade14f46c34ca5800200346524f79871635ba696c28f1af52ea66c284611b1126f66bd870f830e062c66684631b091b9e3878d7102121b9a387c1db03c2077c6c38d7d1c2e05940c3818b0a7a33346c28d8108c61c3c81887f523191c3e8098d771c2e1c3c38b89bd1aea0c641478293073635cc6bc83c5046a0b4c1cf82b8937b14f48098d771b02385c0c38ccd03163614231816500ca26f46c58c3b17520f441ee8d790662190466349bd937a34b40038f78a3f3061c6bd4e6b8ba20ff425e845284b708d4169825b20860ae24d4c34d01de0aaa3e0c7c110ab26a44dd85630aba2152662c615068233124e3c3b9077a271a4e4c3b91391387629b853b0489384e31b82aa9b2339ac68581711c251ae606e86b89b1b363416b82d31b2136366c682d51c3947de51088b1023e25ba2aac80f0aa947d60af81a4a3e3302c03b8b86a23f332465685d118593efe29981691769110602b84409963035c88f415380aa054a618c3071f7d308e61185cd0b9e32c2611cc310b96308a8f5c077162d2326028919e912707cc1d74807900e232408d8892a3d304340dd51e78a12116c41f51e58b6229528efc20d11413af6015843e9be713c456e4de38c32378a6edc2b5152d36be16b82d51bb5346e731816d1c6533660b48df299af3af46d74cd399ae346c66982d319b1346e16a82d71a35476e30886589a630b4c6bc4d199ae616c46bf4cd799ae346416c8d309ac3185c6b051c3805600a41b6519d84d624ca2f4c4310bd21f9a8bfc02909fe1e763ce857e92ab186421b8954a0cb16a413387e6998b09ac1764be586b6044c1ba4787998a1d2a277c0eb17cd08767ff873a80ef13bc10e80770a121e1c08d868d17c93ab603990650f192f96341886f22da21d23c3c78723392dde8af89b88f0f1a1c2c7c5570ab6206a277c58f0d0a13bc2af856114b913be03b858f0d0a13bc42f458f8d0a01dc55e88550ac626a2277c55d107d005e277801680ef08745bb80770b1e467c3428683087e101463e8165053e065c14b8187195a32dc6318bef185a2f2c04084b50f0d163e5bb858f043a2f9464f845b167e32b25bbd17f23b62ddc10e8ead230711a464f4eada2fe476c5bb8be5843a1a1464f85090d1a29725f0c23305f22f3a5bbc58f2386153c331866916ee060c59c854696ef1a1434184390956124420b816516ee118c5f291df17c22dcc362906d0f612f963428683087212ac08881d90a9e068424e866917c92dde3428683087212ac08881d90a9e068424e849102ca19a403986c30d8a3ffc8368b7717cb14f48c1857f1d592dde5bb87b117c92dde5b9878d16ed478e529811f1169477e341868500e601b423180d7192a47645b951db843a31f28ecc4ab0871470e10e91c2a3ab12ac7c74be597c21e345f251c380662d328e0c6830d0e26d408f88e4a337078c370517f843a2d32781c24b0afd321633186690a8d163e10e858e95af237c08f8abc8b1f1a142c7854f02223c0c1b08bef07c232148bf86630d361a7c3348ad72382057c63186590a8e0f4c61d8c8e95af45fc56b80d2990b1a6c34f833918c619641e98c849e071a6c34f8adf06723c0c32c818106360c745e58c2d0716323a56fd19b22fe198c3348adf01a543363708bca9e071a6c34f83390cb20c6c18e8c2d0552323c1c581831795321618e8c8e98831a1c3428c830d06286412b8909958a381c579458f8d0a163c48483e0956b155c55a4909903a0ee4647458f84460d82193ca6b1c0e295210ec3271212087403c80f306c21a141f08687219a320a10ec54f064e0874620917f02221a0c335869b0d0a1a7c56b84db0b1e12842558f0323aa11548e180d30672196418b831d075e273c1de8c850a1229542f78a56a387153c19386850cc619a48e151d58a9e2b5c33186850cd247548e1c15f2336151c1b085810fa93c0e2a786670cc619a42a4841502be475256bc6630cd22b5a2c7c54f09b6470c24e858f1e06467c201807723064752781c6630cd23c0a2c7c54f22fe1a6c34f86690afe16042c780d30672196430f86a4a387136c2a786630d3e19a425891c3090a47540af858f0a8d4756342854f22fe198c335869b0d3e19a406983390cb218d418b831d08b20ebc2a189cf0b02) (q (ReplayFast.packedGroup 6 0x14ac3c78d88801b04246b7838b1afa103c38085c917323294002800d0e9e35e2006c1091ade35ec1c58d7d0a4e333438085c9081e03dc916800d07be35c40b68bd112750036380800d0ba617642078b990b9204246b7838b1afa3294014801b0042009c0028b5716aa328a006d22d173204246b7838b1afa362c0068d88994b0c3c18a8d791aee48b48e54527821235bc68c80050e022e640848d6f0e8235c40ee85270b920c3c14483151af235d46bb922d24552e665cc8ccd021235bc6528d199afa0e2c67ecd311ae932965cc8ccd0966008400280ef01a60c749114b998e0204246b7802900360084013800516ae2d545cc90e902da47f46bd8d711b16347c2ec85d31aea0e2c6be831d07be328e72d83c497332e6405780b90e0217240848d6f081e03dc03a815b1f0a24ec6ba85dd1b1636248fe878e973302e40848d6f01ee2e625ebcf850d9201ca5d4c38b1ae92dae2078b291aee01fc3d64a399ad635d23c7c46d1b091dce818878c8e0b008400280d520491c060148c9c8dcf175c2ef86808a4f00840778b5a881f103c2938d8b05fa40ba293c4c7081e0bd40108027000a034c29382cf1aee0bdc6bc86e724424862373c34d0c75149e17a8021081e00a400d802716ae2d5457c84fd0516133e2ea8ca2881f35d40108243860e362c00284c71fa102de05b86e6811f35d41198d81011e1c143848f850e5e12f42e8816508a61144009840f0486361a207c165083235bc0c48ba885ff0c4481242bb81ba05dc037425d830a41da12dc3030575090e9038d890486360412e8d8b0b9612f403184c501de001406982f505fe36143b987411ae247fc19080e104b611746bf849d0a5e360c6b784011472114a12ec063098a03bc00280d305ea0bfc6c287411ae247fc1218d8106360c5c6ba8d770b9e3ce4297825c85ff03bc26282431b021d046b88063000a362423080d3240a35e4070825b194a0c6c18b8d7d1aea35dc1e985cf1e721c0c38b8cfd1e4d096e6c48d811b16172c6bc806301de001406982f504b61e3c14882891aee0bac6b982d3122d096e6c48d811b16172c25e87411ae235e40708d750bca47ec75f8847054607740c38d6e84873624121801f01de2e2c12d91f91add096e12184031afe00142958d8508ce018c26780ef01a60bd400f8b8b081e1d046b8815703460a7414f839b1a32170c6bc8a0b07a635f46528d8b0e8235c40ee8297053a35d46b9825b20b1090e2678063000a39441218d7501de36f2121c53d1ade090c6c58ca52449090e3a08d711ade07748c24005848635e400292051999090e17f824284bb096c6b742438182090c6ba82f91b12001466680cd17c62e2c5f38d19003a007c0178d730466149c5e787010d82097416882d3059235da293c5c90b9e3d7c6c042ff8486001466691fb06420a8c0c38d6f048635d41c59238818f3e143a640059b12090c6ba800501ba35c40f581ed22f900168b382431aea076c0028d810b9e119475f8305247100161218d75000a48240638d7d071614cc6b740c783da07dc6b8816d1add001691a8d830102090c6ba92311b0e459c0ed80c716ae2d545eb8d8b2476361491e86b316c601b46bf8d73005e00142018f670d12149c2e485d30d022dac8c58af905fe35e416f8d76a47b090c6ba805f03b6033c06086c322220be46bc865309c148ee1218d752462361c23680750fea34ec91cc1f31af948d620582431aea033c0668b5716aa42d47c585c9246a35fc01b846b00e21b0c8048f391aee3e5427c81b7246f09241675235893a3cc28b3d2311b0e12dc6c1916708d648d28b3c0af2462361c25d8d8122ce1b0c25b8d8300e200dc91acd7f093a3dfa918c2431aea07e40fd917da44a35ba8b3d009202202ec1218d7522ce17245e7801103e235bc1c58d7d03da1d346b85167848635d40f98d7d22ce361c0fc8f78a2cf12dc85a8d828487459c8be824302da07c46b7522d81c2037c6b887411999090e6bd829703e6090a61ec2fd187948266c290e902ee07ac6b851fd897a12fc6c0852b1b0d45f66988ccc8487090c8b3c1e91ae140be6b58d78848735ac0668d79199a35f41e982fb01ba34b46b98b7505a20b4c6bb8243059135ae1498d7a987b190c1984bd780b60c1c2e68b6b0e6200146b5474780d2034c86e82f506320c3c6bb8d751af208e45eb8bcf01be1c243a38c3d0c0a47f46c14a2788ca02ec05682f5080240bc2e486371ae600d4513502f815a3fec01a92188c0735fc1fe86028e831d04698c2971af51d063a0920d1b091d063a08d7501d6018c2638d3122ce35da698cd751b1234c46c085cf246235fc233902f1e7134c66ba8741245a35dc11c8d89246203ac9048be7171635cc68c801f005e45f42e48f390e021b046bd825d053e34c23a0c741246348240258b9e8e8336246ba8d8b1afe48c49198d8508ce47ec3a0523383322fb2918cd890c86481a3a0cd731a321d02917c46b08b311642018d7ea45b1344075806322cf459c18b8d7d181e3de25ebc5cf0b9a36045eb8d8aa45701fc11c918aa4530c3418792279aea48961c58d7ca447362c25e84bf1b02361c2958d850a5642443148343150a2bec2a88acea44348840778ccca44308d412785dd1b0236242e480d5018a00d423280711ff61b146c180f50d8235e4169825d1a32101424e84889793) (ReplayFast.packedGroup 6 0x482c35f8d88800f0c3c03280b7096a12ec6c180071b0d02de03980671aea0be491685d8800f13140478ccd000a4074003845f016d001e03980671aea0be40478ccd245a341c6c58d89062e173c6bb8f390e12402439786c3089e001c338430f80e6019c6ba82f9011e33349168d6f061e17241898d8b1b121afc25d8020862701cc0338d7505f248b4189430f80e6019c6ba82f9245a0c3c6c58313897a1cfa187cd6f00e6019c6ba808f199a36242e784650eda30045a380218042361a05bd2171afd019e03383131aee0c6c6c58073245a023c6668d890c8634b46b98bd3061e181438b8d830fea28547c88d7e80cf019c002901d1b060f8c05b8d8087c7019c0028b5a816f019c00280b71136361a05bc0671b1212d4039922d011e333400280d3098e362c2e582fd169602dc6bd430f85ee1ce205bc0b703ca35ba039c0731af10bfe24e84dc80e701cc6c440ad979235c2039ca3900e600142e685cf1b16360418886da80e7023c666807300ca019c03480ad1aea36042328d7b053235cc119803500e21b0c7ff9009179e02ec22840738c06362c0478ccd000a11640398d750bca0bfc7e080d31aee0f8c187807f1e7235f438190090d861c0403a8165081e3de2380c08f199a11b46c2852b23fa34ec6c3407388b2180c6c5808f199a00340028c9708ae360423284c11b0610041e2872f0d9a0a346b980350e0a01cc38080ac88b3116451c4705811e333423280350966439222cc6031b16023c6668005060e0bfc7e080d31aee0f8c79c90090d8611646c084bd0d7d11660478ccd245e023c6668071006e116217fc307011e333400280d109660bfc35f874f1b011afe23286be85ff023c66682ff01591c060b281628c070014087431585fa40fa047d20723f6180c6c5806301de001404784c301a635cc67e8d890c860bd491687411ae217341198bcf180e1c0c16987171aee2c9418a8d7c8c07018c0778005011e130c0698321001a0c6c18e8d751afa47ec151838b1ade061c0b1408f81de1d046b88063000a3604380808f1b16131c069831b062e0c746ba8d771afa3ce4381871719ba486a047cd811b12190c8fd8d730c062f8c698808e8e0303bc6c48063000a173c2e58d751b160c6c81245d3a0260fc2293c1e11ae111363618b61089a35f41478d730d961c645948d7701e633746b8444d81860a3c6b980d5000a0a2c5948231057235da1f4d22d001a00143fa807502ca058c87442ff81ba149c6b840ad87d235bc9168d79000a01ac1f1874f1b02119405780ab015a0bfc6c3890300ce35d42e78ff30e5a113217fc3e91ade48b46bc800500d60f8c3a78d8108ca02bc2e982ff08a2019c2e78d748ba71194395872f1f0a1b3420c800300e50fa606e8d71245a35e4002816507d241da1f1cccd01ba35c41f18527a41e103e006800502c50f8e6b7922d245235e217fc00501aa48b46bc82ff1b161d3c0698d8109820f142008d82878b1194869430d83c24442112c59307a60852087c0f505fd008601080691b0212d40874021844a35d40108b5716aa1d646c184b51b02177470e828a844b0084002838b1afa0f3c259800501a62d5c5aa83a90eb2360c25a8d810a6e32cc8bd402186360c74913400d801a36040108159897612d46c3810f8eb2360a010c1091ade103c07b8021000a08946c3810f02b2362c2e984d301a603cc60c80ef1ae235e4666816d0ec905660068d81061a35d42e882251b0e043c1e281091ade103c010852703ba3f846b8410f861a35d40068d81021235bc08781591b1617441c58d7d062a35dc79c87090e5e44547358d83090e35fa0acc30d02b1043e1868d75021235bc1f1810f1b150f8e1128d870af6360c2b6830d1aea00346c081091ade17441c5847f1afa181418a8d76861b0f8c1898d7700fe103c1868d79245a04246b7805d063235f40f1903f203203dc3808d711fea1d34799829719991c061f1830d1af248b40848d6f063235f40f183131aee01fc06182251b0e103c07b8ff502ca11dc0d98f6287c708946c383c5021235bc01080051fc213146b880d303ba03bc666816d044a361c0068d81021235bc20780f71fea1ca4040845f1b0635fc2bd8486878b008400280d5113508961128d75021235bc0f2800d1b02103c6b58d791af648b414b828f078a33346b9803500e21b345b587ad0e5e17248e643c5852e36242328ccc844b08946b887011af200346c083c51b1617440848d6f081e35ec1f180dd0f1d0f8e0f28526844b1c046bc83e3021235bc0028225071631d46be43e3821235bc1879224844b0f146c587011af206c4112830f0d4635f2112c7011af203c40068d81078a362c2e881091ade07942078021000a0e2c3ec8d7d1af6360c1ee8753044a059439643c58e0235e40848d6f03ca103c07b800506221c142e98ff5173205941c58d711afa0f8c07883c5036208922e9c029004e01fc0408d770ba6360a5ccc7011af20c4438281091ade079420780f71fea05b4799878f853e333239fc5d10a4d1c0691681091ade07940068d81081e176690585268ba7133416781b9091d149e80b873f08a505666ba81091ade043e18e9224801b2d5c5aa8701001a35d4086810f0dcd00362938ccd0e0217240848d6f071600346be8d7b015607940ee81591b0e35c41ef83cb1aee3ce480486c300ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ac6341913e947308f460a4a278c3641424dec5a50fcd267e31286449333186c8b849958d0646a2490c4c70029240e20b90ce919b10c4676489b8c320cf4795423b8d5a08ea44bc75316520eba42cc0571d7a09fa414c829161e189c58848298c46189458648239a3634fa40bc07d00b6035c8e948078d1215223d6c4c7103e421407980148e171c2c6c68d8e81e303c4116478f8a920404419476d9ca6387c0b68d228ea70c64145474f83e60f323a3c4f12122146c02a843d0052100c2a18c7b0a911d061de89048e7f164c1eb473d924216d239dc4210a211ce6313835e8e5b0cec68b463d89a618f2394ca550ab62112034c0691a191c3e0dd81c103ea15fa385c0831b1a386c16c8e268e130074013814c8e0b009c0158de11ac210fa381c14302621daa380c05518851b6e40386db0232047c41146db90b2045c4ca46cb872e0e02225c5650e761cf47ff86f7089602e40578212843b12ec2c9844b043a159235fcff10f19041e0838ab08d732f5479283ae8ce3091401646038c2a36522ecc103037916260268f208a83040c0f481bc8a4f01340514005800a333c29385fd0bee2c02293cccf161216bc667858888b300ac1664451832634e2227c3991265113630a826d1d5d103e0a1802e87d3170c33e838687c710cc29043158b56205a189c61b05e50c3e014801f02950ae615c81190236225a15cc8cd022e266213bc4c11fb1002e0058dab1b3e0b4c6d342438d3a0fca11dc34507e5089607a8f6e842b33e46c8418389e244320acc5692121031e31085f50c8902fe35691228177105c2388aee816f0bcc056c4172111023e13b8149070d01ce0168f490bd9019e34e80659fc612c2010c69520a1005618e90da801f038418a400d87720ef4414400b80163aec16b8e8480170b6416a8e82800f0c443298350800b2edc6958bbf150d000e3e08df48003002c6ba8d6b001635d40078d6f011e33340028d7102da000405d800701aa35e417b80031aee36046c48b29144e17246c18f831f2d002e0008007017e090a002c0f3000d000e00082f71aee0bf46c582f9166a35d2000c00701e60004047800b1b0635c40ac8d81001e35bc66680051aea000c3619011201242d42e492150e99002e0078d6f097212dc00540039ae200146ba800f1ade023c666816d000e00040ac8d8101aa01b403380031afe3d9c2e480c71275001690c800f1ade023c666816d004235e400380d5018600145b186c30d962d8438c80151aee33740068d7c802b1b2c38c80211af200040ac8d81000e035459a8d8b1b12190c61e8b2507a20052010c0f5000d002e0108d8a8003002c0078d6f000e023c666800102da35ec6b883df103900be1b183868003060c000400d846a0ae2000c00b000235d403980651af2001c06a808f199a016c7e4802f006e00d40068d7e80e701fc6bb83ab129900060078d6f000e023c666800102da4872000c00b001e35bc0478ccd00e60f4400086c9016e1be46b881dd039a1ae2000c00701aa023c666806d0306000405640b787be35ea039c00b001e35bc0038073016e02b20c1c007001e35bc05bc1dd243902b60568d79001e35bc047899f199902b60058d7b07ba0194039c07f240101960078d6f000e03c46b881dd01aa023c666805b23a1002e0078d6f1afa2ea4817800f1ade35f45d4800f1ade35f40f1808f199a016c00380d500161cc436180671afe01940178035001b35cc11d8007018602fc0478ccd001a0a2c2e4802d13c2100c6c18d8116963622032c00f1ade35f40f1808f199a016c00380d50016003400280651f91019e0478ccd006e019a005cd7d001e35bc0058d73071634b46ba4067800e03540478ccd001a0014036806581e602b2005c007243a023c666800b001e35bc00380d502da47ba007c00701ea003c6c085331b0a023c666806508da3622032c00f1b0214cc0478ccd1af20fa437b800f1b0214f46c385331b0a35e40478ccd000e03540798d7102ee07842c9821507a20f4c00ac81d1af9003e6bc80651aea0be403386c31ffe4024007920b179e0054227400f80ce1b0c6bc80651aea0be40478ccd08c63614905852f001e361a033c08f199a001c06a800d000a058c0b289bd00e90196006800502c6001c061808f000a2d5c5aa80651b0214cc29c85410a7a09146c38d1f1b161a8c0798d7d17f606a2032c165000e03540478ccd00ca1b0c90f807480cb05946bc800701aa023c6668fff1af61c3c147878d1ae6360c5b1844d0b92337c7cb400f89763ffc00380d5011e333402d8453001e03cc2938730800f01940038d8100d201cc0338d7505f2023c666922d00b6001426180b71b12034c18b8d7700fe060c81f91cb0fea17247c88f671afd060e05b80071b0201a4261800501a60c746be81e303ce463205bc067000e36040398d8b016e35f40328d7505f2023c666922d071635bc299853d1b0a361c0f38d8908da30c205bc0071b02130c032808f199a00143a38d8880cb488c05b8d8700ce35d40328f791afa001c6c08069187502de0338d7500ca3de46be80071b0201a400284bf096e362c6c1831d20390196006800502c602e40038d81011e3334039922d02ca14cc29e8d851b0e12fc6c58d8908da1c2c1f48d7d0dee35ec0c182251ae1001e03280b9000d01960478ccd00e648b40338d7505f2) (ReplayFast.packedGroup 6 0xe54659914b04d60cf47c1814305561a7410b8b8aa2e31684542516b8d1e459e2a7913ea2ab473c8db513f8d5216041c6838f0d4e0a040ab913d8c3e37ca88ac3b9077a2702886c97b1f66245a87dc39b0f5943a61d88e02a1cb319434750e1987e277286ecb350109436e7d98980a06f0e6c81b50d1829204d485dc4f10fd542367a4851c900722fc40185611169319653d8c6514d50cfe199833f01a53db60618f6ca113428428e852309ee13d421e8051155541de6ea83f6a0b7051c79e505989023632824c3631e2d40ee7a7843ca05f17e4425856114e140961439188a0430a9c80b82a2a03b0a9c151804b202f03b45c54faf81824132742cfaf13b90b9e03d82e705491c26384838685630d2415840e781ce029a00cc0191d09389e00c8e2699eb006467a477780321dda617c019185d384e00c8e128a0300642804e1b8032386a757c0191d5d2f3e00c8bce9b1300646c44d77803235da67ec01919f92d6e00c8b5a9243006449047ad80321eb2059c01901651c1600c8704820f0064083476b80321daa3f5c0190fd51c0e00c87028e5b0064396501580324072670c01919c1043e00c810e802b006400a4073803201ca5c1c0191705396e00c8e5a856300641585009803245aa7f9c01921c1219600c88648e6b006439a438580320e126abc0191aad306600c8c18955b006455649e18032278213ec01904f921ee00c887a931300644c44a1d803228724cec0191339265e00c89968b0f00642c34af980322be26b0c0191ac11df600c877c9f8300647e04fe180324372694c0191a510d1e00c83469fb300647f04c3b803230ea627c019189d0cee00c833a9eb300647ac4f5b80323d6a069c01901a500b600c802c9e9300647a44fd186c60e6485e4889a14e44d412781111e422224861470d84d632cc017870d10893f3e798854c8fb3006486187d915dd381e703868e9f9320443e049cf939e2772703ce0714d53f0e156882c9f6f095c39e4f83872a0cf41358f829f5f27542fc89da9f3f1a1c7a84f978c36027c1784b899712191a7c7ca110bf2284a7c1d14b05563e241fc4f798152455402685209eef0e6459840c994ba032453d4f638ad24282721c12d06e300641b84ac186420e6c1f849e38032278a555d08103b125d6215851a8f9f00640a18aaa80331f3c00c89751c851f0e1fe8424803300643e7427984f21864560401980321f0a4bacf5712e91d9e3099050803315a400c87669ebf059c1c740bf8c2602fa799c1470a413cae30c90509e2f09ac82d4ea79e3a3a9c2e78f169e53046c7ae41a18ad20682790c09f062502ae055806e8033050400c4f19828e148433f83829e2718447b546218c421912163c681075a0b1a75ec5691d793bae8e38a729d9b0e6c7db4ebf90523c7275ec141217619fc28e4c2f89aa30ba75dcf1d1e3218147644eaf8d061a544c58e5a9d0b1a140828517179d3a0e34f869b0cb139ee4a682ec91a328142fd89dc8583234458382c1162139ae34d83f89caf2b842c18af28ce30224000406388063d7c5f1804b0522018c22b84031ca2177c8cf84f10ad2395c0978671202a28ea72bd0911ca310fc21d8e2b8c2e4682713cf490a413876211849a9a5f2bcc5848b071a5e2b8225ec061097a40ea70dccfd0a3d386628480410851385671983d31c55384e34986810a03140427f802c9a7f39f473d85d11cad336666c8d3e9beb13342444df39eee21aa6ebc1f3075247a26dec0df234e3e42612c0c1184936be12590749b573cbc76686051e5135e66bc8f769b4f155c2a989129b3f13e42a34825800a3c12404c2b91012047c4124d9d9b5e00026bfc06f1afe1b0a6c8c03301ba05cc0364d8f80fe0bdc81f4d8d81ea13826c5cccd1f861e326c4c67f09ea13dc2c3905a9b0f04440ac4d858ede40848244d8384920baa6c0c4c709c135fe80887a29afb09bc1a086b71af730c41794d799ca2463a2b7c3bd0add35de130826d00590916122836d0dcd35d66ba91930232045c4cd4d7590be202c08f88269ae719f443547499d4a1d247644d7187660e922b8ce150ae135be31186089ad710742a885110b36071c24d4d5386ae44f269dcdd7175a3862698caf712522bea51aca3523be27da696cce50a4134ae4c681171189346e18283011d15006600c91a49a332bf46ce88ee9a2b09bc35b4d0d876a410a683c67d0ce619e433f8249129a30542f14cfd825e04fc016492181e6248267cc6851be53376242917e8657036c195407581be01d2667c1ef045918fe308863e99571a546554ccd896a46ca301c6ad0c050c563448314969f064c5a7400781ea001a12ec1eb04b932ce1cc919c994b035c7cf4ca3868a383a64bc6891aa531ee0b587a698eb185468a454183a21502621c1f11f9d30f63368675045e179c26886931f2a38dc05e4c3181d2475247ac06311e928fe07c8a3e983313e487d4c078c324232600c4c3171d2fee70982a897ab03947c74bd389e23ea45e8c57f03790fb607283ec979f014c7d74bc984360fc25dbc1911a710bfe26082fe9753012c5f18f130956413c137843d0872101c82b43e587ca1a825ccc57b1ef92dae18b904696c7036c868808a96b70514099876a96af05040ac4b558bde29f25a5c3c71dd52d1e2fa899e966b1854828499993320212580c34904420fe23d6c7ad16fd)) (q (ReplayFast.packedGroup 6 0x20ac4884545871e1d5c4b989af071e1d5c4b983550b1e23ec8d084170c2e151452289110d1e433c4fe88408a8b105c4b98545122120ae86788b28a8b29143478375219e126c42087c10222020c2a247578eae0e3c2ff909915750e3e2c7885704e60e3c87a89bb10ae163c2d2868311f6468434c861715861a3c2ad844f105635c44184ac39bc200bc1b1840f14110e3e42b858f04e643d442b858f11f6468430b8de11f320e3c34783990f8126ee42b858f04e62b0c42b858f11f6105c1ca8933071226ec82b49d3a312274a561c8570b1e09cc42b90f5072a163c47d91a10c2e37847cc838f882e2cc41c083890cfe044402a89e10fca144473c838e943709cc71549fd86860f8452480851bda273a4c9c14f0001215e34788571906155c5248343010a344c4e748578d1e163c64189af0aae154c47d841723c63d723abc58f0dfa09cc34787570a9e0f84641835513f91d5e2c786110d0647742c786fd04e61a3c2c786fd049e1d5c641458f8b1e264c3478a1b064e17fc42b8557140e2b0a50dc7c10bfa15c4503c68704d63f441cc8cc51a0e0e024c9c8550b1e1a3c50389930ae217fc2ab8ac29327281c2a790fb14360ee475983b90a9e264a50dca1b0aae282a503cfd9140e320a7ecc5fd0ae243ec1f0458f8b1e215642a868e941f161c01749f781860a243ae458f8b1e1ca409d85fd156a1a3a3dbd14513ed1ca61cc86870d2a0d8c5988f3d04c609c4096876b1411163e3db868f0b1e215c394458f901e3ecc2c747b7941e0ec4347854f0f6e3f64759ceb312f13f662a783b11327155c4c98eb386aa44fa3dbc5fd0f6e15c409d8d0590221a241cd83c106961ab41fc8ecd10f618cc5008457062a425c33d86131a0a3f642a6858d1d65283e50791670d1e163c4078fb30e51459e50785fd0d1e215e2b1855710ad283e347918b0ae2380c3db89791416281e1aa83b922cd1ede641854f06aa27f450389070f6e283a8c5c54f0bfa17fc2ab899315860d5470189fd140d44f63b585e293fb0ee489f49db8c66115c2f24989885e26224b6c9fd0bee276a4aec95d0bfe25b2630c6830b7644f248cc5f70be62462425cc6110953586216848299d704140a649b78c2e35824bfc97f0be633aa4bfc97f0bee26da6c0c2731b01170e2e1851b09ea13dc8c245018a0215fa8c2c27504ca00b28bed1a113e209d401645c38b8619ec28d4d818b860fa42d385a90e1925c66638d80910f23c44b890cf110d299e3e386830b7e19ec33a866f14cd0e861d080bca2d7151c0fd8a5ea2d329b48aac77f14ad104e2ab8412a27b144c3404e559caa092a7d8cf7f1f61443e3e385bf0cf616a470d51038b8e170421b8b82a1d31ab455850d1805a2e0c21691ac9ac3171c2168d60a11315a40c14d798b4e35e26acc5fd1ab1415e0888510a05f02cc1524fc986961ab449083f89f2713c42a64f8f8d5a090c32c4a018c662802742c6ad067645a40694cb980a207621d0c3a11971382e530802c9b0f0b141764d658cf616ac28e870d82921c325adcb5b0a3a146c2158cfc96b713d47a48cfd0866148a56ec1170406374253cc7cf03b1294633d85d70a99163e2c78a5094c3440c28e483d907a2982503ca070bfa286a538cbe30549299e5e7852092cf015c6b248c7918e259a530c9770bfa2692528c9730bfa264a44ec1fb01a51c3609a802c8bf33e9c50545718d1a2274422870d000a27442b883550bf245f452d8a51117a44dc1ba8d87109529462fc917d205e296a4e8c3951e7a0d8c7c9826304e21a1c34a810714121fac3818135025a2742504c10715b9275627d87ea93a30d8c7c98395138309c479e81030299247604c843c922b0e6c2b5489d913a1c32432c87b10c92276347832718ca3af447389788e1b1c343468005122a3e3c44e8570922b282c4bc889d87720d548b5470d8e1a282c7c7868c8e1b211438683b9113a1a3470585f91f4e29c2480c20322ad22761dc8a790d1a22748768914913b00141b186870d2a3f44135868f005e43448aa470d908a1c3434685f91f1e22740da8a66913b0ee42fc8d9714e11f5e13580848e1b282c386897906aa0ee4346916b00091c363eb884514160ee452a870d036a2982386ca7921da1c3448a48459d0a04ec4ee8561108a459430f8b7e908b2a148a2891a90870ef46cb45618276284c6b889dc871f2474528438da12e184c5c7413b9d0a04ec1c6868f208a27544e9856110563af44a98fb31202180c4e890e91b2d0e3634789cf064e0d741de854f108a0e3c1c690630d521a9c0ab82811086295a422c35d077a153c2a9838f071a418c35486a702ae0a0453688438b0244f209dc13b222a41144e0889d1f4e274a420d10f116504ee4218e850d5a2824347854f16b615847e48845108204ec82b90890cee1d9a420c3bd0ac2153c848814710363ecc6cb880d0c0621027e4cfa910552d6e4e98a6b06ba0ef4831909114da0e343538b5b0502187c4354a099d0a210c7e4868e908746148c5884314123ea47ab883090871a3c7d4854f212204440a3918d108646d42c988a0a31b477c1fa8976908b3ea4422518ba30a274c7d491899eae20aa8c2d1851ae20f843475185939e1a3a8bfc3bd22fd3a16742904513b945fe6cb8a729d0b1a348228e84a05f3ea4817868ea2fb17e47c1cf010d1d2e263118b88842f) (q (ReplayFast.packedGroup 6 0x5c474813b15e90e3e8798870827717fc2fb813b154635ac8678ac9082e360209dc5ff0bee09cc873843121ea2b22051c0170276028c30889f104e63a0433d85a71ed60e3c38687dc871f169c33e87bd070d0e165368f57108d0d0e7bf87348277005c051838f0685028e00b80a302760d8c0478775136229b47ab88471f4a4552051c017070a028c3088273155a3a0433e8a8c8ac71854662826b06822ca417982a505460e6403d4385870a005c05182730c224574881438f8c2610c484d86b7026a299a1c2c08f070a0e3c00b834384e63a0433e8342871f17dc2fe8abf11c22a746b58d58870b184c0518017086a27c4868836706870e1442a41219096153c2c74017802e048404788e712fd04860908563011e25ec2f78979002e18444f887c712ee3d5c2a2881a8243158c00b8685011e0e3c090805902761dd460483550b861cfa090c0170242005c2b1808f0eea18cc1a1438f871e12641c78563011e1efc2f790e521f617e23dfc35511721cfc89b90fb108d1dd60478b5514ed1cfe5368a0d0ca31cfc3474121918219ec09090a6871f0d542b180170eea18443e3808f071e22ec89b865113e21a3c424802d0a9e05748538d7902410e3e1aa80170b860e3a3bfc4e50a391dd61c785ef0ac6005c53b863386aa170e8a384e511810e3e2b18017011e29f448b88b906aa0d0c308838f14961a3c2a783750222045c850884714c6443c23a84171b750e3e0478563071e0d0a2b1c08f0b8617dc2b145c391ce005a1c7c895002d028e04790991ab1005e047801701460e3c2b8897f06d609bc6c9855308e60c8419e85c30be62a0c5088e6f1b91170e04786c7141911ce30c84728b1f05746bc438f8146023c1c7858f14ae17bc02c8a548b1f0164047858f0bde381a2c7c77f14d90e3e00b80a3011e0e3c52b85ef14aa126630a8d7c871f005c30a80a3011e45a42f78341071e381a239cf2105e6026424c438f9c1a09bc6bd4017871e021400b41cb94fe245c0e58a0c8687443453a40178d1e320c051868f0a9e023c52487c1068621048b48fb306aa168c2f98327228e0dd489d80fd023a296c3dd87bf214e093c1288e811af2055c0ae8391136e1734522860908ea11cc00b4563a132269a2a9c8b90be622f2209c96d0be6275a1c7c08f014604ec3478a491906273c3e08343071e31441f0881106d63c042a985f314d90e3e15a8c8306aa21048b49119227617cc2d183b314b6182c13683e086d7295c2f98a5a84db187c75440a3811e17dc209868e811f09b41b5838f0146448409d8363011e1a54135915d105509b61b587ff04d9123e24789d884db0e3c051836b0ae204ec2b1868904da204c30f824f214e3724463456381460dac2b8838f02762dfc569861f0c662e3c76d8d2686d7028c1c7858f0ae20dac2b182731019158e051858f0eea0dac042838f09e23ea44e988c1159a23c46f6895c86d7170c347854f0146163c2b8838f0ac61a542d2868909e233e47ce898b06d610dc217802c901b267447d4775871e028c2c7857110620e3c3ba80a30b1e13c47d488c110363d5c4d54775871e028c2c785711062170e051858f071e15c4347854f0b86028c2c7838f0ae20e4c20b888711ce0e3a2c7c58f0dfa09cc2c780a3071e1bf41278ced086e18443e385a5214e2b3447891450d1213c475789528b1f028c09d8695071e0214347854f0b1e17e43ba880386c633e42d68d648bf3282c1dc85f88eeb028c3ba88030e7f46541dc873e9007244c7d989768eeb241c7d988c68bf322dc2fc8a6a8b1f1a3c051813b010a163c632880313a220f47d991391019163e051813b1a0a380a2b1c5a504e6360421b842f132e28743868287049a3d4c43543938b4a1dd2051c3930ffe0e4c1c785a50eea028c2ff868f08ce158c2ae858f10cd213e139899d1b01113e139844e9063360468e8fb9085e0d94386458f927a2a647d490cf11b9028e2c787ff0145123e07482ee8147163c051826b0b1e028c1c7915d091e1a541b1808f10571a1485d448f8b1e028c30a8341198a281c179894d00f60a92051c48f0b1e028c1c7826d0b1e0e3c34a861523c109b6344881304da0984278869506821a1418a8d771cb615141ce882b087a040c290482b93ee1a2426b8c2f0eba05840fa8a5090270d0430a82ed05e60b144098fa90ad21d5c3f887470555204e1ce807b0555123e2fe858f01460d0430a838f091e093c347855d134a30fc4f747578ad22d6a2a2ccfd02b1123e176894d05460a941ce8239833a064484840a38b1e1ab41c7868511c6163c3d68b7f071e1d5c14786330c06325c24780a30a8a1a3a051c58f0f5a2dfc31a828f0c660d14356838f07a21854130829d04da0b3c17780e901463a143b38941017a1d5448589c504722dbc5a9475796fe18cc6518c7501d2136c569809d129a34822c7c393071e1a3c2a7858f19da10dc30887c70b4a1bf434484f114023abc54583c7017a006428e458f872633b420b838f0b4a1dd402c83d10b1e1a3c2b1855d1026213c867888e8b1f0e4c1c786fd09e215a428e86110f8e04bc8c24393872617f43ab858f0d1d1d5e5ab838e8b1f158c2ae886287270e3c2fe868f0aba0e4a2a2c55d0ac617f47d48862871f163c3ff858f0a8a09cc1c7844f10a90e3e2a2838f0eae163c2d2824704e6468430b8a45082e) (ReplayFast.packedGroup 6 0x45e4033822512f5143e2b587c11e090f8e1ca867f0ce60d9c1b18365106617042f98cdd0a1e0aa45fd8753019a03441f1450f8ce619fc2878273000a0e54112879f0a86153c345878f90523c2a287c395149a292a096c395025a14141a5914f13a207b480582a887c70fc42c887a0825b0dc41ca83e304c609c4096838312e2143a096c6890d0e0df408387eb025a15ac3c743e393a21a241ca8389070219fc1b38821106629241f183370c7a143a1f1c2a107e20a24854437187c6088c2788ebd072a1a1c1b888ad0a622fb409a890b13ae2f3c1be8cae93af3af41ca838106ca275c526c33714a1242e22a8a4c87c7088c05f8ebd072a0dc44568bed026a242c1f182630b0e275c19b8349184a3dbc0b190151f2619bc7fc43e3872a0dc445684f11d7a0e0433e836507c6105482c89d692173af4111839506e222b405f84f113a229344a984150902363448589a68447088c26c4a4994921532528c381054e0d941454a4d92a633e41b383650e11292e1ca82aa90433dc44104a4982fe150a111c34b04451e8650c83830cfe19cc3d04a1982f23dc42a542238d5a0e541fc8a1907e6088c48c8b8e84471ab41fc82231e7a063c0bc8a45985628b64e1854a94331ab41ca83f307f207b44d28a19079d1d860bc876102c528661ca89d1071d1ece0ee8fdd0f65284681187c1163109a61348029091928368dd856b0e6a0e1a505c519118525de69d817302da3732440c8811a6a3fdc4bb480f92c22754016412781f2049c3704559901e24c42ac8818941300a421f491189de2442503c1a300f5280e59883ce8c6f051c31b40878272021a490c3f912420fca500cc5b055517665d68d008147028c2ec497392e63c124fec69d1fca090a4ebc2a917f61d4c4eb49f7a08a280a4f7c8770bf621ba4ebc9a507e1274e7378c66929328744a441719d3605c470f49cf8ae221324e0c9c10b9a173c77d49c19d2e172c75049119f120e221cbc055087d0e361cb86ad053624441fc83f31e7a086c490838d01a20f3a4ddce7f1b420b5c74549a7934e0fc21d2c3a5140526ae2888ace829b00a400f814c934b030c4d249a7923230947dd84e0934b0334113499d8c2e10b48524997898636324c5c93122de25124bfc033006200024bdc2a90ea60fca4bccd671a6e18146b649779a6a35a24b9cef91a8d25b65f38b8b02920e22456c5190c6f10ac45643718c6e146c28e842b026a0f8c1b8495d8862136228ac68706c63cf428a89538cfa16ac2d689498e1a0e0a4a0d039129124f615a8930924f363422483f892330344802491790524592489c41d219d24460c6912492173e3422445158a2a1a02483c4210b67142c32d85b291e31a4c4ca45e98bd210c430b8e5915aa013c71390651fc523a67908f97061648da473c41711b923862f4843120ca09ec71341559976055246ec5691921235e5ea81a8918f0d1c89880d291832e0c78448bd84e63dda21bc43717063a0245dc431213d22de01583411aee18546c348b390823d644db48ad87c60e0a44ac41723d90e8e15683a2911f169467c488788aa20ce2b5883290e33c64217827890cf3df4125485d8ffe09bc30c8e7505d920265828dd315fd0ae640482b910b9218e6c48f329073093c80e4805900a370c41c8a2c87c719fc1f145c386c6170a42bc5a51af1215634a90dc909719bc52848498cd6341a423c0f3199d21062d38d608bdb13d42f6483d883a1252382c01d0e0920c607092129057037c5ba481b81e62b7a13ec81b143109e613e8278900b22b4402820d11ad206e5248da70aba249a409c149105520364498f1e90073c546a8845f1e1d1f7617987dd05e11f967cb8f210fbb0ccc16747358cfe0dec39a47cf84e244223dfcfb505451ef634a88028eeb098c138837f211901a634380690fd51d3e138805507111cfe33f87358bda0f8a384c70d0b0e0e221c2c02908aa0e121f1c3650e1a0f8c50e470393822cc22f9c399143a17ca31bc3950cfe13dc27a83708c67005c346424d850e09322fcc289025618f472f45f39aae009c1b845ef8b563fe2172c2e5218d170e1cc8e431e791706138910a849b0b14126455b8ab63d222c7c111213d156e16290248aa71c0c5044413813211321f4ce7b05490e3e1a582ab055218dc18d83191f1d05560aa8382848f09e41388263048d0e1627d883286d719fc1b3883284f30e041c481431439091e3e78a1d0705073e06180c1018a08841e7872c83971d3c09dc3631662411c1d740a3819a0b24051412186ca1c22051c3c31a1d023e33f857e802f023c00b80a3000a04ec090861910f209e488b8f6b073219f42d3841710964274088870d06d6156c2884121811e028c09d8017000a0484227884b109e424c1b54121814604ec0478553039617cc48c80a30276023c00b8121149a0224541800504e6091c5088ded08262cc401783990222212c10181ce848f04ec00b808f014600144188f8306d5048600282730c2e439c4db84310b820dac34790930241072e047813b0146154c002801714fa245c0e58a4b04e60e1484a8399219e11c423a8b31082e298c12383e90cf61f920e5c13b0146023c00b800504e626dc1b38fb9039504ee04780a3000a005c2ff85f7027609e41cc838e8277023c05185ff0bee005c002813b089e0e3a09dc5ff014617dc0478949000a)))) (q (q (ReplayFast.packedGroup 6 0xd8c34a868722f22eac52480670396030c35086131edd17de2fb85fd157d01e62fc813d1e7a021c0bd8079032629122fcc13d010e170c015836309b21ca444b80491fa20aa419c81ca8713465451041558c462b4209ec13d2296021c13590bd06ca19cc33f87cf02aa0e242fc8341198a253416782a1019a064c0bd8a5e8bf304f485e867902aa01243578f9e8a2b001475f450f938e0e94287873a883b145420e8ac486bb271c319835c8baf18cc414897d0d4d143e4be855707490f662dc90f105810e961dc892c870318cc4148dc914790d764fc8b0706ba175a09ec13d04e209cc131824f0092143c04385610c6625f40aa8381071333746ab4381874a04b46f88abd1566210c4f341559efe055209ec3810cfa0d4c1c481110092143c09e8e810ac218cc4be83d9074a175c39d827d0aa245144f9441d883a10845504515883e1084548413d87020d941a98087071204f428786330a2a13644ce8d568a2b01244be85148be7451458345d793f244644a243d987b224c228ac561042e27dc09685fb131645bc1ec450f96ae021a282c875105e21dc8628818840708141018a3089033b2476c82d51b6910464348209107507060e089ee87b32b3c88c89e686fb07ac3b042e58c6625f20e0c5ff0bfa21b2076c45f1ccd021e07690bd0cf209ac33f83630ce6021c46d90bd0cf201243578f9f09b103b6076870301da070402486330f820f1c4be8ee884f3241c899885a838315ac076c0490c6608a407682791e7a072c0888e17018625b40e08215101621a43da883a838301241b181cb1662030c4b6833904c6070444b82a884f30124114827904c609c44a4802905ca0e0c2f6835306fa3dfc0b180a319cd0df6319800d103220bc88c887485cb09e41be826304e2252413980ed009208a43438d39037e316c1ec884500520f1c31989d505ca208c40c882f10de21d443982b50fbd0f66014816313aa03345fd42e5801a0e54172427981da028c1c086790d0e2802076c04901da072c111c0c320f9070634a86890a2903b607680a381de028a076c0ed04c609c44a480291e92088c0e0909f13c21e72111c04901da09cc131827107b209e4344822284f303b41be804904e6098c13883d91e9209e4111c2290446001417242798d0e254c13c43d9929200a4612816281db0e048ae867f0ce60d9438480ed10a6146a111c00d0c662064405887710d220ec10483d881db0e041b2915d0e120e240a480ed0146331c1b2831501860a2c81040ed87020d948ae870907120e04155867f0a3219f426c899704463632043c687014601ec07680c3010d0f8e88a8ee8872b27242f889c6871b0334060835086e3349418c8fd483af075c25843498bf20c5219bc84b101d0b966a38e6d02da38e213cc8350d01088e2408414842f254458891451409028e5f38b8b008e0e22024c3950091021e91b82ea8093028c02480a3010e085c10f8cff12660a6c4d34217848e007c04389111716030c060834907e2280c3eb83ce814714140438f8912220e341c44049810e028c14d8049042e3cf41c1867f0ce62cfc4d38f751ee6152210bc0871a7201e40c9817b167e3dbc2a540a38702021c1c48047143a0d94339867f1f122cc405182a307e21d4c18c8d25079e11547e940a38702021c1c4804701da2e2c0c9817b1ede2362043c3950146021c33c84110706051c2b58a10810f021c10b80a2810f028c0438059010e1da405180870446074468e4223872a269c0518395010e09e400f80291eb622cc111813912660b940ec422381460e544388143066e09cc528414380521a24443408781460e540a180870d5a0fcc1fc8221010a246400a91970cb1021e051808501460e540438383028e050c4d384491672130c50c40878286028c1ca83630446087c09c8933010e067c1f881d902be14bc02783cf143a27ac0618f4d090a0292111c36506ce19cc33f80a3072a088c41984d909860f8c270844908aa03a453c422381460e5478c863709b1050e1a583710a1e088c05183950706050c09884110d0e091c4ea87c10ad62092111c3710a1e088a2e0ccd91c650b7e16f894284470df41b1836701460e5419b834904e2088c10f819f02be076406982e522ee070a287c0a3072a051c78c905b07061d3c31b843d080a0cdc1a4836705ca3064555437186960e540518381131e24cc1c4813104450b7e3db8b04844719cc33f8997106504ee4a285fb12a102fe46889f881470e5441a8223017e028a096d04513f1028e0518371044604b409d82de87c742d42618f67124e138434e80e909610b7e85a8395149609cc135826304e22ef4033897a8277028c1ca845502760e241c183670b0d04ee051812d072a1a1c155805306fa098c40785d7055104b64cb80a384460dc405186ad0c2633dc1ca8505229e07b409d8f3d070619fc3398367106604b43d0413b943213547c0412d92321642051c371025a088c1ca83e307060e047dc805304c6001428785f30b82028c1548bfb112e1d4c0688cdd07e23e043d040a3872a0f8c1c0838300a63ee4002850f0be6098c08390bd066e0d2416f813b014645dc43d42df86920cdc3378005072a211416f8c250f3e405420a841712e604442a7868b19b626aa2e0c39504460dc409683e307020e0c0298fb9000a143c2f98263020e42f434387011492) (ReplayFast.packedGroup 6 0x4c434a836793aa39421b2c0490c6600343ff890f04e623ec50d8633142e240c458435d84d600bc1b18049101a030c199860705d60754293434f850a20321a4c90111d50c9e4029157146d0b9e3198c5884f3411c4064087810e04ac4d9863d20ea06f2116c28909c620320e5c13d10dd069e4678a211202217a083c0d1020e21f20a4c70b02d2334a0a1ce411c8e117c681413b90ea188c43b411990de108442f400d80ce01240068119053a02fc0d34119801a01240d3868700921abc08c899909b104660248067073200340028e170c6608a411788291cfa35b4725816d00d31044405400d80ce0e640248069053a0a5c006807b176e0e1c6b981d902563b4a006c04900ce0e64034829d052e02fc006915d176e0e1c33f8365192e00b40258520801b08a42b083c70f8215ac0068e711e3620140a48278817f2edc017406980ce012435783990d0e050c0e583c70ac204640a388631b12408c70b86890c6625f439b86a1017e339460b861d1e2e212403481d9229a24340f4833e80d309ac033839901320b9c0168069069102fe34380490d5e1cdc35083990d12362443181470b921de4506873f1f3e128c257877d05320a3c83781d9035608b46638505064e0b0405f813b056a379c71481691a650c9e75d834e842f25dc2ec8cf0829307042ff85fd146a2bc208cc1cb02861a242788149042e0d9c08c42798bf6346210bc049078e18cc4be87370ac233e42ce85ad0b561c341c3824f04d60d7419385b48293050c0338399042e01240e583c70d5e18cc4be873720a205242548bec842f136402481cb00ce050c3ba837a8397050c0e590490109072e1b186950286019c02483990396153c67c85ad0b5618cc386802f049e085c8f6841707b1085e402859b15e5072e3de8142829b1c34507414380ce012435783990d0e1f042b584d9163205341e385611ea218cc0a1897d042e17ec0e5414d80ce0e6426c80490d5e1a1c4cc814d06fe093c114856b0f8218cc70b838919de070413c886e829b019c02486af07321f042b584d90d0e26641b18b19005e05341be8e17071222044cb8c2509860a947c586e7020606f42bc8d9e8713273c2b888bf1426080c8ab437b8e6a0e1c0a4c4f1078e1a1c1bd8135029218cc4be87370fd50e0e40183831a961194786438388d611746a6437d829a0e5a1b5c9a91715069e1178633078e069a1a7c4810e9100362b783a5001a143a193c5fd208a234216fc9f9056a2512123c96b0961072e2b587c11e35069e4be851482333d2c38787591f9d003608c800c8183030455540ed9a1603b473240c1814a03040e1408781a238dc4af4067810e0d8c03390bd0109041e06889f4810f019c1238107010e42f466288490ac5021e0248067020e01642b080870c6625f41e381a7082e0c540a181cb1322458416f41cb9e3a17c416f89fe834f00ac16680490c660f1c78c8f130ac225f40a181a7062a26440e5842105be17c478742df9296451458641cb959e189c56541a79e223b2c210836a820f021c02483c709b218cc08388410396105c28a89c9138e069c2f891148397021c26c806706fa041c02483c7108200ac0e5832705be0d3c77643279e3200ac0e5845900920f1c1c189d3064e10847878ec70be217ec4a08b0a870701241e38eec86fb019c78c84d91082041c0249115138e0e944e48421072a457a1b5cacf127a279a1a7c623101228ca193ce611ce5072e13587e4834f271c8af89c8820f021c18a40a38b9a172c751408780920f1c0338087014602f40e58247034e041a0e5c067048e021c22a917b1855041e22a822e8147102c123408780920f1c04380a3017a041c0d3c6130c9e448a0a1c9f90be6251209ec5110a0e142a083c049078e028c05e8067010e1abc891822f020e12bc09e90bf027219fc339867d06ce2aac2bf84d31c7904f603380870c6e091c2038142820f019c2f782468147019c0248087048e18cc242861f0d01021e03380a3089e42fc04381070cfa19fc20a8246820f3ea421c40a38092019c09e84d920461f0402c81070872028c440413d80ce091c09e826b131e15aa09ec13d0052019c024856b028e3c646c48383034e19cc2a6917b03ea413411681d8827b136430f85ab0279069e1be81631f5e076209ec04900ce18cc4be83c70ad61a2402c8147131e179c70b82910b8221d440c882f1bb621ba043c067010e04e46598247003e13348568b8f03b1021e3439173099a019c1238087027a19b4344822f0c9e1934350413d803e00ac709848a810f19cc043836a820f0f1c1f1408780ce091c2028f190ad5019e09e83630d2a1a1c04385c300ce32bc20685f900523f4402481cb019a06f429d857e80f30c9c55a890880cf04f404387cf1e7a170c2fc807902220d3c7e8804900ce19bc7fc8417020e064c0bd854b0b021f5431985110711041e02480870f9e04f47e885c300f2019c79e802b020e17e4014852d0bee06f42bf853f034e3db40e545f783ea1eba296c5f9027a021c2e180490f9e3f4403c80670cde3fe420b86871e7a00ac083802906c61a543f5854f0a5a2f44024813d010e3cf408888bd069e06dc33c868b0a2217dc52b90b314a919e628886788d031a946e489248cf32af41c48583156517e603c813d010e170c0148fd1009212140e580cd0379019e79e802b020e)) (q (ReplayFast.packedGroup 6 0x19e45528ad3208a27fa33cc6710cf223ac24884150d5a1a045818611227221cc1cd834b13b203bc1c746818d02107c5404681929619e486788ea882b19e42808415001a26e44a588eb154a022424d84170da91056280867911d61a04581800d1372105436ad13911ba21ca340c5010cf223ac00689b92272422443945018ce219e428091348cf3252c5868085228a27fa305c7e90c1519ce60480848ce300344dc463d8c6635d231bc00d15990abe36a84b70102036455c86dd042209441578f2305b51896262889c8c3b146482f44cd92de39dc44c41498a2610fa033c149099a019a2ffc01d216d032e22285ff052a0a6c4e08e891d3e032c78545ff9a92172c6a345f99706120a001c56b000517de0028df68be713d447e45ef8e5a088406945e98bd2005c54345e98d1a2a1a2edd0f7150109ee13d8267005917664bf806e8baf0ef441744f780c2020425a903e82a307640818150805f428428e852309ee00ba165c08505951756042906e8ba308f4006827e8b8733541278b7f1702328a2dac675222d16b61e380bc8b57206415a882e87d34244088800d135a16ac46f8e0107d116ae2d684f10a36105c0c18af3070e00344d685b50b563bac8b68afa87d30714278800d135a146c20b818315e60fa42dac93f04ae43c457d43e989e2298400685ad2122052c1c3802d0a36105c0c18af30c362bec8b68eeb020e0d04227828707d2064415145ad801a26b4848812f026621a489c88de8b570d046bb8f208a7714ec29b82408b0f0ea41b6457980663fea2b7c3b9106d03c607881d88ac7006c5044561921a1122116c22d0379156e50988bf109a2b744c04553a0de1efa29fd199103114b6013801b04fd149e74b84bb1d390ae615c86250db509ae1358d2e89f713ec7fc8c930a99145643c802d04f626da078c1e901e1029e40c8851029e35d405386711015143e30889f1086a210401642e984fe37141744507826a204a282c8ed023e2b3a280cacb023e23aa27ac931023e2212267c623156d02ee8b680bb0c11091e12384d8899b00046ce82d91bc912be44281171031128e18785ec89030d2c6d844158b5e105c002841488b31de44f1444f916e00b220ac41522be252a083c10714e510568d78b768823014c13f4023858a008a207d1331599103632b82aa874b0e9486143e389861122193c33d064d0e96081905e87473fcc5bf432787360c9a1cccf150ba23a921cac25705b50e26146886a849b16b4126438789ea25d2122c00d04890df60068bf6858f41ac163424d86d209321bdc39b17910d960ec81031ba90d76356885486770cec43d83f2869f27842804137826e32e21a4c4f10ad2386a19bc8571d010c9e10f83f885cf0cf442e42df92aa2622004c33d00110afe3c38c5484f3062c2a6427390c211d442842718ad2148a135caa115c211d4583426388020afc666420d8c2a231a101c8bb0bd1072e57988e5041228da0d3c0f509b505362fd8906805f00bc555413186423cd2064c41d0191048616f8b06823313c469641078be22bda060c3b3105d02fe3b18dcf1a1205a4708404d95aa01347f140679b3a3762017c051018100360838049005e18cc4be800d00ce2bec4f99127023224fa033c107001a02fc0338119998a0ab47a34067820e0124017863312fa3eac03383990c6602fc43a9145103102fe083804900ce00bc319897d073202fa083c049005e18cc0068a41139a041c48783a31989041e4be9127139902fe7d5882e810f080c08c820d11bd00be043800d005e158a043c085005e0d8c0068067009202fc04382730c2227c4090408780ce012431980bf005e0e641b18e1704d6093c1bf826304e209e408380c309b6021c3ba8e270bda153c20b814d037204c41bd8a12826318cc19381310b7217c41a4408784521f042b581a719de021c0e5426b80ce012400680bf005e0d8c343812104d60a9434a8c5a84d72ca41a74121912e041c116902e817f0a7405f41199076080c458402f86c61a54006868702320484135841306ba154c0174121810a046600683630d2a019c1cc86870232048413583410c2a0bcc017807b009a0a942ed84cf0baa156c675412180920d8c00681190c6a203403383990d2a411c1648fa319f2048208cc00d00ce0e641b18e170d2a1a1c08c826b06821854662835d005e0bcc161807b009a16241528c2f03ea0cda116c0cd0592224a08cc11900ce01241b1822d0c660e6434a8c9710d613c4447859d0b5a1c34017824f0a42105c2db8326826318cc41d88b1146224941018596823301240338399001a0d8c1168e170ad6276c64b886b1be616b40fa80b30b2206e42c3802d005e011c152408782322132006c049001a18cc1738b111486021c1be8a050ffe45144a84087810e012431982e706fa290a043c131010d0b9e02483650bae0034024863306ca25f43ff82e70d4e188c876894e87030ab4722436580920d941c381311ba60e021b3ca85149e11d45344131801a09cc0178131109e103c1b186950d0e0d9c47d438786ca18cc043837d905237221aec2c506b90dee4268901117d0d261a48872810f0034139802f06c6019c1cc80491436169447d87ff118608b48ae808710d50d96024863314820d9451e85a30c460d8c35383b1075e0ab487e4365801a09cc01783630d0e23ec02a8365109e) (q (ReplayFast.packedGroup 6 0x348c14d8e8f09be3a8417e864316c617a416882d50ec63a2c2e88ea9114e22d432888be89bf131c60d8c1d09be12a48eb872909c1137e2638750878b03fc6ef803902d201ac0a98ca509221b0c3628fff0dc64004747805701fe377c0b484df1d421e845e08e97078a0fec0098ce908811e8675085bb142a3a643d08e9710d63d9a3d0c4010789137e263865309bd1e1e29e81a28d7f03fc6ef81690a661afa3bec49d02dd1dde4e08e9e8eeb01f407f8ddf02d21ca407c81e51fea1b8417a86e90eee41b43d88e528ed3387c157c1dd01fe377c07c805d038e00e404081690e521e8c37490191f0a41b437186f70f62049409184910926140c74a804b0876270c1fd8e9d055e1aea3a5c0ff1bbe12843a58da10da641b403e80d920321da4299876c8ed303fc6ef87690a5e1db63d18e1e8ed33a5c03080ff1bbe05a43948e9d0a4e078483386e105ea387c0f890148ec303fc6c88dde8ea31ca426d474d8e923a523a5c0ff1bbe124425087b11b411d26202804b1a211bae07086ea8d7f1e9c70f46b39d3616462338e9e8a8300dc15d450d84763a6a10ecc311b41063e75082fd1d1d054e65280d7191104e63598e9e81ff063c2a781531d2a05ac0b48c1b183a15ac7b8819302fe394c6918e1f01ba00dc10e850d00de1b0c808874d01fe04e42a081c503aa316c6d08e8f0ec61d422a0c63314ba26046d488be827304e40248633142629cc6a088be8a1b063c0b5856b0326348c0a98748843b054c74a818f02d615ac0c98d23006e3dc472980dd02fe387c2a7811102d2150403786c30d8a404437d874d002603fc10e85af0a1a10a210ec00d043915060a987291eca454a10ec571031b44d44c04153820605ac394818f043a063421c84d900b2054a10ec1930e1d06360c68e9702d2348c255849d1b423a640bac73702e9063e0b5800d1d36044489a8c8282a700340a9418d82d601545de8103080610ec30b917d193905e63c68e9682df1ca4875416b82d61ca461584db098e3a7c2f289c1002e10520b5cc1d02d605bc64884a920a105c616c82be82df05ac248850302d2307422885191a463a5401b856902de05c474b91530f861c8c3668ca500de368406f8c4b1d1d05c62618767089105be74a84511a4605bc729416b892205ac0bc818f02e2394a0bcc16b11ba0e1c74d816b025e04fc24885030956127474c8179031a394c10e84c3167e3d9c7c5864f2279087674d8e97043a08ee2308e9e843b3a6c74b840102d208746c58e9d0ada13140fa859082f336840b487291836307469181791d2e075e2318175880212d48d58ca482d712443948c1b183a05ac72981711d3632445f184ab093a348c6d08e99006205d474b8179898647ca0bac463080212d48d582ba82e3140c22885191a463a540b7c73f01ba00dc0b4806f0d861b1480886fb0f86109474b80130a661d3470f416b82d612740b785170afe15020b7c8470d5a2ce20b5cd390d3a306c60e816b239211220b5c4c103ae3e320b4c16f1ca605ac69181691d3605c40ba817882d305ac691816f1ca61ca40b286bf044e07b411489a50ec2368460d8c1d1efe3094248861304760fbc8ee8e8f02d21d2c3b782d51cfe4404745416982de394c39481650d7e089c60d8229183a05ac69181eb1c3e05a46ef8049184a3dfc30983ef1d1e053c28c8e950da61fd47c88e9e8ec70b4416a82d91d16175473f46bf82de394c0e8816f1ca605ac6918c1b183a377c0b48e1f04ba1afc5c784490c26420a35fc16b1a461d846d0803101ae130c2608e971d321cdc35f416b82ca2f8c0b5845117d905ae0b2816b1a72377a0b5c1651d3605ac70b8e1e8ec305bc72981d302de394c0b28729044e05bc0f48e528c3b34a41544177820218720b7c7611c3e059c6ef81771a461ca40b78b4f1d351d860b28e168e1f012c810829b0eb905de0fe806b02ee1db474d853300d607f40bb8e9b0e1e149c74b81731bbe1db408080dd02ca003430e8e9522a600dc7f88c4880e31b34038417982f2377a3a7c53d1c3d1d2674a873f88d63a7a39dcd231d2e1cde2328e9e8e6b11b474f472d99621dbc16882d51cfe2dac745472981ea432a387c52f0ed91c361d58e8a8e1714bc70f4673974e2e9435040bb8b4202ea1d9c3b30ce51c262f185e709a23552381cf2114724562380c841230a26da373c3b52171098e030808104c51b6e0b482be8d731f8c4df468182ca0afa338c7b311fd1456338809f0c3209bc43c851503621f72338c42d0b4e3c22280c6950f960f22098c20907b604c4755441595ee105451e850121be23aa280c671161a2a9435c850113fe1a042ba8af68d7314044ff84750d0119c628089ff010a19c420a8889147919e661f824f07aa309c19082ad1c1d19ce4b191752185140633884151a1a28f220ac501082a19e45bf84c71e49140620a867916fe003433c86db10e626e428089ff0ce644e44754673898e1ae433586728db7380c33c46d585860bba33cc4d9082a19e400689b911d62c3c1aa913b15960dd441481110c8a23840024681836a2b9233ccb0f0a0227fc0da8b0d15ca3cb457b45018d022c3c33c841509321402340c641122d19e62808059122d14062808acb0cf22c3c338841514ca43ec43946798a022c0c5658b0d1b7e2a02280c91715ee10541de86031b2e2b9220ac501082a) (ReplayFast.packedGroup 6 0x377c0b4872900b600cc06e806f0d863ffc18682f501a6130c0bc412781fe377c0b48e1f024e348c01980dd1afd049e0508e9b01723a645f187691b4230c425585690872032e02c84d88143028404581e101fe377c0b487290a9e164c0658d230096049c10980d91b4212ac5d4904f115205ba093c6f520da049c39484ab01fe377c04581e10142164c0658d23209e22a4025854f175205be05c8e9f0546043c19f91070986454447989c114f9049e0fe80ff0a9e377c04581e10142164c0658d2317c6068c6d081f1057a03fc6ef80a11cfe0bfc383810f1d1d032e01982bb128e1bfa050c0ff1bbe07140e3821c811707f405c8e9901fe377c74e81271d36022c25a8e9701960284691803305761b0c808853d0ed902860fe8e9d024e02e474c808b096a3a5c07f80a11d2a14f407f8ddf1d3614240fe80b91d3205a470f81a301f201ec12d8da081973a6c07f87351a4602842c88e9481431e1c5f1408b824e3a6c04587351a463a740fe80ff01420fec74a40a18616022e0658ea101163a4c0ef81271d363a7405c8e99010203fc6ef87290142348c01980dd04220f9a050c0cb1d42022c7498e9d0e5205bc0fc80a10423346c0fa8cf483f33a740308e9700ba1d3a0b7ce9d024e07f407f80d901c23684747810f03f2281a050ce9d01963a84269808b1d26077c05c8e9901021ca483386df0e6241b438c86f302de36840228211038a028416881f501a60c4423c8e8e8423077c05c8e9901021cc437981690dd61e7c747416f83be03fc6ef8169038e2ae4375821105a23a3c1e880068197022c74981df024e3a6c74e81fd01723a6404080ff1bbe05a430f830902de3a541e28da1007203640e383fd07ce348c5f181a30a7a3a5c0308401097a403c06586f30dd63a3a1f3c05b07cd0ff607f8ddf078a368406c808b1d260c240ef81271d363a7405c8e9901020ff4691805b08c640fc74b8a3f0e9d0ff607f816f1d2a049c74d8e9d03fa0fee394804b1716068c29e823b1d2d0f9e60182ba878b05bc74a8e9d0e5213145e1416f824e3a6c07f8ddf082e14240b7830b0a461eea185c1270d65096e249875e82df049c74d859101723a6404081271d36022c74981df061205bc69180ff1bbe142420b825b01b203846d08e8f008a12b474f829b1cfe171c29191e484b702e474c808103be0c240b78d2307fe03fc6ef8509008205a481f9067201e1b94390905d0de6109424884931b4201143f8888b038a0b443758bff1d1e0044883825b1d1505be02d846901ba300c2a0408b9d3a1ca40458c3b1d41022e0458e9d03f61ca42628fe1024e3a2c05c8e990c0a03fc6ef8e9b1d2a142474f84670a462962045ce9d03f61ca42628fe11d16049c74d81fd01723a6407f808b1a462f8c0d1853d1d2e100474f84611876313c75091511d22270474790d30c8618c2045c1271d361cd406e80ff1bbe00cc74e81fb0e5213147f081271d360aec362906d02de36840e3808b13760af61e28e9e82df1b1437186c316c203fc6ef803303f61ca42628fe11d1602e474c8169209e30c461d8625189e0b440e28ea122a20bd4747825b057a43540088bf082732c944188712824f049c74e852b1d2e04e474a845d1d3d04e674e84c50e52136c09380b91d3214ac74b84ab1b4204e4185870e82731cdc69141279d3a14ac74b80b91d3203fc6ef852f0f1a04e470f40b98172394c093874b02dd04e67c387a2817302e46d084c109422e3a05cc77d024e03fc91980830efa3a5409381691a46035c05c852b1d3a1afc7c286c9027102e6691877d1d2a049c07f8ddf02d23a5c8a985d90d863ffc8088c490172149c370870a82a71064378872f1891049e0938da10e5213042508153038a1e0a0a9c729024e368425084c10f06049c6d081531d3a12842608e9b03a6394c244859301fe377c0b483fb080a102c74a8e970a12116c22541538af609da093c1271ca60f9c3ac8e9c824f049c69181691d36132474b8463194a1b2438f86c50df61b0c7ff847102a63a7407f8ddf0af6121c74a850907fa337c2b390631c311326238812702a62ee474e4127824e13247ca412781fe1d3474b8e9b0aca387c22d81271d3d159674d80ff1bbe05a439481811716012c74a852323cd049e74b83fd01fe377c284806103fa00e403e81690e5203e42e88e9d03de15948c38cdf017227040938c3319ea0d64745823506e51596284872b0e3e16642b245d198f63e1c3cb43e788e2054c07f8ddf00723a6c0b4872901b207840e38593188e084c24887490dee3a54818879707ce3a5a264c72907ce127420584c91f1615ec2e88d9e82a7348c06b81528ba33a7407f8ddf1d363a5428490910f8218cc52e8abd08d2164c69181811ca50f9e26484da82a73a6474d8d230e52130426d80ff1bbe00cc0b487291836307424884a1093a127c6d08e9508d201bc0a986c5038a071c8368e531b360fbc1f38e8f1d261cb426fc6a31d410c2e0c4876885ff3a7c07f8ddf00720f1473f8ea109be3a3c04182ff13760c2c16880ff0e52306c60e85d1132e13641a885e5138212a41f781d911710bfe07f8ddf00720f1473f8ea109be3a3c2e880ff1bbe00e41e28e7f1d42137c7478729132e136417f8e971382124474c8feb200e02422e8cc1b183a316a26fc2d905fa190c5b143c581fe377c01c8057078a))))) (q (q (q (ReplayFast.packedGroup 6 0x12145cc409d836a02720aec683145d02760b78169013a025c3498613224605740508b9882f308f4446416982de160404b815d013a1a4c3099123014205a43428ad309e60ba4292863302ef42441f48111226a13320b7c09d012e1a4c309912302ba02841258daf02d3184c4959061096105763498ab082b705fc0bb41278d4219ac1d7409d813a0ce40ae409d812e184c04e8085024e056c32c81b7185e06e431a831b05460a945db8fdf0962012c538819d0c66428438281510b020d3a0aec1b7185d056e30991dd036e19ac1d783c1185d054e1c38e0a82a31054698892902a1049e3498613024d05464768acf148237fc512409d8c26027434981278af61a84343824a813b184c34986a10cd215fc0db84d509ae3f0467a86130cb1025e3098693013a1a840db812702a60d04335861305de0ebc04b8c3b0cb10276006815d0d36056c0a881b7024e05a41a38607013e02740dc82611aee05d46d1809f068e181c13081750d5a025c069822b0b021aa41d883af0cfa193c618831f1ff20a44147852b035205ba0bac757094505be31e800282d3056c2c6415d82b61a6c0a881b7012e0b0c2c680d282b715ec0934153858630ba093c127037215fc33484ff02a202742274151836e184c3498c5b0daa30ba093c00d049502ee31180ba8213184430640ffa0260bba07bcf8d171d03766ba8992817301ec0a840b1843e0e6c19e85d322b102ae7e18f96814300ac00f827e8123190426c408b8b6a43a2037c6331579011639e840e8067022c69180911d2a1cfc0508e9d01fe377c0458d23006601140b4806f17ae1afa037c0450e5201bc2488c2a80df05a407f80910a46377c74a8e9b0a1220fc04581a502ba47d405c8e9901423a7425b83ff1a4600cc0378e53084a1c74391871b0d9a11ec652856d01623682050c0911d2a022c691804501fe377c0b4853d0a5614dc0d28e9b0a3e1424234883e8123022c691804500de394c05c8e990e523a7c26180911c3e02846d080d7015611b474d852b18023a7424884b70ee902ae07f8ddf01f2022c6918169194a1b0c808815b233607947498e9d189e0aa2050c4ab1855024602284c301fe377c0458d23006601bc72980b91d3202040b4872903d614f46078e9d05ea12dc0488e9303ce02840878e8f01be1e6a050ce9309be3a72048c0450986022c037861d1ca5022e0378e5301fe4834022806f1ca603fc60d8c1d01163d9c0258be308061a240c0909108762ef425488570bc627c440788d903de402459c408b81fe377c74d8e950a123a7c2338523002e2972022c06f1ca602e474c80ff1bbe05a474b84b5008a022c0e2809103022f8c74a80a11d36461c39386e317fe03dc36840a183022f8c5f640919d2e348c39b80ff1bbe00cc05c8e991d2e05a4756408b80de394c02281eb01723a6474b80ff1bbe05a43948f75044e348c0c28e9b03ae118c6d0878d18621cac74a871f0a1218cc2b340458116011407f8ddf1c3e03e405c8e991d2e100425a806100de394c04080a10f1a02ac374873320da333423e856d01ba07140e98da10072023406d80910d6a3a3c168823105662a3c74540dd80de394c0f481bd00363dcc28640b5875640d2055c0b91d323a5c70f80450142100425a845301fe377c07c81690e5210648cd8e9d1d2630ec3bb40a181fe377c07c80b91d32100425a81690e521c9c39587331f0a11f420c919b1d3a3a4c61d901322a1022e70f8e9701723a6407f8ddf02d2348c019873b01421e32022c0ff1bbe387c05c8e991d2e12d40b4849101163a542498da1008a348c8a9804118920286395872f1f0a1b3405586e0808b01bc729804507d9022e2488e9700de394c394808b1b4202846918b2d1459028605c8e9902d205d2045c49100de394c60d8c1d011602848e484d881432cb45d482a28117316c26c406f816a01bc74a808b01723a6407f8ddf0142368424987b10da641b480c816f0d7e3a5a050c0b5014201bc04581e101723a6407f8ddf01ba3a5c08484f702f240640a9915281bb02d405080b91d3201bc74a83ff01fe377c020808b096e078404081690e52130c29986bf1c3e3e1402e80f90dba1aec3b280dd1d1e348c093833909c105e6050808b03c202e474c81090ee613da0b7c0a101723a6404584b703c20204030810920cd054e3fb876c821302d40378e9501723a6404584b701fe377c0b480d901ba368469187f71c3e3a7c07c845d02a502d60378e9501fe377c74d85090a4616440458e9b0b26294a050c0b51c3e022c2c080b903e202847a68c42816b02d417a80b91d3201bc74a83ff01fe377c020808b03c202040b480f90f4630cc0848d23055e36840938e8f05ee3a2c15182e30baa3f7a093c231053639fc11a8e8b05c20b22084cf850d921d82037c0ff1bbe01bc70f87a31f0a1b240848d911a4504260378e1f021202e474c8729055e3684255904f09b2136c1a084c7031d0426045806f1c3e03fc6ef80f901723a6425b81e1010205a47fa876501b23a3c6d084ab209e0d0426c40a18e520bd406984c71d420c24181870d1d2501be03780a11a463a7c23684651d3614cc74b40a197c6012c04585810172306c60e81f10212028474b84c308063e2c0168bd30a7223d438240a197c6062474d823b00df028474d812703e201bc9018d2280df02e474c808b01fe) (ReplayFast.packedGroup 6 0x3f6c1e383a919f1032e1f88eff01fd01ce039805f80e2017c01181d103aa04cc61284d901960f248ac8a2720260eaa065c0f509b2186c123407380be008c7d48e170a3201cc7b382250a9501ce011851900e2017c0ea8fa91c2e01cc42b911d04ce0b7a039c22f000a18cc3c740719f520c4419e805f00e2456426c40719f520c4401181d51bc60cf402f81d10266385c342901307ee1a7434b8e2107f635dc147829d00e60eb426c842b15de45e464b822f000a04cc7d484f109b2054c215854f0a62032c03885710bb5032e1c1868b045e20a40a1838b1d6d01ce11182ce80bf0d04011813300e618540a381d5028a3ea434283fb05de00b41e580cb0d2e0c4402f8759049606c202fc0230c2a075409983fb05de01cc1e580cb05a23ea4188869707960514099802d028e07440ea8e170d0a06c41d6901f112e05ac02f917b0eb9017e188864100be074c1c58e3a83a718cc20a85cd0622458a02fc05f1c6636b47738ecf1cc63bb40ee807d01b20be425c8fca836318cc15691c3182a25f480f83c51dd9032e82882bd017901ce34286030d5a0d1460483ec8047074c011802900e6180c356834506ba0fb2039c0230bda1362011c4f10a4201cc01180cb0879008e0e98023067a13c429080990fde012c1a3407383a60cf40e990c30432008c8ac83a3013e186c1fd9159044241f4167402383a613c434286950362008c30d8779013e430c03983ef07f5008e0d8869503a613c434283af01320f64016861904f60b1401183e505d90ebe0e9833d03620ebc6bb82f2875f07640fe81d306ba13c428e854f0c321a3c2cd83ae881b422c43b41d389e23ea470b81d3081a1a54207841907b21eaa20ccfa909e2186c04f845901e20fea206c6331f520c441e3897d18d6103c206861b013e430c0788e3520064562207cf2b00b21aba206c3c71f520c442788521038a0b4421e83d9009636b42e08d6283a718cc7d4831109e2148420b8e170bda1eac04181d300f6339c24d8850880f0c441148e6d080318cc03443fd95e6072c2cc43fba0f20bca1f6d08120ed0fa63568b3487cf261c4c043e398fe0a7439243d9923a14821e2c415132220b40b443af95f62bf453984cf15e50eae1f886ae8633193c26c4087987e063a034c08700d10a460e082fe83db35d41bc402380460212069c21907ed000e14b8003008f0a5435683f901d60fcc18c81ed0f5a034c7c680851231000e1488047052e003426c828917c6148c1d58003017218f2001c52300050eae07583ab1f1a13821d5c0eb0fb2086406980851716006c8bb908086d70b642aa42f797262e543504291852a0a4459482f700f60baa17bc633075e0eac00e8b29008e0a5414b800d05220f441b5807b000a17dc0058db31daa3b0c87f881911fa0bdc08b8b70875f0eac00e8295052e27c45cf8efe87570a5414b82910ea60a2c121881f01862e2c02585c704fe2092081c4af11f9011e319800d0222011c031d1350471011e7c48295052e00341f883b120e6044489a86a9008e16042c1854b1346018c27c810323010e9e61f830a873b0ab41d34313887210fc0288312870f063c1fa830a86cf017c825434f82162582046c08d19c90d1e175894d05490cd600682ae86530f5c3518598863f246c2f88944815f015c1be408d804e2d6c2b140719e5e0c7c278850305fe0ca424891ed0a3634e46b68037015e3cdc3e1808d0e46035403840af863e47b469c8d6d09e2146c66585331c9605b473e8f0b07c61d9c3568310811b00dc24887c30e3a1c847ff86d318921e3405784bb1e763d04250852f1b82392c046816d038a11dc73e4329863e13c417f903d1efe0ca46b683351386405479d90750c660d9a19ac4f101e639f4290816d17ba392a194cd390a410c7e2b587c11e7d003e0f084bf001d0c46006839c861718cc417404d809e128c101843100990c0e1ea8c3f0642093c45582ec85ff18cc426423b87721b1c1eb83290475075e0eb8e5485d3077c37542bd8d2614020a4c4070291043608685868577132c12542b381e6270a130c5a522250936130824c855f18cc4df427984f215aa142c5af07b109162ef824484ff22443e04131849e04c2139c61113e209bc68a8c310fb9096e08f8d431eba093c20b90e6847b18cc53d423b86aa37248ca90a71f3612fc0f091be8437086c80442398c6626b211ac3350da908ae5218afd1a8223ba10ec63313e508461a2848e83f32d340f8ccad08be327a0f7c81911fa046c49841eb934644e446a41e98d5a41420ebc04f10cd00be042802e834b188c566418f8c66209a0c0cbe317ce171a0bbc27310e905be006898082d3189c56641518b4e171204ec6b717c60aaa04bc8511ec2202a027c177013a003404b86ad010a05bc309863302d206040db84b10cae30bc7ef804f054a138c18c828902a20eba0c0c169001a092c00f8b9882d300340b44177801a02740b7909f0d5a05a409f804711060e74206416982de025c042861302d201920b7c16f013a10ac219800d1b5e07d404b86ad010a06e4016869b0d26195c617828502ee0a94151823914e105de31985810a4a05da0b7c09d001a025c35680850d361a4c0db816f003a316c6178967051218cc44b81518cfe05442c08f0282df027404b81b90a1e1ab4042864f087e00ac319834f0b020c540a841698496)) (q (ReplayFast.packedGroup 6 0x30424c80c28183021c0538877012e0ab442f8875018601a441d86ad10d223c428a886110a2247c42640a7812e0ab404388752056391408c886e812f01a441d808710be025c12780a710de0cf430382eb01962142053c0691076226c0434097810e025c034889b1075025e034883b010e21bc19e887510be00340c78cd510a20de48ac8d74810f21d4006818f1032025c04385ab05ae029a043c875001a217c04380c10a7e183c32d85a3082a23ec3e089a0818300340c780c1074d021e006818f049e029c1278086818740ac4374097903221d404b824f018616ac16e40c3849e0306006818f014f02140f6409790ea025c04285ab081a00340c78875103202142d590af00b221ba04bc819001a35d40a780dd0182025c05380a901ce031400f84891bba0b4c6f74097801a35d406184a5012e439c29f40c1801a037440c80c10186129c25282dd10ea0034563853e818700340a78d750ad61f0470440c1801a053c6ba80a70152030c062801d003e0b242448de8812f00341bc818e80d300340c783d1012e0304034888901e101a6006818f0182041c405814107a221a40788069020a12441ed82fb02f605ac088858b21b2165a0b5c16b06f105ee1e8800d031e0304405810500d20f6c17d80f1092221a40a0885f1aea350c0b5cd851d5503060a0887700b2025c0a0849910ed025e08380c110a205dc0b58097092d05ae0428107018205dc43a814110ee00340c7830b0b5605ac61f8cf310de093c37e8414818321d440c800d031e05ec042830b06ae030488c417b801a063c0a0887702f621bc309880b04b6217c026909b02220e1a0bdc875103200340c785a104ae05ac042880b1bf60de42db885f022222520b5c819001a063c895830a82a70d4c32e8143930643f2043c30b001a021a083c10710ee050649a887482331ffc20a4107820e0c2c027885110d2046440c80851a9e202a08cc1190243016424c4119820e0c2c027800d031e0f440784107876a0034821818e820b20ec03483d681e32144437887506de041442f907f084633544058f5d049e14fc08884951c3a05dc04181af01e207640da8ed3068d0416437887510a20dbc2d0803d0a7e16dc20f884c8197020c70e40c986fe17fc029814f1e92321c1878519086203243368693091a45ac05e40c986fe053c2dd805302961a1408285bd08621a14344831107d636c44ae40818cda19d43928c3d002e178c4148b2080fb01f400b868d00f901fe2bb81d680fb01fc3c2807d0f7240cc3f6407f8192032c3c4808100fe1ff481587f30a2a41043e840cb80fe041c168808480fb1fb403e90870fc101f60068799019601f40da878480fb01f4064c00d0f3101f603e81190f1241543ed81cd0192163a08ccce30fb6020403f86031002422c3fe4107905a1ea2065ccfb0f51032620b808100fa01fc85787f31b7610c43e8409d8d5a034c2f7400382ca000c40f83c307824214079822706ba0424617856b08721f0477886330191011e342856b0f8231da001c34b00060594077875d00060594023400380060d2c154828913fa425c7e4881e80070e3c0b280ed000613bc842400382ca01ec3d680cb06960f4404e82a30006041c00b831f1b4a04842f889dd056a2a12083c1651daa36cc761914906561c548368e890c6625143b7828311fa246c24881c5022e107c6fb8a0b1de503b631984148197138c2a940718d2a16b201ec03d00463ec201ec0cb022200f41888569028201c43fc863300c603b42c19135134503b68ca913512dd01c601e80cb06220504011856902fa01c4278868501da1d1c2a588070cda160426c861506821a8417782f31652093c3198415023205ac18c8d3f0b32041c1fe411987ce08f201ec03d0232032c28c802309e21a1420081430282054c319816b8396051c69e841482a72abc20480ed00aa1a24403817b106a40ec26c88e30632178208cc03d0196008c2008569025e1fe408c4147918a285c1048a9a828718cc53988bf0412284a076c403155d00f603880cb05a200f47338c2b09b203d440e80ef0c82185472e82f31cc6342c17d8053178239946de8e6c807b01c46cc80cb05a21114076803b007a00c47268e651a1631c428c814281db111426c8f7f207a0f3473180ed1a7211440bd814381de28b2076c6851a1619045ed8c5b1cba39b417d84651b95032e038802309e242442a7856904520c442008dd11b32032c73480ed0286385c3ce909f036e40f45f183cd19ce398c2cd856e8287008c8488569062208a42008dd100e236640658e6901da04667bf81bc81ff18cc46240ed88020c441148027003600a467289491cca124c3198d2b10a1032e0119091019613c447c8520819715a420083110452153c70b909f0232305c4f0804b0c66339c2cd886880e746545094071804616240388159062101c601187f100e215a446b827080e31fc41148c31080201c44228f3d0c66156a038c0ed01d230aa02fc09f048d008e011814703aa04cc0a28fa909e21a1403880730d121dac0659017106a33e40a1836d047e092447482f10c3240ec02f40cb804607540e88071028a04cc039876b019618cc07f81530d2a25f4635415380460514099876b0d12051c0ea84f10d0a33e40a1836d047e360a0a1c14502661dac3448fa91c2e06d40d68af9070a115428c84fa81ff) (q (ReplayFast.packedGroup 6 0x1ce03986ad03aa07b430a802083db077411e891b001a436a0eec07303a629a4539858304da1a92039ca7303a629a42c1807283ab27740e9917f14d1074e0b781d503a602140ea891b03ba08f412b90e083bb01640e9c1d3117d07560b781d503ba016442241dd83aa22fc4ee8357227629746868603142507560da8a8502d6077411e81d5149e22fc83f803d14b9077611e81d5149e180c2e18a5c83ab013c090884483a744e489a8d93010e04447b18a5c83a323b40e6d139010d04a62ab8128838f2c2419290c0837b27e412b895a8363088404a9068835f24ac189419f8c5e03ea051c0a31d4d063e70b854c82f70d041378273004611ca0b5c16b0c3207d468a8c07068209bc16182f3098a083461841778cfa445a0b5c8790c321ffc68a8341222e09bc33d866f0b4e0bcc64e8051113e1532082cdc9232a12fc1dc835507aa0f5c8538f9b01c2078408240a381460e620a0c3e10d1e288206ec1df05f60ba437c80dc827710bc0a84139a14e268a094c55d00dd02be3428241015e104428f4125801a26bc4cd407d80fa08ea091c07d0271046603e879a820f01f47fe410580fa46fa07dc07d0ec903c603e8ff481cf01f435a40dd80fa1b7206cc07d207d032e03e86bc818f01f47e540c580fa0cba061c07d1685030603e8fcc8027004c63b40ad99ce067c04340978736021a01cc03905ae0b6461a403997ea0b545fc401380ee2e4a008c69b07ee2fca007c173002601f400880ad001e07840e380d91b221b2437c86c520da1ec4248878b0eb600e436c86c3102e0c8c1ea8c1f06ce025c76b81a709863c2c2328efa812f03140d384c305263ac42328eb680273644362906d03c2071c36486f90f621d6c01c86d9002202b400784910f161b8c361901100b612cc25b87a3107a04a4060801300b6071c3ad81e100721b646c886c30d8a1b8c83687b1002212dc41e8129018212cc056800f0922069c76b4013834e0312008c07d03c2071c06c8d910d921be410986c520da1ec43c586c10dc61d6c01c86d90fea004c0918129002203f48a0825f012e030c1ea409783c2016c65a80cb05b5004e0f081c701b2364436486f90426025c056800f0d8a41b43d8878b0dc61bec361875b00721b643fa805b01820f5460f80c70026032e2c2921080270e5416d82510025031e24a830d060a031471280a705263ad2062cee3014e38c2009c0c50026045421440c580fa031409240c180fa03640e3803905b20c8c0608373061a04541ac8495018b106c35840ad80fa07840e380d91b221b2437c82130eb600e436c80ad01870c8c2c2879a8183049409480fb06e502b60f081c71b221b2437c878b0eb600e436c83d105a207f41ea83b1183e02b404b8007125e385476a84650a663b42056c039038e078436c875b07aa0f44168800703c2071c6c886c90df21b1483687b109221e2c361901100721b6405684bb096e1e8c0608edd1e623b82060c0a71c5e3cc471640ad876e205a053c18b1c2d003e03e81e1038e364401c86d90fea016c25f800f015a205a04bc1e1038e1d6c01c86d9012e0c8c05380ad86120f52053c2d10646029c1ea8305060200cc2718eb8814f0c8c1e882d1000e0f5418283010066138c762409780fa07840e380d91b221b2437c86c520da1ec4248878b0d8600e436c875b00b607f4088879b061a12fc25d80971dee3bf4783840b1be9025e03580a70a663bd424883d1012d029e0cf82fe812f0b4404185350a6614a46378efb000e45cc66b8317058d022689a89b4810f01a443b808910a221d409d8649010e11c424a849721163f9c304841705aa21bc2ce8f091031021e43a806910ee021c04b8d5b20e9025e434806910ee022442888750f8a2182034c08910d201a443081770ae901a604b886f010e01a441d800d031e13cc3018ae71031025e04380691076016404b860310c200340c788750112214443490d910fe3d5420a865f20f61bf204bc80b103202244288875012e168c20a890319d9025e04488750c2201a441d86ad010e36540bb826d0c11022643a800d031e021c034883b01122b4c18583571a26206461f8345049e0e74303408990ee04ec322829110ee21d4006818f0112145440c808506160d5c2eb9118811321d4043800d031e080c08882ff06f2031c12789bd0829021e43a80a710320224248800d031e025c405814f1aea021c42f8379049e14fc12882550c2e468417f856b0f8210546d490ef018e13ac430826310ee013c66e8c9d1c09029e006818f012e35d470080890c3601a441d8875014e21bc19e82ed055a2a5c30f8b7f0275029e0448491001a025c6ba880b010e217c434818f0ee216bc03e8f5d06f244ec1ff80430cbe08dc1ad8da90aa2109a044c00d031e025c6ba8e01001a063c04b8d7510be3d74044881910a2217c20b8423232221ba044c851001a025c40582d101123fbc06e4097812e21d404285ab015a0c2a04bc0691076021c04b851502ee226c15680c0812f025c006809f010e11c47a183a503fa21a43e0859a812f025c43b886f05a201a4043885f10ea00340c7885102ee108c05380c1815a06d418540ad801a20b40c740a78b42071430281b506160adc2db849b04b22dc4324409790de01a441d8345010e11c442f88750b86214404f8f21015a3d0a043c097055a021c43a80a710ee) (ReplayFast.packedGroup 6 0x1c59780110c821a6c34f86590186172431a85dd164e0be45f08f39065a2c8c59582d1208d030e00880070d3e1a6c32c8b2f193a42d40158b411a3e12dc59382f901b100e6342803900ea15ac5a240a181422d3203ac007165e1a1434f868700ee2c5c0808a4721c62c4c179836b164500e6599818b02fa47ac5a240378d061a148e08ac4802f1a0c3438075146d004601c8011006e001c03982a5018603cc06d84ab002d03ce233846b1689036e59d846d1931030e0088037000e1a0c152807300721a1421c88810986137407480178d3e001c00b4039802200dc003868500e60aac01c80a10ad606541cd8089898600ec54a854f03b218cc03986830d0e08ac8dc85fb2382022201cc037000e004434182a500e61a1434f84390956005e179801709c603cc009c00700722da45af82d316c9004601b8011169a304465f819b03b500465a68073002200dc003868500260a943a9802b0e0a327403540138026036c5a6803b006e001c6318c1117de1e4c664853305fa12fc0618bca80272d3401d854f006e004a079c6830d0a253c4a889311b7e2512009c4c700e6001c341868518c63044152895900d610e42558013092205c45be40db8022036c0088037000e414a06dc03b01b6330c34281fb122a0f3206dc0071cd6232c63c403b8d0a00ea008c011169900ee07981850ad500d63428f7a8023036c01d8037000e1a141558f7b000e318c64780350a9e1a6c342869f0d0e0fdc5f7801103be0f4c0b281950db219cc0e2869123ed03ce0798b3909c2130c32a40db806e304201dc1c1006e01cc0ea8cbf00e600dc00386830d0a076c5978b37167a0bec030845b167610e424e84ab09222d0458984b50076036c16c86ed03be079c58f8b391691076e03980070d061a1434f846908c6325462b8439095612441798b7305b20afc0b2855883ab2c8c6028463181505560aa8ace825301cc3428129188107065a68cbf03371a6c34f8073024e467c02a817380ee19ca06bc00701be035c5b4407584ae25ba01bc075006e0a3c331866700ae467c2f38633082a08bc611911e81eb0fd44fc403780e603d403a807302e607045a68127021e0a3c01b86850a662f2c2b5800718c6037c34d869f02ca2b640cd806d0ce62ecc5f741c182e601d4039846b08ce07041478b45164e14cc58d844707360e2c59b831d184a0f320b9c07500e61a1459d8127193224540b941c18d06199c3318005051e178a0b9c0730d06327c093800519320a3c2e48533177605cc0e0856102da2f7a0b9c00718a6308417c8073024e326406f816515b2066c49d8b9b17be3e143d1407582e62ccc636805703aa31f48cf8c6f00ea17242e58c81098e0c6c31d407598da015c8cf8c6f08ca001c62680df0d061a6c342869f0d0e076c220840518e615e47f582f70e5e1f34366816500e9076e0038c4d01be31b424e812b225a31ca0eac007055105ce5998c7d08d601ca0adc0070d362482095cc6d09562db2035c06b014207c2093c46d2305043e64c846b197d03d60fc80a181422ec459e40a188ba119459d406996fa2dcc2328b1280271a6c34f8687169a2fbc65f817302da19cc0ad8bca800f02844cb8007052631f407a8b3318de11940394007800e199c331801300d20ac400380a10cce04ac43540f580d2028400386670cc60a542f38457184a0ac2050c34b00d3001c33380a100d20a4c07a40698c66001c0508341069a0ce43338639021e2ff463e86410b920c843418687024e26d430080690e8631a48088c8d1a522ed45ec87a32269049e34386c71029043e00380a10cce0a3407ac65310d502860508007071a199c33180f5021e37e41a840a18142049c0fd81f7132e1952093c3330799028605080070cce198c149886b0bce115c095833e8143001c63482d10cca1a6c34f863312fa049c1708b6d01422ccc26c804709221a02050c6670cc60a5438440698d060ee451b4033855a2b8a009c4570bcd001e0198007002608bc4148cc880671a34009c0070d060012003c013053e001c63e80330d0a1a0c03c868e806717f4039400783aa004c14f834b082a0d040198c7d0b9a001c640401383aa02841a581ed082a01a40ed834103ea2fcc341869b0d0a1a7c34382a7166600cc29685cf21c631bc0098fbf05ed07b60f6801703eb304414c8c7c83db0d2c05081d503b7093c5f982a68143194c0ea83410672028414c80a100e605940f68c2d169a3324608830703b6327c22f8469195a32fc29585330336330c5e58bef097e030a0edc6830d0a10e424e84ab185e32dc5be81db0972205a0f6c07303ea07b47b38c2301d907d6233846b164e2d442e6868f082907b66508c210b9a03b2050c0730d061a1434382a718fa2ccc050846b08ca32744958eee83bb01545de41d5852a0a4c0398b3318fa11ac2328c6d1ece31ba0c6c3b5060504c6098837881fb167c1058dc9226a0ee43e483d70d8e03f4317862d02ce03ea0b7c11706f101ce319816f00e6063450985e900fb374c03e418d83aa22fc024898103ba297408f8049031907760ea88bf0092260489a8111022e056404341d580e617a453981d513ba2a147118583036a29a20eac0491302075448d8d1315090756542839f00e617a442281d38ffe226c1c0841480e705bc0ea81d314d20d54039902914b907560ee91710479)))) (q (q (ReplayFast.packedGroup 6 0x340f5808707360b9a003c007002300443198aea802318cc009801115c2255c00681eb21f6021a009c0110c662bac009808b12721844356850f086a18fc014817909ae1354574914510ca27b2009cadb11aa2a4c0098ab31ad601ca009c08b12722a4c89c80870c22433c31f8265082e1f1c1a44011801a18cc4d1400f8d1e15740394007915e01ca000c0110026000400786830cce198c00380170009001e009800f176e001c34d869f02e5005e14b85e2802701cc003801318de118463e401380e6001c0188c6d08ce31f2003c001000e1a6c34f86590026000400786830d361a1434f8687002e062403d85330f2600146648451007619cc0ec82b8802f000400786830cce198c65f80050bc60a5c63b401180020042009c0130002003c003869b0d3e19640778f6e8027004c2238c848027005c0008007001e05940ce81970026330462e8bc5197a2fa407c82fd097e03ea00bc037006a003c00b80071cd6068c00080070d3e1a6c32c86830cce198c63e80050112178201bc001000e1a7c34d8659001e1a0c63b8c7d176a114401d829105ee059c5ec4035801e064c63b4017833231da009c00f033a011a000c035001e1a6c34f8073008206740c88001174219cc2308467173a00c45cd4001808200d400780130d3e001c00082f3052e038c0c3819d0cc619a403b8bc518520e2c6458c3b0a8d004e14e800e8003003c01a80410322067403986330d061a140008013128a24c4210801700ee00e464c401780722e6a009c061001e00d40208191073618cc0038013170e2e445c2801705a60f4c5c683cb172d004e030800f006a01040c8839b033a18cc8f8801700ee001c62e805b05a60f2c6224001801e00d40208191030e0674030863303b201740098001006e01dc6054037801e00d4020819100c207643198037033a061c02e868704ae0e6c4b783cb00ee016a000c007170e2e4416c800080bb01cc00786830cc61a143438669128a24c42f984211736012c5de8548808301843198035001e001c3428687053a01ec05c8d7500820a5c538805c80c318cc01a800f000e1a1434f868701d6065c14e8f89171601ec00e804b05e601740f78fa10025017634f800705e61a0c34d8673170e2e445cd80010b620b644a2405b800e322c62e83d317d1011e0c88ba08083003c34286870322053a01cc6830d0a476201acc7d008e01cc00786830d361a1434f803518de118422e8c7718da1144596818908720bdc5ec8bb5092204ac3d18fd70f6100d60238073000e3134007869b0d3e13440188c6d08ce31dc228852b033206240778b3f05ee31e45ec8bb509b6190402080e103c2017407c87a309221ba4377901920da1c643d88b6d094231cc59283ff096e31a40738d8f046202d461c4031801e1a0c34290f88023001c741400f8cc600442a78669001e01cc0188463006a1524236819a806b01dc34287c10a7a2e740be8c6e806300440188b1b00ea01dc58b817d166500c603980110a9e055c0188b3b01e62d32018c0110a9e1a0c33186850cd201dc2a481dd162d00460188b4500b601cc05080310d0a1a0c34f8439168a016c59e8061000e2cbc00780110c821a6c32c849d09ae2d0461d84b5166e048c5998035163d00c600780070d061a14018803900b6317464c84391192100c29e849116f20e5c4958bc517420364605405b8a56003a01cc03100e611ac007852b197d00c601880730d061a1421c806a806301cc0358491000e1a0c34286870062329c62b84ab0ad62dcc0b282bf05a20b6442c8c0480631a1434f807308ca32fc2b58165001e14bc00880070d36135c24e84ab01ae19646318069179632dc61d8031096a323c17d81e30231003e331866900b6150c01c807300b6003c093810e801f01b402d80c30072004432080070d061a1421c84ab080612441cb892b035e47c40948b791742361400782f510362fa2036c05b00e600e40038c5d08da318a02dc6850d06036c02d86690cc610e413c8403125612ac24e8bbd003a001c0d785630afe19ac01a91bb03b208b41668013007225fc2b581650a66035c24880c301be078403682bf0d862d6400090110dc1037e15f8b5c81b701cc01c805b01b611ac01a8bef00b61a142b5819500e600e406d846b0d361a7c33980c303c21a142b5816500b619a433182790a6601cc01c80db08d6364436190112199036e01a80070cc61a143348c5317be037c13c856b0a6605940ca8bbb238a2e6a061c05b0072198c342866901862f1c06d8cbd0a6609e206dc073007211b466140c39986001c62f80730d061a14236846508d632f46548c9b006a2324201843917d62dec495849102da030a02dc15b17b231e406d8039002205c403981e1000e313406f805b0d061a6c342869f008e05fc299815f05ee31bc22f8c6d08721274248812b185e31cc3d882f522221b3a0b8c07302b600e4341868518ee11a4231804718da31bc0ee81a882b7004401c80db02b6097463b807308c611b40cd8c6e82b7001c34d869f02b6196206dc0730072036c2358c7c81b7195401c80070d061a6c342869f176a313463688c9080610e44958b6d072e12445fe82f701b30b6436d40c382e2303201cc6630cd200e42a380391692195458d86850ad62ccc0b281e500ba001c5978035032a2c7c58b80e10dc21bbc80c87191fd2) (q (ReplayFast.packedGroup 6 0x18cc56b41558c66055203cc63300f1017e319805e824b18cc092417f8c6606f20bdc63303a5040e3198102815b18cc05640878c66021a0a3c633028d05e631985f282e718cc3a041718c661ae20b7c633064905b631984f482cf18cc3f141658c663baa0afc6331051057631991f682b718cc3ca41598c6618020abc633139905463198a30829b18cc54841498c66248a09fc633131904e63198a16825b18cc554412b8c662a6a094c63311bd049e31988ee824718cc442411d8c6625ba08cc63312b5045e319899a822718cc520410f8c662bea083c6330ff503f6319893081f718cc4a840f98c6624fa07ac633121d03ce3198afc81e318cc4ef40eb8c662412071c6331409037e31989e681bb18cc3d240db8c6622c206cc6331149035e31988fc818b18cc44c40c38c66233a05dc63315a1025e3198097000e030405d8afb018a2a9c039891f0185031631980c10176025c0038afb0162021c72780c380462b3a05dc00d159a0d541ba8633001a2b344768097022e044c08e8afb1bfa16643198355000e1fec57d8dfd03fe081c6cb86a5077e429c2b9857509da12e408380f104660e4204bc6370c6603140e8863301ae0314476809700f2030c06c8acf01762a9c06d907f1599036e1b186ca817718cc06c8acf012e01e4061804f15f602ec58840d98c66030c0608603162203645538073168e1054126875681b318cc75e8acd0182180c0b2809700f20d5406c86331622025c03c856d01820b441e880730582107c5a38c370c96191423f82fd105611ba06cc3770222427c20b828481af18cc06c80c101ae180c127809700f20b0447385b881b318cc06288ed001a2b34127816f010d035e062824f0c6e18cc5678d4311d903160da80c2812f030c0da80c50c6623b4060800d067a378c137889b0ffe2b343f88b292272025c15040c58182012456691350c66145408888e10a09030e31989f6818318cc4fb86370c66021447680c11b262b3a060c63306aa0214476894f09e244dc043856902b204441bb825700f2060c55389030a3502f62f88072817701cc6ff814c8173069415740ab8c2e10b40a840938366001a046c0e101b9005600483e8802315fc00340098d321a5c004833d05da004410f901307ed00460048699067a0bb44e58f2100220a8c349866d0cee0f7c13480bc80230cf434b8fed07ed002634b83270d2e004414d829d07f20fcc5808009098e0052008c8350d26023405e82770d2e0cf406983f7017a1a4c34c869507f60bbc5e689e501a2338424583a300210236349869505a20f441ef836507ba0a3c36b86710126027c17189c5175e40345b38b6f18762c7404686410afa031425b8b14811b2ebc1e88e370966030203cc12d00f20034046407980f2021c00689b5015644e447240ab810a2bcc00689b500f2021c055800680f3001c03c8e571f5a2b12055d12f0171023604688e5136a073404688e5136a02ac0b28969136a24dc850408d8176023451b40bb8176411404289f8817700344da80bb018606d44fc40c3843e0cf41cd83f10762410a05dc087136a008c562811b036a03d205cc0231589023600683b907a2023205ac1b5000d02365798a37136a365c00381b51a1a27e203cc5690d2a13c472b807911ba1d5c530808d06d201d420a8929160d01e65798fa91cae16640e5826b009226d470180791022239203cc6ad06de0f0c1d88079158a1aa42c0839b1d9a395c19d82bb20e901e61d885030d52395c0398079009e10743c040ab9b262b1203dc967054a052403d40a1987e093c0554001800240ea04dc001069d0226000853a80ff000480f407b80020df203bc001048901d600087ea80db00047a7406b80022a7a034c00107d501960008c5a80c30004350405f801a19140e3405d8c22425c2638b8f06c1016e4fd82d31e89013600087ef06f9011e011806e807717d403940298abe01ca00bc3b50cf1004602f8c250361001e319803b00e6001c00b8ae100522baa003c0111526005c570841f049e001c30a834105e6020c24d404184ae0dcc32e80310b6d00e612b84428063107c0394017801a001c00b816b15d22bac0e98a2b000e005c0b58aeb00fa268a00bcae9000e005c0bd8aea802f001c3ff841513da074c3e98a2a800f00344d18939006202140034011800e005c575801100b22b82008c04113da001c0238a2b002224e41d98038808f01044f6801715d6001c5748047228a24e2023c3450e062dfa008c041002227b2020c007002e2bac042800d06823c841278138802f001c00b8ae10a2a185c04d8041085a011c4f889e2808f2ba449c89ed001a344c4d1404195d2188c003801715c2026c28a8939008216742d385a913c644a44f64041802e120c570403ba14e00e200bc017006f17ec0394017800e00dc00b4039801a268a01bc0bb15d100d62108072801f03f40824007800e00d4511800f145500d601a863315b500d600788d5000e287c7d3401382d601fc308804d0862080c09f80648023003489589a2800f01cc008800700262b84014c4cf15d1005e00689a31f6e24e2009c007002e2a4c0088013127200344d1807310821c04014803193da0d548a18ae88053006c34a8af9168e13f40ae8414802f001c009893911aa00344d19139010e433c20b8017156613c42b48f9c802f244c0394013800e) (ReplayFast.packedGroup 6 0x44e4093407b8862185c7b780e9173212c2039c311045210047328e6700e611446854065855a019203bc07b12ba01da03dc101086e01de46e8bdd00ee185c7bf40778202440a03ac9e900e9015e08e8057211e053a03ac09701ae04640b4912880e344ac03c406580ca03b2027c0d7073e013a036c0b51ae20462033c0d9023e037a032c09702be0d7a031cae7055d0176408808680af0ee408e4055806e1cf2025c00d0239011e2118442807b061c08b4033810a00be05a8055005e04ac0238096805f00bc02a833d007a03cc025807922b200cc04b402f80a20154025802f00f101560258079007a003401280970b42025c2c183551c4619842738023017500f601e80550256160c0118fad0299015604b84750aea011e6f5804680a30034012404b82d6012c34a86af1329012e028826f067a012a028c26f067a11ca025c61905e6026417682c50276278a01ec09f011e06b4617402f801e0542016c0a91602029200ec0fb237a0aba00dc03500f1006602780d6801325e40398daa800300044ae801900ba006c00084d909e2257403c849d02ca004447b84f10032000427080ef1b1a257403c816500ba153c01490911ed2021c0be80090551006e34484e101de13646c6807902ca2a242a78029010e1d5c00487910102022415240198986033c02e80190036145c28c8bdd100d006e02e84c3098e179400d800100ba136414384332119006e00c84c3098a01742898689031d006602e84c3098a022a004c4d9050e2d6a000c00100aa012c02b843300360024618805d1efe00845c781a712ce0aac00c802d0d2a007467c401f802a00f200ec4f10096007c00e8a610a8a375c0538d17005d00b615584f1003e00745308545089a153c053808709c6212c03385810b2a03e200cc4330031008634484f1098a130c0458e5e8033006c7bf81ba8003003402e80210d1200b400c86750b4a000200cc021005a017434484f1001a18e400c843d1782000464b83711475006602e8639004200b434486410b9216bc21786fd0ffe05647bf903d171e136c0d3918520de1d141e780d501de1c5c51d8019013602b414781a1015a021c18880bf07a20cc479382f905f63a32016c05d0d1213c4016842f0b4a3aba016c69509e20174672843d00ea0c54327864d0bd5008602e842b001200841448287185e15140168161010e2f8c0178ad3208a0192017c08704520c4410a85190159008602e8689086201e424e80970b4210ac010913d0c9e00bc0388766805f01743448009086210ac03c80970b42008489e8635185e194c278800d00c200bc1cd856904360dec151901b015d00be24e8431001a2f8c0a583a100f64242010c079001a009c2a2802100c20d2c2968a708043105c18888390b6d002650a8009009610cc02e8021028a006c7d48f7f20e20c440b180ac8043104c028804b028a10cc00d86ad069620440178fc712ce018c0ec80850a261a2403b816305663e4a004c05d0d1201740598287051201640068009087a00b40d58c2e80130c54263864f0c9a2854010806d00e228ec3aa8009209e32aa059c4f100b2017408184c308063e2c5e080231f5212745f183a1009a0a943cf80b3035644f2081c05d0bca131c31a864f0c9a409c82840c78206035a051d0f1012d017605180bd0862257409080bd00b2003420b8191018e03d406b805d0207040c89a4191817a01640068139027e03fc02e9139010d031e02c90cf01b61ab4754834b0c3e031c6af86a681470ee41e880ed1ece02f4217843112ba40f47bf8611079a27c414580a3098e1e7c26d80ef0552151418840bd81da02f403c4149827e3edc0a44189817237220a7c0c5047208240a781190f6a04440c483350322160c8518e490ae6153c3bf81168323092c0c5c1750021062611c80c5004a1dec06b407388be01ca0c3c55100e506162b681c2800f06dc00341778372001a0bac4f9000d051e3498006818f40f41a14003801a000a047c6150469009604782af004a046404b808f055e01840a3862b0c5204741da82d102b608e445083d5041e08040634147811e0abc0308146811f190405c817500f2025c7f384710b4205dc71191650b020464047814282ef025c0ba800700f2188c7f38475027e186c01b8b8882eb1ffc0ba809701da05dc4d84181a15623020bad0450231053e11c88a30189051e6e4811c8183228c08c404f812e451408c402580c2051c0b58079012e00941568a97018a047411c82090651009603080c5023a18541dc91950b0200940a7800720ea013c0608239049e3b04816414f9b2e08e20a3c1b5000e018408e8a290471044e89a813e821f42c4039400582be08bc0028f36820f03bc0c040e18246082407a40d3877a037a061c0ed2236025a060c0790182335403781411f4e030a060c14707ae04e205bd16d012d01863568615016e002403040b7809243ec00a87c10ad61ab430a863d029e2e8c030408b89e215a44694015802a0ab4045807916fe187c54b8096802b00543568615042206fc51340658092046489c80d880c707cc069402b8242008c04b807900c601940eb802b02e9018e027800715a630c446e91ed080209fc08890a300c5019634a86150962019405b409781820b4404b8113020e003456683b9021e0f541eb86a90d4e01f408280e10402161431780c68307))) (q (ReplayFast.packedGroup 6 0x2e005839f05ca410a005c0210036002c01980df043a3ca4015400b8016001400d803101bd002e010801b0016005c794802700560872018cfc501b100ae17291951b9244d43e481050d8e0f5c2c28115033d009e010800b0c2a0b9418140178016008400b80de8043008482281568043002c002401b801a009c08e802b01ea002c0ab8021004e00ac07a8141003600c409c402b804e003408e8417007a00cc0ab802b187d00f60068027023a0b440a080db1b7200140ab4027882e00340138033007a037c08b801701fa037c0388611024a171a01ec027006a016403c4031882e108c68a80788037145400d402b849e095c35b8078804f00c401e841700820034022802b006a061c03c86b7049e2594002811f004d00ae002802a804f0364013835700b50116062814f041216040c385968083003411c818307ea001410e403d8062003408b8d0d000a037a018c00b001a009430a8031007a019c09880d8807b003400b80248063002c00680250c2a063410e402b81d603d407c80e1114100a61278027987e019c1bc40239b72049a010c15d07e9007e01b85b2802703646c980de801f05c44f44007800e0034005800f067a002c1b4802f00421a74009810d003d00861d682ec803f40dc11383f68027002c01783ad1c7e0bac0728dd707ed003e006800f005e002c030800102e2009a007c097001e098403c85a10285003e04b800b00c203b400780790076186404b86230c8e0c8403282ec801f03b45df862080170034005800100f200bc0128015001e0092005c121001300340048097000202ec49a8140801300bc0128d930016049a002c08500120014000801f0042042403c80130046010407e40238846011c12b816d021e03e2009c36f0026044a010c00900d6007e004800506de00041aa801f02da05741dc8a6f00f226bc37e80c2803f44d400240098012000400ec00502ce44d2004c00500120dbc000807d002b057489a400b80fa036a004c00b0012025a005c00b012d004e0a6811f01fd002e002800103060dbc31e86231c46160c0ba85810736002c35380ed07621a24324832107e2090c0fe80110b3611c42a78fe70a8601e422a817722f9002e2d1915b041611c427291a30b02160c008400982a60dd4002c00d000a015c0008117018a035c004861f0016004c03c89850c26334409f40138d5a1bf42d2838923b5002e0b480ec8013000400280571db61ab4062834b103e0e6c1fb863d03fa0722002c00500ae031411c8205010e07f415780b90d4e19241d88ac0800b08e42cd803d000300a42b48013003a007c000803315a610040029157023900160148569002600740008ad306221a540058005017a0d8c2838f3c8003007401485690002008c00a80088003007c009801d0c26002c03c80010092035c08c89851bb6025a000c0290ad2002c00280bd0d1201e42788311078e0b94635804d1d0e16c40008ee4803f007400980290ad2021c0058005017a1a2403c84f1003e008c019802106220f1c1728c6b009a3a1c12b80f91f5603d2010c61303d2073c6098e85019a0d2c7f6809c803f00740148569001601e4278801f00122b9c0308062803f0dbc00e8013005215a4005807909e22b9c0158062803b002c00f84f100f2001401b800d0039007e0148005001601e401b800d055e15a404380230101004e0148569010e002c03c8005006e007c006812d0062008401180128043008403c401f805215a42a7800b00f2001400f804500be003402980a280c70034063405f810e0114019800d00be035c0b980f906aa0dd47af859a80bf01e4019809721e245140bf404580f200c42d8800d214e04fa014c00509e2000428d402182de028a00ec06301f5004e0058079000a00dc00f81650052049a002c00b000a093c009400986220b941e38229001100160068004801310047314005800a00240398406801301cc00280690012186c00e4009800a00248f68111004e0076005807900a60112004c00500d212ac20b800b1c4201e402985b8800b01a4005807909e23ea43bc807700ea001420b80b6800b002c002802323da3094088813300120254270802101da057c02f400980f212c423880970b4235bc00e40058046002c27884a9093e146c8f68097184a1144099807b0892034426184c700420b2c004800480f7309434e803309e2061400882251ede3ef41fb40759f520c44019807480ef00cc30984d717161c940f4831100eb0b945a5406989b2002c00f807900d200c40a440738016237420b8069816e01e2029c087018e095c11c80c5005300a46db4027a26a0092009c0792266025a005c0132136136400984f10a42184402c80132136014c2b480870016000408380f7042d002e03980530ad2184402c8013213613c429a8163004e042c03a8e81001a19d424c8f79018e40f400082c91b8e002c034831080eb318400083e280e7004c84d8f7e80a74244009c4f100ee0224043807b00b2004c02980c9000608a420080011cd9014e30887c700b2146c6768481193a01ca009c07b119a03b4218805900ee014c12781110bf246b409a859d0026048403a407b80ee014c26c8431072617e44208483193a0404337807a81132374217812f230a01de04480770116146419b408b8d6e022603b84d9137a1f9c055866f193a01ee03d8f928103) (q (ReplayFast.packedGroup 5 0x2b8c12782ad05d6181c0418e1d01e1001e005800700de364c0944007802a0014001809702a641ec0034015812e3cb4001401185a200140084013801e037c0058d4301b10046007800b0025003e1ab800f06ea002c0c1400f873e003c0699042801f002c0088db9073e003c04b4011802a01e40018641003600dc0aa864480170024005802f002e087406f801d1bc602640c388f70b2a05d42c080110126060200ec00b005e005c06f821d00f2007407881870b2a1604576858308e2062a00ec00b005e005c06f8009067a3c8412780b11dbe021a00bc00b0142024400140158012000c0bd80968017005404b800b228a03f2005c015012e002c8a280f88017002c019836f002e169400a8d53010e00240c38d5d0222007413a8265003e16fc20b91b1028e024c8c2836d00fd007e10f839b0d3a185c01681d8803b087c1cd91a111f6185c77f81d9026e432200bc00301da00ec4cf4015800600cc0e280df01d6087406e81870b36165472485810b0a05d40088471012e188c85c908b0c9202341698ede8017002c001805500f1002e03c8257000603f400d80f8800700240058061000600cc00b801501fa037c61f824f04ae18fc03c4015802e007400580030012046c02e4003801a00240018015003b0034004800b00c2001489a8018802b0e6c31e4003803a00540018029002d0076005800900c20012001c0090016000c02e40178012002c0308005001a0464005800900c2013a00ac00b001218fc00b801500f200d4006800900160184641803904f9005e005800900c20014006811701fa037c6898096802b002c0048003010e18fc03c803500c22044006834b0a2205e409e850b007e095c129865f09d213ac0ad80e705461ba41408d44801f048c8a280d8801702ec0798e49001600140198007049e003400782ae80170cd407180bb0046038c26c800b01420cd2005c00b00f2038c00682af02de30fa005c4d901c6145400682af0c2e30fc12791a101da025c07d8739056a007a004c00b002a0cd400e8017001600540b383f50012038a00ec00b002e005400e401f800a038a00dc187006a007a00ac0170036003400a811c8037002c00b8021004a009c00d800d0171006e00d8017076a1aac2c0800d029d009e04b80270c46047c1bc86a7076a0eec06e913b1f8a2f94882860b0cba010c30483ff01961c4486b9054804f025c37380d88043002c01080df001a05046868116804b002c010c0090009005e01982e50042410c00b4021802e002c071807d02ad006e0068118802f012c005800d0311002e0068021001608e400b80330232210c03640178472009406280050181) (ReplayFast.packedGroup 1 0x200340018007000a0062003c05100070024008800f000e03ac00180df012e0cf40bd80790026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36481 : (runProg 6 (evenMask 217) (s36481,get4 s36481 0) p36481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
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
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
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
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h58 h61 h63 h64 h69 h77 h84 h91 h94 h100 h104 h107 h110 h112 h116 h117 h124 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36481 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4723 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z768,(R Z5581 u117 117),Z768,Z768⟩,⟨(R u1 Z1672 1),Z6368,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2688 u20 20),Z7151,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4931,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z917,(R (R Z5700 u100 100) u124 124),Z917,Z917⟩,⟨Z1898,(R Z6566 u28 28),Z1898,Z1898⟩,⟨(R u121 Z2964 121),(R Z7502 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5223 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),Z5854,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),(R Z6762 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3500,(R (R Z7757 u28 28) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z577,(R (R Z5361 u100 100) u124 124),Z577,Z577⟩,⟨(R Z1336 u94 94),Z6100,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2401,Z6894,Z2401,Z2401⟩,(R Z4106 u117 117)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4792 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z798,(R Z5615 u124 124),Z798,Z798⟩,⟨Z1726,Z6418,Z1726,Z1726⟩,⟨Z2826,Z7220,Z2826,Z2826⟩⟩,⟨⟨(R Z294 u69 69),Z4973,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1017 84),(R Z5741 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z1954 104),Z6626,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7596 u28 28),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z460,(R Z5264 u117 117),Z460,Z460⟩,⟨Z1182,Z5972,Z1182,Z1182⟩,⟨(R Z2187 u110 110),(R Z6804 u116 116),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3635,Z7799,Z3635,Z3635⟩⟩,⟨⟨Z594,(R Z5393 u117 117),Z594,Z594⟩,⟨Z1458,Z6154,Z1458,Z1458⟩,⟨(R u57 Z2512 57),(R Z6961 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4406 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4841 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),(R (R Z5648 u117 117) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,Z6468,Z1763,Z1763⟩,⟨Z2878,Z7271,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z320 71),Z5006,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1050,(R Z5775 u117 117),Z1050,Z1050⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6698,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3327,(R Z7649 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z482,(R Z5299 u117 117),Z482,Z482⟩,⟨(R u84 Z1221 84),Z6006,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2235 107),(R Z6840 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3756,(R Z7852 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R Z5509 u100 100),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨Z1581,Z6208,Z1581,Z1581⟩,⟨(R Z2608 u116 116),(R Z7036 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z4482 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4881 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z891 84),(R Z5681 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1826,Z6524,Z1826,Z1826⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R Z7442 u116 116),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z342 7),Z5042,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1105,(R Z5826 u124 124),Z1105,Z1105⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z6729 u116 116),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨Z3412,Z7719,Z3412,Z3412⟩⟩,⟨⟨(R u107 Z532 107),Z5342,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z6048,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2261,(R Z6867 u116 116),Z2261,Z2261⟩,(R Z4002 u100 100)⟩,⟨⟨(R u7 Z714 7),(R Z5544 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1639,Z6322,Z1639,Z1639⟩,⟨(R Z2660 u116 116),Z7100,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4643 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4748,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z774,(R (R Z5591 u100 100) u112 112),Z774,Z774⟩,⟨(R u65 Z1695 65),Z6380,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7159,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z267,Z4941,Z267,Z267⟩,⟨(R u84 Z950 84),(R Z5710 u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6580,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7529 u28 28) u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z5237,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u7 Z1149 7),(R Z5860 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,Z6782,Z2151,Z2151⟩,⟨Z3506,(R Z7767 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z581,Z5368,Z581,Z581⟩,⟨(R Z1340 u94 94),Z6116,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u63 Z2415 63),(R Z6899 u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩,(R Z4247 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4813,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z807 u112 112),(R Z5628 u117 117),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1736,Z6434,Z1736,Z1736⟩,⟨(R u63 Z2839 63),Z7229,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R Z298 u69 69),Z4981,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5750 u124 124),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 Z1962 104),Z6642,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z7605,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z466,Z5271,Z466,Z466⟩,⟨Z1202,Z5980,Z1202,Z1202⟩,⟨(R u107 Z2219 107),Z6811,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3645,(R Z7806 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z598,(R (R Z5399 u112 112) u117 117),Z598,Z598⟩,⟨(R u77 Z1485 77),Z6168,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u121 Z2542 121),Z6985,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4415 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4845 u100 100) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),(R Z5657 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,(R Z6488 u116 116),Z1771,Z1771⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z7288 u116 116),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z328 71),Z5016,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5780,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u71 Z2016 71),(R Z6710 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3355,(R Z7658 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z486,Z5304,Z486,Z486⟩,⟨(R u84 Z1225 84),Z6018,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2239 107),(R Z6847 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3800⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),Z5516,(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R (R Z1602 u91 91) u127 127),Z6224,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2613,Z7046,Z2613,Z2613⟩,(R Z4495 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4887 u112 112) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z899,(R (R Z5685 u100 100) u124 124),Z899,Z899⟩,⟨Z1833,(R Z6534 u28 28),Z1833,Z1833⟩,⟨(R u121 Z2952 121),(R Z7447 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5048,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1121,(R (R Z5833 u117 117) u124 124),Z1121,Z1121⟩,⟨(R u57 Z2091 57),Z6740,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3424,(R Z7737 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z548,Z5347,Z548,Z548⟩,⟨(R u121 Z1279 121),Z6058,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2272 107),Z6878,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z4026⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z5560,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨Z1649,Z6334,Z1649,Z1649⟩,⟨(R Z2664 u116 116),Z7112,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z4658 u112 112) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4776,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z779,(R Z5595 u100 100),Z779,Z779⟩,⟨(R u65 Z1703 65),(R Z6394 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2809 126),Z7191,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z272,Z4946,Z272,Z272⟩,⟨(R u84 Z999 84),(R Z5715 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1924,(R Z6596 u116 116),Z1924,Z1924⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7587,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z440,(R Z5248 u100 100),Z440,Z440⟩,⟨(R u71 Z1165 71),(R (R Z5869 u117 117) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6786,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3524,Z7775,Z3524,Z3524⟩⟩,⟨⟨Z586,(R Z5375 u112 112),Z586,Z586⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z6126,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6906,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4826 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z811,(R (R Z5636 u112 112) u124 124),Z811,Z811⟩,⟨Z1755,Z6446,Z1755,Z1755⟩,⟨Z2848,Z7247,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z309 7),(R Z4989 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1027,(R Z5764 u117 117),Z1027,Z1027⟩,⟨(R Z1975 u110 110),Z6650,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3317,Z7617,Z3317,Z3317⟩⟩,⟨⟨Z472,(R Z5275 u124 124),Z472,Z472⟩,⟨(R Z1207 u20 20),Z5988,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2223 107),Z6818,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3661,(R Z7821 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u77 Z631 77),(R Z5404 u117 117),(R u77 Z631 77),(R u77 Z631 77)⟩,⟨Z1553,Z6188,Z1553,Z1553⟩,⟨Z2576,(R Z6997 u28 28),Z2576,Z2576⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4857 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z869,(R Z5664 u100 100),Z869,Z869⟩,⟨(R Z1790 u43 43),Z6500,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2913,(R Z7409 u116 116),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z332 71),Z5030,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1076,(R Z5786 u124 124),Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z6716,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3373,(R Z7690 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z490,(R Z5310 u124 124),Z490,Z490⟩,⟨Z1232,Z6026,Z1232,Z1232⟩,⟨Z2253,(R Z6854 u116 116),Z2253,Z2253⟩,Z3854⟩,⟨⟨(R u77 Z679 77),(R Z5524 u100 100),(R u77 Z679 77),(R u77 Z679 77)⟩,⟨Z1606,Z6296,Z1606,Z1606⟩,⟨Z2632,(R Z7072 u28 28),Z2632,Z2632⟩,(R Z4547 u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4895,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z904 84),(R (R Z5690 u100 100) u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1871,(R Z6544 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2956 121),Z7457,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z5196 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1127 u94 94),(R Z5840 u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6746 u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3430,(R Z7744 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z555,(R Z5352 u100 100),Z555,Z555⟩,⟨Z1296,Z6068,Z1296,Z1296⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6886,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,(R Z4041 u124 124)⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R (R Z5568 u112 112) u117 117),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R Z1653 u94 94),(R Z6344 u116 116),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2669,(R Z7126 u116 116),Z2669,Z2669⟩,(R Z4686 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4782 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z787,(R Z5610 u112 112),Z787,Z787⟩,⟨Z1713,Z6408,Z1713,Z1713⟩,⟨(R u126 Z2816 126),(R Z7200 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z290,(R Z4950 u124 124),Z290,Z290⟩,⟨(R u84 Z1007 84),(R Z5735 u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6614,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3197 126),(R Z7591 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z453,(R Z5255 u100 100),Z453,Z453⟩,⟨(R u71 Z1172 71),Z5960,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2177,Z6794,Z2177,Z2177⟩,⟨Z3550,(R Z7785 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z590,Z5379,Z590,Z590⟩,⟨(R u84 Z1434 84),Z6136,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z6936 u28 28),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4307 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4832,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),(R Z5643 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1759 u100 100),(R Z6454 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z7255 u28 28) u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4997 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1044,(R (R Z5770 u112 112) u117 117),Z1044,Z1044⟩,⟨(R u7 Z1993 7),(R Z6668 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3322,(R Z7633 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z478,(R Z5290 u124 124),Z478,Z478⟩,⟨(R u84 Z1215 84),Z5996,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2230 107),Z6831,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3706,(R Z7838 u116 116),Z3706,Z3706⟩⟩,⟨⟨(R u77 Z644 77),(R Z5410 u124 124),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z6200,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7016,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4463 u124 124)⟩⟩,⟨⟨⟨Z88,Z4863,Z88,Z88⟩,⟨Z884,(R (R Z5668 u100 100) u117 117),Z884,Z884⟩,⟨(R Z1814 u100 100),Z6508,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2926 u116 116),Z7427,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z5037 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1088,(R Z5820 u112 112),Z1088,Z1088⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),Z6720,(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,⟨Z3384,(R Z7703 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u27 Z499 27),(R Z5336 u117 117),(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R u57 Z1244 57),Z6034,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2257,(R Z6861 u116 116),Z2257,Z2257⟩,Z3955⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5528 u100 100) u117 117),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6310 u28 28),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2656,Z7083,Z2656,Z2656⟩,(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4921,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z908,(R Z5695 u100 100),Z908,Z908⟩,⟨Z1885,(R Z6558 u28 28),Z1885,Z1885⟩,⟨(R u121 Z2960 121),(R Z7466 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z389 1),Z5202,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),(R (R Z5847 u112 112) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6754 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3472,(R (R Z7752 u28 28) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z573,(R Z5357 u100 100),Z573,Z573⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6086,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u77 Z2334 77),Z6890,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z4098⟩,⟨⟨(R u71 Z749 71),(R Z5575 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1658 u94 94),Z6358,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2677,Z7137,Z2677,Z2677⟩,(R Z4703 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4739 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z770,(R (R Z5582 u117 117) u124 124),Z770,Z770⟩,⟨(R u65 Z1689 65),Z6372,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2689 u20 20),Z7152,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z247,(R Z4933 u117 117),Z247,Z247⟩,⟨(R Z940 u20 20),(R (R Z5702 u100 100) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1899,(R Z6568 u28 28),Z1899,Z1899⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7510 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z5231 u117 117),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u7 Z1145 7),(R Z5855 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z6763,Z2136,Z2136⟩,⟨Z3501,(R Z7763 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z578,Z5363,Z578,Z578⟩,⟨(R Z1337 u94 94),Z6104,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u63 Z2404 63),Z6895,(R u63 Z2404 63),(R u63 Z2404 63)⟩,(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4794,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z801,(R Z5625 u112 112),Z801,Z801⟩,⟨Z1729,Z6422,Z1729,Z1729⟩,⟨(R u63 Z2827 63),(R Z7225 u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4975 u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5744,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1956,Z6628,Z1956,Z1956⟩,⟨(R u63 Z3231 63),Z7598,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z461,(R Z5266 u124 124),Z461,Z461⟩,⟨Z1184,Z5974,Z1184,Z1184⟩,⟨(R Z2188 u110 110),(R Z6808 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3641,Z7800,Z3641,Z3641⟩⟩,⟨⟨Z595,(R Z5395 u124 124),Z595,Z595⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6156,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2518 57),Z6964,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4842 u100 100) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),(R Z5650 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u100 100),Z6472,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2885,Z7274,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z321 71),(R Z5008 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1051,Z5776,Z1051,Z1051⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6702 u116 116),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3351,(R (R Z7650 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z483,Z5300,Z483,Z483⟩,⟨Z1222,Z6008,Z1222,Z1222⟩,⟨(R u107 Z2236 107),(R Z6841 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3793⟩,⟨⟨(R u77 (R Z651 u69 69) 77),Z5511,(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨Z1582,Z6212,Z1582,Z1582⟩,⟨(R Z2610 u116 116),Z7040,(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R (R Z4486 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4883 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z892 84),(R Z5682 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1827,(R Z6526 u116 116),Z1827,Z1827⟩,⟨(R u121 Z2949 121),(R Z7444 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z5043 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1108,Z5829,Z1108,Z1108⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u112 112),Z6735,(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112)⟩,⟨Z3413,Z7729,Z3413,Z3413⟩⟩,⟨⟨(R Z540 u91 91),Z5344,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u121 Z1268 121),Z6052,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2262,Z6868,Z2262,Z2262⟩,Z4010⟩,⟨⟨(R u7 Z722 7),Z5545,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1640,Z6324,Z1640,Z1640⟩,⟨(R Z2661 u116 116),(R Z7105 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4650 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4749 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z776,(R Z5592 u100 100),Z776,Z776⟩,⟨(R u65 Z1698 65),Z6386,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7161 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z268,Z4942,Z268,Z268⟩,⟨(R Z969 u91 91),Z5711,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6586,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R Z7568 u28 28),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z427 65),Z5239,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),(R Z5863 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6783 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3517,(R (R Z7768 u28 28) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z582,(R Z5369 u117 117),Z582,Z582⟩,⟨(R u27 Z1358 27),Z6120,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u63 Z2417 63),Z6900,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z4262⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4814 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z808 u112 112),(R Z5630 u124 124),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1743,Z6440,Z1743,Z1743⟩,⟨(R u63 Z2840 63),(R Z7238 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4984 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5761 u112 112),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z1963 104),Z6644,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7610 u116 116),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z467,Z5272,Z467,Z467⟩,⟨(R Z1203 u20 20),Z5982,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2220 107),Z6812,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3647,(R Z7813 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u77 Z626 77),(R Z5400 u112 112),(R u77 Z626 77),(R u77 Z626 77)⟩,⟨(R u77 Z1487 77),Z6176,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u121 Z2547 121),(R Z6990 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4846 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),(R Z5658 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1787 u43 43),Z6492,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z7292 u116 116),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z329 71),(R Z5017 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5781 u124 124),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u71 Z2018 71),(R Z6712 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3357,Z7659,Z3357,Z3357⟩⟩,⟨⟨Z487,(R Z5305 u124 124),Z487,Z487⟩,⟨(R u84 Z1226 84),Z6020,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2240 107),Z6848,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3823⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R Z5517 u117 117),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R Z1603 u127 127),(R Z6226 u116 116),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2619,Z7049,Z2619,Z2619⟩,(R (R Z4498 u100 100) u117 117)⟩⟩,⟨⟨⟨Z141,(R Z4890 u117 117),Z141,Z141⟩,⟨(R u84 Z901 84),(R (R Z5687 u100 100) u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1834,(R Z6536 u28 28),Z1834,Z1834⟩,⟨(R u121 Z2953 121),(R Z7449 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z5049 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1123 u94 94),(R Z5835 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2093 57),Z6741,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3425,(R (R Z7739 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z550,(R Z5348 u117 117),Z550,Z550⟩,⟨(R u121 Z1280 121),Z6060,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R Z6879 u116 116),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z4030⟩,⟨⟨(R u71 Z736 71),(R Z5562 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1650,Z6338,Z1650,Z1650⟩,⟨Z2665,(R Z7116 u116 116),Z2665,Z2665⟩,(R (R Z4666 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4777 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z780,(R (R Z5596 u100 100) u124 124),Z780,Z780⟩,⟨(R u65 Z1704 65),(R Z6396 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2812 126),(R Z7192 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z287,Z4947,Z287,Z287⟩,⟨(R u84 Z1001 84),(R Z5730 u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1931,Z6600,Z1931,Z1931⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7588 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z446,(R (R Z5251 u100 100) u112 112),Z446,Z446⟩,⟨(R u71 Z1167 71),Z5954,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2164,Z6787,Z2164,Z2164⟩,⟨Z3545,Z7778,Z3545,Z3545⟩⟩,⟨⟨Z587,Z5376,Z587,Z587⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z6130 u28 28),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩,⟨Z2461,Z6910,Z2461,Z2461⟩,Z4290⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4828,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z814 1),(R Z5639 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,Z6448,Z1756,Z1756⟩,⟨Z2857,(R Z7248 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z310 7),(R Z4992 u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1030,(R Z5766 u124 124),Z1030,Z1030⟩,⟨Z1977,Z6652,Z1977,Z1977⟩,⟨Z3318,(R Z7628 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z473,(R Z5285 u112 112),Z473,Z473⟩,⟨(R u84 Z1209 84),(R Z5990 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2224 107),Z6820,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3663,Z7827,Z3663,Z3663⟩⟩,⟨⟨(R u77 Z632 77),Z5405,(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R u27 Z1554 27),Z6192,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z6999 u28 28) u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4860,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z871,(R (R Z5665 u100 100) u112 112),Z871,Z871⟩,⟨(R Z1791 u43 43),Z6502,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u104 Z2914 104),(R Z7413 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5032 u117 117),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1077,(R Z5817 u112 112),Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z6717,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3375,(R Z7693 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z491,(R Z5328 u100 100),Z491,Z491⟩,⟨Z1235,Z6028,Z1235,Z1235⟩,⟨Z2254,Z6856,Z2254,Z2254⟩,Z3866⟩,⟨⟨(R u77 Z680 77),(R (R Z5525 u100 100) u112 112),(R u77 Z680 77),(R u77 Z680 77)⟩,⟨Z1614,Z6300,Z1614,Z1614⟩,⟨Z2651,Z7075,Z2651,Z2651⟩,(R Z4562 u112 112)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4896 u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z905 84),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1877,(R Z6546 u28 28),Z1877,Z1877⟩,⟨(R u121 Z2957 121),Z7458,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5197,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1128 u94 94),(R (R Z5841 u112 112) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2115 121),Z6749,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3469,(R (R Z7746 u28 28) u116 116),Z3469,Z3469⟩⟩,⟨⟨Z557,(R Z5353 u100 100),Z557,Z557⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6074,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),Z6887,(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173)⟩,(R Z4042 u124 124)⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R (R Z5570 u112 112) u124 124),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R Z1654 u94 94),Z6348,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2671,(R Z7128 u28 28),Z2671,Z2671⟩,(R Z4687 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4787 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z790,Z5611,Z790,Z790⟩,⟨Z1717,(R Z6410 u28 28),Z1717,Z1717⟩,⟨(R u126 Z2818 126),Z7203,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z291,Z4966,Z291,Z291⟩,⟨(R u84 Z1008 84),(R (R Z5736 u112 112) u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6618,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3200 126),(R Z7593 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z456,(R (R Z5256 u100 100) u124 124),Z456,Z456⟩,⟨(R u71 Z1174 71),Z5962,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2183 u110 110),Z6795,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3613,(R Z7792 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z591,(R Z5380 u124 124),Z591,Z591⟩,⟨(R u84 Z1437 84),Z6138,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6939,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z4371⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4836 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),Z5644,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u100 100),(R Z6456 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2874 u117 117),(R Z7256 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4998 u100 100) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1046,(R Z5771 u112 112),Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z6672,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3323,(R Z7641 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z479,(R (R Z5294 u112 112) u117 117),Z479,Z479⟩,⟨Z1217,Z5998,Z1217,Z1217⟩,⟨(R u107 Z2232 107),Z6832,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3725,(R Z7842 u116 116),Z3725,Z3725⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R Z5412 u117 117),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨(R u63 Z1562 63),Z6202,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2596,Z7018,Z2596,Z2596⟩,(R Z4473 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4864 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z885 u20 20),(R Z5669 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1820,Z6512,Z1820,Z1820⟩,⟨(R u57 Z2945 57),(R Z7432 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5038 u112 112) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5821 u112 112) u124 124),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),Z6723,(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,⟨Z3385,(R Z7710 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z515 u43 43),(R Z5338 u124 124),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u57 Z1245 57),Z6036,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2258,Z6862,Z2258,Z2258⟩,Z3974⟩,⟨⟨Z705,(R Z5529 u100 100),Z705,Z705⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6312 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2657,Z7084,Z2657,Z2657⟩,(R Z4583 u124 124)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4926,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z909,(R (R Z5696 u100 100) u124 124),Z909,Z909⟩,⟨Z1893,(R Z6560 u28 28),Z1893,Z1893⟩,⟨(R u121 Z2961 121),(R Z7472 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z5204 u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1137 7),(R (R (R Z5848 u112 112) u117 117) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6756,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3489,(R Z7753 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z574,(R Z5358 u100 100),Z574,Z574⟩,⟨Z1317,Z6090,Z1317,Z1317⟩,⟨(R u77 Z2336 77),(R Z6891 u28 28),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z4099⟩,⟨⟨(R u71 Z751 71),(R Z5577 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,Z6360,Z1659,Z1659⟩,⟨Z2678,Z7145,Z2678,Z2678⟩,(R (R Z4713 u117 117) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4745,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z771,(R Z5584 u124 124),Z771,Z771⟩,⟨(R u65 Z1692 65),Z6374,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,Z7154,Z2735,Z2735⟩⟩,⟨⟨Z263,(R Z4935 u124 124),Z263,Z263⟩,⟨(R u84 Z944 84),(R (R (R Z5703 u100 100) u117 117) u124 124),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1902,Z6570,Z1902,Z1902⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7520 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5233 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),(R Z5857 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2140,Z6780,Z2140,Z2140⟩,⟨Z3503,(R (R Z7764 u28 28) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z579,(R Z5366 u112 112),Z579,Z579⟩,⟨Z1338,Z6110,Z1338,Z1338⟩,⟨(R u63 Z2409 63),Z6897,(R u63 Z2409 63),(R u63 Z2409 63)⟩,(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4796,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z805,Z5626,Z805,Z805⟩,⟨Z1734,Z6424,Z1734,Z1734⟩,⟨(R u63 Z2830 63),Z7226,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4977 u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5745 u124 124),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1957,Z6632,Z1957,Z1957⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z7603 u116 116),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z462,Z5269,Z462,Z462⟩,⟨Z1196,Z5976,Z1196,Z1196⟩,⟨(R u107 Z2216 107),Z6809,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3642,(R Z7801 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z596,(R Z5397 u112 112),Z596,Z596⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R Z6162 u116 116),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2535 121),(R Z6972 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4413 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4843 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z851 65),(R Z5653 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z6478,Z1765,Z1765⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z7276 u116 116),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5010 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1054,(R Z5777 u124 124),Z1054,Z1054⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6704 u116 116),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3352,(R Z7651 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z484,(R Z5301 u124 124),Z484,Z484⟩,⟨Z1223,Z6014,Z1223,Z1223⟩,⟨(R u107 Z2237 107),(R Z6844 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3795⟩,⟨⟨Z652,Z5513,Z652,Z652⟩,⟨(R Z1600 u91 91),Z6218,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2611,Z7042,Z2611,Z2611⟩,(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4885 u112 112) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z894 84),(R (R Z5683 u100 100) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1828,(R Z6528 u116 116),Z1828,Z1828⟩,⟨(R u121 Z2950 121),(R Z7445 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z5045 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1114,(R Z5830 u124 124),Z1114,Z1114⟩,⟨Z2083,Z6737,Z2083,Z2083⟩,⟨Z3415,(R Z7733 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z546,(R Z5345 u112 112),Z546,Z546⟩,⟨(R u121 Z1270 121),Z6054,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2264 u43 43),Z6870,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z4018⟩,⟨⟨(R u7 Z723 7),(R Z5547 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1641,Z6326,Z1641,Z1641⟩,⟨(R Z2662 u116 116),Z7107,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4654 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4772 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z777,(R Z5593 u100 100),Z777,Z777⟩,⟨(R u65 Z1700 65),Z6390,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7170 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z269,Z4944,Z269,Z269⟩,⟨(R u84 Z997 84),Z5712,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6592,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),Z7569,(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z5243 u117 117),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u71 Z1161 71),(R (R Z5864 u117 117) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6784,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3519,Z7769,Z3519,Z3519⟩⟩,⟨⟨Z583,(R Z5371 u124 124),Z583,Z583⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z6122,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,⟨(R u107 Z2438 107),Z6903,(R u107 Z2438 107),(R u107 Z2438 107)⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4822 u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z809 u112 112),(R Z5632 u112 112),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1744,(R Z6442 u116 116),Z1744,Z1744⟩,⟨(R u63 Z2842 63),Z7241,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z305 7),Z4985,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1023,Z5762,Z1023,Z1023⟩,⟨(R u104 Z1966 104),(R Z6646 u116 116),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 Z3305 126),Z7614,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z469,(R Z5273 u117 117),Z469,Z469⟩,⟨(R Z1205 u20 20),Z5984,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2221 107),Z6814,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3649,(R Z7815 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u77 Z628 77),(R (R Z5401 u112 112) u124 124),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨(R u77 Z1490 77),Z6180,(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u121 Z2548 121),(R Z6992 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4430⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4847 u100 100) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,(R Z5660 u100 100),Z859,Z859⟩,⟨Z1788,(R Z6494 u28 28),Z1788,Z1788⟩,⟨(R u104 Z2907 104),(R Z7401 u28 28),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u71 Z330 71),Z5018,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5783 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u71 Z2019 71),Z6713,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3359,(R Z7665 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z488,(R Z5307 u117 117),Z488,Z488⟩,⟨(R u84 Z1227 84),(R Z6022 u116 116),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2241 107),Z6849,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3824⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R Z5519 u124 124),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z6228 u116 116),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2620,(R Z7051 u116 116),Z2620,Z2620⟩,(R Z4502 u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4891,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z902 84),(R (R Z5688 u100 100) u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1838,(R Z6538 u28 28),Z1838,Z1838⟩,⟨(R u121 Z2954 121),(R (R Z7451 u28 28) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5052 u117 117) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1124 u94 94),(R Z5838 u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2100 57),Z6742,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3427,(R Z7740 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z551,Z5349,Z551,Z551⟩,⟨(R Z1282 u91 91),(R Z6062 u28 28),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2295,(R Z6883 u116 116),Z2295,Z2295⟩,Z4031⟩,⟨⟨(R u71 Z739 71),(R Z5564 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1651,Z6340,Z1651,Z1651⟩,⟨Z2667,Z7121,Z2667,Z2667⟩,(R (R Z4667 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4779,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z783,(R Z5604 u117 117),Z783,Z783⟩,⟨Z1706,Z6400,Z1706,Z1706⟩,⟨(R u126 Z2813 126),Z7195,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z288,(R Z4948 u117 117),Z288,Z288⟩,⟨(R u84 Z1002 84),(R Z5733 u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6602,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7589 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z450,(R Z5252 u100 100),Z450,Z450⟩,⟨(R u71 Z1169 71),Z5956,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2166,Z6789,Z2166,Z2166⟩,⟨Z3546,(R Z7780 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z588,Z5377,Z588,Z588⟩,⟨(R u84 Z1431 84),(R Z6132 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6915 u116 116),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4305 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z817 1),Z5640,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,Z6450,Z1757,Z1757⟩,⟨Z2858,(R Z7250 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4995 u100 100) u112 112),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1032,(R Z5768 u112 112),Z1032,Z1032⟩,⟨(R u7 Z1990 7),Z6664,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3319,Z7629,Z3319,Z3319⟩⟩,⟨⟨Z476,Z5287,Z476,Z476⟩,⟨Z1212,(R Z5992 u28 28),Z1212,Z1212⟩,⟨(R u107 Z2225 107),Z6822,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3668,(R Z7828 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u77 Z635 77),(R Z5406 u124 124),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨(R u63 Z1557 63),(R Z6194 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7007 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4454 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4861 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z881,(R Z5666 u100 100),Z881,Z881⟩,⟨(R u107 Z1805 107),Z6504,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u104 Z2920 104),Z7416,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z334,(R Z5034 u124 124),Z334,Z334⟩,⟨Z1079,(R Z5818 u112 112),Z1079,Z1079⟩,⟨(R u104 Z2059 104),Z6718,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3376,(R (R Z7695 u28 28) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z492,(R Z5333 u112 112),Z492,Z492⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6030,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2255,Z6857,Z2255,Z2255⟩,Z3868⟩,⟨⟨(R u77 Z683 77),(R Z5526 u100 100),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6304,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2652,Z7078,Z2652,Z2652⟩,Z4571⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4899 u117 117) u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z906 84),(R Z5693 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1879,(R Z6548 u28 28),Z1879,Z1879⟩,⟨(R u121 Z2958 121),(R Z7459 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5198,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1129,(R Z5844 u112 112),Z1129,Z1129⟩,⟨(R u121 Z2117 121),Z6751,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3470,(R Z7748 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z561,(R Z5355 u100 100),Z561,Z561⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6076,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),Z6888,(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173)⟩,Z4082⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R Z5573 u117 117),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R Z1655 u94 94),Z6354,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2672,(R Z7133 u28 28),Z2672,Z2672⟩,Z4699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4789,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z795,Z5612,Z795,Z795⟩,⟨Z1723,(R Z6412 u28 28),Z1723,Z1723⟩,⟨(R Z2821 u117 117),Z7204,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z292,(R Z4967 u100 100),Z292,Z292⟩,⟨(R u84 Z1010 84),Z5738,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z1951 104),Z6620,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z3201 126),(R Z7594 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z457,Z5258,Z457,Z457⟩,⟨(R u71 Z1175 71),Z5964,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2185 u110 110),Z6798,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3632,(R Z7796 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z592,(R Z5390 u112 112),Z592,Z592⟩,⟨(R (R Z1443 u91 91) u124 124),Z6142,(R (R Z1443 u91 91) u124 124),(R (R Z1443 u91 91) u124 124)⟩,⟨Z2507,(R Z6944 u116 116),Z2507,Z2507⟩,(R Z4374 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4838 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),(R Z5645 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1761 u100 100),Z6460,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7265,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4999 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1047,(R (R Z5772 u112 112) u124 124),Z1047,Z1047⟩,⟨(R u7 Z1996 7),Z6690,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3325,(R Z7645 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z480,(R Z5295 u112 112),Z480,Z480⟩,⟨(R u84 Z1219 84),Z6002,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2233 107),(R Z6837 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3727,(R Z7849 u116 116),Z3727,Z3727⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R (R Z5413 u117 117) u124 124),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z6204,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2605,(R Z7020 u116 116),Z2605,Z2605⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4865,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z887 u20 20),(R (R Z5670 u100 100) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1821,Z6518,Z1821,Z1821⟩,⟨(R u57 Z2946 57),(R Z7434 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z5039 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5824 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R Z2079 u100 100) 104),Z6724,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z3386,Z7714,Z3386,Z3386⟩⟩,⟨⟨(R u107 Z523 107),(R Z5340 u100 100),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6042,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2259,Z6863,Z2259,Z2259⟩,Z3982⟩,⟨⟨(R u7 Z710 7),(R (R Z5530 u100 100) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1637,Z6316,Z1637,Z1637⟩,⟨Z2658,Z7089,Z2658,Z2658⟩,(R Z4641 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4927,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z910,(R (R Z5698 u100 100) u117 117),Z910,Z910⟩,⟨Z1894,(R (R Z6562 u28 28) u116 116),Z1894,Z1894⟩,⟨(R u121 Z2962 121),(R Z7488 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z5206 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1139 7),(R (R Z5850 u112 112) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6757,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3491,(R Z7755 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z575,(R (R Z5359 u100 100) u117 117),Z575,Z575⟩,⟨Z1322,(R Z6094 u116 116),Z1322,Z1322⟩,⟨(R u77 Z2339 77),Z6892,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z4102⟩,⟨⟨Z758,Z5578,Z758,Z758⟩,⟨(R u1 Z1663 1),(R Z6362 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2680,Z7149,Z2680,Z2680⟩,(R (R Z4715 u117 117) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4746,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z773,(R Z5588 u100 100),Z773,Z773⟩,⟨(R u65 Z1694 65),Z6376,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2738,(R Z7156 u116 116),Z2738,Z2738⟩⟩,⟨⟨Z265,(R Z4940 u100 100),Z265,Z265⟩,⟨(R u84 Z947 84),(R (R Z5705 u100 100) u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1919 u69 69),Z6576,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7522 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5235 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),(R (R Z5858 u117 117) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2145,Z6781,Z2145,Z2145⟩,⟨Z3505,(R Z7765 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z580,Z5367,Z580,Z580⟩,⟨(R Z1339 u94 94),Z6114,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u63 Z2411 63),Z6898,(R u63 Z2411 63),(R u63 Z2411 63)⟩,(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4797 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z806 u112 112),Z5627,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1735,Z6428,Z1735,Z1735⟩,⟨(R u63 Z2836 63),Z7227,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4979 u100 100),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5748 u117 117) u124 124),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1960,Z6638,Z1960,Z1960⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z7604,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z464,(R Z5270 u112 112),Z464,Z464⟩,⟨Z1197,Z5978,Z1197,Z1197⟩,⟨(R u107 Z2217 107),Z6810,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3644,Z7802,Z3644,Z3644⟩⟩,⟨⟨Z597,(R Z5398 u112 112),Z597,Z597⟩,⟨(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R Z6164 u116 116),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2541 121),(R Z6980 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4414 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4844 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z853 65),(R (R Z5656 u100 100) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1768,Z6484,Z1768,Z1768⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7277,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z327 71),Z5015,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1070 u69 69),(R Z5779 u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6708,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3353,Z7652,Z3353,Z3353⟩⟩,⟨⟨Z485,(R Z5303 u117 117),Z485,Z485⟩,⟨Z1224,Z6016,Z1224,Z1224⟩,⟨(R u107 Z2238 107),(R (R Z6846 u28 28) u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3799⟩,⟨⟨Z663,Z5515,Z663,Z663⟩,⟨(R (R Z1601 u91 91) u127 127),Z6222,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2612 u116 116),(R Z7043 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4886 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,(R Z5684 u100 100),Z897,Z897⟩,⟨Z1832,Z6532,Z1832,Z1832⟩,⟨(R u121 Z2951 121),(R Z7446 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z5047 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1118,(R Z5832 u117 117),Z1118,Z1118⟩,⟨(R u57 Z2089 57),(R Z6738 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3422,(R Z7735 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z547,Z5346,Z547,Z547⟩,⟨(R u121 Z1271 121),Z6056,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2266 u43 43),(R Z6872 u116 116),(R Z2266 u43 43),(R Z2266 u43 43)⟩,(R Z4022 u112 112)⟩,⟨⟨(R u7 Z725 7),(R Z5549 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1642,Z6328,Z1642,Z1642⟩,⟨(R Z2663 u116 116),Z7109,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4655 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4774,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z778,(R (R Z5594 u100 100) u117 117),Z778,Z778⟩,⟨(R u65 Z1701 65),Z6392,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7172 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z270,(R Z4945 u112 112),Z270,Z270⟩,⟨(R u84 Z998 84),(R Z5713 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6594 u116 116),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z7578 u28 28),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z5245 u124 124),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u71 Z1163 71),(R Z5866 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6785,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3521,(R Z7774 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z585,Z5374,Z585,Z585⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z6124,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,⟨(R u107 Z2440 107),Z6905,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z4274⟩⟩,⟨⟨⟨Z35,(R Z4824 u124 124),Z35,Z35⟩,⟨(R Z810 u112 112),(R (R Z5634 u112 112) u117 117),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1746,(R Z6444 u116 116),Z1746,Z1746⟩,⟨(R u63 Z2843 63),Z7242,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4987 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1024,Z5763,Z1024,Z1024⟩,⟨Z1969,(R Z6648 u116 116),Z1969,Z1969⟩,⟨(R (R (R Z3315 u112 112) u124 124) u127 127),(R Z7616 u116 116),(R (R (R Z3315 u112 112) u124 124) u127 127),(R (R (R Z3315 u112 112) u124 124) u127 127)⟩⟩,⟨⟨Z470,Z5274,Z470,Z470⟩,⟨Z1206,Z5986,Z1206,Z1206⟩,⟨(R u107 Z2222 107),(R Z6816 u116 116),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3651,(R Z7817 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u77 Z629 77),Z5403,(R u77 Z629 77),(R u77 Z629 77)⟩,⟨(R Z1495 u94 94),Z6184,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2560,(R Z6994 u28 28),Z2560,Z2560⟩,Z4446⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4852 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,(R (R Z5661 u100 100) u124 124),Z864,Z864⟩,⟨(R Z1789 u43 43),(R Z6496 u28 28),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u104 Z2912 104),Z7404,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5019 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z5784 u117 117) u124 124),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u71 Z2021 71),Z6714,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3372,(R Z7688 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z489,(R (R Z5308 u117 117) u124 124),Z489,Z489⟩,⟨Z1228,(R Z6024 u116 116),Z1228,Z1228⟩,⟨Z2242,Z6852,Z2242,Z2242⟩,Z3825⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5522 u100 100),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6232,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2623,Z7071,Z2623,Z2623⟩,(R (R Z4506 u100 100) u124 124)⟩⟩,⟨⟨⟨Z163,(R Z4892 u124 124),Z163,Z163⟩,⟨(R u84 Z903 84),(R (R (R Z5689 u100 100) u112 112) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1841 u40 40) u164 164),(R Z6542 u28 28),(R (R Z1841 u40 40) u164 164),(R (R Z1841 u40 40) u164 164)⟩,⟨(R u121 Z2955 121),Z7454,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5054 u124 124),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1126 u94 94),(R (R Z5839 u112 112) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2105 u43 43),Z6744,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3428,(R Z7741 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z553,(R Z5350 u124 124),Z553,Z553⟩,⟨Z1288,(R Z6064 u28 28),Z1288,Z1288⟩,⟨Z2306,Z6884,Z2306,Z2306⟩,Z4038⟩,⟨⟨(R u71 Z740 71),(R Z5566 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1652,(R Z6342 u116 116),Z1652,Z1652⟩,⟨Z2668,Z7122,Z2668,Z2668⟩,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4780 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z785,(R Z5606 u124 124),Z785,Z785⟩,⟨Z1712,Z6404,Z1712,Z1712⟩,⟨(R u126 Z2815 126),Z7198,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z289,Z4949,Z289,Z289⟩,⟨(R u84 Z1004 84),(R (R Z5734 u112 112) u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6604,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3195 126),(R Z7590 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z452,(R Z5253 u100 100),Z452,Z452⟩,⟨(R u71 Z1171 71),Z5958,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,(R Z6791 u116 116),Z2171,Z2171⟩,⟨Z3547,Z7781,Z3547,Z3547⟩⟩,⟨⟨Z589,(R Z5378 u117 117),Z589,Z589⟩,⟨Z1432,Z6134,Z1432,Z1432⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6935,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4831 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z819 1),(R Z5641 u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1758,Z6452,Z1758,Z1758⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7253 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4996 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1038,(R Z5769 u112 112),Z1038,Z1038⟩,⟨(R u7 Z1992 7),(R Z6666 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3321,(R Z7632 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z477,(R Z5288 u117 117),Z477,Z477⟩,⟨(R u84 Z1213 84),Z5994,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2226 107),(R Z6827 u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3670,(R Z7832 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u77 Z641 77),Z5409,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u27 Z1558 27),(R Z6196 u28 28),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7009,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4862,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z882,(R Z5667 u100 100),Z882,Z882⟩,⟨(R u107 Z1808 107),Z6506,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u104 Z2924 104),(R Z7421 u116 116),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5036 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1082,(R (R Z5819 u112 112) u117 117),Z1082,Z1082⟩,⟨(R u104 Z2072 104),Z6719,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3382,(R Z7696 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z493,Z5334,Z493,Z493⟩,⟨(R u57 Z1242 57),Z6032,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2256,Z6859,Z2256,Z2256⟩,Z3895⟩,⟨⟨Z689,(R Z5527 u100 100),Z689,Z689⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6308,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2655,(R Z7080 u116 116),Z2655,Z2655⟩,Z4578⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4901 u124 124),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z907,(R (R Z5694 u100 100) u117 117),Z907,Z907⟩,⟨Z1883,(R Z6554 u28 28),Z1883,Z1883⟩,⟨(R u121 Z2959 121),Z7461,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z387,(R Z5201 u112 112),Z387,Z387⟩,⟨(R u7 Z1132 7),(R (R Z5845 u112 112) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z6753,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3471,(R Z7750 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z564,(R (R Z5356 u100 100) u112 112),Z564,Z564⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6078,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),Z6889,(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173)⟩,(R Z4094 u112 112)⟩,⟨⟨(R u71 Z748 71),Z5574,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1656 u94 94),Z6356,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2674,(R (R Z7135 u28 28) u116 116),Z2674,Z2674⟩,(R Z4702 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4791,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z796,(R Z5613 u117 117),Z796,Z796⟩,⟨Z1724,Z6416,Z1724,Z1724⟩,⟨Z2825,(R Z7217 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z293,(R Z4972 u112 112),Z293,Z293⟩,⟨(R u84 Z1013 84),(R Z5739 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z1953 104),(R Z6622 u116 116),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z3204 126),(R (R Z7595 u28 28) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z459,Z5262,Z459,Z459⟩,⟨Z1177,Z5970,Z1177,Z1177⟩,⟨Z2186,Z6799,Z2186,Z2186⟩,⟨Z3633,Z7797,Z3633,Z3633⟩⟩,⟨⟨Z593,Z5391,Z593,Z593⟩,⟨Z1447,Z6148,Z1447,Z1447⟩,⟨(R u57 Z2509 57),(R Z6957 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4839 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),(R Z5647 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1762 u100 100),Z6464,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7270 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5000 u100 100) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1049,Z5774,Z1049,Z1049⟩,⟨(R u7 Z1997 7),(R Z6694 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3326,(R Z7648 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z481,(R (R Z5296 u112 112) u124 124),Z481,Z481⟩,⟨(R u84 Z1220 84),Z6004,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2234 107),(R Z6839 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3729,(R Z7851 u116 116),Z3729,Z3729⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R Z5415 u124 124),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨(R u63 (R u27 Z1571 27) 63),Z6206,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R Z2607 u116 116),Z7021,(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4475 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4866 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z888 u20 20),(R (R Z5680 u100 100) u112 112),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1822,Z6522,Z1822,Z1822⟩,⟨(R u57 Z2947 57),Z7437,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5040 u112 112) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1103,Z5825,Z1103,Z1103⟩,⟨(R (R u104 Z2080 104) u112 112),Z6725,(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨Z3388,(R Z7716 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u107 Z526 107),Z5341,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z6046,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2260,Z6865,Z2260,Z2260⟩,Z3998⟩,⟨⟨(R u7 Z713 7),(R Z5540 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1638,Z6318,Z1638,Z1638⟩,⟨Z2659,(R Z7097 u28 28),Z2659,Z2659⟩,(R Z4642 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4930 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z915,(R Z5699 u100 100),Z915,Z915⟩,⟨Z1897,(R (R Z6564 u28 28) u116 116),Z1897,Z1897⟩,⟨(R u121 Z2963 121),(R Z7491 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z402 1),Z5222,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1141 7),(R Z5853 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z6760,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3498,(R Z7756 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z576,(R Z5360 u100 100),Z576,Z576⟩,⟨Z1328,(R Z6096 u116 116),Z1328,Z1328⟩,⟨(R Z2342 u110 110),Z6893,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z4103⟩,⟨⟨Z762,(R Z5579 u124 124),Z762,Z762⟩,⟨(R u1 Z1666 1),(R Z6364 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2683,(R Z7150 u116 116),Z2683,Z2683⟩,(R Z4722 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36481 ok36481)
